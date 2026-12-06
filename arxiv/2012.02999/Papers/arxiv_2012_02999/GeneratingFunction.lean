module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Arrigo, Desmond J. Higham, Vanni
   Noferini, "A Theory for Backtrack-Downweighted Walks", arXiv:2012.02999v1,
   https://arxiv.org/abs/2012.02999v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02999.SpectralLimit

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix-Function Generating Series, Companion Block Formulas, and Exponential ODE for BTDW Walks

This module formalizes Section 7 (lines 1147–1449) of Francesca Arrigo,
Desmond J. Higham, and Vanni Noferini, *A Theory for Backtrack-Downweighted Walks*
(`btdws_arxiv.tex`, `arXiv:2012.02999v1`):

1. **Matrix power series, shifted series, and Cayley–Hamilton convergence equivalence**:
   `Papers.arxiv_2012_02999.btdwSeries` and `Papers.arxiv_2012_02999.btdwShiftedSeries` formalize
   $f_0(M) = \sum_{k=0}^\infty c_k M^k$ (Eq. (19)) and $f_s(M) = \sum_{k=0}^\infty c_{s+k} M^k$
   (Eq. (20)). Using the Cayley–Hamilton theorem and the trailing degree of `Z.charpoly`,
   `Papers.arxiv_2012_02999.exists_pow_eq_pow_succ_mul` produces $r \in \mathbb{N}$ and $B$ with
   $Z^r = Z^{r+1} B$ for *any* finite square matrix $Z$ (without assuming $Z$ is nonsingular, which
   fails whenever $D$ is symmetric), yielding
   `Papers.arxiv_2012_02999.summable_smul_pow_iff_summable_shifted` and its $s = 2$ specialization
   `Papers.arxiv_2012_02999.summable_btdwSeries_iff_summable_shifted_two` (line 1183).
2. **General walk-function generating series and node centrality**:
   `Papers.arxiv_2012_02999.btdwGenFun` and `Papers.arxiv_2012_02999.btdwGenCentrality` formalize
   $\sum_{k=0}^\infty c_k Q_k(D; \theta)$ and its action on the all-ones vector $\mathbf{1}$
   (lines 1153–1160), recovering `Papers.arxiv_2012_02999.btdwResolvent` and
   `Papers.arxiv_2012_02999.btdwKatzCentrality` when $c_k = \alpha^k$.
3. **Companion block matrix $Z$, modified square $\widetilde{Z}$, and algebraic identities**:
   building on `Papers.arxiv_2012_02999.btdwBlockMatrix` and
   `Papers.arxiv_2012_02999.btdwStateCol` from `Papers/arxiv_2012_02999/SpectralLimit.lean`,
   `Papers.arxiv_2012_02999.btdwInitTriple`, `Papers.arxiv_2012_02999.btdwTopProj`,
   `Papers.arxiv_2012_02999.btdwLeftProj`, `Papers.arxiv_2012_02999.btdwRightInj`, and
   `Papers.arxiv_2012_02999.btdwTildeMatrix` formalize the block projectors and injections, the
   power-iteration identity $Z^k [I; A; A^2 - \mu D] = [Q_k; Q_{k+1}; Q_{k+2}]$ (Eq. (22)), and
   the modified-square identity $\widetilde{Z}[0; 0; I] = [I; A; A^2 - \mu D]$ (Eq. (23)) over any
   commutative ring.
4. **Companion-series representations of $\sum_k c_k Q_k$ and source-erratum witnesses**:
   `Papers.arxiv_2012_02999.btdwGenFun_eq_topProj_mul_btdwSeries` proves the repaired Eq. (21)
   using the top-block projector $[I, 0, 0]$,
   `Papers.arxiv_2012_02999.btdwGenFun_eq_leftProj_sub_shifted_two` and
   `Papers.arxiv_2012_02999.btdwGenFun_apply_eq_block22_sub_shifted_two` establish the exact
   $(3, 3)$-block formula of $f_0(Z) - (1 - \theta)^2 f_2(Z)$ (lines 1205–1206),
   `Papers.arxiv_2012_02999.leftProj_mul_btdwSeries_mul_btdwInitTriple` shows that the printed
   $[0, 0, I]$ expression evaluates to $\sum_k c_k Q_{k+2}$, and
   `Papers.arxiv_2012_02999.singleEdgeFin2_printed_fZgen_ne` and
   `Papers.arxiv_2012_02999.directedCycleTwo_printed_fZgen_ne` refute the printed Eq. (21).
5. **Exponential generating function and third-order linear matrix ODE (Remark 7.2)**:
   `Papers.arxiv_2012_02999.btdwExpFun`, `Papers.arxiv_2012_02999.btdwExpDeriv`, and
   `Papers.arxiv_2012_02999.btdwExpTriple` formalize
   $F(\alpha) = \sum_{k=0}^\infty \frac{\alpha^k}{k!} Q_k(D; \theta)$ and its shifted derivatives,
   proving unconditional summability, term-by-term differentiability for all $\alpha \in
   \mathbb{R}$, the third-order linear matrix ODE
   $F'''(\alpha) = A F''(\alpha) + \mu(\mu I - D) F'(\alpha) - \mu^2(A - S) F(\alpha)$, the block
   first-order system $Y'(\alpha) = Z Y(\alpha)$ with initial value $[I; A; A^2 - \mu D]$, unique
   ODE characterization, and $Y(\alpha) = \exp(\alpha Z)[I; A; A^2 - \mu D]$.

## Main declarations

- `Papers.arxiv_2012_02999.btdwSeries`, `Papers.arxiv_2012_02999.btdwShiftedSeries`,
  `Papers.arxiv_2012_02999.btdwShiftedSeries_zero`,
  `Papers.arxiv_2012_02999.exists_pow_eq_pow_succ_mul`,
  `Papers.arxiv_2012_02999.summable_smul_pow_iff_summable_shifted`,
  `Papers.arxiv_2012_02999.summable_btdwSeries_iff_summable_shifted_two`,
  `Papers.arxiv_2012_02999.btdwSeries_eq_sum_range_add_pow_mul_btdwShiftedSeries`
- `Papers.arxiv_2012_02999.btdwGenFun`, `Papers.arxiv_2012_02999.btdwGenFun_pow_eq_btdwResolvent`,
  `Papers.arxiv_2012_02999.btdwGenCentrality`,
  `Papers.arxiv_2012_02999.btdwGenCentrality_pow_eq_btdwKatzCentrality`
- `Papers.arxiv_2012_02999.btdwTopProj`, `Papers.arxiv_2012_02999.btdwLeftProj`,
  `Papers.arxiv_2012_02999.btdwRightInj`, `Papers.arxiv_2012_02999.btdwInitTriple`,
  `btdwStateCol_zero`, `btdwTopProj_mul_btdwStateCol`,
  `Papers.arxiv_2012_02999.btdwLeftProj_mul_btdwStateCol`,
  `Papers.arxiv_2012_02999.btdwTildeMatrix`,
  `Papers.arxiv_2012_02999.btdwBlockMatrix_pow_mul_btdwInitTriple`,
  `Papers.arxiv_2012_02999.btdwTildeMatrix_mul_btdwRightInj`,
  `Papers.arxiv_2012_02999.btdwLeftProj_mul_pow_sub_smul_pow_mul_btdwRightInj`
- `Papers.arxiv_2012_02999.summable_smul_backtrackWalkMatrix_add_of_summable_block`,
  `Papers.arxiv_2012_02999.summable_btdwGenFun_of_summable_block`,
  `Papers.arxiv_2012_02999.btdwSeries_block_mul_btdwInitTriple`,
  `Papers.arxiv_2012_02999.btdwGenFun_eq_topProj_mul_btdwSeries`,
  `Papers.arxiv_2012_02999.btdwGenFun_eq_leftProj_sub_shifted_two`,
  `Papers.arxiv_2012_02999.btdwGenFun_apply_eq_block22_sub_shifted_two`,
  `Papers.arxiv_2012_02999.btdwGenCentrality_eq_leftProj_sub_shifted_two_mulVec_one`,
  `Papers.arxiv_2012_02999.leftProj_mul_btdwSeries_mul_btdwInitTriple`,
  `Papers.arxiv_2012_02999.singleEdgeFin2_printed_fZgen_ne`,
  `Papers.arxiv_2012_02999.directedCycleTwo_printed_fZgen_ne`
- `Papers.arxiv_2012_02999.summable_exp_smul_pow`, `Papers.arxiv_2012_02999.btdwSeries_exp_eq_exp`,
  `Papers.arxiv_2012_02999.btdwExpFun`, `Papers.arxiv_2012_02999.btdwExpFun_one_left`,
  `Papers.arxiv_2012_02999.btdwExpDeriv`, `Papers.arxiv_2012_02999.hasDerivAt_btdwExpDeriv`,
  `Papers.arxiv_2012_02999.hasDerivAt_btdwExpFun`,
  `Papers.arxiv_2012_02999.deriv_iterate_btdwExpFun`,
  `Papers.arxiv_2012_02999.btdwExpDeriv_add_three_left`,
  `Papers.arxiv_2012_02999.btdwExpDeriv_add_three_right`,
  `Papers.arxiv_2012_02999.deriv_three_btdwExpFun`, `Papers.arxiv_2012_02999.btdwExpTriple`,
  `Papers.arxiv_2012_02999.hasDerivAt_btdwExpTriple`,
  `Papers.arxiv_2012_02999.eq_exp_mul_of_hasDerivAt_matrix`,
  `Papers.arxiv_2012_02999.btdwExpTriple_eq_exp_mul_btdwInitTriple`,
  `Papers.arxiv_2012_02999.eq_btdwExpTriple_of_hasDerivAt`,
  `Papers.arxiv_2012_02999.btdwExpFun_eq_topProj_mul_exp`,
  `Papers.arxiv_2012_02999.btdwExpFun_eq_leftProj_exp_sub_shifted_two`,
  `Papers.arxiv_2012_02999.leftProj_mul_exp_mul_btdwInitTriple`

## Source correspondence

- `btdws_arxiv.tex` (Section 7, lines 1147–1449):
  - Walk-function series and action on $\mathbf{1}$ (lines 1152–1160):
    `Papers.arxiv_2012_02999.btdwGenFun`,
    `Papers.arxiv_2012_02999.btdwGenCentrality`,
    `Papers.arxiv_2012_02999.btdwGenFun_pow_eq_btdwResolvent`,
    `Papers.arxiv_2012_02999.btdwGenCentrality_pow_eq_btdwKatzCentrality`.
  - Power series $f_0$, $f_s$, and convergence equivalence (Eq. (19), Eq. (20), lines 1164–1184):
    `Papers.arxiv_2012_02999.btdwSeries`, `Papers.arxiv_2012_02999.btdwShiftedSeries`,
    `Papers.arxiv_2012_02999.btdwShiftedSeries_zero`,
    `Papers.arxiv_2012_02999.exists_pow_eq_pow_succ_mul`,
    `Papers.arxiv_2012_02999.summable_smul_pow_iff_summable_shifted`,
    `Papers.arxiv_2012_02999.summable_btdwSeries_iff_summable_shifted_two`,
    `Papers.arxiv_2012_02999.btdwSeries_eq_sum_range_add_pow_mul_btdwShiftedSeries`.
  - Companion matrix $Z$ (Eq. (18), lines 1030–1043, imported from
    `Papers/arxiv_2012_02999/SpectralLimit.lean`) and Theorem 7.1 (Eq. (21), Eq. (22), Eq. (23),
    lines 1186–1375):
    `Papers.arxiv_2012_02999.btdwInitTriple`, `Papers.arxiv_2012_02999.btdwStateCol_zero`,
    `Papers.arxiv_2012_02999.btdwTopProj`, `Papers.arxiv_2012_02999.btdwLeftProj`,
    `Papers.arxiv_2012_02999.btdwRightInj`, `Papers.arxiv_2012_02999.btdwTildeMatrix`,
    `Papers.arxiv_2012_02999.btdwBlockMatrix_pow_mul_btdwInitTriple`,
    `Papers.arxiv_2012_02999.btdwTildeMatrix_mul_btdwRightInj`,
    `Papers.arxiv_2012_02999.btdwLeftProj_mul_pow_sub_smul_pow_mul_btdwRightInj`,
    `Papers.arxiv_2012_02999.btdwGenFun_eq_topProj_mul_btdwSeries`,
    `Papers.arxiv_2012_02999.btdwGenFun_eq_leftProj_sub_shifted_two`,
    `Papers.arxiv_2012_02999.btdwGenFun_apply_eq_block22_sub_shifted_two`,
    `Papers.arxiv_2012_02999.leftProj_mul_btdwSeries_mul_btdwInitTriple`,
    `Papers.arxiv_2012_02999.singleEdgeFin2_printed_fZgen_ne`,
    `Papers.arxiv_2012_02999.directedCycleTwo_printed_fZgen_ne`.
  - Remark 7.2 (lines 1379–1448): `Papers.arxiv_2012_02999.btdwExpFun`,
    `Papers.arxiv_2012_02999.btdwExpDeriv`, `Papers.arxiv_2012_02999.hasDerivAt_btdwExpDeriv`,
    `Papers.arxiv_2012_02999.hasDerivAt_btdwExpFun`,
    `Papers.arxiv_2012_02999.deriv_iterate_btdwExpFun`,
    `Papers.arxiv_2012_02999.btdwExpDeriv_add_three_left`,
    `Papers.arxiv_2012_02999.btdwExpDeriv_add_three_right`,
    `Papers.arxiv_2012_02999.deriv_three_btdwExpFun`, `Papers.arxiv_2012_02999.btdwExpTriple`,
    `Papers.arxiv_2012_02999.hasDerivAt_btdwExpTriple`,
    `Papers.arxiv_2012_02999.btdwExpTriple_eq_exp_mul_btdwInitTriple`,
    `Papers.arxiv_2012_02999.eq_btdwExpTriple_of_hasDerivAt`,
    `Papers.arxiv_2012_02999.btdwExpFun_eq_topProj_mul_exp`,
    `Papers.arxiv_2012_02999.btdwExpFun_eq_leftProj_exp_sub_shifted_two`,
    `Papers.arxiv_2012_02999.leftProj_mul_exp_mul_btdwInitTriple`.

## Source clarifications

1. **Wrong left block-row projector $[0, 0, I]$ instead of $[I, 0, 0]$ in Eq. (21)
   (lines 1189–1204) and consistency remark in Remark 7.2 (line 1447)**:
   Line 1215 (Eq. (22)) proves $Z^k [I; A; A^2 - \mu D] = [q_k(A); q_{k+1}(A); q_{k+2}(A)]$,
   whose *first* block row ($[I, 0, 0]$) is $q_k(A)$ and whose *third* block row ($[0, 0, I]$) is
   $q_{k+2}(A)$. However, Eq. (21) (line 1192) writes $[0, 0, I] f_0(Z) [I; A; A^2 - \mu D]$ for
   $\sum_{k=0}^\infty c_k q_k(A)$, conflating the unshifted identity with the $k - 2$ shifted
   identity $[0, 0, I] Z^{k-2} \widetilde{Z} [0; 0; I] = q_k(A)$ used in the second half of the
   proof (lines 1286–1373, where the $(3, 3)$-block formula of $f_0(Z) - \mu^2 f_2(Z)$ *is*
   correct). Likewise, Remark 7.2 (lines 1429–1447) derives
   $[F(\alpha); F'(\alpha); F''(\alpha)] = \exp(\alpha Z)[I; A; A^2 - \mu D]$ (placing $F(\alpha)$
   in block row $1$ and $F''(\alpha)$ in block row $3$) and asserts consistency with Eq. (21).
   We prove the repaired $[I, 0, 0]$ formula
   (`Papers.arxiv_2012_02999.btdwGenFun_eq_topProj_mul_btdwSeries`,
   `Papers.arxiv_2012_02999.btdwExpFun_eq_topProj_mul_exp`), the exact $(3, 3)$-block formula of
   $f_0(Z) - (1 - \theta)^2 f_2(Z)$
   (`Papers.arxiv_2012_02999.btdwGenFun_eq_leftProj_sub_shifted_two`), the exact
   index-$2$-shifted value $\sum_k c_k q_{k+2}(A)$ of the printed $[0, 0, I]$ expression
   (`Papers.arxiv_2012_02999.leftProj_mul_btdwSeries_mul_btdwInitTriple`,
   `Papers.arxiv_2012_02999.leftProj_mul_exp_mul_btdwInitTriple`),
   and compiling witnesses refuting the printed Eq. (21) for all $\theta, \alpha \in
   \mathbb{R}$ on `Papers.arxiv_2012_02999.singleEdgeFin2`
   (`Papers.arxiv_2012_02999.singleEdgeFin2_printed_fZgen_ne`) and for all
   $\alpha \in \mathbb{R}$ at $\theta = 0$ on `Digraph.directedCycleTwo`
   (`Papers.arxiv_2012_02999.directedCycleTwo_printed_fZgen_ne`).
-/

@[expose] public section

open Filter Finset Function Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2012_02999

/-! ### 1. Matrix Power Series, Shifted Series, and Cayley–Hamilton Convergence Equivalence -/

section MatrixTsumHelpers

private lemma summable_matrix_iff {m n : Type*} (F : ℕ → Matrix m n ℝ) :
    Summable F ↔ ∀ (i : m) (j : n), Summable fun k : ℕ ↦ F k i j := by
  change Summable (fun k : ℕ ↦ (fun i j ↦ F k i j)) ↔ _
  rw [Pi.summable]; exact forall_congr' fun _ ↦ Pi.summable
private lemma tsum_matrix_apply {m n : Type*} {F : ℕ → Matrix m n ℝ} (hF : Summable F)
    (i : m) (j : n) : (∑' k : ℕ, F k) i j = ∑' k : ℕ, F k i j :=
  ((Pi.hasSum.mp (Pi.hasSum.mp hF.hasSum i)) j).tsum_eq.symm
private lemma summable_matrix_mul_left {l m n : Type*} [Fintype m] (L : Matrix l m ℝ)
    {F : ℕ → Matrix m n ℝ} (hF : Summable F) : Summable fun k : ℕ ↦ L * F k := by
  rw [summable_matrix_iff]; intro i j; simp only [Matrix.mul_apply]
  exact summable_sum fun x _ ↦ ((summable_matrix_iff F).mp hF x j).mul_left (L i x)
private lemma summable_matrix_mul_right {l m n : Type*} [Fintype m] {F : ℕ → Matrix l m ℝ}
    (hF : Summable F) (R : Matrix m n ℝ) : Summable fun k : ℕ ↦ F k * R := by
  rw [summable_matrix_iff]; intro i j; simp only [Matrix.mul_apply]
  exact summable_sum fun x _ ↦ ((summable_matrix_iff F).mp hF i x).mul_right (R x j)
private lemma tsum_matrix_mul_left {l m n : Type*} [Fintype m] (L : Matrix l m ℝ)
    {F : ℕ → Matrix m n ℝ} (hF : Summable F) : (∑' k : ℕ, L * F k) = L * ∑' k : ℕ, F k := by
  ext i j; rw [tsum_matrix_apply (summable_matrix_mul_left L hF), Matrix.mul_apply]
  simp only [Matrix.mul_apply]
  rw [Summable.tsum_finsetSum (fun x _ ↦ ((summable_matrix_iff F).mp hF x j).mul_left (L i x))]
  exact sum_congr rfl fun x _ ↦ by rw [tsum_mul_left, tsum_matrix_apply hF]
private lemma tsum_matrix_mul_right {l m n : Type*} [Fintype m] {F : ℕ → Matrix l m ℝ}
    (hF : Summable F) (R : Matrix m n ℝ) : (∑' k : ℕ, F k * R) = (∑' k : ℕ, F k) * R := by
  ext i j; rw [tsum_matrix_apply (summable_matrix_mul_right hF R), Matrix.mul_apply]
  simp only [Matrix.mul_apply]
  rw [Summable.tsum_finsetSum (fun x _ ↦ ((summable_matrix_iff F).mp hF i x).mul_right (R x j))]
  exact sum_congr rfl fun x _ ↦ by rw [tsum_mul_right, tsum_matrix_apply hF]
private lemma tsum_const_smul_matrix {m n : Type*} (r : ℝ) {F : ℕ → Matrix m n ℝ}
    (hF : Summable F) : r • (∑' k : ℕ, F k) = ∑' k : ℕ, r • F k := by
  ext i j; rw [Matrix.smul_apply, smul_eq_mul, tsum_matrix_apply hF,
    tsum_matrix_apply (hF.const_smul r), ← tsum_mul_left]; rfl

end MatrixTsumHelpers

section MatrixSeries
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The matrix power series `∑' k : ℕ, c k • M ^ k` associated with scalar coefficients
`c : ℕ → ℝ` and a finite square real matrix `M`. -/
noncomputable def btdwSeries (c : ℕ → ℝ) (M : Matrix m m ℝ) : Matrix m m ℝ :=
  ∑' k : ℕ, c k • M ^ k
/-- Definitional unfolding of `BTDW.btdwSeries`. -/
lemma btdwSeries_def (c : ℕ → ℝ) (M : Matrix m m ℝ) :
    btdwSeries c M = ∑' k : ℕ, c k • M ^ k := rfl

/-- The index-shifted matrix power series `∑' k : ℕ, c (s + k) • M ^ k` for `s : ℕ`. -/
noncomputable def btdwShiftedSeries (c : ℕ → ℝ) (s : ℕ) (M : Matrix m m ℝ) : Matrix m m ℝ :=
  ∑' k : ℕ, c (s + k) • M ^ k
/-- Definitional unfolding of `BTDW.btdwShiftedSeries`. -/
lemma btdwShiftedSeries_def (c : ℕ → ℝ) (s : ℕ) (M : Matrix m m ℝ) :
    btdwShiftedSeries c s M = ∑' k : ℕ, c (s + k) • M ^ k := rfl
/-- At shift `s = 0`, `btdwShiftedSeries c 0 M` agrees with `btdwSeries c M`. -/
@[simp] theorem btdwShiftedSeries_zero (c : ℕ → ℝ) (M : Matrix m m ℝ) :
    btdwShiftedSeries c 0 M = btdwSeries c M := by simp [btdwShiftedSeries_def, btdwSeries_def]
/-- `btdwShiftedSeries c s M` equals `btdwSeries` applied to `fun k ↦ c (s + k)`. -/
theorem btdwShiftedSeries_eq_btdwSeries_shift (c : ℕ → ℝ) (s : ℕ) (M : Matrix m m ℝ) :
    btdwShiftedSeries c s M = btdwSeries (fun k ↦ c (s + k)) M := rfl

/-- `fun k ↦ c k • M ^ k` is summable in `Matrix m m ℝ` if and only if all entry series
`fun k ↦ c k * (M ^ k) i j` are summable in `ℝ`. -/
theorem summable_smul_pow_iff_forall_entry (c : ℕ → ℝ) (M : Matrix m m ℝ) :
    Summable (fun k : ℕ ↦ c k • M ^ k) ↔
      ∀ i j : m, Summable fun k : ℕ ↦ c k * (M ^ k) i j := summable_matrix_iff _
/-- Entrywise evaluation of `BTDW.btdwSeries` when the matrix power series is summable. -/
theorem btdwSeries_apply {c : ℕ → ℝ} {M : Matrix m m ℝ}
    (hsum : Summable fun k : ℕ ↦ c k • M ^ k) (i j : m) :
    btdwSeries c M i j = ∑' k : ℕ, c k * (M ^ k) i j := tsum_matrix_apply hsum i j
/-- Entrywise evaluation of `BTDW.btdwShiftedSeries` when the shifted series is summable. -/
theorem btdwShiftedSeries_apply {c : ℕ → ℝ} {s : ℕ} {M : Matrix m m ℝ}
    (hsum : Summable fun k : ℕ ↦ c (s + k) • M ^ k) (i j : m) :
    btdwShiftedSeries c s M i j = ∑' k : ℕ, c (s + k) * (M ^ k) i j := btdwSeries_apply hsum i j

/-- **Cayley–Hamilton eventual power factorization**: for any finite square matrix `Z` over a field
`K` (whether nonsingular or singular), there exist `r : ℕ` and `B : Matrix m m K` such that
`Z ^ r = Z ^ (r + 1) * B`. -/
theorem exists_pow_eq_pow_succ_mul {K : Type*} [Field K] (Z : Matrix m m K) :
    ∃ (r : ℕ) (B : Matrix m m K), Z ^ r = Z ^ (r + 1) * B := by
  let p : K[X] := Z.charpoly
  have hp_monic : p.Monic := Z.charpoly_monic
  let r : ℕ := p.natTrailingDegree
  have hcr : p.coeff r ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hp_monic.ne_zero
  have hr_le : r ≤ p.natDegree :=
    natTrailingDegree_le_of_ne_zero (by rw [hp_monic.coeff_natDegree]; exact one_ne_zero)
  let q : ℕ := p.natDegree - r
  have hd : p.natDegree + 1 = r + (q + 1) := by omega
  have hch : ∑ i ∈ range (p.natDegree + 1), p.coeff i • Z ^ i = 0 := by
    simpa only [aeval_eq_sum_range] using Z.aeval_self_charpoly
  rw [hd, sum_range_add] at hch
  have hlow : ∑ i ∈ range r, p.coeff i • Z ^ i = 0 := sum_eq_zero fun i hi ↦ by
    have hci : p.coeff i = 0 := by
      by_contra hne
      exact not_le_of_gt (mem_range.mp hi) (natTrailingDegree_le_of_ne_zero hne)
    rw [hci, zero_smul]
  rw [hlow, zero_add, sum_range_succ', add_zero] at hch
  let S : Matrix m m K := ∑ j ∈ range q, p.coeff (r + (j + 1)) • Z ^ j
  have htail : (∑ j ∈ range q, p.coeff (r + (j + 1)) • Z ^ (r + (j + 1))) = Z ^ (r + 1) * S := by
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun j _ ↦ by
      rw [Matrix.mul_smul, ← pow_add, show (r + 1) + j = r + (j + 1) by omega]
  rw [htail, add_comm] at hch
  have heq : p.coeff r • Z ^ r = -(Z ^ (r + 1) * S) := eq_neg_of_add_eq_zero_left hch
  refine ⟨r, -(p.coeff r)⁻¹ • S, ?_⟩
  calc Z ^ r
      = (p.coeff r)⁻¹ • (p.coeff r • Z ^ r) := by rw [smul_smul, inv_mul_cancel₀ hcr, one_smul]
    _ = (p.coeff r)⁻¹ • -(Z ^ (r + 1) * S) := by rw [heq]
    _ = Z ^ (r + 1) * (-(p.coeff r)⁻¹ • S) := by
        rw [smul_neg, neg_smul, Matrix.mul_neg, Matrix.mul_smul]

private lemma summable_succ_smul_pow_of_summable {c : ℕ → ℝ} {Z : Matrix m m ℝ}
    (h : Summable fun k : ℕ ↦ c k • Z ^ k) : Summable fun k : ℕ ↦ c (k + 1) • Z ^ k := by
  obtain ⟨r, B, hZB⟩ := exists_pow_eq_pow_succ_mul Z
  rw [← summable_nat_add_iff r]
  have hshift : Summable fun k : ℕ ↦ c (k + (r + 1)) • Z ^ (k + (r + 1)) :=
    (summable_nat_add_iff (r + 1)).mpr h
  refine (summable_matrix_mul_right hshift B).congr fun k ↦ ?_
  rw [Matrix.smul_mul, show k + (r + 1) = k + r + 1 by omega,
    show Z ^ (k + r + 1) = Z ^ k * Z ^ (r + 1) by rw [← pow_add, add_assoc],
    mul_assoc, ← hZB, ← pow_add]

/-- **Convergence equivalence for shifted matrix power series**: for any finite square real matrix
`Z` (without any invertibility assumption), any `c : ℕ → ℝ`, and any `s : ℕ`, `∑ c_k Z^k` is
summable if and only if `∑ c_{s+k} Z^k` is summable. -/
theorem summable_smul_pow_iff_summable_shifted (c : ℕ → ℝ) (s : ℕ) (Z : Matrix m m ℝ) :
    Summable (fun k : ℕ ↦ c k • Z ^ k) ↔ Summable (fun k : ℕ ↦ c (s + k) • Z ^ k) := by
  refine ⟨fun h ↦ ?_, fun hs ↦ ?_⟩
  · induction s with
    | zero => simpa only [zero_add] using h
    | succ s ih =>
      exact (summable_succ_smul_pow_of_summable (c := fun k ↦ c (s + k)) ih).congr fun k ↦ by
        rw [show s + (k + 1) = s + 1 + k by omega]
  · refine (summable_nat_add_iff s).mp ((summable_matrix_mul_left (Z ^ s) hs).congr fun k ↦ ?_)
    rw [Matrix.mul_smul, ← pow_add, add_comm s k]

/-- Direct `s = 2` specialization: the series defining `btdwSeries c Z` converges if and only if the
series defining `btdwShiftedSeries c 2 Z` converges. -/
theorem summable_btdwSeries_iff_summable_shifted_two (c : ℕ → ℝ) (Z : Matrix m m ℝ) :
    Summable (fun k : ℕ ↦ c k • Z ^ k) ↔ Summable (fun k : ℕ ↦ c (2 + k) • Z ^ k) :=
  summable_smul_pow_iff_summable_shifted c 2 Z
/-- Finite-prefix decomposition of `btdwSeries`: when `fun k ↦ c k • Z ^ k` is summable,
`btdwSeries c Z = (∑ k ∈ range s, c k • Z ^ k) + Z ^ s * btdwShiftedSeries c s Z`. -/
theorem btdwSeries_eq_sum_range_add_pow_mul_btdwShiftedSeries {c : ℕ → ℝ} (s : ℕ)
    {Z : Matrix m m ℝ} (hsum : Summable fun k : ℕ ↦ c k • Z ^ k) :
    btdwSeries c Z = (∑ k ∈ range s, c k • Z ^ k) + Z ^ s * btdwShiftedSeries c s Z := by
  have hs := (summable_smul_pow_iff_summable_shifted c s Z).mp hsum
  rw [btdwSeries_def, ← hsum.sum_add_tsum_nat_add s]; congr 1
  rw [btdwShiftedSeries_def, ← tsum_matrix_mul_left (Z ^ s) hs]
  exact tsum_congr fun k ↦ by rw [Matrix.mul_smul, ← pow_add, add_comm k s]

end MatrixSeries

/-! ### 2. General Walk-Function Generating Series and Node Centrality -/

section WalkGeneratingSeries
variable {V : Type*} [Fintype V]

/-- The backtrack-downweighted walk generating series `∑' k : ℕ, c k • D.backtrackWalkMatrix θ k`
associated with length-downweighting coefficients `c : ℕ → ℝ` and backtrack weight `θ : ℝ`. -/
noncomputable def btdwGenFun (D : Digraph V) (c : ℕ → ℝ) (θ : ℝ) : Matrix V V ℝ :=
  ∑' k : ℕ, c k • D.backtrackWalkMatrix θ k
/-- Definitional unfolding of `BTDW.btdwGenFun`. -/
lemma btdwGenFun_def (D : Digraph V) (c : ℕ → ℝ) (θ : ℝ) :
    btdwGenFun D c θ = ∑' k : ℕ, c k • D.backtrackWalkMatrix θ k := rfl

/-- `fun k ↦ c k • D.backtrackWalkMatrix θ k` is summable in `Matrix V V ℝ` if and only if every
`(i, j)` entry series `fun k ↦ c k * D.backtrackWalkMatrix θ k i j` is summable in `ℝ`. -/
theorem summable_btdwGenFun_iff_forall_entry (D : Digraph V) (c : ℕ → ℝ) (θ : ℝ) :
    Summable (fun k : ℕ ↦ c k • D.backtrackWalkMatrix θ k) ↔
      ∀ i j : V, Summable fun k : ℕ ↦ c k * D.backtrackWalkMatrix θ k i j := summable_matrix_iff _
/-- Entrywise evaluation of `BTDW.btdwGenFun` when the walk series is summable. -/
theorem btdwGenFun_apply {D : Digraph V} {c : ℕ → ℝ} {θ : ℝ}
    (hsum : Summable fun k : ℕ ↦ c k • D.backtrackWalkMatrix θ k) (i j : V) :
    btdwGenFun D c θ i j = ∑' k : ℕ, c k * D.backtrackWalkMatrix θ k i j :=
  tsum_matrix_apply hsum i j
/-- Converse-transpose duality: `btdwGenFun D.reverse c θ` equals `(btdwGenFun D c θ)ᵀ`. -/
@[simp] theorem btdwGenFun_reverse (D : Digraph V) (c : ℕ → ℝ) (θ : ℝ) :
    btdwGenFun D.reverse c θ = (btdwGenFun D c θ)ᵀ := by
  rw [btdwGenFun_def, btdwGenFun_def, Matrix.transpose_tsum]; exact tsum_congr fun k ↦ by simp
/-- For geometric weights `c k = α ^ k`, `btdwGenFun` recovers `BTDW.btdwResolvent`. -/
theorem btdwGenFun_pow_eq_btdwResolvent (D : Digraph V) (θ α : ℝ) :
    btdwGenFun D (fun k ↦ α ^ k) θ = btdwResolvent D θ α := by
  rw [btdwGenFun_def, btdwResolvent_def]
/-- At `θ = 1`, `btdwGenFun D c 1` reduces to `btdwSeries c (D.adjMatrix ℝ)`. -/
theorem btdwGenFun_one_weight_eq_btdwSeries [DecidableEq V] (D : Digraph V) (c : ℕ → ℝ) :
    btdwGenFun D c 1 = btdwSeries c (D.adjMatrix ℝ) := by
  rw [btdwGenFun_def, btdwSeries_def]
  exact tsum_congr fun k ↦ by rw [Digraph.backtrackWalkMatrix_one_weight]

/-- Node centrality vector `btdwGenFun D c θ *ᵥ 1` obtained by applying `btdwGenFun D c θ` to `1`.
-/
noncomputable def btdwGenCentrality (D : Digraph V) (c : ℕ → ℝ) (θ : ℝ) : V → ℝ :=
  btdwGenFun D c θ *ᵥ 1
/-- Definitional unfolding of `BTDW.btdwGenCentrality`. -/
lemma btdwGenCentrality_def (D : Digraph V) (c : ℕ → ℝ) (θ : ℝ) :
    btdwGenCentrality D c θ = btdwGenFun D c θ *ᵥ 1 := rfl
/-- Coordinatewise evaluation of `BTDW.btdwGenCentrality` as row sums of `btdwGenFun D c θ`. -/
@[simp, grind =] theorem btdwGenCentrality_apply (D : Digraph V) (c : ℕ → ℝ) (θ : ℝ) (i : V) :
    btdwGenCentrality D c θ i = ∑ j : V, btdwGenFun D c θ i j := by
  simp [btdwGenCentrality_def, Matrix.mulVec, dotProduct]
/-- Series expansion of `btdwGenCentrality D c θ i` when the walk series is summable. -/
theorem btdwGenCentrality_apply_of_summable {D : Digraph V} {c : ℕ → ℝ} {θ : ℝ}
    (hsum : Summable fun k : ℕ ↦ c k • D.backtrackWalkMatrix θ k) (i : V) :
    btdwGenCentrality D c θ i = ∑' k : ℕ, ∑ j : V, c k * D.backtrackWalkMatrix θ k i j := by
  have hentry := (summable_btdwGenFun_iff_forall_entry D c θ).mp hsum i
  rw [btdwGenCentrality_apply, (Summable.tsum_finsetSum fun j _ ↦ hentry j)]
  exact sum_congr rfl fun j _ ↦ btdwGenFun_apply hsum i j
/-- For geometric weights `c k = α ^ k` inside the summable regime, `btdwGenCentrality` coincides
with `BTDW.btdwKatzCentrality`. -/
theorem btdwGenCentrality_pow_eq_btdwKatzCentrality {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    btdwGenCentrality D (fun k ↦ α ^ k) θ = btdwKatzCentrality D θ α := by
  rw [btdwGenCentrality_def, btdwGenFun_pow_eq_btdwResolvent,
    btdwKatzCentrality_eq_btdwResolvent_mulVec_one hsum]

end WalkGeneratingSeries

/-! ### 3. Companion Block Matrix $Z$, Modified Square $\widetilde{Z}$, and Block Identities -/

section BlockProjectorDefs
variable (V R : Type*) [DecidableEq V] [Zero R] [One R]

/-- Top-block row projector `[I, 0, 0] : Matrix V (Fin 3 × V) R` extracting block row `0`. -/
def btdwTopProj : Matrix V (Fin 3 × V) R :=
  Matrix.of fun u x ↦ if x.1 = 0 then (1 : Matrix V V R) u x.2 else 0
/-- Definitional unfolding of `BTDW.btdwTopProj`. -/
lemma btdwTopProj_def :
    btdwTopProj V R = Matrix.of fun u x ↦ if x.1 = 0 then (1 : Matrix V V R) u x.2 else 0 := rfl
/-- Entrywise evaluation of `BTDW.btdwTopProj`. -/
@[simp, grind =] theorem btdwTopProj_apply (u : V) (x : Fin 3 × V) :
    btdwTopProj V R u x = if x.1 = 0 then (1 : Matrix V V R) u x.2 else 0 := rfl

/-- Bottom-block row projector `[0, 0, I] : Matrix V (Fin 3 × V) R` extracting block row `2`. -/
def btdwLeftProj : Matrix V (Fin 3 × V) R :=
  Matrix.of fun u x ↦ if x.1 = 2 then (1 : Matrix V V R) u x.2 else 0
/-- Definitional unfolding of `BTDW.btdwLeftProj`. -/
lemma btdwLeftProj_def :
    btdwLeftProj V R = Matrix.of fun u x ↦ if x.1 = 2 then (1 : Matrix V V R) u x.2 else 0 := rfl
/-- Entrywise evaluation of `BTDW.btdwLeftProj`. -/
@[simp, grind =] theorem btdwLeftProj_apply (u : V) (x : Fin 3 × V) :
    btdwLeftProj V R u x = if x.1 = 2 then (1 : Matrix V V R) u x.2 else 0 := rfl

/-- Bottom-block column injection `[0; 0; I] : Matrix (Fin 3 × V) V R` into block row `2`. -/
def btdwRightInj : Matrix (Fin 3 × V) V R :=
  Matrix.of fun x v ↦ if x.1 = 2 then (1 : Matrix V V R) x.2 v else 0
/-- Definitional unfolding of `BTDW.btdwRightInj`. -/
lemma btdwRightInj_def :
    btdwRightInj V R = Matrix.of fun x v ↦ if x.1 = 2 then (1 : Matrix V V R) x.2 v else 0 := rfl
/-- Entrywise evaluation of `BTDW.btdwRightInj`. -/
@[simp, grind =] theorem btdwRightInj_apply (x : Fin 3 × V) (v : V) :
    btdwRightInj V R x v = if x.1 = 2 then (1 : Matrix V V R) x.2 v else 0 := rfl

end BlockProjectorDefs

section CompanionBlockAlgebra
variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp] theorem btdwTopProj_mul_apply {N R : Type*} [Semiring R]
    (M : Matrix (Fin 3 × V) N R) (u : V) (j : N) : (btdwTopProj V R * M) u j = M (0, u) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]; simp [Matrix.one_apply]
@[simp] theorem btdwLeftProj_mul_apply {N R : Type*} [Semiring R]
    (M : Matrix (Fin 3 × V) N R) (u : V) (j : N) : (btdwLeftProj V R * M) u j = M (2, u) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]; simp [Matrix.one_apply]
@[simp] theorem mul_btdwRightInj_apply {M' R : Type*} [Semiring R]
    (M : Matrix M' (Fin 3 × V) R) (i : M') (v : V) : (M * btdwRightInj V R) i v = M i (2, v) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]; simp [Matrix.one_apply]
@[simp] theorem btdwLeftProj_mul_btdwRightInj (R : Type*) [Semiring R] :
    btdwLeftProj V R * btdwRightInj V R = 1 := by ext u v; simp
@[simp] theorem btdwTopProj_mul_btdwRightInj (R : Type*) [Semiring R] :
    btdwTopProj V R * btdwRightInj V R = 0 := by ext u v; simp
/-- Extracting entry `(u, v)` after sandwiching `X` between `btdwLeftProj` and `btdwRightInj`
evaluates the `(2, 2)` block entry `X (2, u) (2, v)`. -/
theorem btdwLeftProj_mul_mul_btdwRightInj_apply {R : Type*} [Semiring R]
    (X : Matrix (Fin 3 × V) (Fin 3 × V) R) (u v : V) :
    (btdwLeftProj V R * X * btdwRightInj V R) u v = X (2, u) (2, v) := by
  rw [mul_btdwRightInj_apply, btdwLeftProj_mul_apply]

/-- The `3 × 1` initial walk-triple block matrix `[I; A; A ^ 2 - (1 - θ) • Δ]` on `Fin 3 × V`. -/
noncomputable def btdwInitTriple (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    Matrix (Fin 3 × V) V R :=
  Matrix.of fun x v ↦
    match x.1.1 with
    | 0 => (1 : Matrix V V R) x.2 v
    | 1 => D.adjMatrix R x.2 v
    | _ => (D.adjMatrix R ^ 2 - (1 - θ) • D.returnDegMatrix R) x.2 v
/-- Definitional unfolding of `BTDW.btdwInitTriple`. -/
lemma btdwInitTriple_def (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    btdwInitTriple D θ =
      Matrix.of fun x v ↦
        match x.1.1 with
        | 0 => (1 : Matrix V V R) x.2 v
        | 1 => D.adjMatrix R x.2 v
        | _ => (D.adjMatrix R ^ 2 - (1 - θ) • D.returnDegMatrix R) x.2 v := rfl
/-- Entrywise evaluation of `BTDW.btdwInitTriple`. -/
@[simp, grind =] theorem btdwInitTriple_apply (D : Digraph V) {R : Type*} [CommRing R] (θ : R)
    (x : Fin 3 × V) (v : V) :
    btdwInitTriple D θ x v =
      match x.1.1 with
      | 0 => (1 : Matrix V V R) x.2 v
      | 1 => D.adjMatrix R x.2 v
      | _ => (D.adjMatrix R ^ 2 - (1 - θ) • D.returnDegMatrix R) x.2 v := rfl

/-- At `k = 0`, `btdwStateCol D θ 0` coincides with `btdwInitTriple D θ`. -/
@[simp] theorem btdwStateCol_zero (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    btdwStateCol D θ 0 = btdwInitTriple D θ := by
  ext ⟨a, u⟩ v; rw [btdwStateCol_apply, zero_add, btdwInitTriple_apply]
  fin_cases a
  · change D.backtrackWalkMatrix θ 0 u v = _; rw [Digraph.backtrackWalkMatrix_zero]; rfl
  · change D.backtrackWalkMatrix θ 1 u v = _; rw [Digraph.backtrackWalkMatrix_one]; rfl
  · change D.backtrackWalkMatrix θ 2 u v = _; rw [Digraph.backtrackWalkMatrix_two]; rfl

@[simp] theorem btdwTopProj_mul_btdwStateCol (D : Digraph V) {R : Type*} [CommRing R] (θ : R)
    (k : ℕ) : btdwTopProj V R * btdwStateCol D θ k = D.backtrackWalkMatrix θ k := by
  ext u v; rw [btdwTopProj_mul_apply, btdwStateCol_apply, Fin.val_zero, add_zero]
@[simp] theorem btdwLeftProj_mul_btdwStateCol (D : Digraph V) {R : Type*} [CommRing R] (θ : R)
    (k : ℕ) : btdwLeftProj V R * btdwStateCol D θ k = D.backtrackWalkMatrix θ (k + 2) := by
  ext u v; rw [btdwLeftProj_mul_apply, btdwStateCol_apply, Fin.val_two]
@[simp] theorem btdwTopProj_mul_btdwInitTriple (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    btdwTopProj V R * btdwInitTriple D θ = 1 := by
  rw [← btdwStateCol_zero, btdwTopProj_mul_btdwStateCol, Digraph.backtrackWalkMatrix_zero]
@[simp] theorem btdwLeftProj_mul_btdwInitTriple (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    btdwLeftProj V R * btdwInitTriple D θ =
      D.adjMatrix R ^ 2 - (1 - θ) • D.returnDegMatrix R := by
  rw [← btdwStateCol_zero, btdwLeftProj_mul_btdwStateCol, zero_add,
    Digraph.backtrackWalkMatrix_two]

private lemma btdwBlockMatrix_mul_block_apply (D : Digraph V) {N R : Type*} [CommRing R]
    (θ : R) (M : Matrix (Fin 3 × V) N R) (a : Fin 3) (u : V) (j : N) :
    (btdwBlockMatrix D θ * M) (a, u) j =
      match a.1 with
      | 0 => M (1, u) j
      | 1 => M (2, u) j
      | _ =>
        ((D.adjMatrix R * Matrix.of (fun (w : V) (k : N) ↦ M (2, w) k) +
          (1 - θ) • (((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) *
            Matrix.of (fun (w : V) (k : N) ↦ M (1, w) k)) -
          (1 - θ) ^ 2 • ((D.adjMatrix R - D.recipAdjMatrix R) *
            Matrix.of (fun (w : V) (k : N) ↦ M (0, w) k))) : Matrix V N R) u j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases a
  · simp [btdwBlockMatrix_apply, Matrix.one_apply]
  · simp [btdwBlockMatrix_apply, Matrix.one_apply]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hrhs : ((D.adjMatrix R * Matrix.of (fun (w : V) (k : N) ↦ M (2, w) k) +
        (1 - θ) • (((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) *
          Matrix.of (fun (w : V) (k : N) ↦ M (1, w) k)) -
        (1 - θ) ^ 2 • ((D.adjMatrix R - D.recipAdjMatrix R) *
          Matrix.of (fun (w : V) (k : N) ↦ M (0, w) k))) : Matrix V N R) u j =
      ∑ x : V, (D.adjMatrix R u x * M (2, x) j +
        (1 - θ) * (((1 - θ) * (1 : Matrix V V R) u x - D.returnDegMatrix R u x) * M (1, x) j) -
        (1 - θ) ^ 2 * ((D.adjMatrix R u x - D.recipAdjMatrix R u x) * M (0, x) j)) := by
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.of_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    dsimp only
    rw [hrhs]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [Fin.isValue, btdwBlockMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

/-- **Companion power-iteration identity**: for every `k : ℕ` and any `θ` in a commutative ring
`R`, `(btdwBlockMatrix D θ ^ k) * btdwInitTriple D θ = btdwStateCol D θ k`. -/
theorem btdwBlockMatrix_pow_mul_btdwInitTriple (D : Digraph V) {R : Type*} [CommRing R]
    (θ : R) (k : ℕ) : btdwBlockMatrix D θ ^ k * btdwInitTriple D θ = btdwStateCol D θ k := by
  rw [← btdwStateCol_zero, ← btdwStateCol_eq_pow_mul]
/-- Extracting block row `0` via `btdwTopProj` recovers `D.backtrackWalkMatrix θ k`. -/
theorem btdwTopProj_mul_btdwBlockMatrix_pow_mul_btdwInitTriple (D : Digraph V) {R : Type*}
    [CommRing R] (θ : R) (k : ℕ) :
    btdwTopProj V R * btdwBlockMatrix D θ ^ k * btdwInitTriple D θ =
      D.backtrackWalkMatrix θ k := by
  rw [Matrix.mul_assoc, btdwBlockMatrix_pow_mul_btdwInitTriple, btdwTopProj_mul_btdwStateCol]
/-- Extracting block row `2` via `btdwLeftProj` yields `D.backtrackWalkMatrix θ (k + 2)`. -/
theorem btdwLeftProj_mul_btdwBlockMatrix_pow_mul_btdwInitTriple (D : Digraph V) {R : Type*}
    [CommRing R] (θ : R) (k : ℕ) :
    btdwLeftProj V R * btdwBlockMatrix D θ ^ k * btdwInitTriple D θ =
      D.backtrackWalkMatrix θ (k + 2) := by
  rw [Matrix.mul_assoc, btdwBlockMatrix_pow_mul_btdwInitTriple, btdwLeftProj_mul_btdwStateCol]

/-- The modified square companion matrix
`btdwBlockMatrix D θ ^ 2 - (1 - θ) ^ 2 • (btdwRightInj V R * btdwLeftProj V R)` subtracting
`(1 - θ) ^ 2 • I` from the `(2, 2)` block of `Z ^ 2`. -/
noncomputable def btdwTildeMatrix (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    Matrix (Fin 3 × V) (Fin 3 × V) R :=
  btdwBlockMatrix D θ ^ 2 - (1 - θ) ^ 2 • (btdwRightInj V R * btdwLeftProj V R)
/-- Definitional unfolding of `BTDW.btdwTildeMatrix`. -/
lemma btdwTildeMatrix_def (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    btdwTildeMatrix D θ =
      btdwBlockMatrix D θ ^ 2 - (1 - θ) ^ 2 • (btdwRightInj V R * btdwLeftProj V R) := rfl

private lemma btdwBlockMatrix_mul_btdwRightInj_apply (D : Digraph V) {R : Type*} [CommRing R]
    (θ : R) (a : Fin 3) (u v : V) :
    (btdwBlockMatrix D θ * btdwRightInj V R) (a, u) v =
      match a.1 with
      | 0 => 0
      | 1 => (1 : Matrix V V R) u v
      | _ => D.adjMatrix R u v := by
  rw [mul_btdwRightInj_apply]; fin_cases a <;> simp [btdwBlockMatrix_apply]

/-- Evaluating the `(2, 2)` block of `btdwBlockMatrix D θ` gives `D.adjMatrix R`. -/
@[simp] theorem btdwLeftProj_mul_btdwBlockMatrix_mul_btdwRightInj (D : Digraph V) {R : Type*}
    [CommRing R] (θ : R) :
    btdwLeftProj V R * btdwBlockMatrix D θ * btdwRightInj V R = D.adjMatrix R := by
  ext u v; rw [btdwLeftProj_mul_mul_btdwRightInj_apply, btdwBlockMatrix_apply]; rfl

/-- **Modified companion column identity**: multiplying `btdwTildeMatrix D θ` on the right by
`btdwRightInj V R` (`[0; 0; I]`) yields `btdwInitTriple D θ` over any commutative ring `R`. -/
theorem btdwTildeMatrix_mul_btdwRightInj (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    btdwTildeMatrix D θ * btdwRightInj V R = btdwInitTriple D θ := by
  rw [btdwTildeMatrix_def, Matrix.sub_mul, sq, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc,
    btdwLeftProj_mul_btdwRightInj, Matrix.mul_one]
  ext ⟨a, u⟩ v
  rw [Matrix.sub_apply, btdwBlockMatrix_mul_block_apply]
  have h0 : (Matrix.of fun w k ↦ (btdwBlockMatrix D θ * btdwRightInj V R) (0, w) k) = 0 := by
    ext w k; exact btdwBlockMatrix_mul_btdwRightInj_apply D θ 0 w k
  have h1 : (Matrix.of fun w k ↦ (btdwBlockMatrix D θ * btdwRightInj V R) (1, w) k) =
      (1 : Matrix V V R) := by
    ext w k; exact btdwBlockMatrix_mul_btdwRightInj_apply D θ 1 w k
  have h2 : (Matrix.of fun w k ↦ (btdwBlockMatrix D θ * btdwRightInj V R) (2, w) k) =
      D.adjMatrix R := by
    ext w k; exact btdwBlockMatrix_mul_btdwRightInj_apply D θ 2 w k
  fin_cases a
  · rw [btdwBlockMatrix_mul_btdwRightInj_apply]; simp [btdwInitTriple_apply, btdwRightInj_apply]
  · rw [btdwBlockMatrix_mul_btdwRightInj_apply]; simp [btdwInitTriple_apply, btdwRightInj_apply]
  · change ((D.adjMatrix R * Matrix.of (fun w k ↦
          (btdwBlockMatrix D θ * btdwRightInj V R) (2, w) k) +
        (1 - θ) • (((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) *
          Matrix.of (fun w k ↦ (btdwBlockMatrix D θ * btdwRightInj V R) (1, w) k)) -
        (1 - θ) ^ 2 • ((D.adjMatrix R - D.recipAdjMatrix R) *
          Matrix.of (fun w k ↦ (btdwBlockMatrix D θ * btdwRightInj V R) (0, w) k))) u v -
        ((1 - θ) ^ 2 • btdwRightInj V R) (2, u) v) =
      (D.adjMatrix R ^ 2 - (1 - θ) • D.returnDegMatrix R) u v
    rw [h0, h1, h2, Matrix.mul_zero, smul_zero, sub_zero, Matrix.mul_one, ← sq (D.adjMatrix R)]
    simp only [Matrix.smul_apply, btdwRightInj_apply, ↓reduceIte, Matrix.add_apply,
      Matrix.sub_apply, smul_eq_mul]
    ring

/-- For every `k : ℕ`, the `(2, 2)` block of `Z ^ (k + 2) - (1 - θ) ^ 2 • Z ^ k` equals
`D.backtrackWalkMatrix θ (k + 2)`. -/
theorem btdwLeftProj_mul_pow_sub_smul_pow_mul_btdwRightInj (D : Digraph V) {R : Type*}
    [CommRing R] (θ : R) (k : ℕ) :
    btdwLeftProj V R *
        (btdwBlockMatrix D θ ^ (k + 2) - (1 - θ) ^ 2 • btdwBlockMatrix D θ ^ k) *
        btdwRightInj V R =
      D.backtrackWalkMatrix θ (k + 2) := by
  let Z := btdwBlockMatrix D θ
  have hdiff : (Z ^ (k + 2) - (1 - θ) ^ 2 • Z ^ k) * btdwRightInj V R =
      Z ^ k * btdwInitTriple D θ := by
    calc (Z ^ (k + 2) - (1 - θ) ^ 2 • Z ^ k) * btdwRightInj V R
        = Z ^ k * (Z ^ 2 * btdwRightInj V R - (1 - θ) ^ 2 • btdwRightInj V R) := by
            rw [pow_add, Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_sub,
              Matrix.mul_smul]
      _ = Z ^ k * (btdwTildeMatrix D θ * btdwRightInj V R) := by
            rw [btdwTildeMatrix_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
              btdwLeftProj_mul_btdwRightInj, Matrix.mul_one]
      _ = Z ^ k * btdwInitTriple D θ := by rw [btdwTildeMatrix_mul_btdwRightInj]
  rw [Matrix.mul_assoc, hdiff, btdwBlockMatrix_pow_mul_btdwInitTriple,
    btdwLeftProj_mul_btdwStateCol]

end CompanionBlockAlgebra

/-! ### 4. Companion-Series Formulas for $\sum c_k Q_k$ -/

section CompanionGeneratingTheorem
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Summability of `fun k ↦ c k • btdwBlockMatrix D θ ^ k` implies summability of the shifted
walk series `fun k ↦ c k • D.backtrackWalkMatrix θ (k + m)` for every `m : ℕ`. -/
theorem summable_smul_backtrackWalkMatrix_add_of_summable_block {D : Digraph V} {c : ℕ → ℝ}
    {θ : ℝ} (hZ : Summable fun k : ℕ ↦ c k • btdwBlockMatrix D θ ^ k) (m : ℕ) :
    Summable fun k : ℕ ↦ c k • D.backtrackWalkMatrix θ (k + m) := by
  let Z := btdwBlockMatrix D θ
  have h1 := summable_matrix_mul_left (btdwTopProj V ℝ * Z ^ m) hZ
  refine (summable_matrix_mul_right h1 (btdwInitTriple D θ)).congr fun k ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (btdwTopProj V ℝ) (Z ^ m) (Z ^ k),
    ← pow_add, add_comm m k, btdwTopProj_mul_btdwBlockMatrix_pow_mul_btdwInitTriple]

/-- Summability of `fun k ↦ c k • btdwBlockMatrix D θ ^ k` implies summability of
`fun k ↦ c k • D.backtrackWalkMatrix θ k`. -/
theorem summable_btdwGenFun_of_summable_block {D : Digraph V} {c : ℕ → ℝ} {θ : ℝ}
    (hZ : Summable fun k : ℕ ↦ c k • btdwBlockMatrix D θ ^ k) :
    Summable fun k : ℕ ↦ c k • D.backtrackWalkMatrix θ k := by
  simpa only [add_zero] using summable_smul_backtrackWalkMatrix_add_of_summable_block hZ 0

/-- Full `3 × 1` block-series evaluation: when `fun k ↦ c k • btdwBlockMatrix D θ ^ k` is
summable, `btdwSeries c (btdwBlockMatrix D θ) * btdwInitTriple D θ` has block rows
`∑' k, c k • Q_k`, `∑' k, c k • Q_{k+1}`, and `∑' k, c k • Q_{k+2}`. -/
theorem btdwSeries_block_mul_btdwInitTriple {D : Digraph V} {c : ℕ → ℝ} {θ : ℝ}
    (hZ : Summable fun k : ℕ ↦ c k • btdwBlockMatrix D θ ^ k) :
    btdwSeries c (btdwBlockMatrix D θ) * btdwInitTriple D θ =
      Matrix.of fun x v ↦ (∑' k : ℕ, c k • D.backtrackWalkMatrix θ (k + x.1)) x.2 v := by
  rw [btdwSeries_def, ← tsum_matrix_mul_right hZ (btdwInitTriple D θ)]
  have hcongr : (fun k : ℕ ↦ c k • btdwBlockMatrix D θ ^ k * btdwInitTriple D θ) =
      fun k : ℕ ↦ c k • btdwStateCol D θ k := by
    ext k x v; rw [Matrix.smul_mul, btdwBlockMatrix_pow_mul_btdwInitTriple]
  rw [hcongr]
  have htriple : Summable fun k : ℕ ↦ c k • btdwStateCol D θ k :=
    hcongr ▸ summable_matrix_mul_right hZ (btdwInitTriple D θ)
  ext ⟨a, u⟩ v
  have hwalk := summable_smul_backtrackWalkMatrix_add_of_summable_block hZ a.1
  rw [tsum_matrix_apply htriple, Matrix.of_apply, tsum_matrix_apply hwalk]; rfl

/-- **Repaired companion-series formula for `btdwGenFun`**: whenever
`fun k ↦ c k • btdwBlockMatrix D θ ^ k` is summable, `btdwGenFun D c θ` equals
`btdwTopProj V ℝ * btdwSeries c (btdwBlockMatrix D θ) * btdwInitTriple D θ`. -/
theorem btdwGenFun_eq_topProj_mul_btdwSeries {D : Digraph V} {c : ℕ → ℝ} {θ : ℝ}
    (hZ : Summable fun k : ℕ ↦ c k • btdwBlockMatrix D θ ^ k) :
    btdwGenFun D c θ =
      btdwTopProj V ℝ * btdwSeries c (btdwBlockMatrix D θ) * btdwInitTriple D θ := by
  rw [Matrix.mul_assoc, btdwSeries_block_mul_btdwInitTriple hZ]
  ext u v; rw [btdwTopProj_mul_apply, Matrix.of_apply, Fin.val_zero, btdwGenFun_def]
  simp only [add_zero]

/-- **Shifted evaluation of the printed `[0, 0, I]` companion product**: whenever
`fun k ↦ c k • btdwBlockMatrix D θ ^ k` is summable, left-multiplying by `btdwLeftProj V ℝ`
evaluates to `∑' k : ℕ, c k • D.backtrackWalkMatrix θ (k + 2)`. -/
theorem leftProj_mul_btdwSeries_mul_btdwInitTriple {D : Digraph V} {c : ℕ → ℝ} {θ : ℝ}
    (hZ : Summable fun k : ℕ ↦ c k • btdwBlockMatrix D θ ^ k) :
    btdwLeftProj V ℝ * btdwSeries c (btdwBlockMatrix D θ) * btdwInitTriple D θ =
      ∑' k : ℕ, c k • D.backtrackWalkMatrix θ (k + 2) := by
  rw [Matrix.mul_assoc, btdwSeries_block_mul_btdwInitTriple hZ]
  ext u v; rw [btdwLeftProj_mul_apply, Matrix.of_apply, Fin.val_two]

/-- **Exact `(3, 3)`-block companion formula for `btdwGenFun`**: whenever
`fun k ↦ c k • btdwBlockMatrix D θ ^ k` is summable, `btdwGenFun D c θ` equals
`btdwLeftProj V ℝ * (btdwSeries c Z - (1 - θ) ^ 2 • btdwShiftedSeries c 2 Z) * btdwRightInj V ℝ`. -/
theorem btdwGenFun_eq_leftProj_sub_shifted_two {D : Digraph V} {c : ℕ → ℝ} {θ : ℝ}
    (hZ : Summable fun k : ℕ ↦ c k • btdwBlockMatrix D θ ^ k) :
    btdwGenFun D c θ =
      btdwLeftProj V ℝ *
        (btdwSeries c (btdwBlockMatrix D θ) -
          (1 - θ) ^ 2 • btdwShiftedSeries c 2 (btdwBlockMatrix D θ)) *
        btdwRightInj V ℝ := by
  let Z := btdwBlockMatrix D θ
  have hZ2 : Summable fun k : ℕ ↦ c (2 + k) • Z ^ k :=
    (summable_btdwSeries_iff_summable_shifted_two c Z).mp hZ
  have hQ : Summable fun k : ℕ ↦ c k • D.backtrackWalkMatrix θ k :=
    summable_btdwGenFun_of_summable_block hZ
  rw [btdwGenFun_def, ← hQ.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Digraph.backtrackWalkMatrix_zero,
    Digraph.backtrackWalkMatrix_one, btdwSeries_eq_sum_range_add_pow_mul_btdwShiftedSeries 2 hZ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one]
  have hsplit : btdwLeftProj V ℝ *
      ((c 0 • 1 + c 1 • Z + Z ^ 2 * btdwShiftedSeries c 2 Z) -
        (1 - θ) ^ 2 • btdwShiftedSeries c 2 Z) * btdwRightInj V ℝ =
      c 0 • (btdwLeftProj V ℝ * btdwRightInj V ℝ) +
        c 1 • (btdwLeftProj V ℝ * Z * btdwRightInj V ℝ) +
        btdwLeftProj V ℝ * (Z ^ 2 * btdwShiftedSeries c 2 Z -
          (1 - θ) ^ 2 • btdwShiftedSeries c 2 Z) * btdwRightInj V ℝ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]; abel
  rw [hsplit, btdwLeftProj_mul_btdwRightInj, btdwLeftProj_mul_btdwBlockMatrix_mul_btdwRightInj]
  congr 1
  have hs1 : Summable fun k : ℕ ↦ c (2 + k) • Z ^ (k + 2) :=
    (summable_matrix_mul_left (Z ^ 2) hZ2).congr fun k ↦ by
      rw [Matrix.mul_smul, ← pow_add, add_comm 2 k]
  have hs2 : Summable fun k : ℕ ↦ (1 - θ) ^ 2 • (c (2 + k) • Z ^ k) := hZ2.const_smul ((1 - θ) ^ 2)
  have htail : Z ^ 2 * btdwShiftedSeries c 2 Z - (1 - θ) ^ 2 • btdwShiftedSeries c 2 Z =
      ∑' k : ℕ, c (2 + k) • (Z ^ (k + 2) - (1 - θ) ^ 2 • Z ^ k) := by
    rw [btdwShiftedSeries_def, ← tsum_matrix_mul_left (Z ^ 2) hZ2,
      tsum_const_smul_matrix ((1 - θ) ^ 2) hZ2]
    have hm1 : (∑' k : ℕ, Z ^ 2 * (c (2 + k) • Z ^ k)) = ∑' k : ℕ, c (2 + k) • Z ^ (k + 2) :=
      tsum_congr fun k ↦ by rw [Matrix.mul_smul, ← pow_add, add_comm 2 k]
    rw [hm1, ← hs1.tsum_sub hs2]
    exact tsum_congr fun k ↦ by rw [smul_comm ((1 - θ) ^ 2), smul_sub]
  have hs_diff : Summable fun k : ℕ ↦ c (2 + k) • (Z ^ (k + 2) - (1 - θ) ^ 2 • Z ^ k) :=
    (hs1.sub hs2).congr fun k ↦ by rw [smul_comm ((1 - θ) ^ 2), smul_sub]
  rw [htail, ← tsum_matrix_mul_left (btdwLeftProj V ℝ) hs_diff,
    ← tsum_matrix_mul_right (summable_matrix_mul_left (btdwLeftProj V ℝ) hs_diff)
      (btdwRightInj V ℝ)]
  refine tsum_congr fun k ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, btdwLeftProj_mul_pow_sub_smul_pow_mul_btdwRightInj,
    add_comm k 2]

/-- Entrywise `(2, 2)`-block evaluation of `btdwGenFun D c θ`: whenever
`fun k ↦ c k • btdwBlockMatrix D θ ^ k` is summable, `btdwGenFun D c θ u v` equals the
`((2, u), (2, v))`-entry of `btdwSeries c Z - (1 - θ) ^ 2 • btdwShiftedSeries c 2 Z`. -/
theorem btdwGenFun_apply_eq_block22_sub_shifted_two {D : Digraph V} {c : ℕ → ℝ} {θ : ℝ}
    (hZ : Summable fun k : ℕ ↦ c k • btdwBlockMatrix D θ ^ k) (u v : V) :
    btdwGenFun D c θ u v =
      (btdwSeries c (btdwBlockMatrix D θ) -
        (1 - θ) ^ 2 • btdwShiftedSeries c 2 (btdwBlockMatrix D θ)) (2, u) (2, v) := by
  rw [btdwGenFun_eq_leftProj_sub_shifted_two hZ, btdwLeftProj_mul_mul_btdwRightInj_apply]

/-- Node centrality `btdwGenCentrality D c θ` computed via the `(3, 3)` block of
`btdwSeries c Z - (1 - θ) ^ 2 • btdwShiftedSeries c 2 Z` acting on `1`. -/
theorem btdwGenCentrality_eq_leftProj_sub_shifted_two_mulVec_one {D : Digraph V} {c : ℕ → ℝ}
    {θ : ℝ} (hZ : Summable fun k : ℕ ↦ c k • btdwBlockMatrix D θ ^ k) :
    btdwGenCentrality D c θ =
      (btdwLeftProj V ℝ *
        (btdwSeries c (btdwBlockMatrix D θ) -
          (1 - θ) ^ 2 • btdwShiftedSeries c 2 (btdwBlockMatrix D θ)) *
        btdwRightInj V ℝ) *ᵥ 1 := by
  rw [btdwGenCentrality_def, btdwGenFun_eq_leftProj_sub_shifted_two hZ]

end CompanionGeneratingTheorem

/-! ### 5. Exponential Generating Function, Third-Order Matrix ODE, and Erratum Witnesses -/

section ExponentialODE

section MatrixDerivHelpers

private lemma hasDerivAt_matrix_iff {m n : Type*} [Finite n] {F : ℝ → Matrix m n ℝ}
    {F' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ (i : m) (j : n), HasDerivAt (fun s : ℝ ↦ F s i j) (F' i j) t := by
  cases nonempty_fintype n
  change HasDerivAt (fun s : ℝ ↦ (fun i : m ↦ F s i)) (fun i : m ↦ F' i) t ↔ _
  rw [hasDerivAt_pi]; exact forall_congr' fun _ ↦ hasDerivAt_pi
private lemma deriv_eq_of_hasDerivAt_matrix {m n : Type*} {F : ℝ → Matrix m n ℝ}
    {F' : Matrix m n ℝ} {t : ℝ} (h : HasDerivAt F F' t) : deriv F t = F' := by
  rw [deriv, h.hasFDerivAt.fderiv]; simp
private lemma hasDerivAt_tsum_pow_div_factorial_smul {m n : Type*} [Finite n]
    (A : ℕ → Matrix m n ℝ)
    (hbound : ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ (k : ℕ) (i : m) (j : n), |A k i j| ≤ K * C ^ k)
    (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) • A k)
      (∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) • A (k + 1)) α := by
  obtain ⟨K, C, _, hC0, hA⟩ := hbound
  have hsum_at : ∀ (d : ℕ) (t : ℝ), Summable fun k : ℕ ↦
      (t ^ k / (k.factorial : ℝ)) • A (k + d) := fun d t ↦ by
    rw [summable_matrix_iff]; intro i j
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (|t| * C)).mul_left (K * C ^ d)) fun k ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    calc |t| ^ k / (k.factorial : ℝ) * |A (k + d) i j|
        ≤ |t| ^ k / (k.factorial : ℝ) * (K * C ^ (k + d)) :=
          mul_le_mul_of_nonneg_left (hA (k + d) i j)
            (div_nonneg (pow_nonneg (abs_nonneg t) k) (Nat.cast_nonneg _))
      _ = K * C ^ d * ((|t| * C) ^ k / (k.factorial : ℝ)) := by rw [pow_add, mul_pow]; ring
  rw [hasDerivAt_matrix_iff]; intro i j
  let g : ℕ → ℝ → ℝ := fun k t ↦ (t ^ k / (k.factorial : ℝ)) * A k i j
  let g' : ℕ → ℝ → ℝ := fun k t ↦ match k with
    | 0 => 0 | k + 1 => (t ^ k / (k.factorial : ℝ)) * A (k + 1) i j
  let s : Set ℝ := Set.Ioo (α - 1) (α + 1)
  have hα_mem : α ∈ s := ⟨by linarith, by linarith⟩
  let B : ℝ := |α| + 1
  have hB0 : 0 ≤ B := by positivity
  let u : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0 | k + 1 => K * C * ((B * C) ^ k / (k.factorial : ℝ))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (B * C)).mul_left (K * C)
  have hg_deriv : ∀ (k : ℕ) (y : ℝ), y ∈ s → HasDerivAt (g k) (g' k y) y := fun k y _ ↦ by
    cases k with
    | zero =>
      have hc : g 0 = fun _ ↦ A 0 i j := by ext z; simp [g]
      rw [hc]; exact hasDerivAt_const y (A 0 i j)
    | succ k =>
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ (k + 1)) ((k + 1 : ℝ) * y ^ k) y :=
        (hasDerivAt_pow (k + 1) y).congr_deriv (by simp)
      refine ((hp.div_const ((k + 1).factorial : ℝ)).mul_const (A (k + 1) i j)).congr_deriv ?_
      have hkne : (k + 1 : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        mul_div_mul_left (y ^ k) (k.factorial : ℝ) hkne]
  have hg'_bound : ∀ (k : ℕ) (y : ℝ), y ∈ s → ‖g' k y‖ ≤ u k := fun k y hy ↦ by
    cases k with
    | zero => simp [g', u]
    | succ k =>
      have hyB : |y| ≤ B := abs_le.mpr ⟨by linarith [hy.1, neg_abs_le α],
        by linarith [hy.2, le_abs_self α]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      calc |y| ^ k / (k.factorial : ℝ) * |A (k + 1) i j|
          ≤ B ^ k / (k.factorial : ℝ) * (K * C ^ (k + 1)) :=
            mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hyB k)
              (Nat.cast_nonneg _)) (hA (k + 1) i j) (abs_nonneg _)
              (div_nonneg (pow_nonneg hB0 k) (Nat.cast_nonneg _))
        _ = u (k + 1) := by dsimp only [u]; rw [pow_succ, mul_pow]; ring
  have hsum0 : ∀ t : ℝ, Summable fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) • A k :=
    fun t ↦ by simpa only [add_zero] using hsum_at 0 t
  have hg0 : Summable fun k : ℕ ↦ g k α := (summable_matrix_iff _).mp (hsum0 α) i j
  have htsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo hg_deriv
    hg'_bound hα_mem hg0 hα_mem
  have hfun : (fun z : ℝ ↦ (∑' k : ℕ, (z ^ k / (k.factorial : ℝ)) • A k) i j) =
      fun z : ℝ ↦ ∑' k : ℕ, g k z := funext fun z ↦ tsum_matrix_apply (hsum0 z) i j
  have hg'_sum : Summable fun k : ℕ ↦ g' k α := .of_norm_bounded hu_sum fun k ↦ hg'_bound k α hα_mem
  have hval : (∑' k : ℕ, g' k α) = (∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) • A (k + 1)) i j := by
    rw [hg'_sum.tsum_eq_zero_add]; simp only [g', zero_add]
    exact (tsum_matrix_apply (hsum_at 1 α) i j).symm
  rwa [hfun, ← hval]
private lemma hasDerivAt_matrix_mul {l m n : Type*} [Fintype m] [Finite n]
    {U : ℝ → Matrix l m ℝ} {U' : Matrix l m ℝ} {W : ℝ → Matrix m n ℝ} {W' : Matrix m n ℝ}
    {t : ℝ} (hU : HasDerivAt U U' t) (hW : HasDerivAt W W' t) :
    HasDerivAt (fun s : ℝ ↦ U s * W s) (U' * W t + U t * W') t := by
  rw [hasDerivAt_matrix_iff]; intro i j; simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun x _ ↦
    (hasDerivAt_matrix_iff.mp hU i x).mul (hasDerivAt_matrix_iff.mp hW x j)

end MatrixDerivHelpers

section GeneralMatrixExp
variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma matrix_pow_entry_bound (M : Matrix m m ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (k : ℕ) (i j : m), |(M ^ k) i j| ≤ R ^ k := by
  let S : ℝ := ∑ a : m, ∑ b : m, |M a b|
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hentry : ∀ a b : m, |M a b| ≤ S := fun a b ↦
    (single_le_sum (fun b' _ ↦ abs_nonneg (M a b')) (mem_univ b)).trans
      (single_le_sum (fun a' _ ↦ sum_nonneg fun b' _ ↦ abs_nonneg (M a' b')) (mem_univ a))
  let R : ℝ := (Fintype.card m : ℝ) * S + 1
  have hR0 : 0 ≤ R := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) zero_le_one
  refine ⟨R, hR0, fun k ↦ ?_⟩
  induction k with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    calc |∑ x : m, (M ^ k) i x * M x j|
        ≤ ∑ x : m, |(M ^ k) i x * M x j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : m, R ^ k * S := sum_le_sum fun x _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (ih i x) (hentry x j) (abs_nonneg _) (pow_nonneg hR0 k)
      _ = R ^ k * ((Fintype.card m : ℝ) * S) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm]
      _ ≤ R ^ (k + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (by dsimp only [R]; linarith) (pow_nonneg hR0 k)

/-- For every finite square real matrix `M` and `α : ℝ`, `fun k ↦ (α ^ k / k!) • M ^ k` is
unconditionally summable. -/
theorem summable_exp_smul_pow (M : Matrix m m ℝ) (α : ℝ) :
    Summable fun k : ℕ ↦ (α ^ k / (k.factorial : ℝ)) • M ^ k := by
  rw [summable_smul_pow_iff_forall_entry]
  obtain ⟨R, _, hbound⟩ := matrix_pow_entry_bound M
  intro i j
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|α| * R)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  calc |α| ^ k / (k.factorial : ℝ) * |(M ^ k) i j|
      ≤ |α| ^ k / (k.factorial : ℝ) * R ^ k :=
        mul_le_mul_of_nonneg_left (hbound k i j)
          (div_nonneg (pow_nonneg (abs_nonneg α) k) (Nat.cast_nonneg _))
    _ = (|α| * R) ^ k / (k.factorial : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]

/-- For every finite square real matrix `M` and `α : ℝ`, `btdwSeries (fun k ↦ α ^ k / k!) M`
coincides with `NormedSpace.exp (α • M)`. -/
theorem btdwSeries_exp_eq_exp (M : Matrix m m ℝ) (α : ℝ) :
    btdwSeries (fun k ↦ α ^ k / (k.factorial : ℝ)) M = NormedSpace.exp (α • M) := by
  rw [btdwSeries_def, congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix m m ℝ)) (α • M)]
  exact tsum_congr fun k ↦ by rw [smul_pow, smul_smul, div_eq_inv_mul]

private lemma hasDerivAt_exp_smul_matrix (M : Matrix m m ℝ) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • M)) (NormedSpace.exp (α • M) * M) α := by
  obtain ⟨R, hR0, hM⟩ := matrix_pow_entry_bound M
  have hfun : (fun t : ℝ ↦ NormedSpace.exp (t • M)) =
      fun t : ℝ ↦ ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) • M ^ k := by
    ext t i j; rw [← btdwSeries_exp_eq_exp, btdwSeries_def]
  have hd := hasDerivAt_tsum_pow_div_factorial_smul (fun k ↦ M ^ k)
    ⟨1, R, zero_le_one, hR0, fun k i j ↦ by simpa only [one_mul] using hM k i j⟩ α
  have hval : (∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) • M ^ (k + 1)) =
      NormedSpace.exp (α • M) * M := by
    rw [← btdwSeries_exp_eq_exp, btdwSeries_def,
      ← tsum_matrix_mul_right (summable_exp_smul_pow M α) M]
    exact tsum_congr fun k ↦ by rw [pow_succ, Matrix.smul_mul]
  rw [hfun, ← hval]; exact hd

/-- **Linear matrix ODE initial-value uniqueness**: if `Y : ℝ → Matrix m n ℝ` (`[Finite n]`)
satisfies `HasDerivAt Y (Z * Y t) t` for all `t : ℝ`, then
`Y α = NormedSpace.exp (α • Z) * Y 0` for all `α : ℝ`. -/
theorem eq_exp_mul_of_hasDerivAt_matrix {n : Type*} [Finite n] (Z : Matrix m m ℝ)
    (Y : ℝ → Matrix m n ℝ) (hY : ∀ t : ℝ, HasDerivAt Y (Z * Y t) t) (α : ℝ) :
    Y α = NormedSpace.exp (α • Z) * Y 0 := by
  let G : ℝ → Matrix m n ℝ := fun t ↦ NormedSpace.exp ((-t) • Z) * Y t
  have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • Z))
        (-(NormedSpace.exp ((-t) • Z) * Z)) t := by
      have h1 := hasDerivAt_exp_smul_matrix (-Z) t
      have hfn : (fun s : ℝ ↦ NormedSpace.exp (s • -Z)) =
          fun s : ℝ ↦ NormedSpace.exp ((-s) • Z) :=
        funext fun s ↦ by rw [smul_neg, neg_smul]
      have hdr : NormedSpace.exp (t • -Z) * -Z = -(NormedSpace.exp ((-t) • Z) * Z) := by
        rw [smul_neg, neg_smul, Matrix.mul_neg]
      rwa [hfn, hdr] at h1
    have hprod := hasDerivAt_matrix_mul hexp (hY t)
    have hzero : -(NormedSpace.exp ((-t) • Z) * Z) * Y t +
        NormedSpace.exp ((-t) • Z) * (Z * Y t) = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
    rwa [hzero] at hprod
  have hG_const : G α = G 0 := by
    ext i j
    have hij : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ G s i j) 0 t :=
      fun t ↦ hasDerivAt_matrix_iff.mp (hG_deriv t) i j
    exact is_const_of_deriv_eq_zero (fun t ↦ (hij t).differentiableAt)
      (fun t ↦ (hij t).deriv) α 0
  have hexp_inv : NormedSpace.exp (α • Z) * NormedSpace.exp ((-α) • Z) = 1 := by
    have hcomm : Commute (α • Z) ((-α) • Z) :=
      ((Commute.refl Z).smul_left α).smul_right (-α)
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc Y α
      = 1 * Y α := (Matrix.one_mul _).symm
    _ = (NormedSpace.exp (α • Z) * NormedSpace.exp ((-α) • Z)) * Y α := by rw [hexp_inv]
    _ = NormedSpace.exp (α • Z) * G α := by rw [Matrix.mul_assoc]
    _ = NormedSpace.exp (α • Z) * G 0 := by rw [hG_const]
    _ = NormedSpace.exp (α • Z) * Y 0 := by
          simp only [G, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

end GeneralMatrixExp

section BTDWExponential
variable {V : Type*} [Fintype V]

private lemma backtrackWalkMatrix_entry_bound (D : Digraph V) (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (u v : V), |D.backtrackWalkMatrix θ k u v| ≤ C ^ k := by
  classical
  obtain ⟨R, hR0, hA⟩ := matrix_pow_entry_bound (D.adjMatrix ℝ)
  have h1θ : 0 ≤ 1 + |θ| := add_nonneg zero_le_one (abs_nonneg θ)
  refine ⟨R * (1 + |θ|), mul_nonneg hR0 h1θ, fun k u v ↦ ?_⟩
  rw [Digraph.backtrackWalkMatrix_apply]
  have hcard : (Fintype.card (D.WalkOfLength k u v) : ℝ) ≤ R ^ k := by
    have hpow := hA k u v
    rw [D.adjMatrix_pow_apply ℝ k u v, Nat.abs_cast] at hpow; exact hpow
  calc |∑ p : D.WalkOfLength k u v, θ ^ p.1.backtrackCount|
      ≤ ∑ p : D.WalkOfLength k u v, |θ ^ p.1.backtrackCount| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : D.WalkOfLength k u v, (1 + |θ|) ^ k := sum_le_sum fun p _ ↦ by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg θ) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg θ])
            (p.1.backtrackCount_le_length.trans_eq p.2))
    _ = (Fintype.card (D.WalkOfLength k u v) : ℝ) * (1 + |θ|) ^ k := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ R ^ k * (1 + |θ|) ^ k := mul_le_mul_of_nonneg_right hcard (pow_nonneg h1θ k)
    _ = (R * (1 + |θ|)) ^ k := (mul_pow _ _ _).symm

/-- The exponential backtrack-downweighted walk generating function
`F(α) = ∑' k : ℕ, (α ^ k / k!) • D.backtrackWalkMatrix θ k`. -/
noncomputable def btdwExpFun (D : Digraph V) (θ α : ℝ) : Matrix V V ℝ :=
  ∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) • D.backtrackWalkMatrix θ k
/-- Definitional unfolding of `BTDW.btdwExpFun`. -/
lemma btdwExpFun_def (D : Digraph V) (θ α : ℝ) :
    btdwExpFun D θ α = ∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) • D.backtrackWalkMatrix θ k := rfl

/-- The `m`-th shifted exponential backtrack-downweighted walk series
`F_m(α) = ∑' k : ℕ, (α ^ k / k!) • D.backtrackWalkMatrix θ (k + m)`. -/
noncomputable def btdwExpDeriv (D : Digraph V) (θ : ℝ) (m : ℕ) (α : ℝ) : Matrix V V ℝ :=
  ∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) • D.backtrackWalkMatrix θ (k + m)
/-- Definitional unfolding of `BTDW.btdwExpDeriv`. -/
lemma btdwExpDeriv_def (D : Digraph V) (θ : ℝ) (m : ℕ) (α : ℝ) :
    btdwExpDeriv D θ m α =
      ∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) • D.backtrackWalkMatrix θ (k + m) := rfl
/-- At shift `m = 0`, `btdwExpDeriv D θ 0 α` agrees with `btdwExpFun D θ α`. -/
@[simp] theorem btdwExpDeriv_zero_order (D : Digraph V) (θ α : ℝ) :
    btdwExpDeriv D θ 0 α = btdwExpFun D θ α := by simp [btdwExpDeriv_def, btdwExpFun_def]
/-- `btdwExpFun D θ α` is `btdwGenFun` specialized to `c k = α ^ k / k!`. -/
theorem btdwExpFun_eq_btdwGenFun (D : Digraph V) (θ α : ℝ) :
    btdwExpFun D θ α = btdwGenFun D (fun k ↦ α ^ k / (k.factorial : ℝ)) θ := rfl

/-- Unconditional summability of `fun k ↦ (α ^ k / k!) • D.backtrackWalkMatrix θ (k + m)`. -/
theorem summable_btdwExpDeriv (D : Digraph V) (θ : ℝ) (m : ℕ) (α : ℝ) :
    Summable fun k : ℕ ↦ (α ^ k / (k.factorial : ℝ)) • D.backtrackWalkMatrix θ (k + m) := by
  obtain ⟨C, _, hQ⟩ := backtrackWalkMatrix_entry_bound D θ
  rw [summable_matrix_iff]; intro u v
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|α| * C)).mul_left (C ^ m)) fun k ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  calc |α| ^ k / (k.factorial : ℝ) * |D.backtrackWalkMatrix θ (k + m) u v|
      ≤ |α| ^ k / (k.factorial : ℝ) * C ^ (k + m) :=
        mul_le_mul_of_nonneg_left (hQ (k + m) u v)
          (div_nonneg (pow_nonneg (abs_nonneg α) k) (Nat.cast_nonneg _))
    _ = C ^ m * ((|α| * C) ^ k / (k.factorial : ℝ)) := by rw [pow_add, mul_pow]; ring

/-- Unconditional summability of `fun k ↦ (α ^ k / k!) • D.backtrackWalkMatrix θ k`. -/
theorem summable_btdwExpFun (D : Digraph V) (θ α : ℝ) :
    Summable fun k : ℕ ↦ (α ^ k / (k.factorial : ℝ)) • D.backtrackWalkMatrix θ k := by
  simpa only [add_zero] using summable_btdwExpDeriv D θ 0 α
/-- Unconditional entrywise evaluation of `BTDW.btdwExpDeriv`. -/
@[simp, grind =] theorem btdwExpDeriv_apply (D : Digraph V) (θ : ℝ) (m : ℕ) (α : ℝ) (u v : V) :
    btdwExpDeriv D θ m α u v =
      ∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) * D.backtrackWalkMatrix θ (k + m) u v :=
  tsum_matrix_apply (summable_btdwExpDeriv D θ m α) u v
/-- Unconditional entrywise evaluation of `BTDW.btdwExpFun`. -/
@[simp, grind =] theorem btdwExpFun_apply (D : Digraph V) (θ α : ℝ) (u v : V) :
    btdwExpFun D θ α u v =
      ∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) * D.backtrackWalkMatrix θ k u v := by
  simpa only [btdwExpDeriv_zero_order, add_zero] using btdwExpDeriv_apply D θ 0 α u v
/-- At `α = 0`, `btdwExpDeriv D θ m 0` evaluates to `D.backtrackWalkMatrix θ m`. -/
@[simp] theorem btdwExpDeriv_at_zero (D : Digraph V) (θ : ℝ) (m : ℕ) :
    btdwExpDeriv D θ m 0 = D.backtrackWalkMatrix θ m := by
  rw [btdwExpDeriv_def, tsum_eq_single 0]; · simp
  · intro k hk; simp [zero_pow hk]
/-- At `α = 0`, `btdwExpFun D θ 0` evaluates to `1`. -/
@[simp] theorem btdwExpFun_zero [DecidableEq V] (D : Digraph V) (θ : ℝ) :
    btdwExpFun D θ 0 = 1 := by
  rw [← btdwExpDeriv_zero_order, btdwExpDeriv_at_zero, Digraph.backtrackWalkMatrix_zero]
/-- At `α = 0` and order `m = 1`, `btdwExpDeriv D θ 1 0` equals `D.adjMatrix ℝ`. -/
theorem btdwExpDeriv_one_at_zero (D : Digraph V) (θ : ℝ) :
    btdwExpDeriv D θ 1 0 = D.adjMatrix ℝ := by
  rw [btdwExpDeriv_at_zero, Digraph.backtrackWalkMatrix_one]
/-- At `α = 0` and order `m = 2`, `btdwExpDeriv D θ 2 0` equals
`D.adjMatrix ℝ ^ 2 - (1 - θ) • D.returnDegMatrix ℝ`. -/
theorem btdwExpDeriv_two_at_zero [DecidableEq V] (D : Digraph V) (θ : ℝ) :
    btdwExpDeriv D θ 2 0 = D.adjMatrix ℝ ^ 2 - (1 - θ) • D.returnDegMatrix ℝ := by
  rw [btdwExpDeriv_at_zero, Digraph.backtrackWalkMatrix_two]
/-- Converse-transpose duality for `BTDW.btdwExpFun`. -/
@[simp] theorem btdwExpFun_reverse (D : Digraph V) (θ α : ℝ) :
    btdwExpFun D.reverse θ α = (btdwExpFun D θ α)ᵀ := btdwGenFun_reverse D _ θ
/-- Converse-transpose duality for `BTDW.btdwExpDeriv`. -/
@[simp] theorem btdwExpDeriv_reverse (D : Digraph V) (θ : ℝ) (m : ℕ) (α : ℝ) :
    btdwExpDeriv D.reverse θ m α = (btdwExpDeriv D θ m α)ᵀ := by
  rw [btdwExpDeriv_def, btdwExpDeriv_def, Matrix.transpose_tsum]; exact tsum_congr fun k ↦ by simp
/-- At `θ = 1`, `btdwExpFun D 1 α` reduces to `NormedSpace.exp (α • D.adjMatrix ℝ)`. -/
theorem btdwExpFun_one_left [DecidableEq V] (D : Digraph V) (α : ℝ) :
    btdwExpFun D 1 α = NormedSpace.exp (α • D.adjMatrix ℝ) := by
  rw [btdwExpFun_eq_btdwGenFun, btdwGenFun_one_weight_eq_btdwSeries, btdwSeries_exp_eq_exp]

/-- **Term-by-term differentiation of `btdwExpDeriv`**: for every finite digraph `D`, weight
`θ : ℝ`, order `m : ℕ`, and parameter `α : ℝ`, `btdwExpDeriv D θ m` has derivative
`btdwExpDeriv D θ (m + 1) α` at `α`. -/
theorem hasDerivAt_btdwExpDeriv (D : Digraph V) (θ : ℝ) (m : ℕ) (α : ℝ) :
    HasDerivAt (btdwExpDeriv D θ m) (btdwExpDeriv D θ (m + 1) α) α := by
  obtain ⟨C, hC0, hQ⟩ := backtrackWalkMatrix_entry_bound D θ
  have hd := hasDerivAt_tsum_pow_div_factorial_smul
    (fun k ↦ D.backtrackWalkMatrix θ (k + m))
    ⟨C ^ m, C, pow_nonneg hC0 m, hC0, fun k u v ↦ by
      simpa only [pow_add, mul_comm (C ^ m)] using hQ (k + m) u v⟩ α
  have hval : (∑' k : ℕ, (α ^ k / (k.factorial : ℝ)) • D.backtrackWalkMatrix θ (k + 1 + m)) =
      btdwExpDeriv D θ (m + 1) α := by
    rw [btdwExpDeriv_def]; exact tsum_congr fun k ↦ by rw [show k + 1 + m = k + (m + 1) by omega]
  rwa [hval] at hd

/-- `btdwExpFun D θ` is differentiable everywhere with derivative `btdwExpDeriv D θ 1 α` at `α`. -/
theorem hasDerivAt_btdwExpFun (D : Digraph V) (θ α : ℝ) :
    HasDerivAt (btdwExpFun D θ) (btdwExpDeriv D θ 1 α) α := by
  have hd := hasDerivAt_btdwExpDeriv D θ 0 α
  rwa [show btdwExpDeriv D θ 0 = btdwExpFun D θ from funext (btdwExpDeriv_zero_order D θ)] at hd

/-- Functional `deriv` identity: `deriv (btdwExpDeriv D θ m) = btdwExpDeriv D θ (m + 1)`. -/
@[simp] theorem deriv_btdwExpDeriv (D : Digraph V) (θ : ℝ) (m : ℕ) :
    deriv (btdwExpDeriv D θ m) = btdwExpDeriv D θ (m + 1) :=
  funext fun α ↦ deriv_eq_of_hasDerivAt_matrix (hasDerivAt_btdwExpDeriv D θ m α)

/-- Iterated `deriv` characterization: `(deriv^[m] (btdwExpFun D θ)) = btdwExpDeriv D θ m`. -/
theorem deriv_iterate_btdwExpFun (D : Digraph V) (θ : ℝ) (m : ℕ) :
    deriv^[m] (btdwExpFun D θ) = btdwExpDeriv D θ m := by
  induction m with
  | zero => exact (funext (btdwExpDeriv_zero_order D θ)).symm
  | succ m ih => rw [Function.iterate_succ_apply', ih, deriv_btdwExpDeriv]

/-- The `3 × 1` block state matrix `[F(α); F'(α); F''(α)]` on `Fin 3 × V` for the first-order
companion ODE of `btdwExpFun`. -/
noncomputable def btdwExpTriple (D : Digraph V) (θ α : ℝ) : Matrix (Fin 3 × V) V ℝ :=
  Matrix.of fun x v ↦ btdwExpDeriv D θ x.1 α x.2 v
/-- Definitional unfolding of `BTDW.btdwExpTriple`. -/
lemma btdwExpTriple_def (D : Digraph V) (θ α : ℝ) :
    btdwExpTriple D θ α = Matrix.of fun x v ↦ btdwExpDeriv D θ x.1 α x.2 v := rfl
/-- Entrywise evaluation of `BTDW.btdwExpTriple`. -/
@[simp, grind =] theorem btdwExpTriple_apply (D : Digraph V) (θ α : ℝ) (x : Fin 3 × V) (v : V) :
    btdwExpTriple D θ α x v = btdwExpDeriv D θ x.1 α x.2 v := rfl

section DecidableExponential
variable [DecidableEq V]

/-- **Left linear recurrence for `btdwExpDeriv`**: for every `m : ℕ` and `θ, α : ℝ`,
`F_{m+3}(α) = A F_{m+2}(α) + (1 - θ) • (((1 - θ) • I - Δ) F_{m+1}(α))`
`- (1 - θ) ^ 2 • ((A - S) F_m(α))`. -/
theorem btdwExpDeriv_add_three_left (D : Digraph V) (θ : ℝ) (m : ℕ) (α : ℝ) :
    btdwExpDeriv D θ (m + 3) α =
      D.adjMatrix ℝ * btdwExpDeriv D θ (m + 2) α +
        (1 - θ) • (((1 - θ) • (1 : Matrix V V ℝ) - D.returnDegMatrix ℝ) *
          btdwExpDeriv D θ (m + 1) α) -
        (1 - θ) ^ 2 • ((D.adjMatrix ℝ - D.recipAdjMatrix ℝ) * btdwExpDeriv D θ m α) := by
  let A := D.adjMatrix ℝ
  let B := (1 - θ) • (1 : Matrix V V ℝ) - D.returnDegMatrix ℝ
  let E := D.adjMatrix ℝ - D.recipAdjMatrix ℝ
  have hs0 := summable_btdwExpDeriv D θ m α
  have hs1 := summable_btdwExpDeriv D θ (m + 1) α
  have hs2 := summable_btdwExpDeriv D θ (m + 2) α
  have hsA : Summable fun k : ℕ ↦ A * ((α ^ k / (k.factorial : ℝ)) •
      D.backtrackWalkMatrix θ (k + (m + 2))) := summable_matrix_mul_left A hs2
  have hsB : Summable fun k : ℕ ↦ (1 - θ) • (B * ((α ^ k / (k.factorial : ℝ)) •
      D.backtrackWalkMatrix θ (k + (m + 1)))) :=
    (summable_matrix_mul_left B hs1).const_smul (1 - θ)
  have hsE : Summable fun k : ℕ ↦ (1 - θ) ^ 2 • (E * ((α ^ k / (k.factorial : ℝ)) •
      D.backtrackWalkMatrix θ (k + m))) :=
    (summable_matrix_mul_left E hs0).const_smul ((1 - θ) ^ 2)
  change btdwExpDeriv D θ (m + 3) α =
    A * btdwExpDeriv D θ (m + 2) α + (1 - θ) • (B * btdwExpDeriv D θ (m + 1) α) -
      (1 - θ) ^ 2 • (E * btdwExpDeriv D θ m α)
  rw [btdwExpDeriv_def D θ (m + 2), ← tsum_matrix_mul_left A hs2,
    btdwExpDeriv_def D θ (m + 1), ← tsum_matrix_mul_left B hs1,
    tsum_const_smul_matrix (1 - θ) (summable_matrix_mul_left B hs1),
    btdwExpDeriv_def D θ m, ← tsum_matrix_mul_left E hs0,
    tsum_const_smul_matrix ((1 - θ) ^ 2) (summable_matrix_mul_left E hs0),
    ← hsA.tsum_add hsB, ← (hsA.add hsB).tsum_sub hsE, btdwExpDeriv_def]
  refine tsum_congr fun k ↦ ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_comm (1 - θ),
    smul_comm ((1 - θ) ^ 2), show k + (m + 3) = k + m + 3 by omega,
    show k + (m + 2) = k + m + 2 by omega, show k + (m + 1) = k + m + 1 by omega,
    D.backtrackWalkMatrix_add_three_left θ (k + m), smul_sub, smul_add]

/-- **Right linear recurrence for `btdwExpDeriv`**: derived from `btdwExpDeriv_add_three_left` on
`D.reverse` via matrix transposition. -/
theorem btdwExpDeriv_add_three_right (D : Digraph V) (θ : ℝ) (m : ℕ) (α : ℝ) :
    btdwExpDeriv D θ (m + 3) α =
      btdwExpDeriv D θ (m + 2) α * D.adjMatrix ℝ +
        (1 - θ) • (btdwExpDeriv D θ (m + 1) α *
          ((1 - θ) • (1 : Matrix V V ℝ) - D.returnDegMatrix ℝ)) -
        (1 - θ) ^ 2 • (btdwExpDeriv D θ m α * (D.adjMatrix ℝ - D.recipAdjMatrix ℝ)) := by
  have h := congrArg Matrix.transpose (btdwExpDeriv_add_three_left D.reverse θ m α)
  simpa only [btdwExpDeriv_reverse, Matrix.transpose_transpose, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_one,
    Digraph.adjMatrix_transpose, Digraph.reverse_reverse, Digraph.returnDegMatrix_reverse,
    Digraph.returnDegMatrix_transpose, Digraph.recipAdjMatrix_reverse,
    Digraph.recipAdjMatrix_transpose] using h

/-- **Third-order linear matrix ODE for `btdwExpFun`**: for all `θ, α : ℝ`,
`deriv^[3] F α = A * deriv^[2] F α + (1 - θ) • (((1 - θ) • I - Δ) * deriv F α)`
`- (1 - θ) ^ 2 • ((A - S) * F α)`. -/
theorem deriv_three_btdwExpFun (D : Digraph V) (θ α : ℝ) :
    deriv^[3] (btdwExpFun D θ) α =
      D.adjMatrix ℝ * deriv^[2] (btdwExpFun D θ) α +
        (1 - θ) • (((1 - θ) • (1 : Matrix V V ℝ) - D.returnDegMatrix ℝ) *
          deriv (btdwExpFun D θ) α) -
        (1 - θ) ^ 2 • ((D.adjMatrix ℝ - D.recipAdjMatrix ℝ) * btdwExpFun D θ α) := by
  rw [deriv_iterate_btdwExpFun D θ 3, deriv_iterate_btdwExpFun D θ 2,
    show deriv (btdwExpFun D θ) = deriv^[1] (btdwExpFun D θ) from rfl,
    deriv_iterate_btdwExpFun D θ 1, ← btdwExpDeriv_zero_order D θ α]
  exact btdwExpDeriv_add_three_left D θ 0 α

/-- Initial condition at `α = 0`: `btdwExpTriple D θ 0 = btdwInitTriple D θ`. -/
@[simp] theorem btdwExpTriple_zero (D : Digraph V) (θ : ℝ) :
    btdwExpTriple D θ 0 = btdwInitTriple D θ := by
  ext ⟨a, u⟩ v; rw [btdwExpTriple_apply, btdwExpDeriv_at_zero, ← btdwStateCol_zero,
    btdwStateCol_apply, zero_add]
@[simp] theorem btdwTopProj_mul_btdwExpTriple (D : Digraph V) (θ α : ℝ) :
    btdwTopProj V ℝ * btdwExpTriple D θ α = btdwExpFun D θ α := by
  ext u v; rw [btdwTopProj_mul_apply, btdwExpTriple_apply, Fin.val_zero, btdwExpDeriv_zero_order]
@[simp] theorem btdwLeftProj_mul_btdwExpTriple (D : Digraph V) (θ α : ℝ) :
    btdwLeftProj V ℝ * btdwExpTriple D θ α = btdwExpDeriv D θ 2 α := by
  ext u v; rw [btdwLeftProj_mul_apply, btdwExpTriple_apply, Fin.val_two]

/-- **Block first-order linear ODE**: `btdwExpTriple D θ` satisfies
`HasDerivAt (btdwExpTriple D θ) (btdwBlockMatrix D θ * btdwExpTriple D θ α) α` for all
`θ, α : ℝ`. -/
theorem hasDerivAt_btdwExpTriple (D : Digraph V) (θ α : ℝ) :
    HasDerivAt (btdwExpTriple D θ) (btdwBlockMatrix D θ * btdwExpTriple D θ α) α := by
  rw [hasDerivAt_matrix_iff]; rintro ⟨a, u⟩ v
  refine (hasDerivAt_matrix_iff.mp (hasDerivAt_btdwExpDeriv D θ a.1 α) u v).congr_deriv ?_
  rw [btdwBlockMatrix_mul_block_apply]
  have h0 : (Matrix.of fun w k ↦ btdwExpTriple D θ α (0, w) k) = btdwExpDeriv D θ 0 α := rfl
  have h1 : (Matrix.of fun w k ↦ btdwExpTriple D θ α (1, w) k) = btdwExpDeriv D θ 1 α := rfl
  have h2 : (Matrix.of fun w k ↦ btdwExpTriple D θ α (2, w) k) = btdwExpDeriv D θ 2 α := rfl
  fin_cases a
  · rfl
  · rfl
  · change btdwExpDeriv D θ (0 + 3) α u v =
      (D.adjMatrix ℝ * Matrix.of (fun w k ↦ btdwExpTriple D θ α (2, w) k) +
        (1 - θ) • (((1 - θ) • (1 : Matrix V V ℝ) - D.returnDegMatrix ℝ) *
          Matrix.of (fun w k ↦ btdwExpTriple D θ α (1, w) k)) -
        (1 - θ) ^ 2 • ((D.adjMatrix ℝ - D.recipAdjMatrix ℝ) *
          Matrix.of (fun w k ↦ btdwExpTriple D θ α (0, w) k))) u v
    rw [h0, h1, h2]
    exact congrArg (fun M ↦ M u v) (btdwExpDeriv_add_three_left D θ 0 α)

/-- Functional `deriv` form of the block first-order ODE:
`deriv (btdwExpTriple D θ) α = btdwBlockMatrix D θ * btdwExpTriple D θ α`. -/
@[simp] theorem deriv_btdwExpTriple (D : Digraph V) (θ α : ℝ) :
    deriv (btdwExpTriple D θ) α = btdwBlockMatrix D θ * btdwExpTriple D θ α :=
  deriv_eq_of_hasDerivAt_matrix (hasDerivAt_btdwExpTriple D θ α)

/-- **Matrix exponential solution of the block first-order ODE**: for all `θ, α : ℝ`,
`btdwExpTriple D θ α = NormedSpace.exp (α • btdwBlockMatrix D θ) * btdwInitTriple D θ`. -/
theorem btdwExpTriple_eq_exp_mul_btdwInitTriple (D : Digraph V) (θ α : ℝ) :
    btdwExpTriple D θ α = NormedSpace.exp (α • btdwBlockMatrix D θ) * btdwInitTriple D θ := by
  rw [← btdwExpTriple_zero D θ]
  exact eq_exp_mul_of_hasDerivAt_matrix (btdwBlockMatrix D θ) (btdwExpTriple D θ)
    (hasDerivAt_btdwExpTriple D θ) α

/-- **Unique initial-value characterization of `btdwExpTriple`**: a trajectory
`Y : ℝ → Matrix (Fin 3 × V) V ℝ` satisfies `HasDerivAt Y (Z * Y t) t` everywhere with initial
condition `Y 0 = btdwInitTriple D θ` if and only if `Y = btdwExpTriple D θ`. -/
theorem eq_btdwExpTriple_of_hasDerivAt (D : Digraph V) (θ : ℝ)
    (Y : ℝ → Matrix (Fin 3 × V) V ℝ) :
    ((∀ t : ℝ, HasDerivAt Y (btdwBlockMatrix D θ * Y t) t) ∧ Y 0 = btdwInitTriple D θ) ↔
      Y = btdwExpTriple D θ := by
  refine ⟨fun ⟨hY, hY0⟩ ↦ funext fun α ↦ ?_, ?_⟩
  · rw [eq_exp_mul_of_hasDerivAt_matrix (btdwBlockMatrix D θ) Y hY α, hY0,
      btdwExpTriple_eq_exp_mul_btdwInitTriple]
  · rintro rfl; exact ⟨hasDerivAt_btdwExpTriple D θ, btdwExpTriple_zero D θ⟩

/-- **Repaired matrix-exponential formula for `btdwExpFun`**: for all `θ, α : ℝ`,
`btdwExpFun D θ α =`
`  btdwTopProj V ℝ * NormedSpace.exp (α • btdwBlockMatrix D θ) * btdwInitTriple D θ`. -/
theorem btdwExpFun_eq_topProj_mul_exp (D : Digraph V) (θ α : ℝ) :
    btdwExpFun D θ α =
      btdwTopProj V ℝ * NormedSpace.exp (α • btdwBlockMatrix D θ) * btdwInitTriple D θ := by
  rw [Matrix.mul_assoc, ← btdwExpTriple_eq_exp_mul_btdwInitTriple, btdwTopProj_mul_btdwExpTriple]
/-- **Exact `(3, 3)`-block matrix-exponential formula for `btdwExpFun`**: for all `θ, α : ℝ`,
`btdwExpFun D θ α` equals the `(3, 3)` block of
`NormedSpace.exp (α • Z) - (1 - θ) ^ 2 • btdwShiftedSeries (fun k ↦ α ^ k / k!) 2 Z`. -/
theorem btdwExpFun_eq_leftProj_exp_sub_shifted_two (D : Digraph V) (θ α : ℝ) :
    btdwExpFun D θ α =
      btdwLeftProj V ℝ *
        (NormedSpace.exp (α • btdwBlockMatrix D θ) -
          (1 - θ) ^ 2 •
            btdwShiftedSeries (fun k ↦ α ^ k / (k.factorial : ℝ)) 2 (btdwBlockMatrix D θ)) *
        btdwRightInj V ℝ := by
  rw [btdwExpFun_eq_btdwGenFun, btdwGenFun_eq_leftProj_sub_shifted_two
    (summable_exp_smul_pow (btdwBlockMatrix D θ) α), btdwSeries_exp_eq_exp]
/-- Left-multiplying `NormedSpace.exp (α • Z) * btdwInitTriple D θ` by `btdwLeftProj V ℝ`
(`[0, 0, I]`) yields the second derivative `btdwExpDeriv D θ 2 α` (`F''(α)`). -/
theorem leftProj_mul_exp_mul_btdwInitTriple (D : Digraph V) (θ α : ℝ) :
    btdwLeftProj V ℝ * NormedSpace.exp (α • btdwBlockMatrix D θ) * btdwInitTriple D θ =
      btdwExpDeriv D θ 2 α := by
  rw [Matrix.mul_assoc, ← btdwExpTriple_eq_exp_mul_btdwInitTriple, btdwLeftProj_mul_btdwExpTriple]

end DecidableExponential
end BTDWExponential

section ErratumCounterexamples

private lemma printed_fZgen_exp_ne_of_add_two_eq_zero {D : Digraph (Fin 2)} {θ : ℝ}
    (hloop : ¬ D.Adj 0 0) (hz : ∀ k : ℕ, D.backtrackWalkMatrix θ (k + 2) = 0) (α : ℝ) :
    Summable (fun k : ℕ ↦ (α ^ k / (k.factorial : ℝ)) • btdwBlockMatrix D θ ^ k) ∧
      btdwGenFun D (fun k ↦ α ^ k / (k.factorial : ℝ)) θ ≠
        btdwLeftProj (Fin 2) ℝ *
          btdwSeries (fun k ↦ α ^ k / (k.factorial : ℝ)) (btdwBlockMatrix D θ) *
          btdwInitTriple D θ := by
  have hsum := summable_exp_smul_pow (btdwBlockMatrix D θ) α
  refine ⟨hsum, fun heq ↦ ?_⟩
  have hrhs : btdwLeftProj (Fin 2) ℝ *
      btdwSeries (fun k ↦ α ^ k / (k.factorial : ℝ)) (btdwBlockMatrix D θ) *
      btdwInitTriple D θ = 0 := by
    rw [leftProj_mul_btdwSeries_mul_btdwInitTriple hsum]; simp [hz]
  have hlhs00 : btdwGenFun D (fun k ↦ α ^ k / (k.factorial : ℝ)) θ 0 0 = 1 := by
    rw [← btdwExpFun_eq_btdwGenFun, btdwExpFun_apply, tsum_eq_single 0]
    · rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        Digraph.backtrackWalkMatrix_zero, Matrix.one_apply_eq]
    · rintro (_ | _ | m) hk
      · exact absurd rfl hk
      · rw [Digraph.backtrackWalkMatrix_one, Digraph.adjMatrix_apply_of_not_adj hloop, mul_zero]
      · rw [show m + 1 + 1 = m + 2 by omega, hz m, Matrix.zero_apply, mul_zero]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (heq.trans hrhs)
  rw [hlhs00, Matrix.zero_apply] at h00; exact one_ne_zero h00

/-- **Source-erratum counterexample on `singleEdgeFin2`**: on the loopless `2`-vertex digraph
`BTDW.singleEdgeFin2`, for *every* `θ, α : ℝ`, `c k = α ^ k / k!` converges unconditionally on
`btdwBlockMatrix singleEdgeFin2 θ`, yet the printed `[0, 0, I]` expression vanishes and does
not equal `btdwGenFun singleEdgeFin2 c θ`. -/
theorem singleEdgeFin2_printed_fZgen_ne (θ α : ℝ) :
    Summable (fun k : ℕ ↦
        (α ^ k / (k.factorial : ℝ)) • btdwBlockMatrix singleEdgeFin2 θ ^ k) ∧
      btdwGenFun singleEdgeFin2 (fun k ↦ α ^ k / (k.factorial : ℝ)) θ ≠
        btdwLeftProj (Fin 2) ℝ *
          btdwSeries (fun k ↦ α ^ k / (k.factorial : ℝ)) (btdwBlockMatrix singleEdgeFin2 θ) *
          btdwInitTriple singleEdgeFin2 θ := by
  have hsq : singleEdgeFin2.adjMatrix ℝ ^ 2 = 0 := by
    ext u v; rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases u <;> fin_cases v <;> simp [Digraph.adjMatrix_apply]
  refine printed_fZgen_exp_ne_of_add_two_eq_zero (by decide) (fun k ↦ ?_) α
  rw [isOriented_singleEdgeFin2.backtrackWalkMatrix_eq_pow, pow_add, hsq, mul_zero]

/-- **Source-erratum counterexample on `Digraph.directedCycleTwo` ($K_2$)**: on the connected
symmetric loopless `2`-vertex digraph `Digraph.directedCycleTwo` at `θ = 0` and any `α : ℝ`, the
exponential series `c k = α ^ k / k!` converges unconditionally on `Z`, yet the printed
`[0, 0, I]` expression vanishes and does not equal `btdwGenFun Digraph.directedCycleTwo c 0`. -/
theorem directedCycleTwo_printed_fZgen_ne (α : ℝ) :
    Summable (fun k : ℕ ↦
        (α ^ k / (k.factorial : ℝ)) • btdwBlockMatrix Digraph.directedCycleTwo (0 : ℝ) ^ k) ∧
      btdwGenFun Digraph.directedCycleTwo (fun k ↦ α ^ k / (k.factorial : ℝ)) 0 ≠
        btdwLeftProj (Fin 2) ℝ *
          btdwSeries (fun k ↦ α ^ k / (k.factorial : ℝ))
            (btdwBlockMatrix Digraph.directedCycleTwo (0 : ℝ)) *
          btdwInitTriple Digraph.directedCycleTwo (0 : ℝ) := by
  have hsymm : Digraph.directedCycleTwo.IsSymmetric := fun _ _ h ↦ h.symm
  have hsq : Digraph.directedCycleTwo.adjMatrix ℝ ^ 2 = 1 := by
    ext u v; rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases u <;> fin_cases v <;> simp [Digraph.adjMatrix_apply, Digraph.directedCycleTwo_adj]
  have hret : Digraph.directedCycleTwo.returnDegMatrix ℝ = 1 := by
    ext u v; rw [Digraph.returnDegMatrix_apply, hsq]; fin_cases u <;> fin_cases v <;> rfl
  have hp2 : Digraph.directedCycleTwo.nonbacktrackingWalkMatrix ℝ 2 = 0 := by
    rw [Digraph.nonbacktrackingWalkMatrix_two, hsq, hret, sub_self]
  refine printed_fZgen_exp_ne_of_add_two_eq_zero (by decide) (fun k ↦ ?_) α
  rw [Digraph.backtrackWalkMatrix_zero_weight]
  induction k with
  | zero => exact hp2
  | succ k ih =>
    rw [show k + 1 + 2 = k + 3 by omega, Digraph.nonbacktrackingWalkMatrix_add_three, ih,
      zero_mul, zero_add, hsymm.recipAdjMatrix_eq_adjMatrix, sub_self, mul_zero, sub_zero,
      hret, sub_self, mul_zero]

end ErratumCounterexamples

end ExponentialODE

end Papers.arxiv_2012_02999
