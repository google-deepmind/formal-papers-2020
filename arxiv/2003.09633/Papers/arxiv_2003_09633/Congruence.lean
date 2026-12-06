module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Piersanti, Marie E. Rognes,
   Kent-Andre Mardal, "Parameter robust preconditioning for multi-compartmental Darcy
   equations", arXiv:2003.09633v1, https://arxiv.org/abs/2003.09633. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.CongruenceDiag
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Simultaneous Congruence Diagonalization for Multi-Compartmental Darcy Systems

This module formalizes the finite-dimensional matrix congruence theory underlying the
parameter-robust change of variables for multi-compartmental Darcy (multiple-network porosity, MPT)
systems, proved in Lean under standard Lean axioms on top of
`PaperLib.Analysis.Matrix.CongruenceDiag` and `PaperLib.Analysis.Matrix.GeneralizedSpectrum`:

1. **Permeability and exchange coefficient matrices and congruence decoupling**: the diagonal
   permeability matrix `mptPermeabilityMatrix`, the symmetric exchange matrix `mptExchangeMat`, its
   quadratic-form sum-of-squares identity and positive semidefiniteness, and the Hilbert-space
   inner-product decoupling identities induced by a linear change of compartment variables
   `p = T \tilde{p}`.
2. **General simultaneous congruence diagonalization**: for positive permeabilities `K_j > 0` and
   any symmetric (respectively positive semidefinite) exchange matrix `E`, existence of an
   invertible matrix `T` simultaneously diagonalizing `K` and `E` by congruence as
   `T^T K T = \mathrm{diag}(\tilde{K})` with `\tilde{K}_j > 0` and
   `T^T E T = \mathrm{diag}(\tilde{\xi})` (with `\tilde{\xi}_j \ge 0` when `E` is positive
   semidefinite), together with preservation of strict positivity and nonnegativity under any
   invertible congruence diagonalization.
3. **Spectral structure of `C = K^{-1} E` and distinct-eigenvalue column construction**: reality of
   all complex eigenvalues of `K^{-1} E` (and nonnegativity when `E` is positive semidefinite),
   similarity of `K^{-1} E` over `\mathbb{R}` to the symmetric matrix `K^{-1/2} E K^{-1/2}`, real
   diagonalizability of `K^{-1} E` via a simultaneous congruence eigenbasis, `K`- and
   `E`-orthogonality of eigenvectors with distinct eigenvalues, and explicit simultaneous congruence
   diagonalization by the eigenvector-column matrix `T = [v_1, \dots, v_J]` when `K^{-1} E` has `J`
   distinct real eigenvalues.
4. **Explicit two-network congruence diagonalization**: closed-form formulas for `K`, `E`,
   `C = K^{-1} E`, its eigenpairs `(0, (1, 1)^T)` and
   `(\xi (K_1 + K_2) / (K_1 K_2), (-K_2 / K_1, 1)^T)`, the transformation matrix `T` (both in the
   printed rational form and simplified `-K_2 / K_1` form), invertibility of `T`, and the resulting
   diagonalized matrices `\tilde{K} = T^T K T` and `\tilde{E} = T^T E T`.

## Main declarations

* `Papers.arxiv_2003_09633.mptPermeabilityMatrix`, `posDef_mptPermeabilityMatrix`: diagonal
  permeability matrix `K = \mathrm{diag}(K_1, \dots, K_J)` and its positive definiteness.
* `Papers.arxiv_2003_09633.mptExchangeMat`, `dotProduct_mptExchangeMat_mulVec`,
  `posSemidef_mptExchangeMat`: symmetric compartment exchange matrix and positive semidefiniteness.
* `Papers.arxiv_2003_09633.dotProduct_mulVec_congruence`, `inner_sum_congruence`,
  `inner_sum_congruence_diagonal`, `inner_sum_congruence_symm`, `inner_sum_rhs_transpose`:
  Euclidean and Hilbert-space bilinear and linear form decoupling under `p = T \tilde{p}`,
  `q = T \tilde{q}`.
* `Papers.arxiv_2003_09633.exists_simultaneous_congruence_diag_mpt`,
  `exists_simultaneous_congruence_diag_mpt_isSymm`,
  `exists_simultaneous_congruence_diag_posDef_posSemidef`,
  `exists_simultaneous_congruence_diag_posDef_isSymm`: simultaneous congruence diagonalization of
  `(K, E)`.
* `Papers.arxiv_2003_09633.eigenvalue_isReal_of_inv_mul_of_posDef_isSymm`,
  `inv_mul_similar_cfcSqrt_inv_sandwich`, `isDiagonalizable_inv_mul_of_posDef_isSymm`,
  `simultaneous_congruence_of_distinct_eigenpairs`: spectral reality, real diagonalizability, and
  the distinct-eigenvalue eigenvector-column congruence theorem for `C = K^{-1} E`.
* `Papers.arxiv_2003_09633.twoNetK`, `twoNetE`, `twoNetC`, `twoNetT`, `twoNetTLit`,
  `twoNetKtilde`, `twoNetEtilde`, `twoNetK_inv_mul_twoNetE`, `twoNetC_mulVec_eigenvec_zero`,
  `twoNetC_mulVec_eigenvec_pos`, `twoNetTLit_eq_twoNetT`, `isUnit_twoNetT`,
  `twoNetT_transpose_mul_twoNetK_mul_twoNetT`, `twoNetT_transpose_mul_twoNetE_mul_twoNetT`,
  `twoNetEtilde_num_eq_sq`, `twoNetEtilde_eq_diagonal_sq`: complete verification of the explicit
  2-network congruence diagonalization example.

## Source correspondence

* `MPT-preconditioning.tex`, Section 3 (Eqs. (11)--(15), lines 340--386, and Example 2,
  lines 388--427).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2003_09633

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Permeability and Exchange Matrices and Congruence Decoupling Identities -/

section MatricesAndDecoupling

/-- Diagonal permeability matrix `\mathrm{diag}(K_1, \dots, K_J)` of a `J`-compartment Darcy
system. -/
def mptPermeabilityMatrix {J : ℕ} (K : Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.diagonal K

/-- Unfolded definition of `mptPermeabilityMatrix`. -/
theorem mptPermeabilityMatrix_def {J : ℕ} (K : Fin J → ℝ) :
    mptPermeabilityMatrix K = Matrix.diagonal K := by rfl

/-- Diagonal entry `(j, j)` of `mptPermeabilityMatrix K`. -/
@[simp, grind =]
theorem mptPermeabilityMatrix_apply_same {J : ℕ} (K : Fin J → ℝ) (j : Fin J) :
    mptPermeabilityMatrix K j j = K j := by
  simp [mptPermeabilityMatrix_def]

/-- Off-diagonal entry `(j, i)` (`j ≠ i`) of `mptPermeabilityMatrix K`. -/
@[simp, grind =]
theorem mptPermeabilityMatrix_apply_of_ne {J : ℕ} (K : Fin J → ℝ) {j i : Fin J} (h : j ≠ i) :
    mptPermeabilityMatrix K j i = 0 := by
  simp [mptPermeabilityMatrix_def, h]

/-- General `(j, i)` entry formula for `mptPermeabilityMatrix K`. -/
theorem mptPermeabilityMatrix_apply {J : ℕ} (K : Fin J → ℝ) (j i : Fin J) :
    mptPermeabilityMatrix K j i = if j = i then K j else 0 := by
  exact Matrix.diagonal_apply K j i

/-- `mptPermeabilityMatrix K` is invariant under matrix transpose. -/
@[simp]
theorem transpose_mptPermeabilityMatrix {J : ℕ} (K : Fin J → ℝ) :
    (mptPermeabilityMatrix K)ᵀ = mptPermeabilityMatrix K := by
  simp [mptPermeabilityMatrix_def]

/-- `mptPermeabilityMatrix K` is symmetric for any permeability vector `K`. -/
@[simp]
theorem isSymm_mptPermeabilityMatrix {J : ℕ} (K : Fin J → ℝ) :
    (mptPermeabilityMatrix K).IsSymm :=
  transpose_mptPermeabilityMatrix K

/-- `mptPermeabilityMatrix K` is positive definite if and only if every permeability `K j` is
strictly positive. -/
@[simp]
theorem posDef_mptPermeabilityMatrix_iff {J : ℕ} {K : Fin J → ℝ} :
    (mptPermeabilityMatrix K).PosDef ↔ ∀ j, 0 < K j := by
  rw [mptPermeabilityMatrix_def, Matrix.posDef_diagonal_iff]

/-- If `0 < K j` for all compartments `j`, then `mptPermeabilityMatrix K` is positive definite. -/
theorem posDef_mptPermeabilityMatrix {J : ℕ} {K : Fin J → ℝ} (hK : ∀ j, 0 < K j) :
    (mptPermeabilityMatrix K).PosDef :=
  posDef_mptPermeabilityMatrix_iff.mpr hK

/-- If every permeability `K j` is nonzero, then `mptPermeabilityMatrix K` is invertible. -/
theorem isUnit_mptPermeabilityMatrix {J : ℕ} {K : Fin J → ℝ} (hK : ∀ j, K j ≠ 0) :
    IsUnit (mptPermeabilityMatrix K) := by
  rw [mptPermeabilityMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hK j)

/-- Inverse of `mptPermeabilityMatrix K` when every permeability `K j` is nonzero. -/
theorem inv_mptPermeabilityMatrix {J : ℕ} {K : Fin J → ℝ} (hK : ∀ j, K j ≠ 0) :
    (mptPermeabilityMatrix K)⁻¹ = Matrix.diagonal (fun j ↦ (K j)⁻¹) := by
  rw [mptPermeabilityMatrix_def]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext j i
  by_cases hji : j = i
  · subst hji
    simp [inv_mul_cancel₀ (hK j)]
  · simp [hji]

/-- Compartment exchange coefficient matrix with diagonal entries `\sum_k \xi_{j \leftarrow k}`
and off-diagonal entries `-\xi_{j \leftarrow i}`. -/
def mptExchangeMat {J : ℕ} (xi : Fin J → Fin J → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j i ↦ if j = i then ∑ k : Fin J, xi j k else -xi j i

/-- Unfolded definition of `mptExchangeMat`. -/
theorem mptExchangeMat_def {J : ℕ} (xi : Fin J → Fin J → ℝ) :
    mptExchangeMat xi =
      Matrix.of fun j i ↦ if j = i then ∑ k : Fin J, xi j k else -xi j i := by rfl

/-- Diagonal entry `(j, j)` of `mptExchangeMat xi`. -/
@[simp, grind =]
theorem mptExchangeMat_apply_same {J : ℕ} (xi : Fin J → Fin J → ℝ) (j : Fin J) :
    mptExchangeMat xi j j = ∑ k : Fin J, xi j k := by
  simp [mptExchangeMat_def]

/-- Off-diagonal entry `(j, i)` (`j ≠ i`) of `mptExchangeMat xi`. -/
@[simp, grind =]
theorem mptExchangeMat_apply_of_ne {J : ℕ} (xi : Fin J → Fin J → ℝ) {j i : Fin J} (h : j ≠ i) :
    mptExchangeMat xi j i = -xi j i := by
  simp [mptExchangeMat_def, h]

/-- General `(j, i)` entry formula for `mptExchangeMat xi`. -/
theorem mptExchangeMat_apply {J : ℕ} (xi : Fin J → Fin J → ℝ) (j i : Fin J) :
    mptExchangeMat xi j i = if j = i then ∑ k : Fin J, xi j k else -xi j i := by rfl

/-- When the exchange coefficients satisfy `\xi_{j \leftarrow i} = \xi_{i \leftarrow j}`, the
matrix `mptExchangeMat xi` is symmetric. -/
theorem isSymm_mptExchangeMat {J : ℕ} {xi : Fin J → Fin J → ℝ}
    (hsymm : ∀ j i, xi j i = xi i j) : (mptExchangeMat xi).IsSymm := by
  ext j i
  simp only [Matrix.transpose_apply, mptExchangeMat_apply]
  by_cases hji : j = i
  · subst hji
    rfl
  · have hij : i ≠ j := Ne.symm hji
    simp [hji, hij, hsymm i j]

/-- Quadratic-form decomposition of `mptExchangeMat xi` for symmetric exchange coefficients:
`p^T E p = \sum_j \xi_{j,j} p_j^2 + \frac{1}{2} \sum_{j,i} \xi_{j,i} (p_j - p_i)^2`. -/
theorem dotProduct_mptExchangeMat_mulVec {J : ℕ} {xi : Fin J → Fin J → ℝ}
    (hsymm : ∀ j i, xi j i = xi i j) (p : Fin J → ℝ) :
    p ⬝ᵥ (mptExchangeMat xi *ᵥ p) =
      (∑ j : Fin J, xi j j * p j ^ 2) +
        (1 / 2 : ℝ) * ∑ j : Fin J, ∑ i : Fin J, xi j i * (p j - p i) ^ 2 := by
  have hentry : ∀ j i : Fin J,
      mptExchangeMat xi j i =
        (if j = i then (∑ k : Fin J, xi j k) + xi j j else 0) - xi j i := by
    intro j i
    rw [mptExchangeMat_apply]
    split_ifs with hji
    · subst hji; ring
    · ring
  have hquad : p ⬝ᵥ (mptExchangeMat xi *ᵥ p) =
      (∑ j : Fin J, xi j j * p j ^ 2) +
        ((∑ j : Fin J, ∑ i : Fin J, xi j i * p j ^ 2) -
          ∑ j : Fin J, ∑ i : Fin J, xi j i * p j * p i) := by
    simp only [dotProduct, Matrix.mulVec, hentry]
    have hrow : ∀ j : Fin J,
        p j * ∑ i : Fin J,
            (((if j = i then (∑ k : Fin J, xi j k) + xi j j else 0) - xi j i) * p i) =
          xi j j * p j ^ 2 +
            ((∑ i : Fin J, xi j i * p j ^ 2) - ∑ i : Fin J, xi j i * p j * p i) := by
      intro j
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [mul_sub, add_mul, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.mul_sum]
      have hs1 : (∑ i : Fin J, p j * (xi j i * p j)) = ∑ i : Fin J, xi j i * p j ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have hs2 : (∑ i : Fin J, p j * (xi j i * p i)) = ∑ i : Fin J, xi j i * p j * p i :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs1, hs2]
      ring
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hswap : (∑ j : Fin J, ∑ i : Fin J, xi j i * p i ^ 2) =
      ∑ j : Fin J, ∑ i : Fin J, xi j i * p j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsymm i j]
  have hdiff : (1 / 2 : ℝ) * (∑ j : Fin J, ∑ i : Fin J, xi j i * (p j - p i) ^ 2) =
      (∑ j : Fin J, ∑ i : Fin J, xi j i * p j ^ 2) -
        ∑ j : Fin J, ∑ i : Fin J, xi j i * p j * p i := by
    have hexp : (∑ j : Fin J, ∑ i : Fin J, xi j i * (p j - p i) ^ 2) =
        (∑ j : Fin J, ∑ i : Fin J, xi j i * p j ^ 2) -
          2 * (∑ j : Fin J, ∑ i : Fin J, xi j i * p j * p i) +
          (∑ j : Fin J, ∑ i : Fin J, xi j i * p i ^ 2) := by
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, hswap]
    ring
  rw [hquad, hdiff]

/-- When self-exchange vanishes (`\xi_{j,j} = 0`), the quadratic form of `mptExchangeMat xi` is
`(1 / 2) \sum_{j,i} \xi_{j,i} (p_j - p_i)^2`. -/
theorem dotProduct_mptExchangeMat_mulVec_of_diag_zero {J : ℕ} {xi : Fin J → Fin J → ℝ}
    (hsymm : ∀ j i, xi j i = xi i j) (hdiag : ∀ j, xi j j = 0) (p : Fin J → ℝ) :
    p ⬝ᵥ (mptExchangeMat xi *ᵥ p) =
      (1 / 2 : ℝ) * ∑ j : Fin J, ∑ i : Fin J, xi j i * (p j - p i) ^ 2 := by
  rw [dotProduct_mptExchangeMat_mulVec hsymm p]
  simp [hdiag]

/-- For symmetric nonnegative exchange coefficients
`\xi_{j \leftarrow i} = \xi_{i \leftarrow j} \ge 0`, the exchange matrix `mptExchangeMat xi` is
positive semidefinite. -/
theorem posSemidef_mptExchangeMat {J : ℕ} {xi : Fin J → Fin J → ℝ}
    (hsymm : ∀ j i, xi j i = xi i j) (hnonneg : ∀ j i, 0 ≤ xi j i) :
    (mptExchangeMat xi).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_mptExchangeMat hsymm)) fun p ↦ ?_
  rw [star_trivial, dotProduct_mptExchangeMat_mulVec hsymm p]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnonneg j j) (sq_nonneg _)) ?_
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (hnonneg j i) (sq_nonneg _)

/-- Euclidean bilinear congruence identity `(T p) \cdot (M (T q)) = p \cdot ((T^T M T) q)`. -/
theorem dotProduct_mulVec_congruence {n : Type*} [Fintype n]
    (M T : Matrix n n ℝ) (p q : n → ℝ) :
    (T *ᵥ p) ⬝ᵥ (M *ᵥ (T *ᵥ q)) = p ⬝ᵥ ((Tᵀ * M * T) *ᵥ q) := by
  have hTp : T *ᵥ p = p ᵥ* Tᵀ := by
    simpa only [Matrix.transpose_transpose] using Matrix.mulVec_transpose Tᵀ p
  rw [hTp, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.dotProduct_mulVec]

/-- General Hilbert-space congruence identity transforming a matrix-coupled inner-product form
under `u_i = \sum_l T_{i l} \tilde{u}_l` and `w_j = \sum_m T_{j m} \tilde{w}_m` into the
congruent matrix `T^T M T`. -/
theorem inner_sum_congruence {n H : Type*} [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M T : Matrix n n ℝ) (u w : n → H) :
    (∑ j : n, ∑ i : n, M j i * ⟪∑ l : n, T i l • u l, ∑ m : n, T j m • w m⟫_ℝ) =
      ∑ m : n, ∑ l : n, (Tᵀ * M * T) m l * ⟪u l, w m⟫_ℝ := by
  simp only [inner_sum, sum_inner, real_inner_smul_right, real_inner_smul_left, Finset.mul_sum]
  have hswap1 :
      (∑ j : n, ∑ i : n, ∑ m : n, ∑ l : n, M j i * (T j m * (T i l * ⟪u l, w m⟫_ℝ))) =
        ∑ j : n, ∑ m : n, ∑ l : n, ∑ i : n, M j i * (T j m * (T i l * ⟪u l, w m⟫_ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  have hswap2 :
      (∑ j : n, ∑ m : n, ∑ l : n, ∑ i : n, M j i * (T j m * (T i l * ⟪u l, w m⟫_ℝ))) =
        ∑ m : n, ∑ l : n, ∑ j : n, ∑ i : n, M j i * (T j m * (T i l * ⟪u l, w m⟫_ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  rw [hswap1, hswap2]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Hilbert-space bilinear decoupling for a symmetric matrix `E` under a congruence diagonalization
`T^T E T = \mathrm{diag}(\tilde{\xi})`. -/
theorem inner_sum_congruence_symm {n H : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E T : Matrix n n ℝ} {xitilde : n → ℝ}
    (hcongr : Tᵀ * E * T = Matrix.diagonal xitilde) (u w : n → H) :
    (∑ j : n, ∑ i : n, E j i * ⟪∑ l : n, T i l • u l, ∑ m : n, T j m • w m⟫_ℝ) =
      ∑ j : n, xitilde j * ⟪u j, w j⟫_ℝ := by
  rw [inner_sum_congruence E T u w, hcongr]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Matrix.diagonal_apply]

/-- Hilbert-space bilinear decoupling for a diagonal permeability matrix under a congruence
diagonalization `T^T \mathrm{diag}(K) T = \mathrm{diag}(\tilde{K})`. -/
theorem inner_sum_congruence_diagonal {n H : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K Ktilde : n → ℝ} {T : Matrix n n ℝ}
    (hcongr : Tᵀ * Matrix.diagonal K * T = Matrix.diagonal Ktilde) (u w : n → H) :
    (∑ j : n, K j * ⟪∑ l : n, T j l • u l, ∑ m : n, T j m • w m⟫_ℝ) =
      ∑ j : n, Ktilde j * ⟪u j, w j⟫_ℝ := by
  have hdiag : (∑ j : n, K j * ⟪∑ l : n, T j l • u l, ∑ m : n, T j m • w m⟫_ℝ) =
      ∑ j : n, ∑ i : n, (Matrix.diagonal K) j i *
        ⟪∑ l : n, T i l • u l, ∑ m : n, T j m • w m⟫_ℝ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.diagonal_apply]
  rw [hdiag, inner_sum_congruence_symm hcongr u w]

/-- Hilbert-space right-hand-side transpose identity
`\sum_j \langle g_j, (T \tilde{q})_j \rangle = \sum_m \langle (T^T g)_m, \tilde{q}_m \rangle`. -/
theorem inner_sum_rhs_transpose {n H : Type*} [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : Matrix n n ℝ) (g w : n → H) :
    (∑ j : n, ⟪g j, ∑ m : n, T j m • w m⟫_ℝ) =
      ∑ m : n, ⟪∑ j : n, Tᵀ m j • g j, w m⟫_ℝ := by
  simp only [inner_sum, sum_inner, real_inner_smul_right, real_inner_smul_left,
    Matrix.transpose_apply]
  exact Finset.sum_comm

end MatricesAndDecoupling

/-! ### 2. General Simultaneous Congruence Diagonalization -/

section SimultaneousCongruence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Simultaneous congruence diagonalization (`K` positive definite, `E` symmetric).** For any
positive-definite `K : Matrix n n ℝ` and symmetric `E : Matrix n n ℝ`, there exist an invertible
matrix `T` and real vectors `Ktilde, xitilde : n → ℝ` with `∀ j, 0 < Ktilde j`,
`T^T K T = \mathrm{diag}(\tilde{K})`, and `T^T E T = \mathrm{diag}(\tilde{\xi})`. -/
theorem exists_simultaneous_congruence_diag_posDef_isSymm {K E : Matrix n n ℝ}
    (hK : K.PosDef) (hE : E.IsSymm) :
    ∃ (T : Matrix n n ℝ) (Ktilde xitilde : n → ℝ),
      IsUnit T ∧ (∀ j, 0 < Ktilde j) ∧
        Tᵀ * K * T = Matrix.diagonal Ktilde ∧ Tᵀ * E * T = Matrix.diagonal xitilde := by
  obtain ⟨T, xitilde, hT, hTKT, hTET⟩ := hK.exists_simultaneous_congruence_diag hE
  refine ⟨T, fun _ ↦ 1, xitilde, hT, fun _ ↦ zero_lt_one, ?_, hTET⟩
  rw [hTKT, Matrix.diagonal_one]

/-- **Simultaneous congruence diagonalization (`K` positive definite, `E` positive semidefinite).**
For any positive-definite `K : Matrix n n ℝ` and positive-semidefinite `E : Matrix n n ℝ`, there
exist an invertible matrix `T` and real vectors `Ktilde, xitilde : n → ℝ` with `∀ j, 0 < Ktilde j`,
`∀ j, 0 ≤ xitilde j`, `T^T K T = \mathrm{diag}(\tilde{K})`, and
`T^T E T = \mathrm{diag}(\tilde{\xi})`. -/
theorem exists_simultaneous_congruence_diag_posDef_posSemidef {K E : Matrix n n ℝ}
    (hK : K.PosDef) (hE : E.PosSemidef) :
    ∃ (T : Matrix n n ℝ) (Ktilde xitilde : n → ℝ),
      IsUnit T ∧ (∀ j, 0 < Ktilde j) ∧ (∀ j, 0 ≤ xitilde j) ∧
        Tᵀ * K * T = Matrix.diagonal Ktilde ∧ Tᵀ * E * T = Matrix.diagonal xitilde := by
  obtain ⟨T, Ktilde, xitilde, hT, hKtilde, hTKT, hTET⟩ :=
    exists_simultaneous_congruence_diag_posDef_isSymm hK hE.isHermitian.isSymm
  exact ⟨T, Ktilde, xitilde, hT, hKtilde,
    (Matrix.posSemidef_iff_forall_nonneg_of_congruence_diag hT hTET).mp hE, hTKT, hTET⟩

/-- **Simultaneous congruence diagonalization for MPT matrices (`E` symmetric).** Given strictly
positive permeabilities `K : Fin J → ℝ` and a symmetric matrix `E : Matrix (Fin J) (Fin J) ℝ`,
there exist an invertible transformation `T` and `Ktilde, xitilde : Fin J → ℝ` with
`∀ j, 0 < Ktilde j`, `T^T \mathrm{diag}(K) T = \mathrm{diag}(\tilde{K})`, and
`T^T E T = \mathrm{diag}(\tilde{\xi})`. -/
theorem exists_simultaneous_congruence_diag_mpt_isSymm {J : ℕ} {K : Fin J → ℝ}
    {E : Matrix (Fin J) (Fin J) ℝ} (hK : ∀ j, 0 < K j) (hE : E.IsSymm) :
    ∃ (T : Matrix (Fin J) (Fin J) ℝ) (Ktilde xitilde : Fin J → ℝ),
      IsUnit T ∧ (∀ j, 0 < Ktilde j) ∧
        Tᵀ * Matrix.diagonal K * T = Matrix.diagonal Ktilde ∧
        Tᵀ * E * T = Matrix.diagonal xitilde :=
  exists_simultaneous_congruence_diag_posDef_isSymm (Matrix.PosDef.diagonal hK) hE

/-- **Simultaneous congruence diagonalization for MPT systems.** Given strictly positive
permeabilities `K : Fin J → ℝ` and a symmetric positive-semidefinite exchange matrix
`E : Matrix (Fin J) (Fin J) ℝ`, there exist an invertible transformation `T` and diagonal entries
`Ktilde, xitilde : Fin J → ℝ` such that `∀ j, 0 < Ktilde j`, `∀ j, 0 ≤ xitilde j`,
`T^T \mathrm{diag}(K) T = \mathrm{diag}(\tilde{K})`, and
`T^T E T = \mathrm{diag}(\tilde{\xi})`. -/
theorem exists_simultaneous_congruence_diag_mpt {J : ℕ} {K : Fin J → ℝ}
    {E : Matrix (Fin J) (Fin J) ℝ} (hK : ∀ j, 0 < K j) (hE : E.PosSemidef) :
    ∃ (T : Matrix (Fin J) (Fin J) ℝ) (Ktilde xitilde : Fin J → ℝ),
      IsUnit T ∧ (∀ j, 0 < Ktilde j) ∧ (∀ j, 0 ≤ xitilde j) ∧
        Tᵀ * Matrix.diagonal K * T = Matrix.diagonal Ktilde ∧
        Tᵀ * E * T = Matrix.diagonal xitilde :=
  exists_simultaneous_congruence_diag_posDef_posSemidef (Matrix.PosDef.diagonal hK) hE

/-- Normalized `K`-orthonormal pencil eigenbasis form of MPT simultaneous congruence
diagonalization (`T^T K T = 1`, `T^T E T = \mathrm{diag}(\tilde{\xi})`, `\tilde{\xi}_j \ge 0`). -/
theorem exists_isPencilEigenbasis_mpt {J : ℕ} {K : Fin J → ℝ}
    {E : Matrix (Fin J) (Fin J) ℝ} (hK : ∀ j, 0 < K j) (hE : E.PosSemidef) :
    ∃ (T : Matrix (Fin J) (Fin J) ℝ) (xitilde : Fin J → ℝ),
      Matrix.IsPencilEigenbasis E (mptPermeabilityMatrix K) T xitilde ∧
        IsUnit T ∧ ∀ j, 0 ≤ xitilde j := by
  obtain ⟨T, xitilde, hTd, hT⟩ :=
    (posDef_mptPermeabilityMatrix hK).exists_isPencilEigenbasis hE.isHermitian.isSymm
  exact ⟨T, xitilde, hTd, hT,
    (Matrix.posSemidef_iff_forall_nonneg_of_congruence_diag hT
      (Matrix.isPencilEigenbasis_iff.mp hTd).2).mp hE⟩

/-- Simultaneous congruence diagonalization specialized directly to `mptPermeabilityMatrix K` and
`mptExchangeMat xi` for positive permeabilities and symmetric nonnegative exchange rates. -/
theorem exists_simultaneous_congruence_diag_mptExchangeMat {J : ℕ} {K : Fin J → ℝ}
    {xi : Fin J → Fin J → ℝ} (hK : ∀ j, 0 < K j)
    (hsymm : ∀ j i, xi j i = xi i j) (hnonneg : ∀ j i, 0 ≤ xi j i) :
    ∃ (T : Matrix (Fin J) (Fin J) ℝ) (Ktilde xitilde : Fin J → ℝ),
      IsUnit T ∧ (∀ j, 0 < Ktilde j) ∧ (∀ j, 0 ≤ xitilde j) ∧
        Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde ∧
        Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde :=
  exists_simultaneous_congruence_diag_mpt hK (posSemidef_mptExchangeMat hsymm hnonneg)

end SimultaneousCongruence

/-! ### 3. Spectral Reality, Similarity to Symmetric Form, and Distinct-Eigenvalue Columns -/

section SpectralAndDistinctEigenpairs

private lemma star_dotProduct_map_ofReal_mulVec {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (v : n → ℂ) :
    star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v) =
      Complex.ofReal
        ((fun i ↦ (v i).re) ⬝ᵥ (M *ᵥ fun i ↦ (v i).re) +
          (fun i ↦ (v i).im) ⬝ᵥ (M *ᵥ fun i ↦ (v i).im)) := by
  have hsymm : ∀ i j : n, M j i = M i j := fun i j ↦ by
    simpa only [Matrix.transpose_apply] using congr_fun₂ hM.eq i j
  have hterm_re : ∀ i j : n,
      (star (v i) * (Complex.ofReal (M i j) * v j)).re =
        (v i).re * (M i j * (v j).re) + (v i).im * (M i j * (v j).im) := fun i j ↦ by
    simp [Complex.mul_re]
  have hterm_im : ∀ i j : n,
      (star (v i) * (Complex.ofReal (M i j) * v j)).im =
        (v i).re * (M i j * (v j).im) - (v i).im * (M i j * (v j).re) := fun i j ↦ by
    simp [Complex.mul_im]
    ring
  apply Complex.ext
  · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum,
      Complex.re_sum, Complex.ofReal_re, hterm_re, ← Finset.sum_add_distrib]
  · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum,
      Complex.im_sum, Complex.ofReal_im, hterm_im, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsymm j i]
    ring

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma map_ofReal_mul {m : Type*} [Fintype m] (A B : Matrix m m ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  push_cast
  rfl

private lemma complex_eigenvalue_rayleigh_eq {K E : Matrix n n ℝ}
    (hK : K.PosDef) (hE : E.IsSymm) {μ : ℂ} {v : n → ℂ}
    (hv : v ≠ 0) (heig : (K⁻¹ * E).map Complex.ofReal *ᵥ v = μ • v) :
    let vr : n → ℝ := fun i ↦ (v i).re
    let vi : n → ℝ := fun i ↦ (v i).im
    0 < vr ⬝ᵥ (K *ᵥ vr) + vi ⬝ᵥ (K *ᵥ vi) ∧
      Complex.ofReal (vr ⬝ᵥ (E *ᵥ vr) + vi ⬝ᵥ (E *ᵥ vi)) =
        μ * Complex.ofReal (vr ⬝ᵥ (K *ᵥ vr) + vi ⬝ᵥ (K *ᵥ vi)) := by
  intro vr vi
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hKmul : K * (K⁻¹ * E) = E := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv K hKdet, Matrix.one_mul]
  have hmap_mul : K.map Complex.ofReal * (K⁻¹ * E).map Complex.ofReal = E.map Complex.ofReal := by
    rw [← map_ofReal_mul, hKmul]
  have hEv : E.map Complex.ofReal *ᵥ v = μ • (K.map Complex.ofReal *ᵥ v) := by
    rw [← hmap_mul, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  have hdot : star v ⬝ᵥ (E.map Complex.ofReal *ᵥ v) =
      μ * (star v ⬝ᵥ (K.map Complex.ofReal *ᵥ v)) := by
    rw [hEv, dotProduct_smul, smul_eq_mul]
  have hv_split : vr ≠ 0 ∨ vi ≠ 0 := by
    by_contra! h
    exact hv (funext fun i ↦ Complex.ext (congr_fun h.1 i) (congr_fun h.2 i))
  have hK_pos : 0 < vr ⬝ᵥ (K *ᵥ vr) + vi ⬝ᵥ (K *ᵥ vi) := by
    rcases hv_split with hvr | hvi
    · exact add_pos_of_pos_of_nonneg
        (by simpa only [star_trivial] using hK.dotProduct_mulVec_pos hvr)
        (by simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg vi)
    · exact add_pos_of_nonneg_of_pos
        (by simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg vr)
        (by simpa only [star_trivial] using hK.dotProduct_mulVec_pos hvi)
  rw [star_dotProduct_map_ofReal_mulVec hE v,
    star_dotProduct_map_ofReal_mulVec hK.isHermitian.isSymm v] at hdot
  exact ⟨hK_pos, hdot⟩

/-- **Reality of complex eigenvalues of `K⁻¹ * E`.** If `K` is positive definite and `E` is
symmetric over `ℝ`, then every complex eigenvalue `μ : ℂ` of `(K⁻¹ * E).map Complex.ofReal` (with
nonzero eigenvector `v : n → ℂ`) has zero imaginary part (`μ.im = 0`). -/
theorem eigenvalue_isReal_of_inv_mul_of_posDef_isSymm {K E : Matrix n n ℝ}
    (hK : K.PosDef) (hE : E.IsSymm) {μ : ℂ} {v : n → ℂ}
    (hv : v ≠ 0) (heig : (K⁻¹ * E).map Complex.ofReal *ᵥ v = μ • v) :
    μ.im = 0 := by
  obtain ⟨hK_pos, hdot⟩ := complex_eigenvalue_rayleigh_eq hK hE hv heig
  have him := congr_arg Complex.im hdot
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
  exact (mul_eq_zero.mp him.symm).resolve_right hK_pos.ne'

/-- When `K` is positive definite and `E` is positive semidefinite, every complex eigenvalue `μ`
of `K⁻¹ * E` is real and has nonnegative real part (`μ.im = 0 ∧ 0 ≤ μ.re`). -/
theorem eigenvalue_re_nonneg_of_inv_mul_of_posDef_posSemidef {K E : Matrix n n ℝ}
    (hK : K.PosDef) (hE : E.PosSemidef) {μ : ℂ} {v : n → ℂ}
    (hv : v ≠ 0) (heig : (K⁻¹ * E).map Complex.ofReal *ᵥ v = μ • v) :
    μ.im = 0 ∧ 0 ≤ μ.re := by
  obtain ⟨hK_pos, hdot⟩ := complex_eigenvalue_rayleigh_eq hK hE.isHermitian.isSymm hv heig
  refine ⟨eigenvalue_isReal_of_inv_mul_of_posDef_isSymm hK hE.isHermitian.isSymm hv heig, ?_⟩
  have hE_nonneg :
      0 ≤ (fun i ↦ (v i).re) ⬝ᵥ (E *ᵥ fun i ↦ (v i).re) +
          (fun i ↦ (v i).im) ⬝ᵥ (E *ᵥ fun i ↦ (v i).im) :=
    add_nonneg
      (by simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg _)
  have hre := congr_arg Complex.re hdot
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  exact nonneg_of_mul_nonneg_left (hre ▸ hE_nonneg) hK_pos

/-- For any real matrix `K` and symmetric matrix `E`, the square-root inverse sandwich
`(CFC.sqrt K)⁻¹ * E * (CFC.sqrt K)⁻¹` is symmetric. -/
theorem isSymm_cfcSqrt_inv_mul_mul_cfcSqrt_inv (K : Matrix n n ℝ) {E : Matrix n n ℝ}
    (hE : E.IsSymm) :
    ((CFC.sqrt K)⁻¹ * E * (CFC.sqrt K)⁻¹).IsSymm := by
  have hR_symm : (CFC.sqrt K).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  have hR_inv_symm : (CFC.sqrt K)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR_symm.eq]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hR_inv_symm.eq, hE.eq,
    Matrix.mul_assoc]

/-- **Similarity of `K⁻¹ * E` to a symmetric matrix over `ℝ`.** When `K.PosDef`, `CFC.sqrt K` is
invertible and `K⁻¹ * E = (CFC.sqrt K)⁻¹ * ((CFC.sqrt K)⁻¹ * E * (CFC.sqrt K)⁻¹) * CFC.sqrt K`. -/
theorem inv_mul_similar_cfcSqrt_inv_sandwich {K : Matrix n n ℝ} (hK : K.PosDef)
    (E : Matrix n n ℝ) :
    IsUnit (CFC.sqrt K) ∧
      K⁻¹ * E = (CFC.sqrt K)⁻¹ * ((CFC.sqrt K)⁻¹ * E * (CFC.sqrt K)⁻¹) * CFC.sqrt K := by
  let R : Matrix n n ℝ := CFC.sqrt K
  have hR_unit : IsUnit R := hK.isStrictlyPositive.isUnit_cfcSqrt K
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hR_sq : R * R = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hK_inv : K⁻¹ = R⁻¹ * R⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← hR_sq, Matrix.mul_assoc, ← Matrix.mul_assoc R⁻¹ R R, Matrix.nonsing_inv_mul R hR_det,
      Matrix.one_mul, Matrix.nonsing_inv_mul R hR_det]
  refine ⟨hR_unit, ?_⟩
  change K⁻¹ * E = R⁻¹ * (R⁻¹ * E * R⁻¹) * R
  calc
    K⁻¹ * E = (R⁻¹ * R⁻¹) * E * (R⁻¹ * R) := by
      rw [hK_inv, Matrix.nonsing_inv_mul R hR_det, Matrix.mul_one]
    _ = R⁻¹ * (R⁻¹ * E * R⁻¹) * R := by simp only [Matrix.mul_assoc]

/-- **Real diagonalizability of `C = K⁻¹ * E`.** Whenever `K.PosDef` and `E.IsSymm`, there exist
an invertible real matrix `T` and real eigenvalues `lam : n → ℝ` such that
`T⁻¹ * (K⁻¹ * E) * T = Matrix.diagonal lam`, while `T` simultaneously satisfies `Tᵀ * K * T = 1`
and `Tᵀ * E * T = Matrix.diagonal lam`. -/
theorem isDiagonalizable_inv_mul_of_posDef_isSymm {K E : Matrix n n ℝ}
    (hK : K.PosDef) (hE : E.IsSymm) :
    ∃ (T : Matrix n n ℝ) (lam : n → ℝ),
      IsUnit T ∧ T⁻¹ * (K⁻¹ * E) * T = Matrix.diagonal lam ∧
        Tᵀ * K * T = 1 ∧ Tᵀ * E * T = Matrix.diagonal lam := by
  obtain ⟨T, lam, hTd, hT⟩ := hK.exists_isPencilEigenbasis hE
  have hK_det : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hCT : (K⁻¹ * E) * T = T * Matrix.diagonal lam := by
    calc
      (K⁻¹ * E) * T = K⁻¹ * (E * T) := Matrix.mul_assoc K⁻¹ E T
      _ = K⁻¹ * (K * T * Matrix.diagonal lam) := by rw [hTd.mul_eq_mul_diagonal]
      _ = (K⁻¹ * K) * T * Matrix.diagonal lam := by simp only [Matrix.mul_assoc]
      _ = T * Matrix.diagonal lam := by
          rw [Matrix.nonsing_inv_mul K hK_det, Matrix.one_mul]
  have hsim : T⁻¹ * (K⁻¹ * E) * T = Matrix.diagonal lam := by
    rw [Matrix.mul_assoc, hCT, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hT_det,
      Matrix.one_mul]
  obtain ⟨hTKT, hTET⟩ := Matrix.isPencilEigenbasis_iff.mp hTd
  exact ⟨T, lam, hT, hsim, hTKT, hTET⟩

/-- **`K`- and `E`-orthogonality of eigenvectors of `K⁻¹ * E` with distinct eigenvalues.** -/
theorem dotProduct_mulVec_eq_zero_of_ne_eigenvalue {K E : Matrix n n ℝ}
    (hK : K.PosDef) (hE : E.IsSymm) {μ₁ μ₂ : ℝ} {u w : n → ℝ}
    (hu : (K⁻¹ * E) *ᵥ u = μ₁ • u) (hw : (K⁻¹ * E) *ᵥ w = μ₂ • w) (hne : μ₁ ≠ μ₂) :
    u ⬝ᵥ (K *ᵥ w) = 0 ∧ u ⬝ᵥ (E *ᵥ w) = 0 := by
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hKmul : K * (K⁻¹ * E) = E := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv K hKdet, Matrix.one_mul]
  have hEu : E *ᵥ u = μ₁ • (K *ᵥ u) := by
    rw [← hKmul, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]
  have hEw : E *ᵥ w = μ₂ • (K *ᵥ w) := by
    rw [← hKmul, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  have hsymmE : u ⬝ᵥ (E *ᵥ w) = (E *ᵥ u) ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hE.eq]
  have hsymmK : (K *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (K *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.isHermitian.isSymm.eq]
  have heq : μ₂ * (u ⬝ᵥ (K *ᵥ w)) = μ₁ * (u ⬝ᵥ (K *ᵥ w)) := by
    calc
      μ₂ * (u ⬝ᵥ (K *ᵥ w)) = u ⬝ᵥ (E *ᵥ w) := by rw [hEw, dotProduct_smul, smul_eq_mul]
      _ = (E *ᵥ u) ⬝ᵥ w := hsymmE
      _ = μ₁ * (u ⬝ᵥ (K *ᵥ w)) := by rw [hEu, smul_dotProduct, smul_eq_mul, hsymmK]
  have hKw : u ⬝ᵥ (K *ᵥ w) = 0 := by
    have hsub : (μ₁ - μ₂) * (u ⬝ᵥ (K *ᵥ w)) = 0 := by linear_combination -heq
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨hKw, by rw [hEw, dotProduct_smul, smul_eq_mul, hKw, mul_zero]⟩

/-- Every real eigenvalue `μ` of `K⁻¹ * E` (with nonzero eigenvector `v`) is nonnegative whenever
`K.PosDef` and `E.PosSemidef`. -/
theorem eigenvalue_nonneg_of_inv_mul_of_posDef_posSemidef {K E : Matrix n n ℝ}
    (hK : K.PosDef) (hE : E.PosSemidef) {μ : ℝ} {v : n → ℝ}
    (hv : v ≠ 0) (heig : (K⁻¹ * E) *ᵥ v = μ • v) : 0 ≤ μ := by
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hEv : E *ᵥ v = μ • (K *ᵥ v) := by
    calc
      E *ᵥ v = (K * (K⁻¹ * E)) *ᵥ v := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv K hKdet, Matrix.one_mul]
      _ = K *ᵥ ((K⁻¹ * E) *ᵥ v) := (Matrix.mulVec_mulVec v _ _).symm
      _ = μ • (K *ᵥ v) := by rw [heig, Matrix.mulVec_smul]
  have hKpos : 0 < v ⬝ᵥ (K *ᵥ v) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_pos hv
  have hEnonneg : 0 ≤ v ⬝ᵥ (E *ᵥ v) := by
    simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg v
  rw [hEv, dotProduct_smul, smul_eq_mul] at hEnonneg
  exact nonneg_of_mul_nonneg_left hEnonneg hKpos

/-- **Simultaneous congruence diagonalization by distinct-eigenvalue eigenvector columns.** If
`K.PosDef`, `E.IsSymm`, and `lam : n → ℝ` consists of pairwise distinct eigenvalues of `K⁻¹ * E`
with nonzero eigenvectors `v : n → n → ℝ`, then the column matrix `T := Matrix.of fun i j ↦ v j i`
is invertible and simultaneously diagonalizes `K` and `E` by congruence. -/
theorem simultaneous_congruence_of_distinct_eigenpairs {K E : Matrix n n ℝ}
    (hK : K.PosDef) (hE : E.IsSymm) {lam : n → ℝ} {v : n → n → ℝ}
    (hlam : ∀ j k, j ≠ k → lam j ≠ lam k)
    (hv : ∀ j, v j ≠ 0)
    (heig : ∀ j, (K⁻¹ * E) *ᵥ v j = lam j • v j) :
    let T : Matrix n n ℝ := Matrix.of fun i j ↦ v j i
    Tᵀ * K * T = Matrix.diagonal (fun j ↦ v j ⬝ᵥ (K *ᵥ v j)) ∧
      (∀ j, 0 < v j ⬝ᵥ (K *ᵥ v j)) ∧
      Tᵀ * E * T = Matrix.diagonal (fun j ↦ lam j * (v j ⬝ᵥ (K *ᵥ v j))) ∧
      IsUnit T := by
  intro T
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hEv : ∀ j, E *ᵥ v j = lam j • (K *ᵥ v j) := fun j ↦ by
    calc
      E *ᵥ v j = (K * (K⁻¹ * E)) *ᵥ v j := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv K hKdet, Matrix.one_mul]
      _ = K *ᵥ ((K⁻¹ * E) *ᵥ v j) := (Matrix.mulVec_mulVec (v j) _ _).symm
      _ = lam j • (K *ᵥ v j) := by rw [heig j, Matrix.mulVec_smul]
  have hentry : ∀ (M : Matrix n n ℝ) (k j : n), (Tᵀ * M * T) k j = v k ⬝ᵥ (M *ᵥ v j) := by
    intro M k j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [T, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
  have hTKT : Tᵀ * K * T = Matrix.diagonal (fun j ↦ v j ⬝ᵥ (K *ᵥ v j)) := by
    ext k j
    rw [hentry K k j, Matrix.diagonal_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj,
        (dotProduct_mulVec_eq_zero_of_ne_eigenvalue hK hE (heig k) (heig j) (hlam k j hkj)).1]
  have hKpos : ∀ j, 0 < v j ⬝ᵥ (K *ᵥ v j) := fun j ↦ by
    simpa only [star_trivial] using hK.dotProduct_mulVec_pos (hv j)
  have hTET : Tᵀ * E * T = Matrix.diagonal (fun j ↦ lam j * (v j ⬝ᵥ (K *ᵥ v j))) := by
    ext k j
    rw [hentry E k j, hEv j, dotProduct_smul, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj,
        (dotProduct_mulVec_eq_zero_of_ne_eigenvalue hK hE (heig k) (heig j) (hlam k j hkj)).1]
  have hT_unit : IsUnit T := by
    have hdet := congr_arg Matrix.det hTKT
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hdet
    have hprod_pos : 0 < ∏ j : n, (v j ⬝ᵥ (K *ᵥ v j)) :=
      Finset.prod_pos fun j _ ↦ hKpos j
    have hTdet_ne : T.det ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hdet
      exact hprod_pos.ne' hdet.symm
    exact (Matrix.isUnit_iff_isUnit_det T).mpr (IsUnit.mk0 T.det hTdet_ne)
  exact ⟨hTKT, hKpos, hTET, hT_unit⟩

end SpectralAndDistinctEigenpairs

/-! ### 4. Explicit Two-Network Congruence Diagonalization -/

section TwoNetworkExample

/-- Two-network permeability matrix `K = \mathrm{diag}(K_1, K_2)`. -/
def twoNetK (K₁ K₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![K₁, K₂]

/-- Unfolded definition of `twoNetK`. -/
theorem twoNetK_def (K₁ K₂ : ℝ) : twoNetK K₁ K₂ = Matrix.diagonal ![K₁, K₂] := by rfl

/-- `twoNetK` agrees with `mptPermeabilityMatrix ![K₁, K₂]`. -/
theorem twoNetK_eq_mptPermeabilityMatrix (K₁ K₂ : ℝ) :
    twoNetK K₁ K₂ = mptPermeabilityMatrix ![K₁, K₂] := by rfl

/-- `(0, 0)` entry of `twoNetK K₁ K₂`. -/
@[simp, grind =]
theorem twoNetK_zero_zero (K₁ K₂ : ℝ) : twoNetK K₁ K₂ 0 0 = K₁ := by rfl

/-- `(0, 1)` entry of `twoNetK K₁ K₂`. -/
@[simp, grind =]
theorem twoNetK_zero_one (K₁ K₂ : ℝ) : twoNetK K₁ K₂ 0 1 = 0 := by rfl

/-- `(1, 0)` entry of `twoNetK K₁ K₂`. -/
@[simp, grind =]
theorem twoNetK_one_zero (K₁ K₂ : ℝ) : twoNetK K₁ K₂ 1 0 = 0 := by rfl

/-- `(1, 1)` entry of `twoNetK K₁ K₂`. -/
@[simp, grind =]
theorem twoNetK_one_one (K₁ K₂ : ℝ) : twoNetK K₁ K₂ 1 1 = K₂ := by rfl

/-- `twoNetK` is symmetric. -/
@[simp]
theorem isSymm_twoNetK (K₁ K₂ : ℝ) : (twoNetK K₁ K₂).IsSymm := by
  exact Matrix.isSymm_diagonal ![K₁, K₂]

/-- `twoNetK K₁ K₂` is positive definite when `0 < K₁` and `0 < K₂`. -/
theorem posDef_twoNetK {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    (twoNetK K₁ K₂).PosDef := by
  rw [twoNetK_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> assumption

/-- Two-network exchange matrix `E = \begin{pmatrix} \xi & -\xi \\ -\xi & \xi \end{pmatrix}`. -/
def twoNetE (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![ξ, -ξ], ![-ξ, ξ]]

/-- Unfolded definition of `twoNetE`. -/
theorem twoNetE_def (ξ : ℝ) : twoNetE ξ = Matrix.of ![![ξ, -ξ], ![-ξ, ξ]] := by rfl

/-- `(0, 0)` entry of `twoNetE ξ`. -/
@[simp, grind =]
theorem twoNetE_zero_zero (ξ : ℝ) : twoNetE ξ 0 0 = ξ := by rfl

/-- `(0, 1)` entry of `twoNetE ξ`. -/
@[simp, grind =]
theorem twoNetE_zero_one (ξ : ℝ) : twoNetE ξ 0 1 = -ξ := by rfl

/-- `(1, 0)` entry of `twoNetE ξ`. -/
@[simp, grind =]
theorem twoNetE_one_zero (ξ : ℝ) : twoNetE ξ 1 0 = -ξ := by rfl

/-- `(1, 1)` entry of `twoNetE ξ`. -/
@[simp, grind =]
theorem twoNetE_one_one (ξ : ℝ) : twoNetE ξ 1 1 = ξ := by rfl

/-- `twoNetE ξ` agrees with `mptExchangeMat ![![0, ξ], ![ξ, 0]]`. -/
theorem twoNetE_eq_mptExchangeMat (ξ : ℝ) :
    twoNetE ξ = mptExchangeMat ![![0, ξ], ![ξ, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- `twoNetE ξ` is symmetric for every `ξ : ℝ`. -/
@[simp]
theorem isSymm_twoNetE (ξ : ℝ) : (twoNetE ξ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `twoNetE ξ` is positive semidefinite when `0 ≤ ξ`. -/
theorem posSemidef_twoNetE {ξ : ℝ} (hξ : 0 ≤ ξ) : (twoNetE ξ).PosSemidef := by
  rw [twoNetE_eq_mptExchangeMat]
  refine posSemidef_mptExchangeMat (fun j i ↦ ?_) (fun j i ↦ ?_)
  · fin_cases j <;> fin_cases i <;> rfl
  · fin_cases j <;> fin_cases i <;> simp [hξ]

/-- Two-network matrix `C = K^{-1} E` with rows `(\xi / K_1, -\xi / K_1)` and
`(-\xi / K_2, \xi / K_2)`. -/
def twoNetC (K₁ K₂ ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![ξ / K₁, -ξ / K₁], ![-ξ / K₂, ξ / K₂]]

/-- Unfolded definition of `twoNetC`. -/
theorem twoNetC_def (K₁ K₂ ξ : ℝ) :
    twoNetC K₁ K₂ ξ = Matrix.of ![![ξ / K₁, -ξ / K₁], ![-ξ / K₂, ξ / K₂]] := by rfl

/-- `(0, 0)` entry of `twoNetC K₁ K₂ ξ`. -/
@[simp, grind =]
theorem twoNetC_zero_zero (K₁ K₂ ξ : ℝ) : twoNetC K₁ K₂ ξ 0 0 = ξ / K₁ := by rfl

/-- `(0, 1)` entry of `twoNetC K₁ K₂ ξ`. -/
@[simp, grind =]
theorem twoNetC_zero_one (K₁ K₂ ξ : ℝ) : twoNetC K₁ K₂ ξ 0 1 = -ξ / K₁ := by rfl

/-- `(1, 0)` entry of `twoNetC K₁ K₂ ξ`. -/
@[simp, grind =]
theorem twoNetC_one_zero (K₁ K₂ ξ : ℝ) : twoNetC K₁ K₂ ξ 1 0 = -ξ / K₂ := by rfl

/-- `(1, 1)` entry of `twoNetC K₁ K₂ ξ`. -/
@[simp, grind =]
theorem twoNetC_one_one (K₁ K₂ ξ : ℝ) : twoNetC K₁ K₂ ξ 1 1 = ξ / K₂ := by rfl

/-- Simplified two-network congruence transformation matrix
`T = \begin{pmatrix} 1 & -K_2 / K_1 \\ 1 & 1 \end{pmatrix}`. -/
def twoNetT (K₁ K₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -K₂ / K₁], ![1, 1]]

/-- Unfolded definition of `twoNetT`. -/
theorem twoNetT_def (K₁ K₂ : ℝ) :
    twoNetT K₁ K₂ = Matrix.of ![![1, -K₂ / K₁], ![1, 1]] := by rfl

/-- `(0, 0)` entry of `twoNetT K₁ K₂`. -/
@[simp, grind =]
theorem twoNetT_zero_zero (K₁ K₂ : ℝ) : twoNetT K₁ K₂ 0 0 = 1 := by rfl

/-- `(0, 1)` entry of `twoNetT K₁ K₂`. -/
@[simp, grind =]
theorem twoNetT_zero_one (K₁ K₂ : ℝ) : twoNetT K₁ K₂ 0 1 = -K₂ / K₁ := by rfl

/-- `(1, 0)` entry of `twoNetT K₁ K₂`. -/
@[simp, grind =]
theorem twoNetT_one_zero (K₁ K₂ : ℝ) : twoNetT K₁ K₂ 1 0 = 1 := by rfl

/-- `(1, 1)` entry of `twoNetT K₁ K₂`. -/
@[simp, grind =]
theorem twoNetT_one_one (K₁ K₂ : ℝ) : twoNetT K₁ K₂ 1 1 = 1 := by rfl

/-- Unsimplified printed two-network transformation matrix whose `(0, 1)` entry is written as
`K_2 (\xi / K_2 - \xi (K_1 + K_2) / (K_1 K_2)) / \xi`. -/
def twoNetTLit (K₁ K₂ ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, K₂ * (ξ / K₂ - ξ * (K₁ + K₂) / (K₁ * K₂)) / ξ], ![1, 1]]

/-- Unfolded definition of `twoNetTLit`. -/
theorem twoNetTLit_def (K₁ K₂ ξ : ℝ) :
    twoNetTLit K₁ K₂ ξ =
      Matrix.of ![![1, K₂ * (ξ / K₂ - ξ * (K₁ + K₂) / (K₁ * K₂)) / ξ], ![1, 1]] := by rfl

/-- Congruence-diagonalized two-network permeability matrix
`\tilde{K} = \mathrm{diag}(K_1 + K_2, K_2 (K_1 + K_2) / K_1)`. -/
def twoNetKtilde (K₁ K₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![K₁ + K₂, K₂ * (K₁ + K₂) / K₁]

/-- Unfolded definition of `twoNetKtilde`. -/
theorem twoNetKtilde_def (K₁ K₂ : ℝ) :
    twoNetKtilde K₁ K₂ = Matrix.diagonal ![K₁ + K₂, K₂ * (K₁ + K₂) / K₁] := by rfl

/-- `(0, 0)` entry of `twoNetKtilde K₁ K₂`. -/
@[simp, grind =]
theorem twoNetKtilde_zero_zero (K₁ K₂ : ℝ) : twoNetKtilde K₁ K₂ 0 0 = K₁ + K₂ := by rfl

/-- `(0, 1)` entry of `twoNetKtilde K₁ K₂`. -/
@[simp, grind =]
theorem twoNetKtilde_zero_one (K₁ K₂ : ℝ) : twoNetKtilde K₁ K₂ 0 1 = 0 := by rfl

/-- `(1, 0)` entry of `twoNetKtilde K₁ K₂`. -/
@[simp, grind =]
theorem twoNetKtilde_one_zero (K₁ K₂ : ℝ) : twoNetKtilde K₁ K₂ 1 0 = 0 := by rfl

/-- `(1, 1)` entry of `twoNetKtilde K₁ K₂`. -/
@[simp, grind =]
theorem twoNetKtilde_one_one (K₁ K₂ : ℝ) :
    twoNetKtilde K₁ K₂ 1 1 = K₂ * (K₁ + K₂) / K₁ := by rfl

/-- Congruence-diagonalized two-network exchange matrix
`\tilde{E} = \mathrm{diag}(0, \xi (K_1^2 + K_1 K_2 + K_2 (K_1 + K_2)) / K_1^2)`. -/
def twoNetEtilde (K₁ K₂ ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![0, ξ * (K₁ ^ 2 + K₁ * K₂ + K₂ * (K₁ + K₂)) / K₁ ^ 2]

/-- Unfolded definition of `twoNetEtilde`. -/
theorem twoNetEtilde_def (K₁ K₂ ξ : ℝ) :
    twoNetEtilde K₁ K₂ ξ =
      Matrix.diagonal ![0, ξ * (K₁ ^ 2 + K₁ * K₂ + K₂ * (K₁ + K₂)) / K₁ ^ 2] := by rfl

/-- `(0, 0)` entry of `twoNetEtilde K₁ K₂ ξ`. -/
@[simp, grind =]
theorem twoNetEtilde_zero_zero (K₁ K₂ ξ : ℝ) : twoNetEtilde K₁ K₂ ξ 0 0 = 0 := by rfl

/-- `(0, 1)` entry of `twoNetEtilde K₁ K₂ ξ`. -/
@[simp, grind =]
theorem twoNetEtilde_zero_one (K₁ K₂ ξ : ℝ) : twoNetEtilde K₁ K₂ ξ 0 1 = 0 := by rfl

/-- `(1, 0)` entry of `twoNetEtilde K₁ K₂ ξ`. -/
@[simp, grind =]
theorem twoNetEtilde_one_zero (K₁ K₂ ξ : ℝ) : twoNetEtilde K₁ K₂ ξ 1 0 = 0 := by rfl

/-- `(1, 1)` entry of `twoNetEtilde K₁ K₂ ξ`. -/
@[simp, grind =]
theorem twoNetEtilde_one_one (K₁ K₂ ξ : ℝ) :
    twoNetEtilde K₁ K₂ ξ 1 1 = ξ * (K₁ ^ 2 + K₁ * K₂ + K₂ * (K₁ + K₂)) / K₁ ^ 2 := by rfl

/-- Explicit inverse-product identity `K^{-1} E = C` for the two-network system when
`K₁ ≠ 0` and `K₂ ≠ 0`. -/
theorem twoNetK_inv_mul_twoNetE {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) (ξ : ℝ) :
    (twoNetK K₁ K₂)⁻¹ * twoNetE ξ = twoNetC K₁ K₂ ξ := by
  have hK : ∀ j : Fin 2, (![K₁, K₂] : Fin 2 → ℝ) j ≠ 0 := by
    intro j
    fin_cases j <;> assumption
  rw [twoNetK_eq_mptPermeabilityMatrix, inv_mptPermeabilityMatrix hK]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul]

/-- First eigenpair of `twoNetC`: `(1, 1)^T` is an eigenvector with eigenvalue `0`. -/
theorem twoNetC_mulVec_eigenvec_zero (K₁ K₂ ξ : ℝ) :
    twoNetC K₁ K₂ ξ *ᵥ ![1, 1] = (0 : ℝ) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, neg_div]

/-- Second eigenpair of `twoNetC`: `(-K₂ / K₁, 1)^T` is an eigenvector with eigenvalue
`\xi (K_1 + K_2) / (K_1 K_2)` when `K₁ ≠ 0` and `K₂ ≠ 0`. -/
theorem twoNetC_mulVec_eigenvec_pos {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) (ξ : ℝ) :
    twoNetC K₁ K₂ ξ *ᵥ ![-K₂ / K₁, 1] =
      (ξ * (K₁ + K₂) / (K₁ * K₂)) • ![-K₂ / K₁, 1] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      twoNetC_zero_zero, twoNetC_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
    field_simp [hK₁, hK₂]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      twoNetC_one_zero, twoNetC_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
    field_simp [hK₁, hK₂]
    ring

/-- The printed rational formula `twoNetTLit K₁ K₂ ξ` simplifies to `twoNetT K₁ K₂` whenever
`K₁ ≠ 0`, `K₂ ≠ 0`, and `ξ ≠ 0`. -/
theorem twoNetTLit_eq_twoNetT {K₁ K₂ ξ : ℝ} (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) (hξ : ξ ≠ 0) :
    twoNetTLit K₁ K₂ ξ = twoNetT K₁ K₂ := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [twoNetTLit_def]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoNetTLit_def, twoNetT_zero_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hK₁, hK₂, hξ]
    ring
  · simp [twoNetTLit_def]
  · simp [twoNetTLit_def]

/-- Determinant formula `\det(T) = (K_1 + K_2) / K_1` for `twoNetT K₁ K₂` when `K₁ ≠ 0`. -/
theorem det_twoNetT {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) :
    (twoNetT K₁ K₂).det = (K₁ + K₂) / K₁ := by
  rw [Matrix.det_fin_two]
  simp only [twoNetT_zero_zero, twoNetT_one_one, twoNetT_zero_one, twoNetT_one_zero]
  field_simp [hK₁]
  ring

/-- `twoNetT K₁ K₂` is invertible whenever `K₁ ≠ 0` and `K₁ + K₂ ≠ 0`. -/
theorem isUnit_twoNetT_of_ne_zero {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) (hsum : K₁ + K₂ ≠ 0) :
    IsUnit (twoNetT K₁ K₂) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_twoNetT hK₁]
  exact IsUnit.mk0 _ (div_ne_zero hsum hK₁)

/-- `twoNetT K₁ K₂` is invertible for all positive permeabilities `0 < K₁` and `0 < K₂`. -/
theorem isUnit_twoNetT {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    IsUnit (twoNetT K₁ K₂) :=
  isUnit_twoNetT_of_ne_zero hK₁.ne' (add_pos hK₁ hK₂).ne'

/-- Explicit congruence diagonalization `T^T K T = \tilde{K}` for the two-network permeability
matrix when `K₁ ≠ 0`. -/
theorem twoNetT_transpose_mul_twoNetK_mul_twoNetT {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) :
    (twoNetT K₁ K₂)ᵀ * twoNetK K₁ K₂ * twoNetT K₁ K₂ = twoNetKtilde K₁ K₂ := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, twoNetT_zero_zero, twoNetT_one_zero, twoNetT_zero_one, twoNetT_one_one,
      twoNetK_zero_zero, twoNetK_zero_one, twoNetK_one_zero, twoNetK_one_one,
      twoNetKtilde_zero_one]
    field_simp [hK₁]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, twoNetT_zero_zero, twoNetT_one_zero, twoNetT_zero_one, twoNetT_one_one,
      twoNetK_zero_zero, twoNetK_zero_one, twoNetK_one_zero, twoNetK_one_one,
      twoNetKtilde_one_zero]
    field_simp [hK₁]; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, twoNetT_zero_one, twoNetT_one_one, twoNetK_zero_zero, twoNetK_zero_one,
      twoNetK_one_zero, twoNetK_one_one, twoNetKtilde_one_one]
    field_simp [hK₁]; ring

/-- Explicit congruence diagonalization `T^T E T = \tilde{E}` for the two-network exchange matrix
when `K₁ ≠ 0`. -/
theorem twoNetT_transpose_mul_twoNetE_mul_twoNetT {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) (ξ : ℝ) :
    (twoNetT K₁ K₂)ᵀ * twoNetE ξ * twoNetT K₁ K₂ = twoNetEtilde K₁ K₂ ξ := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, twoNetT_zero_zero, twoNetT_one_zero, twoNetT_zero_one, twoNetT_one_one,
      twoNetE_zero_zero, twoNetE_zero_one, twoNetE_one_zero, twoNetE_one_one,
      twoNetEtilde_one_zero]
    field_simp [hK₁]; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, twoNetT_zero_one, twoNetT_one_one, twoNetE_zero_zero, twoNetE_zero_one,
      twoNetE_one_zero, twoNetE_one_one, twoNetEtilde_one_one]
    field_simp [hK₁]; ring

/-- Algebraic identity factoring the numerator of `\tilde{E}_{1,1}` as `(K_1 + K_2)^2`. -/
theorem twoNetEtilde_num_eq_sq (K₁ K₂ : ℝ) :
    K₁ ^ 2 + K₁ * K₂ + K₂ * (K₁ + K₂) = (K₁ + K₂) ^ 2 := by
  ring

/-- Factored diagonal form `\tilde{E} = \mathrm{diag}(0, \xi (K_1 + K_2)^2 / K_1^2)`. -/
theorem twoNetEtilde_eq_diagonal_sq (K₁ K₂ ξ : ℝ) :
    twoNetEtilde K₁ K₂ ξ = Matrix.diagonal ![0, ξ * (K₁ + K₂) ^ 2 / K₁ ^ 2] := by
  rw [twoNetEtilde_def, twoNetEtilde_num_eq_sq]

/-- `\tilde{K}` is positive definite whenever `0 < K₁` and `0 < K₂`. -/
theorem posDef_twoNetKtilde {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    (twoNetKtilde K₁ K₂).PosDef := by
  rw [twoNetKtilde_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · exact add_pos hK₁ hK₂
  · exact div_pos (mul_pos hK₂ (add_pos hK₁ hK₂)) hK₁

/-- `\tilde{E}` is positive semidefinite whenever `0 ≤ ξ`. -/
theorem posSemidef_twoNetEtilde {K₁ K₂ ξ : ℝ} (hξ : 0 ≤ ξ) :
    (twoNetEtilde K₁ K₂ ξ).PosSemidef := by
  rw [twoNetEtilde_eq_diagonal_sq, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · exact le_rfl
  · exact div_nonneg (mul_nonneg hξ (sq_nonneg _)) (sq_nonneg _)

end TwoNetworkExample

end Papers.arxiv_2003_09633
