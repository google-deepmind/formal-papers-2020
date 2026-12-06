module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Katewa, Rajasekhar Anguluri, Fabio
   Pasqualetti, "On a Security vs Privacy Trade-off in Interconnected Dynamical Systems",
   arXiv:2006.13416 (v1), https://arxiv.org/abs/2006.13416. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_13416.SystemModel
public import Papers.arxiv_2006_13416.Appendix

import PaperLib.LinearAlgebra.Matrix.KroneckerPinv

/-!
# Local Attack Detection and Null-Space Elimination

Formalization of Section 3.2 of Katewa, Anguluri, and Pasqualetti (`arXiv:2006.13416v1`):

- **ML interconnection estimation & null-space elimination (Eqs. (11), (14))**:
  shared observation matrix `sharedObsMatrix`, weighted Gram matrix
  `sharedGramMatrix`, affine family of maximum-likelihood interconnection estimates
  `mlInterconnectionEst` (`mlInterconnectionEst_isMin`, `mlInterconnectionEst_minimizer_iff`),
  left null-space elimination predicate `IsEliminationMatrix`, and constructive existence
  `exists_eliminationMatrix`.
- **Processed measurements & noise law (Eqs. (15), (16))**: processed
  residual `processedMeas`, exact attack-plus-noise decompositions
  `processedMeas_eq_attack_add_noise` and `processedMeas_eq_state_attack_add_noise`, covariance
  `processedNoiseCov` (`processedNoiseCov_posDef`), and Gaussian pushforward law
  `processedNoise_gaussian_law`.
- **Undetectable attack condition & 2-subsystem example (Lemma 3.1, Eq. (17))**:
  Kronecker projector factorization `sharedGram_proj_eq`, complete attack elimination criterion
  `undetectable_attack_of_range_le`, and concrete two-subsystem verification
  (`twoSubsys_case1_undetectable`, `twoSubsys_case2_detectable`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2006_13416

open Matrix ProbabilityTheory
open scoped Kronecker

/-! ### 1. ML Interconnection Estimation and Null-Space Elimination -/

section MeasurementProcessing

variable {I : Type*} [Fintype I] [DecidableEq I]
  {n₁ p₁ r₁ : Type*} {n p m : I → Type*}
  [Fintype n₁] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
  [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
  [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)]

/-- Shared observation matrix $H = I_T \otimes (S_{-1} C_{-1})$ relating time-aggregated
interconnection states $x$ to received measurements $y_R = H x + v_R$. -/
@[expose] def sharedObsMatrix
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (T : ℕ) :
    Matrix (Fin T × ((j : I) × m j)) (Fin T × ((j : I) × n j)) ℝ :=
  (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (aggSelectionMatrix mech * aggOutputMatrix C)

omit [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)] in
/-- Definitional equation for `sharedObsMatrix`. -/
theorem sharedObsMatrix_def
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (T : ℕ) :
    sharedObsMatrix mech C T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (aggSelectionMatrix mech * aggOutputMatrix C) :=
  rfl

/-- Weighted Gram matrix $\tilde{H} = H^T \Sigma_{v_R}^{-1} H$ of the shared measurement model. -/
@[expose] noncomputable def sharedGramMatrix
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    Matrix (Fin T × ((j : I) × n j)) (Fin T × ((j : I) × n j)) ℝ :=
  let H := sharedObsMatrix mech C T
  Hᵀ * (sharedNoiseCov mech covV T)⁻¹ * H

omit [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `sharedGramMatrix`. -/
theorem sharedGramMatrix_def
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    sharedGramMatrix mech C covV T =
      (sharedObsMatrix mech C T)ᵀ * (sharedNoiseCov mech covV T)⁻¹ * sharedObsMatrix mech C T :=
  rfl

omit [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] in
private lemma sharedGramMatrix_posSemidef [∀ j, Finite (n j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ) :
    (sharedGramMatrix mech C covV T).PosSemidef := by
  let instFintype : ∀ j, Fintype (n j) := fun j ↦ Fintype.ofFinite (n j)
  have hSigma : (sharedNoiseCov mech covV T).PosDef := sharedNoiseCov_posDef mech hCovV T
  rw [sharedGramMatrix_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hSigma.inv.posSemidef.conjTranspose_mul_mul_same (sharedObsMatrix mech C T)

/-- Maximum-likelihood estimate $\hat{x}(d) = \tilde{H}^+ H^T \Sigma_{v_R}^{-1} y_R +
(I - \tilde{H}^+ \tilde{H}) d$ of the unknown interconnection signal $x$ parameterized by
$d \in \mathbb{R}^{T n_{-1}}$ (Eq. (11)). -/
@[expose] noncomputable def mlInterconnectionEst
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (yR : Fin T × ((j : I) × m j) → ℝ)
    (d : Fin T × ((j : I) × n j) → ℝ) :
    Fin T × ((j : I) × n j) → ℝ :=
  let H := sharedObsMatrix mech C T
  let Htilde := sharedGramMatrix mech C covV T
  (Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR +
    (1 - Htilde.pinv * Htilde) *ᵥ d

/-- Definitional equation for `mlInterconnectionEst`. -/
theorem mlInterconnectionEst_def
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (yR : Fin T × ((j : I) × m j) → ℝ)
    (d : Fin T × ((j : I) × n j) → ℝ) :
    mlInterconnectionEst mech C covV T yR d =
      ((sharedGramMatrix mech C covV T).pinv * (sharedObsMatrix mech C T)ᵀ *
          (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR +
        (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T) *ᵥ d :=
  rfl

/-- Every `mlInterconnectionEst mech C covV T yR d` is a global minimizer of the shared
measurement weighted least-squares objective (Eq. (11)). -/
theorem mlInterconnectionEst_isMin
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ)
    (yR : Fin T × ((j : I) × m j) → ℝ)
    (d x : Fin T × ((j : I) × n j) → ℝ) :
    wlsObj (sharedObsMatrix mech C T) (sharedNoiseCov mech covV T) yR
        (mlInterconnectionEst mech C covV T yR d) ≤
      wlsObj (sharedObsMatrix mech C T) (sharedNoiseCov mech covV T) yR x := by
  have hSigma := sharedNoiseCov_posDef mech hCovV T
  have h0 := wls_opt_cost (sharedObsMatrix mech C T) hSigma yR 0
  have hd := wls_opt_cost (sharedObsMatrix mech C T) hSigma yR d
  simp only [mulVec_zero, add_zero] at h0
  rw [mlInterconnectionEst_def, sharedGramMatrix_def, hd, ← h0]
  exact wls_isMin (sharedObsMatrix mech C T) hSigma yR x

/-- Full characterization of ML interconnection estimators as the affine null-space family
`mlInterconnectionEst mech C covV T yR d` (Eq. (11)). -/
theorem mlInterconnectionEst_minimizer_iff
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ)
    (yR : Fin T × ((j : I) × m j) → ℝ)
    (x : Fin T × ((j : I) × n j) → ℝ) :
    wlsObj (sharedObsMatrix mech C T) (sharedNoiseCov mech covV T) yR x ≤
        wlsObj (sharedObsMatrix mech C T) (sharedNoiseCov mech covV T) yR
          (mlInterconnectionEst mech C covV T yR 0) ↔
      ∃ d, x = mlInterconnectionEst mech C covV T yR d := by
  have hSigma := sharedNoiseCov_posDef mech hCovV T
  have hzero : mlInterconnectionEst mech C covV T yR 0 =
      ((sharedGramMatrix mech C covV T).pinv * (sharedObsMatrix mech C T)ᵀ *
        (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR := by
    simp [mlInterconnectionEst_def]
  rw [hzero]
  simpa only [mlInterconnectionEst_def, sharedGramMatrix_def] using
    wls_minimizer_iff (sharedObsMatrix mech C T) hSigma yR x

/-- Left null-space elimination matrix $M$ satisfying full column rank and
$M^T F_x (I - \tilde{H}^+ \tilde{H}) = 0$ (Eq. (14)). -/
@[expose] def IsEliminationMatrix {k : Type*} [Fintype k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) : Prop :=
  Function.Injective M.mulVec ∧
    Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
      (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T)) = 0

/-- Definitional equation for `IsEliminationMatrix`. -/
theorem isEliminationMatrix_def {k : Type*} [Fintype k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    IsEliminationMatrix sys mech C covV T M ↔
      Function.Injective M.mulVec ∧
        Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
          (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T)) = 0 :=
  by rfl

/-- Logical equivalence characterization of `IsEliminationMatrix`. -/
@[simp]
theorem isEliminationMatrix_iff {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ} :
    IsEliminationMatrix sys mech C covV T M ↔
      Function.Injective M.mulVec ∧
        Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
          (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T)) = 0 :=
  Iff.rfl

private lemma exists_orthonormal_leftNull {α β : Type*} [Fintype α] [Finite β]
    (A : Matrix α β ℝ) :
    ∃ (q : ℕ) (M : Matrix α (Fin q) ℝ),
      Mᵀ * M = 1 ∧ Function.Injective M.mulVec ∧ Mᵀ * A = 0 := by
  classical
  let instFintype := Fintype.ofFinite β
  let S : Matrix α α ℝ := A * Aᵀ
  have hS : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [S, transpose_mul]
  let U : Matrix α α ℝ := (hS.eigenvectorUnitary : Matrix α α ℝ)
  let d : α → ℝ := hS.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hS.eigenvectorUnitary.2).1
  have hspec : S = U * diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.spectral_theorem
  have hS_col : ∀ i : α, S *ᵥ (U.col i) = d i • U.col i := by
    intro i
    have hUti : Uᵀ *ᵥ (U.col i) = Pi.single i 1 := by
      ext j
      have h := congrArg (fun M : Matrix α α ℝ ↦ M j i) hUtU
      by_cases hji : j = i
      · subst hji; simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct] using h
      · simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct, hji] using h
    have hdiag : diagonal d *ᵥ Pi.single i 1 = Pi.single i (d i) := by
      ext j
      simp only [mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
      split_ifs with hj
      · subst hj; rfl
      · rfl
    calc S *ᵥ (U.col i)
        = (U * diagonal d) *ᵥ (Uᵀ *ᵥ (U.col i)) := by rw [hspec, mulVec_mulVec]
      _ = U *ᵥ (diagonal d *ᵥ Pi.single i 1) := by rw [hUti, ← mulVec_mulVec]
      _ = U *ᵥ Pi.single i (d i) := by rw [hdiag]
      _ = d i • U.col i := by
            ext r; simp [mulVec, dotProduct, col_apply, Pi.single_apply, mul_comm]
  have hA_col : ∀ i : α, d i = 0 → Aᵀ *ᵥ (U.col i) = 0 := by
    intro i hdi
    have hdot : (Aᵀ *ᵥ U.col i) ⬝ᵥ (Aᵀ *ᵥ U.col i) = 0 := by
      calc (Aᵀ *ᵥ U.col i) ⬝ᵥ (Aᵀ *ᵥ U.col i)
          = ((U.col i) ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ U.col i) := by rw [mulVec_transpose]
        _ = (U.col i) ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ U.col i)) :=
              (dotProduct_mulVec (U.col i) A (Aᵀ *ᵥ U.col i)).symm
        _ = (U.col i) ⬝ᵥ (S *ᵥ U.col i) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hS_col i, hdi, zero_smul, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot
  let Z := {i : α // d i = 0}
  let e : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  let M : Matrix α (Fin (Fintype.card Z)) ℝ := U.submatrix id (fun r ↦ (e r).1)
  have hMtM : Mᵀ * M = 1 := by
    ext r s
    have h := congrArg (fun X : Matrix α α ℝ ↦ X (e r).1 (e s).1) hUtU
    by_cases hrs : r = s
    · subst hrs; simpa [M, Matrix.mul_apply, transpose_apply, submatrix_apply] using h
    · have hrs' : (e r).1 ≠ (e s).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hrs)
      simpa [M, Matrix.mul_apply, transpose_apply, submatrix_apply, hrs, hrs'] using h
  have hMinj : Function.Injective M.mulVec := by
    intro x y hxy
    calc x = (Mᵀ * M) *ᵥ x := by rw [hMtM, one_mulVec]
      _ = Mᵀ *ᵥ (M *ᵥ x) := (mulVec_mulVec x Mᵀ M).symm
      _ = Mᵀ *ᵥ (M *ᵥ y) := by rw [hxy]
      _ = (Mᵀ * M) *ᵥ y := mulVec_mulVec y Mᵀ M
      _ = y := by rw [hMtM, one_mulVec]
  have hMA : Mᵀ * A = 0 := by
    ext r j
    have h0 := congrFun (hA_col (e r).1 (e r).2) j
    simpa [M, Matrix.mul_apply, transpose_apply, submatrix_apply, col_apply, mulVec, dotProduct,
      mul_comm] using h0
  exact ⟨Fintype.card Z, M, hMtM, hMinj, hMA⟩

/-- Constructive existence of an orthonormal elimination matrix `M` satisfying
`IsEliminationMatrix sys mech C covV T M` (Eq. (14)). -/
theorem exists_eliminationMatrix
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    ∃ (q : ℕ) (M : Matrix (Fin T × p₁) (Fin q) ℝ),
      Mᵀ * M = 1 ∧ IsEliminationMatrix sys mech C covV T M := by
  obtain ⟨q, M, hMtM, hMinj, hMA⟩ := exists_orthonormal_leftNull
    (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
      (1 - (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T))
  exact ⟨q, M, hMtM, hMinj, hMA⟩

/-! ### 2. Processed Measurements and Effective Noise Law -/

/-- Processed local measurements $z = M^T (y_L - F_x \tilde{H}^+ H^T \Sigma_{v_R}^{-1} y_R)$
(Eq. (15)). -/
@[expose] noncomputable def processedMeas {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (yL : Fin T × p₁ → ℝ)
    (yR : Fin T × ((j : I) × m j) → ℝ) : k → ℝ :=
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let H := sharedObsMatrix mech C T
  let Htilde := sharedGramMatrix mech C covV T
  Mᵀ *ᵥ (yL - (Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR)

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `processedMeas`. -/
theorem processedMeas_def {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (yL : Fin T × p₁ → ℝ)
    (yR : Fin T × ((j : I) × m j) → ℝ) :
    processedMeas sys mech C covV T M yL yR =
      Mᵀ *ᵥ (yL - (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
        (sharedGramMatrix mech C covV T).pinv * (sharedObsMatrix mech C T)ᵀ *
        (sharedNoiseCov mech covV T)⁻¹) *ᵥ yR) :=
  rfl

/-- Covariance matrix $\Sigma_{v_P} = M^T \Sigma_{v_L} M + M^T F_x \tilde{H}^+ F_x^T M$ of
the effective processed noise $v_P = M^T (v_L - F_x \tilde{H}^+ H^T \Sigma_{v_R}^{-1} v_R)$
(Eq. (16)). -/
@[expose] noncomputable def processedNoiseCov {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) : Matrix k k ℝ :=
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let Htilde := sharedGramMatrix mech C covV T
  Mᵀ * localNoiseCov sys T * M + Mᵀ * Fx * Htilde.pinv * Fxᵀ * M

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `processedNoiseCov`. -/
theorem processedNoiseCov_def {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    processedNoiseCov sys mech C covV T M =
      Mᵀ * localNoiseCov sys T * M +
        Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *
          (sharedGramMatrix mech C covV T).pinv *
          (impulseToeplitz T sys.C₁ sys.A₁ sys.B₁)ᵀ * M :=
  rfl

/-- Exact elimination of the unknown interconnection signal $x$ in the processed measurements:
$z = M^T F_{\tilde{a}} \tilde{a} + v_P$ (Eq. (15)). -/
theorem processedMeas_eq_attack_add_noise {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (x : Fin T × ((j : I) × n j) → ℝ)
    (aTil : Fin T × r₁ → ℝ)
    (vL : Fin T × p₁ → ℝ)
    (vR : Fin T × ((j : I) × m j) → ℝ) :
    let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
    let FaTil := impulseToeplitz T sys.C₁ sys.A₁ sys.Ba₁
    let H := sharedObsMatrix mech C T
    let Htilde := sharedGramMatrix mech C covV T
    processedMeas sys mech C covV T M (Fx *ᵥ x + FaTil *ᵥ aTil + vL) (H *ᵥ x + vR) =
      (Mᵀ * FaTil) *ᵥ aTil +
        Mᵀ *ᵥ (vL - (Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹) *ᵥ vR) := by
  intro Fx FaTil H Htilde
  let K := Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹
  have hKH : K * H = Fx * (Htilde.pinv * Htilde) := by
    simp only [K, H, Htilde, sharedGramMatrix_def, Matrix.mul_assoc]
  have hdiff : (Fx *ᵥ x + FaTil *ᵥ aTil + vL) - K *ᵥ (H *ᵥ x + vR) =
      (Fx * (1 - Htilde.pinv * Htilde)) *ᵥ x + FaTil *ᵥ aTil + (vL - K *ᵥ vR) := by
    rw [mulVec_add, mulVec_mulVec, hKH, Matrix.mul_sub, Matrix.mul_one, sub_mulVec]
    abel
  rw [processedMeas_def]
  change Mᵀ *ᵥ ((Fx *ᵥ x + FaTil *ᵥ aTil + vL) - K *ᵥ (H *ᵥ x + vR)) = _
  rw [hdiff, mulVec_add, mulVec_add, mulVec_mulVec, hM.2, zero_mulVec, zero_add, mulVec_mulVec]

/-- State-attack parameterization $z = M^T F_a a + v_P$ with $F_a = F(I)$ (`main.tex:689-691`). -/
theorem processedMeas_eq_state_attack_add_noise {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (x : Fin T × ((j : I) × n j) → ℝ)
    (a : Fin T × n₁ → ℝ)
    (vL : Fin T × p₁ → ℝ)
    (vR : Fin T × ((j : I) × m j) → ℝ) :
    let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
    let Fa := impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let H := sharedObsMatrix mech C T
    let Htilde := sharedGramMatrix mech C covV T
    processedMeas sys mech C covV T M (Fx *ᵥ x + Fa *ᵥ a + vL) (H *ᵥ x + vR) =
      (Mᵀ * Fa) *ᵥ a +
        Mᵀ *ᵥ (vL - (Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹) *ᵥ vR) := by
  intro Fx Fa H Htilde
  let K := Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹
  have hKH : K * H = Fx * (Htilde.pinv * Htilde) := by
    simp only [K, H, Htilde, sharedGramMatrix_def, Matrix.mul_assoc]
  have hdiff : (Fx *ᵥ x + Fa *ᵥ a + vL) - K *ᵥ (H *ᵥ x + vR) =
      (Fx * (1 - Htilde.pinv * Htilde)) *ᵥ x + Fa *ᵥ a + (vL - K *ᵥ vR) := by
    rw [mulVec_add, mulVec_mulVec, hKH, Matrix.mul_sub, Matrix.mul_one, sub_mulVec]
    abel
  rw [processedMeas_def]
  change Mᵀ *ᵥ ((Fx *ᵥ x + Fa *ᵥ a + vL) - K *ᵥ (H *ᵥ x + vR)) = _
  rw [hdiff, mulVec_add, mulVec_add, mulVec_mulVec, hM.2, zero_mulVec, zero_add, mulVec_mulVec]

/-- Positive definiteness of the processed noise covariance $\Sigma_{v_P} > 0$ (Eq. (16)).
-/
theorem processedNoiseCov_posDef {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M) :
    (processedNoiseCov sys mech C covV T M).PosDef := by
  rw [processedNoiseCov_def]
  have h1 : (Mᵀ * localNoiseCov sys T * M).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (localNoiseCov_posDef sys T).conjTranspose_mul_mul_same hM.1
  have hHtilde_pinv : (sharedGramMatrix mech C covV T).pinv.PosSemidef :=
    (sharedGramMatrix_posSemidef mech C hCovV T).pinv
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  have h2 : (Mᵀ * Fx * (sharedGramMatrix mech C covV T).pinv * Fxᵀ * M).PosSemidef := by
    have hconj := hHtilde_pinv.conjTranspose_mul_mul_same (Fxᵀ * M)
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      Matrix.mul_assoc] using hconj
  exact h1.add_posSemidef h2

/-- Joint covariance matrix of the independent local and shared effective noise vectors
$(v_L, v_R)$. -/
@[expose] noncomputable def processedJointNoiseCov
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    Matrix ((Fin T × p₁) ⊕ (Fin T × ((j : I) × m j)))
      ((Fin T × p₁) ⊕ (Fin T × ((j : I) × m j))) ℝ :=
  Matrix.fromBlocks (localNoiseCov sys T) 0 0 (sharedNoiseCov mech covV T)

/-- Linear map $[M^T \;\; -M^T F_x \tilde{H}^+ H^T \Sigma_{v_R}^{-1}]$ sending $(v_L, v_R)$ to
the processed noise $v_P = M^T (v_L - F_x \tilde{H}^+ H^T \Sigma_{v_R}^{-1} v_R)$. -/
@[expose] noncomputable def processedNoiseMap {k : Type*}
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    Matrix k ((Fin T × p₁) ⊕ (Fin T × ((j : I) × m j))) ℝ :=
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let H := sharedObsMatrix mech C T
  let Htilde := sharedGramMatrix mech C covV T
  let K := Mᵀ * Fx * Htilde.pinv * Hᵀ * (sharedNoiseCov mech covV T)⁻¹
  Matrix.of fun r c ↦ match c with
    | Sum.inl i => Mᵀ r i
    | Sum.inr j => -K r j

private lemma posSemidef_fromBlocks_diag_local {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · change (Matrix.fromBlocks A 0 0 D)ᴴ = Matrix.fromBlocks A 0 0 D
    rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
      hA.isHermitian, hD.isHermitian]
  · intro x
    have hquad :
        star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks, Finset.mul_sum]
    rw [hquad]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

omit [∀ j, DecidableEq (n j)] in
/-- Gaussian distribution $v_P \sim \mathcal{N}(0, \Sigma_{v_P})$ of the processed noise
(Eqs. (15), (16)). -/
theorem processedNoise_gaussian_law [DecidableEq p₁] {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    (multivariateGaussian 0 (processedJointNoiseCov sys mech covV T)).map
        (fun z ↦ (processedNoiseMap sys mech C covV T M).toEuclideanLin z) =
      multivariateGaussian 0 (processedNoiseCov sys mech C covV T M) := by
  have hSigmaR : (sharedNoiseCov mech covV T).PosDef := sharedNoiseCov_posDef mech hCovV T
  have hcov_psd : (processedJointNoiseCov sys mech covV T).PosSemidef :=
    posSemidef_fromBlocks_diag_local (localNoiseCov_posDef sys T).posSemidef hSigmaR.posSemidef
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ((Fin T × p₁) ⊕ (Fin T × ((j : I) × m j)))) hcov_psd
    (processedNoiseMap sys mech C covV T M) 0
  simp only [map_zero, add_zero] at hmap
  rw [hmap]
  congr 1
  let Fx := impulseToeplitz T sys.C₁ sys.A₁ sys.B₁
  let H := sharedObsMatrix mech C T
  let SigmaR := sharedNoiseCov mech covV T
  let Htilde := sharedGramMatrix mech C covV T
  let K := Mᵀ * Fx * Htilde.pinv * Hᵀ * SigmaR⁻¹
  have hSigmaRDet : IsUnit SigmaR.det := isUnit_iff_ne_zero.mpr hSigmaR.det_pos.ne'
  have hSigmaRInvMul : SigmaR⁻¹ * SigmaR = 1 := SigmaR.nonsing_inv_mul hSigmaRDet
  have hSigmaRInvSymm : (SigmaR⁻¹)ᵀ = SigmaR⁻¹ := hSigmaR.inv.isHermitian.eq
  have hHtildePinvSymm : Htilde.pinvᵀ = Htilde.pinv :=
    (sharedGramMatrix_posSemidef mech C hCovV T).pinv.isHermitian.eq
  have hKSigmaRKt : K * SigmaR * Kᵀ = Mᵀ * Fx * Htilde.pinv * Fxᵀ * M := by
    have hKt : Kᵀ = SigmaR⁻¹ * H * Htilde.pinv * Fxᵀ * M := by
      simp only [K, transpose_mul, transpose_transpose, hSigmaRInvSymm, hHtildePinvSymm,
        Matrix.mul_assoc]
    calc K * SigmaR * Kᵀ
        = Mᵀ * Fx * Htilde.pinv * Hᵀ * (SigmaR⁻¹ * SigmaR) * SigmaR⁻¹ * H *
            Htilde.pinv * Fxᵀ * M := by
              rw [hKt]
              simp only [K, Matrix.mul_assoc]
      _ = Mᵀ * Fx * (Htilde.pinv * (Hᵀ * SigmaR⁻¹ * H) * Htilde.pinv) * Fxᵀ * M := by
            simp only [hSigmaRInvMul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Mᵀ * Fx * Htilde.pinv * Fxᵀ * M := by
            change Mᵀ * Fx * (Htilde.pinv * Htilde * Htilde.pinv) * Fxᵀ * M = _
            rw [pinv_mul_self_mul_pinv]
  rw [processedNoiseCov_def]
  change processedNoiseMap sys mech C covV T M *
      Matrix.fromBlocks (localNoiseCov sys T) 0 0 SigmaR *
      (processedNoiseMap sys mech C covV T M)ᵀ =
    Mᵀ * localNoiseCov sys T * M + Mᵀ * Fx * Htilde.pinv * Fxᵀ * M
  rw [← hKSigmaRKt]
  have hmap_eq : processedNoiseMap sys mech C covV T M =
      Matrix.of fun r c ↦ match c with
        | Sum.inl i => Mᵀ r i
        | Sum.inr j => -K r j := rfl
  rw [hmap_eq]
  generalize K = K'
  ext r₁' r₂'
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  simp only [Finset.sum_neg_distrib, neg_mul, mul_neg, neg_neg]

/-! ### 3. Undetectable Attack Condition (Lemma 3.1, Eq. (17)) -/

omit [∀ j, DecidableEq (n j)] in
/-- Kronecker factorization $\tilde{H}^+ \tilde{H} = I_T \otimes (S_{-1} C_{-1})^+ (S_{-1} C_{-1})$
of the estimable interconnection subspace projector (`main.tex:635`). -/
theorem sharedGram_proj_eq
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ) :
    (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
        ((aggSelectionMatrix mech * aggOutputMatrix C).pinv *
          (aggSelectionMatrix mech * aggOutputMatrix C)) := by
  classical
  have hproj := (pinv_mul_self_of_posDef_gram (sharedObsMatrix mech C T)
    (sharedNoiseCov_posDef mech hCovV T)).1
  rw [sharedGramMatrix_def, hproj, sharedObsMatrix_def, Matrix.pinv_kronecker, Matrix.pinv_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **Undetectable Attack Lemma (Lemma 3.1, `eq:undet_attack_lemma_cond`, Eq. (17),
`main.tex:622-649`)**: if
$\mathrm{Im}(B_1^a) \subseteq \mathrm{Im}(B_1 [I - (S_{-1} C_{-1})^+ (S_{-1} C_{-1})])$, then
$M^T F_{\tilde{a}} = 0$, so every attack input is completely eliminated by the null-space
projection. -/
theorem undetectable_attack_of_range_le {k : Type*} [Fintype k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (hrange : LinearMap.range sys.Ba₁.mulVecLin ≤
      LinearMap.range (sys.B₁ *
        (1 - (aggSelectionMatrix mech * aggOutputMatrix C).pinv *
          (aggSelectionMatrix mech * aggOutputMatrix C))).mulVecLin) :
    Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ sys.Ba₁ = 0 := by
  classical
  let Z := (aggSelectionMatrix mech * aggOutputMatrix C).pinv *
    (aggSelectionMatrix mech * aggOutputMatrix C)
  have h1sub :
      (1 : Matrix (Fin T × ((j : I) × n j)) (Fin T × ((j : I) × n j)) ℝ) -
        (sharedGramMatrix mech C covV T).pinv * sharedGramMatrix mech C covV T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (1 - Z) := by
    rw [sharedGram_proj_eq mech C hCovV T]
    ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
    simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply]
    by_cases ht : t₁ = t₂
    · subst ht
      by_cases hi : i₁ = i₂
      · subst hi; simp [Z]
      · simp [Z, hi]
    · simp [ht]
  have hElim :
      Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (sys.B₁ * (1 - Z)))) = 0 := by
    have h := hM.2
    rw [impulseToeplitz_eq_mul_kronecker (Z := sys.B₁), h1sub, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one] at h
    exact h
  have hcol : ∀ r : r₁, ∃ v : ((j : I) × n j) → ℝ,
      (sys.B₁ * (1 - Z)) *ᵥ v = sys.Ba₁.col r := by
    intro r
    have hmem : sys.Ba₁.col r ∈ LinearMap.range sys.Ba₁.mulVecLin := by
      refine ⟨Pi.single r 1, ?_⟩
      ext i
      simp [mulVec, dotProduct, col_apply, Pi.single_apply]
    obtain ⟨v, hv⟩ := hrange hmem
    exact ⟨v, hv⟩
  choose Pcol hPcol using hcol
  let P : Matrix ((j : I) × n j) r₁ ℝ := Matrix.of fun i r ↦ Pcol r i
  have hBP : (sys.B₁ * (1 - Z)) * P = sys.Ba₁ := by
    ext i r
    have h := congrFun (hPcol r) i
    simpa [P, Matrix.mul_apply, mulVec, dotProduct, col_apply] using h
  rw [impulseToeplitz_eq_mul_kronecker (Z := sys.Ba₁)]
  calc Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.Ba₁))
      = Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
          (((1 : Matrix (Fin T) (Fin T) ℝ) * (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
            ((sys.B₁ * (1 - Z)) * P))) := by
              rw [hBP, Matrix.mul_one]
    _ = (Mᵀ * (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (sys.B₁ * (1 - Z))))) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ P) := by
            rw [Matrix.mul_kronecker_mul]
            simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hElim, Matrix.zero_mul]

end MeasurementProcessing

/-! ### 4. Two-Subsystem Example (`main.tex:669-680`) -/

/-- Three-state subsystem $1$ coupled to a two-state subsystem $2$ (`main.tex:669-675`). -/
noncomputable def twoSubsysDyn :
    SubsystemDynamics (Fin 3) ((_ : Fin 1) × Fin 2) (Fin 3) (Fin 1) where
  A₁ := !![(1 : ℝ), 0, -1; 0, 1, -1; 1, 1, 1]
  B₁ := Matrix.of fun (i : Fin 3) (jk : (_ : Fin 1) × Fin 2) ↦
    (!![(1 : ℝ), 0; 0, 1; 0, 0]) i jk.2
  C₁ := 1
  Ba₁ := !![(1 : ℝ); 0; 0]
  covW₁ := 1
  covV₁ := 1
  covX0 := 1
  hCovW₁ := Matrix.PosDef.one
  hCovV₁ := Matrix.PosDef.one
  hCovX0 := Matrix.PosSemidef.one

/-- Case (i) privacy mechanism $S_2 = [0 \;\; 1]$ sharing only the second state of Subsystem $2$
(`main.tex:676-677`). -/
noncomputable def twoSubsysMechCase1 : PrivacyMechanism (Fin 2) (Fin 1) where
  S := !![(0 : ℝ), 1]
  covRTil := 1
  hS := by
    intro v w hvw
    have h1 := congr_fun hvw 1
    simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at h1
    ext i
    rw [Subsingleton.elim i 0]
    exact h1
  hCovRTil := Matrix.PosSemidef.one

/-- Case (i) elimination matrix $M = \begin{bmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \end{bmatrix}^T$
(`main.tex:677`). -/
def twoSubsysElimCase1 : Matrix (Fin 1 × Fin 3) (Fin 2) ℝ :=
  Matrix.of fun (ti : Fin 1 × Fin 3) (j : Fin 2) ↦
    (!![(0 : ℝ), 0; 1, 0; 0, 1]) ti.2 j

/-- Case (ii) privacy mechanism $S_2 = [1 \;\; 0]$ sharing the first state of Subsystem $2$
(`main.tex:678-679`). -/
noncomputable def twoSubsysMechCase2 : PrivacyMechanism (Fin 2) (Fin 1) where
  S := !![(1 : ℝ), 0]
  covRTil := 1
  hS := by
    intro v w hvw
    have h0 := congr_fun hvw 0
    simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Fin.isValue, mul_one] at h0
    ext i
    rw [Subsingleton.elim i 0]
    exact h0
  hCovRTil := Matrix.PosSemidef.one

/-- Case (ii) elimination matrix $M = \begin{bmatrix} 1 & 0 & 0 \\ 0 & 0 & 1 \end{bmatrix}^T$
(`main.tex:679`). -/
def twoSubsysElimCase2 : Matrix (Fin 1 × Fin 3) (Fin 2) ℝ :=
  Matrix.of fun (ti : Fin 1 × Fin 3) (j : Fin 2) ↦
    (!![(1 : ℝ), 0; 0, 0; 0, 1]) ti.2 j

private lemma twoSubsysElimCase1_apply (t : Fin 1) (i : Fin 3) (j : Fin 2) :
    twoSubsysElimCase1 (t, i) j = (!![(0 : ℝ), 0; 1, 0; 0, 1]) i j :=
  rfl

private lemma twoSubsysElimCase2_apply (t : Fin 1) (i : Fin 3) (j : Fin 2) :
    twoSubsysElimCase2 (t, i) j = (!![(1 : ℝ), 0; 0, 0; 0, 1]) i j :=
  rfl

private lemma twoSubsys_pinv_case1 :
    (aggSelectionMatrix (fun _ : Fin 1 ↦ twoSubsysMechCase1) *
      aggOutputMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))).pinv =
    Matrix.of fun (jk : (_ : Fin 1) × Fin 2) (jm : (_ : Fin 1) × Fin 1) ↦
      (!![(0 : ℝ); 1]) jk.2 jm.2 := by
  let A := aggSelectionMatrix (fun _ : Fin 1 ↦ twoSubsysMechCase1) *
    aggOutputMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let G : Matrix ((_ : Fin 1) × Fin 2) ((_ : Fin 1) × Fin 1) ℝ :=
    Matrix.of fun jk jm ↦ (!![(0 : ℝ); 1]) jk.2 jm.2
  refine (IsMoorePenroseInverse.eq_pinv (A := A) (G := G) ?_).symm
  have hAG : A * G = 1 := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    fin_cases j₁; fin_cases j₂; fin_cases r₁; fin_cases r₂; dsimp only
    simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
      blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
      ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_two]
  have hGA : G * A = Matrix.of fun (jk₁ jk₂ : (_ : Fin 1) × Fin 2) ↦
      (!![(0 : ℝ), 0; 0, 1]) jk₁.2 jk₂.2 := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    fin_cases j₁; fin_cases j₂; fin_cases r₁ <;> fin_cases r₂
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta]
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one]
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one]
    · dsimp only
      suffices hcard :
          {x ∈ ({0} : Finset (Fin 1)).sigma (fun _ ↦ ({0} : Finset (Fin 1))) | x.fst = 0}.card =
            1 by
        simpa [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase1,
          blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
          ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one] using hcard
      decide
  have hHermGA : (G * A).IsHermitian := by
    refine IsHermitian.ext fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ ↦ ?_
    rw [hGA]
    fin_cases j₁; fin_cases j₂; fin_cases r₁ <;> fin_cases r₂ <;>
      (dsimp only; simp [Fin.zero_eta, Fin.mk_one])
  refine ⟨?_, ?_, hAG.symm ▸ isHermitian_one, hHermGA⟩
  · rw [hAG, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]

private lemma twoSubsys_pinv_case2 :
    (aggSelectionMatrix (fun _ : Fin 1 ↦ twoSubsysMechCase2) *
      aggOutputMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))).pinv =
    Matrix.of fun (jk : (_ : Fin 1) × Fin 2) (jm : (_ : Fin 1) × Fin 1) ↦
      (!![(1 : ℝ); 0]) jk.2 jm.2 := by
  let A := aggSelectionMatrix (fun _ : Fin 1 ↦ twoSubsysMechCase2) *
    aggOutputMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let G : Matrix ((_ : Fin 1) × Fin 2) ((_ : Fin 1) × Fin 1) ℝ :=
    Matrix.of fun jk jm ↦ (!![(1 : ℝ); 0]) jk.2 jm.2
  refine (IsMoorePenroseInverse.eq_pinv (A := A) (G := G) ?_).symm
  have hAG : A * G = 1 := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    fin_cases j₁; fin_cases j₂; fin_cases r₁; fin_cases r₂; dsimp only
    simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
      blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
      ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_two]
  have hGA : G * A = Matrix.of fun (jk₁ jk₂ : (_ : Fin 1) × Fin 2) ↦
      (!![(1 : ℝ), 0; 0, 0]) jk₁.2 jk₂.2 := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    fin_cases j₁; fin_cases j₂; fin_cases r₁ <;> fin_cases r₂
    · dsimp only
      suffices hcard :
          {x ∈ ({0} : Finset (Fin 1)).sigma (fun _ ↦ ({0} : Finset (Fin 1))) | x.fst = 0}.card =
            1 by
        simpa [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
          blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
          ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta] using hcard
      decide
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one]
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta, Fin.mk_one]
    · dsimp only; simp [A, G, aggSelectionMatrix_def, aggOutputMatrix_def, twoSubsysMechCase2,
        blockDiagonal'_apply, Matrix.one_apply, cast_eq, Matrix.mul_apply,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.zero_eta]
  have hHermGA : (G * A).IsHermitian := by
    refine IsHermitian.ext fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ ↦ ?_
    rw [hGA]
    fin_cases j₁; fin_cases j₂; fin_cases r₁ <;> fin_cases r₂ <;>
      (dsimp only; simp [Fin.zero_eta, Fin.mk_one])
  refine ⟨?_, ?_, hAG.symm ▸ isHermitian_one, hHermGA⟩
  · rw [hAG, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]

/-- Verification of Case (i) of the two-subsystem example (`main.tex:676-677`):
`twoSubsysElimCase1` is a valid elimination matrix for $S_2 = [0 \;\; 1]$ and completely
annihilates the attack response $M^T F_{\tilde{a}} = 0$. -/
theorem twoSubsys_case1_undetectable :
    IsEliminationMatrix twoSubsysDyn
        (fun _ : Fin 1 ↦ twoSubsysMechCase1)
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
        twoSubsysElimCase1 ∧
      twoSubsysElimCase1ᵀ *
        impulseToeplitz 1 twoSubsysDyn.C₁ twoSubsysDyn.A₁ twoSubsysDyn.Ba₁ = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v w hvw
    ext j
    fin_cases j
    · have h1 := congr_fun hvw (0, 1)
      simpa [twoSubsysElimCase1, mulVec, dotProduct, Fin.sum_univ_two] using h1
    · have h2 := congr_fun hvw (0, 2)
      simpa [twoSubsysElimCase1, mulVec, dotProduct, Fin.sum_univ_two] using h2
  · rw [sharedGram_proj_eq _ _ (fun _ ↦ Matrix.PosDef.one) 1, twoSubsys_pinv_case1]
    ext j ⟨t, ⟨k, r⟩⟩
    fin_cases j <;> fin_cases t <;> fin_cases k <;> fin_cases r <;>
      (dsimp only; simp [twoSubsysElimCase1_apply, twoSubsysDyn, aggSelectionMatrix_def,
        aggOutputMatrix_def, twoSubsysMechCase1, blockDiagonal'_apply, Matrix.one_apply,
        cast_eq, Matrix.mul_apply, Fintype.sum_prod_type, ← Finset.univ_sigma_univ,
        Finset.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one])
  · ext j ⟨t, r⟩
    fin_cases j <;> fin_cases t <;> fin_cases r <;>
      (dsimp only; simp [twoSubsysElimCase1_apply, twoSubsysDyn, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one])

/-- Verification of Case (ii) of the two-subsystem example (`main.tex:678-679`):
`twoSubsysElimCase2` is a valid elimination matrix for $S_2 = [1 \;\; 0]$ and preserves the
attack signature ($M^T F_{\tilde{a}} \neq 0$). -/
theorem twoSubsys_case2_detectable :
    IsEliminationMatrix twoSubsysDyn
        (fun _ : Fin 1 ↦ twoSubsysMechCase2)
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
        twoSubsysElimCase2 ∧
      twoSubsysElimCase2ᵀ *
        impulseToeplitz 1 twoSubsysDyn.C₁ twoSubsysDyn.A₁ twoSubsysDyn.Ba₁ ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v w hvw
    ext j
    fin_cases j
    · have h0 := congr_fun hvw (0, 0)
      simpa [twoSubsysElimCase2, mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h2 := congr_fun hvw (0, 2)
      simpa [twoSubsysElimCase2, mulVec, dotProduct, Fin.sum_univ_two] using h2
  · rw [sharedGram_proj_eq _ _ (fun _ ↦ Matrix.PosDef.one) 1, twoSubsys_pinv_case2]
    ext j ⟨t, ⟨k, r⟩⟩
    fin_cases j <;> fin_cases t <;> fin_cases k <;> fin_cases r <;>
      (dsimp only; simp [twoSubsysElimCase2_apply, twoSubsysDyn, aggSelectionMatrix_def,
        aggOutputMatrix_def, twoSubsysMechCase2, blockDiagonal'_apply, Matrix.one_apply,
        cast_eq, Matrix.mul_apply, Fintype.sum_prod_type, ← Finset.univ_sigma_univ,
        Finset.sum_sigma, Fin.sum_univ_three, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one])
  · intro h0
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 1 × Fin 1) ℝ ↦ X 0 (0, 0)) h0
    simp [twoSubsysElimCase2_apply, twoSubsysDyn, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three] at h00

end Papers.arxiv_2006_13416

end
