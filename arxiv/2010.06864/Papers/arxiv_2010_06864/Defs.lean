module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Zhao, Lei Guo, "Towards a Theoretical
   Foundation of PID Control for Uncertain Nonlinear Systems", arXiv:2010.06864v2,
   https://arxiv.org/abs/2010.06864v2, DOI: https://doi.org/10.1016/j.automatica.2022.110360.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Core Definitions for PID, PD, and PI Control of Uncertain Nonlinear Systems

Foundational matrix, Jacobian, function-space, parameter-set, and closed-loop trajectory
definitions for Cheng Zhao and Lei Guo, *Towards a Theoretical Foundation of PID Control for
Uncertain Nonlinear Systems* (`arXiv:2010.06864v2`, *Automatica* 2022).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2010_06864`:

- **Matrix operator norms, symmetrization, and extremal eigenvalues**:
  `matOpNorm`, `matOpNorm_eq_sSup_unitSphere`, `matOpNorm_transpose`, `symmPart`,
  `inner_symmPart_toEuclideanLin`, `matOpNorm_symmPart_le`, `minEig`, `maxEig`,
  `posDef_iff_minEig_pos`, `smul_one_le_of_le_minEig`, `matOpNorm_eq_maxEig_of_posSemidef`.
- **Euclidean Jacobians and partial Jacobians**:
  `jacobianMat`, `toEuclideanLin_jacobianMat`, `matOpNorm_jacobianMat`, `jacobianMat_apply`,
  `jacobianMat_apply_deriv`, `partialJacX₁`, `partialJacX₂`, `partialJacU`, `partialJacState`,
  `partialJacInput`.
- **Uncertain function spaces, controller parameter sets, and closed-loop solutions**:
  `funcSpacePID`, `funcSpacePID_mono`, `kBar`, `omegaPID`, `pidControlLaw`, `IsClosedLoopPIDSol`,
  `hasDerivWithinAt_regError`, `pidControlLaw_eq_deriv_of_pos`, `funcSpacePD`, `omegaPD`,
  `pdControlLaw`, `IsClosedLoopPDSol`, `funcSpacePI`, `omegaPI`, `omegaPIPrime`, `piControlLaw`,
  `IsClosedLoopPISol`.
- **Parameter-set openness, unboundedness, semi-cone, and strict inclusion**:
  `isOpen_omegaPID`, `mem_omegaPID_of_diag_ge`, `omegaPID_nonempty`, `not_bddAbove_norm_omegaPID`,
  `smul_mem_omegaPID_of_one_le`, `isOpen_omegaPD`, `mem_omegaPD_of_diag_gt`, `omegaPD_nonempty`,
  `not_isBounded_omegaPD`, `smul_mem_omegaPD_of_one_le`, `isOpen_omegaPI`, `isOpen_omegaPIPrime`,
  `mem_omegaPI_of_ge`, `omegaPI_nonempty`, `not_isBounded_omegaPI`, `omegaPI_ssubset_omegaPIPrime`.
- **Concrete coupled non-affine two-dimensional MIMO witnesses**:
  `coupledNonlinearPlant2D`, `coupledNonlinearPlant2D_mem_funcSpacePID`,
  `not_isHermitian_partialJacU_coupledNonlinearPlant2D`, `coupledPDPlant2D`,
  `coupledPDPlant2D_mem_funcSpacePD`, `not_isHermitian_partialJacU_coupledPDPlant2D`,
  `coupledPIPlant2D`, `coupledPIPlant2D_mem_funcSpacePI`,
  `not_isHermitian_partialJacInput_coupledPIPlant2D`.

## Source correspondence

Corresponds to Sections 2, 3, and 6.2 of `arXiv:2010.06864v2` (`PID_4.tex`):
- Section 2.1 (Notations): `matOpNorm`, `matOpNorm_eq_sSup_unitSphere`, `symmPart`, `minEig`,
  `maxEig`, `jacobianMat`, `jacobianMat_apply`, `jacobianMat_apply_deriv`.
- Section 2.2 & Section 3.1 (Eqs. (1)–(3), Definitions 1–2): `funcSpacePID`,
  `funcSpacePID_mono`, `kBar`, `omegaPID`, `pidControlLaw`, `IsClosedLoopPIDSol`,
  `hasDerivWithinAt_regError`.
- Section 3.1 & Section 6.2 (Remark 3.1): `isOpen_omegaPID`, `mem_omegaPID_of_diag_ge`,
  `omegaPID_nonempty`, `not_bddAbove_norm_omegaPID`, `smul_mem_omegaPID_of_one_le`.
- Section 3.2 (PD function space, Eq. (4), Eq. (5), Remark 3.5): `funcSpacePD`, `omegaPD`,
  `pdControlLaw`, `IsClosedLoopPDSol`, `isOpen_omegaPD`, `mem_omegaPD_of_diag_gt`,
  `omegaPD_nonempty`, `not_isBounded_omegaPD`, `smul_mem_omegaPD_of_one_le`.
- Section 3.3 (PI system Eq. (6), controller Eq. (7), Remark 3.6, `Ω'_pi`):
  `funcSpacePI`, `omegaPI`, `omegaPIPrime`, `piControlLaw`, `IsClosedLoopPISol`,
  `isOpen_omegaPI`, `isOpen_omegaPIPrime`, `mem_omegaPI_of_ge`, `omegaPI_nonempty`,
  `not_isBounded_omegaPI`, `omegaPI_ssubset_omegaPIPrime`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2010_06864

/-! ### 1. Matrix Operator Norm, Symmetrization, and Extremal Eigenvalues -/

section MatrixOpNorm

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- The Euclidean (`L²`) operator norm of a real `κ × ι` matrix, defined as the operator norm of
the induced continuous linear map on Euclidean space. -/
def matOpNorm (P : Matrix κ ι ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin P).toContinuousLinearMap‖

theorem matOpNorm_def (P : Matrix κ ι ℝ) :
    matOpNorm P = ‖(Matrix.toEuclideanLin P).toContinuousLinearMap‖ := by
  rw [matOpNorm]

/-- The Euclidean operator norm of a matrix is nonnegative. -/
theorem matOpNorm_nonneg (P : Matrix κ ι ℝ) : 0 ≤ matOpNorm P :=
  norm_nonneg _

@[simp]
theorem matOpNorm_zero : matOpNorm (0 : Matrix κ ι ℝ) = 0 := by
  simp [matOpNorm]

@[simp]
theorem matOpNorm_neg (P : Matrix κ ι ℝ) : matOpNorm (-P) = matOpNorm P := by
  simp [matOpNorm]

@[simp]
theorem matOpNorm_smul (c : ℝ) (P : Matrix κ ι ℝ) : matOpNorm (c • P) = |c| * matOpNorm P := by
  simp [matOpNorm, norm_smul]

/-- Triangle inequality for the Euclidean matrix operator norm. -/
theorem matOpNorm_add_le (P Q : Matrix κ ι ℝ) :
    matOpNorm (P + Q) ≤ matOpNorm P + matOpNorm Q := by
  simpa [matOpNorm, map_add] using
    norm_add_le (Matrix.toEuclideanLin P).toContinuousLinearMap
      (Matrix.toEuclideanLin Q).toContinuousLinearMap

/-- Submultiplicativity of the Euclidean matrix operator norm. -/
theorem matOpNorm_mul_le {μ : Type*} [Fintype μ] [DecidableEq μ]
    (P : Matrix κ ι ℝ) (Q : Matrix ι μ ℝ) :
    matOpNorm (P * Q) ≤ matOpNorm P * matOpNorm Q := by
  have hcomp :
      (Matrix.toEuclideanLin (P * Q)).toContinuousLinearMap =
        (Matrix.toEuclideanLin P).toContinuousLinearMap.comp
          (Matrix.toEuclideanLin Q).toContinuousLinearMap := by
    ext x i
    change ((P * Q) *ᵥ x.ofLp) i = (P *ᵥ (Q *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  rw [matOpNorm, matOpNorm, matOpNorm, hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Action bound `‖P x‖ ≤ matOpNorm P * ‖x‖` on Euclidean space. -/
theorem norm_toEuclideanLin_le_matOpNorm (P : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖P.toEuclideanLin x‖ ≤ matOpNorm P * ‖x‖ :=
  (Matrix.toEuclideanLin P).toContinuousLinearMap.le_opNorm x

/-- Characterization of an upper bound on `matOpNorm P` via its action on Euclidean vectors. -/
theorem matOpNorm_le_iff (P : Matrix κ ι ℝ) {C : ℝ} (hC : 0 ≤ C) :
    matOpNorm P ≤ C ↔ ∀ x : EuclideanSpace ℝ ι, ‖P.toEuclideanLin x‖ ≤ C * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_iff hC

/-- The Euclidean operator norm is invariant under matrix transposition. -/
theorem matOpNorm_transpose [DecidableEq κ] (P : Matrix κ ι ℝ) :
    matOpNorm Pᵀ = matOpNorm P := by
  open scoped Matrix.Norms.L2Operator in
  have h := Matrix.l2_opNorm_conjTranspose P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

@[simp]
theorem matOpNorm_one [Nonempty ι] : matOpNorm (1 : Matrix ι ι ℝ) = 1 := by
  have h1 : (Matrix.toEuclideanLin (1 : Matrix ι ι ℝ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
    ext x i
    simp [Matrix.toEuclideanLin]
  have : Nontrivial (EuclideanSpace ℝ ι) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h
    simp at this
  rw [matOpNorm, h1, ContinuousLinearMap.norm_id]

/-- Unit-sphere supremum characterization `matOpNorm P = sup_{‖x‖ = 1} ‖P x‖` for a matrix with
nonempty column index type. -/
theorem matOpNorm_eq_sSup_unitSphere [Nonempty ι] (P : Matrix κ ι ℝ) :
    matOpNorm P =
      sSup ((fun x : EuclideanSpace ℝ ι ↦ ‖P.toEuclideanLin x‖) '' {x | ‖x‖ = 1}) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨v, hv_norm, _, hv_eq⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self P
  have hgreat :
      IsGreatest ((fun x : EuclideanSpace ℝ ι ↦ ‖P.toEuclideanLin x‖) '' {x | ‖x‖ = 1})
        (matOpNorm P) := by
    refine ⟨⟨v, hv_norm, hv_eq⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc ‖P.toEuclideanLin x‖ ≤ matOpNorm P * ‖x‖ := norm_toEuclideanLin_le_matOpNorm P x
      _ = matOpNorm P := by rw [hx, mul_one]
  exact hgreat.csSup_eq.symm

end MatrixOpNorm

section SymmPart

/-- The symmetric part `Sym[P] = (P + Pᵀ) / 2` of a real square matrix `P`. -/
def symmPart {ι : Type*} (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (P + Pᵀ)

theorem symmPart_def {ι : Type*} (P : Matrix ι ι ℝ) :
    symmPart P = (1 / 2 : ℝ) • (P + Pᵀ) := by
  rw [symmPart]

@[simp]
theorem symmPart_apply {ι : Type*} (P : Matrix ι ι ℝ) (i j : ι) :
    symmPart P i j = (P i j + P j i) / 2 := by
  simp [symmPart, div_eq_inv_mul]

@[simp]
theorem symmPart_transpose {ι : Type*} (P : Matrix ι ι ℝ) : (symmPart P)ᵀ = symmPart P := by
  ext i j; simp [add_comm]

/-- The symmetric part of any real square matrix is symmetric (`IsHermitian`). -/
theorem isHermitian_symmPart {ι : Type*} (P : Matrix ι ι ℝ) : (symmPart P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symmPart_transpose P

/-- Taking the symmetric part leaves any symmetric (`IsHermitian`) matrix unchanged. -/
theorem symmPart_of_isHermitian {ι : Type*} {P : Matrix ι ι ℝ} (hP : P.IsHermitian) :
    symmPart P = P := by
  have hT : Pᵀ = P := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP
  ext i j
  have hij : P j i = P i j := congr_fun (congr_fun hT i) j
  simp [hij]

@[simp]
theorem symmPart_zero {ι : Type*} : symmPart (0 : Matrix ι ι ℝ) = 0 := by
  simp [symmPart]

@[simp]
theorem symmPart_add {ι : Type*} (P Q : Matrix ι ι ℝ) :
    symmPart (P + Q) = symmPart P + symmPart Q := by
  ext i j; simp; ring

@[simp]
theorem symmPart_sub {ι : Type*} (P Q : Matrix ι ι ℝ) :
    symmPart (P - Q) = symmPart P - symmPart Q := by
  ext i j; simp; ring

@[simp]
theorem symmPart_neg {ι : Type*} (P : Matrix ι ι ℝ) : symmPart (-P) = -symmPart P := by
  ext i j; simp; ring

@[simp]
theorem symmPart_smul {ι : Type*} (c : ℝ) (P : Matrix ι ι ℝ) :
    symmPart (c • P) = c • symmPart P := by
  ext i j; simp; ring

@[simp]
theorem symmPart_one {ι : Type*} [DecidableEq ι] : symmPart (1 : Matrix ι ι ℝ) = 1 :=
  symmPart_of_isHermitian Matrix.isHermitian_one

/-- The quadratic form of `symmPart P` coincides with the quadratic form of `P`. -/
theorem inner_symmPart_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, (symmPart P).toEuclideanLin x⟫_ℝ = ⟪x, P.toEuclideanLin x⟫_ℝ := by
  have hT : ⟪x, Pᵀ.toEuclideanLin x⟫_ℝ = ⟪x, P.toEuclideanLin x⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  rw [symmPart, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    real_inner_smul_right, inner_add_right, hT]
  ring

/-- Bilinear Cauchy–Schwarz bound `|⟪x, P y⟫| ≤ matOpNorm P * ‖x‖ * ‖y‖`. -/
theorem abs_inner_toEuclideanLin_le_matOpNorm {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (P : Matrix κ ι ℝ) (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    |⟪x, P.toEuclideanLin y⟫_ℝ| ≤ matOpNorm P * ‖x‖ * ‖y‖ := by
  calc |⟪x, P.toEuclideanLin y⟫_ℝ|
      ≤ ‖x‖ * ‖P.toEuclideanLin y‖ := abs_real_inner_le_norm x (P.toEuclideanLin y)
    _ ≤ ‖x‖ * (matOpNorm P * ‖y‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_matOpNorm P y) (norm_nonneg x)
    _ = matOpNorm P * ‖x‖ * ‖y‖ := by ring

/-- Symmetrization does not increase the Euclidean operator norm. -/
theorem matOpNorm_symmPart_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) :
    matOpNorm (symmPart P) ≤ matOpNorm P := by
  calc matOpNorm (symmPart P)
      = |(1 / 2 : ℝ)| * matOpNorm (P + Pᵀ) := by rw [symmPart, matOpNorm_smul]
    _ ≤ (1 / 2 : ℝ) * (matOpNorm P + matOpNorm Pᵀ) := by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left (matOpNorm_add_le P Pᵀ) (by norm_num)
    _ = matOpNorm P := by rw [matOpNorm_transpose]; ring

end SymmPart

section ExtremalEigenvalues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The smallest real eigenvalue `λ_min(S)` of a real symmetric (`IsHermitian`) matrix `S`. -/
def minEig {S : Matrix ι ι ℝ} (hS : S.IsHermitian) : ℝ :=
  hS.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- The largest real eigenvalue `λ_max(S)` of a real symmetric (`IsHermitian`) matrix `S`. -/
def maxEig {S : Matrix ι ι ℝ} (hS : S.IsHermitian) : ℝ :=
  hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩

theorem minEig_def {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    minEig hS = hS.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [minEig]

theorem maxEig_def {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    maxEig hS = hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [maxEig]

/-- The smallest eigenvalue is bounded above by the largest eigenvalue. -/
theorem minEig_le_maxEig {S : Matrix ι ι ℝ} (hS : S.IsHermitian) : minEig hS ≤ maxEig hS :=
  hS.eigenvalues₀_antitone (Fin.zero_le _)

/-- Lower Rayleigh quotient bound `minEig hS * ‖x‖ ^ 2 ≤ ⟪x, S x⟫`. -/
theorem minEig_mul_norm_sq_le_inner {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    minEig hS * ‖x‖ ^ 2 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ :=
  hS.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x

/-- Upper Rayleigh quotient bound `⟪x, S x⟫ ≤ maxEig hS * ‖x‖ ^ 2`. -/
theorem inner_le_maxEig_mul_norm_sq {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, S.toEuclideanLin x⟫_ℝ ≤ maxEig hS * ‖x‖ ^ 2 :=
  hS.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x

/-- The smallest eigenvalue of a positive definite matrix is strictly positive. -/
theorem minEig_pos_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < minEig hS.isHermitian := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hpos := hS.eigenvalues_pos (e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
  simpa [minEig, Matrix.IsHermitian.eigenvalues, e] using hpos

/-- The largest eigenvalue of a positive definite matrix is strictly positive. -/
theorem maxEig_pos_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < maxEig hS.isHermitian :=
  (minEig_pos_of_posDef hS).trans_le (minEig_le_maxEig hS.isHermitian)

/-- A real symmetric matrix is positive definite if and only if its smallest eigenvalue is
strictly positive. -/
theorem posDef_iff_minEig_pos {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    S.PosDef ↔ 0 < minEig hS :=
  ⟨minEig_pos_of_posDef, hS.posDef_of_eigenvalues₀_last_pos⟩

omit [Nonempty ι] in
private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (M : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]

/-- A real symmetric matrix `S` satisfies `c • 1 ≤ S` in the Loewner order if and only if
`c ≤ minEig hS`. -/
theorem smul_one_le_of_le_minEig {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (c : ℝ) :
    c ≤ minEig hS ↔ c • (1 : Matrix ι ι ℝ) ≤ S := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have h1_act (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
    ext i; simp [Matrix.toEuclideanLin]
  constructor
  · intro hc
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one, hS.eq]
    · let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hinner : star v ⬝ᵥ ((S - c • 1) *ᵥ v) = ⟪x, S.toEuclideanLin x⟫_ℝ - c * ‖x‖ ^ 2 := by
        rw [← inner_toEuclideanLin_eq_dotProduct_mulVec (S - c • 1) x, map_sub, map_smul,
          LinearMap.sub_apply, LinearMap.smul_apply, h1_act, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hinner]
      nlinarith [minEig_mul_norm_sq_le_inner hS x, sq_nonneg ‖x‖]
  · rintro ⟨_, hpsd⟩
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set idx : Fin (Fintype.card ι) :=
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let u : EuclideanSpace ℝ ι := b idx
    have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
    have hu_eig : S.toEuclideanLin u = minEig hS • u :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    have hnonneg : 0 ≤ ⟪u, (S - c • 1).toEuclideanLin u⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dotProduct_mulVec]; exact hpsd u.ofLp
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1_act, inner_sub_right,
      real_inner_smul_right, hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu_norm, one_pow, mul_one, mul_one] at hnonneg
    linarith

/-- The Euclidean operator norm of a positive semidefinite matrix equals its largest eigenvalue. -/
theorem matOpNorm_eq_maxEig_of_posSemidef {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    matOpNorm S = maxEig hS.isHermitian := by
  open scoped Matrix.Norms.L2Operator in
  exact hS.l2_opNorm_eq_eigenvalues₀_zero

end ExtremalEigenvalues

/-! ### 2. Euclidean Jacobian and Partial Jacobian Matrices -/

section Jacobians

/-- The `m × n` Jacobian matrix of a map `Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`
at `x`, represented in the standard orthonormal bases. -/
def jacobianMat {n m : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ Φ x).toLinearMap

theorem jacobianMat_def {n m : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMat Φ x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ Φ x).toLinearMap := by
  rw [jacobianMat]

/-- The Euclidean linear map associated to `jacobianMat Φ x` is the Fréchet derivative
`fderiv ℝ Φ x`. -/
@[simp]
theorem toEuclideanLin_jacobianMat {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMat Φ x).toEuclideanLin = (fderiv ℝ Φ x).toLinearMap := by
  rw [jacobianMat, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]

/-- Applying `jacobianMat Φ x` to a vector `v` yields `fderiv ℝ Φ x v`. -/
theorem toEuclideanLin_jacobianMat_apply {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    (jacobianMat Φ x).toEuclideanLin v = fderiv ℝ Φ x v := by
  rw [toEuclideanLin_jacobianMat]; rfl

/-- The Euclidean norm of `jacobianMat Φ x` acting on `v` equals `‖fderiv ℝ Φ x v‖`. -/
theorem norm_toEuclideanLin_jacobianMat {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    ‖(jacobianMat Φ x).toEuclideanLin v‖ = ‖fderiv ℝ Φ x v‖ := by
  rw [toEuclideanLin_jacobianMat_apply]

/-- The Euclidean operator norm of `jacobianMat Φ x` equals the operator norm of `fderiv ℝ Φ x`. -/
@[simp]
theorem matOpNorm_jacobianMat {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    matOpNorm (jacobianMat Φ x) = ‖fderiv ℝ Φ x‖ := by
  rw [matOpNorm, toEuclideanLin_jacobianMat]
  congr 1

/-- Entry `(i, j)` of `jacobianMat Φ x` equals the `i`-th coordinate of `fderiv ℝ Φ x e_j`. -/
theorem jacobianMat_apply_eq_fderiv {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin n) :
    jacobianMat Φ x i j = fderiv ℝ Φ x (EuclideanSpace.single j 1) i := by
  rw [jacobianMat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  rfl

/-- Entry `(i, j)` of `jacobianMat Φ x` at a differentiability point equals the Fréchet derivative
of the `i`-th coordinate function evaluated on the `j`-th standard basis vector. -/
theorem jacobianMat_apply {n m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin m) (j : Fin n) :
    jacobianMat Φ x i j = fderiv ℝ (fun z ↦ Φ z i) x (EuclideanSpace.single j 1) := by
  have hcomp : HasFDerivAt (fun z ↦ Φ z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Φ x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [jacobianMat_apply_eq_fderiv, hcomp.fderiv]; rfl

/-- Entry `(i, j)` of `jacobianMat Φ x` at a differentiability point equals the partial derivative
`∂(Φ_i)/∂x_j (x)` along the `j`-th coordinate axis. -/
theorem jacobianMat_apply_deriv {n m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin m) (j : Fin n) :
    jacobianMat Φ x i j =
      deriv (fun s : ℝ ↦ Φ (x + s • EuclideanSpace.single j 1) i) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hcoord : HasFDerivAt (fun z ↦ Φ z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Φ x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hΦ.hasFDerivAt
  have h0 : x + (0 : ℝ) • EuclideanSpace.single j 1 = x := by simp
  rw [← h0] at hcoord
  have hderiv : HasDerivAt (fun s : ℝ ↦ Φ (x + s • EuclideanSpace.single j 1) i)
      (fderiv ℝ Φ x (EuclideanSpace.single j 1) i) 0 := by
    simpa [Function.comp_def] using hcoord.comp_hasDerivAt (0 : ℝ) hline
  rw [jacobianMat_apply_eq_fderiv, hderiv.deriv]

/-- Partial Jacobian `∂f/∂x₁` of a second-order plant `f(x₁, x₂, u)` with respect to `x₁`. -/
def partialJacX₁ {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (x₁ x₂ u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMat (fun z ↦ f (z, x₂, u)) x₁

/-- Partial Jacobian `∂f/∂x₂` of a second-order plant `f(x₁, x₂, u)` with respect to `x₂`. -/
def partialJacX₂ {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (x₁ x₂ u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMat (fun z ↦ f (x₁, z, u)) x₂

/-- Partial Jacobian `∂f/∂u` of a second-order plant `f(x₁, x₂, u)` with respect to `u`. -/
def partialJacU {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (x₁ x₂ u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMat (fun z ↦ f (x₁, x₂, z)) u

/-- Partial Jacobian `∂f/∂x` of a first-order plant `f(x, u)` with respect to the state `x`. -/
def partialJacState {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMat (fun z ↦ f (z, u)) x

/-- Partial Jacobian `∂f/∂u` of a first-order plant `f(x, u)` with respect to the input `u`. -/
def partialJacInput {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMat (fun z ↦ f (x, z)) u

theorem partialJacX₁_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (x₁ x₂ u : EuclideanSpace ℝ (Fin n)) :
    partialJacX₁ f x₁ x₂ u = jacobianMat (fun z ↦ f (z, x₂, u)) x₁ := by rw [partialJacX₁]

theorem partialJacX₂_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (x₁ x₂ u : EuclideanSpace ℝ (Fin n)) :
    partialJacX₂ f x₁ x₂ u = jacobianMat (fun z ↦ f (x₁, z, u)) x₂ := by rw [partialJacX₂]

theorem partialJacU_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (x₁ x₂ u : EuclideanSpace ℝ (Fin n)) :
    partialJacU f x₁ x₂ u = jacobianMat (fun z ↦ f (x₁, x₂, z)) u := by rw [partialJacU]

theorem partialJacState_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u : EuclideanSpace ℝ (Fin n)) :
    partialJacState f x u = jacobianMat (fun z ↦ f (z, u)) x := by rw [partialJacState]

theorem partialJacInput_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u : EuclideanSpace ℝ (Fin n)) :
    partialJacInput f x u = jacobianMat (fun z ↦ f (x, z)) u := by rw [partialJacInput]

end Jacobians

/-! ### 3. Uncertain Function Spaces, Parameter Sets, and Closed-Loop Systems -/

section PIDSystem

/-- The class `ℱ_{L₁, L₂, b_min}` of continuously differentiable second-order uncertain MIMO plants
whose state partial Jacobians are uniformly bounded in operator norm by `L₁`, `L₂` and whose
symmetrized control Jacobian satisfies `b_min • I_n ≤ Sym[∂f/∂u]`. -/
def funcSpacePID (n : ℕ) (L₁ L₂ b_min : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) :=
  {f | ContDiff ℝ 1 f ∧
    (∀ x₁ x₂ u, matOpNorm (partialJacX₁ f x₁ x₂ u) ≤ L₁) ∧
    (∀ x₁ x₂ u, matOpNorm (partialJacX₂ f x₁ x₂ u) ≤ L₂) ∧
    (∀ x₁ x₂ u, b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmPart (partialJacU f x₁ x₂ u))}

theorem mem_funcSpacePID_iff {n : ℕ} {L₁ L₂ b_min : ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)} :
    f ∈ funcSpacePID n L₁ L₂ b_min ↔
      ContDiff ℝ 1 f ∧
        (∀ x₁ x₂ u, matOpNorm (partialJacX₁ f x₁ x₂ u) ≤ L₁) ∧
        (∀ x₁ x₂ u, matOpNorm (partialJacX₂ f x₁ x₂ u) ≤ L₂) ∧
        (∀ x₁ x₂ u,
          b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmPart (partialJacU f x₁ x₂ u)) :=
  Iff.rfl

/-- Monotonicity of `funcSpacePID`: enlarging the sensitivity bounds `L₁`, `L₂` or lowering the
control-gain lower bound `b_min` enlarges the uncertain plant class. -/
theorem funcSpacePID_mono {n : ℕ} {L₁ L₁' L₂ L₂' b_min b_min' : ℝ}
    (hL₁ : L₁ ≤ L₁') (hL₂ : L₂ ≤ L₂') (hb : b_min' ≤ b_min) :
    funcSpacePID n L₁ L₂ b_min ⊆ funcSpacePID n L₁' L₂' b_min' := by
  intro f ⟨hC, h1, h2, hu⟩
  refine ⟨hC, fun x₁ x₂ u ↦ (h1 x₁ x₂ u).trans hL₁, fun x₁ x₂ u ↦ (h2 x₁ x₂ u).trans hL₂,
    fun x₁ x₂ u ↦ le_trans ?_ (hu x₁ x₂ u)⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hb)

/-- Auxiliary quantity `k̄ = (L₁ + L₂)(k_p + k_d) / b_min` entering the PID and PD gain sets. -/
def kBar (L₁ L₂ b_min kp kd : ℝ) : ℝ :=
  (L₁ + L₂) * (kp + kd) / b_min

theorem kBar_def (L₁ L₂ b_min kp kd : ℝ) :
    kBar L₁ L₂ b_min kp kd = (L₁ + L₂) * (kp + kd) / b_min := by rw [kBar]

/-- The three-dimensional stabilizing PID gain parameter set `Ω_pid` of triples `(k_p, k_i, k_d)`
for uncertainty parameters `(L₁, L₂, b_min)`. -/
def omegaPID (L₁ L₂ b_min : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
    2 * p.2.1 * p.2.2 + kBar L₁ L₂ b_min p.1 p.2.2 < p.1 ^ 2 ∧
    p.1 / b_min + kBar L₁ L₂ b_min p.1 p.2.2 < p.2.2 ^ 2}

theorem mem_omegaPID_iff {L₁ L₂ b_min : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ omegaPID L₁ L₂ b_min ↔
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
        2 * p.2.1 * p.2.2 + kBar L₁ L₂ b_min p.1 p.2.2 < p.1 ^ 2 ∧
        p.1 / b_min + kBar L₁ L₂ b_min p.1 p.2.2 < p.2.2 ^ 2 :=
  Iff.rfl

/-- Classical PID feedback law `u(t) = k_p e(t) + k_i ∫_0^t e(s) ds + k_d ė(t)` with regulation
error `e(t) = y* - x₁(t)` and error derivative `ė(t) = -x₂(t)`. -/
def pidControlLaw {n : ℕ} (kp ki kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  kp • (y_star - x₁ t) + ki • (∫ s in (0 : ℝ)..t, (y_star - x₁ s)) + kd • (-x₂ t)

theorem pidControlLaw_def {n : ℕ} (kp ki kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pidControlLaw kp ki kd y_star x₁ x₂ t =
      kp • (y_star - x₁ t) + ki • (∫ s in (0 : ℝ)..t, (y_star - x₁ s)) + kd • (-x₂ t) := by
  rw [pidControlLaw]

/-- A trajectory `(x₁, x₂)` on `[0, ∞)` is a closed-loop PID solution for plant `f`, gains
`(kp, ki, kd)`, and setpoint `y_star` when `x₁` is continuous on `[0, ∞)`, `ẋ₁ = x₂`, and
`ẋ₂ = f(x₁, x₂, u)` on `[0, ∞)` with `u = pidControlLaw kp ki kd y_star x₁ x₂`. -/
def IsClosedLoopPIDSol {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (kp ki kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x₁ (Set.Ici 0) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x₂ (f (x₁ t, x₂ t, pidControlLaw kp ki kd y_star x₁ x₂ t)) (Set.Ici 0) t)

theorem isClosedLoopPIDSol_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    {kp ki kd : ℝ} {y_star : EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsClosedLoopPIDSol f kp ki kd y_star x₁ x₂ ↔
      ContinuousOn x₁ (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x₂
            (f (x₁ t, x₂ t, pidControlLaw kp ki kd y_star x₁ x₂ t)) (Set.Ici 0) t) :=
  Iff.rfl

/-- Along any trajectory with `ẋ₁(t) = x₂(t)` on `[0, ∞)`, the regulation error
`e(t) = y_star - x₁(t)` has derivative `-x₂(t)` within `[0, ∞)`. -/
theorem hasDerivWithinAt_regError {n : ℕ} {y_star : EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx₁ : HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ y_star - x₁ s) (-x₂ t) (Set.Ici 0) t := by
  have h := (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) y_star).sub hx₁
  rwa [zero_sub] at h

/-- On `[0, ∞)`, the within-derivative of `e(s) = y_star - x₁(s)` equals `-x₂(t)`. -/
theorem derivWithin_regError {n : ℕ} {y_star : EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hx₁ : HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t) :
    derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t = -x₂ t :=
  (hasDerivWithinAt_regError hx₁).derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)

/-- On `[0, ∞)`, `pidControlLaw` agrees with writing the derivative term via
`derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t`. -/
theorem pidControlLaw_eq_derivWithin {n : ℕ} (kp ki kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ))
    (hx₁ : HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t) :
    pidControlLaw kp ki kd y_star x₁ x₂ t =
      kp • (y_star - x₁ t) + ki • (∫ s in (0 : ℝ)..t, (y_star - x₁ s)) +
        kd • derivWithin (fun s ↦ y_star - x₁ s) (Set.Ici 0) t := by
  rw [pidControlLaw, derivWithin_regError ht hx₁]

/-- For strictly positive times `t > 0`, `pidControlLaw` agrees with the two-sided derivative
formulation `k_p e(t) + k_i ∫_0^t e(s) ds + k_d deriv e t`. -/
theorem pidControlLaw_eq_deriv_of_pos {n : ℕ} (kp ki kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t)
    (hx₁ : HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t) :
    pidControlLaw kp ki kd y_star x₁ x₂ t =
      kp • (y_star - x₁ t) + ki • (∫ s in (0 : ℝ)..t, (y_star - x₁ s)) +
        kd • deriv (fun s ↦ y_star - x₁ s) t := by
  have he : HasDerivAt (fun s ↦ y_star - x₁ s) (-x₂ t) t :=
    (hasDerivWithinAt_regError hx₁).hasDerivAt (Ici_mem_nhds ht)
  rw [pidControlLaw, he.deriv]

end PIDSystem

section PDSystem

/-- The class `ℱ_{L₁, L₂, b_min, y*}` of uncertain second-order plants in `funcSpacePID` for which
the setpoint `y_star` is an equilibrium of the uncontrolled system (`f(y*, 0, 0) = 0`). -/
def funcSpacePD (n : ℕ) (L₁ L₂ b_min : ℝ) (y_star : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) :=
  {f ∈ funcSpacePID n L₁ L₂ b_min | f (y_star, 0, 0) = 0}

theorem mem_funcSpacePD_iff {n : ℕ} {L₁ L₂ b_min : ℝ} {y_star : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)} :
    f ∈ funcSpacePD n L₁ L₂ b_min y_star ↔
      f ∈ funcSpacePID n L₁ L₂ b_min ∧ f (y_star, 0, 0) = 0 :=
  Iff.rfl

/-- The two-dimensional stabilizing PD gain parameter set `Ω_pd` of pairs `(k_p, k_d)`. -/
def omegaPD (L₁ L₂ b_min : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧
    kBar L₁ L₂ b_min p.1 p.2 < p.1 ^ 2 ∧
    p.1 / b_min + kBar L₁ L₂ b_min p.1 p.2 < p.2 ^ 2}

theorem mem_omegaPD_iff {L₁ L₂ b_min : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaPD L₁ L₂ b_min ↔
      0 < p.1 ∧ 0 < p.2 ∧
        kBar L₁ L₂ b_min p.1 p.2 < p.1 ^ 2 ∧
        p.1 / b_min + kBar L₁ L₂ b_min p.1 p.2 < p.2 ^ 2 :=
  Iff.rfl

/-- Classical PD feedback law `u(t) = k_p e(t) + k_d ė(t)` with `e(t) = y* - x₁(t)` and
`ė(t) = -x₂(t)`. -/
def pdControlLaw {n : ℕ} (kp kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  kp • (y_star - x₁ t) + kd • (-x₂ t)

theorem pdControlLaw_def {n : ℕ} (kp kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pdControlLaw kp kd y_star x₁ x₂ t = kp • (y_star - x₁ t) + kd • (-x₂ t) := by
  rw [pdControlLaw]

/-- The PD control law is the `k_i = 0` specialization of the PID control law. -/
theorem pdControlLaw_eq_pidControlLaw_zero {n : ℕ} (kp kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pdControlLaw kp kd y_star x₁ x₂ t = pidControlLaw kp 0 kd y_star x₁ x₂ t := by
  simp [pdControlLaw, pidControlLaw]

/-- A trajectory `(x₁, x₂)` on `[0, ∞)` is a closed-loop PD solution for plant `f`, gains
`(kp, kd)`, and setpoint `y_star`. -/
def IsClosedLoopPDSol {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (kp kd : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x₁ (Set.Ici 0) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x₂ (f (x₁ t, x₂ t, pdControlLaw kp kd y_star x₁ x₂ t)) (Set.Ici 0) t)

theorem isClosedLoopPDSol_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)}
    {kp kd : ℝ} {y_star : EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsClosedLoopPDSol f kp kd y_star x₁ x₂ ↔
      ContinuousOn x₁ (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x₁ (x₂ t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x₂
            (f (x₁ t, x₂ t, pdControlLaw kp kd y_star x₁ x₂ t)) (Set.Ici 0) t) :=
  Iff.rfl

end PDSystem

section PISystem

/-- The class `ℱ_{L, b_min}` of continuously differentiable first-order uncertain MIMO plants
whose state Jacobian is bounded in operator norm by `L` and whose symmetrized input Jacobian
satisfies `b_min • I_n ≤ Sym[∂f/∂u]`. -/
def funcSpacePI (n : ℕ) (L b_min : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  {f | ContDiff ℝ 1 f ∧
    (∀ x u, matOpNorm (partialJacState f x u) ≤ L) ∧
    (∀ x u, b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmPart (partialJacInput f x u))}

theorem mem_funcSpacePI_iff {n : ℕ} {L b_min : ℝ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    f ∈ funcSpacePI n L b_min ↔
      ContDiff ℝ 1 f ∧
        (∀ x u, matOpNorm (partialJacState f x u) ≤ L) ∧
        (∀ x u, b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmPart (partialJacInput f x u)) :=
  Iff.rfl

/-- Monotonicity of `funcSpacePI` in `(L, b_min)`. -/
theorem funcSpacePI_mono {n : ℕ} {L L' b_min b_min' : ℝ}
    (hL : L ≤ L') (hb : b_min' ≤ b_min) :
    funcSpacePI n L b_min ⊆ funcSpacePI n L' b_min' := by
  intro f ⟨hC, h1, hu⟩
  refine ⟨hC, fun x u ↦ (h1 x u).trans hL, fun x u ↦ le_trans ?_ (hu x u)⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hb)

/-- The two-dimensional MIMO stabilizing PI gain parameter set `Ω_pi` of pairs `(k_p, k_i)`. -/
def omegaPI (L b_min : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 * L + p.2 + L ^ 2 / (4 * b_min) < p.1 ^ 2 * b_min}

theorem mem_omegaPI_iff {L b_min : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaPI L b_min ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1 * L + p.2 + L ^ 2 / (4 * b_min) < p.1 ^ 2 * b_min :=
  Iff.rfl

/-- The larger scalar necessary-and-sufficient PI gain parameter set `Ω'_pi` of pairs `(k_p, k_i)`
satisfying `k_p b_min > L` and `k_i > 0`. -/
def omegaPIPrime (L b_min : ℝ) : Set (ℝ × ℝ) :=
  {p | L < p.1 * b_min ∧ 0 < p.2}

theorem mem_omegaPIPrime_iff {L b_min : ℝ} {p : ℝ × ℝ} :
    p ∈ omegaPIPrime L b_min ↔ L < p.1 * b_min ∧ 0 < p.2 :=
  Iff.rfl

/-- When `L > 0` and `b_min > 0`, every `(k_p, k_i) ∈ omegaPIPrime L b_min` has `k_p > 0`. -/
theorem pos_fst_of_mem_omegaPIPrime {L b_min : ℝ} (hL : 0 < L) (hb : 0 < b_min)
    {p : ℝ × ℝ} (hp : p ∈ omegaPIPrime L b_min) : 0 < p.1 :=
  pos_of_mul_pos_left (hL.trans hp.1) hb.le

/-- Classical PI feedback law `u(t) = k_p e(t) + k_i ∫_0^t e(s) ds` with `e(t) = y* - x(t)`. -/
def piControlLaw {n : ℕ} (kp ki : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  kp • (y_star - x t) + ki • (∫ s in (0 : ℝ)..t, (y_star - x s))

theorem piControlLaw_def {n : ℕ} (kp ki : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    piControlLaw kp ki y_star x t =
      kp • (y_star - x t) + ki • (∫ s in (0 : ℝ)..t, (y_star - x s)) := by
  rw [piControlLaw]

/-- A trajectory `x` on `[0, ∞)` is a closed-loop PI solution for first-order plant `f`, gains
`(kp, ki)`, and setpoint `y_star`. -/
def IsClosedLoopPISol {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (kp ki : ℝ) (y_star : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (f (x t, piControlLaw kp ki y_star x t)) (Set.Ici 0) t)

theorem isClosedLoopPISol_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {kp ki : ℝ} {y_star : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsClosedLoopPISol f kp ki y_star x ↔
      ContinuousOn x (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (f (x t, piControlLaw kp ki y_star x t)) (Set.Ici 0) t) :=
  Iff.rfl

end PISystem

/-! ### 4. Parameter-Set Openness, Unboundedness, Semi-Cone, and Strict Inclusion -/

section ParameterSetProperties

private lemma scale_linear_quad_lt {α a b c : ℝ} (hα : 1 ≤ α) (hb : 0 ≤ b) (h : a + b < c) :
    α ^ 2 * a + α * b < α ^ 2 * c := by
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos hα
  have h1 : α * b ≤ α ^ 2 * b := mul_le_mul_of_nonneg_right (by nlinarith) hb
  have h2 : α ^ 2 * (a + b) < α ^ 2 * c := mul_lt_mul_of_pos_left h (sq_pos_of_pos hα_pos)
  linarith

/-- The PID parameter set `omegaPID L₁ L₂ b_min` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_omegaPID (L₁ L₂ b_min : ℝ) : IsOpen (omegaPID L₁ L₂ b_min) := by
  have hkBar : Continuous (fun p : ℝ × ℝ × ℝ ↦ kBar L₁ L₂ b_min p.1 p.2.2) := by
    unfold kBar; fun_prop
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h3 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have h4 : IsOpen {p : ℝ × ℝ × ℝ |
      2 * p.2.1 * p.2.2 + kBar L₁ L₂ b_min p.1 p.2.2 < p.1 ^ 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h5 : IsOpen {p : ℝ × ℝ × ℝ |
      p.1 / b_min + kBar L₁ L₂ b_min p.1 p.2.2 < p.2.2 ^ 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Explicit sufficient condition for membership in `omegaPID`: for any `k_i > 0` and
`k ≥ 2 k_i + (2 (L₁ + L₂) + 1) / b_min`, the diagonal gain triple `(k, k_i, k)` lies in
`omegaPID L₁ L₂ b_min`. -/
theorem mem_omegaPID_of_diag_ge {L₁ L₂ b_min ki k : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) (hki : 0 < ki)
    (hk : 2 * ki + (2 * (L₁ + L₂) + 1) / b_min ≤ k) :
    (k, ki, k) ∈ omegaPID L₁ L₂ b_min := by
  have hdiv_pos : 0 < (2 * (L₁ + L₂) + 1) / b_min := by positivity
  have hk_pos : 0 < k := by linarith
  have hkb : kBar L₁ L₂ b_min k k = 2 * (L₁ + L₂) * k / b_min := by rw [kBar]; ring
  have hsplit : (2 * (L₁ + L₂) + 1) / b_min = 2 * (L₁ + L₂) / b_min + 1 / b_min := by ring
  refine ⟨hk_pos, hki, hk_pos, ?_, ?_⟩
  · rw [hkb]
    have hmul : k * (1 / b_min) ≤ k * (k - 2 * ki - 2 * (L₁ + L₂) / b_min) :=
      mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
    have hpos : 0 < k * (1 / b_min) := by positivity
    linarith [show k * (k - 2 * ki - 2 * (L₁ + L₂) / b_min) =
      k ^ 2 - (2 * ki * k + 2 * (L₁ + L₂) * k / b_min) by ring]
  · rw [hkb]
    have hmul : k * (2 * ki) ≤ k * (k - 1 / b_min - 2 * (L₁ + L₂) / b_min) :=
      mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
    have hpos : 0 < k * (2 * ki) := by positivity
    linarith [show k * (k - 1 / b_min - 2 * (L₁ + L₂) / b_min) =
      k ^ 2 - (k / b_min + 2 * (L₁ + L₂) * k / b_min) by ring]

/-- For positive `L₁, L₂, b_min`, the PID gain parameter set `omegaPID L₁ L₂ b_min` is nonempty. -/
theorem omegaPID_nonempty {L₁ L₂ b_min : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) :
    (omegaPID L₁ L₂ b_min).Nonempty :=
  ⟨(2 + (2 * (L₁ + L₂) + 1) / b_min, 1, 2 + (2 * (L₁ + L₂) + 1) / b_min),
    mem_omegaPID_of_diag_ge hL₁ hL₂ hb one_pos (by ring_nf; rfl)⟩

/-- For positive `L₁, L₂, b_min`, the PID gain parameter set `omegaPID L₁ L₂ b_min` is unbounded. -/
theorem not_bddAbove_norm_omegaPID {L₁ L₂ b_min : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) :
    ¬ Bornology.IsBounded (omegaPID L₁ L₂ b_min) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨R, hR⟩
  let k : ℝ := max (2 + (2 * (L₁ + L₂) + 1) / b_min) (R + 1)
  have hmem : (k, (1 : ℝ), k) ∈ omegaPID L₁ L₂ b_min :=
    mem_omegaPID_of_diag_ge hL₁ hL₂ hb one_pos (by rw [mul_one]; exact le_max_left _ _)
  have hle : ‖(k, (1 : ℝ), k)‖ ≤ R := hR _ hmem
  have hk_le : k ≤ ‖(k, (1 : ℝ), k)‖ := (le_abs_self k).trans (le_max_left _ _)
  have hk_gt : R < k := lt_of_lt_of_le (lt_add_one R) (le_max_right _ _)
  linarith

/-- Semi-cone scaling property of `omegaPID`: scaling any triple in `omegaPID L₁ L₂ b_min` by
`α ≥ 1` remains in `omegaPID L₁ L₂ b_min`. -/
theorem smul_mem_omegaPID_of_one_le {L₁ L₂ b_min : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ omegaPID L₁ L₂ b_min) {α : ℝ} (hα : 1 ≤ α) :
    α • p ∈ omegaPID L₁ L₂ b_min := by
  rcases p with ⟨kp, ki, kd⟩
  rcases hp with ⟨hkp, hki, hkd, h1, h2⟩
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos hα
  have hkb_nn : 0 ≤ kBar L₁ L₂ b_min kp kd := by rw [kBar]; positivity
  have hkb_sc : kBar L₁ L₂ b_min (α * kp) (α * kd) = α * kBar L₁ L₂ b_min kp kd := by
    rw [kBar, kBar]; ring
  refine ⟨mul_pos hα_pos hkp, mul_pos hα_pos hki, mul_pos hα_pos hkd, ?_, ?_⟩
  · change 2 * (α * ki) * (α * kd) + kBar L₁ L₂ b_min (α * kp) (α * kd) < (α * kp) ^ 2
    rw [hkb_sc]
    have h := scale_linear_quad_lt hα hkb_nn h1
    linarith [show (α * kp) ^ 2 = α ^ 2 * kp ^ 2 by ring,
      show 2 * (α * ki) * (α * kd) = α ^ 2 * (2 * ki * kd) by ring]
  · change (α * kp) / b_min + kBar L₁ L₂ b_min (α * kp) (α * kd) < (α * kd) ^ 2
    rw [hkb_sc]
    have h := scale_linear_quad_lt (a := 0) hα
      (by positivity : 0 ≤ kp / b_min + kBar L₁ L₂ b_min kp kd) (by rw [zero_add]; exact h2)
    linarith [show (α * kd) ^ 2 = α ^ 2 * kd ^ 2 by ring,
      show (α * kp) / b_min + α * kBar L₁ L₂ b_min kp kd =
        α * (kp / b_min + kBar L₁ L₂ b_min kp kd) by ring]

/-- The PD parameter set `omegaPD L₁ L₂ b_min` is open in `ℝ × ℝ`. -/
theorem isOpen_omegaPD (L₁ L₂ b_min : ℝ) : IsOpen (omegaPD L₁ L₂ b_min) := by
  have hkBar : Continuous (fun p : ℝ × ℝ ↦ kBar L₁ L₂ b_min p.1 p.2) := by
    unfold kBar; fun_prop
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | kBar L₁ L₂ b_min p.1 p.2 < p.1 ^ 2} :=
    isOpen_lt hkBar (by fun_prop)
  have h4 : IsOpen {p : ℝ × ℝ | p.1 / b_min + kBar L₁ L₂ b_min p.1 p.2 < p.2 ^ 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

/-- Explicit sufficient condition for membership in `omegaPD`: any diagonal pair `(k, k)` with
`k > (2 (L₁ + L₂) + 1) / b_min` belongs to `omegaPD L₁ L₂ b_min`. -/
theorem mem_omegaPD_of_diag_gt {L₁ L₂ b_min k : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    (hk : (2 * (L₁ + L₂) + 1) / b_min < k) :
    (k, k) ∈ omegaPD L₁ L₂ b_min := by
  have hdiv_pos : 0 < (2 * (L₁ + L₂) + 1) / b_min := by positivity
  have hk_pos : 0 < k := hdiv_pos.trans hk
  have hkb : kBar L₁ L₂ b_min k k = 2 * (L₁ + L₂) * k / b_min := by rw [kBar]; ring
  have hprod : 0 < k * (k - (2 * (L₁ + L₂) + 1) / b_min) := mul_pos hk_pos (sub_pos.mpr hk)
  have hid : k * (k - (2 * (L₁ + L₂) + 1) / b_min) =
      k ^ 2 - (k / b_min + 2 * (L₁ + L₂) * k / b_min) := by ring
  have hkdiv_pos : 0 < k / b_min := by positivity
  refine ⟨hk_pos, hk_pos, ?_, ?_⟩ <;> (rw [hkb]; linarith)

/-- For positive `L₁, L₂, b_min`, the PD gain parameter set `omegaPD L₁ L₂ b_min` is nonempty. -/
theorem omegaPD_nonempty {L₁ L₂ b_min : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) :
    (omegaPD L₁ L₂ b_min).Nonempty :=
  ⟨((2 * (L₁ + L₂) + 1) / b_min + 1, (2 * (L₁ + L₂) + 1) / b_min + 1),
    mem_omegaPD_of_diag_gt hL₁ hL₂ hb (lt_add_one _)⟩

/-- For positive `L₁, L₂, b_min`, the PD gain parameter set `omegaPD L₁ L₂ b_min` is unbounded. -/
theorem not_isBounded_omegaPD {L₁ L₂ b_min : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min) :
    ¬ Bornology.IsBounded (omegaPD L₁ L₂ b_min) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨R, hR⟩
  let k : ℝ := max ((2 * (L₁ + L₂) + 1) / b_min + 1) (R + 1)
  have hmem : (k, k) ∈ omegaPD L₁ L₂ b_min :=
    mem_omegaPD_of_diag_gt hL₁ hL₂ hb (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _))
  have hle : ‖(k, k)‖ ≤ R := hR _ hmem
  have hk_le : k ≤ ‖(k, k)‖ := (le_abs_self k).trans (le_max_left _ _)
  have hk_gt : R < k := lt_of_lt_of_le (lt_add_one R) (le_max_right _ _)
  linarith

/-- Semi-cone scaling property of `omegaPD`: scaling any pair in `omegaPD L₁ L₂ b_min` by `α ≥ 1`
remains in `omegaPD L₁ L₂ b_min`. -/
theorem smul_mem_omegaPD_of_one_le {L₁ L₂ b_min : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    {p : ℝ × ℝ} (hp : p ∈ omegaPD L₁ L₂ b_min) {α : ℝ} (hα : 1 ≤ α) :
    α • p ∈ omegaPD L₁ L₂ b_min := by
  rcases p with ⟨kp, kd⟩
  rcases hp with ⟨hkp, hkd, h1, h2⟩
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos hα
  have hkb_nn : 0 ≤ kBar L₁ L₂ b_min kp kd := by rw [kBar]; positivity
  have hkb_sc : kBar L₁ L₂ b_min (α * kp) (α * kd) = α * kBar L₁ L₂ b_min kp kd := by
    rw [kBar, kBar]; ring
  refine ⟨mul_pos hα_pos hkp, mul_pos hα_pos hkd, ?_, ?_⟩
  · change kBar L₁ L₂ b_min (α * kp) (α * kd) < (α * kp) ^ 2
    rw [hkb_sc]
    have h := scale_linear_quad_lt (a := 0) hα hkb_nn (by rw [zero_add]; exact h1)
    linarith [show (α * kp) ^ 2 = α ^ 2 * kp ^ 2 by ring]
  · change (α * kp) / b_min + kBar L₁ L₂ b_min (α * kp) (α * kd) < (α * kd) ^ 2
    rw [hkb_sc]
    have h := scale_linear_quad_lt (a := 0) hα
      (by positivity : 0 ≤ kp / b_min + kBar L₁ L₂ b_min kp kd) (by rw [zero_add]; exact h2)
    linarith [show (α * kd) ^ 2 = α ^ 2 * kd ^ 2 by ring,
      show (α * kp) / b_min + α * kBar L₁ L₂ b_min kp kd =
        α * (kp / b_min + kBar L₁ L₂ b_min kp kd) by ring]

/-- The PI parameter set `omegaPI L b_min` is open in `ℝ × ℝ`. -/
theorem isOpen_omegaPI (L b_min : ℝ) : IsOpen (omegaPI L b_min) := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.1 * L + p.2 + L ^ 2 / (4 * b_min) < p.1 ^ 2 * b_min} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- The scalar necessary-and-sufficient PI parameter set `omegaPIPrime L b_min` is open in `ℝ × ℝ`.
-/
theorem isOpen_omegaPIPrime (L b_min : ℝ) : IsOpen (omegaPIPrime L b_min) :=
  (isOpen_lt continuous_const (continuous_fst.mul continuous_const)).inter
    (isOpen_lt continuous_const continuous_snd)

/-- Explicit sufficient condition for membership in `omegaPI`: for any `k_i > 0` and
`k_p ≥ 2 L / b_min + k_i / L`, the pair `(k_p, k_i)` lies in `omegaPI L b_min`. -/
theorem mem_omegaPI_of_ge {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min) (hki : 0 < ki) (hkp : 2 * L / b_min + ki / L ≤ kp) :
    (kp, ki) ∈ omegaPI L b_min := by
  have hpos_rhs : 0 < 2 * L / b_min + ki / L := by positivity
  have hkp_pos : 0 < kp := lt_of_lt_of_le hpos_rhs hkp
  have hkiL_pos : 0 < ki / L := by positivity
  have h2 : 2 * L ≤ kp * b_min := (div_le_iff₀ hb).mp (by linarith)
  have hstep1 : kp * L - ki ≤ kp ^ 2 * b_min - kp * L - ki := by
    have := mul_le_mul_of_nonneg_left (show L ≤ b_min * kp - L by linarith) hkp_pos.le
    linarith
  have hstep2 : 2 * L ^ 2 / b_min ≤ kp * L - ki := by
    have hmul := mul_le_mul_of_nonneg_right hkp hL.le
    have hcancel : (2 * L / b_min + ki / L) * L = 2 * L ^ 2 / b_min + ki := by
      field_simp [hL.ne', hb.ne']
    linarith
  have hstrict : L ^ 2 / (4 * b_min) < 2 * L ^ 2 / b_min := by
    have hpos : 0 < L ^ 2 / b_min := by positivity
    linarith [show L ^ 2 / (4 * b_min) = (1 / 4 : ℝ) * (L ^ 2 / b_min) by ring,
      show 2 * L ^ 2 / b_min = 2 * (L ^ 2 / b_min) by ring]
  exact ⟨hkp_pos, hki, by linarith⟩

/-- For positive `L, b_min`, the PI gain parameter set `omegaPI L b_min` is nonempty. -/
theorem omegaPI_nonempty {L b_min : ℝ} (hL : 0 < L) (hb : 0 < b_min) :
    (omegaPI L b_min).Nonempty :=
  ⟨(2 * L / b_min + 1 / L, 1), mem_omegaPI_of_ge hL hb one_pos le_rfl⟩

/-- For positive `L, b_min`, the PI gain parameter set `omegaPI L b_min` is unbounded. -/
theorem not_isBounded_omegaPI {L b_min : ℝ} (hL : 0 < L) (hb : 0 < b_min) :
    ¬ Bornology.IsBounded (omegaPI L b_min) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨R, hR⟩
  let kp : ℝ := max (2 * L / b_min + 1 / L) (R + 1)
  have hmem : (kp, (1 : ℝ)) ∈ omegaPI L b_min :=
    mem_omegaPI_of_ge hL hb one_pos (le_max_left _ _)
  have hle : ‖(kp, (1 : ℝ))‖ ≤ R := hR _ hmem
  have hkp_le : kp ≤ ‖(kp, (1 : ℝ))‖ := (le_abs_self kp).trans (le_max_left _ _)
  have hkp_gt : R < kp := lt_of_lt_of_le (lt_add_one R) (le_max_right _ _)
  linarith

/-- For positive `L, b_min`, the MIMO PI gain set `omegaPI L b_min` is strictly contained in the
scalar necessary-and-sufficient PI gain set `omegaPIPrime L b_min`. -/
theorem omegaPI_ssubset_omegaPIPrime {L b_min : ℝ} (hL : 0 < L) (hb : 0 < b_min) :
    omegaPI L b_min ⊂ omegaPIPrime L b_min := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun ⟨kp, ki⟩ ⟨hkp, hki, hineq⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hpos : 0 < L ^ 2 / (4 * b_min) := by positivity
    exact ⟨by nlinarith, hki⟩
  · let p₀ : ℝ × ℝ := (2 * L / b_min, 2 * L ^ 2 / b_min)
    have hp₀_prime : p₀ ∈ omegaPIPrime L b_min := by
      refine ⟨?_, by positivity⟩
      change L < 2 * L / b_min * b_min
      rw [div_mul_cancel₀ _ hb.ne']; linarith
    have hineq : p₀.1 * L + p₀.2 + L ^ 2 / (4 * b_min) < p₀.1 ^ 2 * b_min :=
      (heq.symm ▸ hp₀_prime).2.2
    have hpos : 0 < L ^ 2 / b_min := by positivity
    have hlhs : p₀.1 * L + p₀.2 + L ^ 2 / (4 * b_min) = (17 / 4 : ℝ) * (L ^ 2 / b_min) := by
      dsimp [p₀]; field_simp [hb.ne']; ring
    have hrhs : p₀.1 ^ 2 * b_min = 4 * (L ^ 2 / b_min) := by
      dsimp [p₀]; field_simp [hb.ne']; ring
    linarith

end ParameterSetProperties

/-! ### 5. Concrete Coupled Non-Affine 2D MIMO Nonlinear Witnesses -/

section ConcreteWitnesses

private lemma contDiff_toLp_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ : E → ℝ} (h₀ : ContDiff ℝ 1 g₀) (h₁ : ContDiff ℝ 1 g₁) :
    ContDiff ℝ 1 (fun z ↦ (WithLp.toLp 2 ![g₀ z, g₁ z] : EuclideanSpace ℝ (Fin 2))) := by
  have hpi : ContDiff ℝ 1 (fun z (i : Fin 2) ↦ ![g₀ z, g₁ z] i) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simpa using ‹_›
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma hasFDerivAt_toLp_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ : E → ℝ} {L₀ L₁ : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt g₀ L₀ x) (h₁ : HasFDerivAt g₁ L₁ x) :
    HasFDerivAt (fun z ↦ (WithLp.toLp 2 ![g₀ z, g₁ z] : EuclideanSpace ℝ (Fin 2)))
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![L₀, L₁])) x := by
  have hpi : HasFDerivAt (fun z (i : Fin 2) ↦ ![g₀ z, g₁ z] i)
      (ContinuousLinearMap.pi ![L₀, L₁]) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> simpa using ‹_›
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp x hpi

private lemma hasFDerivAt_sin_proj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z i))
      (Real.cos (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h := (Real.hasDerivAt_sin (x i)).comp_hasFDerivAt x
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x))
  exact h

private lemma hasFDerivAt_cos_proj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (z i))
      ((-Real.sin (x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h := (Real.hasDerivAt_cos (x i)).comp_hasFDerivAt x
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x))
  exact h

private lemma coupledInputBlock_jac_props (c₀ c₁ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
      WithLp.toLp 2 ![
        c₀ + (2 * z 0 - z 1 + (1 / 4 : ℝ) * Real.sin (z 0)),
        c₁ + (z 0 + 2 * z 1 + (1 / 4 : ℝ) * Real.sin (z 1))]
    (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ symmPart (jacobianMat Φ u) ∧
      jacobianMat Φ u 0 1 = -1 ∧ jacobianMat Φ u 1 0 = 1 := by
  dsimp only
  set Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    WithLp.toLp 2 ![
      c₀ + (2 * z 0 - z 1 + (1 / 4 : ℝ) * Real.sin (z 0)),
      c₁ + (z 0 + 2 * z 1 + (1 / 4 : ℝ) * Real.sin (z 1))]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)
  have hg₀ : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ c₀ + (2 * z 0 - z 1 + (1 / 4 : ℝ) * Real.sin (z 0)))
      ((2 + (1 / 4 : ℝ) * Real.cos (u 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    convert (((hp0.const_mul (2 : ℝ)).sub hp1).add
      ((hasFDerivAt_sin_proj 0 u).const_mul (1 / 4 : ℝ))).const_add c₀ using 1
    · ext z; simp
    · ext v; simp; ring
  have hg₁ : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ c₁ + (z 0 + 2 * z 1 + (1 / 4 : ℝ) * Real.sin (z 1)))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 + (1 / 4 : ℝ) * Real.cos (u 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    convert ((hp0.add (hp1.const_mul (2 : ℝ))).add
      ((hasFDerivAt_sin_proj 1 u).const_mul (1 / 4 : ℝ))).const_add c₁ using 1
    · ext z; simp
    · ext v; simp; ring
  have hfd := hasFDerivAt_toLp_fin2 hg₀ hg₁
  have hentry (i j : Fin 2) :
      jacobianMat Φ u i j =
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![
            (2 + (1 / 4 : ℝ) * Real.cos (u 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2),
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              (2 + (1 / 4 : ℝ) * Real.cos (u 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]))
          (EuclideanSpace.single j 1) i := by
    rw [jacobianMat_apply_eq_fderiv, hfd.fderiv]
  have h00 : jacobianMat Φ u 0 0 = 2 + (1 / 4 : ℝ) * Real.cos (u 0) := by simp [hentry]
  have h01 : jacobianMat Φ u 0 1 = -1 := by simp [hentry]
  have h10 : jacobianMat Φ u 1 0 = 1 := by simp [hentry]
  have h11 : jacobianMat Φ u 1 1 = 2 + (1 / 4 : ℝ) * Real.cos (u 1) := by simp [hentry]
  refine ⟨?_, h01, h10⟩
  rw [Matrix.le_iff]
  have hdiag : symmPart (jacobianMat Φ u) - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![1 + (1 / 4 : ℝ) * Real.cos (u 0), 1 + (1 / 4 : ℝ) * Real.cos (u 1)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11] <;> ring
  rw [hdiag]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i
  · simp; linarith [Real.neg_one_le_cos (u 0)]
  · simp; linarith [Real.neg_one_le_cos (u 1)]

private lemma matOpNorm_trig_block_le_one {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    {i₀ i₁ : Fin 2} (hne : i₀ ≠ i₁) :
    ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![
        a • EuclideanSpace.proj (𝕜 := ℝ) i₀,
        b • EuclideanSpace.proj (𝕜 := ℝ) i₁])‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, smul_apply,
    EuclideanSpace.coe_proj, Real.norm_eq_abs, sq_abs, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, mul_pow]
  fin_cases i₀ <;> fin_cases i₁
  · exact absurd rfl hne
  · simp only [Fin.zero_eta, Fin.mk_one]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · simp only [Fin.zero_eta, Fin.mk_one]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · exact absurd rfl hne

/-- Explicit smooth, coupled, non-affine two-dimensional MIMO second-order plant with nonzero drift
and a non-constant, nonsymmetric control gain matrix `∂f/∂u`. -/
def coupledNonlinearPlant2D
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    1 + Real.sin (p.1 1) + Real.cos (p.2.1 0) +
      (2 * p.2.2 0 - p.2.2 1 + (1 / 4 : ℝ) * Real.sin (p.2.2 0)),
    Real.cos (p.1 0) + Real.sin (p.2.1 1) +
      (p.2.2 0 + 2 * p.2.2 1 + (1 / 4 : ℝ) * Real.sin (p.2.2 1))]

theorem coupledNonlinearPlant2D_apply (x₁ x₂ u : EuclideanSpace ℝ (Fin 2)) :
    coupledNonlinearPlant2D (x₁, x₂, u) =
      WithLp.toLp 2 ![
        1 + Real.sin (x₁ 1) + Real.cos (x₂ 0) +
          (2 * u 0 - u 1 + (1 / 4 : ℝ) * Real.sin (u 0)),
        Real.cos (x₁ 0) + Real.sin (x₂ 1) +
          (u 0 + 2 * u 1 + (1 / 4 : ℝ) * Real.sin (u 1))] := by
  rw [coupledNonlinearPlant2D]

/-- `coupledNonlinearPlant2D` has nonzero drift at the origin (so the origin is not an uncontrolled
equilibrium). -/
theorem coupledNonlinearPlant2D_zero_ne_zero : coupledNonlinearPlant2D (0, 0, 0) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [coupledNonlinearPlant2D] at h0

/-- The coupled non-affine two-dimensional plant `coupledNonlinearPlant2D` belongs to
`funcSpacePID 2 1 1 1`. -/
theorem coupledNonlinearPlant2D_mem_funcSpacePID :
    coupledNonlinearPlant2D ∈ funcSpacePID 2 1 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let P := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
    have hx10 : ContDiff ℝ 1 (fun p : P ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    have hx11 : ContDiff ℝ 1 (fun p : P ↦ p.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    have hx20 : ContDiff ℝ 1 (fun p : P ↦ p.2.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hx21 : ContDiff ℝ 1 (fun p : P ↦ p.2.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hu0 : ContDiff ℝ 1 (fun p : P ↦ p.2.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp contDiff_snd)
    have hu1 : ContDiff ℝ 1 (fun p : P ↦ p.2.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_snd.comp contDiff_snd)
    have hsin : ContDiff ℝ 1 Real.sin := Real.contDiff_sin.of_le le_top
    have hcos : ContDiff ℝ 1 Real.cos := Real.contDiff_cos.of_le le_top
    exact contDiff_toLp_fin2
      (((contDiff_const.add (hsin.comp hx11)).add (hcos.comp hx20)).add
        (((contDiff_const.mul hu0).sub hu1).add (contDiff_const.mul (hsin.comp hu0))))
      (((hcos.comp hx10).add (hsin.comp hx21)).add
        ((hu0.add (contDiff_const.mul hu1)).add (contDiff_const.mul (hsin.comp hu1))))
  · intro x₁ x₂ u
    set d₀ := 1 + Real.cos (x₂ 0) + (2 * u 0 - u 1 + (1 / 4 : ℝ) * Real.sin (u 0))
    set d₁ := Real.sin (x₂ 1) + (u 0 + 2 * u 1 + (1 / 4 : ℝ) * Real.sin (u 1))
    have hfd := hasFDerivAt_toLp_fin2
      ((hasFDerivAt_sin_proj 1 x₁).add_const d₀) ((hasFDerivAt_cos_proj 0 x₁).add_const d₁)
    have hfun : (fun z ↦ coupledNonlinearPlant2D (z, x₂, u)) =
        fun z ↦ (WithLp.toLp 2 ![Real.sin (z 1) + d₀, Real.cos (z 0) + d₁] :
          EuclideanSpace ℝ (Fin 2)) := by
      ext z i; fin_cases i <;> simp [coupledNonlinearPlant2D, d₀, d₁] <;> ring
    rw [partialJacX₁, matOpNorm_jacobianMat, hfun, hfd.fderiv]
    exact matOpNorm_trig_block_le_one (Real.cos_sq_le_one _)
      (by rw [neg_sq]; exact Real.sin_sq_le_one _) (by decide)
  · intro x₁ x₂ u
    set d₀ := 1 + Real.sin (x₁ 1) + (2 * u 0 - u 1 + (1 / 4 : ℝ) * Real.sin (u 0))
    set d₁ := Real.cos (x₁ 0) + (u 0 + 2 * u 1 + (1 / 4 : ℝ) * Real.sin (u 1))
    have hfd := hasFDerivAt_toLp_fin2
      ((hasFDerivAt_cos_proj 0 x₂).add_const d₀) ((hasFDerivAt_sin_proj 1 x₂).add_const d₁)
    have hfun : (fun z ↦ coupledNonlinearPlant2D (x₁, z, u)) =
        fun z ↦ (WithLp.toLp 2 ![Real.cos (z 0) + d₀, Real.sin (z 1) + d₁] :
          EuclideanSpace ℝ (Fin 2)) := by
      ext z i; fin_cases i <;> simp [coupledNonlinearPlant2D, d₀, d₁] <;> ring
    rw [partialJacX₂, matOpNorm_jacobianMat, hfun, hfd.fderiv]
    exact matOpNorm_trig_block_le_one (by rw [neg_sq]; exact Real.sin_sq_le_one _)
      (Real.cos_sq_le_one _) (by decide)
  · intro x₁ x₂ u
    exact (coupledInputBlock_jac_props (1 + Real.sin (x₁ 1) + Real.cos (x₂ 0))
      (Real.cos (x₁ 0) + Real.sin (x₂ 1)) u).1

/-- The control Jacobian `∂f/∂u` of `coupledNonlinearPlant2D` at `(0, 0, 0)` is nonsymmetric. -/
theorem not_isHermitian_partialJacU_coupledNonlinearPlant2D :
    ¬ (partialJacU coupledNonlinearPlant2D 0 0 0).IsHermitian := by
  intro hH
  have hprops := coupledInputBlock_jac_props
    (1 + Real.sin ((0 : EuclideanSpace ℝ (Fin 2)) 1) + Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) 0))
    (Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) 0) + Real.sin ((0 : EuclideanSpace ℝ (Fin 2)) 1))
    (0 : EuclideanSpace ℝ (Fin 2))
  have hsym := congr_fun (congr_fun hH (0 : Fin 2)) (1 : Fin 2)
  rw [Matrix.conjTranspose_apply, star_trivial, partialJacU] at hsym
  dsimp only [coupledNonlinearPlant2D] at hsym
  linarith [hprops.2.1, hprops.2.2]

/-- Explicit smooth, coupled, non-affine two-dimensional MIMO second-order plant with uncontrolled
equilibrium at the origin (`f(0, 0, 0) = 0`) and a non-constant, nonsymmetric control gain matrix
`∂f/∂u`. -/
def coupledPDPlant2D
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    Real.sin (p.1 1) + (Real.cos (p.2.1 0) - 1) +
      (2 * p.2.2 0 - p.2.2 1 + (1 / 4 : ℝ) * Real.sin (p.2.2 0)),
    (Real.cos (p.1 0) - 1) + Real.sin (p.2.1 1) +
      (p.2.2 0 + 2 * p.2.2 1 + (1 / 4 : ℝ) * Real.sin (p.2.2 1))]

theorem coupledPDPlant2D_apply (x₁ x₂ u : EuclideanSpace ℝ (Fin 2)) :
    coupledPDPlant2D (x₁, x₂, u) =
      WithLp.toLp 2 ![
        Real.sin (x₁ 1) + (Real.cos (x₂ 0) - 1) +
          (2 * u 0 - u 1 + (1 / 4 : ℝ) * Real.sin (u 0)),
        (Real.cos (x₁ 0) - 1) + Real.sin (x₂ 1) +
          (u 0 + 2 * u 1 + (1 / 4 : ℝ) * Real.sin (u 1))] := by
  rw [coupledPDPlant2D]

/-- The origin `(0, 0, 0)` is an uncontrolled equilibrium of `coupledPDPlant2D`. -/
@[simp]
theorem coupledPDPlant2D_zero : coupledPDPlant2D (0, 0, 0) = 0 := by
  ext i; fin_cases i <;> simp [coupledPDPlant2D]

private lemma coupledPDPlant2D_eq_sub_const :
    coupledPDPlant2D = fun p ↦ coupledNonlinearPlant2D p - WithLp.toLp 2 ![2, 1] := by
  ext p i; fin_cases i <;> simp [coupledPDPlant2D, coupledNonlinearPlant2D] <;> ring

private lemma jacobianMat_sub_const {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMat (fun z ↦ Φ z - c) x = jacobianMat Φ x := by
  simp [jacobianMat, fderiv_sub_const]

/-- The coupled non-affine two-dimensional plant `coupledPDPlant2D` belongs to
`funcSpacePD 2 1 1 1 0`. -/
theorem coupledPDPlant2D_mem_funcSpacePD : coupledPDPlant2D ∈ funcSpacePD 2 1 1 1 0 := by
  obtain ⟨hC, h1, h2, hu⟩ := coupledNonlinearPlant2D_mem_funcSpacePID
  refine ⟨⟨?_, fun x₁ x₂ u ↦ ?_, fun x₁ x₂ u ↦ ?_, fun x₁ x₂ u ↦ ?_⟩, coupledPDPlant2D_zero⟩
  · rw [coupledPDPlant2D_eq_sub_const]; exact hC.sub contDiff_const
  · simpa [partialJacX₁, coupledPDPlant2D_eq_sub_const, jacobianMat_sub_const] using h1 x₁ x₂ u
  · simpa [partialJacX₂, coupledPDPlant2D_eq_sub_const, jacobianMat_sub_const] using h2 x₁ x₂ u
  · simpa [partialJacU, coupledPDPlant2D_eq_sub_const, jacobianMat_sub_const] using hu x₁ x₂ u

/-- The control Jacobian `∂f/∂u` of `coupledPDPlant2D` at `(0, 0, 0)` is nonsymmetric. -/
theorem not_isHermitian_partialJacU_coupledPDPlant2D :
    ¬ (partialJacU coupledPDPlant2D 0 0 0).IsHermitian := by
  simpa [partialJacU, coupledPDPlant2D_eq_sub_const, jacobianMat_sub_const] using
    not_isHermitian_partialJacU_coupledNonlinearPlant2D

/-- Explicit smooth, coupled, non-affine two-dimensional MIMO first-order plant with nonzero drift
and a non-constant, nonsymmetric input Jacobian `∂f/∂u`. -/
def coupledPIPlant2D (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    1 + Real.sin (p.1 1) + (2 * p.2 0 - p.2 1 + (1 / 4 : ℝ) * Real.sin (p.2 0)),
    Real.cos (p.1 0) + (p.2 0 + 2 * p.2 1 + (1 / 4 : ℝ) * Real.sin (p.2 1))]

theorem coupledPIPlant2D_apply (x u : EuclideanSpace ℝ (Fin 2)) :
    coupledPIPlant2D (x, u) =
      WithLp.toLp 2 ![
        1 + Real.sin (x 1) + (2 * u 0 - u 1 + (1 / 4 : ℝ) * Real.sin (u 0)),
        Real.cos (x 0) + (u 0 + 2 * u 1 + (1 / 4 : ℝ) * Real.sin (u 1))] := by
  rw [coupledPIPlant2D]

/-- The coupled non-affine two-dimensional first-order plant `coupledPIPlant2D` belongs to
`funcSpacePI 2 1 1`. -/
theorem coupledPIPlant2D_mem_funcSpacePI : coupledPIPlant2D ∈ funcSpacePI 2 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · let P := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
    have hx0 : ContDiff ℝ 1 (fun p : P ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    have hx1 : ContDiff ℝ 1 (fun p : P ↦ p.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    have hu0 : ContDiff ℝ 1 (fun p : P ↦ p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hu1 : ContDiff ℝ 1 (fun p : P ↦ p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    have hsin : ContDiff ℝ 1 Real.sin := Real.contDiff_sin.of_le le_top
    have hcos : ContDiff ℝ 1 Real.cos := Real.contDiff_cos.of_le le_top
    exact contDiff_toLp_fin2
      ((contDiff_const.add (hsin.comp hx1)).add
        (((contDiff_const.mul hu0).sub hu1).add (contDiff_const.mul (hsin.comp hu0))))
      ((hcos.comp hx0).add
        ((hu0.add (contDiff_const.mul hu1)).add (contDiff_const.mul (hsin.comp hu1))))
  · intro x u
    set d₀ := 1 + (2 * u 0 - u 1 + (1 / 4 : ℝ) * Real.sin (u 0))
    set d₁ := u 0 + 2 * u 1 + (1 / 4 : ℝ) * Real.sin (u 1)
    have hfd := hasFDerivAt_toLp_fin2
      ((hasFDerivAt_sin_proj 1 x).add_const d₀) ((hasFDerivAt_cos_proj 0 x).add_const d₁)
    have hfun : (fun z ↦ coupledPIPlant2D (z, u)) =
        fun z ↦ (WithLp.toLp 2 ![Real.sin (z 1) + d₀, Real.cos (z 0) + d₁] :
          EuclideanSpace ℝ (Fin 2)) := by
      ext z i; fin_cases i <;> simp [coupledPIPlant2D, d₀, d₁]; ring
    rw [partialJacState, matOpNorm_jacobianMat, hfun, hfd.fderiv]
    exact matOpNorm_trig_block_le_one (Real.cos_sq_le_one _)
      (by rw [neg_sq]; exact Real.sin_sq_le_one _) (by decide)
  · intro x u
    exact (coupledInputBlock_jac_props (1 + Real.sin (x 1)) (Real.cos (x 0)) u).1

/-- The input Jacobian `∂f/∂u` of `coupledPIPlant2D` at `(0, 0)` is nonsymmetric. -/
theorem not_isHermitian_partialJacInput_coupledPIPlant2D :
    ¬ (partialJacInput coupledPIPlant2D 0 0).IsHermitian := by
  intro hH
  have hprops := coupledInputBlock_jac_props
    (1 + Real.sin ((0 : EuclideanSpace ℝ (Fin 2)) 1))
    (Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) 0))
    (0 : EuclideanSpace ℝ (Fin 2))
  have hsym := congr_fun (congr_fun hH (0 : Fin 2)) (1 : Fin 2)
  rw [Matrix.conjTranspose_apply, star_trivial, partialJacInput] at hsym
  dsimp only [coupledPIPlant2D] at hsym
  linarith [hprops.2.1, hprops.2.2]

end ConcreteWitnesses

end Papers.arxiv_2010_06864
