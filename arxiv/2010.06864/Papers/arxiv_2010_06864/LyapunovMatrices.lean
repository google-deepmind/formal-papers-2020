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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2010_06864.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Block Positive-Definite Criteria and Common Quadratic Lyapunov Matrices

Block-matrix positive-definiteness characterizations, uniform minimum-eigenvalue lower bounds on
compact sets, Euclidean block-vector packing, and common quadratic Lyapunov matrices for PID, PD,
and PI feedback control of uncertain non-affine MIMO nonlinear systems in Cheng Zhao and Lei Guo,
*Towards a Theoretical Foundation of PID Control for Uncertain Nonlinear Systems*
(`arXiv:2010.06864v2`, *Automatica* 2022).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2010_06864`:

- **Euclidean two-block and three-block vector packing**:
  `packVec2`, `vec2`, `fstVec2`, `sndVec2`, `vec3`, `inner_vec2`, `inner_vec3`, `norm_vec2_sq`,
  `norm_vec3_sq`, `norm_le_norm_vec2_left`, `norm_le_norm_vec2_right`, `norm_vec2_le_add_norm`,
  `add_norm_le_sqrt_two_mul_norm_vec2`, `norm_le_norm_vec3_fst`, `norm_le_norm_vec3_snd`,
  `norm_le_norm_vec3_thd`, `norm_vec3_le_add_norm`, `add_norm_snd_thd_le_sqrt_two_mul_norm_vec3`,
  `toEuclideanLin_fromBlocks_vec2`, `two_mul_inner_toEuclideanLin_eq`.
- **Schur-complement positive-definiteness criteria and compact eigenvalue infima**:
  `fromBlocks_posDef_iff_schur`, `fromBlocks_posDef_of_sq_matOpNorm_lt_mul_minEig`,
  `pos_sInf_minEig_of_isCompact`, `exists_pos_smul_one_le_of_isCompact`.
- **PID common Lyapunov matrix, decay bound, and coordinate-order counterexample**:
  `pidLyapunovP`, `pidSystemMatA`, `isHermitian_pidLyapunovP`, `toEuclideanLin_pidSystemMatA_vec3`,
  `posDef_pidLyapunovP`, `minEig_pidLyapunovP_eq_one`, `maxEig_pidLyapunovP_eq_one`,
  `exists_pid_common_lyapunov_decay`, `not_posDef_pidLyapunovP_of_swapped_omegaPID`.
- **PD common Lyapunov matrix and decay bound**:
  `pdLyapunovP`, `pdSystemMatA`, `isHermitian_pdLyapunovP`, `toEuclideanLin_pdSystemMatA_vec2`,
  `posDef_pdLyapunovP`, `minEig_pdLyapunovP_eq_one`, `maxEig_pdLyapunovP_eq_one`,
  `exists_pd_common_lyapunov_decay`.
- **PI common Lyapunov matrix and decay bound**:
  `piLyapunovP`, `piSystemMatA`, `isHermitian_piLyapunovP`, `toEuclideanLin_piSystemMatA_vec2`,
  `posDef_piLyapunovP`, `minEig_piLyapunovP_eq_one`, `maxEig_piLyapunovP_eq_one`,
  `exists_pi_common_lyapunov_decay`.

## Source correspondence

Corresponds to Section 4 (lines 358–391) and Section 6.1 (lines 637–927) of `arXiv:2010.06864v2`
(`PID_4.tex`):
- Section 6.1 (Lemmas 6.1–6.3):
  `fromBlocks_posDef_iff_schur`, `fromBlocks_posDef_of_sq_matOpNorm_lt_mul_minEig`,
  `pos_sInf_minEig_of_isCompact`, `exists_pos_smul_one_le_of_isCompact`.
- Section 4 & Section 6.1 (Proposition 4.2, Eqs. (9)–(10), (32), (34)–(35), (40)–(41)):
  `pidLyapunovP`, `pidSystemMatA`, `posDef_pidLyapunovP`, `minEig_pidLyapunovP_eq_one`,
  `maxEig_pidLyapunovP_eq_one`, `exists_pid_common_lyapunov_decay`,
  `not_posDef_pidLyapunovP_of_swapped_omegaPID`.
- Section 4 & Section 6.1 (Proposition 4.3, Eqs. (11), (42)–(43)):
  `pdLyapunovP`, `pdSystemMatA`, `posDef_pdLyapunovP`, `minEig_pdLyapunovP_eq_one`,
  `maxEig_pdLyapunovP_eq_one`, `exists_pd_common_lyapunov_decay`.
- Section 4 & Section 6.1 (Proposition 4.4, Eqs. (12), (44)–(45)):
  `piLyapunovP`, `piSystemMatA`, `posDef_piLyapunovP`, `minEig_piLyapunovP_eq_one`,
  `maxEig_piLyapunovP_eq_one`, `exists_pi_common_lyapunov_decay`.

## Formalization notes

- **Coordinate order in Proposition 4.2 (`PID_4.tex`, line 358, `arXiv:2010.06864v2`)**: the
  proposition statement writes `(k_i, k_p, k_d) ∈ Ω_pid`, transposing the first two entries
  relative to Definition 2, Eq. (3) (lines 193–201), Theorem 3.1 (line 213), its proof (line 398),
  and Step 4 of Proposition 4.2's own proof (line 813), all of which use `(k_p, k_i, k_d) ∈ Ω_pid`.
  Here `posDef_pidLyapunovP` and `exists_pid_common_lyapunov_decay` use
  `(kp, ki, kd) ∈ omegaPID L₁ L₂ b_min`, while `not_posDef_pidLyapunovP_of_swapped_omegaPID`
  records an explicit parameter choice satisfying the literal transposed condition
  `(ki, kp, kd) ∈ omegaPID L₁ L₂ b_min` for which `pidLyapunovP` has a negative diagonal entry and
  fails to be positive definite.
- **Auxiliary matrix lemmas (`PID_4.tex`, lines 639 and 659)**: `fromBlocks_posDef_iff_schur`
  omits the redundant invertibility hypotheses on `D` and `E` (`D.PosDef` already implies
  `IsUnit D`), matching the generality used in Step 4 (`PID_4.tex`, line 787) before `IsUnit E` is
  established; `pos_sInf_minEig_of_isCompact` makes explicit the nonemptiness conditions
  `[NeZero n]` and `K.Nonempty` needed for `minEig` and real-valued `sInf`.
-/

public section

noncomputable section

open scoped InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2010_06864

/-! ### 1. Euclidean Block-Vector Packing and Block-Matrix Linear Action -/

section BlockVectors

/-- Concatenation of two Euclidean vectors `z₁ : EuclideanSpace ℝ μ` and `z₂ : EuclideanSpace ℝ ν`
into a block vector in `EuclideanSpace ℝ (μ ⊕ ν)`. -/
def vec2 {μ ν : Type*} (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    EuclideanSpace ℝ (μ ⊕ ν) :=
  WithLp.toLp 2 (Sum.elim z₁.ofLp z₂.ofLp)

theorem vec2_def {μ ν : Type*} (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    vec2 z₁ z₂ = WithLp.toLp 2 (Sum.elim z₁.ofLp z₂.ofLp) := by rw [vec2]

/-- First block projection from `EuclideanSpace ℝ (μ ⊕ ν)` to `EuclideanSpace ℝ μ`. -/
def fstVec2 {μ ν : Type*} (z : EuclideanSpace ℝ (μ ⊕ ν)) : EuclideanSpace ℝ μ :=
  WithLp.toLp 2 (z.ofLp ∘ Sum.inl)

/-- Second block projection from `EuclideanSpace ℝ (μ ⊕ ν)` to `EuclideanSpace ℝ ν`. -/
def sndVec2 {μ ν : Type*} (z : EuclideanSpace ℝ (μ ⊕ ν)) : EuclideanSpace ℝ ν :=
  WithLp.toLp 2 (z.ofLp ∘ Sum.inr)

theorem fstVec2_def {μ ν : Type*} (z : EuclideanSpace ℝ (μ ⊕ ν)) :
    fstVec2 z = WithLp.toLp 2 (z.ofLp ∘ Sum.inl) := by rw [fstVec2]

theorem sndVec2_def {μ ν : Type*} (z : EuclideanSpace ℝ (μ ⊕ ν)) :
    sndVec2 z = WithLp.toLp 2 (z.ofLp ∘ Sum.inr) := by rw [sndVec2]

@[simp, grind =] theorem vec2_inl {μ ν : Type*} (z₁ : EuclideanSpace ℝ μ)
    (z₂ : EuclideanSpace ℝ ν) (i : μ) : vec2 z₁ z₂ (Sum.inl i) = z₁ i := by rw [vec2]; rfl

@[simp, grind =] theorem vec2_inr {μ ν : Type*} (z₁ : EuclideanSpace ℝ μ)
    (z₂ : EuclideanSpace ℝ ν) (j : ν) : vec2 z₁ z₂ (Sum.inr j) = z₂ j := by rw [vec2]; rfl

@[simp, grind =] theorem fstVec2_apply {μ ν : Type*} (z : EuclideanSpace ℝ (μ ⊕ ν)) (i : μ) :
    fstVec2 z i = z (Sum.inl i) := by rw [fstVec2]; rfl

@[simp, grind =] theorem sndVec2_apply {μ ν : Type*} (z : EuclideanSpace ℝ (μ ⊕ ν)) (j : ν) :
    sndVec2 z j = z (Sum.inr j) := by rw [sndVec2]; rfl

@[simp, grind =] theorem fstVec2_vec2 {μ ν : Type*} (z₁ : EuclideanSpace ℝ μ)
    (z₂ : EuclideanSpace ℝ ν) : fstVec2 (vec2 z₁ z₂) = z₁ := by ext i; simp

@[simp, grind =] theorem sndVec2_vec2 {μ ν : Type*} (z₁ : EuclideanSpace ℝ μ)
    (z₂ : EuclideanSpace ℝ ν) : sndVec2 (vec2 z₁ z₂) = z₂ := by ext j; simp

@[simp, grind =] theorem vec2_fstVec2_sndVec2 {μ ν : Type*} (z : EuclideanSpace ℝ (μ ⊕ ν)) :
    vec2 (fstVec2 z) (sndVec2 z) = z := by ext (i | j) <;> simp

@[simp] theorem vec2_zero {μ ν : Type*} :
    vec2 (0 : EuclideanSpace ℝ μ) (0 : EuclideanSpace ℝ ν) = 0 := by ext (i | j) <;> simp

@[simp] theorem vec2_add {μ ν : Type*} (x₁ y₁ : EuclideanSpace ℝ μ) (x₂ y₂ : EuclideanSpace ℝ ν) :
    vec2 (x₁ + y₁) (x₂ + y₂) = vec2 x₁ x₂ + vec2 y₁ y₂ := by ext (i | j) <;> simp

@[simp] theorem vec2_sub {μ ν : Type*} (x₁ y₁ : EuclideanSpace ℝ μ) (x₂ y₂ : EuclideanSpace ℝ ν) :
    vec2 (x₁ - y₁) (x₂ - y₂) = vec2 x₁ x₂ - vec2 y₁ y₂ := by ext (i | j) <;> simp

@[simp] theorem vec2_neg {μ ν : Type*} (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    vec2 (-z₁) (-z₂) = -vec2 z₁ z₂ := by ext (i | j) <;> simp

@[simp] theorem vec2_smul {μ ν : Type*} (c : ℝ) (z₁ : EuclideanSpace ℝ μ)
    (z₂ : EuclideanSpace ℝ ν) : vec2 (c • z₁) (c • z₂) = c • vec2 z₁ z₂ := by
  ext (i | j) <;> simp

/-- Concatenation of three Euclidean vectors `z₀, z₁, z₂ : EuclideanSpace ℝ ι` into a three-block
vector in `EuclideanSpace ℝ (ι ⊕ (ι ⊕ ι))`. -/
def vec3 {ι : Type*} (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι ⊕ (ι ⊕ ι)) :=
  vec2 z₀ (vec2 z₁ z₂)

theorem vec3_def {ι : Type*} (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    vec3 z₀ z₁ z₂ = vec2 z₀ (vec2 z₁ z₂) := by rw [vec3]

@[simp] theorem vec3_zero {ι : Type*} : vec3 (0 : EuclideanSpace ℝ ι) 0 0 = 0 := by simp [vec3]

@[simp] theorem vec3_add {ι : Type*} (x₀ x₁ x₂ y₀ y₁ y₂ : EuclideanSpace ℝ ι) :
    vec3 (x₀ + y₀) (x₁ + y₁) (x₂ + y₂) = vec3 x₀ x₁ x₂ + vec3 y₀ y₁ y₂ := by simp [vec3]

@[simp] theorem vec3_sub {ι : Type*} (x₀ x₁ x₂ y₀ y₁ y₂ : EuclideanSpace ℝ ι) :
    vec3 (x₀ - y₀) (x₁ - y₁) (x₂ - y₂) = vec3 x₀ x₁ x₂ - vec3 y₀ y₁ y₂ := by simp [vec3]

@[simp] theorem vec3_neg {ι : Type*} (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    vec3 (-z₀) (-z₁) (-z₂) = -vec3 z₀ z₁ z₂ := by simp [vec3]

@[simp] theorem vec3_smul {ι : Type*} (c : ℝ) (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    vec3 (c • z₀) (c • z₁) (c • z₂) = c • vec3 z₀ z₁ z₂ := by simp [vec3]

@[simp]
theorem toEuclideanLin_fromRows_apply {μ ν κ : Type*} [Fintype κ] [DecidableEq κ]
    (C₁ : Matrix μ κ ℝ) (C₂ : Matrix ν κ ℝ) (z : EuclideanSpace ℝ κ) :
    (Matrix.fromRows C₁ C₂).toEuclideanLin z =
      vec2 (C₁.toEuclideanLin z) (C₂.toEuclideanLin z) := by
  ext (i | j) <;> simp [Matrix.toEuclideanLin]

section FiniteBlockVectors

variable {μ ν ι : Type*} [Fintype μ] [Fintype ν] [Fintype ι]

/-- Inner product of two-block Euclidean vectors splits additively across blocks. -/
@[simp]
theorem inner_vec2 (x₁ y₁ : EuclideanSpace ℝ μ) (x₂ y₂ : EuclideanSpace ℝ ν) :
    ⟪vec2 x₁ x₂, vec2 y₁ y₂⟫_ℝ = ⟪x₁, y₁⟫_ℝ + ⟪x₂, y₂⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type]

/-- Inner product of three-block Euclidean vectors splits additively across all three blocks. -/
@[simp]
theorem inner_vec3 (x₀ x₁ x₂ y₀ y₁ y₂ : EuclideanSpace ℝ ι) :
    ⟪vec3 x₀ x₁ x₂, vec3 y₀ y₁ y₂⟫_ℝ = ⟪x₀, y₀⟫_ℝ + ⟪x₁, y₁⟫_ℝ + ⟪x₂, y₂⟫_ℝ := by
  rw [vec3, vec3, inner_vec2, inner_vec2, add_assoc]

/-- Squared Euclidean norm of `vec2 z₁ z₂` equals `‖z₁‖ ^ 2 + ‖z₂‖ ^ 2`. -/
@[simp]
theorem norm_vec2_sq (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    ‖vec2 z₁ z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Squared Euclidean norm of `vec3 z₀ z₁ z₂` equals `‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2`. -/
@[simp]
theorem norm_vec3_sq (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    ‖vec3 z₀ z₁ z₂‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
  rw [vec3, norm_vec2_sq, norm_vec2_sq, add_assoc]

/-- Linear isometry equivalence between the `L²` product of two Euclidean spaces and the Euclidean
space on the disjoint-union index type `μ ⊕ ν`. -/
def packVec2 :
    WithLp 2 (EuclideanSpace ℝ μ × EuclideanSpace ℝ ν) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (μ ⊕ ν) where
  toFun p := vec2 p.fst p.snd
  invFun z := WithLp.toLp 2 (fstVec2 z, sndVec2 z)
  map_add' p q := vec2_add p.fst q.fst p.snd q.snd
  map_smul' c p := vec2_smul c p.fst p.snd
  left_inv p := by dsimp only; rw [fstVec2_vec2, sndVec2_vec2]; rfl
  right_inv := vec2_fstVec2_sndVec2
  norm_map' p := by
    change ‖vec2 p.fst p.snd‖ = ‖p‖
    refine le_antisymm ?_ ?_ <;>
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_ <;>
      rw [norm_vec2_sq, WithLp.prod_norm_sq_eq_of_L2]

@[simp] theorem packVec2_apply (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    packVec2 (WithLp.toLp 2 (z₁, z₂)) = vec2 z₁ z₂ := by rw [packVec2]; rfl

@[simp] theorem packVec2_symm_apply (z : EuclideanSpace ℝ (μ ⊕ ν)) :
    packVec2.symm z = WithLp.toLp 2 (fstVec2 z, sndVec2 z) := by rw [packVec2]; rfl

/-- Norm bound `‖z₁‖ ≤ ‖vec2 z₁ z₂‖` for the first component of a two-block vector. -/
theorem norm_le_norm_vec2_left (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    ‖z₁‖ ≤ ‖vec2 z₁ z₂‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [norm_vec2_sq]; linarith [sq_nonneg ‖z₂‖])

/-- Norm bound `‖z₂‖ ≤ ‖vec2 z₁ z₂‖` for the second component of a two-block vector. -/
theorem norm_le_norm_vec2_right (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    ‖z₂‖ ≤ ‖vec2 z₁ z₂‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [norm_vec2_sq]; linarith [sq_nonneg ‖z₁‖])

/-- Triangle-type upper bound `‖vec2 z₁ z₂‖ ≤ ‖z₁‖ + ‖z₂‖`. -/
theorem norm_vec2_le_add_norm (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    ‖vec2 z₁ z₂‖ ≤ ‖z₁‖ + ‖z₂‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (by rw [norm_vec2_sq, add_sq]; linarith [mul_nonneg (norm_nonneg z₁) (norm_nonneg z₂)])

/-- Cauchy–Schwarz bound `‖z₁‖ + ‖z₂‖ ≤ √2 * ‖vec2 z₁ z₂‖`. -/
theorem add_norm_le_sqrt_two_mul_norm_vec2 (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    ‖z₁‖ + ‖z₂‖ ≤ Real.sqrt 2 * ‖vec2 z₁ z₂‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_vec2_sq, add_sq]
  have hsq : 0 ≤ (‖z₁‖ - ‖z₂‖) ^ 2 := sq_nonneg _
  rw [sub_sq] at hsq
  linarith

/-- Norm bound `‖z₀‖ ≤ ‖vec3 z₀ z₁ z₂‖` for the first component of a three-block vector. -/
theorem norm_le_norm_vec3_fst (z₀ z₁ z₂ : EuclideanSpace ℝ ι) : ‖z₀‖ ≤ ‖vec3 z₀ z₁ z₂‖ :=
  norm_le_norm_vec2_left z₀ (vec2 z₁ z₂)

/-- Norm bound `‖z₁‖ ≤ ‖vec3 z₀ z₁ z₂‖` for the second component of a three-block vector. -/
theorem norm_le_norm_vec3_snd (z₀ z₁ z₂ : EuclideanSpace ℝ ι) : ‖z₁‖ ≤ ‖vec3 z₀ z₁ z₂‖ :=
  (norm_le_norm_vec2_left z₁ z₂).trans (norm_le_norm_vec2_right z₀ (vec2 z₁ z₂))

/-- Norm bound `‖z₂‖ ≤ ‖vec3 z₀ z₁ z₂‖` for the third component of a three-block vector. -/
theorem norm_le_norm_vec3_thd (z₀ z₁ z₂ : EuclideanSpace ℝ ι) : ‖z₂‖ ≤ ‖vec3 z₀ z₁ z₂‖ :=
  (norm_le_norm_vec2_right z₁ z₂).trans (norm_le_norm_vec2_right z₀ (vec2 z₁ z₂))

/-- Triangle-type upper bound `‖vec3 z₀ z₁ z₂‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖`. -/
theorem norm_vec3_le_add_norm (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    ‖vec3 z₀ z₁ z₂‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ := by
  rw [vec3]; linarith [norm_vec2_le_add_norm z₀ (vec2 z₁ z₂), norm_vec2_le_add_norm z₁ z₂]

/-- Cauchy–Schwarz bound `‖z₁‖ + ‖z₂‖ ≤ √2 * ‖vec3 z₀ z₁ z₂‖` on the last two blocks. -/
theorem add_norm_snd_thd_le_sqrt_two_mul_norm_vec3 (z₀ z₁ z₂ : EuclideanSpace ℝ ι) :
    ‖z₁‖ + ‖z₂‖ ≤ Real.sqrt 2 * ‖vec3 z₀ z₁ z₂‖ :=
  (add_norm_le_sqrt_two_mul_norm_vec2 z₁ z₂).trans
    (mul_le_mul_of_nonneg_left (norm_le_norm_vec2_right z₀ (vec2 z₁ z₂)) (Real.sqrt_nonneg 2))

@[simp]
theorem toEuclideanLin_fromCols_vec2 {κ : Type*} [DecidableEq μ] [DecidableEq ν]
    (B₁ : Matrix κ μ ℝ) (B₂ : Matrix κ ν ℝ)
    (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    (Matrix.fromCols B₁ B₂).toEuclideanLin (vec2 z₁ z₂) =
      B₁.toEuclideanLin z₁ + B₂.toEuclideanLin z₂ := by
  ext k; rw [vec2]
  change ((Matrix.fromCols B₁ B₂) *ᵥ Sum.elim z₁.ofLp z₂.ofLp) k =
    (B₁ *ᵥ z₁.ofLp) k + (B₂ *ᵥ z₂.ofLp) k
  rw [Matrix.fromCols_mulVec_sumElim, Pi.add_apply]

/-- Action of `(Matrix.fromBlocks A B C D).toEuclideanLin` on `vec2 z₁ z₂`. -/
@[simp]
theorem toEuclideanLin_fromBlocks_vec2 {κ₁ κ₂ : Type*} [DecidableEq μ] [DecidableEq ν]
    (A : Matrix κ₁ μ ℝ) (B : Matrix κ₁ ν ℝ) (C : Matrix κ₂ μ ℝ) (D : Matrix κ₂ ν ℝ)
    (z₁ : EuclideanSpace ℝ μ) (z₂ : EuclideanSpace ℝ ν) :
    (Matrix.fromBlocks A B C D).toEuclideanLin (vec2 z₁ z₂) =
      vec2 (A.toEuclideanLin z₁ + B.toEuclideanLin z₂)
        (C.toEuclideanLin z₁ + D.toEuclideanLin z₂) := by
  ext (i | j)
  · rw [vec2, vec2]
    change ((Matrix.fromBlocks A B C D) *ᵥ Sum.elim z₁.ofLp z₂.ofLp) (Sum.inl i) =
      (A *ᵥ z₁.ofLp) i + (B *ᵥ z₂.ofLp) i
    rw [Matrix.fromBlocks_mulVec]; simp
  · rw [vec2, vec2]
    change ((Matrix.fromBlocks A B C D) *ᵥ Sum.elim z₁.ofLp z₂.ofLp) (Sum.inr j) =
      (C *ᵥ z₁.ofLp) j + (D *ᵥ z₂.ofLp) j
    rw [Matrix.fromBlocks_mulVec]; simp

/-- For a symmetric (`IsHermitian`) matrix `P` and any square matrix `A`, the Lyapunov directional
inner product `2 * ⟪P z, A z⟫` equals the quadratic form `⟪z, (P * A + Aᵀ * P) z⟫`. -/
theorem two_mul_inner_toEuclideanLin_eq [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    2 * ⟪P.toEuclideanLin z, A.toEuclideanLin z⟫_ℝ =
      ⟪z, (P * A + Aᵀ * P).toEuclideanLin z⟫_ℝ := by
  have hPA : (P * A).toEuclideanLin z = P.toEuclideanLin (A.toEuclideanLin z) := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  have hATP : (Aᵀ * P).toEuclideanLin z = Aᵀ.toEuclideanLin (P.toEuclideanLin z) := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  have hP_adj : ⟪z, P.toEuclideanLin (A.toEuclideanLin z)⟫_ℝ =
      ⟪P.toEuclideanLin z, A.toEuclideanLin z⟫_ℝ := by
    have hPT : P = Pᴴ := hP.eq.symm
    conv_lhs => rw [hPT]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hA_adj : ⟪z, Aᵀ.toEuclideanLin (P.toEuclideanLin z)⟫_ℝ =
      ⟪P.toEuclideanLin z, A.toEuclideanLin z⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  rw [map_add, LinearMap.add_apply, inner_add_right, hPA, hATP, hP_adj, hA_adj]
  ring

end FiniteBlockVectors

end BlockVectors

/-! ### 2. Schur-Complement Positive Definiteness and Compact Minimum-Eigenvalue Bounds -/

section SchurAndCompact

/-- **Schur-complement characterization of block positive definiteness**: for symmetric real
matrices `D : Matrix μ μ ℝ` and `E : Matrix ν ν ℝ` and any off-diagonal block `B : Matrix μ ν ℝ`,
the symmetric block matrix `Matrix.fromBlocks D B Bᵀ E` is positive definite if and only if `D` and
its Schur complement `E - Bᵀ * D⁻¹ * B` are both positive definite. This holds without assuming
invertibility of `D` or `E` a priori (`D.PosDef` already implies `IsUnit D`). -/
theorem fromBlocks_posDef_iff_schur {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Finite ν]
    {D : Matrix μ μ ℝ} {E : Matrix ν ν ℝ} {B : Matrix μ ν ℝ}
    (hDsym : D.IsHermitian) (hEsym : E.IsHermitian) :
    (Matrix.fromBlocks D B Bᵀ E).PosDef ↔ D.PosDef ∧ (E - Bᵀ * D⁻¹ * B).PosDef := by
  let _ := Fintype.ofFinite ν
  have hM_sym : (Matrix.fromBlocks D B Bᵀ E).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hDsym.eq, hEsym.eq]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hS_sym : (E - Bᵀ * D⁻¹ * B).IsHermitian := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial B]
    exact hEsym.sub (Matrix.isHermitian_conjTranspose_mul_mul B hDsym.inv)
  constructor
  · intro hM
    have hD : D.PosDef := hM.submatrix Sum.inl_injective
    let _ : Invertible D := hD.isUnit.invertible
    refine ⟨hD, Matrix.PosDef.of_dotProduct_mulVec_pos hS_sym fun y hy ↦ ?_⟩
    let z : μ ⊕ ν → ℝ := Sum.elim (-((D⁻¹ * B) *ᵥ y)) y
    have hz : z ≠ 0 := fun h0 ↦ hy (funext fun j ↦ congr_fun h0 (Sum.inr j))
    have hpos := hM.dotProduct_mulVec_pos hz
    have hschur := Matrix.schur_complement_eq₁₁ B E (-((D⁻¹ * B) *ᵥ y)) y hDsym
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hschur
    rw [Matrix.dotProduct_mulVec, hschur, neg_add_cancel, star_zero, Matrix.zero_vecMul,
      zero_dotProduct, zero_add, ← Matrix.dotProduct_mulVec] at hpos
    exact hpos
  · rintro ⟨hD, hS⟩
    let _ : Invertible D := hD.isUnit.invertible
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_sym fun z hz ↦ ?_
    set x : μ → ℝ := z ∘ Sum.inl
    set y : ν → ℝ := z ∘ Sum.inr
    have hz_elim : Sum.elim x y = z := Sum.elim_comp_inl_inr z
    have hschur := Matrix.schur_complement_eq₁₁ B E x y hDsym
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hz_elim] at hschur
    rw [Matrix.dotProduct_mulVec, hschur, ← Matrix.dotProduct_mulVec,
      ← Matrix.dotProduct_mulVec (star y)]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun hx0 ↦ hz (by rw [← hz_elim, hx0, hy]; ext (_ | _) <;> rfl)
      have hterm1 : 0 < star (x + (D⁻¹ * B) *ᵥ y) ⬝ᵥ (D *ᵥ (x + (D⁻¹ * B) *ᵥ y)) := by
        simpa [hy] using hD.dotProduct_mulVec_pos hx
      have hterm2 := hS.posSemidef.dotProduct_mulVec_nonneg y
      linarith
    · have hterm1 := hD.posSemidef.dotProduct_mulVec_nonneg (x + (D⁻¹ * B) *ᵥ y)
      have hterm2 := hS.dotProduct_mulVec_pos hy
      linarith

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  ext i; simp [Matrix.toEuclideanLin]

private lemma isHermitian_smul_one {ι : Type*} [DecidableEq ι] (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]

/-- **Operator-norm and minimum-eigenvalue criterion for block positive definiteness**: if `D` and
`E` are positive definite on nonempty finite index types and
`matOpNorm B ^ 2 < minEig hD.isHermitian * minEig hE.isHermitian`, then
`Matrix.fromBlocks D B Bᵀ E` is positive definite. -/
theorem fromBlocks_posDef_of_sq_matOpNorm_lt_mul_minEig
    {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Nonempty μ] [Fintype ν] [DecidableEq ν] [Nonempty ν]
    {D : Matrix μ μ ℝ} {E : Matrix ν ν ℝ} {B : Matrix μ ν ℝ}
    (hD : D.PosDef) (hE : E.PosDef)
    (hB : matOpNorm B ^ 2 < minEig hD.isHermitian * minEig hE.isHermitian) :
    (Matrix.fromBlocks D B Bᵀ E).PosDef := by
  rw [fromBlocks_posDef_iff_schur hD.isHermitian hE.isHermitian]
  refine ⟨hD, ?_⟩
  have hS_sym : (E - Bᵀ * D⁻¹ * B).IsHermitian := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial B]
    exact hE.isHermitian.sub (Matrix.isHermitian_conjTranspose_mul_mul B hD.isHermitian.inv)
  set δD := minEig hD.isHermitian
  set δE := minEig hE.isHermitian
  have hδD : 0 < δD := minEig_pos_of_posDef hD
  have hgap : 0 < δE - matOpNorm B ^ 2 / δD := by
    rw [sub_pos, div_lt_iff₀ hδD, mul_comm]; exact hB
  have hD_mul_inv : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D (Matrix.isUnit_iff_isUnit_det D |>.mp hD.isUnit)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_sym fun v hv ↦ ?_
  let x : EuclideanSpace ℝ ν := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv (congr_arg WithLp.ofLp hx0)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  let y : EuclideanSpace ℝ μ := B.toEuclideanLin x
  let w : EuclideanSpace ℝ μ := D⁻¹.toEuclideanLin y
  have hDw : D.toEuclideanLin w = y := by
    have hmul : (D * D⁻¹).toEuclideanLin y = D.toEuclideanLin w := by
      ext i; simp [w, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    rw [← hmul, hD_mul_inv, toEuclideanLin_one_apply]
  have hw_bound : ‖w‖ ≤ ‖y‖ / δD := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have hle : ‖w‖ * (‖w‖ * δD) ≤ ‖w‖ * ‖y‖ := by
        have hray := minEig_mul_norm_sq_le_inner hD.isHermitian w
        rw [hDw] at hray
        linarith [real_inner_le_norm w y, show ‖w‖ * (‖w‖ * δD) = δD * ‖w‖ ^ 2 by ring]
      rw [le_div_iff₀ hδD]
      exact le_of_mul_le_mul_left hle hw_pos
  have hquad_inv : ⟪x, (Bᵀ * D⁻¹ * B).toEuclideanLin x⟫_ℝ ≤ (matOpNorm B ^ 2 / δD) * ‖x‖ ^ 2 := by
    have hadj : ⟪x, (Bᵀ * D⁻¹ * B).toEuclideanLin x⟫_ℝ = ⟪y, w⟫_ℝ := by
      have hlin : (Bᵀ * D⁻¹ * B).toEuclideanLin x = Bᵀ.toEuclideanLin w := by
        ext i; simp [y, w, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hlin, ← Matrix.conjTranspose_eq_transpose_of_trivial B,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have hy_norm : ‖y‖ ^ 2 ≤ matOpNorm B ^ 2 * ‖x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg y) (norm_toEuclideanLin_le_matOpNorm B x) 2).trans_eq
        (mul_pow _ _ 2)
    calc ⟪x, (Bᵀ * D⁻¹ * B).toEuclideanLin x⟫_ℝ = ⟪y, w⟫_ℝ := hadj
      _ ≤ ‖y‖ * ‖w‖ := real_inner_le_norm y w
      _ ≤ ‖y‖ * (‖y‖ / δD) := mul_le_mul_of_nonneg_left hw_bound (norm_nonneg y)
      _ = ‖y‖ ^ 2 / δD := by ring
      _ ≤ (matOpNorm B ^ 2 * ‖x‖ ^ 2) / δD := div_le_div_of_nonneg_right hy_norm hδD.le
      _ = (matOpNorm B ^ 2 / δD) * ‖x‖ ^ 2 := by ring
  have hquad_E := minEig_mul_norm_sq_le_inner hE.isHermitian x
  have hpos_prod := mul_pos hgap hx_pos
  rw [← inner_toEuclideanLin_eq_dotProduct (E - Bᵀ * D⁻¹ * B) x, map_sub, LinearMap.sub_apply,
    inner_sub_right]
  linarith

/-- **Strict positivity of the minimum-eigenvalue infimum on a nonempty compact set**: if
`K ⊆ EuclideanSpace ℝ (Fin m)` is nonempty and compact, `n ≥ 1` (`[NeZero n]`), and
`F : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ` is continuous on `K` with `(F z).PosDef`
for all `z ∈ K`, then `0 < sInf ((fun z : K ↦ minEig (hF z.1 z.2).isHermitian) '' Set.univ)`. -/
theorem pos_sInf_minEig_of_isCompact {m n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {F : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    (hF_cont : ContinuousOn F K) (hF : ∀ z ∈ K, (F z).PosDef) :
    0 < sInf ((fun z : K ↦ minEig (hF z.1 z.2).isHermitian) '' Set.univ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let _ : Nonempty K := hK_ne.to_subtype
  set idx : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let g : K → {M : Matrix (Fin n) (Fin n) ℝ // M.IsHermitian} :=
    fun z ↦ ⟨F z.1, (hF z.1 z.2).isHermitian⟩
  have hg_cont : Continuous g := hF_cont.domRestrict.subtype_mk _
  let φ : K → ℝ := fun z ↦ minEig (hF z.1 z.2).isHermitian
  have hφ_eq : φ = (fun v : Fin (Fintype.card (Fin n)) → ℝ ↦ v idx) ∘
      (fun M : {M : Matrix (Fin n) (Fin n) ℝ // M.IsHermitian} ↦ M.2.eigenvalues₀) ∘ g := by
    ext z; simp [φ, g, minEig_def, idx]
  have hφ_cont : Continuous φ := by
    rw [hφ_eq]; exact (continuous_apply idx).comp (Matrix.continuous_eigenvalues₀.comp hg_cont)
  obtain ⟨z₀, -, hz₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hφ_cont.continuousOn
  have hleast : IsLeast (φ '' Set.univ) (φ z₀) :=
    ⟨⟨z₀, Set.mem_univ z₀, rfl⟩, by rintro _ ⟨z, -, rfl⟩; exact hz₀_min (Set.mem_univ z)⟩
  rw [hleast.csInf_eq]
  exact minEig_pos_of_posDef (hF z₀.1 z₀.2)

/-- **Uniform Loewner positive lower bound on a nonempty compact set**: if
`K ⊆ EuclideanSpace ℝ (Fin m)` is nonempty and compact and `F` is continuous on `K` with
`(F z).PosDef` on `K`, then there exists `α > 0` such that `α • 1 ≤ F z` for every `z ∈ K`. -/
theorem exists_pos_smul_one_le_of_isCompact {m n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {F : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ}
    (hF_cont : ContinuousOn F K) (hF : ∀ z ∈ K, (F z).PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ z ∈ K, α • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ F z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun z _ ↦ ?_⟩
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i; exact Fin.elim0 i, fun v ↦ ?_⟩
    have hv : v = 0 := funext fun i ↦ Fin.elim0 i
    simp [hv]
  · let _ : NeZero n := ⟨hn.ne'⟩
    let S : Set ℝ := (fun z : K ↦ minEig (hF z.1 z.2).isHermitian) '' Set.univ
    have hα_pos : 0 < sInf S := pos_sInf_minEig_of_isCompact hK_comp hK_ne hF_cont hF
    have hbdd : BddBelow S :=
      ⟨0, by rintro _ ⟨z, -, rfl⟩; exact (minEig_pos_of_posDef (hF z.1 z.2)).le⟩
    refine ⟨sInf S, hα_pos, fun z hz ↦ ?_⟩
    rw [← smul_one_le_of_le_minEig (hF z hz).isHermitian]
    exact csInf_le hbdd ⟨⟨z, hz⟩, Set.mem_univ _, rfl⟩

end SchurAndCompact

/-! ### 3. Shared Kronecker Spectrum Transfer and Quantitative Lyapunov Helpers -/

section SharedHelpers

private lemma smul_norm_sq_le_inner_of_le_symmPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b_min : ℝ} {θ : Matrix ι ι ℝ} (hθ : b_min • (1 : Matrix ι ι ℝ) ≤ symmPart θ)
    (w : EuclideanSpace ℝ ι) :
    b_min * ‖w‖ ^ 2 ≤ ⟪w, θ.toEuclideanLin w⟫_ℝ := by
  rw [← inner_symmPart_toEuclideanLin]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hθ
  have hnn := hθ.2 w.ofLp
  rw [← inner_toEuclideanLin_eq_dotProduct _ w, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hnn
  linarith

private lemma norm_combo2_sq {ι : Type*} [Fintype ι] (c₁ c₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ ι) :
    ‖c₁ • x₁ + c₂ • x₂‖ ^ 2 =
      c₁ ^ 2 * ‖x₁‖ ^ 2 + 2 * c₁ * c₂ * ⟪x₁, x₂⟫_ℝ + c₂ ^ 2 * ‖x₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x₂ x₁, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private lemma norm_combo3_sq {ι : Type*} [Fintype ι] (c₀ c₁ c₂ : ℝ)
    (x₀ x₁ x₂ : EuclideanSpace ℝ ι) :
    ‖c₀ • x₀ + c₁ • x₁ + c₂ • x₂‖ ^ 2 =
      c₀ ^ 2 * ‖x₀‖ ^ 2 + c₁ ^ 2 * ‖x₁‖ ^ 2 + c₂ ^ 2 * ‖x₂‖ ^ 2 +
        2 * c₀ * c₁ * ⟪x₀, x₁⟫_ℝ + 2 * c₀ * c₂ * ⟪x₀, x₂⟫_ℝ + 2 * c₁ * c₂ * ⟪x₁, x₂⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x₁ x₀, real_inner_comm x₂ x₀, real_inner_comm x₂ x₁,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private lemma inner_cross_linear_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {kp kd L₁ L₂ : ℝ} (hkp : 0 ≤ kp) (hkd : 0 ≤ kd)
    {a b : Matrix ι ι ℝ} (ha : matOpNorm a ≤ L₁) (hb : matOpNorm b ≤ L₂)
    (z₁ z₂ : EuclideanSpace ℝ ι) :
    ⟪kp • z₁ + kd • z₂, a.toEuclideanLin z₁ + b.toEuclideanLin z₂⟫_ℝ ≤
      kp * L₁ * ‖z₁‖ ^ 2 + (kp * L₂ + kd * L₁) * ‖z₁‖ * ‖z₂‖ + kd * L₂ * ‖z₂‖ ^ 2 := by
  have hbnd {M : Matrix ι ι ℝ} {L : ℝ} (hM : matOpNorm M ≤ L) (x y : EuclideanSpace ℝ ι) :
      ⟪x, M.toEuclideanLin y⟫_ℝ ≤ L * ‖x‖ * ‖y‖ := by
    calc ⟪x, M.toEuclideanLin y⟫_ℝ ≤ |⟪x, M.toEuclideanLin y⟫_ℝ| := le_abs_self _
      _ ≤ matOpNorm M * ‖x‖ * ‖y‖ := abs_inner_toEuclideanLin_le_matOpNorm M x y
      _ = matOpNorm M * (‖x‖ * ‖y‖) := by ring
      _ ≤ L * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = L * ‖x‖ * ‖y‖ := by ring
  simp only [inner_add_left, inner_add_right, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hbnd ha z₁ z₁) hkp
  have h2 := mul_le_mul_of_nonneg_left (hbnd hb z₁ z₂) hkp
  have h3 := mul_le_mul_of_nonneg_left (hbnd ha z₂ z₁) hkd
  have h4 := mul_le_mul_of_nonneg_left (hbnd hb z₂ z₂) hkd
  linarith [show kp * (L₁ * ‖z₁‖ * ‖z₁‖) = kp * L₁ * ‖z₁‖ ^ 2 by ring,
    show kp * (L₂ * ‖z₁‖ * ‖z₂‖) + kd * (L₁ * ‖z₂‖ * ‖z₁‖) =
      (kp * L₂ + kd * L₁) * ‖z₁‖ * ‖z₂‖ by ring,
    show kd * (L₂ * ‖z₂‖ * ‖z₂‖) = kd * L₂ * ‖z₂‖ ^ 2 by ring]

private lemma sq_z0_complete {ι : Type*} [Fintype ι] {ki b_min : ℝ}
    (hki : 0 < ki) (hb : 0 < b_min) (z₀ s : EuclideanSpace ℝ ι) :
    2 * ki ^ 2 * b_min * ‖z₀‖ ^ 2 - 2 * ki * ⟪z₀, s⟫_ℝ =
      (2 * ki ^ 2 * b_min) * ‖z₀ + (-(2 * ki * b_min)⁻¹) • s‖ ^ 2 -
        (2 * b_min)⁻¹ * ‖s‖ ^ 2 := by
  have hexp : ‖z₀ + (-(2 * ki * b_min)⁻¹) • s‖ ^ 2 =
      ‖z₀‖ ^ 2 - (ki * b_min)⁻¹ * ⟪z₀, s⟫_ℝ + (2 * ki * b_min)⁻¹ ^ 2 * ‖s‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * ki * b_min))]
    ring
  rw [hexp]; field_simp [hki.ne', hb.ne']; ring

private lemma two_block_scalar_quad_lower {δ₁ δ₂ β₁ x y : ℝ} (hβ₁ : 0 ≤ β₁) :
    min (δ₁ - β₁) (δ₂ - β₁) * (x ^ 2 + y ^ 2) ≤ δ₁ * x ^ 2 - 2 * β₁ * x * y + δ₂ * y ^ 2 := by
  have hyoung : 2 * β₁ * x * y ≤ β₁ * x ^ 2 + β₁ * y ^ 2 := by
    have hsq := mul_nonneg hβ₁ (sq_nonneg (x - y))
    linarith [show β₁ * (x - y) ^ 2 = β₁ * x ^ 2 + β₁ * y ^ 2 - 2 * β₁ * x * y by ring]
  have hm1 := mul_le_mul_of_nonneg_right (min_le_left (δ₁ - β₁) (δ₂ - β₁)) (sq_nonneg x)
  have hm2 := mul_le_mul_of_nonneg_right (min_le_right (δ₁ - β₁) (δ₂ - β₁)) (sq_nonneg y)
  linarith

private lemma loewner_neg_smul_one_of_neg_two_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (A : Matrix ι ι ℝ) {α : ℝ}
    (hbound : ∀ z : EuclideanSpace ℝ ι,
      α * ‖z‖ ^ 2 ≤ -2 * ⟪P.toEuclideanLin z, A.toEuclideanLin z⟫_ℝ) :
    P * A + Aᵀ * P ≤ (-α) • (1 : Matrix ι ι ℝ) ∧
      ∀ z : EuclideanSpace ℝ ι, 2 * ⟪P.toEuclideanLin z, A.toEuclideanLin z⟫_ℝ ≤ -α * ‖z‖ ^ 2 := by
  have hQ_sym : (-(P * A + Aᵀ * P)).IsHermitian := by
    have hPT : Pᵀ = P := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPT, add_comm]
  refine ⟨?_, fun z ↦ by linarith [hbound z]⟩
  rw [Matrix.le_iff, sub_eq_add_neg, add_comm, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hQ_sym.eq, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one]
  · let z : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    rw [← inner_toEuclideanLin_eq_dotProduct _ z, map_add, map_neg, map_smul,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
      inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← two_mul_inner_toEuclideanLin_eq hP A z]
    linarith [hbound z]

private lemma completed_square_lower_bound {μ : Type*} [Fintype μ]
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (R : ℝ) :
    let t := c₂ / (4 * (c₂ + c₁ * R ^ 2))
    let α := min (c₁ * t) (c₂ / 2)
    0 < α ∧ ∀ (x u : EuclideanSpace ℝ μ) (ny : ℝ),
      0 ≤ ny → ‖u‖ ≤ R * ny →
      α * (‖x‖ ^ 2 + ny ^ 2) ≤ c₁ * ‖x + u‖ ^ 2 + c₂ * ny ^ 2 := by
  dsimp only
  set D := c₂ + c₁ * R ^ 2
  have hD_pos : 0 < D := by positivity
  set t := c₂ / (4 * D)
  have ht_pos : 0 < t := by positivity
  have ht_eq : 4 * D * t = c₂ := by dsimp [t]; field_simp [hD_pos.ne']
  have ht_le : t ≤ 1 / 4 := by
    have hle : 4 * c₂ * t ≤ 4 * D * t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))
        ht_pos.le
    rw [ht_eq] at hle
    exact le_of_mul_le_mul_left (by linarith) hc₂
  set δ := 1 - t
  have hδ_ge : 3 / 4 ≤ δ := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := by linarith
  set α := min (c₁ * t) (c₂ / 2)
  refine ⟨lt_min (mul_pos hc₁ ht_pos) (by positivity), fun x u ny hny hu ↦ ?_⟩
  have hcs : -(‖x‖ * ‖u‖) ≤ ⟪x, u⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm x u)
  have hquad : δ * t * ‖x‖ ^ 2 - t * ‖u‖ ^ 2 ≤ δ * ‖x + u‖ ^ 2 := by
    rw [norm_add_sq_real]
    have hsq : 0 ≤ (δ * ‖x‖ - ‖u‖) ^ 2 := sq_nonneg _
    have hcs_d := mul_le_mul_of_nonneg_left hcs (mul_nonneg two_pos.le hδ_pos.le)
    have hid : (δ * ‖x‖ - ‖u‖) ^ 2 = δ ^ 2 * ‖x‖ ^ 2 - 2 * δ * (‖x‖ * ‖u‖) + ‖u‖ ^ 2 := by ring
    have hid2 : δ * (‖x‖ ^ 2 + 2 * ⟪x, u⟫_ℝ + ‖u‖ ^ 2) - (δ * t * ‖x‖ ^ 2 - t * ‖u‖ ^ 2) =
        δ ^ 2 * ‖x‖ ^ 2 + 2 * δ * ⟪x, u⟫_ℝ + ‖u‖ ^ 2 := by dsimp [δ]; ring
    linarith [show 2 * δ * -(‖x‖ * ‖u‖) = -2 * δ * (‖x‖ * ‖u‖) by ring]
  have h1 : c₁ * t * ‖x‖ ^ 2 - c₁ * (t / δ) * ‖u‖ ^ 2 ≤ c₁ * ‖x + u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hquad (div_nonneg hc₁.le hδ_pos.le)
    have hlhs : (c₁ / δ) * (δ * t * ‖x‖ ^ 2 - t * ‖u‖ ^ 2) =
        c₁ * t * ‖x‖ ^ 2 - c₁ * (t / δ) * ‖u‖ ^ 2 := by field_simp [hδ_pos.ne']
    have hrhs : (c₁ / δ) * (δ * ‖x + u‖ ^ 2) = c₁ * ‖x + u‖ ^ 2 := by field_simp [hδ_pos.ne']
    linarith
  have ht_div : t / δ ≤ 2 * t := by
    rw [div_le_iff₀ hδ_pos]
    have := mul_le_mul_of_nonneg_left hδ_ge (mul_nonneg two_pos.le ht_pos.le)
    linarith
  have hu_sq : ‖u‖ ^ 2 ≤ R ^ 2 * ny ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg u) hu 2).trans_eq (mul_pow R ny 2)
  have hpen : c₁ * (t / δ) * ‖u‖ ^ 2 ≤ (c₂ / 2) * ny ^ 2 := by
    have hp1 : (t / δ) * ‖u‖ ^ 2 ≤ (2 * t) * (R ^ 2 * ny ^ 2) :=
      mul_le_mul ht_div hu_sq (sq_nonneg _) (by positivity)
    have hp2 := mul_le_mul_of_nonneg_left hp1 hc₁.le
    have hp3 : 2 * (c₁ * R ^ 2) * t ≤ c₂ / 2 := by
      have hD_ge : c₁ * R ^ 2 ≤ D := by dsimp [D]; linarith
      have hmul := mul_le_mul_of_nonneg_right hD_ge (by positivity : 0 ≤ 2 * t)
      linarith
    have hp4 := mul_le_mul_of_nonneg_right hp3 (sq_nonneg ny)
    linarith [show c₁ * ((2 * t) * (R ^ 2 * ny ^ 2)) = (2 * (c₁ * R ^ 2) * t) * ny ^ 2 by ring]
  have hα1 := mul_le_mul_of_nonneg_right (min_le_left (c₁ * t) (c₂ / 2)) (sq_nonneg ‖x‖)
  have hα2 := mul_le_mul_of_nonneg_right (min_le_right (c₁ * t) (c₂ / 2)) (sq_nonneg ny)
  linarith

private lemma posSemidef_submatrix_one_kronecker_iff {n : ℕ} [NeZero n]
    {ι κ : Type*} [Finite ι] [Finite κ]
    (e : κ ≃ Fin n × ι) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).submatrix e e).PosSemidef ↔ M.PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_submatrix_equiv e]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).submatrix (fun r : ι ↦ (0, r))
        (fun r : ι ↦ (0, r))) = M := by ext r s; simp [Matrix.kroneckerMap_apply]
    exact hsub ▸ h.submatrix (fun r : ι ↦ (0, r))
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hM.eq]
    · rw [Matrix.star_dotProduct_one_kronecker_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ h.dotProduct_mulVec_nonneg (fun j ↦ x (i, j))

private lemma submatrix_one_kronecker_sub_smul_one {n : ℕ}
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ Fin n × ι) (M : Matrix ι ι ℝ) (c : ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).submatrix e e - c • (1 : Matrix κ κ ℝ) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (M - c • (1 : Matrix ι ι ℝ))).submatrix e e := by
  ext x y
  rcases eq_or_ne (e x).1 (e y).1 with h1 | h1
  · rcases eq_or_ne (e x).2 (e y).2 with h2 | h2
    · have hxy : x = y := e.injective (Prod.ext h1 h2)
      subst hxy; simp [Matrix.kroneckerMap_apply]
    · have hxy : x ≠ y := fun h ↦ h2 (congr_arg Prod.snd (congr_arg e h))
      simp [Matrix.kroneckerMap_apply, h1, h2, hxy, Matrix.one_apply]
  · have hxy : x ≠ y := fun h ↦ h1 (congr_arg Prod.fst (congr_arg e h))
    simp [Matrix.kroneckerMap_apply, h1, hxy, Matrix.one_apply]

private lemma minEig_submatrix_one_kronecker_eq {n : ℕ} [NeZero n]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (e : κ ≃ Fin n × ι) {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ}
    (hN_eq : N = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).submatrix e e)
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    minEig hN = minEig hM := by
  have hiff (c : ℝ) : c ≤ minEig hN ↔ c ≤ minEig hM := by
    rw [smul_one_le_of_le_minEig hN, smul_one_le_of_le_minEig hM, Matrix.le_iff, Matrix.le_iff,
      hN_eq, submatrix_one_kronecker_sub_smul_one e M c]
    exact posSemidef_submatrix_one_kronecker_iff e (hM.sub (isHermitian_smul_one c))
  exact le_antisymm ((hiff (minEig hN)).mp le_rfl) ((hiff (minEig hM)).mpr le_rfl)

private lemma maxEig_eq_neg_minEig_neg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    maxEig hS = -minEig hS.neg := by
  have hupper : -minEig hS.neg ≤ maxEig hS := by
    have hlo : (-maxEig hS) • (1 : Matrix ι ι ℝ) ≤ -S := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hS.neg.sub (isHermitian_smul_one (-maxEig hS)), fun v ↦ ?_⟩
      let z : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      rw [← inner_toEuclideanLin_eq_dotProduct _ z, map_sub, map_neg, map_smul,
        LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
        inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [inner_le_maxEig_mul_norm_sq hS z]
    linarith [(smul_one_le_of_le_minEig hS.neg (-maxEig hS)).mpr hlo]
  have hlower : maxEig hS ≤ -minEig hS.neg := by
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set idx0 : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    let u : EuclideanSpace ℝ ι := b idx0
    have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx0
    have hu_eig : S.toEuclideanLin u = maxEig hS • u := by
      rw [maxEig_def]; exact hT.apply_eigenvectorBasis finrank_euclideanSpace idx0
    have hray := minEig_mul_norm_sq_le_inner hS.neg u
    rw [map_neg, LinearMap.neg_apply, inner_neg_right, hu_eig, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, mul_one] at hray
    linarith
  exact le_antisymm hlower hupper

private lemma maxEig_submatrix_one_kronecker_eq {n : ℕ} [NeZero n]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (e : κ ≃ Fin n × ι) {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ}
    (hN_eq : N = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).submatrix e e)
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    maxEig hN = maxEig hM := by
  have hneg_eq : -N = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (-M)).submatrix e e := by
    rw [hN_eq]; ext x y; simp [Matrix.kroneckerMap_apply]
  rw [maxEig_eq_neg_minEig_neg hN, maxEig_eq_neg_minEig_neg hM,
    minEig_submatrix_one_kronecker_eq e hneg_eq hM.neg hN.neg]

private def equivSum2Prod (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × (Fin 1 ⊕ Fin 1) where
  toFun | Sum.inl i => (i, Sum.inl 0) | Sum.inr i => (i, Sum.inr 0)
  invFun | (i, Sum.inl _) => Sum.inl i | (i, Sum.inr _) => Sum.inr i
  left_inv | Sum.inl _ => rfl | Sum.inr _ => rfl
  right_inv | (_, Sum.inl r) => by fin_cases r; rfl | (_, Sum.inr r) => by fin_cases r; rfl

private def equivSum3Prod (n : ℕ) :
    Fin n ⊕ (Fin n ⊕ Fin n) ≃ Fin n × (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) where
  toFun
    | Sum.inl i => (i, Sum.inl 0)
    | Sum.inr (Sum.inl i) => (i, Sum.inr (Sum.inl 0))
    | Sum.inr (Sum.inr i) => (i, Sum.inr (Sum.inr 0))
  invFun
    | (i, Sum.inl _) => Sum.inl i
    | (i, Sum.inr (Sum.inl _)) => Sum.inr (Sum.inl i)
    | (i, Sum.inr (Sum.inr _)) => Sum.inr (Sum.inr i)
  left_inv
    | Sum.inl _ => rfl | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr _) => rfl
  right_inv
    | (_, Sum.inl r) => by fin_cases r; rfl
    | (_, Sum.inr (Sum.inl r)) => by fin_cases r; rfl
    | (_, Sum.inr (Sum.inr r)) => by fin_cases r; rfl

private lemma inv_smul_one_fin_one {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = a⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp [ha])

private lemma posDef_two_by_two_scalar {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (Matrix.fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := by
  have hBT : (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ = b • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp
  nth_rw 2 [← hBT]
  rw [fromBlocks_posDef_iff_schur (isHermitian_smul_one a) (isHermitian_smul_one c)]
  refine ⟨by rw [Matrix.posDef_fin_one_iff]; simpa using ha, ?_⟩
  rw [Matrix.posDef_fin_one_iff, inv_smul_one_fin_one ha.ne', hBT]
  have hentry : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (a⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 0 = (a * c - b ^ 2) / a := by
    simp; field_simp [ha.ne']
  rw [hentry]
  exact div_pos hdet ha

end SharedHelpers

/-! ### 4. PID Common Quadratic Lyapunov Matrix and Decay Bound -/

section PIDLyapunov

/-- The `3n × 3n` symmetric block Lyapunov matrix `P` for MIMO PID control on index type
`Fin n ⊕ (Fin n ⊕ Fin n)`. -/
def pidLyapunovP (n : ℕ) (b_min kp ki kd : ℝ) :
    Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks
    ((2 * ki * kp * b_min) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.fromCols ((2 * ki * kd * b_min) • (1 : Matrix (Fin n) (Fin n) ℝ)) (ki • 1))
    (Matrix.fromRows ((2 * ki * kd * b_min) • (1 : Matrix (Fin n) (Fin n) ℝ)) (ki • 1))
    (Matrix.fromBlocks ((2 * kp * kd * b_min - ki) • 1) (kp • 1) (kp • 1) (kd • 1))

theorem pidLyapunovP_def (n : ℕ) (b_min kp ki kd : ℝ) :
    pidLyapunovP n b_min kp ki kd =
      Matrix.fromBlocks
        ((2 * ki * kp * b_min) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Matrix.fromCols ((2 * ki * kd * b_min) • (1 : Matrix (Fin n) (Fin n) ℝ)) (ki • 1))
        (Matrix.fromRows ((2 * ki * kd * b_min) • (1 : Matrix (Fin n) (Fin n) ℝ)) (ki • 1))
        (Matrix.fromBlocks ((2 * kp * kd * b_min - ki) • 1) (kp • 1) (kp • 1) (kd • 1)) := by
  rw [pidLyapunovP]

/-- The PID Lyapunov matrix `pidLyapunovP n b_min kp ki kd` is symmetric (`IsHermitian`). -/
theorem isHermitian_pidLyapunovP (n : ℕ) (b_min kp ki kd : ℝ) :
    (pidLyapunovP n b_min kp ki kd).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, pidLyapunovP]
  simp [Matrix.fromBlocks_transpose, Matrix.transpose_fromCols, Matrix.transpose_fromRows]

/-- The `3n × 3n` closed-loop PID state-transition block matrix `A` associated with gains
`(kp, ki, kd)` and `n × n` sensitivity blocks `(a, b, θ)`. -/
def pidSystemMatA (n : ℕ) (kp ki kd : ℝ) (a b θ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ (Fin n ⊕ Fin n)) (Fin n ⊕ (Fin n ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (Matrix.fromCols 1 0)
    (Matrix.fromRows 0 (-(ki • θ))) (Matrix.fromBlocks 0 1 (a - kp • θ) (b - kd • θ))

theorem pidSystemMatA_def (n : ℕ) (kp ki kd : ℝ) (a b θ : Matrix (Fin n) (Fin n) ℝ) :
    pidSystemMatA n kp ki kd a b θ =
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (Matrix.fromCols 1 0)
        (Matrix.fromRows 0 (-(ki • θ))) (Matrix.fromBlocks 0 1 (a - kp • θ) (b - kd • θ)) := by
  rw [pidSystemMatA]

/-- Action of `(pidSystemMatA n kp ki kd a b θ).toEuclideanLin` on a three-block vector
`vec3 z₀ z₁ z₂`. -/
@[simp]
theorem toEuclideanLin_pidSystemMatA_vec3 (n : ℕ) (kp ki kd : ℝ)
    (a b θ : Matrix (Fin n) (Fin n) ℝ) (z₀ z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    (pidSystemMatA n kp ki kd a b θ).toEuclideanLin (vec3 z₀ z₁ z₂) =
      vec3 z₁ z₂ (a.toEuclideanLin z₁ + b.toEuclideanLin z₂ -
        θ.toEuclideanLin (ki • z₀ + kp • z₁ + kd • z₂)) := by
  rw [pidSystemMatA, vec3, toEuclideanLin_fromBlocks_vec2, toEuclideanLin_fromCols_vec2,
    toEuclideanLin_fromRows_apply, toEuclideanLin_fromBlocks_vec2]
  simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero, toEuclideanLin_one_apply,
    ← vec2_add, map_neg, map_sub, map_smul, map_add, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, vec3]
  congr 2
  ext i; simp; ring

private lemma pidLyapunovP_eq_submatrix_kronecker (n : ℕ) (b_min kp ki kd : ℝ) :
    pidLyapunovP n b_min kp ki kd =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ pidLyapunovP 1 b_min kp ki kd).submatrix
        (equivSum3Prod n) (equivSum3Prod n) := by
  ext (i | i | i) (j | j | j) <;>
    simp [pidLyapunovP, equivSum3Prod, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- For positive `(L₁, L₂, b_min)` and `(kp, ki, kd) ∈ omegaPID L₁ L₂ b_min`, the `3n × 3n`
Lyapunov matrix `pidLyapunovP n b_min kp ki kd` is positive definite for every dimension `n`. -/
theorem posDef_pidLyapunovP {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min) (n : ℕ) :
    (pidLyapunovP n b_min kp ki kd).PosDef := by
  rw [pidLyapunovP_eq_submatrix_kronecker]
  refine (Matrix.PosDef.one_kronecker ?_).submatrix (equivSum3Prod n).injective
  rw [mem_omegaPID_iff] at hp
  rcases hp with ⟨hkp, hki, hkd, h1, h2⟩
  have hkb_pos : 0 < kBar L₁ L₂ b_min kp kd := by rw [kBar_def]; positivity
  have h_kp_sq : 2 * ki * kd < kp ^ 2 := by linarith
  have h_kd_sq : kp < kd ^ 2 * b_min := (div_lt_iff₀ hb).mp (by linarith)
  set d₀ : ℝ := 2 * ki * kp * b_min
  have hd₀ : 0 < d₀ := by positivity
  let D : Matrix (Fin 1) (Fin 1) ℝ := d₀ • 1
  let B : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromCols ((2 * ki * kd * b_min) • 1) (ki • 1)
  let E : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((2 * kp * kd * b_min - ki) • 1) (kp • 1) (kp • 1) (kd • 1)
  have hBT : Bᵀ = Matrix.fromRows ((2 * ki * kd * b_min) • 1) (ki • 1) := by
    simp [B, Matrix.transpose_fromCols]
  have hP1 : pidLyapunovP 1 b_min kp ki kd = Matrix.fromBlocks D B Bᵀ E := by
    rw [pidLyapunovP, hBT]
  have hEsym : E.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [E, Matrix.fromBlocks_transpose]
  rw [hP1, fromBlocks_posDef_iff_schur (isHermitian_smul_one d₀) hEsym]
  refine ⟨by rw [Matrix.posDef_fin_one_iff]; simpa [D] using hd₀, ?_⟩
  have hDinv : D⁻¹ = d₀⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := inv_smul_one_fin_one hd₀.ne'
  set s₁₁ : ℝ := (2 * kp * kd * b_min - ki) - (2 * ki * kd * b_min) ^ 2 * d₀⁻¹
  set s₁₂ : ℝ := kp - (2 * ki * kd * b_min) * ki * d₀⁻¹
  set s₂₂ : ℝ := kd - ki ^ 2 * d₀⁻¹
  have hschur_eq : E - Bᵀ * D⁻¹ * B =
      Matrix.fromBlocks (s₁₁ • 1) (s₁₂ • 1) (s₁₂ • 1) (s₂₂ • 1) := by
    rw [hBT, hDinv]
    ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [E, B, s₁₁, s₁₂, s₂₂]; ring)
  have hs₁₁_pos : 0 < s₁₁ := by
    have hnum : d₀ * s₁₁ = 4 * ki * kd * (kp ^ 2 - 2 * ki * kd) * b_min ^ 2 +
        2 * ki ^ 2 * (2 * kd ^ 2 * b_min - kp) * b_min := by
      dsimp [s₁₁, d₀]; field_simp [hd₀.ne']; ring
    have h1_pos : 0 < kp ^ 2 - 2 * ki * kd := sub_pos.mpr h_kp_sq
    have h2_pos : 0 < 2 * kd ^ 2 * b_min - kp := by linarith
    exact pos_of_mul_pos_right (by rw [hnum]; positivity) hd₀.le
  have hdet_pos : 0 < s₁₁ * s₂₂ - s₁₂ ^ 2 := by
    have hdet_id : d₀ * (s₁₁ * s₂₂ - s₁₂ ^ 2) =
        ki * (2 * b_min * (kd ^ 2 * b_min - kp) * kp ^ 2 +
          2 * b_min ^ 2 * kd ^ 2 * (kp ^ 2 - 2 * ki * kd) + ki ^ 2) := by
      dsimp [s₁₁, s₁₂, s₂₂, d₀]; field_simp [hd₀.ne']; ring
    have h1_pos : 0 < kp ^ 2 - 2 * ki * kd := sub_pos.mpr h_kp_sq
    have h2_pos : 0 < kd ^ 2 * b_min - kp := sub_pos.mpr h_kd_sq
    exact pos_of_mul_pos_right (by rw [hdet_id]; positivity) hd₀.le
  rw [hschur_eq]
  exact posDef_two_by_two_scalar hs₁₁_pos hdet_pos

/-- For `n ≥ 1` (`[NeZero n]`), the smallest eigenvalue of `pidLyapunovP n b_min kp ki kd`
coincides with that of the `3 × 3` matrix `pidLyapunovP 1 b_min kp ki kd`. -/
theorem minEig_pidLyapunovP_eq_one (n : ℕ) [NeZero n] (b_min kp ki kd : ℝ) :
    minEig (isHermitian_pidLyapunovP n b_min kp ki kd) =
      minEig (isHermitian_pidLyapunovP 1 b_min kp ki kd) :=
  minEig_submatrix_one_kronecker_eq (equivSum3Prod n)
    (pidLyapunovP_eq_submatrix_kronecker n b_min kp ki kd)
    (isHermitian_pidLyapunovP 1 b_min kp ki kd) (isHermitian_pidLyapunovP n b_min kp ki kd)

/-- For `n ≥ 1` (`[NeZero n]`), the largest eigenvalue of `pidLyapunovP n b_min kp ki kd`
coincides with that of the `3 × 3` matrix `pidLyapunovP 1 b_min kp ki kd`. -/
theorem maxEig_pidLyapunovP_eq_one (n : ℕ) [NeZero n] (b_min kp ki kd : ℝ) :
    maxEig (isHermitian_pidLyapunovP n b_min kp ki kd) =
      maxEig (isHermitian_pidLyapunovP 1 b_min kp ki kd) :=
  maxEig_submatrix_one_kronecker_eq (equivSum3Prod n)
    (pidLyapunovP_eq_submatrix_kronecker n b_min kp ki kd)
    (isHermitian_pidLyapunovP 1 b_min kp ki kd) (isHermitian_pidLyapunovP n b_min kp ki kd)

private lemma pid_gain_margin_bounds {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min) :
    let δ₁ := 2 * (kp ^ 2 - 2 * ki * kd) * b_min - 2 * kp * L₁ - L₁ ^ 2 / (2 * b_min)
    let δ₂ := 2 * (kd ^ 2 * b_min - kp) - 2 * kd * L₂ - L₂ ^ 2 / (2 * b_min)
    let β₁ := kp * L₂ + kd * L₁ + L₁ * L₂ / (2 * b_min)
    0 < kp ∧ 0 < ki ∧ 0 < kd ∧ 0 ≤ β₁ ∧ β₁ < δ₁ ∧ β₁ < δ₂ := by
  dsimp only
  rw [mem_omegaPID_iff] at hp
  rcases hp with ⟨hkp, hki, hkd, h1, h2⟩
  have hkb_eq : kBar L₁ L₂ b_min kp kd * b_min = (L₁ + L₂) * (kp + kd) := by
    rw [kBar_def]; exact div_mul_cancel₀ _ hb.ne'
  have hk1 : (L₁ + L₂) * (kp + kd) < (kp ^ 2 - 2 * ki * kd) * b_min := by
    have hlt := mul_lt_mul_of_pos_right (show kBar L₁ L₂ b_min kp kd < kp ^ 2 - 2 * ki * kd by
      linarith) hb
    linarith
  have hk2 : (L₁ + L₂) * (kp + kd) < kd ^ 2 * b_min - kp := by
    have hlt := mul_lt_mul_of_pos_right (show kBar L₁ L₂ b_min kp kd < kd ^ 2 - kp / b_min by
      linarith) hb
    have hdiv : (kd ^ 2 - kp / b_min) * b_min = kd ^ 2 * b_min - kp := by field_simp [hb.ne']
    linarith
  have h_kp_lower : (L₁ + L₂) / b_min < kp := by
    rw [div_lt_iff₀ hb]
    have hlt : kp * (L₁ + L₂) < kp * (kp * b_min) := by
      have hle1 : (L₁ + L₂) * kp ≤ (L₁ + L₂) * (kp + kd) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hle2 : (kp ^ 2 - 2 * ki * kd) * b_min ≤ kp ^ 2 * b_min :=
        mul_le_mul_of_nonneg_right (by linarith [mul_pos hki hkd]) hb.le
      linarith [show kp ^ 2 * b_min = kp * (kp * b_min) by ring,
        show (L₁ + L₂) * kp = kp * (L₁ + L₂) by ring]
    exact lt_of_mul_lt_mul_left hlt hkp.le
  have h_kd_lower : (L₁ + L₂) / b_min < kd := by
    rw [div_lt_iff₀ hb]
    have hlt : kd * (L₁ + L₂) < kd * (kd * b_min) := by
      have hle1 : (L₁ + L₂) * kd ≤ (L₁ + L₂) * (kp + kd) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show kd ^ 2 * b_min = kd * (kd * b_min) by ring,
        show (L₁ + L₂) * kd = kd * (L₁ + L₂) by ring]
    exact lt_of_mul_lt_mul_left hlt hkd.le
  refine ⟨hkp, hki, hkd, by positivity, ?_, ?_⟩
  · have hkd_prod : (L₁ + L₂) ^ 2 / b_min < kd * (L₁ + L₂) := by
      simpa [div_mul_eq_mul_div, sq] using mul_lt_mul_of_pos_right h_kd_lower (add_pos hL₁ hL₂)
    have hrem : 0 < (L₁ ^ 2 + 3 * L₁ * L₂ + 2 * L₂ ^ 2) / (2 * b_min) := by positivity
    have hid : (L₁ + L₂) ^ 2 / b_min - L₁ ^ 2 / (2 * b_min) - L₁ * L₂ / (2 * b_min) =
        (L₁ ^ 2 + 3 * L₁ * L₂ + 2 * L₂ ^ 2) / (2 * b_min) := by field_simp [hb.ne']; ring
    linarith [mul_pos hkp hL₂, mul_pos hkd hL₂]
  · have hkp_prod : (L₁ + L₂) ^ 2 / b_min < kp * (L₁ + L₂) := by
      simpa [div_mul_eq_mul_div, sq] using mul_lt_mul_of_pos_right h_kp_lower (add_pos hL₁ hL₂)
    have hrem : 0 < (2 * L₁ ^ 2 + 3 * L₁ * L₂ + L₂ ^ 2) / (2 * b_min) := by positivity
    have hid : (L₁ + L₂) ^ 2 / b_min - L₂ ^ 2 / (2 * b_min) - L₁ * L₂ / (2 * b_min) =
        (2 * L₁ ^ 2 + 3 * L₁ * L₂ + L₂ ^ 2) / (2 * b_min) := by field_simp [hb.ne']; ring
    linarith [mul_pos hkp hL₁, mul_pos hkd hL₁]

/-- **Common quadratic Lyapunov decay for MIMO PID control**: for positive `(L₁, L₂, b_min)` and
`(kp, ki, kd) ∈ omegaPID L₁ L₂ b_min`, there exists a constant `α > 0` (depending only on
`(kp, ki, kd, L₁, L₂, b_min)` and independent of the dimension `n`) such that for every `n : ℕ` and
all `n × n` matrices `a, b, θ` satisfying `matOpNorm a ≤ L₁`, `matOpNorm b ≤ L₂`, and
`b_min • 1 ≤ symmPart θ`, the Lyapunov matrix `P = pidLyapunovP n b_min kp ki kd` and transition
matrix `A = pidSystemMatA n kp ki kd a b θ` satisfy `P * A + Aᵀ * P ≤ (-α) • 1` and
`2 * ⟪P z, A z⟫ ≤ -α * ‖z‖ ^ 2`. -/
theorem exists_pid_common_lyapunov_decay {L₁ L₂ b_min kp ki kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    (hp : (kp, ki, kd) ∈ omegaPID L₁ L₂ b_min) :
    ∃ α > 0, ∀ (n : ℕ) (a b θ : Matrix (Fin n) (Fin n) ℝ),
      matOpNorm a ≤ L₁ → matOpNorm b ≤ L₂ →
      b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmPart θ →
      let P := pidLyapunovP n b_min kp ki kd
      let A := pidSystemMatA n kp ki kd a b θ
      P * A + Aᵀ * P ≤ (-α) • 1 ∧
        ∀ z : EuclideanSpace ℝ (Fin n ⊕ (Fin n ⊕ Fin n)),
          2 * ⟪P.toEuclideanLin z, A.toEuclideanLin z⟫_ℝ ≤ -α * ‖z‖ ^ 2 := by
  obtain ⟨hkp, hki, hkd, hβ₁_nn, hδ₁_gt, hδ₂_gt⟩ := pid_gain_margin_bounds hL₁ hL₂ hb hp
  set δ₁ : ℝ := 2 * (kp ^ 2 - 2 * ki * kd) * b_min - 2 * kp * L₁ - L₁ ^ 2 / (2 * b_min)
  set δ₂ : ℝ := 2 * (kd ^ 2 * b_min - kp) - 2 * kd * L₂ - L₂ ^ 2 / (2 * b_min)
  set β₁ : ℝ := kp * L₂ + kd * L₁ + L₁ * L₂ / (2 * b_min)
  set c₁ : ℝ := 2 * ki ^ 2 * b_min
  set c₂ : ℝ := min (δ₁ - β₁) (δ₂ - β₁)
  set R : ℝ := (L₁ + L₂) / (2 * ki * b_min)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := lt_min (sub_pos.mpr hδ₁_gt) (sub_pos.mpr hδ₂_gt)
  set t : ℝ := c₂ / (4 * (c₂ + c₁ * R ^ 2))
  set α : ℝ := min (c₁ * t) (c₂ / 2)
  have hα_pos : 0 < α := (completed_square_lower_bound (μ := Fin 1) hc₁_pos hc₂_pos R).1
  refine ⟨α, hα_pos, fun n a b θ ha hb_mat hθ ↦ ?_⟩
  refine loewner_neg_smul_one_of_neg_two_inner (isHermitian_pidLyapunovP n b_min kp ki kd)
    (pidSystemMatA n kp ki kd a b θ) fun z ↦ ?_
  set z₀ : EuclideanSpace ℝ (Fin n) := fstVec2 z
  set z₁ : EuclideanSpace ℝ (Fin n) := fstVec2 (sndVec2 z)
  set z₂ : EuclideanSpace ℝ (Fin n) := sndVec2 (sndVec2 z)
  have hz_eq : z = vec3 z₀ z₁ z₂ := by rw [vec3, vec2_fstVec2_sndVec2, vec2_fstVec2_sndVec2]
  rw [hz_eq]
  set w : EuclideanSpace ℝ (Fin n) := ki • z₀ + kp • z₁ + kd • z₂
  set s : EuclideanSpace ℝ (Fin n) := a.toEuclideanLin z₁ + b.toEuclideanLin z₂
  have hPz : (pidLyapunovP n b_min kp ki kd).toEuclideanLin (vec3 z₀ z₁ z₂) =
      vec3 ((2 * ki * kp * b_min) • z₀ + (2 * ki * kd * b_min) • z₁ + ki • z₂)
        ((2 * ki * kd * b_min) • z₀ + (2 * kp * kd * b_min - ki) • z₁ + kp • z₂) w := by
    rw [pidLyapunovP, vec3, toEuclideanLin_fromBlocks_vec2, toEuclideanLin_fromCols_vec2,
      toEuclideanLin_fromRows_apply, toEuclideanLin_fromBlocks_vec2]
    simp only [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, ← vec2_add, vec3, w]
    refine congr_arg₂ vec2 ?_ (congr_arg₂ vec2 ?_ ?_) <;> (ext i; simp; ring)
  have hAz : (pidSystemMatA n kp ki kd a b θ).toEuclideanLin (vec3 z₀ z₁ z₂) =
      vec3 z₁ z₂ (s - θ.toEuclideanLin w) := by
    simp [s, w]
  have hθ_lower := smul_norm_sq_le_inner_of_le_symmPart hθ w
  have hw_sq : ‖w‖ ^ 2 = ki ^ 2 * ‖z₀‖ ^ 2 + kp ^ 2 * ‖z₁‖ ^ 2 + kd ^ 2 * ‖z₂‖ ^ 2 +
      2 * ki * kp * ⟪z₀, z₁⟫_ℝ + 2 * ki * kd * ⟪z₀, z₂⟫_ℝ + 2 * kp * kd * ⟪z₁, z₂⟫_ℝ :=
    norm_combo3_sq ki kp kd z₀ z₁ z₂
  have hid_inner : -2 * ⟪(pidLyapunovP n b_min kp ki kd).toEuclideanLin (vec3 z₀ z₁ z₂),
        (pidSystemMatA n kp ki kd a b θ).toEuclideanLin (vec3 z₀ z₁ z₂)⟫_ℝ =
      2 * (⟪w, θ.toEuclideanLin w⟫_ℝ - b_min * ‖w‖ ^ 2) +
        2 * ki ^ 2 * b_min * ‖z₀‖ ^ 2 + 2 * (kp ^ 2 - 2 * ki * kd) * b_min * ‖z₁‖ ^ 2 +
        2 * (kd ^ 2 * b_min - kp) * ‖z₂‖ ^ 2 - 2 * ki * ⟪z₀, s⟫_ℝ -
        2 * ⟪kp • z₁ + kd • z₂, s⟫_ℝ := by
    rw [hPz, hAz, inner_vec3, hw_sq]
    have hws : ⟪w, s - θ.toEuclideanLin w⟫_ℝ =
        ki * ⟪z₀, s⟫_ℝ + ⟪kp • z₁ + kd • z₂, s⟫_ℝ - ⟪w, θ.toEuclideanLin w⟫_ℝ := by
      have hw_split : w = ki • z₀ + (kp • z₁ + kd • z₂) := by dsimp [w]; abel
      conv_lhs => rw [inner_sub_right]
      conv_lhs => arg 1; rw [hw_split, inner_add_left, real_inner_smul_left]
    rw [hws]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm z₂ z₁]
    ring
  set u : EuclideanSpace ℝ (Fin n) := (-(2 * ki * b_min)⁻¹) • s
  have hsq_z₀ : 2 * ki ^ 2 * b_min * ‖z₀‖ ^ 2 - 2 * ki * ⟪z₀, s⟫_ℝ =
      c₁ * ‖z₀ + u‖ ^ 2 - (2 * b_min)⁻¹ * ‖s‖ ^ 2 := sq_z0_complete hki hb z₀ s
  have hs_norm : ‖s‖ ≤ L₁ * ‖z₁‖ + L₂ * ‖z₂‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_toEuclideanLin_le_matOpNorm a z₁).trans
        (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
      ((norm_toEuclideanLin_le_matOpNorm b z₂).trans
        (mul_le_mul_of_nonneg_right hb_mat (norm_nonneg _))))
  have hs_div : (2 * b_min)⁻¹ * ‖s‖ ^ 2 ≤
      (L₁ ^ 2 / (2 * b_min)) * ‖z₁‖ ^ 2 + 2 * (L₁ * L₂ / (2 * b_min)) * ‖z₁‖ * ‖z₂‖ +
        (L₂ ^ 2 / (2 * b_min)) * ‖z₂‖ ^ 2 := by
    have hs_sq := (pow_le_pow_left₀ (norm_nonneg s) hs_norm 2).trans_eq (add_sq _ _)
    exact (mul_le_mul_of_nonneg_left hs_sq (by positivity)).trans_eq (by ring)
  have hcross := inner_cross_linear_bound hkp.le hkd.le ha hb_mat z₁ z₂
  have hquad := two_block_scalar_quad_lower (δ₁ := δ₁) (δ₂ := δ₂) (x := ‖z₁‖) (y := ‖z₂‖) hβ₁_nn
  have hrem_lower : c₂ * ‖vec2 z₁ z₂‖ ^ 2 ≤
      2 * (kp ^ 2 - 2 * ki * kd) * b_min * ‖z₁‖ ^ 2 + 2 * (kd ^ 2 * b_min - kp) * ‖z₂‖ ^ 2 -
        (2 * b_min)⁻¹ * ‖s‖ ^ 2 - 2 * ⟪kp • z₁ + kd • z₂, s⟫_ℝ := by
    rw [norm_vec2_sq]; dsimp [c₂, δ₁, δ₂, β₁, s] at hquad hcross ⊢; linarith
  have hu_norm : ‖u‖ ≤ R * ‖vec2 z₁ z₂‖ := by
    have hv1 := mul_le_mul_of_nonneg_left (norm_le_norm_vec2_left z₁ z₂) hL₁.le
    have hv2 := mul_le_mul_of_nonneg_left (norm_le_norm_vec2_right z₁ z₂) hL₂.le
    have hs_v : ‖s‖ ≤ (L₁ + L₂) * ‖vec2 z₁ z₂‖ := by linarith
    have hu_eq : ‖u‖ = (2 * ki * b_min)⁻¹ * ‖s‖ := by
      dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * ki * b_min))]
    rw [hu_eq]
    exact (mul_le_mul_of_nonneg_left hs_v (by positivity)).trans_eq (by dsimp [R]; ring)
  have hcomp := (completed_square_lower_bound (μ := Fin n) hc₁_pos hc₂_pos R).2
    z₀ u ‖vec2 z₁ z₂‖ (norm_nonneg _) hu_norm
  rw [norm_vec3_sq]; rw [norm_vec2_sq, ← add_assoc] at hcomp
  linarith

/-- **Coordinate-order counterexample for the transposed PID gain hypothesis**: for
`L₁ = 1 / 10`, `L₂ = 1 / 10`, `b_min = 1`, `kp = 1`, `ki = 100`, and `kd = 20`, all six parameters
are strictly positive and the transposed triple `(ki, kp, kd)` belongs to `omegaPID L₁ L₂ b_min`,
yet `pidLyapunovP 1 b_min kp ki kd` has diagonal entry `-60` and is not positive definite. -/
theorem not_posDef_pidLyapunovP_of_swapped_omegaPID :
    let L₁ : ℝ := 1 / 10; let L₂ : ℝ := 1 / 10; let b_min : ℝ := 1
    let kp : ℝ := 1; let ki : ℝ := 100; let kd : ℝ := 20
    0 < L₁ ∧ 0 < L₂ ∧ 0 < b_min ∧ 0 < kp ∧ 0 < ki ∧ 0 < kd ∧
      (ki, kp, kd) ∈ omegaPID L₁ L₂ b_min ∧
      ¬ (pidLyapunovP 1 b_min kp ki kd).PosDef := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [mem_omegaPID_iff, kBar_def]; norm_num
  · intro hpd
    have hdiag := hpd.diag_pos (i := Sum.inr (Sum.inl (0 : Fin 1)))
    have hval : pidLyapunovP 1 1 1 100 20 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) = -60 := by
      simp [pidLyapunovP]; norm_num
    linarith

end PIDLyapunov

/-! ### 5. PD Common Quadratic Lyapunov Matrix and Decay Bound -/

section PDLyapunov

/-- The `2n × 2n` symmetric block Lyapunov matrix `P` for MIMO PD control on index type
`Fin n ⊕ Fin n`. -/
def pdLyapunovP (n : ℕ) (b_min kp kd : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks ((2 * kp * kd * b_min) • 1) (kp • 1) (kp • 1) (kd • 1)

theorem pdLyapunovP_def (n : ℕ) (b_min kp kd : ℝ) :
    pdLyapunovP n b_min kp kd =
      Matrix.fromBlocks ((2 * kp * kd * b_min) • 1) (kp • 1) (kp • 1) (kd • 1) := by
  rw [pdLyapunovP]

/-- The PD Lyapunov matrix `pdLyapunovP n b_min kp kd` is symmetric (`IsHermitian`). -/
theorem isHermitian_pdLyapunovP (n : ℕ) (b_min kp kd : ℝ) :
    (pdLyapunovP n b_min kp kd).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, pdLyapunovP]
  simp [Matrix.fromBlocks_transpose]

/-- The `2n × 2n` closed-loop PD state-transition block matrix `A` associated with gains `(kp, kd)`
and `n × n` sensitivity blocks `(a, b, θ)`. -/
def pdSystemMatA (n : ℕ) (kp kd : ℝ) (a b θ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (a - kp • θ) (b - kd • θ)

theorem pdSystemMatA_def (n : ℕ) (kp kd : ℝ) (a b θ : Matrix (Fin n) (Fin n) ℝ) :
    pdSystemMatA n kp kd a b θ = Matrix.fromBlocks 0 1 (a - kp • θ) (b - kd • θ) := by
  rw [pdSystemMatA]

/-- Action of `(pdSystemMatA n kp kd a b θ).toEuclideanLin` on `vec2 z₁ z₂`. -/
@[simp]
theorem toEuclideanLin_pdSystemMatA_vec2 (n : ℕ) (kp kd : ℝ)
    (a b θ : Matrix (Fin n) (Fin n) ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    (pdSystemMatA n kp kd a b θ).toEuclideanLin (vec2 z₁ z₂) =
      vec2 z₂ (a.toEuclideanLin z₁ + b.toEuclideanLin z₂ -
        θ.toEuclideanLin (kp • z₁ + kd • z₂)) := by
  rw [pdSystemMatA, toEuclideanLin_fromBlocks_vec2]
  simp only [map_zero, LinearMap.zero_apply, zero_add, toEuclideanLin_one_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, map_add]
  congr 1
  ext i; simp; ring

private lemma pdLyapunovP_eq_submatrix_kronecker (n : ℕ) (b_min kp kd : ℝ) :
    pdLyapunovP n b_min kp kd =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ pdLyapunovP 1 b_min kp kd).submatrix
        (equivSum2Prod n) (equivSum2Prod n) := by
  ext (i | i) (j | j) <;>
    simp [pdLyapunovP, equivSum2Prod, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- For positive `(L₁, L₂, b_min)` and `(kp, kd) ∈ omegaPD L₁ L₂ b_min`, the `2n × 2n` Lyapunov
matrix `pdLyapunovP n b_min kp kd` is positive definite for every dimension `n`. -/
theorem posDef_pdLyapunovP {L₁ L₂ b_min kp kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    (hp : (kp, kd) ∈ omegaPD L₁ L₂ b_min) (n : ℕ) :
    (pdLyapunovP n b_min kp kd).PosDef := by
  rw [pdLyapunovP_eq_submatrix_kronecker]
  refine (Matrix.PosDef.one_kronecker ?_).submatrix (equivSum2Prod n).injective
  rw [mem_omegaPD_iff] at hp
  rcases hp with ⟨hkp, hkd, _, h2⟩
  have hkb_pos : 0 < kBar L₁ L₂ b_min kp kd := by rw [kBar_def]; positivity
  have h_kd_sq : kp < kd ^ 2 * b_min := (div_lt_iff₀ hb).mp (by linarith)
  rw [pdLyapunovP]
  refine posDef_two_by_two_scalar (by positivity) ?_
  have hprod : 0 < kp * (2 * kd ^ 2 * b_min - kp) := mul_pos hkp (by linarith)
  linarith [show 2 * kp * kd * b_min * kd - kp ^ 2 = kp * (2 * kd ^ 2 * b_min - kp) by ring]

/-- For `n ≥ 1` (`[NeZero n]`), the smallest eigenvalue of `pdLyapunovP n b_min kp kd` coincides
with that of the `2 × 2` matrix `pdLyapunovP 1 b_min kp kd`. -/
theorem minEig_pdLyapunovP_eq_one (n : ℕ) [NeZero n] (b_min kp kd : ℝ) :
    minEig (isHermitian_pdLyapunovP n b_min kp kd) =
      minEig (isHermitian_pdLyapunovP 1 b_min kp kd) :=
  minEig_submatrix_one_kronecker_eq (equivSum2Prod n)
    (pdLyapunovP_eq_submatrix_kronecker n b_min kp kd)
    (isHermitian_pdLyapunovP 1 b_min kp kd) (isHermitian_pdLyapunovP n b_min kp kd)

/-- For `n ≥ 1` (`[NeZero n]`), the largest eigenvalue of `pdLyapunovP n b_min kp kd` coincides
with that of the `2 × 2` matrix `pdLyapunovP 1 b_min kp kd`. -/
theorem maxEig_pdLyapunovP_eq_one (n : ℕ) [NeZero n] (b_min kp kd : ℝ) :
    maxEig (isHermitian_pdLyapunovP n b_min kp kd) =
      maxEig (isHermitian_pdLyapunovP 1 b_min kp kd) :=
  maxEig_submatrix_one_kronecker_eq (equivSum2Prod n)
    (pdLyapunovP_eq_submatrix_kronecker n b_min kp kd)
    (isHermitian_pdLyapunovP 1 b_min kp kd) (isHermitian_pdLyapunovP n b_min kp kd)

/-- **Common quadratic Lyapunov decay for MIMO PD control**: for positive `(L₁, L₂, b_min)` and
`(kp, kd) ∈ omegaPD L₁ L₂ b_min`, there exists a constant `β > 0` (depending only on
`(kp, kd, L₁, L₂, b_min)` and independent of `n`) such that for every `n : ℕ` and all `n × n`
matrices `a, b, θ` satisfying `matOpNorm a ≤ L₁`, `matOpNorm b ≤ L₂`, and
`b_min • 1 ≤ symmPart θ`, the matrices `P = pdLyapunovP n b_min kp kd` and
`A = pdSystemMatA n kp kd a b θ` satisfy `P * A + Aᵀ * P ≤ (-β) • 1` and
`2 * ⟪P z, A z⟫ ≤ -β * ‖z‖ ^ 2`. -/
theorem exists_pd_common_lyapunov_decay {L₁ L₂ b_min kp kd : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hb : 0 < b_min)
    (hp : (kp, kd) ∈ omegaPD L₁ L₂ b_min) :
    ∃ β > 0, ∀ (n : ℕ) (a b θ : Matrix (Fin n) (Fin n) ℝ),
      matOpNorm a ≤ L₁ → matOpNorm b ≤ L₂ →
      b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmPart θ →
      let P := pdLyapunovP n b_min kp kd
      let A := pdSystemMatA n kp kd a b θ
      P * A + Aᵀ * P ≤ (-β) • 1 ∧
        ∀ z : EuclideanSpace ℝ (Fin n ⊕ Fin n),
          2 * ⟪P.toEuclideanLin z, A.toEuclideanLin z⟫_ℝ ≤ -β * ‖z‖ ^ 2 := by
  rw [mem_omegaPD_iff] at hp
  rcases hp with ⟨hkp, hkd, h1, h2⟩
  have hkb_eq : kBar L₁ L₂ b_min kp kd * b_min = (L₁ + L₂) * (kp + kd) := by
    rw [kBar_def]; exact div_mul_cancel₀ _ hb.ne'
  set β₁ : ℝ := 2 * (kp ^ 2 - kBar L₁ L₂ b_min kp kd) * b_min
  set β₂ : ℝ := 2 * (kd ^ 2 * b_min - kp - kBar L₁ L₂ b_min kp kd * b_min)
  set β : ℝ := min β₁ β₂
  have hβ₁_pos : 0 < β₁ := mul_pos (mul_pos two_pos (sub_pos.mpr h1)) hb
  have hβ₂_pos : 0 < β₂ := by
    have hlt := mul_lt_mul_of_pos_right h2 hb
    have hdiv : (kp / b_min + kBar L₁ L₂ b_min kp kd) * b_min =
        kp + kBar L₁ L₂ b_min kp kd * b_min := by field_simp [hb.ne']
    dsimp [β₂]; linarith
  have hc1_le : 2 * kp * L₁ + (kp * L₂ + kd * L₁) ≤ 2 * (kBar L₁ L₂ b_min kp kd * b_min) := by
    rw [hkb_eq]; linarith [mul_pos hkp hL₂, mul_pos hkd hL₁, mul_pos hkd hL₂]
  have hc2_le : 2 * kd * L₂ + (kp * L₂ + kd * L₁) ≤ 2 * (kBar L₁ L₂ b_min kp kd * b_min) := by
    rw [hkb_eq]; linarith [mul_pos hkp hL₁, mul_pos hkp hL₂, mul_pos hkd hL₁]
  refine ⟨β, lt_min hβ₁_pos hβ₂_pos, fun n a b θ ha hb_mat hθ ↦ ?_⟩
  refine loewner_neg_smul_one_of_neg_two_inner (isHermitian_pdLyapunovP n b_min kp kd)
    (pdSystemMatA n kp kd a b θ) fun z ↦ ?_
  set z₁ : EuclideanSpace ℝ (Fin n) := fstVec2 z
  set z₂ : EuclideanSpace ℝ (Fin n) := sndVec2 z
  rw [(vec2_fstVec2_sndVec2 z).symm]
  set w : EuclideanSpace ℝ (Fin n) := kp • z₁ + kd • z₂
  set s : EuclideanSpace ℝ (Fin n) := a.toEuclideanLin z₁ + b.toEuclideanLin z₂
  have hPz : (pdLyapunovP n b_min kp kd).toEuclideanLin (vec2 z₁ z₂) =
      vec2 ((2 * kp * kd * b_min) • z₁ + kp • z₂) w := by
    rw [pdLyapunovP, toEuclideanLin_fromBlocks_vec2]; simp [w]
  have hAz : (pdSystemMatA n kp kd a b θ).toEuclideanLin (vec2 z₁ z₂) =
      vec2 z₂ (s - θ.toEuclideanLin w) := by
    simp [s, w]
  have hθ_lower := smul_norm_sq_le_inner_of_le_symmPart hθ w
  have hw_sq : ‖w‖ ^ 2 = kp ^ 2 * ‖z₁‖ ^ 2 + 2 * kp * kd * ⟪z₁, z₂⟫_ℝ + kd ^ 2 * ‖z₂‖ ^ 2 :=
    norm_combo2_sq kp kd z₁ z₂
  have hid_inner : -2 * ⟪(pdLyapunovP n b_min kp kd).toEuclideanLin (vec2 z₁ z₂),
        (pdSystemMatA n kp kd a b θ).toEuclideanLin (vec2 z₁ z₂)⟫_ℝ =
      2 * (⟪w, θ.toEuclideanLin w⟫_ℝ - b_min * ‖w‖ ^ 2) +
        2 * kp ^ 2 * b_min * ‖z₁‖ ^ 2 + 2 * (kd ^ 2 * b_min - kp) * ‖z₂‖ ^ 2 - 2 * ⟪w, s⟫_ℝ := by
    rw [hPz, hAz, inner_vec2, inner_sub_right, hw_sq]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hcross := inner_cross_linear_bound hkp.le hkd.le ha hb_mat z₁ z₂
  have hquad := two_block_scalar_quad_lower
    (δ₁ := 2 * kp ^ 2 * b_min - 2 * kp * L₁)
    (δ₂ := 2 * (kd ^ 2 * b_min - kp) - 2 * kd * L₂)
    (β₁ := kp * L₂ + kd * L₁) (x := ‖z₁‖) (y := ‖z₂‖) (by positivity)
  have hβ_le : β ≤ min (2 * kp ^ 2 * b_min - 2 * kp * L₁ - (kp * L₂ + kd * L₁))
      (2 * (kd ^ 2 * b_min - kp) - 2 * kd * L₂ - (kp * L₂ + kd * L₁)) :=
    le_min ((min_le_left β₁ β₂).trans (by dsimp [β₁]; linarith))
      ((min_le_right β₁ β₂).trans (by dsimp [β₂]; linarith))
  have hβ_quad := mul_le_mul_of_nonneg_right hβ_le (by positivity : 0 ≤ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2)
  rw [norm_vec2_sq, hid_inner]; dsimp [w, s] at hcross ⊢; linarith

end PDLyapunov

/-! ### 6. PI Common Quadratic Lyapunov Matrix and Decay Bound -/

section PILyapunov

/-- The `2n × 2n` symmetric block Lyapunov matrix `P` for MIMO PI control on index type
`Fin n ⊕ Fin n`. -/
def piLyapunovP (n : ℕ) (b_min kp ki : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks ((2 * kp * ki * b_min) • 1) (ki • 1) (ki • 1) (kp • 1)

theorem piLyapunovP_def (n : ℕ) (b_min kp ki : ℝ) :
    piLyapunovP n b_min kp ki =
      Matrix.fromBlocks ((2 * kp * ki * b_min) • 1) (ki • 1) (ki • 1) (kp • 1) := by
  rw [piLyapunovP]

/-- The PI Lyapunov matrix `piLyapunovP n b_min kp ki` is symmetric (`IsHermitian`). -/
theorem isHermitian_piLyapunovP (n : ℕ) (b_min kp ki : ℝ) :
    (piLyapunovP n b_min kp ki).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, piLyapunovP]
  simp [Matrix.fromBlocks_transpose]

/-- The `2n × 2n` closed-loop PI state-transition block matrix `A` associated with gains `(kp, ki)`
and `n × n` sensitivity blocks `(a, θ)`. -/
def piSystemMatA (n : ℕ) (kp ki : ℝ) (a θ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-(ki • θ)) (a - kp • θ)

theorem piSystemMatA_def (n : ℕ) (kp ki : ℝ) (a θ : Matrix (Fin n) (Fin n) ℝ) :
    piSystemMatA n kp ki a θ = Matrix.fromBlocks 0 1 (-(ki • θ)) (a - kp • θ) := by
  rw [piSystemMatA]

/-- Action of `(piSystemMatA n kp ki a θ).toEuclideanLin` on `vec2 z₀ z₁`. -/
@[simp]
theorem toEuclideanLin_piSystemMatA_vec2 (n : ℕ) (kp ki : ℝ)
    (a θ : Matrix (Fin n) (Fin n) ℝ) (z₀ z₁ : EuclideanSpace ℝ (Fin n)) :
    (piSystemMatA n kp ki a θ).toEuclideanLin (vec2 z₀ z₁) =
      vec2 z₁ (a.toEuclideanLin z₁ - θ.toEuclideanLin (ki • z₀ + kp • z₁)) := by
  rw [piSystemMatA, toEuclideanLin_fromBlocks_vec2]
  simp only [map_zero, LinearMap.zero_apply, zero_add, toEuclideanLin_one_apply, map_neg, map_sub,
    map_smul, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add]
  congr 1
  ext i; simp; ring

private lemma piLyapunovP_eq_submatrix_kronecker (n : ℕ) (b_min kp ki : ℝ) :
    piLyapunovP n b_min kp ki =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ piLyapunovP 1 b_min kp ki).submatrix
        (equivSum2Prod n) (equivSum2Prod n) := by
  ext (i | i) (j | j) <;>
    simp [piLyapunovP, equivSum2Prod, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- For positive `(L, b_min)` and `(kp, ki) ∈ omegaPI L b_min`, the `2n × 2n` Lyapunov matrix
`piLyapunovP n b_min kp ki` is positive definite for every dimension `n`. -/
theorem posDef_piLyapunovP {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min)
    (hp : (kp, ki) ∈ omegaPI L b_min) (n : ℕ) :
    (piLyapunovP n b_min kp ki).PosDef := by
  rw [piLyapunovP_eq_submatrix_kronecker]
  refine (Matrix.PosDef.one_kronecker ?_).submatrix (equivSum2Prod n).injective
  rw [mem_omegaPI_iff] at hp
  rcases hp with ⟨hkp, hki, hineq⟩
  have h_kpL_pos : 0 < kp * L + L ^ 2 / (4 * b_min) := by positivity
  have h_ki_lt : ki < kp ^ 2 * b_min := by linarith
  rw [piLyapunovP]
  refine posDef_two_by_two_scalar (by positivity) ?_
  have hprod : 0 < ki * (2 * kp ^ 2 * b_min - ki) := mul_pos hki (by linarith)
  linarith [show 2 * kp * ki * b_min * kp - ki ^ 2 = ki * (2 * kp ^ 2 * b_min - ki) by ring]

/-- For `n ≥ 1` (`[NeZero n]`), the smallest eigenvalue of `piLyapunovP n b_min kp ki` coincides
with that of the `2 × 2` matrix `piLyapunovP 1 b_min kp ki`. -/
theorem minEig_piLyapunovP_eq_one (n : ℕ) [NeZero n] (b_min kp ki : ℝ) :
    minEig (isHermitian_piLyapunovP n b_min kp ki) =
      minEig (isHermitian_piLyapunovP 1 b_min kp ki) :=
  minEig_submatrix_one_kronecker_eq (equivSum2Prod n)
    (piLyapunovP_eq_submatrix_kronecker n b_min kp ki)
    (isHermitian_piLyapunovP 1 b_min kp ki) (isHermitian_piLyapunovP n b_min kp ki)

/-- For `n ≥ 1` (`[NeZero n]`), the largest eigenvalue of `piLyapunovP n b_min kp ki` coincides
with that of the `2 × 2` matrix `piLyapunovP 1 b_min kp ki`. -/
theorem maxEig_piLyapunovP_eq_one (n : ℕ) [NeZero n] (b_min kp ki : ℝ) :
    maxEig (isHermitian_piLyapunovP n b_min kp ki) =
      maxEig (isHermitian_piLyapunovP 1 b_min kp ki) :=
  maxEig_submatrix_one_kronecker_eq (equivSum2Prod n)
    (piLyapunovP_eq_submatrix_kronecker n b_min kp ki)
    (isHermitian_piLyapunovP 1 b_min kp ki) (isHermitian_piLyapunovP n b_min kp ki)

/-- **Common quadratic Lyapunov decay for MIMO PI control**: for positive `(L, b_min)` and
`(kp, ki) ∈ omegaPI L b_min`, there exists a constant `γ > 0` (depending only on
`(kp, ki, L, b_min)` and independent of `n`) such that for every `n : ℕ` and all `n × n` matrices
`a, θ` satisfying `matOpNorm a ≤ L` and `b_min • 1 ≤ symmPart θ`, the matrices
`P = piLyapunovP n b_min kp ki` and `A = piSystemMatA n kp ki a θ` satisfy
`P * A + Aᵀ * P ≤ (-γ) • 1` and `2 * ⟪P z, A z⟫ ≤ -γ * ‖z‖ ^ 2`. -/
theorem exists_pi_common_lyapunov_decay {L b_min kp ki : ℝ}
    (hL : 0 < L) (hb : 0 < b_min)
    (hp : (kp, ki) ∈ omegaPI L b_min) :
    ∃ γ > 0, ∀ (n : ℕ) (a θ : Matrix (Fin n) (Fin n) ℝ),
      matOpNorm a ≤ L →
      b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ symmPart θ →
      let P := piLyapunovP n b_min kp ki
      let A := piSystemMatA n kp ki a θ
      P * A + Aᵀ * P ≤ (-γ) • 1 ∧
        ∀ z : EuclideanSpace ℝ (Fin n ⊕ Fin n),
          2 * ⟪P.toEuclideanLin z, A.toEuclideanLin z⟫_ℝ ≤ -γ * ‖z‖ ^ 2 := by
  rw [mem_omegaPI_iff] at hp
  rcases hp with ⟨hkp, hki, hineq⟩
  set c₁ : ℝ := 2 * ki ^ 2 * b_min
  set c₂ : ℝ := 2 * (kp ^ 2 * b_min - kp * L - ki - L ^ 2 / (4 * b_min))
  set R : ℝ := L / (2 * ki * b_min)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; linarith
  set t : ℝ := c₂ / (4 * (c₂ + c₁ * R ^ 2))
  set γ : ℝ := min (c₁ * t) (c₂ / 2)
  have hγ_pos : 0 < γ := (completed_square_lower_bound (μ := Fin 1) hc₁_pos hc₂_pos R).1
  refine ⟨γ, hγ_pos, fun n a θ ha hθ ↦ ?_⟩
  refine loewner_neg_smul_one_of_neg_two_inner (isHermitian_piLyapunovP n b_min kp ki)
    (piSystemMatA n kp ki a θ) fun z ↦ ?_
  set z₀ : EuclideanSpace ℝ (Fin n) := fstVec2 z
  set z₁ : EuclideanSpace ℝ (Fin n) := sndVec2 z
  rw [(vec2_fstVec2_sndVec2 z).symm]
  set w : EuclideanSpace ℝ (Fin n) := ki • z₀ + kp • z₁
  set s : EuclideanSpace ℝ (Fin n) := a.toEuclideanLin z₁
  have hPz : (piLyapunovP n b_min kp ki).toEuclideanLin (vec2 z₀ z₁) =
      vec2 ((2 * kp * ki * b_min) • z₀ + ki • z₁) w := by
    rw [piLyapunovP, toEuclideanLin_fromBlocks_vec2]; simp [w]
  have hAz : (piSystemMatA n kp ki a θ).toEuclideanLin (vec2 z₀ z₁) =
      vec2 z₁ (s - θ.toEuclideanLin w) := by
    simp [s, w]
  have hθ_lower := smul_norm_sq_le_inner_of_le_symmPart hθ w
  have hw_sq : ‖w‖ ^ 2 = ki ^ 2 * ‖z₀‖ ^ 2 + 2 * ki * kp * ⟪z₀, z₁⟫_ℝ + kp ^ 2 * ‖z₁‖ ^ 2 :=
    norm_combo2_sq ki kp z₀ z₁
  have hid_inner : -2 * ⟪(piLyapunovP n b_min kp ki).toEuclideanLin (vec2 z₀ z₁),
        (piSystemMatA n kp ki a θ).toEuclideanLin (vec2 z₀ z₁)⟫_ℝ =
      2 * (⟪w, θ.toEuclideanLin w⟫_ℝ - b_min * ‖w‖ ^ 2) +
        2 * ki ^ 2 * b_min * ‖z₀‖ ^ 2 + 2 * (kp ^ 2 * b_min - ki) * ‖z₁‖ ^ 2 -
        2 * ki * ⟪z₀, s⟫_ℝ - 2 * kp * ⟪z₁, s⟫_ℝ := by
    rw [hPz, hAz, inner_vec2, inner_sub_right, hw_sq]
    have hws : ⟪w, s⟫_ℝ = ki * ⟪z₀, s⟫_ℝ + kp * ⟪z₁, s⟫_ℝ := by
      dsimp [w]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [hws]; simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  set u : EuclideanSpace ℝ (Fin n) := (-(2 * ki * b_min)⁻¹) • s
  have hsq_z₀ : 2 * ki ^ 2 * b_min * ‖z₀‖ ^ 2 - 2 * ki * ⟪z₀, s⟫_ℝ =
      c₁ * ‖z₀ + u‖ ^ 2 - (2 * b_min)⁻¹ * ‖s‖ ^ 2 := sq_z0_complete hki hb z₀ s
  have hs_norm : ‖s‖ ≤ L * ‖z₁‖ :=
    (norm_toEuclideanLin_le_matOpNorm a z₁).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hs_div : (2 * b_min)⁻¹ * ‖s‖ ^ 2 ≤ 2 * (L ^ 2 / (4 * b_min)) * ‖z₁‖ ^ 2 := by
    have hs_sq := (pow_le_pow_left₀ (norm_nonneg s) hs_norm 2).trans_eq (mul_pow L ‖z₁‖ 2)
    exact (mul_le_mul_of_nonneg_left hs_sq (by positivity)).trans_eq
      (by field_simp [hb.ne']; ring)
  have h11 : 2 * kp * ⟪z₁, s⟫_ℝ ≤ 2 * kp * L * ‖z₁‖ ^ 2 := by
    have hcs := (le_abs_self _).trans (abs_inner_toEuclideanLin_le_matOpNorm a z₁ z₁)
    have hle := hcs.trans (by
      simpa [sq, mul_assoc] using
        mul_le_mul_of_nonneg_right ha (mul_nonneg (norm_nonneg z₁) (norm_nonneg z₁)))
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  have hu_norm : ‖u‖ ≤ R * ‖z₁‖ := by
    have hu_eq : ‖u‖ = (2 * ki * b_min)⁻¹ * ‖s‖ := by
      dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * ki * b_min))]
    rw [hu_eq]
    exact (mul_le_mul_of_nonneg_left hs_norm (by positivity)).trans_eq (by dsimp [R]; ring)
  have hcomp := (completed_square_lower_bound (μ := Fin n) hc₁_pos hc₂_pos R).2
    z₀ u ‖z₁‖ (norm_nonneg _) hu_norm
  rw [norm_vec2_sq]; dsimp [c₂] at hcomp; linarith

end PILyapunov

end Papers.arxiv_2010_06864
