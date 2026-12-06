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

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Papers.arxiv_2010_06864.Defs

import PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard Global Diffeomorphism Criterion, Equilibrium Inputs, and Shifted Error Plants

Global $C^1$ diffeomorphism characterizations on $\mathbb{R}^n$, segment-averaged Jacobian
calculus, positive-definite symmetrized Jacobian coercivity, unique steady-state control inputs,
and state-dependent linear-like decompositions for Cheng Zhao and Lei Guo, *Towards a Theoretical
Foundation of PID Control for Uncertain Nonlinear Systems* (`arXiv:2010.06864v2`, *Automatica*
2022).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2010_06864`:

- **Global $C^1$ diffeomorphism criteria**:
  `isContDiffDiffeomorph_one_iff_bijective_and_contDiff_surjInv`,
  `isContDiffDiffeomorph_one_iff_bijective_and_contDiff_invFun`,
  `isUnit_jacobianMat_iff_isInvertible_fderiv`, `hadamard_global_diffeomorph_iff`.
- **Segment-averaged Jacobians, coercivity, and global invertibility**:
  `segmentAvgJac`, `continuous_jacobianMat`, `continuous_segmentAvgJac`,
  `toEuclideanLin_segmentAvgJac_sub`, `toEuclideanLin_segmentAvgJac_zero`,
  `le_symmPart_segmentAvgJac`, `matOpNorm_segmentAvgJac_le`,
  `minEig_mul_norm_sq_le_inner_sub_of_le_symmPart_jacobianMat`,
  `minEig_mul_norm_sq_le_abs_inner_sub`, `minEig_mul_norm_le_norm_sub`,
  `isUnit_of_posDef_symmPart`, `isContDiffDiffeomorph_of_posDef_le_symmPart_jacobianMat`,
  `bijective_of_posDef_le_symmPart_jacobianMat`, `surjective_of_posDef_le_symmPart_jacobianMat`.
- **Unique equilibrium control inputs $u^*$**:
  `isContDiffDiffeomorph_inputMap_of_mem_funcSpacePID`, `existsUnique_eq_zero_of_mem_funcSpacePID`,
  `equilibriumInputPID`, `equilibriumInputPID_spec`, `equilibriumInputPID_eq_iff`,
  `eq_equilibriumInputPID_of_eq_zero`, `equilibriumInputPID_eq_zero_of_mem_funcSpacePD`,
  `isContDiffDiffeomorph_inputMap_of_mem_funcSpacePI`, `existsUnique_eq_zero_of_mem_funcSpacePI`,
  `equilibriumInputPI`, `equilibriumInputPI_spec`, `equilibriumInputPI_eq_iff`,
  `eq_equilibriumInputPI_of_eq_zero`.
- **Shifted error plants and mean-value matrix decompositions**:
  `shiftedPlant2nd`, `contDiff_shiftedPlant2nd`, `shiftedPlant2nd_zero`,
  `shiftedPlant2nd_equilibriumInputPID_zero`, `matOpNorm_partialJacX₁_shiftedPlant2nd_le`,
  `matOpNorm_partialJacX₂_shiftedPlant2nd_le`, `symmPart_partialJacU_shiftedPlant2nd_le`,
  `plant2ndMatA`, `plant2ndMatB`, `plant2ndMatTheta`, `continuous_plant2ndMatA`,
  `continuous_plant2ndMatB`, `continuous_plant2ndMatTheta`, `shiftedPlant2nd_eq_decomposition`,
  `shiftedPlant2nd_decomposition_and_bounds`, `shiftedPlant1st`, `contDiff_shiftedPlant1st`,
  `shiftedPlant1st_zero`, `shiftedPlant1st_equilibriumInputPI_zero`,
  `matOpNorm_partialJacState_shiftedPlant1st_le`, `symmPart_partialJacInput_shiftedPlant1st_le`,
  `plant1stMatA`, `plant1stMatTheta`, `continuous_plant1stMatA`, `continuous_plant1stMatTheta`,
  `shiftedPlant1st_eq_decomposition`, `shiftedPlant1st_decomposition_and_bounds`.

## Source correspondence

Corresponds to Sections 2.1 and 4 of `arXiv:2010.06864v2` (`PID_4.tex`):
- Section 2.1 (global $C^1$ diffeomorphism definition):
  `isContDiffDiffeomorph_one_iff_bijective_and_contDiff_surjInv`,
  `isContDiffDiffeomorph_one_iff_bijective_and_contDiff_invFun`.
- Section 4, Theorem A1 (Hadamard's global inverse theorem on $\mathbb{R}^n$):
  `hadamard_global_diffeomorph_iff`.
- Section 4, Proposition 4.1 and Eq. (8):
  `segmentAvgJac`, `continuous_segmentAvgJac`, `toEuclideanLin_segmentAvgJac_sub`,
  `le_symmPart_segmentAvgJac`, `matOpNorm_segmentAvgJac_le`,
  `minEig_mul_norm_sq_le_abs_inner_sub`, `minEig_mul_norm_le_norm_sub`,
  `isContDiffDiffeomorph_of_posDef_le_symmPart_jacobianMat`,
  `bijective_of_posDef_le_symmPart_jacobianMat`,
  `surjective_of_posDef_le_symmPart_jacobianMat`.
- Section 4, Proofs of Theorems 3.1–3.3 (Eqs. (13)–(17) and (23)–(26)):
  `existsUnique_eq_zero_of_mem_funcSpacePID`, `equilibriumInputPID`,
  `existsUnique_eq_zero_of_mem_funcSpacePI`, `equilibriumInputPI`,
  `shiftedPlant2nd`, `plant2ndMatA`, `plant2ndMatB`, `plant2ndMatTheta`,
  `shiftedPlant2nd_decomposition_and_bounds`,
  `shiftedPlant1st`, `plant1stMatA`, `plant1stMatTheta`,
  `shiftedPlant1st_decomposition_and_bounds`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2010_06864

/-! ### 1. Global $C^1$ Diffeomorphism Characterizations and Hadamard's Theorem -/

section GlobalDiffeomorph

/-- A map `Φ` on `EuclideanSpace ℝ (Fin n)` is a global `C¹` diffeomorphism if and only if `Φ` is
of class `C¹`, bijective, and its surjective inverse `Function.surjInv` is of class `C¹`. -/
theorem isContDiffDiffeomorph_one_iff_bijective_and_contDiff_surjInv {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsContDiffDiffeomorph ℝ 1 Φ ↔
      ContDiff ℝ 1 Φ ∧ ∃ h : Function.Bijective Φ, ContDiff ℝ 1 (Function.surjInv h.2) := by
  rw [isContDiffDiffeomorph_iff]
  refine ⟨fun ⟨hC, g, hL, hR, hgC⟩ ↦ ?_, fun ⟨hC, hbij, hgC⟩ ↦ ?_⟩
  · have hbij : Function.Bijective Φ := ⟨hL.injective, hR.surjective⟩
    have hge : Function.surjInv hbij.2 = g :=
      funext fun y ↦ hbij.1 ((Function.surjInv_eq hbij.2 y).trans (hR y).symm)
    exact ⟨hC, hbij, hge ▸ hgC⟩
  · exact ⟨hC, Function.surjInv hbij.2, Function.leftInverse_surjInv hbij,
      Function.rightInverse_surjInv hbij.2, hgC⟩

/-- A map `Φ` on `EuclideanSpace ℝ (Fin n)` is a global `C¹` diffeomorphism if and only if `Φ` is
of class `C¹`, bijective, and its set-theoretic inverse `Function.invFun Φ` is of class `C¹`. -/
theorem isContDiffDiffeomorph_one_iff_bijective_and_contDiff_invFun {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsContDiffDiffeomorph ℝ 1 Φ ↔
      ContDiff ℝ 1 Φ ∧ Function.Bijective Φ ∧ ContDiff ℝ 1 (Function.invFun Φ) := by
  rw [isContDiffDiffeomorph_one_iff_bijective_and_contDiff_surjInv]
  refine ⟨fun ⟨hC, hbij, hsurj⟩ ↦ ⟨hC, hbij, ?_⟩, fun ⟨hC, hbij, hinv⟩ ↦ ⟨hC, hbij, ?_⟩⟩
  · have heq : Function.invFun Φ = Function.surjInv hbij.2 := funext fun y ↦
      hbij.1 ((Function.invFun_eq (hbij.2 y)).trans (Function.surjInv_eq hbij.2 y).symm)
    exact heq ▸ hsurj
  · have heq : Function.surjInv hbij.2 = Function.invFun Φ := funext fun y ↦
      hbij.1 ((Function.surjInv_eq hbij.2 y).trans (Function.invFun_eq (hbij.2 y)).symm)
    exact heq ▸ hinv

/-- At every point `x`, `jacobianMat Φ x` is a unit in `Matrix (Fin n) (Fin n) ℝ` if and only if
the Fréchet derivative `fderiv ℝ Φ x` is invertible as a continuous linear map. -/
theorem isUnit_jacobianMat_iff_isInvertible_fderiv {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    IsUnit (jacobianMat Φ x) ↔ (fderiv ℝ Φ x).IsInvertible := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : jacobianMat Φ x = LinearMap.toMatrixAlgEquiv b (fderiv ℝ Φ x).toLinearMap := by
    rw [jacobianMat_def]; rfl
  rw [hmat, isUnit_map_iff (LinearMap.toMatrixAlgEquiv b)]
  refine ⟨fun ⟨u, hu_eq⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let e_lin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearEquiv.ofLinearMap u.val u.inv u.val_inv u.inv_val
    exact ⟨e_lin.toContinuousLinearEquiv, ContinuousLinearMap.coe_inj.mp hu_eq⟩
  · rw [← he]
    exact ⟨⟨e.toLinearMap, e.symm.toLinearMap,
      LinearMap.ext fun v ↦ e.right_inv v, LinearMap.ext fun v ↦ e.left_inv v⟩, rfl⟩

private lemma tendsto_norm_comp_atTop_iff_preimage_isBounded {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] (Φ : E → F) :
    Filter.Tendsto (fun x ↦ ‖Φ x‖) (Filter.comap norm Filter.atTop) Filter.atTop ↔
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (Φ ⁻¹' B) := by
  refine ⟨fun ht B hB ↦ ?_, fun hbdd ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hB
    obtain ⟨S, hS, hsub⟩ := Filter.mem_comap.mp (ht (Filter.Ici_mem_atTop (M + 1)))
    obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hS
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩
    by_contra hlt
    have hge : M + 1 ≤ ‖Φ x‖ := hsub (hR ‖x‖ (le_of_not_ge hlt))
    linarith [hM (Φ x) hx]
  · rw [Filter.tendsto_atTop]
    intro M
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hbdd _ Metric.isBounded_closedBall)
    refine Filter.mem_comap.mpr ⟨Set.Ici (R + 1), Filter.Ici_mem_atTop (R + 1), fun x hx ↦ ?_⟩
    have hx_norm : R + 1 ≤ ‖x‖ := hx
    change M ≤ ‖Φ x‖
    by_contra hlt
    have hx_mem : x ∈ Φ ⁻¹' Metric.closedBall (0 : F) M := by
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_ge hlt
    linarith [hR x hx_mem]

/-- Hadamard's global inverse function theorem on `ℝⁿ`: a `C¹` map
`Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is a global `C¹` diffeomorphism if and
only if its Jacobian matrix `jacobianMat Φ x` is nonsingular at every `x` and `‖Φ x‖ → ∞` as
`‖x‖ → ∞`. -/
theorem hadamard_global_diffeomorph_iff {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ) :
    IsContDiffDiffeomorph ℝ 1 Φ ↔
      (∀ x, IsUnit (jacobianMat Φ x)) ∧
        Filter.Tendsto (fun x ↦ ‖Φ x‖) (Filter.comap norm Filter.atTop) Filter.atTop := by
  simp_rw [isUnit_jacobianMat_iff_isInvertible_fderiv,
    tendsto_norm_comp_atTop_iff_preimage_isBounded]
  refine ⟨fun hd ↦ ?_, fun ⟨hinv, hbdd⟩ ↦ ?_⟩
  · have hinv : ∀ x, (fderiv ℝ Φ x).IsInvertible := fun x ↦ hd.isInvertible_fderiv le_rfl x
    exact ⟨hinv, (isContDiffDiffeomorph_iff_preimage_isBounded_of_finiteDimensional
      (𝕜 := ℝ) le_rfl hΦ hinv).mp hd⟩
  · exact (isContDiffDiffeomorph_iff_preimage_isBounded_of_finiteDimensional
      (𝕜 := ℝ) le_rfl hΦ hinv).mpr hbdd

end GlobalDiffeomorph

/-! ### 2. Segment-Averaged Jacobians, Coercivity, and Global Invertibility -/

section SegmentAvgJac

/-- The segment-averaged Jacobian matrix `∫_0^1 (∂Φ/∂x)(x + t (y - x)) dt` of a map
`Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` between `x` and `y`. -/
def segmentAvgJac {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, jacobianMat Φ (x + t • (y - x)) i j

theorem segmentAvgJac_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    segmentAvgJac Φ x y =
      Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, jacobianMat Φ (x + t • (y - x)) i j := by
  rw [segmentAvgJac]

@[simp]
theorem segmentAvgJac_apply {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    segmentAvgJac Φ x y i j = ∫ t in (0 : ℝ)..1, jacobianMat Φ (x + t • (y - x)) i j := by
  rw [segmentAvgJac]; rfl

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    have hk : IntervalIntegrable (f k) MeasureTheory.volume a b := hf k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
      have hfun : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := funext fun t ↦ Finset.sum_apply t s f
      exact hfun ▸ IntervalIntegrable.sum s hs
    simp_rw [Finset.sum_insert hks]
    rw [intervalIntegral.integral_add hk hsum, ih hs]

private lemma partial_jacobianMat_apply_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {G : P × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiff ℝ 1 G) (p : P) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianMat (fun z ↦ G (p, z)) x i j =
      fderiv ℝ G (p, x) (0, EuclideanSpace.single j 1) i := by
  have hd : DifferentiableAt ℝ G (p, x) := (hG.differentiable one_ne_zero) (p, x)
  have hcomp : HasFDerivAt (fun z ↦ G (p, z))
      ((fderiv ℝ G (p, x)).comp (ContinuousLinearMap.inr ℝ P (EuclideanSpace ℝ (Fin n)))) x :=
    hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)
  rw [jacobianMat_apply_eq_fderiv, hcomp.fderiv]; rfl

private lemma continuous_segmentAvgJac_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {G : P × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : ContDiff ℝ 1 G) :
    Continuous (fun r : P × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      segmentAvgJac (fun z ↦ G (r.1, z)) r.2.1 r.2.2) := by
  refine continuous_matrix fun i j ↦ ?_
  have hfderiv_cont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hint_cont : Continuous
      (fun q : (P × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        jacobianMat (fun z ↦ G (q.1.1, z)) (q.1.2.1 + q.2 • (q.1.2.2 - q.1.2.1)) i j) := by
    have harg : Continuous (fun q : (P × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        (q.1.1, q.1.2.1 + q.2 • (q.1.2.2 - q.1.2.1))) := by fun_prop
    have heval : Continuous (fun L : P × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        L (0, EuclideanSpace.single j 1) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
          (0, EuclideanSpace.single j 1)).continuous
    simpa [Function.comp_def, partial_jacobianMat_apply_eq hG] using
      heval.comp (hfderiv_cont.comp harg)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hint_cont 0 1

/-- If `Φ` is of class `C¹`, then `x ↦ jacobianMat Φ x` is continuous. -/
theorem continuous_jacobianMat {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (jacobianMat Φ) := by
  refine continuous_matrix fun i j ↦ ?_
  have hfderiv : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have heval : Continuous (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      L (EuclideanSpace.single j 1) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single j 1)).continuous
  simpa [Function.comp_def, jacobianMat_apply_eq_fderiv] using heval.comp hfderiv

/-- If `Φ` is of class `C¹`, then `(x, y) ↦ segmentAvgJac Φ x y` is jointly continuous. -/
theorem continuous_segmentAvgJac {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      segmentAvgJac Φ p.1 p.2) := by
  have hG : ContDiff ℝ 1 (fun q : Unit × EuclideanSpace ℝ (Fin n) ↦ Φ q.2) :=
    hΦ.comp contDiff_snd
  have hunit : Continuous
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ((), p)) :=
    continuous_const.prodMk continuous_id
  exact (continuous_segmentAvgJac_param hG).comp hunit

private lemma continuous_fderiv_segment_coord {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    (x y v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Continuous (fun t : ℝ ↦ fderiv ℝ Φ (x + t • (y - x)) v i) := by
  have hfderiv : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have heval : Continuous
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L v i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).continuous
  have hseg : Continuous (fun t : ℝ ↦ x + t • (y - x)) := by fun_prop
  exact heval.comp (hfderiv.comp hseg)

private lemma continuous_inner_jacobianMat_segment {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    (x y w v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun t : ℝ ↦ ⟪w, (jacobianMat Φ (x + t • (y - x))).toEuclideanLin v⟫_ℝ) := by
  have hfderiv : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have heval : Continuous
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ ⟪w, L v⟫_ℝ) :=
    continuous_const.inner (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).continuous
  have hseg : Continuous (fun t : ℝ ↦ x + t • (y - x)) := by fun_prop
  simpa [Function.comp_def, toEuclideanLin_jacobianMat_apply] using heval.comp (hfderiv.comp hseg)

private lemma segmentAvgJac_toEuclideanLin_apply {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    (x y v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (segmentAvgJac Φ x y).toEuclideanLin v i =
      ∫ t in (0 : ℝ)..1, (jacobianMat Φ (x + t • (y - x))).toEuclideanLin v i := by
  have hcont_jac : Continuous (jacobianMat Φ) := continuous_jacobianMat hΦ
  have hlin (M : Matrix (Fin n) (Fin n) ℝ) :
      M.toEuclideanLin v i = ∑ j : Fin n, M i j * v j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hlin]
  simp_rw [segmentAvgJac_apply, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral_finset_sum]
  · congr 1
  · intro j _
    have hseg : Continuous (fun t : ℝ ↦ x + t • (y - x)) := by fun_prop
    exact (((hcont_jac.matrix_elem i j).comp hseg).mul continuous_const).intervalIntegrable 0 1

private lemma inner_segmentAvgJac_toEuclideanLin {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    (x y w v : EuclideanSpace ℝ (Fin n)) :
    ⟪w, (segmentAvgJac Φ x y).toEuclideanLin v⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪w, (jacobianMat Φ (x + t • (y - x))).toEuclideanLin v⟫_ℝ := by
  have hinner (u : EuclideanSpace ℝ (Fin n)) : ⟪w, u⟫_ℝ = ∑ i : Fin n, w i * u i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner]
  simp_rw [segmentAvgJac_toEuclideanLin_apply hΦ x y v, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral_finset_sum]
  · congr 1; ext t; rw [hinner]
  · intro i _
    have hvec : Continuous (fun t : ℝ ↦ (jacobianMat Φ (x + t • (y - x))).toEuclideanLin v i) := by
      simpa [toEuclideanLin_jacobianMat_apply] using continuous_fderiv_segment_coord hΦ x y v i
    exact (continuous_const.mul hvec).intervalIntegrable 0 1

/-- Mean-value integral identity: for any `C¹` map `Φ` on `ℝⁿ`, applying `segmentAvgJac Φ x y`
to `y - x` recovers `Φ y - Φ x`. -/
theorem toEuclideanLin_segmentAvgJac_sub {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (segmentAvgJac Φ x y).toEuclideanLin (y - x) = Φ y - Φ x := by
  ext i
  rw [segmentAvgJac_toEuclideanLin_apply hΦ x y (y - x) i]
  simp_rw [toEuclideanLin_jacobianMat_apply]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Φ (x + s • (y - x)) i)
        (fderiv ℝ Φ (x + t • (y - x)) (y - x) i) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hdiff : DifferentiableAt ℝ Φ (x + t • (y - x)) :=
      (hΦ.differentiable one_ne_zero) (x + t • (y - x))
    have hcoord : HasFDerivAt (fun z ↦ Φ z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Φ (x + t • (y - x))))
        (x + t • (y - x)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp _ hdiff.hasFDerivAt
    simpa [Function.comp_def] using hcoord.comp_hasDerivAt t hline
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_fderiv_segment_coord hΦ x y (y - x) i).intervalIntegrable 0 1)]
  simp

/-- Mean-value integral identity centered at the origin: `(segmentAvgJac Φ 0 y) y = Φ y - Φ 0`. -/
theorem toEuclideanLin_segmentAvgJac_zero {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (segmentAvgJac Φ 0 y).toEuclideanLin y = Φ y - Φ 0 := by
  simpa using toEuclideanLin_segmentAvgJac_sub hΦ 0 y

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma matrix_le_iff_forall_inner {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right (hB.sub hA)]
  refine ⟨fun h x ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h x.ofLp
    rw [← inner_toEuclideanLin_eq_dotProduct (B - A) x, map_sub, LinearMap.sub_apply,
      inner_sub_right] at hv
    linarith
  · let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hx : x.ofLp = v := rfl
    rw [← hx, ← inner_toEuclideanLin_eq_dotProduct (B - A) x, map_sub, LinearMap.sub_apply,
      inner_sub_right]
    linarith [h x]

/-- Averaging `jacobianMat Φ` along the segment `[x, y]` preserves any constant symmetric Loewner
lower bound `R ≤ symmPart (jacobianMat Φ z)`. -/
theorem le_symmPart_segmentAvgJac {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian)
    (hjac : ∀ z, R ≤ symmPart (jacobianMat Φ z)) (x y : EuclideanSpace ℝ (Fin n)) :
    R ≤ symmPart (segmentAvgJac Φ x y) := by
  rw [matrix_le_iff_forall_inner hR (isHermitian_symmPart _)]
  intro ξ
  rw [inner_symmPart_toEuclideanLin, inner_segmentAvgJac_toEuclideanLin hΦ x y ξ ξ]
  have hconst : ⟪ξ, R.toEuclideanLin ξ⟫_ℝ = ∫ _ in (0 : ℝ)..1, ⟪ξ, R.toEuclideanLin ξ⟫_ℝ := by
    simp
  rw [hconst]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    ((continuous_inner_jacobianMat_segment hΦ x y ξ ξ).intervalIntegrable 0 1) fun t _ ↦ ?_
  rw [← inner_symmPart_toEuclideanLin (jacobianMat Φ (x + t • (y - x))) ξ]
  exact (matrix_le_iff_forall_inner hR (isHermitian_symmPart _)).mp
    (hjac (x + t • (y - x))) ξ

/-- Averaging `jacobianMat Φ` along the segment `[x, y]` preserves any uniform operator norm upper
bound `matOpNorm (jacobianMat Φ z) ≤ L`. -/
theorem matOpNorm_segmentAvgJac_le {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    {L : ℝ} (hjac : ∀ z, matOpNorm (jacobianMat Φ z) ≤ L)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matOpNorm (segmentAvgJac Φ x y) ≤ L := by
  have hL0 : 0 ≤ L := (matOpNorm_nonneg _).trans (hjac 0)
  rw [matOpNorm_le_iff _ hL0]
  intro v
  set w := (segmentAvgJac Φ x y).toEuclideanLin v
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hsq : ‖w‖ ^ 2 ≤ L * ‖w‖ * ‖v‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_segmentAvgJac_toEuclideanLin hΦ x y w v]
      have hconst : L * ‖w‖ * ‖v‖ = ∫ _ in (0 : ℝ)..1, L * ‖w‖ * ‖v‖ := by simp
      rw [hconst]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_inner_jacobianMat_segment hΦ x y w v).intervalIntegrable 0 1)
        intervalIntegrable_const fun t _ ↦ ?_
      calc ⟪w, (jacobianMat Φ (x + t • (y - x))).toEuclideanLin v⟫_ℝ
          ≤ |⟪w, (jacobianMat Φ (x + t • (y - x))).toEuclideanLin v⟫_ℝ| := le_abs_self _
        _ ≤ matOpNorm (jacobianMat Φ (x + t • (y - x))) * ‖w‖ * ‖v‖ :=
            abs_inner_toEuclideanLin_le_matOpNorm _ w v
        _ ≤ L * ‖w‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hjac _) (norm_nonneg w)) (norm_nonneg v)
    nlinarith

/-- Signed inner-product coercivity inequality: if `Φ` is `C¹` on `ℝⁿ` (`n ≥ 1`), `R` is positive
definite, and `R ≤ symmPart (jacobianMat Φ x)` everywhere, then
`minEig hR.isHermitian * ‖y‖ ^ 2 ≤ ⟪y, Φ y - Φ 0⟫_ℝ` for all `y`. -/
theorem minEig_mul_norm_sq_le_inner_sub_of_le_symmPart_jacobianMat {n : ℕ} [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hjac : ∀ x, R ≤ symmPart (jacobianMat Φ x)) (y : EuclideanSpace ℝ (Fin n)) :
    minEig hR.isHermitian * ‖y‖ ^ 2 ≤ ⟪y, Φ y - Φ 0⟫_ℝ := by
  have hle := (matrix_le_iff_forall_inner hR.isHermitian (isHermitian_symmPart _)).mp
    (le_symmPart_segmentAvgJac hΦ hR.isHermitian hjac 0 y) y
  rw [inner_symmPart_toEuclideanLin, toEuclideanLin_segmentAvgJac_zero hΦ y] at hle
  exact (minEig_mul_norm_sq_le_inner hR.isHermitian y).trans hle

/-- Quadratic inner-product coercivity inequality: if `Φ` is `C¹` on `ℝⁿ` (`n ≥ 1`), `R` is
positive definite, and `R ≤ symmPart (jacobianMat Φ x)` everywhere, then
`minEig hR.isHermitian * ‖y‖ ^ 2 ≤ |⟪y, Φ y - Φ 0⟫_ℝ|` for all `y`. -/
theorem minEig_mul_norm_sq_le_abs_inner_sub {n : ℕ} [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hjac : ∀ x, R ≤ symmPart (jacobianMat Φ x)) (y : EuclideanSpace ℝ (Fin n)) :
    minEig hR.isHermitian * ‖y‖ ^ 2 ≤ |⟪y, Φ y - Φ 0⟫_ℝ| :=
  (minEig_mul_norm_sq_le_inner_sub_of_le_symmPart_jacobianMat hΦ hR hjac y).trans (le_abs_self _)

/-- Linear norm coercivity inequality: if `Φ` is `C¹` on `ℝⁿ` (`n ≥ 1`), `R` is positive definite,
and `R ≤ symmPart (jacobianMat Φ x)` everywhere, then
`minEig hR.isHermitian * ‖y‖ ≤ ‖Φ y - Φ 0‖` for all `y`. -/
theorem minEig_mul_norm_le_norm_sub {n : ℕ} [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hjac : ∀ x, R ≤ symmPart (jacobianMat Φ x)) (y : EuclideanSpace ℝ (Fin n)) :
    minEig hR.isHermitian * ‖y‖ ≤ ‖Φ y - Φ 0‖ := by
  by_cases hy : ‖y‖ = 0
  · rw [hy, mul_zero]; exact norm_nonneg _
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have h1 := minEig_mul_norm_sq_le_abs_inner_sub hΦ hR hjac y
    have h2 := abs_real_inner_le_norm y (Φ y - Φ 0)
    nlinarith

/-- Any real square matrix whose symmetric part is positive definite is nonsingular (`IsUnit`). -/
theorem isUnit_of_posDef_symmPart {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : (symmPart P).PosDef) : IsUnit P := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : P = LinearMap.toMatrixAlgEquiv b P.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (LinearMap.toMatrix_toLin b b P).symm
  rw [hmat, isUnit_map_iff (LinearMap.toMatrixAlgEquiv b), Module.End.isUnit_iff]
  have hinj : Function.Injective P.toEuclideanLin :=
    (injective_iff_map_eq_zero P.toEuclideanLin).mpr fun x hx ↦ by
      by_contra hx0
      have hv0 : x.ofLp ≠ 0 := fun h ↦ hx0 (WithLp.ofLp_injective 2 h)
      have hpos : 0 < star x.ofLp ⬝ᵥ (symmPart P *ᵥ x.ofLp) := hP.dotProduct_mulVec_pos hv0
      rw [← inner_toEuclideanLin_eq_dotProduct (symmPart P) x, inner_symmPart_toEuclideanLin,
        hx, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Global diffeomorphism criterion for maps with uniformly positive-definite symmetrized Jacobian:
if `Φ` is of class `C¹` on `ℝⁿ`, `R` is positive definite, and
`R ≤ symmPart (jacobianMat Φ x)` for all `x`, then `Φ` is a global `C¹` diffeomorphism. -/
theorem isContDiffDiffeomorph_of_posDef_le_symmPart_jacobianMat {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hjac : ∀ x, R ≤ symmPart (jacobianMat Φ x)) :
    IsContDiffDiffeomorph ℝ 1 Φ := by
  rw [hadamard_global_diffeomorph_iff hΦ]
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hpsd : (symmPart (jacobianMat Φ x) - R).PosSemidef := Matrix.le_iff.mp (hjac x)
    have heq : R + (symmPart (jacobianMat Φ x) - R) = symmPart (jacobianMat Φ x) :=
      add_sub_cancel _ _
    exact isUnit_of_posDef_symmPart (heq ▸ hR.add_posSemidef hpsd)
  · rcases eq_or_ne n 0 with rfl | hn
    · have hbot : Filter.comap (norm : EuclideanSpace ℝ (Fin 0) → ℝ) Filter.atTop = ⊥ := by
        rw [← Filter.empty_mem_iff_bot]
        refine Filter.mem_comap.mpr ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun x hx ↦ ?_⟩
        have hx1 : (1 : ℝ) ≤ ‖x‖ := hx
        rw [Subsingleton.elim x 0, norm_zero] at hx1
        exact absurd hx1 (by norm_num)
      rw [hbot]; exact Filter.tendsto_bot
    · have : NeZero n := ⟨hn⟩
      have hlam : 0 < minEig hR.isHermitian := minEig_pos_of_posDef hR
      rw [Filter.tendsto_atTop]
      intro M
      refine Filter.mem_comap.mpr
        ⟨Set.Ici ((M + ‖Φ 0‖) / minEig hR.isHermitian),
          Filter.Ici_mem_atTop _, fun y hy ↦ ?_⟩
      change M ≤ ‖Φ y‖
      have hy_div : (M + ‖Φ 0‖) / minEig hR.isHermitian ≤ ‖y‖ := hy
      have hy_mul : M + ‖Φ 0‖ ≤ minEig hR.isHermitian * ‖y‖ := by
        have := (div_le_iff₀ hlam).mp hy_div
        linarith
      linarith [minEig_mul_norm_le_norm_sub hΦ hR hjac y, norm_sub_le (Φ y) (Φ 0)]

/-- Any `C¹` map on `ℝⁿ` whose symmetrized Jacobian is bounded below by a constant positive
definite matrix is bijective. -/
theorem bijective_of_posDef_le_symmPart_jacobianMat {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hjac : ∀ x, R ≤ symmPart (jacobianMat Φ x)) :
    Function.Bijective Φ :=
  (isContDiffDiffeomorph_of_posDef_le_symmPart_jacobianMat hΦ hR hjac).bijective

/-- Any `C¹` map on `ℝⁿ` whose symmetrized Jacobian is bounded below by a constant positive
definite matrix is surjective. -/
theorem surjective_of_posDef_le_symmPart_jacobianMat {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ : ContDiff ℝ 1 Φ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hjac : ∀ x, R ≤ symmPart (jacobianMat Φ x)) :
    Function.Surjective Φ :=
  (isContDiffDiffeomorph_of_posDef_le_symmPart_jacobianMat hΦ hR hjac).surjective

end SegmentAvgJac

/-! ### 3. Unique Equilibrium Control Inputs $u^*$ -/

section EquilibriumInputsPID

private lemma posDef_smul_one {n : ℕ} {b_min : ℝ} (hb : 0 < b_min) :
    (b_min • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hb

variable {n : ℕ} {L₁ L₂ b_min : ℝ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)}

/-- For any second-order plant `f ∈ funcSpacePID n L₁ L₂ b_min` with `0 < b_min` and any fixed
state `(x₁, x₂)`, the control map `u ↦ f (x₁, x₂, u)` is a global `C¹` diffeomorphism on `ℝⁿ`. -/
theorem isContDiffDiffeomorph_inputMap_of_mem_funcSpacePID (hb : 0 < b_min)
    (hf : f ∈ funcSpacePID n L₁ L₂ b_min) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    IsContDiffDiffeomorph ℝ 1 (fun u ↦ f (x₁, x₂, u)) := by
  obtain ⟨hC, _, _, hu⟩ := mem_funcSpacePID_iff.mp hf
  refine isContDiffDiffeomorph_of_posDef_le_symmPart_jacobianMat (by fun_prop)
    (posDef_smul_one hb) fun u ↦ ?_
  rw [← partialJacU_def]; exact hu x₁ x₂ u

/-- For any `f ∈ funcSpacePID n L₁ L₂ b_min` with `0 < b_min` and any setpoint `y_star`, there
exists a unique equilibrium control input `u_star` solving `f (y_star, 0, u_star) = 0`. -/
theorem existsUnique_eq_zero_of_mem_funcSpacePID (hb : 0 < b_min)
    (hf : f ∈ funcSpacePID n L₁ L₂ b_min) (y_star : EuclideanSpace ℝ (Fin n)) :
    ∃! u_star : EuclideanSpace ℝ (Fin n), f (y_star, 0, u_star) = 0 :=
  (isContDiffDiffeomorph_inputMap_of_mem_funcSpacePID hb hf y_star 0).bijective.existsUnique 0

/-- The unique steady-state control input `u*` satisfying `f (y_star, 0, u*) = 0` for a
second-order uncertain plant `f ∈ funcSpacePID n L₁ L₂ b_min` with `0 < b_min`. -/
def equilibriumInputPID (hb : 0 < b_min) (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (existsUnique_eq_zero_of_mem_funcSpacePID hb hf y_star).choose

theorem equilibriumInputPID_def (hb : 0 < b_min) (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star : EuclideanSpace ℝ (Fin n)) :
    equilibriumInputPID hb hf y_star =
      (existsUnique_eq_zero_of_mem_funcSpacePID hb hf y_star).choose := by
  rw [equilibriumInputPID]

/-- Defining equation `f (y_star, 0, equilibriumInputPID hb hf y_star) = 0`. -/
theorem equilibriumInputPID_spec (hb : 0 < b_min) (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star : EuclideanSpace ℝ (Fin n)) :
    f (y_star, 0, equilibriumInputPID hb hf y_star) = 0 :=
  (existsUnique_eq_zero_of_mem_funcSpacePID hb hf y_star).choose_spec.1

/-- Characterization of `equilibriumInputPID` by the steady-state equation `f (y_star, 0, u) = 0`.
-/
@[simp]
theorem equilibriumInputPID_eq_iff (hb : 0 < b_min) (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    {y_star u : EuclideanSpace ℝ (Fin n)} :
    equilibriumInputPID hb hf y_star = u ↔ f (y_star, 0, u) = 0 :=
  ⟨fun h ↦ h ▸ equilibriumInputPID_spec hb hf y_star,
    fun h ↦ ((existsUnique_eq_zero_of_mem_funcSpacePID hb hf y_star).choose_spec.2 u h).symm⟩

/-- Uniqueness characterization of `equilibriumInputPID`: any `u` solving `f (y_star, 0, u) = 0`
equals `equilibriumInputPID hb hf y_star`. -/
theorem eq_equilibriumInputPID_of_eq_zero (hb : 0 < b_min) (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    {y_star u : EuclideanSpace ℝ (Fin n)} (hu : f (y_star, 0, u) = 0) :
    u = equilibriumInputPID hb hf y_star :=
  (existsUnique_eq_zero_of_mem_funcSpacePID hb hf y_star).choose_spec.2 u hu

/-- For a plant `f ∈ funcSpacePD n L₁ L₂ b_min y_star` where `y_star` is an uncontrolled
equilibrium, the unique equilibrium control input vanishes (`u* = 0`). -/
@[simp]
theorem equilibriumInputPID_eq_zero_of_mem_funcSpacePD (hb : 0 < b_min)
    {y_star : EuclideanSpace ℝ (Fin n)} (hf : f ∈ funcSpacePD n L₁ L₂ b_min y_star) :
    equilibriumInputPID hb (mem_funcSpacePD_iff.mp hf).1 y_star = 0 :=
  (eq_equilibriumInputPID_of_eq_zero hb (mem_funcSpacePD_iff.mp hf).1
    (mem_funcSpacePD_iff.mp hf).2).symm

end EquilibriumInputsPID

section EquilibriumInputsPI

variable {n : ℕ} {L b_min : ℝ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- For any first-order plant `f ∈ funcSpacePI n L b_min` with `0 < b_min` and any fixed state `x`,
the control map `u ↦ f (x, u)` is a global `C¹` diffeomorphism on `ℝⁿ`. -/
theorem isContDiffDiffeomorph_inputMap_of_mem_funcSpacePI (hb : 0 < b_min)
    (hf : f ∈ funcSpacePI n L b_min) (x : EuclideanSpace ℝ (Fin n)) :
    IsContDiffDiffeomorph ℝ 1 (fun u ↦ f (x, u)) := by
  obtain ⟨hC, _, hu⟩ := mem_funcSpacePI_iff.mp hf
  refine isContDiffDiffeomorph_of_posDef_le_symmPart_jacobianMat (by fun_prop)
    (posDef_smul_one hb) fun u ↦ ?_
  rw [← partialJacInput_def]; exact hu x u

/-- For any `f ∈ funcSpacePI n L b_min` with `0 < b_min` and any setpoint `y_star`, there exists a
unique equilibrium control input `u_star` solving `f (y_star, u_star) = 0`. -/
theorem existsUnique_eq_zero_of_mem_funcSpacePI (hb : 0 < b_min)
    (hf : f ∈ funcSpacePI n L b_min) (y_star : EuclideanSpace ℝ (Fin n)) :
    ∃! u_star : EuclideanSpace ℝ (Fin n), f (y_star, u_star) = 0 :=
  (isContDiffDiffeomorph_inputMap_of_mem_funcSpacePI hb hf y_star).bijective.existsUnique 0

/-- The unique steady-state control input `u*` satisfying `f (y_star, u*) = 0` for a first-order
uncertain plant `f ∈ funcSpacePI n L b_min` with `0 < b_min`. -/
def equilibriumInputPI (hb : 0 < b_min) (hf : f ∈ funcSpacePI n L b_min)
    (y_star : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (existsUnique_eq_zero_of_mem_funcSpacePI hb hf y_star).choose

theorem equilibriumInputPI_def (hb : 0 < b_min) (hf : f ∈ funcSpacePI n L b_min)
    (y_star : EuclideanSpace ℝ (Fin n)) :
    equilibriumInputPI hb hf y_star =
      (existsUnique_eq_zero_of_mem_funcSpacePI hb hf y_star).choose := by
  rw [equilibriumInputPI]

/-- Defining equation `f (y_star, equilibriumInputPI hb hf y_star) = 0`. -/
theorem equilibriumInputPI_spec (hb : 0 < b_min) (hf : f ∈ funcSpacePI n L b_min)
    (y_star : EuclideanSpace ℝ (Fin n)) :
    f (y_star, equilibriumInputPI hb hf y_star) = 0 :=
  (existsUnique_eq_zero_of_mem_funcSpacePI hb hf y_star).choose_spec.1

/-- Characterization of `equilibriumInputPI` by the steady-state equation `f (y_star, u) = 0`. -/
@[simp]
theorem equilibriumInputPI_eq_iff (hb : 0 < b_min) (hf : f ∈ funcSpacePI n L b_min)
    {y_star u : EuclideanSpace ℝ (Fin n)} :
    equilibriumInputPI hb hf y_star = u ↔ f (y_star, u) = 0 :=
  ⟨fun h ↦ h ▸ equilibriumInputPI_spec hb hf y_star,
    fun h ↦ ((existsUnique_eq_zero_of_mem_funcSpacePI hb hf y_star).choose_spec.2 u h).symm⟩

/-- Uniqueness characterization of `equilibriumInputPI`: any `u` solving `f (y_star, u) = 0`
equals `equilibriumInputPI hb hf y_star`. -/
theorem eq_equilibriumInputPI_of_eq_zero (hb : 0 < b_min) (hf : f ∈ funcSpacePI n L b_min)
    {y_star u : EuclideanSpace ℝ (Fin n)} (hu : f (y_star, u) = 0) :
    u = equilibriumInputPI hb hf y_star :=
  (existsUnique_eq_zero_of_mem_funcSpacePI hb hf y_star).choose_spec.2 u hu

end EquilibriumInputsPI

/-! ### 4. Shifted Error Plants and Mean-Value Matrix Decompositions -/

section ShiftedPlantHelpers

private lemma isHermitian_smul_one {n : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]

private lemma jacobianMat_neg_comp_sub {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (c x : EuclideanSpace ℝ (Fin n)) (hφ : DifferentiableAt ℝ φ (c - x)) :
    jacobianMat (fun z ↦ -φ (c - z)) x = jacobianMat φ (c - x) := by
  have hcomp := (hφ.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub c)).fun_neg
  change HasFDerivAt (fun z ↦ -φ (c - z)) _ x at hcomp
  ext i j; simp [jacobianMat_apply_eq_fderiv, hcomp.fderiv]

private lemma jacobianMat_neg_comp_add {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (c x : EuclideanSpace ℝ (Fin n)) (hφ : DifferentiableAt ℝ φ (x + c)) :
    jacobianMat (fun z ↦ -φ (z + c)) x = -jacobianMat φ (x + c) := by
  have hcomp := (hφ.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const c)).fun_neg
  change HasFDerivAt (fun z ↦ -φ (z + c)) _ x at hcomp
  ext i j; simp [jacobianMat_apply_eq_fderiv, hcomp.fderiv]

private lemma jacobianMat_comp_add {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (c x : EuclideanSpace ℝ (Fin n)) (hφ : DifferentiableAt ℝ φ (x + c)) :
    jacobianMat (fun z ↦ φ (z + c)) x = jacobianMat φ (x + c) := by
  have hcomp := hφ.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const c)
  change HasFDerivAt (fun z ↦ φ (z + c)) _ x at hcomp
  ext i j; simp [jacobianMat_apply_eq_fderiv, hcomp.fderiv]

private lemma segmentAvgJac_neg {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    -segmentAvgJac Φ x y = segmentAvgJac (fun z ↦ -Φ z) x y := by
  ext i j
  simp only [Matrix.neg_apply, segmentAvgJac_apply, ← intervalIntegral.integral_neg]
  congr 1; ext t; simp [jacobianMat_apply_eq_fderiv, fderiv_fun_neg]

end ShiftedPlantHelpers

section ShiftedPlant2nd

/-- Shifted second-order regulation-error plant `g(z₁, z₂, w) = -f(y_star - z₁, -z₂, w + u_star)`
associated with setpoint `y_star` and steady-state input `u_star`. -/
def shiftedPlant2nd {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (y_star u_star : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -f (y_star - p.1, -p.2.1, p.2.2 + u_star)

/-- Segment-averaged state-position matrix `a(z₁) = ∫_0^1 (∂g/∂z₁)(τ z₁, 0, 0) dτ` of the shifted
second-order plant `g = shiftedPlant2nd f y_star u_star`. -/
def plant2ndMatA {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (y_star u_star z₁ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  segmentAvgJac (fun x₁ ↦ shiftedPlant2nd f y_star u_star (x₁, 0, 0)) 0 z₁

/-- Segment-averaged state-velocity matrix `b(z₁, z₂) = ∫_0^1 (∂g/∂z₂)(z₁, τ z₂, 0) dτ` of the
shifted second-order plant `g = shiftedPlant2nd f y_star u_star`. -/
def plant2ndMatB {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (y_star u_star z₁ z₂ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  segmentAvgJac (fun x₂ ↦ shiftedPlant2nd f y_star u_star (z₁, x₂, 0)) 0 z₂

/-- Segment-averaged control-gain matrix `θ(z₁, z₂, w) = -∫_0^1 (∂g/∂u)(z₁, z₂, τ w) dτ` of the
shifted second-order plant `g = shiftedPlant2nd f y_star u_star`. -/
def plant2ndMatTheta {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  -segmentAvgJac (fun u ↦ shiftedPlant2nd f y_star u_star (z₁, z₂, u)) 0 w

section Defs2nd

variable {n : ℕ}
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n))

theorem shiftedPlant2nd_def (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant2nd f y_star u_star = fun p ↦ -f (y_star - p.1, -p.2.1, p.2.2 + u_star) := by
  ext p i; rw [shiftedPlant2nd]

@[simp]
theorem shiftedPlant2nd_apply (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant2nd f y_star u_star (z₁, z₂, w) = -f (y_star - z₁, -z₂, w + u_star) := by
  rw [shiftedPlant2nd]

theorem plant2ndMatA_def (y_star u_star z₁ : EuclideanSpace ℝ (Fin n)) :
    plant2ndMatA f y_star u_star z₁ =
      segmentAvgJac (fun x₁ ↦ shiftedPlant2nd f y_star u_star (x₁, 0, 0)) 0 z₁ := by
  rw [plant2ndMatA]

theorem plant2ndMatB_def (y_star u_star z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    plant2ndMatB f y_star u_star z₁ z₂ =
      segmentAvgJac (fun x₂ ↦ shiftedPlant2nd f y_star u_star (z₁, x₂, 0)) 0 z₂ := by
  rw [plant2ndMatB]

theorem plant2ndMatTheta_def (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    plant2ndMatTheta f y_star u_star z₁ z₂ w =
      -segmentAvgJac (fun u ↦ shiftedPlant2nd f y_star u_star (z₁, z₂, u)) 0 w := by
  rw [plant2ndMatTheta]

end Defs2nd

section Smooth2nd

variable {n : ℕ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)}

/-- If `f (y_star, 0, u_star) = 0`, then the origin `(0, 0, 0)` is an equilibrium of
`shiftedPlant2nd f y_star u_star`. -/
theorem shiftedPlant2nd_zero {y_star u_star : EuclideanSpace ℝ (Fin n)}
    (h0 : f (y_star, 0, u_star) = 0) :
    shiftedPlant2nd f y_star u_star (0, 0, 0) = 0 := by
  simp [h0]

/-- If `f` is of class `C¹`, then `shiftedPlant2nd f y_star u_star` is of class `C¹`. -/
theorem contDiff_shiftedPlant2nd (hf : ContDiff ℝ 1 f)
    (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (shiftedPlant2nd f y_star u_star) := by
  rw [shiftedPlant2nd_def]; fun_prop

/-- Exact identity relating `partialJacX₁` of `shiftedPlant2nd f y_star u_star` to `partialJacX₁ f`.
-/
theorem partialJacX₁_shiftedPlant2nd (hf : ContDiff ℝ 1 f)
    (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    partialJacX₁ (shiftedPlant2nd f y_star u_star) z₁ z₂ w =
      partialJacX₁ f (y_star - z₁) (-z₂) (w + u_star) := by
  rw [partialJacX₁_def, partialJacX₁_def]
  have hdiff : DifferentiableAt ℝ (fun z ↦ f (z, -z₂, w + u_star)) (y_star - z₁) :=
    ((hf.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
      one_ne_zero) (y_star - z₁)
  exact jacobianMat_neg_comp_sub y_star z₁ hdiff

/-- Exact identity relating `partialJacX₂` of `shiftedPlant2nd f y_star u_star` to `partialJacX₂ f`.
-/
theorem partialJacX₂_shiftedPlant2nd (hf : ContDiff ℝ 1 f)
    (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    partialJacX₂ (shiftedPlant2nd f y_star u_star) z₁ z₂ w =
      partialJacX₂ f (y_star - z₁) (-z₂) (w + u_star) := by
  rw [partialJacX₂_def, partialJacX₂_def]
  have hdiff : DifferentiableAt ℝ (fun z ↦ f (y_star - z₁, z, w + u_star)) (-z₂) :=
    ((hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      one_ne_zero) (-z₂)
  simpa [zero_sub] using jacobianMat_neg_comp_sub 0 z₂ (by simpa [zero_sub] using hdiff)

/-- Exact identity relating `partialJacU` of `shiftedPlant2nd f y_star u_star` to
`-partialJacU f`. -/
theorem partialJacU_shiftedPlant2nd (hf : ContDiff ℝ 1 f)
    (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    partialJacU (shiftedPlant2nd f y_star u_star) z₁ z₂ w =
      -partialJacU f (y_star - z₁) (-z₂) (w + u_star) := by
  rw [partialJacU_def, partialJacU_def]
  have hdiff : DifferentiableAt ℝ (fun z ↦ f (y_star - z₁, -z₂, z)) (w + u_star) :=
    ((hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      one_ne_zero) (w + u_star)
  exact jacobianMat_neg_comp_add u_star w hdiff

/-- Continuity of `z₁ ↦ plant2ndMatA f y_star u_star z₁` for `C¹` second-order plants. -/
theorem continuous_plant2ndMatA (hf : ContDiff ℝ 1 f) (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    Continuous (plant2ndMatA f y_star u_star) := by
  have hg : ContDiff ℝ 1 (fun x₁ ↦ shiftedPlant2nd f y_star u_star (x₁, 0, 0)) :=
    (contDiff_shiftedPlant2nd hf y_star u_star).comp
      (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  exact (continuous_segmentAvgJac hg).comp (continuous_const.prodMk continuous_id)

/-- Joint continuity of `(z₁, z₂) ↦ plant2ndMatB f y_star u_star z₁ z₂` for `C¹` second-order
plants. -/
theorem continuous_plant2ndMatB (hf : ContDiff ℝ 1 f) (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      plant2ndMatB f y_star u_star p.1 p.2) := by
  have hG : ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        shiftedPlant2nd f y_star u_star (q.1, q.2, 0)) :=
    (contDiff_shiftedPlant2nd hf y_star u_star).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  exact (continuous_segmentAvgJac_param hG).comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

/-- Joint continuity of `(z₁, z₂, w) ↦ plant2ndMatTheta f y_star u_star z₁ z₂ w` for `C¹`
second-order plants. -/
theorem continuous_plant2ndMatTheta (hf : ContDiff ℝ 1 f)
    (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        plant2ndMatTheta f y_star u_star p.1 p.2.1 p.2.2) := by
  have hG : ContDiff ℝ 1
      (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
        shiftedPlant2nd f y_star u_star (q.1.1, q.1.2, q.2)) :=
    (contDiff_shiftedPlant2nd hf y_star u_star).comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  exact ((continuous_segmentAvgJac_param hG).comp
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd)))).neg

/-- Control-channel mean-value identity `g(z₁, z₂, w) = g(z₁, z₂, 0) - θ(z₁, z₂, w) w` for any
`C¹` second-order plant. -/
theorem shiftedPlant2nd_eq_sub_plant2ndMatTheta (hf : ContDiff ℝ 1 f)
    (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant2nd f y_star u_star (z₁, z₂, w) =
      shiftedPlant2nd f y_star u_star (z₁, z₂, 0) -
        (plant2ndMatTheta f y_star u_star z₁ z₂ w).toEuclideanLin w := by
  have hg : ContDiff ℝ 1 (fun u ↦ shiftedPlant2nd f y_star u_star (z₁, z₂, u)) :=
    (contDiff_shiftedPlant2nd hf y_star u_star).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  rw [plant2ndMatTheta_def, map_neg, LinearMap.neg_apply, sub_neg_eq_add,
    toEuclideanLin_segmentAvgJac_zero hg w, add_sub_cancel]

/-- Zero-input state mean-value decomposition `g(z₁, z₂, 0) = a(z₁) z₁ + b(z₁, z₂) z₂` when
`f` is `C¹` and `f (y_star, 0, u_star) = 0`. -/
theorem shiftedPlant2nd_zero_input_eq (hf : ContDiff ℝ 1 f)
    {y_star u_star : EuclideanSpace ℝ (Fin n)} (h0 : f (y_star, 0, u_star) = 0)
    (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant2nd f y_star u_star (z₁, z₂, 0) =
      (plant2ndMatA f y_star u_star z₁).toEuclideanLin z₁ +
        (plant2ndMatB f y_star u_star z₁ z₂).toEuclideanLin z₂ := by
  have hg₁ : ContDiff ℝ 1 (fun x₁ ↦ shiftedPlant2nd f y_star u_star (x₁, 0, 0)) :=
    (contDiff_shiftedPlant2nd hf y_star u_star).comp
      (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hg₂ : ContDiff ℝ 1 (fun x₂ ↦ shiftedPlant2nd f y_star u_star (z₁, x₂, 0)) :=
    (contDiff_shiftedPlant2nd hf y_star u_star).comp
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  rw [plant2ndMatA_def, plant2ndMatB_def, toEuclideanLin_segmentAvgJac_zero hg₁ z₁,
    toEuclideanLin_segmentAvgJac_zero hg₂ z₂, shiftedPlant2nd_zero h0, sub_zero, add_sub_cancel]

/-- Full mean-value decomposition
`g(z₁, z₂, w) = a(z₁) z₁ + b(z₁, z₂) z₂ - θ(z₁, z₂, w) w` for `shiftedPlant2nd` when `f` is `C¹`
and `f (y_star, 0, u_star) = 0`. -/
theorem shiftedPlant2nd_eq_decomposition (hf : ContDiff ℝ 1 f)
    {y_star u_star : EuclideanSpace ℝ (Fin n)} (h0 : f (y_star, 0, u_star) = 0)
    (z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant2nd f y_star u_star (z₁, z₂, w) =
      (plant2ndMatA f y_star u_star z₁).toEuclideanLin z₁ +
        (plant2ndMatB f y_star u_star z₁ z₂).toEuclideanLin z₂ -
        (plant2ndMatTheta f y_star u_star z₁ z₂ w).toEuclideanLin w := by
  rw [shiftedPlant2nd_eq_sub_plant2ndMatTheta hf, shiftedPlant2nd_zero_input_eq hf h0]

end Smooth2nd

section Bounds2nd

variable {n : ℕ} {L₁ L₂ b_min : ℝ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)}

/-- At `u_star = equilibriumInputPID hb hf y_star`, `shiftedPlant2nd` vanishes at `(0, 0, 0)`. -/
theorem shiftedPlant2nd_equilibriumInputPID_zero (hb : 0 < b_min)
    (hf : f ∈ funcSpacePID n L₁ L₂ b_min) (y_star : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant2nd f y_star (equilibriumInputPID hb hf y_star) (0, 0, 0) = 0 :=
  shiftedPlant2nd_zero (equilibriumInputPID_spec hb hf y_star)

/-- First state partial Jacobian bound `‖∂g/∂z₁‖ ≤ L₁` for `shiftedPlant2nd` when
`f ∈ funcSpacePID n L₁ L₂ b_min`. -/
theorem matOpNorm_partialJacX₁_shiftedPlant2nd_le (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    matOpNorm (partialJacX₁ (shiftedPlant2nd f y_star u_star) z₁ z₂ w) ≤ L₁ := by
  obtain ⟨hC, h1, _, _⟩ := mem_funcSpacePID_iff.mp hf
  rw [partialJacX₁_shiftedPlant2nd hC]; exact h1 _ _ _

/-- Second state partial Jacobian bound `‖∂g/∂z₂‖ ≤ L₂` for `shiftedPlant2nd` when
`f ∈ funcSpacePID n L₁ L₂ b_min`. -/
theorem matOpNorm_partialJacX₂_shiftedPlant2nd_le (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    matOpNorm (partialJacX₂ (shiftedPlant2nd f y_star u_star) z₁ z₂ w) ≤ L₂ := by
  obtain ⟨hC, _, h2, _⟩ := mem_funcSpacePID_iff.mp hf
  rw [partialJacX₂_shiftedPlant2nd hC]; exact h2 _ _ _

/-- Input partial Jacobian Loewner upper bound `Sym[∂g/∂w] ≤ -b_min • I_n` for `shiftedPlant2nd`
when `f ∈ funcSpacePID n L₁ L₂ b_min`. -/
theorem symmPart_partialJacU_shiftedPlant2nd_le (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    symmPart (partialJacU (shiftedPlant2nd f y_star u_star) z₁ z₂ w) ≤
      (-b_min) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨hC, _, _, hu⟩ := mem_funcSpacePID_iff.mp hf
  rw [partialJacU_shiftedPlant2nd hC, symmPart_neg, neg_smul, Matrix.le_iff, sub_neg_eq_add,
    add_comm, ← sub_eq_add_neg, ← Matrix.le_iff]
  exact hu _ _ _

/-- Uniform operator norm bound `matOpNorm (plant2ndMatA f y_star u_star z₁) ≤ L₁` when
`f ∈ funcSpacePID n L₁ L₂ b_min`. -/
theorem matOpNorm_plant2ndMatA_le (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star u_star z₁ : EuclideanSpace ℝ (Fin n)) :
    matOpNorm (plant2ndMatA f y_star u_star z₁) ≤ L₁ := by
  have hg : ContDiff ℝ 1 (fun x₁ ↦ shiftedPlant2nd f y_star u_star (x₁, 0, 0)) :=
    (contDiff_shiftedPlant2nd (mem_funcSpacePID_iff.mp hf).1 y_star u_star).comp
      (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  refine matOpNorm_segmentAvgJac_le hg (fun x₁ ↦ ?_) 0 z₁
  rw [← partialJacX₁_def]; exact matOpNorm_partialJacX₁_shiftedPlant2nd_le hf y_star u_star x₁ 0 0

/-- Uniform operator norm bound `matOpNorm (plant2ndMatB f y_star u_star z₁ z₂) ≤ L₂` when
`f ∈ funcSpacePID n L₁ L₂ b_min`. -/
theorem matOpNorm_plant2ndMatB_le (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star u_star z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    matOpNorm (plant2ndMatB f y_star u_star z₁ z₂) ≤ L₂ := by
  have hg : ContDiff ℝ 1 (fun x₂ ↦ shiftedPlant2nd f y_star u_star (z₁, x₂, 0)) :=
    (contDiff_shiftedPlant2nd (mem_funcSpacePID_iff.mp hf).1 y_star u_star).comp
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  refine matOpNorm_segmentAvgJac_le hg (fun x₂ ↦ ?_) 0 z₂
  rw [← partialJacX₂_def]; exact matOpNorm_partialJacX₂_shiftedPlant2nd_le hf y_star u_star z₁ x₂ 0

/-- Uniform symmetric Loewner lower bound
`b_min • I_n ≤ symmPart (plant2ndMatTheta f y_star u_star z₁ z₂ w)` when
`f ∈ funcSpacePID n L₁ L₂ b_min`. -/
theorem le_symmPart_plant2ndMatTheta (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    (y_star u_star z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      symmPart (plant2ndMatTheta f y_star u_star z₁ z₂ w) := by
  obtain ⟨hC, _, _, hu⟩ := mem_funcSpacePID_iff.mp hf
  rw [plant2ndMatTheta_def, segmentAvgJac_neg]
  have hneg : (fun u ↦ -shiftedPlant2nd f y_star u_star (z₁, z₂, u)) =
      fun u ↦ f (y_star - z₁, -z₂, u + u_star) := by ext u i; simp
  rw [hneg]
  have hΦ : ContDiff ℝ 1 (fun u ↦ f (y_star - z₁, -z₂, u + u_star)) :=
    hC.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.add contDiff_const)))
  refine le_symmPart_segmentAvgJac hΦ (isHermitian_smul_one b_min) (fun u ↦ ?_) 0 w
  have hdiff : DifferentiableAt ℝ (fun z ↦ f (y_star - z₁, -z₂, z)) (u + u_star) :=
    ((hC.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      one_ne_zero) (u + u_star)
  rw [jacobianMat_comp_add u_star u hdiff, ← partialJacU_def]
  exact hu _ _ _

/-- Combined decomposition and uniform matrix bounds for `shiftedPlant2nd` when
`f ∈ funcSpacePID n L₁ L₂ b_min` and `f (y_star, 0, u_star) = 0`. -/
theorem shiftedPlant2nd_decomposition_and_bounds (hf : f ∈ funcSpacePID n L₁ L₂ b_min)
    {y_star u_star : EuclideanSpace ℝ (Fin n)} (h0 : f (y_star, 0, u_star) = 0)
    (z₁ z₂ w : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant2nd f y_star u_star (z₁, z₂, w) =
        (plant2ndMatA f y_star u_star z₁).toEuclideanLin z₁ +
          (plant2ndMatB f y_star u_star z₁ z₂).toEuclideanLin z₂ -
          (plant2ndMatTheta f y_star u_star z₁ z₂ w).toEuclideanLin w ∧
      matOpNorm (plant2ndMatA f y_star u_star z₁) ≤ L₁ ∧
      matOpNorm (plant2ndMatB f y_star u_star z₁ z₂) ≤ L₂ ∧
      b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        symmPart (plant2ndMatTheta f y_star u_star z₁ z₂ w) :=
  ⟨shiftedPlant2nd_eq_decomposition (mem_funcSpacePID_iff.mp hf).1 h0 z₁ z₂ w,
    matOpNorm_plant2ndMatA_le hf y_star u_star z₁,
    matOpNorm_plant2ndMatB_le hf y_star u_star z₁ z₂,
    le_symmPart_plant2ndMatTheta hf y_star u_star z₁ z₂ w⟩

end Bounds2nd

end ShiftedPlant2nd

section ShiftedPlant1st

/-- Shifted first-order regulation-error plant `g(z₁, w) = -f(y_star - z₁, w + u_star)` associated
with setpoint `y_star` and steady-state input `u_star`. -/
def shiftedPlant1st {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y_star u_star : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -f (y_star - p.1, p.2 + u_star)

/-- Segment-averaged state matrix `a(z₁) = ∫_0^1 (∂g/∂z₁)(τ z₁, 0) dτ` of the shifted first-order
plant `g = shiftedPlant1st f y_star u_star`. -/
def plant1stMatA {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y_star u_star z₁ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  segmentAvgJac (fun x ↦ shiftedPlant1st f y_star u_star (x, 0)) 0 z₁

/-- Segment-averaged control-gain matrix `θ(z₁, w) = -∫_0^1 (∂g/∂u)(z₁, τ w) dτ` of the shifted
first-order plant `g = shiftedPlant1st f y_star u_star`. -/
def plant1stMatTheta {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y_star u_star z₁ w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  -segmentAvgJac (fun u ↦ shiftedPlant1st f y_star u_star (z₁, u)) 0 w

section Defs1st

variable {n : ℕ}
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

theorem shiftedPlant1st_def (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant1st f y_star u_star = fun p ↦ -f (y_star - p.1, p.2 + u_star) := by
  ext p i; rw [shiftedPlant1st]

@[simp]
theorem shiftedPlant1st_apply (y_star u_star z₁ w : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant1st f y_star u_star (z₁, w) = -f (y_star - z₁, w + u_star) := by
  rw [shiftedPlant1st]

theorem plant1stMatA_def (y_star u_star z₁ : EuclideanSpace ℝ (Fin n)) :
    plant1stMatA f y_star u_star z₁ =
      segmentAvgJac (fun x ↦ shiftedPlant1st f y_star u_star (x, 0)) 0 z₁ := by
  rw [plant1stMatA]

theorem plant1stMatTheta_def (y_star u_star z₁ w : EuclideanSpace ℝ (Fin n)) :
    plant1stMatTheta f y_star u_star z₁ w =
      -segmentAvgJac (fun u ↦ shiftedPlant1st f y_star u_star (z₁, u)) 0 w := by
  rw [plant1stMatTheta]

end Defs1st

section Smooth1st

variable {n : ℕ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- If `f (y_star, u_star) = 0`, then the origin `(0, 0)` is an equilibrium of
`shiftedPlant1st f y_star u_star`. -/
theorem shiftedPlant1st_zero {y_star u_star : EuclideanSpace ℝ (Fin n)}
    (h0 : f (y_star, u_star) = 0) :
    shiftedPlant1st f y_star u_star (0, 0) = 0 := by
  simp [h0]

/-- If `f` is of class `C¹`, then `shiftedPlant1st f y_star u_star` is of class `C¹`. -/
theorem contDiff_shiftedPlant1st (hf : ContDiff ℝ 1 f)
    (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (shiftedPlant1st f y_star u_star) := by
  rw [shiftedPlant1st_def]; fun_prop

/-- Exact identity relating `partialJacState` of `shiftedPlant1st f y_star u_star` to
`partialJacState f`. -/
theorem partialJacState_shiftedPlant1st (hf : ContDiff ℝ 1 f)
    (y_star u_star z₁ w : EuclideanSpace ℝ (Fin n)) :
    partialJacState (shiftedPlant1st f y_star u_star) z₁ w =
      partialJacState f (y_star - z₁) (w + u_star) := by
  rw [partialJacState_def, partialJacState_def]
  have hdiff : DifferentiableAt ℝ (fun z ↦ f (z, w + u_star)) (y_star - z₁) :=
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero) (y_star - z₁)
  exact jacobianMat_neg_comp_sub y_star z₁ hdiff

/-- Exact identity relating `partialJacInput` of `shiftedPlant1st f y_star u_star` to
`-partialJacInput f`. -/
theorem partialJacInput_shiftedPlant1st (hf : ContDiff ℝ 1 f)
    (y_star u_star z₁ w : EuclideanSpace ℝ (Fin n)) :
    partialJacInput (shiftedPlant1st f y_star u_star) z₁ w =
      -partialJacInput f (y_star - z₁) (w + u_star) := by
  rw [partialJacInput_def, partialJacInput_def]
  have hdiff : DifferentiableAt ℝ (fun z ↦ f (y_star - z₁, z)) (w + u_star) :=
    ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) (w + u_star)
  exact jacobianMat_neg_comp_add u_star w hdiff

/-- Continuity of `z₁ ↦ plant1stMatA f y_star u_star z₁` for `C¹` first-order plants. -/
theorem continuous_plant1stMatA (hf : ContDiff ℝ 1 f) (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    Continuous (plant1stMatA f y_star u_star) := by
  have hg : ContDiff ℝ 1 (fun x ↦ shiftedPlant1st f y_star u_star (x, 0)) :=
    (contDiff_shiftedPlant1st hf y_star u_star).comp (contDiff_id.prodMk contDiff_const)
  exact (continuous_segmentAvgJac hg).comp (continuous_const.prodMk continuous_id)

/-- Joint continuity of `(z₁, w) ↦ plant1stMatTheta f y_star u_star z₁ w` for `C¹` first-order
plants. -/
theorem continuous_plant1stMatTheta (hf : ContDiff ℝ 1 f)
    (y_star u_star : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      plant1stMatTheta f y_star u_star p.1 p.2) := by
  have hG : ContDiff ℝ 1 (shiftedPlant1st f y_star u_star) :=
    contDiff_shiftedPlant1st hf y_star u_star
  exact ((continuous_segmentAvgJac_param hG).comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).neg

/-- Control-channel mean-value identity `g(z₁, w) = g(z₁, 0) - θ(z₁, w) w` for any `C¹`
first-order plant. -/
theorem shiftedPlant1st_eq_sub_plant1stMatTheta (hf : ContDiff ℝ 1 f)
    (y_star u_star z₁ w : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant1st f y_star u_star (z₁, w) =
      shiftedPlant1st f y_star u_star (z₁, 0) -
        (plant1stMatTheta f y_star u_star z₁ w).toEuclideanLin w := by
  have hg : ContDiff ℝ 1 (fun u ↦ shiftedPlant1st f y_star u_star (z₁, u)) :=
    (contDiff_shiftedPlant1st hf y_star u_star).comp (contDiff_const.prodMk contDiff_id)
  rw [plant1stMatTheta_def, map_neg, LinearMap.neg_apply, sub_neg_eq_add,
    toEuclideanLin_segmentAvgJac_zero hg w, add_sub_cancel]

/-- Full mean-value decomposition `g(z₁, w) = a(z₁) z₁ - θ(z₁, w) w` for `shiftedPlant1st` when `f`
is `C¹` and `f (y_star, u_star) = 0`. -/
theorem shiftedPlant1st_eq_decomposition (hf : ContDiff ℝ 1 f)
    {y_star u_star : EuclideanSpace ℝ (Fin n)} (h0 : f (y_star, u_star) = 0)
    (z₁ w : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant1st f y_star u_star (z₁, w) =
      (plant1stMatA f y_star u_star z₁).toEuclideanLin z₁ -
        (plant1stMatTheta f y_star u_star z₁ w).toEuclideanLin w := by
  have hg₁ : ContDiff ℝ 1 (fun x ↦ shiftedPlant1st f y_star u_star (x, 0)) :=
    (contDiff_shiftedPlant1st hf y_star u_star).comp (contDiff_id.prodMk contDiff_const)
  rw [shiftedPlant1st_eq_sub_plant1stMatTheta hf, plant1stMatA_def,
    toEuclideanLin_segmentAvgJac_zero hg₁ z₁, shiftedPlant1st_zero h0, sub_zero]

end Smooth1st

section Bounds1st

variable {n : ℕ} {L b_min : ℝ}
  {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- At `u_star = equilibriumInputPI hb hf y_star`, `shiftedPlant1st` vanishes at `(0, 0)`. -/
theorem shiftedPlant1st_equilibriumInputPI_zero (hb : 0 < b_min)
    (hf : f ∈ funcSpacePI n L b_min) (y_star : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant1st f y_star (equilibriumInputPI hb hf y_star) (0, 0) = 0 :=
  shiftedPlant1st_zero (equilibriumInputPI_spec hb hf y_star)

/-- State partial Jacobian bound `‖∂g/∂z₁‖ ≤ L` for `shiftedPlant1st` when
`f ∈ funcSpacePI n L b_min`. -/
theorem matOpNorm_partialJacState_shiftedPlant1st_le (hf : f ∈ funcSpacePI n L b_min)
    (y_star u_star z₁ w : EuclideanSpace ℝ (Fin n)) :
    matOpNorm (partialJacState (shiftedPlant1st f y_star u_star) z₁ w) ≤ L := by
  obtain ⟨hC, h1, _⟩ := mem_funcSpacePI_iff.mp hf
  rw [partialJacState_shiftedPlant1st hC]; exact h1 _ _

/-- Input partial Jacobian Loewner upper bound `Sym[∂g/∂w] ≤ -b_min • I_n` for `shiftedPlant1st`
when `f ∈ funcSpacePI n L b_min`. -/
theorem symmPart_partialJacInput_shiftedPlant1st_le (hf : f ∈ funcSpacePI n L b_min)
    (y_star u_star z₁ w : EuclideanSpace ℝ (Fin n)) :
    symmPart (partialJacInput (shiftedPlant1st f y_star u_star) z₁ w) ≤
      (-b_min) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨hC, _, hu⟩ := mem_funcSpacePI_iff.mp hf
  rw [partialJacInput_shiftedPlant1st hC, symmPart_neg, neg_smul, Matrix.le_iff, sub_neg_eq_add,
    add_comm, ← sub_eq_add_neg, ← Matrix.le_iff]
  exact hu _ _

/-- Uniform operator norm bound `matOpNorm (plant1stMatA f y_star u_star z₁) ≤ L` when
`f ∈ funcSpacePI n L b_min`. -/
theorem matOpNorm_plant1stMatA_le (hf : f ∈ funcSpacePI n L b_min)
    (y_star u_star z₁ : EuclideanSpace ℝ (Fin n)) :
    matOpNorm (plant1stMatA f y_star u_star z₁) ≤ L := by
  have hg : ContDiff ℝ 1 (fun x ↦ shiftedPlant1st f y_star u_star (x, 0)) :=
    (contDiff_shiftedPlant1st (mem_funcSpacePI_iff.mp hf).1 y_star u_star).comp
      (contDiff_id.prodMk contDiff_const)
  refine matOpNorm_segmentAvgJac_le hg (fun x ↦ ?_) 0 z₁
  rw [← partialJacState_def]
  exact matOpNorm_partialJacState_shiftedPlant1st_le hf y_star u_star x 0

/-- Uniform symmetric Loewner lower bound
`b_min • I_n ≤ symmPart (plant1stMatTheta f y_star u_star z₁ w)` when
`f ∈ funcSpacePI n L b_min`. -/
theorem le_symmPart_plant1stMatTheta (hf : f ∈ funcSpacePI n L b_min)
    (y_star u_star z₁ w : EuclideanSpace ℝ (Fin n)) :
    b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      symmPart (plant1stMatTheta f y_star u_star z₁ w) := by
  obtain ⟨hC, _, hu⟩ := mem_funcSpacePI_iff.mp hf
  rw [plant1stMatTheta_def, segmentAvgJac_neg]
  have hneg : (fun u ↦ -shiftedPlant1st f y_star u_star (z₁, u)) =
      fun u ↦ f (y_star - z₁, u + u_star) := by ext u i; simp
  rw [hneg]
  have hΦ : ContDiff ℝ 1 (fun u ↦ f (y_star - z₁, u + u_star)) :=
    hC.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const))
  refine le_symmPart_segmentAvgJac hΦ (isHermitian_smul_one b_min) (fun u ↦ ?_) 0 w
  have hdiff : DifferentiableAt ℝ (fun z ↦ f (y_star - z₁, z)) (u + u_star) :=
    ((hC.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) (u + u_star)
  rw [jacobianMat_comp_add u_star u hdiff, ← partialJacInput_def]
  exact hu _ _

/-- Combined decomposition and uniform matrix bounds for `shiftedPlant1st` when
`f ∈ funcSpacePI n L b_min` and `f (y_star, u_star) = 0`. -/
theorem shiftedPlant1st_decomposition_and_bounds (hf : f ∈ funcSpacePI n L b_min)
    {y_star u_star : EuclideanSpace ℝ (Fin n)} (h0 : f (y_star, u_star) = 0)
    (z₁ w : EuclideanSpace ℝ (Fin n)) :
    shiftedPlant1st f y_star u_star (z₁, w) =
        (plant1stMatA f y_star u_star z₁).toEuclideanLin z₁ -
          (plant1stMatTheta f y_star u_star z₁ w).toEuclideanLin w ∧
      matOpNorm (plant1stMatA f y_star u_star z₁) ≤ L ∧
      b_min • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        symmPart (plant1stMatTheta f y_star u_star z₁ w) :=
  ⟨shiftedPlant1st_eq_decomposition (mem_funcSpacePI_iff.mp hf).1 h0 z₁ w,
    matOpNorm_plant1stMatA_le hf y_star u_star z₁,
    le_symmPart_plant1stMatTheta hf y_star u_star z₁ w⟩

end Bounds1st

end ShiftedPlant1st

end Papers.arxiv_2010_06864

end

end
