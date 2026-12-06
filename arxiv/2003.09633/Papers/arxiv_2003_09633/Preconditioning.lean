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

public import Papers.arxiv_2003_09633.Congruence
public import Papers.arxiv_2003_09633.WeakForm

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Transformed Variational Formulation and Parameter-Robust Preconditioning

This module formalizes the continuous change-of-variables variational formulation of the
multi-compartmental Darcy (MPT) equations, its decoupled diagonal preconditioner
`\tilde{\mathcal{B}}`, parameter-independent spectral equivalence, Lax--Milgram well-posedness,
the strong-to-weak Green's identity link, and the explicit two-network specialization:

1. **Transformed Sobolev formulation (`p = T \tilde{p}`)**: `mptTransformMap`,
   `mptTransformEquiv`, `mptTransformedDiffusionForm`, `mptTransformedExchangeForm`,
   `mptTransformedForm`, the transposed forcing `mptTransformedForcing` (`T^T g`), and
   `IsMPTTransformedWeakSolution` with equivalence to `IsMPTWeakSolution` for invertible `T`.
2. **Decoupled diagonal form `\tilde{\mathcal{B}}` and parameter-robust bounds**: `mptDiagForm`,
   `mptDiagFormL`, `mptDiagNormSq`, `mptDiagNorm`, Cauchy--Schwarz and triangle inequalities,
   exact decoupling identities `mptTransformedForm_eq_mptDiagForm` and
   `isMPTTransformedWeakSolution_iff_decoupled`, Green's identity link
   `mptDiagForm_eq_sum_setIntegral_neg_laplacian_add`, parameter-independent unit coercivity and
   continuity constants `1`, Lax--Milgram solvability, and `exists_transformed_decoupled_system`.
3. **Explicit two-network transformed formulation**: `mptTransformedForm_twoNetT`,
   `isMPTTransformedWeakSolution_twoNetT_iff_decoupled`, and slab-domain existence and uniqueness
   under `twoNetT`.

## Main declarations

* `Papers.arxiv_2003_09633.mptTransformMap`, `mptTransformEquiv`,
  `mptTransformedDiffusionForm`, `mptTransformedExchangeForm`, `mptTransformedForm`,
  `mptTransformedForcing`, `IsMPTTransformedWeakSolution`.
* `Papers.arxiv_2003_09633.mptDiagForm`, `mptDiagFormL`, `mptDiagNormSq`, `mptDiagNorm`,
  `mptTransformedForm_eq_mptDiagForm`, `isMPTTransformedWeakSolution_iff_decoupled`,
  `exists_transformed_decoupled_system`.
* `Papers.arxiv_2003_09633.mptDiagForm_eq_sum_setIntegral_neg_laplacian_add`.
* `Papers.arxiv_2003_09633.mptTransformedForm_twoNetT`,
  `isMPTTransformedWeakSolution_twoNetT_iff_decoupled`,
  `existsUnique_isMPTTransformedWeakSolution_twoNetT_of_subset_slab`.

## Source correspondence

* `MPT-preconditioning.tex`, Section 3 (Eqs. (11)--(17) and Example 2).

## Formalization notes

None (the diffusion-block sign discrepancy after Eq. (3) is documented in `WeakForm.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2003_09633

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient InnerProductSpace Laplacian Matrix MatrixOrder
open scoped RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

/-! ### 1. Linear Transformation `p = T \tilde{p}` and Transformed Weak Formulation -/

section TransformedWeakForm

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {J : ℕ}

/-- Continuous linear change-of-variables operator `p \mapsto T p` on `(H^1_0(\Omega))^J`, defined
componentwise by `(T p)_j = \sum_l T_{j l} p_l`. -/
def mptTransformMap (T : Matrix (Fin J) (Fin J) ℝ) :
    H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J where
  toFun p := WithLp.toLp 2 fun j : Fin J ↦ ∑ l : Fin J, T j l • p l
  map_add' p q := PiLp.ext fun j ↦ by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r p := PiLp.ext fun j ↦ by simp [Finset.smul_sum, smul_comm r]
  cont := by
    let row (j : Fin J) : H10Vec mu Omega J →L[ℝ] W1p0 mu Omega 2 :=
      ∑ l : Fin J, T j l • PiLp.proj (p := 2) (β := fun _ : Fin J ↦ W1p0 mu Omega 2) l
    let rows : H10Vec mu Omega J →L[ℝ] (Fin J → W1p0 mu Omega 2) := ContinuousLinearMap.pi row
    have hrows : (fun p : H10Vec mu Omega J ↦ fun j : Fin J ↦ ∑ l : Fin J, T j l • p l) =
        ⇑rows := by
      ext p j
      simp [rows, row]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ W1p0 mu Omega 2)).comp ?_
    rw [hrows]
    exact rows.continuous

/-- Unfolding identity for `mptTransformMap`. -/
theorem mptTransformMap_def (T : Matrix (Fin J) (Fin J) ℝ) (p : H10Vec mu Omega J) :
    mptTransformMap T p = WithLp.toLp 2 fun j : Fin J ↦ ∑ l : Fin J, T j l • p l := by
  unfold mptTransformMap; rfl

/-- Componentwise evaluation rule for `mptTransformMap`. -/
@[simp, grind =]
theorem mptTransformMap_apply (T : Matrix (Fin J) (Fin J) ℝ) (p : H10Vec mu Omega J)
    (j : Fin J) :
    mptTransformMap T p j = ∑ l : Fin J, T j l • p l := by
  unfold mptTransformMap; rfl

/-- `mptTransformMap 1` is the identity operator on `H10Vec`. -/
@[simp]
theorem mptTransformMap_one :
    mptTransformMap (mu := mu) (Omega := Omega) (1 : Matrix (Fin J) (Fin J) ℝ) =
      ContinuousLinearMap.id ℝ (H10Vec mu Omega J) := by
  refine ContinuousLinearMap.ext fun p ↦ PiLp.ext fun j ↦ ?_
  simp [mptTransformMap_apply, Matrix.one_apply]

/-- Composition compatibility `mptTransformMap (T₁ * T₂) = mptTransformMap T₁ ∘ mptTransformMap T₂`.
-/
theorem mptTransformMap_mul (T₁ T₂ : Matrix (Fin J) (Fin J) ℝ) :
    mptTransformMap (mu := mu) (Omega := Omega) (T₁ * T₂) =
      (mptTransformMap T₁).comp (mptTransformMap T₂) := by
  refine ContinuousLinearMap.ext fun p ↦ PiLp.ext fun j ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, mptTransformMap_apply, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_smul]

private lemma mptTransformMap_mul_apply (T₁ T₂ : Matrix (Fin J) (Fin J) ℝ)
    (p : H10Vec mu Omega J) :
    mptTransformMap T₁ (mptTransformMap T₂ p) = mptTransformMap (T₁ * T₂) p := by
  rw [mptTransformMap_mul, ContinuousLinearMap.comp_apply]

/-- `L^2(\Omega)` value of the `j`-th component of `mptTransformMap T p`. -/
theorem value_mptTransformMap_apply (T : Matrix (Fin J) (Fin J) ℝ) (p : H10Vec mu Omega J)
    (j : Fin J) :
    W1p.value ((mptTransformMap T p j : W1p0 mu Omega 2) : W1p mu Omega 2) =
      ∑ l : Fin J, T j l • W1p.value (p l : W1p mu Omega 2) := by
  rw [mptTransformMap_apply, ← W1p0.valueL_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, W1p0.valueL_apply]

/-- `L^2(\Omega)` gradient of the `j`-th component of `mptTransformMap T p`. -/
theorem gradient_mptTransformMap_apply (T : Matrix (Fin J) (Fin J) ℝ) (p : H10Vec mu Omega J)
    (j : Fin J) :
    W1p.gradient ((mptTransformMap T p j : W1p0 mu Omega 2) : W1p mu Omega 2) =
      ∑ l : Fin J, T j l • W1p.gradient (p l : W1p mu Omega 2) := by
  rw [mptTransformMap_apply, ← W1p.gradientL_apply]
  let sub : W1p0 mu Omega 2 →ₗ[ℝ] W1p mu Omega 2 :=
    (w1p0Submodule mu Omega 2).toSubmodule.subtype
  have hsub : ((∑ l : Fin J, T j l • p l : W1p0 mu Omega 2) : W1p mu Omega 2) =
      ∑ l : Fin J, T j l • (p l : W1p mu Omega 2) := by
    change sub (∑ l, T j l • p l) = ∑ l, T j l • sub (p l)
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ map_smul sub _ _
  rw [hsub, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, W1p.gradientL_apply]

/-- Invertible change-of-variables continuous linear equivalence on `(H^1_0(\Omega))^J` induced by
an invertible matrix `T`. -/
def mptTransformEquiv {T : Matrix (Fin J) (Fin J) ℝ} (hT : IsUnit T) :
    H10Vec mu Omega J ≃L[ℝ] H10Vec mu Omega J where
  toFun := mptTransformMap T
  map_add' := (mptTransformMap T).map_add
  map_smul' := (mptTransformMap T).map_smul
  invFun := mptTransformMap T⁻¹
  left_inv p := by
    have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
    rw [mptTransformMap_mul_apply, Matrix.nonsing_inv_mul T hdet, mptTransformMap_one,
      ContinuousLinearMap.id_apply]
  right_inv p := by
    have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
    rw [mptTransformMap_mul_apply, Matrix.mul_nonsing_inv T hdet, mptTransformMap_one,
      ContinuousLinearMap.id_apply]
  continuous_toFun := (mptTransformMap T).continuous
  continuous_invFun := (mptTransformMap T⁻¹).continuous

@[simp, grind =]
theorem mptTransformEquiv_apply {T : Matrix (Fin J) (Fin J) ℝ} (hT : IsUnit T)
    (p : H10Vec mu Omega J) :
    mptTransformEquiv hT p = mptTransformMap T p := by
  unfold mptTransformEquiv; rfl

@[simp, grind =]
theorem mptTransformEquiv_symm_apply {T : Matrix (Fin J) (Fin J) ℝ} (hT : IsUnit T)
    (p : H10Vec mu Omega J) :
    (mptTransformEquiv hT).symm p = mptTransformMap T⁻¹ p := by
  unfold mptTransformEquiv; rfl

/-- Transformed compartment diffusion bilinear form
`\tilde{k}(\tilde{p}, \tilde{q}) = k(T \tilde{p}, T \tilde{q})`. -/
def mptTransformedDiffusionForm (K : Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ)
    (ptilde qtilde : H10Vec mu Omega J) : ℝ :=
  mptDiffusionForm K (mptTransformMap T ptilde) (mptTransformMap T qtilde)

/-- Unfolding identity for `mptTransformedDiffusionForm`. -/
theorem mptTransformedDiffusionForm_def (K : Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedDiffusionForm K T ptilde qtilde =
      mptDiffusionForm K (mptTransformMap T ptilde) (mptTransformMap T qtilde) := by
  unfold mptTransformedDiffusionForm; rfl

@[simp, grind =]
theorem mptTransformedDiffusionForm_apply (K : Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedDiffusionForm K T ptilde qtilde =
      mptDiffusionForm K (mptTransformMap T ptilde) (mptTransformMap T qtilde) := by
  unfold mptTransformedDiffusionForm; rfl

/-- Bundled continuous bilinear form for `mptTransformedDiffusionForm`. -/
def mptTransformedDiffusionFormL (K : Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ) :
    H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ :=
  (mptDiffusionFormL (mu := mu) (Omega := Omega) K).bilinearComp
    (mptTransformMap T) (mptTransformMap T)

/-- Unfolding identity for `mptTransformedDiffusionFormL`. -/
theorem mptTransformedDiffusionFormL_def (K : Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ) :
    mptTransformedDiffusionFormL (mu := mu) (Omega := Omega) K T =
      (mptDiffusionFormL (mu := mu) (Omega := Omega) K).bilinearComp
        (mptTransformMap T) (mptTransformMap T) := by
  unfold mptTransformedDiffusionFormL; rfl

@[simp, grind =]
theorem mptTransformedDiffusionFormL_apply (K : Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedDiffusionFormL K T ptilde qtilde =
      mptTransformedDiffusionForm K T ptilde qtilde := by
  simp [mptTransformedDiffusionFormL_def, mptTransformedDiffusionForm_apply]

/-- Transformed inter-compartment exchange bilinear form
`\tilde{e}(\tilde{p}, \tilde{q}) = e(T \tilde{p}, T \tilde{q})`. -/
def mptTransformedExchangeForm (xi : Fin J → Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ)
    (ptilde qtilde : H10Vec mu Omega J) : ℝ :=
  mptExchangeForm xi (mptTransformMap T ptilde) (mptTransformMap T qtilde)

/-- Unfolding identity for `mptTransformedExchangeForm`. -/
theorem mptTransformedExchangeForm_def (xi : Fin J → Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedExchangeForm xi T ptilde qtilde =
      mptExchangeForm xi (mptTransformMap T ptilde) (mptTransformMap T qtilde) := by
  unfold mptTransformedExchangeForm; rfl

@[simp, grind =]
theorem mptTransformedExchangeForm_apply (xi : Fin J → Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedExchangeForm xi T ptilde qtilde =
      mptExchangeForm xi (mptTransformMap T ptilde) (mptTransformMap T qtilde) := by
  unfold mptTransformedExchangeForm; rfl

/-- Bundled continuous bilinear form for `mptTransformedExchangeForm`. -/
def mptTransformedExchangeFormL (xi : Fin J → Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ) :
    H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ :=
  (mptExchangeFormL (mu := mu) (Omega := Omega) xi).bilinearComp
    (mptTransformMap T) (mptTransformMap T)

/-- Unfolding identity for `mptTransformedExchangeFormL`. -/
theorem mptTransformedExchangeFormL_def (xi : Fin J → Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ) :
    mptTransformedExchangeFormL (mu := mu) (Omega := Omega) xi T =
      (mptExchangeFormL (mu := mu) (Omega := Omega) xi).bilinearComp
        (mptTransformMap T) (mptTransformMap T) := by
  unfold mptTransformedExchangeFormL; rfl

@[simp, grind =]
theorem mptTransformedExchangeFormL_apply (xi : Fin J → Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedExchangeFormL xi T ptilde qtilde =
      mptTransformedExchangeForm xi T ptilde qtilde := by
  simp [mptTransformedExchangeFormL_def, mptTransformedExchangeForm_apply]

/-- Coupled transformed multi-compartment Darcy bilinear form
`\tilde{a}(\tilde{p}, \tilde{q}) = a(T \tilde{p}, T \tilde{q})`. -/
def mptTransformedForm (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) (ptilde qtilde : H10Vec mu Omega J) : ℝ :=
  mptForm K xi (mptTransformMap T ptilde) (mptTransformMap T qtilde)

/-- Unfolding identity for `mptTransformedForm`. -/
theorem mptTransformedForm_def (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedForm K xi T ptilde qtilde =
      mptForm K xi (mptTransformMap T ptilde) (mptTransformMap T qtilde) := by
  unfold mptTransformedForm; rfl

@[simp, grind =]
theorem mptTransformedForm_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedForm K xi T ptilde qtilde =
      mptForm K xi (mptTransformMap T ptilde) (mptTransformMap T qtilde) := by
  unfold mptTransformedForm; rfl

/-- Bundled continuous bilinear form for `mptTransformedForm`. -/
def mptTransformedFormL (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) :
    H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ :=
  (mptFormL (mu := mu) (Omega := Omega) K xi).bilinearComp
    (mptTransformMap T) (mptTransformMap T)

/-- Unfolding identity for `mptTransformedFormL`. -/
theorem mptTransformedFormL_def (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) :
    mptTransformedFormL (mu := mu) (Omega := Omega) K xi T =
      (mptFormL (mu := mu) (Omega := Omega) K xi).bilinearComp
        (mptTransformMap T) (mptTransformMap T) := by
  unfold mptTransformedFormL; rfl

@[simp, grind =]
theorem mptTransformedFormL_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedFormL K xi T ptilde qtilde = mptTransformedForm K xi T ptilde qtilde := by
  simp [mptTransformedFormL_def, mptTransformedForm_apply]

/-- Symmetry of the coupled MPT bilinear form `mptForm` whenever `\xi` is symmetric. -/
theorem mptForm_comm (K : Fin J → ℝ) {xi : Fin J → Fin J → ℝ}
    (hxi_symm : ∀ j i, xi j i = xi i j) (p q : H10Vec mu Omega J) :
    mptForm K xi p q = mptForm K xi q p := by
  rw [mptForm_apply, mptForm_apply, mptDiffusionForm_comm]
  congr 1
  have hsplit : ∀ u v : H10Vec mu Omega J,
      mptExchangeForm xi u v =
        (∑ j : Fin J, ∑ i : Fin J,
          xi j i * ⟪W1p.value (u j : W1p mu Omega 2), W1p.value (v j : W1p mu Omega 2)⟫_ℝ) -
        ∑ j : Fin J, ∑ i : Fin J,
          xi j i * ⟪W1p.value (u i : W1p mu Omega 2), W1p.value (v j : W1p mu Omega 2)⟫_ℝ :=
    fun u v ↦ by
      simp only [mptExchangeForm_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
  rw [hsplit p q, hsplit q p]
  have h1 : (∑ j : Fin J, ∑ i : Fin J,
      xi j i * ⟪W1p.value (p j : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ) =
      ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ⟪W1p.value (q j : W1p mu Omega 2), W1p.value (p j : W1p mu Omega 2)⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
  have h2 : (∑ j : Fin J, ∑ i : Fin J,
      xi j i * ⟪W1p.value (p i : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ) =
      ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ⟪W1p.value (q i : W1p mu Omega 2), W1p.value (p j : W1p mu Omega 2)⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hxi_symm i j, real_inner_comm]
  rw [h1, h2]

/-- Symmetry of `mptTransformedForm` whenever `\xi` is symmetric. -/
theorem mptTransformedForm_comm (K : Fin J → ℝ) {xi : Fin J → Fin J → ℝ}
    (hxi_symm : ∀ j i, xi j i = xi i j) (T : Matrix (Fin J) (Fin J) ℝ)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedForm K xi T ptilde qtilde = mptTransformedForm K xi T qtilde ptilde :=
  mptForm_comm K hxi_symm (mptTransformMap T ptilde) (mptTransformMap T qtilde)

/-- Transformed right-hand-side forcing functional `\tilde{q} \mapsto \langle g, T \tilde{q}
\rangle`. -/
def mptTransformedForcing (T : Matrix (Fin J) (Fin J) ℝ)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) : StrongDual ℝ (H10Vec mu Omega J) :=
  (mptForcing g).comp (mptTransformMap T)

/-- Unfolding identity for `mptTransformedForcing`. -/
theorem mptTransformedForcing_def (T : Matrix (Fin J) (Fin J) ℝ)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) :
    mptTransformedForcing T g = (mptForcing g).comp (mptTransformMap T) := by
  unfold mptTransformedForcing; rfl

@[simp, grind =]
theorem mptTransformedForcing_apply (T : Matrix (Fin J) (Fin J) ℝ)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) (qtilde : H10Vec mu Omega J) :
    mptTransformedForcing T g qtilde = mptForcing g (mptTransformMap T qtilde) := by
  unfold mptTransformedForcing; rfl

/-- Transpose-forcing identity `\langle g, T \tilde{q} \rangle = \langle T^T g, \tilde{q}
\rangle`. -/
theorem mptTransformedForcing_eq_mptForcing_transpose (T : Matrix (Fin J) (Fin J) ℝ)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) (qtilde : H10Vec mu Omega J) :
    mptTransformedForcing T g qtilde =
      mptForcing (fun m ↦ ∑ j : Fin J, Tᵀ m j • g j) qtilde := by
  rw [mptTransformedForcing_apply, mptForcing_apply, mptForcing_apply]
  have heq : (∑ j : Fin J, ⟪g j, W1p.value ((mptTransformMap T qtilde j : W1p0 mu Omega 2) :
      W1p mu Omega 2)⟫_ℝ) =
      ∑ j : Fin J, ⟪g j, ∑ m : Fin J, T j m • W1p.value (qtilde m : W1p mu Omega 2)⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [value_mptTransformMap_apply]
  rw [heq, inner_sum_rhs_transpose]

/-- Weak solution predicate for the transformed multi-compartmental Darcy formulation:
`a(T \tilde{p}, T \tilde{q}) = \langle g, T \tilde{q} \rangle` for all `\tilde{q}`. -/
def IsMPTTransformedWeakSolution (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) (g : Fin J → Lp ℝ 2 (mu.restrict Omega))
    (ptilde : H10Vec mu Omega J) : Prop :=
  ∀ qtilde : H10Vec mu Omega J,
    mptTransformedForm K xi T ptilde qtilde = mptTransformedForcing T g qtilde

/-- Unfolding characterization of `IsMPTTransformedWeakSolution`. -/
theorem isMPTTransformedWeakSolution_def (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) (g : Fin J → Lp ℝ 2 (mu.restrict Omega))
    (ptilde : H10Vec mu Omega J) :
    IsMPTTransformedWeakSolution K xi T g ptilde ↔
      ∀ qtilde : H10Vec mu Omega J,
        mptTransformedForm K xi T ptilde qtilde = mptTransformedForcing T g qtilde := by
  unfold IsMPTTransformedWeakSolution; rfl

@[simp, grind =]
theorem isMPTTransformedWeakSolution_iff (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) (g : Fin J → Lp ℝ 2 (mu.restrict Omega))
    (ptilde : H10Vec mu Omega J) :
    IsMPTTransformedWeakSolution K xi T g ptilde ↔
      ∀ qtilde : H10Vec mu Omega J,
        mptTransformedForm K xi T ptilde qtilde = mptTransformedForcing T g qtilde := by
  unfold IsMPTTransformedWeakSolution; rfl

/-- Equivalence between the transformed weak problem and the original weak problem under an
invertible matrix `T`. -/
theorem isMPTTransformedWeakSolution_iff_isMPTWeakSolution {K : Fin J → ℝ}
    {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ} (hT : IsUnit T)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) (ptilde : H10Vec mu Omega J) :
    IsMPTTransformedWeakSolution K xi T g ptilde ↔
      IsMPTWeakSolution K xi g (mptTransformMap T ptilde) := by
  rw [isMPTTransformedWeakSolution_iff, isMPTWeakSolution_iff]
  refine ⟨fun h q ↦ ?_, fun h qtilde ↦ h (mptTransformMap T qtilde)⟩
  have hq : mptTransformMap T ((mptTransformEquiv hT).symm q) = q :=
    (mptTransformEquiv hT).apply_symm_apply q
  simpa only [mptTransformedForm_apply, mptTransformedForcing_apply, hq] using
    h ((mptTransformEquiv hT).symm q)

end TransformedWeakForm

/-! ### 2. Decoupled Diagonal Form `\tilde{\mathcal{B}}` and Parameter-Robust Bounds -/

section DecoupledFormAndBounds

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {J : ℕ}

/-- Decoupled diagonal reaction-diffusion bilinear form
`(\tilde{\mathcal{B}} p, q) = \sum_j (\tilde{K}_j \langle \nabla p_j, \nabla q_j \rangle +
\tilde{\xi}_j \langle p_j, q_j \rangle)`. -/
def mptDiagForm (Ktilde xitilde : Fin J → ℝ) (p q : H10Vec mu Omega J) : ℝ :=
  ∑ j : Fin J,
    (Ktilde j * ⟪W1p.gradient (p j : W1p mu Omega 2), W1p.gradient (q j : W1p mu Omega 2)⟫_ℝ +
      xitilde j * ⟪W1p.value (p j : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ)

/-- Unfolding identity for `mptDiagForm`. -/
theorem mptDiagForm_def (Ktilde xitilde : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiagForm Ktilde xitilde p q =
      ∑ j : Fin J,
        (Ktilde j * ⟪W1p.gradient (p j : W1p mu Omega 2),
          W1p.gradient (q j : W1p mu Omega 2)⟫_ℝ +
          xitilde j * ⟪W1p.value (p j : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ) := by
  unfold mptDiagForm; rfl

@[simp, grind =]
theorem mptDiagForm_apply (Ktilde xitilde : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiagForm Ktilde xitilde p q =
      ∑ j : Fin J,
        (Ktilde j * ⟪W1p.gradient (p j : W1p mu Omega 2),
          W1p.gradient (q j : W1p mu Omega 2)⟫_ℝ +
          xitilde j * ⟪W1p.value (p j : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ) := by
  unfold mptDiagForm; rfl

/-- Symmetry of the decoupled diagonal bilinear form `mptDiagForm`. -/
theorem mptDiagForm_comm (Ktilde xitilde : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiagForm Ktilde xitilde p q = mptDiagForm Ktilde xitilde q p := by
  simp only [mptDiagForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (W1p.gradient (p j : W1p mu Omega 2)),
    real_inner_comm (W1p.value (p j : W1p mu Omega 2))]

/-- Exact identification of `mptDiagForm` with `mptPrecondForm` at a diagonal exchange matrix. -/
theorem mptDiagForm_eq_mptPrecondForm_diagonal (Ktilde xitilde : Fin J → ℝ)
    (p q : H10Vec mu Omega J) :
    mptDiagForm Ktilde xitilde p q =
      mptPrecondForm Ktilde (fun j i : Fin J ↦ Matrix.diagonal xitilde j i) p q := by
  classical
  rw [mptDiagForm_apply, mptPrecondForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow : (∑ i : Fin J, Matrix.diagonal xitilde j i) = xitilde j := by
    simp [Matrix.diagonal_apply]
  rw [hrow]

/-- Bundled continuous bilinear form for `mptDiagForm` on `H10Vec`. -/
def mptDiagFormL (Ktilde xitilde : Fin J → ℝ) :
    H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ :=
  mptPrecondFormL (mu := mu) (Omega := Omega) Ktilde
    (fun j i : Fin J ↦ Matrix.diagonal xitilde j i)

/-- Unfolding identity for `mptDiagFormL`. -/
theorem mptDiagFormL_def (Ktilde xitilde : Fin J → ℝ) :
    mptDiagFormL (mu := mu) (Omega := Omega) Ktilde xitilde =
      mptPrecondFormL (mu := mu) (Omega := Omega) Ktilde
        (fun j i : Fin J ↦ Matrix.diagonal xitilde j i) := by
  unfold mptDiagFormL; rfl

@[simp, grind =]
theorem mptDiagFormL_apply (Ktilde xitilde : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiagFormL Ktilde xitilde p q = mptDiagForm Ktilde xitilde p q := by
  rw [mptDiagFormL_def, mptPrecondFormL_apply, mptDiagForm_eq_mptPrecondForm_diagonal]

/-- Squared decoupled preconditioner energy norm
`\|p\|_{\tilde{\mathcal{B}}}^2 = (\tilde{\mathcal{B}} p, p)`. -/
def mptDiagNormSq (Ktilde xitilde : Fin J → ℝ) (p : H10Vec mu Omega J) : ℝ :=
  mptDiagForm Ktilde xitilde p p

/-- Unfolding identity for `mptDiagNormSq`. -/
theorem mptDiagNormSq_def (Ktilde xitilde : Fin J → ℝ) (p : H10Vec mu Omega J) :
    mptDiagNormSq Ktilde xitilde p = mptDiagForm Ktilde xitilde p p := by
  unfold mptDiagNormSq; rfl

@[simp, grind =]
theorem mptDiagNormSq_apply (Ktilde xitilde : Fin J → ℝ) (p : H10Vec mu Omega J) :
    mptDiagNormSq Ktilde xitilde p =
      ∑ j : Fin J,
        (Ktilde j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 +
          xitilde j * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2) := by
  simp only [mptDiagNormSq_def, mptDiagForm_apply, real_inner_self_eq_norm_sq]

/-- Decoupled preconditioner energy norm `\|p\|_{\tilde{\mathcal{B}}} = \sqrt{(\tilde{\mathcal{B}}
p, p)}`. -/
def mptDiagNorm (Ktilde xitilde : Fin J → ℝ) (p : H10Vec mu Omega J) : ℝ :=
  Real.sqrt (mptDiagNormSq Ktilde xitilde p)

/-- Unfolding identity for `mptDiagNorm`. -/
theorem mptDiagNorm_def (Ktilde xitilde : Fin J → ℝ) (p : H10Vec mu Omega J) :
    mptDiagNorm Ktilde xitilde p = Real.sqrt (mptDiagNormSq Ktilde xitilde p) := by
  unfold mptDiagNorm; rfl

@[simp, grind =]
theorem mptDiagNorm_apply (Ktilde xitilde : Fin J → ℝ) (p : H10Vec mu Omega J) :
    mptDiagNorm Ktilde xitilde p = Real.sqrt (mptDiagNormSq Ktilde xitilde p) := by
  unfold mptDiagNorm; rfl

/-- Nonnegativity of `mptDiagNorm` for arbitrary parameters. -/
theorem mptDiagNorm_nonneg (Ktilde xitilde : Fin J → ℝ) (p : H10Vec mu Omega J) :
    0 ≤ mptDiagNorm Ktilde xitilde p :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `mptDiagNormSq` when `\tilde{K}_j \ge 0` and `\tilde{\xi}_j \ge 0`. -/
theorem mptDiagNormSq_nonneg {Ktilde xitilde : Fin J → ℝ} (hK : ∀ j, 0 ≤ Ktilde j)
    (hxi : ∀ j, 0 ≤ xitilde j) (p : H10Vec mu Omega J) :
    0 ≤ mptDiagNormSq Ktilde xitilde p := by
  rw [mptDiagNormSq_apply]
  exact Finset.sum_nonneg fun j _ ↦
    add_nonneg (mul_nonneg (hK j) (sq_nonneg _)) (mul_nonneg (hxi j) (sq_nonneg _))

/-- Squaring `mptDiagNorm` recovers `mptDiagNormSq` when `\tilde{K}_j \ge 0` and
`\tilde{\xi}_j \ge 0`. -/
theorem sq_mptDiagNorm {Ktilde xitilde : Fin J → ℝ} (hK : ∀ j, 0 ≤ Ktilde j)
    (hxi : ∀ j, 0 ≤ xitilde j) (p : H10Vec mu Omega J) :
    mptDiagNorm Ktilde xitilde p ^ 2 = mptDiagNormSq Ktilde xitilde p :=
  Real.sq_sqrt (mptDiagNormSq_nonneg hK hxi p)

/-- Cauchy--Schwarz inequality for the decoupled diagonal preconditioner form with sharp constant
`1`: `|(\tilde{\mathcal{B}} p, q)| \le \|p\|_{\tilde{\mathcal{B}}} \|q\|_{\tilde{\mathcal{B}}}`.
-/
theorem abs_mptDiagForm_le {Ktilde xitilde : Fin J → ℝ} (hK : ∀ j, 0 ≤ Ktilde j)
    (hxi : ∀ j, 0 ≤ xitilde j) (p q : H10Vec mu Omega J) :
    |mptDiagForm Ktilde xitilde p q| ≤
      mptDiagNorm Ktilde xitilde p * mptDiagNorm Ktilde xitilde q := by
  have hpoly : ∀ t : ℝ,
      0 ≤ mptDiagNormSq Ktilde xitilde q * (t * t) +
        (2 * mptDiagForm Ktilde xitilde p q) * t + mptDiagNormSq Ktilde xitilde p := fun t ↦ by
    have h0 : 0 ≤ mptDiagFormL Ktilde xitilde (p + t • q) (p + t • q) := by
      rw [mptDiagFormL_apply, ← mptDiagNormSq_def]
      exact mptDiagNormSq_nonneg hK hxi (p + t • q)
    have hexp : mptDiagFormL Ktilde xitilde (p + t • q) (p + t • q) =
        mptDiagNormSq Ktilde xitilde q * (t * t) +
          (2 * mptDiagForm Ktilde xitilde p q) * t + mptDiagNormSq Ktilde xitilde p := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, mptDiagFormL_apply,
        ← mptDiagNormSq_def]
      rw [mptDiagForm_comm Ktilde xitilde q p]
      ring
    rwa [hexp] at h0
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  have hsq : mptDiagForm Ktilde xitilde p q ^ 2 ≤
      (mptDiagNorm Ktilde xitilde p * mptDiagNorm Ktilde xitilde q) ^ 2 := by
    rw [mul_pow, sq_mptDiagNorm hK hxi p, sq_mptDiagNorm hK hxi q]
    linarith
  exact abs_le_of_sq_le_sq hsq
    (mul_nonneg (mptDiagNorm_nonneg Ktilde xitilde p) (mptDiagNorm_nonneg Ktilde xitilde q))

/-- Triangle inequality for `mptDiagNorm`. -/
theorem mptDiagNorm_add_le {Ktilde xitilde : Fin J → ℝ} (hK : ∀ j, 0 ≤ Ktilde j)
    (hxi : ∀ j, 0 ≤ xitilde j) (p q : H10Vec mu Omega J) :
    mptDiagNorm Ktilde xitilde (p + q) ≤
      mptDiagNorm Ktilde xitilde p + mptDiagNorm Ktilde xitilde q := by
  rw [← sq_le_sq₀ (mptDiagNorm_nonneg Ktilde xitilde (p + q))
      (add_nonneg (mptDiagNorm_nonneg Ktilde xitilde p) (mptDiagNorm_nonneg Ktilde xitilde q)),
    sq_mptDiagNorm hK hxi (p + q)]
  have hexp : mptDiagNormSq Ktilde xitilde (p + q) =
      mptDiagNormSq Ktilde xitilde p + 2 * mptDiagForm Ktilde xitilde p q +
        mptDiagNormSq Ktilde xitilde q := by
    simp only [mptDiagNormSq_def, ← mptDiagFormL_apply, map_add, add_apply]
    simp only [mptDiagFormL_apply]
    rw [mptDiagForm_comm Ktilde xitilde q p]
    ring
  rw [hexp, add_sq, sq_mptDiagNorm hK hxi p, sq_mptDiagNorm hK hxi q]
  linarith [(le_abs_self _).trans (abs_mptDiagForm_le hK hxi p q)]

/-- Decoupling of the transformed diffusion form under `T^T \mathrm{diag}(K) T =
\mathrm{diag}(\tilde{K})`. -/
theorem mptTransformedDiffusionForm_eq_diagonal {K Ktilde : Fin J → ℝ}
    {T : Matrix (Fin J) (Fin J) ℝ}
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedDiffusionForm K T ptilde qtilde = mptDiffusionForm Ktilde ptilde qtilde := by
  rw [mptPermeabilityMatrix_def] at hTKT
  rw [mptTransformedDiffusionForm_apply, mptDiffusionForm_apply, mptDiffusionForm_apply]
  have hcongr :
      (∑ j : Fin J, K j *
        ⟪W1p.gradient ((mptTransformMap T ptilde j : W1p0 mu Omega 2) : W1p mu Omega 2),
          W1p.gradient ((mptTransformMap T qtilde j : W1p0 mu Omega 2) : W1p mu Omega 2)⟫_ℝ) =
      ∑ j : Fin J, K j *
        ⟪∑ l : Fin J, T j l • W1p.gradient (ptilde l : W1p mu Omega 2),
          ∑ m : Fin J, T j m • W1p.gradient (qtilde m : W1p mu Omega 2)⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [gradient_mptTransformMap_apply, gradient_mptTransformMap_apply]
  rw [hcongr]
  exact inner_sum_congruence_diagonal hTKT
    (fun l ↦ W1p.gradient (ptilde l : W1p mu Omega 2))
    (fun m ↦ W1p.gradient (qtilde m : W1p mu Omega 2))

/-- Decoupling of the transformed exchange form under `T^T E T = \mathrm{diag}(\tilde{\xi})` when
self-exchange vanishes (`\xi_{j \leftarrow j} = 0`). -/
theorem mptTransformedExchangeForm_eq_diagonal {xi : Fin J → Fin J → ℝ}
    {xitilde : Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ}
    (hdiag : ∀ j, xi j j = 0)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedExchangeForm xi T ptilde qtilde =
      ∑ j : Fin J, xitilde j *
        ⟪W1p.value (ptilde j : W1p mu Omega 2), W1p.value (qtilde j : W1p mu Omega 2)⟫_ℝ := by
  rw [mptTransformedExchangeForm_apply, mptExchangeForm_eq_sum_matrix hdiag]
  have hcongr :
      (∑ j : Fin J, ∑ i : Fin J, mptExchangeMat xi j i *
        ⟪W1p.value ((mptTransformMap T ptilde i : W1p0 mu Omega 2) : W1p mu Omega 2),
          W1p.value ((mptTransformMap T qtilde j : W1p0 mu Omega 2) : W1p mu Omega 2)⟫_ℝ) =
      ∑ j : Fin J, ∑ i : Fin J, mptExchangeMat xi j i *
        ⟪∑ l : Fin J, T i l • W1p.value (ptilde l : W1p mu Omega 2),
          ∑ m : Fin J, T j m • W1p.value (qtilde m : W1p mu Omega 2)⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [value_mptTransformMap_apply, value_mptTransformMap_apply]
  rw [hcongr]
  exact inner_sum_congruence_symm hTET
    (fun l ↦ W1p.value (ptilde l : W1p mu Omega 2))
    (fun m ↦ W1p.value (qtilde m : W1p mu Omega 2))

/-- **Main decoupling identity**: under simultaneous congruence diagonalization
`T^T K T = \mathrm{diag}(\tilde{K})` and `T^T E T = \mathrm{diag}(\tilde{\xi})`, the transformed
coupled MPT bilinear form equals the decoupled diagonal form `\tilde{\mathcal{B}}`. -/
theorem mptTransformedForm_eq_mptDiagForm {K Ktilde xitilde : Fin J → ℝ}
    {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ}
    (hdiag : ∀ j, xi j j = 0)
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (ptilde qtilde : H10Vec mu Omega J) :
    mptTransformedForm K xi T ptilde qtilde = mptDiagForm Ktilde xitilde ptilde qtilde := by
  rw [mptTransformedForm_apply, mptForm_apply, ← mptTransformedDiffusionForm_apply,
    ← mptTransformedExchangeForm_apply, mptTransformedDiffusionForm_eq_diagonal hTKT,
    mptTransformedExchangeForm_eq_diagonal hdiag hTET, mptDiffusionForm_apply, mptDiagForm_apply,
    ← Finset.sum_add_distrib]

/-- Exact unit diagonal identity
`a(T \tilde{p}, T \tilde{p}) = \|\tilde{p}\|_{\tilde{\mathcal{B}}}^2` independent of all
material parameters. -/
theorem mptTransformedForm_self_eq_mptDiagNormSq {K Ktilde xitilde : Fin J → ℝ}
    {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ}
    (hdiag : ∀ j, xi j j = 0)
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (ptilde : H10Vec mu Omega J) :
    mptTransformedForm K xi T ptilde ptilde = mptDiagNormSq Ktilde xitilde ptilde :=
  mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET ptilde ptilde

/-- Parameter-independent unit continuity `|\tilde{a}(\tilde{p}, \tilde{q})| \le
\|\tilde{p}\|_{\tilde{\mathcal{B}}} \|\tilde{q}\|_{\tilde{\mathcal{B}}}`. -/
theorem abs_mptTransformedForm_le_mptDiagNorm {K Ktilde xitilde : Fin J → ℝ}
    {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ}
    (hdiag : ∀ j, xi j j = 0)
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (hKtilde : ∀ j, 0 ≤ Ktilde j) (hxitilde : ∀ j, 0 ≤ xitilde j)
    (ptilde qtilde : H10Vec mu Omega J) :
    |mptTransformedForm K xi T ptilde qtilde| ≤
      mptDiagNorm Ktilde xitilde ptilde * mptDiagNorm Ktilde xitilde qtilde := by
  rw [mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET]
  exact abs_mptDiagForm_le hKtilde hxitilde ptilde qtilde

/-- Componentwise decoupling equivalence: under simultaneous congruence diagonalization, the
transformed weak problem splits into `J` completely independent scalar reaction-diffusion
equations with right-hand side `T^T g`. -/
theorem isMPTTransformedWeakSolution_iff_decoupled {K Ktilde xitilde : Fin J → ℝ}
    {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ}
    (hdiag : ∀ j, xi j j = 0)
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) (ptilde : H10Vec mu Omega J) :
    IsMPTTransformedWeakSolution K xi T g ptilde ↔
      ∀ (j : Fin J) (qj : W1p0 mu Omega 2),
        Ktilde j * ⟪W1p.gradient (ptilde j : W1p mu Omega 2),
            W1p.gradient (qj : W1p mu Omega 2)⟫_ℝ +
          xitilde j * ⟪W1p.value (ptilde j : W1p mu Omega 2),
            W1p.value (qj : W1p mu Omega 2)⟫_ℝ =
          ⟪∑ l : Fin J, Tᵀ j l • g l, W1p.value (qj : W1p mu Omega 2)⟫_ℝ := by
  have hlhs : ∀ qtilde : H10Vec mu Omega J,
      mptTransformedForm K xi T ptilde qtilde = mptDiagForm Ktilde xitilde ptilde qtilde :=
    mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET ptilde
  have hrhs : ∀ qtilde : H10Vec mu Omega J,
      mptTransformedForcing T g qtilde =
        mptForcing (fun j ↦ ∑ l : Fin J, Tᵀ j l • g l) qtilde :=
    mptTransformedForcing_eq_mptForcing_transpose T g
  simp_rw [isMPTTransformedWeakSolution_iff, hlhs, hrhs]
  refine ⟨fun h j qj ↦ ?_, fun hcomp qtilde ↦ ?_⟩
  · let qtilde : H10Vec mu Omega J := WithLp.toLp 2 (fun k : Fin J ↦ if k = j then qj else 0)
    have hq_same : qtilde j = qj := by simp [qtilde]
    have hq_ne : ∀ k : Fin J, k ≠ j → qtilde k = 0 := fun k hk ↦ by simp [qtilde, hk]
    have hgrad0 : W1p.gradient (0 : W1p mu Omega 2) = 0 := by
      rw [← W1p.gradientL_apply, map_zero]
    have hval0 : W1p.value (0 : W1p mu Omega 2) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    have hL : mptDiagForm Ktilde xitilde ptilde qtilde =
        Ktilde j * ⟪W1p.gradient (ptilde j : W1p mu Omega 2),
            W1p.gradient (qj : W1p mu Omega 2)⟫_ℝ +
          xitilde j * ⟪W1p.value (ptilde j : W1p mu Omega 2),
            W1p.value (qj : W1p mu Omega 2)⟫_ℝ := by
      rw [mptDiagForm_apply, Finset.sum_eq_single j]
      · rw [hq_same]
      · intro k _ hk
        rw [hq_ne k hk, ZeroMemClass.coe_zero, hgrad0, hval0, inner_zero_right, inner_zero_right,
          mul_zero, mul_zero, add_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hR : mptForcing (fun m ↦ ∑ l : Fin J, Tᵀ m l • g l) qtilde =
        ⟪∑ l : Fin J, Tᵀ j l • g l, W1p.value (qj : W1p mu Omega 2)⟫_ℝ := by
      rw [mptForcing_apply, Finset.sum_eq_single j]
      · rw [hq_same]
      · intro k _ hk; rw [hq_ne k hk, ZeroMemClass.coe_zero, hval0, inner_zero_right]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hq := h qtilde
    rwa [hL, hR] at hq
  · rw [mptDiagForm_apply, mptForcing_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hcomp j (qtilde j)

/-- Coercivity (`IsCoercive`) of `mptDiagFormL` on `H10Vec` from a Poincaré inequality on
`H^1_0(\Omega)` when `\tilde{K}_j > 0` and `\tilde{\xi}_j \ge 0`. -/
theorem isCoercive_mptDiagFormL_of_poincare {Ktilde xitilde : Fin J → ℝ} {P : ℝ}
    (hKtilde : ∀ j, 0 < Ktilde j) (hxitilde : ∀ j, 0 ≤ xitilde j)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖) :
    IsCoercive (mptDiagFormL (mu := mu) (Omega := Omega) Ktilde xitilde) := by
  have hcoer := isCoercive_mptPrecondFormL_of_poincare (mu := mu) (Omega := Omega)
    (K := Ktilde) (xi := fun j i : Fin J ↦ Matrix.diagonal xitilde j i) hKtilde
    (fun j i ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hxitilde j
      · simp [hji]) hP
  obtain ⟨c, hc, hbound⟩ := hcoer
  refine ⟨c, hc, fun p ↦ ?_⟩
  have hp := hbound p
  rw [mptPrecondFormL_apply] at hp
  rwa [mptDiagFormL_apply, mptDiagForm_eq_mptPrecondForm_diagonal]

private lemma exists_norm_le_mul_mptTransformMap {T : Matrix (Fin J) (Fin J) ℝ} (hT : IsUnit T) :
    ∃ S : ℝ, 0 < S ∧
      ∀ ptilde : H10Vec mu Omega J, ‖ptilde‖ ≤ S * ‖mptTransformMap T ptilde‖ := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  refine ⟨‖mptTransformMap (mu := mu) (Omega := Omega) T⁻¹‖ + 1,
    add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos, fun ptilde ↦ ?_⟩
  have hinv : mptTransformMap (mu := mu) (Omega := Omega) T⁻¹ (mptTransformMap T ptilde) =
      ptilde := by
    rw [mptTransformMap_mul_apply, Matrix.nonsing_inv_mul T hdet, mptTransformMap_one,
      ContinuousLinearMap.id_apply]
  calc ‖ptilde‖ = ‖mptTransformMap (mu := mu) (Omega := Omega) T⁻¹ (mptTransformMap T ptilde)‖ :=
        by rw [hinv]
    _ ≤ ‖mptTransformMap (mu := mu) (Omega := Omega) T⁻¹‖ * ‖mptTransformMap T ptilde‖ :=
        (mptTransformMap T⁻¹).le_opNorm (mptTransformMap T ptilde)
    _ ≤ (‖mptTransformMap (mu := mu) (Omega := Omega) T⁻¹‖ + 1) *
          ‖mptTransformMap T ptilde‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Coercivity (`IsCoercive`) of `mptTransformedFormL` on `H10Vec` when `K_j > 0`, `\xi` is
symmetric nonnegative, `T` is invertible, and a Poincaré bound holds. -/
theorem isCoercive_mptTransformedFormL_of_poincare {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    {T : Matrix (Fin J) (Fin J) ℝ} {P : ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hT : IsUnit T)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖) :
    IsCoercive (mptTransformedFormL (mu := mu) (Omega := Omega) K xi T) := by
  obtain ⟨c, hc, hbound⟩ := isCoercive_mptFormL_of_poincare hK hxi_symm hxi_nonneg hP
  obtain ⟨S, hS_pos, hnorm_le⟩ := exists_norm_le_mul_mptTransformMap (mu := mu) (Omega := Omega) hT
  refine ⟨c / S ^ 2, div_pos hc (sq_pos_of_pos hS_pos), fun ptilde ↦ ?_⟩
  have hsq : ‖ptilde‖ ^ 2 ≤ S ^ 2 * ‖mptTransformMap T ptilde‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg ptilde) (hnorm_le ptilde) 2
  have hbase := hbound (mptTransformMap T ptilde)
  rw [mptFormL_apply] at hbase
  rw [mptTransformedFormL_apply, mptTransformedForm_apply]
  calc c / S ^ 2 * ‖ptilde‖ * ‖ptilde‖
      = c / S ^ 2 * ‖ptilde‖ ^ 2 := by ring
    _ ≤ c / S ^ 2 * (S ^ 2 * ‖mptTransformMap T ptilde‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hc.le (sq_nonneg _))
    _ = (c / S ^ 2 * S ^ 2) * ‖mptTransformMap T ptilde‖ ^ 2 := by ring
    _ = c * ‖mptTransformMap T ptilde‖ * ‖mptTransformMap T ptilde‖ := by
        rw [div_mul_cancel₀ c (sq_pos_of_pos hS_pos).ne']; ring
    _ ≤ mptForm K xi (mptTransformMap T ptilde) (mptTransformMap T ptilde) := hbase

/-- Lax--Milgram existence and uniqueness for the transformed weak formulation under any Poincaré
bound when `K_j > 0`, `\xi` is symmetric nonnegative, and `T` is invertible. -/
theorem existsUnique_isMPTTransformedWeakSolution_of_poincare {K : Fin J → ℝ}
    {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ} {P : ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hT : IsUnit T)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) :
    ∃! ptilde : H10Vec mu Omega J, IsMPTTransformedWeakSolution K xi T g ptilde := by
  have hcoer := isCoercive_mptTransformedFormL_of_poincare hK hxi_symm hxi_nonneg hT hP
  simpa only [isMPTTransformedWeakSolution_iff, ← mptTransformedFormL_apply] using
    hcoer.existsUnique_forall_eq (mptTransformedForcing T g)

/-- Joint existence and uniqueness of the transformed and original weak solutions under Poincaré's
bound when `K_j > 0`, `\xi` is symmetric nonnegative, and `T` is invertible. -/
theorem existsUnique_isMPTTransformedWeakSolution_equiv_of_poincare {K : Fin J → ℝ}
    {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ} {P : ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hT : IsUnit T)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) :
    ∃! ptilde : H10Vec mu Omega J,
      IsMPTTransformedWeakSolution K xi T g ptilde ∧
      IsMPTWeakSolution K xi g (mptTransformMap T ptilde) := by
  obtain ⟨ptilde, hptilde, huniq⟩ :=
    existsUnique_isMPTTransformedWeakSolution_of_poincare hK hxi_symm hxi_nonneg hT hP g
  refine ⟨ptilde, ⟨hptilde, (isMPTTransformedWeakSolution_iff_isMPTWeakSolution hT g _).mp
    hptilde⟩, fun q ⟨hq, _⟩ ↦ huniq q hq⟩

/-- **Parameter-robust decoupling and well-posedness theorem**: given positive permeabilities
`K_j > 0`, symmetric nonnegative exchange rates `\xi_{j \leftarrow i}` with
`\xi_{j \leftarrow j} = 0`, and any Poincaré domain `(\Omega, P)`, there exist an invertible matrix
`T` and transformed constants `\tilde{K}_j > 0`, `\tilde{\xi}_j \ge 0` such that the transformed
system decouples identically into `(\tilde{\mathcal{B}} \tilde{p}, \tilde{q})`, achieves exact
parameter-independent coercivity and continuity constants `1`, and uniquely solves both the
transformed and original weak systems. -/
theorem exists_transformed_decoupled_system {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {P : ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hxi_diag : ∀ j, xi j j = 0)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖) :
    ∃ (T : Matrix (Fin J) (Fin J) ℝ) (Ktilde xitilde : Fin J → ℝ),
      IsUnit T ∧ (∀ j, 0 < Ktilde j) ∧ (∀ j, 0 ≤ xitilde j) ∧
      Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde ∧
      Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde ∧
      (∀ ptilde qtilde : H10Vec mu Omega J,
        mptTransformedForm K xi T ptilde qtilde = mptDiagForm Ktilde xitilde ptilde qtilde) ∧
      (∀ ptilde : H10Vec mu Omega J,
        mptTransformedForm K xi T ptilde ptilde = mptDiagNormSq Ktilde xitilde ptilde) ∧
      (∀ ptilde qtilde : H10Vec mu Omega J,
        |mptTransformedForm K xi T ptilde qtilde| ≤
          mptDiagNorm Ktilde xitilde ptilde * mptDiagNorm Ktilde xitilde qtilde) ∧
      (∀ g : Fin J → Lp ℝ 2 (mu.restrict Omega),
        ∃! ptilde : H10Vec mu Omega J,
          IsMPTTransformedWeakSolution K xi T g ptilde ∧
          IsMPTWeakSolution K xi g (mptTransformMap T ptilde)) := by
  obtain ⟨T, Ktilde, xitilde, hT, hKtilde, hxitilde, hTKT, hTET⟩ :=
    exists_simultaneous_congruence_diag_mptExchangeMat hK hxi_symm hxi_nonneg
  exact ⟨T, Ktilde, xitilde, hT, hKtilde, hxitilde, hTKT, hTET,
    mptTransformedForm_eq_mptDiagForm hxi_diag hTKT hTET,
    mptTransformedForm_self_eq_mptDiagNormSq hxi_diag hTKT hTET,
    abs_mptTransformedForm_le_mptDiagNorm hxi_diag hTKT hTET
      (fun j ↦ (hKtilde j).le) hxitilde,
    existsUnique_isMPTTransformedWeakSolution_equiv_of_poincare hK hxi_symm hxi_nonneg hT hP⟩

end DecoupledFormAndBounds

section EuclideanTransformedLink

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {J : ℕ}

omit [DecidableEq ι] in
/-- Strong-to-weak Green's identity link for the decoupled diagonal operator
`\tilde{\mathcal{B}} = \mathrm{diag}(-\tilde{K}_j \Delta + \tilde{\xi}_j)` on `C^2` pressures. -/
theorem mptDiagForm_eq_sum_setIntegral_neg_laplacian_add (Ktilde xitilde : Fin J → ℝ)
    (ptilde qtilde : H10Vec mu Omega J) {w : Fin J → EuclideanSpace ℝ ι → ℝ}
    (hw : ∀ j, ContDiffOn ℝ 2 (w j) Omega)
    (hpw : ∀ j, W1p.value (ptilde j : W1p mu Omega 2) =ᵐ[mu.restrict Omega] w j)
    (hΔ : ∀ j, MemLp (Δ (w j)) 2 (mu.restrict Omega)) :
    mptDiagForm Ktilde xitilde ptilde qtilde =
      ∑ j : Fin J, ∫ x in Omega,
        (-Ktilde j * Δ (w j) x + xitilde j * w j x) *
          W1p.value (qtilde j : W1p mu Omega 2) x ∂mu := by
  classical
  have hint_diff := mptDiffusionForm_eq_sum_setIntegral_neg_laplacian Ktilde ptilde qtilde
    hw hpw hΔ
  rw [mptDiagForm_apply, Finset.sum_add_distrib, ← mptDiffusionForm_apply, hint_diff,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : IntegrableOn (fun x ↦ (-Ktilde j * Δ (w j) x) *
      W1p.value (qtilde j : W1p mu Omega 2) x) Omega mu := by
    have hq_mem : MemLp (W1p.value (qtilde j : W1p mu Omega 2) : EuclideanSpace ℝ ι → ℝ)
        2 (mu.restrict Omega) := Lp.memLp _
    exact (((hΔ j).const_mul (-Ktilde j)).integrable_mul hq_mem)
  have h2 : IntegrableOn (fun x ↦ (xitilde j * w j x) *
      W1p.value (qtilde j : W1p mu Omega 2) x) Omega mu := by
    have hp_mem : MemLp (w j) 2 (mu.restrict Omega) := (Lp.memLp _).ae_eq (hpw j)
    have hq_mem : MemLp (W1p.value (qtilde j : W1p mu Omega 2) : EuclideanSpace ℝ ι → ℝ)
        2 (mu.restrict Omega) := Lp.memLp _
    exact ((hp_mem.const_mul (xitilde j)).integrable_mul hq_mem)
  have hval : xitilde j * ⟪W1p.value (ptilde j : W1p mu Omega 2),
      W1p.value (qtilde j : W1p mu Omega 2)⟫_ℝ =
      ∫ x in Omega, (xitilde j * w j x) * W1p.value (qtilde j : W1p mu Omega 2) x ∂mu := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hpw j] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  rw [hval, ← integral_add h1 h2]
  refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ ?_
  ring

end EuclideanTransformedLink

/-! ### 3. Explicit Two-Network Transformed Formulation (`twoNetT`) -/

section TwoNetworkTransformed

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Exact decoupling of the 2-network transformed bilinear form under `twoNetT K₁ K₂`:
mode `0` is pure diffusion with permeability `K₁ + K₂`, and mode `1` has permeability
`K₂ * (K₁ + K₂) / K₁` and reaction `ξ * (K₁ + K₂)^2 / K₁^2`. -/
theorem mptTransformedForm_twoNetT {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) (ξ : ℝ)
    (ptilde qtilde : H10Vec volume Omega 2) :
    mptTransformedForm ![K₁, K₂] ![![0, ξ], ![ξ, 0]] (twoNetT K₁ K₂) ptilde qtilde =
      mptDiagForm ![K₁ + K₂, K₂ * (K₁ + K₂) / K₁] ![0, ξ * (K₁ + K₂) ^ 2 / K₁ ^ 2]
        ptilde qtilde := by
  have hdiag : ∀ j : Fin 2, (![![0, ξ], ![ξ, 0]] : Fin 2 → Fin 2 → ℝ) j j = 0 := by
    intro j; fin_cases j <;> rfl
  have hKeq : mptPermeabilityMatrix ![K₁, K₂] = twoNetK K₁ K₂ := by
    rw [mptPermeabilityMatrix_def, twoNetK_def]
  have hEeq : mptExchangeMat ![![0, ξ], ![ξ, 0]] = twoNetE ξ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hTKT := twoNetT_transpose_mul_twoNetK_mul_twoNetT (K₂ := K₂) hK₁
  rw [← hKeq, twoNetKtilde_def] at hTKT
  have hTET := twoNetT_transpose_mul_twoNetE_mul_twoNetT (K₂ := K₂) hK₁ ξ
  rw [← hEeq, twoNetEtilde_eq_diagonal_sq K₁ K₂ ξ] at hTET
  exact mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET ptilde qtilde

/-- Decoupled componentwise characterization of the 2-network transformed weak solution under
`twoNetT K₁ K₂` (`K₁ ≠ 0`). -/
theorem isMPTTransformedWeakSolution_twoNetT_iff_decoupled {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) (ξ : ℝ)
    (g : Fin 2 → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (ptilde : H10Vec volume Omega 2) :
    IsMPTTransformedWeakSolution ![K₁, K₂] ![![0, ξ], ![ξ, 0]] (twoNetT K₁ K₂) g ptilde ↔
      ∀ (j : Fin 2) (qj : W1p0 volume Omega 2),
        (![K₁ + K₂, K₂ * (K₁ + K₂) / K₁] j) *
            ⟪W1p.gradient (ptilde j : W1p volume Omega 2),
              W1p.gradient (qj : W1p volume Omega 2)⟫_ℝ +
          (![0, ξ * (K₁ + K₂) ^ 2 / K₁ ^ 2] j) *
            ⟪W1p.value (ptilde j : W1p volume Omega 2),
              W1p.value (qj : W1p volume Omega 2)⟫_ℝ =
          ⟪∑ l : Fin 2, (twoNetT K₁ K₂)ᵀ j l • g l,
            W1p.value (qj : W1p volume Omega 2)⟫_ℝ := by
  have hdiag : ∀ j : Fin 2, (![![0, ξ], ![ξ, 0]] : Fin 2 → Fin 2 → ℝ) j j = 0 := by
    intro j; fin_cases j <;> rfl
  have hKeq : mptPermeabilityMatrix ![K₁, K₂] = twoNetK K₁ K₂ := by
    rw [mptPermeabilityMatrix_def, twoNetK_def]
  have hEeq : mptExchangeMat ![![0, ξ], ![ξ, 0]] = twoNetE ξ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hTKT := twoNetT_transpose_mul_twoNetK_mul_twoNetT (K₂ := K₂) hK₁
  rw [← hKeq, twoNetKtilde_def] at hTKT
  have hTET := twoNetT_transpose_mul_twoNetE_mul_twoNetT (K₂ := K₂) hK₁ ξ
  rw [← hEeq, twoNetEtilde_eq_diagonal_sq K₁ K₂ ξ] at hTET
  exact isMPTTransformedWeakSolution_iff_decoupled hdiag hTKT hTET g ptilde

/-- Lax--Milgram existence and uniqueness of the transformed 2-network weak solution on any
slab-contained domain `\Omega`. -/
theorem existsUnique_isMPTTransformedWeakSolution_twoNetT_of_subset_slab
    {i : Fin (n + 1)} {a b : ℝ}
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {K₁ K₂ ξ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hξ : 0 ≤ ξ)
    (g : Fin 2 → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! ptilde : H10Vec volume Omega 2,
      IsMPTTransformedWeakSolution ![K₁, K₂] ![![0, ξ], ![ξ, 0]] (twoNetT K₁ K₂) g ptilde := by
  have hK : ∀ j : Fin 2, 0 < ![K₁, K₂] j := fun j ↦ by fin_cases j <;> assumption
  have hsymm : ∀ j l : Fin 2,
      (![![0, ξ], ![ξ, 0]] : Fin 2 → Fin 2 → ℝ) j l = ![![0, ξ], ![ξ, 0]] l j := by
    intro j l; fin_cases j <;> fin_cases l <;> rfl
  have hnn : ∀ j l : Fin 2,
      0 ≤ (![![0, ξ], ![ξ, 0]] : Fin 2 → Fin 2 → ℝ) j l := by
    intro j l; fin_cases j <;> fin_cases l <;> simp [hξ]
  exact existsUnique_isMPTTransformedWeakSolution_of_poincare hK hsymm hnn
    (isUnit_twoNetT hK₁ hK₂)
    (fun u ↦ W1p.norm_value_le_mul_norm_gradient_of_subset_slab
      (fun x hx ↦ Icc_subset_Icc_right (le_max_right a b) (hslab x hx))
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)) g

end TwoNetworkTransformed

end Papers.arxiv_2003_09633

end
