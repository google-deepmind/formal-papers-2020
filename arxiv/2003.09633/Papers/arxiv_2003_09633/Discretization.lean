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

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2003_09633.Preconditioning

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Conforming `P_1` Galerkin FEM Discretization, Spectral Conditioning, and CG Convergence

This module formalizes the finite element discretization, symmetrically preconditioned system
matrices, spectral condition number bounds, and Conjugate Gradient convergence rates for the
multi-compartmental Darcy (MPT) equations:

1. **Conforming Dirichlet FE spaces and Kronecker congruence**: `meshOpens`,
   `zeroOnBoundaryScalarSubmodule`, `zeroBoundaryScalarToW1p0`, `feCompToH10Vec`,
   `feSingleBasis`, `kronTransform`, Kronecker congruence
   `(T \otimes I_M)^T A_h (T \otimes I_M) = \tilde{A}_h`, and exact block-diagonal decoupling
   across compartments under simultaneous congruence diagonalization.
2. **Symmetric preconditioning and discrete conditioning**: `symmPrecondMatrix` (`B^{-1/2} A
   B^{-1/2}`), `posDef_symmPrecondMatrix_of_posDef`, `spectralCond_symmPrecondMatrix_of_posDef_le`,
   `energyNorm_cgIterate_symmPrecondMatrix_le`, parameter-dependent condition number upper and lower
   bounds for the standard block-diagonal preconditioner `\mathcal{B}`, and exact unit
   conditioning (`\kappa_2 = 1`, exact 1-step CG termination) for `\tilde{\mathcal{B}}`.

## Main declarations

* `Papers.arxiv_2003_09633.bilinLM`, `mptFormLM`, `mptPrecondFormLM`, `mptDiagFormLM`,
  `mptTransformedFormLM`, `zeroOnBoundaryScalarSubmodule`, `zeroBoundaryScalarToW1p0`,
  `feCompToH10Vec`, `feSingleBasis`, `kronTransform`, `galerkinStiffness_transformed_eq_congr`,
  `galerkinStiffness_transformed_blockDiag`.
* `Papers.arxiv_2003_09633.symmPrecondMatrix`, `posDef_symmPrecondMatrix_of_posDef`,
  `spectralCond_symmPrecondMatrix_of_posDef_le`, `energyNorm_cgIterate_symmPrecondMatrix_le`,
  `mptForm_quad`, `mptPrecondForm_quad`, `mptDiagForm_quad`, `spectralCond_mptStandardPrecond_le`,
  `spectralCond_mptTransformedPrecond_eq_one`.

## Source correspondence

* `MPT-preconditioning.tex`, Section 2 (Example 1) and Section 3 (Eqs. (16)--(17)).

## Formalization notes

None (the diffusion-block sign discrepancy after Eq. (3) is documented in `WeakForm.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2003_09633

open MeasureTheory Set Filter TopologicalSpace TauCeti FiniteElement
open FiniteElement.TaylorHood
open scoped Distributions ENNReal Gradient InnerProductSpace Laplacian Matrix MatrixOrder
open scoped RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

/-! ### 1. Conforming `P_1` Dirichlet Finite Element Spaces and Kronecker Congruence -/

section GalerkinAndConditioning

/-- Construct a bilinear `LinearMap` from a bilinear scalar function and four algebraic proofs,
matching `Matrix.galerkinStiffness`'s `[AddCommGroup V]` binders without `[NormedAddCommGroup]`
instance diamonds on `WithLp` Sobolev spaces. -/
@[expose] def bilinLM {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → V → ℝ)
    (hadd₁ : ∀ u₁ u₂ v, f (u₁ + u₂) v = f u₁ v + f u₂ v)
    (hsmul₁ : ∀ r u v, f (r • u) v = r * f u v)
    (hadd₂ : ∀ u v₁ v₂, f u (v₁ + v₂) = f u v₁ + f u v₂)
    (hsmul₂ : ∀ r u v, f u (r • v) = r * f u v) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := f u
      map_add' := hadd₂ u
      map_smul' := fun r v ↦ by
        change f u (r • v) = r * f u v
        exact hsmul₂ r u v }
  map_add' u₁ u₂ := by ext v; exact hadd₁ u₁ u₂ v
  map_smul' r u := by
    ext v
    change f (r • u) v = r * f u v
    exact hsmul₁ r u v

@[simp, grind =]
theorem bilinLM_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V → V → ℝ)
    (hadd₁ : ∀ u₁ u₂ v, f (u₁ + u₂) v = f u₁ v + f u₂ v)
    (hsmul₁ : ∀ r u v, f (r • u) v = r * f u v)
    (hadd₂ : ∀ u v₁ v₂, f u (v₁ + v₂) = f u v₁ + f u v₂)
    (hsmul₂ : ∀ r u v, f u (r • v) = r * f u v)
    (u v : V) :
    bilinLM f hadd₁ hsmul₁ hadd₂ hsmul₂ u v = f u v := rfl

section BilinearLMs

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {J : ℕ}

private lemma h10Vec_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → H10Vec mu Omega J) (j : Fin J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    change (f a + ∑ i ∈ s, f i).ofLp j = f a j + ∑ i ∈ s, f i j
    rw [WithLp.ofLp_add, Pi.add_apply, ih]

private lemma mptForm_sum_left (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) {ι : Type*}
    (s : Finset ι) (f : ι → H10Vec mu Omega J) (q : H10Vec mu Omega J) :
    mptForm K xi (∑ i ∈ s, f i) q = ∑ i ∈ s, mptForm K xi (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← mptFormL_apply, ContinuousLinearMap.map_zero, zero_apply,
      Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← mptFormL_apply, map_add, add_apply, mptFormL_apply,
      mptFormL_apply, ih, Finset.sum_insert ha]

private lemma mptForm_sum_right (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) {ι : Type*}
    (s : Finset ι) (p : H10Vec mu Omega J) (g : ι → H10Vec mu Omega J) :
    mptForm K xi p (∑ i ∈ s, g i) = ∑ i ∈ s, mptForm K xi p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← mptFormL_apply, ContinuousLinearMap.map_zero, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← mptFormL_apply, map_add, mptFormL_apply, mptFormL_apply,
      ih, Finset.sum_insert ha]

private lemma mptPrecondForm_sum_left (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) {ι : Type*}
    (s : Finset ι) (f : ι → H10Vec mu Omega J) (q : H10Vec mu Omega J) :
    mptPrecondForm K xi (∑ i ∈ s, f i) q = ∑ i ∈ s, mptPrecondForm K xi (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← mptPrecondFormL_apply, ContinuousLinearMap.map_zero, zero_apply,
      Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← mptPrecondFormL_apply, map_add, add_apply,
      mptPrecondFormL_apply, mptPrecondFormL_apply, ih, Finset.sum_insert ha]

private lemma mptPrecondForm_sum_right (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) {ι : Type*}
    (s : Finset ι) (p : H10Vec mu Omega J) (g : ι → H10Vec mu Omega J) :
    mptPrecondForm K xi p (∑ i ∈ s, g i) = ∑ i ∈ s, mptPrecondForm K xi p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← mptPrecondFormL_apply, ContinuousLinearMap.map_zero, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← mptPrecondFormL_apply, map_add,
      mptPrecondFormL_apply, mptPrecondFormL_apply, ih, Finset.sum_insert ha]

private lemma mptForm_smul_left (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (r : ℝ)
    (p q : H10Vec mu Omega J) :
    mptForm K xi (r • p) q = r * mptForm K xi p q := by
  rw [← mptFormL_apply, map_smul, smul_apply, smul_eq_mul, mptFormL_apply]

private lemma mptForm_smul_right (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (r : ℝ)
    (p q : H10Vec mu Omega J) :
    mptForm K xi p (r • q) = r * mptForm K xi p q := by
  rw [← mptFormL_apply, map_smul, smul_eq_mul, mptFormL_apply]

private lemma mptPrecondForm_smul_left (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (r : ℝ)
    (p q : H10Vec mu Omega J) :
    mptPrecondForm K xi (r • p) q = r * mptPrecondForm K xi p q := by
  rw [← mptPrecondFormL_apply, map_smul, smul_apply, smul_eq_mul, mptPrecondFormL_apply]

private lemma mptPrecondForm_smul_right (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (r : ℝ)
    (p q : H10Vec mu Omega J) :
    mptPrecondForm K xi p (r • q) = r * mptPrecondForm K xi p q := by
  rw [← mptPrecondFormL_apply, map_smul, smul_eq_mul, mptPrecondFormL_apply]

/-- Bilinear `LinearMap` wrapper for `mptForm`. -/
def mptFormLM (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) :
    H10Vec mu Omega J →ₗ[ℝ] H10Vec mu Omega J →ₗ[ℝ] ℝ :=
  bilinLM (mptForm K xi)
    (fun u₁ u₂ v ↦ by simp only [← mptFormL_apply, map_add, add_apply])
    (fun r u v ↦ by simp only [← mptFormL_apply, map_smul, smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [← mptFormL_apply, map_add])
    (fun r u v ↦ by simp only [← mptFormL_apply, map_smul, smul_eq_mul])

@[simp, grind =]
theorem mptFormLM_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptFormLM K xi p q = mptForm K xi p q := by
  unfold mptFormLM; rfl

/-- Bilinear `LinearMap` wrapper for `mptPrecondForm`. -/
def mptPrecondFormLM (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) :
    H10Vec mu Omega J →ₗ[ℝ] H10Vec mu Omega J →ₗ[ℝ] ℝ :=
  bilinLM (mptPrecondForm K xi)
    (fun u₁ u₂ v ↦ by simp only [← mptPrecondFormL_apply, map_add, add_apply])
    (fun r u v ↦ by simp only [← mptPrecondFormL_apply, map_smul, smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [← mptPrecondFormL_apply, map_add])
    (fun r u v ↦ by simp only [← mptPrecondFormL_apply, map_smul, smul_eq_mul])

@[simp, grind =]
theorem mptPrecondFormLM_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (p q : H10Vec mu Omega J) :
    mptPrecondFormLM K xi p q = mptPrecondForm K xi p q := by
  unfold mptPrecondFormLM; rfl

/-- Bilinear `LinearMap` wrapper for `mptDiagForm`. -/
def mptDiagFormLM (Ktilde xitilde : Fin J → ℝ) :
    H10Vec mu Omega J →ₗ[ℝ] H10Vec mu Omega J →ₗ[ℝ] ℝ :=
  bilinLM (mptDiagForm Ktilde xitilde)
    (fun u₁ u₂ v ↦ by simp only [← mptDiagFormL_apply, map_add, add_apply])
    (fun r u v ↦ by simp only [← mptDiagFormL_apply, map_smul, smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [← mptDiagFormL_apply, map_add])
    (fun r u v ↦ by simp only [← mptDiagFormL_apply, map_smul, smul_eq_mul])

@[simp, grind =]
theorem mptDiagFormLM_apply (Ktilde xitilde : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiagFormLM Ktilde xitilde p q = mptDiagForm Ktilde xitilde p q := by
  unfold mptDiagFormLM; rfl

/-- Bilinear `LinearMap` wrapper for `mptTransformedForm`. -/
def mptTransformedFormLM (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) :
    H10Vec mu Omega J →ₗ[ℝ] H10Vec mu Omega J →ₗ[ℝ] ℝ :=
  bilinLM (mptTransformedForm K xi T)
    (fun u₁ u₂ v ↦ by simp only [← mptTransformedFormL_apply, map_add, add_apply])
    (fun r u v ↦ by simp only [← mptTransformedFormL_apply, map_smul, smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [← mptTransformedFormL_apply, map_add])
    (fun r u v ↦ by simp only [← mptTransformedFormL_apply, map_smul, smul_eq_mul])

@[simp, grind =]
theorem mptTransformedFormLM_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) (p q : H10Vec mu Omega J) :
    mptTransformedFormLM K xi T p q = mptTransformedForm K xi T p q := by
  unfold mptTransformedFormLM; rfl

end BilinearLMs

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}

/-- The open domain `⟨Ω, hmesh.isOpen⟩ : Opens (EuclideanSpace ℝ (Fin d))` associated with a
conforming mesh. -/
@[expose] def meshOpens (hmesh : IsConformingMesh Ω mesh σ Q) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Ω, hmesh.isOpen⟩

/-- Conforming homogeneous-Dirichlet Lagrange finite element submodule of degree `≤ k` vanishing on
all mesh boundary facets. -/
def zeroOnBoundaryScalarSubmodule (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Submodule ℝ (ConformingScalarFE hmesh k) :=
  zeroOnFacetsScalarSubmodule hmesh k (boundaryMeshFacets Ω mesh)

omit [NeZero d] in
/-- Membership in `zeroOnBoundaryScalarSubmodule hmesh k` holds iff the finite-element function
vanishes pointwise on `frontier Ω`. -/
theorem mem_zeroOnBoundaryScalarSubmodule_iff (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {q : ConformingScalarFE hmesh k} :
    q ∈ zeroOnBoundaryScalarSubmodule hmesh k ↔ ∀ x ∈ frontier Ω, q x = 0 := by
  refine ⟨fun hq x hx ↦ ?_, fun hq b hb x hx ↦ hq x ((mem_boundaryMeshFacets_iff.mp hb).2 hx)⟩
  rw [hmesh.frontier_eq] at hx
  rcases mem_iUnion₂.mp hx with ⟨T, hT, h⟩
  rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
  exact hq (T, i) (mem_boundaryMeshFacets_iff.mpr ⟨hT, hsub⟩) x hxF

/-- Canonical linear embedding of `zeroOnBoundaryScalarSubmodule hmesh k` into `W^{1,2}_0(Ω)`. -/
@[expose] def zeroBoundaryScalarToW1p0 (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    zeroOnBoundaryScalarSubmodule hmesh k →ₗ[ℝ] TauCeti.W1p0 volume (meshOpens hmesh) 2 where
  toFun q :=
    ⟨scalarFEToW1p hmesh q.1,
      scalarFEToW1p_mem_w1p0Submodule hmesh
        ((mem_zeroOnBoundaryScalarSubmodule_iff hmesh).mp q.2)⟩
  map_add' q₁ q₂ := Subtype.ext (map_add (scalarFEToW1p hmesh) q₁.1 q₂.1)
  map_smul' r q := Subtype.ext (map_smul (scalarFEToW1p hmesh) r q.1)

/-- Injectivity of the conforming Sobolev embedding `zeroBoundaryScalarToW1p0`. -/
theorem injective_zeroBoundaryScalarToW1p0 (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Function.Injective (zeroBoundaryScalarToW1p0 hmesh k) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hval : W1p.value (scalarFEToW1p hmesh q.1) = 0 := by
    have hcoe : (scalarFEToW1p hmesh q.1 : W1p volume (meshOpens hmesh) 2) = 0 :=
      congrArg Subtype.val hq
    rw [hcoe, ← W1p.valueL_apply, map_zero]
  have hae : (q.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] 0 :=
    (value_scalarFEToW1p_ae hmesh q.1).symm.trans (by
      filter_upwards [hval ▸ Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx; exact hx)
  have heq : EqOn (q.1 : EuclideanSpace ℝ (Fin d) → ℝ) 0 Ω :=
    Measure.eqOn_open_of_ae_eq hae hmesh.isOpen (q.1.continuousOn_closure.mono subset_closure)
      continuousOn_const
  exact Subtype.ext (ConformingFE.ext_iff_eqOn_domain.mpr heq)

/-- Canonical `J`-compartment finite-element embedding into `H10Vec`. -/
def feCompToH10Vec (hmesh : IsConformingMesh Ω mesh σ Q) (k J : ℕ) :
    (Fin J → zeroOnBoundaryScalarSubmodule hmesh k) →ₗ[ℝ]
      H10Vec volume (meshOpens hmesh) J where
  toFun u := WithLp.toLp 2 fun j ↦ zeroBoundaryScalarToW1p0 hmesh k (u j)
  map_add' _ _ := PiLp.ext fun _ ↦ by simp
  map_smul' _ _ := PiLp.ext fun _ ↦ by simp

@[simp, grind =]
theorem feCompToH10Vec_apply (hmesh : IsConformingMesh Ω mesh σ Q) (k J : ℕ)
    (u : Fin J → zeroOnBoundaryScalarSubmodule hmesh k) (j : Fin J) :
    feCompToH10Vec hmesh k J u j = zeroBoundaryScalarToW1p0 hmesh k (u j) := by
  unfold feCompToH10Vec; rfl

/-- Injectivity of the `J`-compartment finite-element embedding `feCompToH10Vec`. -/
theorem injective_feCompToH10Vec (hmesh : IsConformingMesh Ω mesh σ Q) (k J : ℕ) :
    Function.Injective (feCompToH10Vec hmesh k J) := by
  intro u v huv
  funext j
  have hj : feCompToH10Vec hmesh k J u j = feCompToH10Vec hmesh k J v j := by rw [huv]
  rw [feCompToH10Vec_apply, feCompToH10Vec_apply] at hj
  exact injective_zeroBoundaryScalarToW1p0 hmesh k hj

/-- Product finite-element basis indexed by `Fin J × Fin M` from a scalar finite-element family
`Φ : Fin M → zeroOnBoundaryScalarSubmodule hmesh k`. -/
def feSingleBasis (hmesh : IsConformingMesh Ω mesh σ Q) (k J : ℕ) {M : ℕ}
    (Φ : Fin M → zeroOnBoundaryScalarSubmodule hmesh k) :
    Fin J × Fin M → H10Vec volume (meshOpens hmesh) J :=
  fun jm ↦ feCompToH10Vec hmesh k J (Pi.single jm.1 (Φ jm.2))

/-- Unfolding identity for `feSingleBasis`. -/
theorem feSingleBasis_def (hmesh : IsConformingMesh Ω mesh σ Q) (k J : ℕ) {M : ℕ}
    (Φ : Fin M → zeroOnBoundaryScalarSubmodule hmesh k) (jm : Fin J × Fin M) :
    feSingleBasis hmesh k J Φ jm = feCompToH10Vec hmesh k J (Pi.single jm.1 (Φ jm.2)) := by
  unfold feSingleBasis; rfl

/-- Summation identity for a single-compartment linear combination of `feSingleBasis`. -/
theorem sum_feSingleBasis_eq (hmesh : IsConformingMesh Ω mesh σ Q) (k J : ℕ) {M : ℕ}
    (Φ : Fin M → zeroOnBoundaryScalarSubmodule hmesh k) (j₀ : Fin J) (c : Fin M → ℝ) :
    (∑ m : Fin M, c m • feSingleBasis hmesh k J Φ (j₀, m)) =
      feCompToH10Vec hmesh k J (Pi.single j₀ (∑ m : Fin M, c m • Φ m)) := by
  have hpre : feCompToH10Vec hmesh k J (∑ m : Fin M, c m • Pi.single j₀ (Φ m)) =
      ∑ m : Fin M, c m • feSingleBasis hmesh k J Φ (j₀, m) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, feSingleBasis_def]
  rw [← hpre]
  congr 1
  ext i
  by_cases hi : i = j₀ <;> simp [Finset.sum_apply, hi]

/-- Linear independence of `Φ` lifts to linear independence of the `J`-compartment product family
`feSingleBasis hmesh k J Φ`. -/
theorem linearIndependent_feSingleBasis (hmesh : IsConformingMesh Ω mesh σ Q) (k J : ℕ) {M : ℕ}
    {Φ : Fin M → zeroOnBoundaryScalarSubmodule hmesh k} (hΦ : LinearIndependent ℝ Φ) :
    LinearIndependent ℝ (feSingleBasis hmesh k J Φ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum jm
  have hsum_pre : feCompToH10Vec hmesh k J
      (∑ p : Fin J × Fin M, c p • Pi.single p.1 (Φ p.2)) = 0 := by
    rwa [map_sum, Finset.sum_congr rfl fun p _ ↦ map_smul _ _ _]
  have hzero := injective_feCompToH10Vec hmesh k J
    (hsum_pre.trans (map_zero (feCompToH10Vec hmesh k J)).symm)
  have hj0 := congrFun hzero jm.1
  rw [Finset.sum_apply, Fintype.sum_prod_type] at hj0
  have hrow : (∑ j : Fin J, ∑ m : Fin M, (c (j, m) • Pi.single j (Φ m)) jm.1) =
      ∑ m : Fin M, c (jm.1, m) • Φ m := by
    rw [Finset.sum_eq_single jm.1]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp
    · intro j _ hj; exact Finset.sum_eq_zero fun m _ ↦ by simp [hj]
    · intro hj; exact absurd (Finset.mem_univ jm.1) hj
  rw [hrow, Pi.zero_apply] at hj0
  exact Fintype.linearIndependent_iff.mp hΦ (fun m ↦ c (jm.1, m)) hj0 jm.2

/-- Kronecker block-transformation matrix `T \otimes I_M` acting on `Fin J × Fin M`. -/
def kronTransform {J : ℕ} (T : Matrix (Fin J) (Fin J) ℝ) (M : ℕ) :
    Matrix (Fin J × Fin M) (Fin J × Fin M) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then T p.1 q.1 else 0

@[simp, grind =]
theorem kronTransform_apply {J : ℕ} (T : Matrix (Fin J) (Fin J) ℝ) (M : ℕ)
    (p q : Fin J × Fin M) :
    kronTransform T M p q = if p.2 = q.2 then T p.1 q.1 else 0 := by
  unfold kronTransform; rfl

private def singleBasis {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} (J M : ℕ) (φ : Fin M → TauCeti.W1p0 mu Omega 2) :
    Fin J × Fin M → H10Vec mu Omega J :=
  fun jm ↦ WithLp.toLp 2 fun j ↦ if j = jm.1 then φ jm.2 else 0

private lemma singleBasis_apply_same {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {J M : ℕ} (φ : Fin M → TauCeti.W1p0 mu Omega 2)
    (r : Fin J × Fin M) :
    singleBasis J M φ r r.1 = φ r.2 := by
  change (WithLp.toLp 2 fun j ↦ if j = r.1 then φ r.2 else 0).ofLp r.1 = φ r.2
  simp

private lemma singleBasis_apply_ne {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {J M : ℕ} (φ : Fin M → TauCeti.W1p0 mu Omega 2)
    (r : Fin J × Fin M) {j : Fin J} (hj : j ≠ r.1) :
    singleBasis J M φ r j = 0 := by
  change (WithLp.toLp 2 fun j' ↦ if j' = r.1 then φ r.2 else 0).ofLp j = 0
  simp [hj]

private lemma mptTransformMap_singleBasis {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {J M : ℕ} (φ : Fin M → TauCeti.W1p0 mu Omega 2)
    (T : Matrix (Fin J) (Fin J) ℝ) (l : Fin J) (m : Fin M) :
    mptTransformMap T (singleBasis J M φ (l, m)) =
      ∑ j : Fin J, T j l • singleBasis J M φ (j, m) := by
  refine PiLp.ext fun j_out ↦ ?_
  have hsum : (∑ j : Fin J, T j l • singleBasis J M φ (j, m)) j_out =
      ∑ j : Fin J, T j l • (singleBasis J M φ (j, m)) j_out := by
    rw [h10Vec_sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ rfl
  change (mptTransformMap T (singleBasis J M φ (l, m))) j_out =
    (∑ j : Fin J, T j l • singleBasis J M φ (j, m)) j_out
  rw [mptTransformMap_apply, hsum]
  have hlhs : (∑ l' : Fin J, T j_out l' • (singleBasis J M φ (l, m)) l') = T j_out l • φ m := by
    rw [Finset.sum_eq_single l]
    · rw [singleBasis_apply_same]
    · intro l' _ hl'; rw [singleBasis_apply_ne φ (l, m) hl', smul_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hrhs : (∑ j : Fin J, T j l • (singleBasis J M φ (j, m)) j_out) = T j_out l • φ m := by
    rw [Finset.sum_eq_single j_out]
    · rw [singleBasis_apply_same]
    · intro j _ hj; rw [singleBasis_apply_ne φ (j, m) (Ne.symm hj), smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j_out) hj
  exact hlhs.trans hrhs.symm

private lemma singleBasis_mul_kron_apply {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {J M : ℕ}
    (φ : Fin M → TauCeti.W1p0 mu Omega 2) (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) (r q : Fin J × Fin M) :
    (Matrix.galerkinStiffness (mptFormLM (mu := mu) (Omega := Omega) K xi) (singleBasis J M φ) *
        kronTransform T M) r q =
      mptForm K xi (mptTransformMap T (singleBasis J M φ q)) (singleBasis J M φ r) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : (∑ l : Fin J, ∑ m' : Fin M,
      Matrix.galerkinStiffness
        (mptFormLM (mu := mu) (Omega := Omega) K xi) (singleBasis J M φ) r (l, m') *
        kronTransform T M (l, m') q) =
      ∑ l : Fin J, T l q.1 *
        mptForm K xi (singleBasis J M φ (l, q.2)) (singleBasis J M φ r) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single q.2]
    · have hent : Matrix.galerkinStiffness
          (mptFormLM (mu := mu) (Omega := Omega) K xi) (singleBasis J M φ) r (l, q.2) =
          mptForm K xi (singleBasis J M φ (l, q.2)) (singleBasis J M φ r) :=
        mptFormLM_apply (mu := mu) (Omega := Omega) K xi _ _
      rw [hent, kronTransform_apply]
      dsimp only
      split_ifs with h
      · exact mul_comm _ _
      · exact absurd rfl h
    · intro m' _ hm'
      rw [kronTransform_apply]
      dsimp only
      split_ifs with h
      · exact absurd h hm'
      · exact mul_zero _
    · intro hm'; exact absurd (Finset.mem_univ q.2) hm'
  rw [hsum, mptTransformMap_singleBasis, mptForm_sum_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mptForm_smul_left]

private lemma galerkinStiffness_singleBasis_congr {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {J M : ℕ}
    (φ : Fin M → TauCeti.W1p0 mu Omega 2) (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (T : Matrix (Fin J) (Fin J) ℝ) :
    (kronTransform T M)ᵀ *
        Matrix.galerkinStiffness
          (mptFormLM (mu := mu) (Omega := Omega) K xi) (singleBasis J M φ) *
        kronTransform T M =
      Matrix.galerkinStiffness
        (mptTransformedFormLM (mu := mu) (Omega := Omega) K xi T) (singleBasis J M φ) := by
  ext p q
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hterm : ∀ r : Fin J × Fin M,
      (kronTransform T M)ᵀ p r *
          (Matrix.galerkinStiffness
            (mptFormLM (mu := mu) (Omega := Omega) K xi) (singleBasis J M φ) *
            kronTransform T M) r q =
        (if r.2 = p.2 then T r.1 p.1 else 0) *
          mptForm K xi (mptTransformMap T (singleBasis J M φ q)) (singleBasis J M φ r) :=
    fun r ↦ by
      rw [Matrix.transpose_apply, kronTransform_apply, singleBasis_mul_kron_apply]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Fintype.sum_prod_type]
  have hleft : (∑ j : Fin J, ∑ m' : Fin M,
      (if m' = p.2 then T j p.1 else 0) *
        mptForm K xi (mptTransformMap T (singleBasis J M φ q))
          (singleBasis J M φ (j, m'))) =
      ∑ j : Fin J, T j p.1 *
        mptForm K xi (mptTransformMap T (singleBasis J M φ q))
          (singleBasis J M φ (j, p.2)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single p.2]
    · split_ifs with h
      · rfl
      · exact absurd rfl h
    · intro m' _ hm'
      split_ifs with h
      · exact absurd h hm'
      · exact zero_mul _
    · intro hm'; exact absurd (Finset.mem_univ p.2) hm'
  have hentAt : Matrix.galerkinStiffness
      (mptTransformedFormLM (mu := mu) (Omega := Omega) K xi T) (singleBasis J M φ) p q =
      mptTransformedForm K xi T (singleBasis J M φ q) (singleBasis J M φ p) :=
    mptTransformedFormLM_apply (mu := mu) (Omega := Omega) K xi T _ _
  rw [hleft, hentAt, mptTransformedForm_apply, mptTransformMap_singleBasis φ T p.1 p.2,
    mptForm_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mptForm_smul_right]

private lemma galerkinStiffness_singleBasis_blockDiag {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {J M : ℕ}
    (φ : Fin M → TauCeti.W1p0 mu Omega 2)
    {K Ktilde xitilde : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ}
    (hdiag : ∀ j, xi j j = 0)
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (p q : Fin J × Fin M) :
    Matrix.galerkinStiffness
        (mptTransformedFormLM (mu := mu) (Omega := Omega) K xi T) (singleBasis J M φ) p q =
      if p.1 = q.1 then
        Ktilde p.1 * ⟪W1p.gradient ((φ q.2 : W1p mu Omega 2)),
          W1p.gradient ((φ p.2 : W1p mu Omega 2))⟫_ℝ +
        xitilde p.1 * ⟪W1p.value ((φ q.2 : W1p mu Omega 2)),
          W1p.value ((φ p.2 : W1p mu Omega 2))⟫_ℝ
      else 0 := by
  have h1 : Matrix.galerkinStiffness
      (mptTransformedFormLM (mu := mu) (Omega := Omega) K xi T) (singleBasis J M φ) p q =
      mptTransformedForm K xi T (singleBasis J M φ q) (singleBasis J M φ p) :=
    mptTransformedFormLM_apply (mu := mu) (Omega := Omega) K xi T _ _
  rw [h1, mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET, mptDiagForm_apply]
  have hgrad0 : W1p.gradient (0 : W1p mu Omega 2) = 0 := by
    rw [← W1p.gradientL_apply, ContinuousLinearMap.map_zero]
  have hval0 : W1p.value (0 : W1p mu Omega 2) = 0 := by
    rw [← W1p.valueL_apply, ContinuousLinearMap.map_zero]
  split_ifs with hpq
  · rw [Finset.sum_eq_single p.1]
    · rw [singleBasis_apply_same, hpq, singleBasis_apply_same]
    · intro j _ hj
      have hjq : j ≠ q.1 := hpq ▸ hj
      rw [singleBasis_apply_ne φ q hjq, singleBasis_apply_ne φ p hj,
        ZeroMemClass.coe_zero, hgrad0, hval0,
        inner_zero_right, inner_zero_right, mul_zero, mul_zero, add_zero]
    · intro hp; exact absurd (Finset.mem_univ p.1) hp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjp : j = p.1
    · subst hjp
      rw [singleBasis_apply_ne φ q hpq, ZeroMemClass.coe_zero, hgrad0, hval0,
        inner_zero_left, inner_zero_left, mul_zero, mul_zero, add_zero]
    · rw [singleBasis_apply_ne φ p hjp, ZeroMemClass.coe_zero, hgrad0, hval0,
        inner_zero_right, inner_zero_right, mul_zero, mul_zero, add_zero]

private lemma feSingleBasis_eq_singleBasis (hmesh : IsConformingMesh Ω mesh σ Q) (k J : ℕ)
    {M : ℕ} (Φ : Fin M → zeroOnBoundaryScalarSubmodule hmesh k) :
    feSingleBasis hmesh k J Φ =
      singleBasis J M (fun m ↦ zeroBoundaryScalarToW1p0 hmesh k (Φ m)) := by
  funext jm
  refine PiLp.ext fun j ↦ ?_
  change zeroBoundaryScalarToW1p0 hmesh k
      (Pi.single (M := fun _ : Fin J ↦ zeroOnBoundaryScalarSubmodule hmesh k) jm.1 (Φ jm.2) j) =
    (WithLp.toLp 2 fun j' ↦
      if j' = jm.1 then zeroBoundaryScalarToW1p0 hmesh k (Φ jm.2) else 0).ofLp j
  by_cases h : j = jm.1
  · subst h; simp
  · simp [h]

/-- Action of `mptTransformMap T` on `feSingleBasis`:
`T (\Psi_{(l, m)}) = \sum_j T_{j l} \Psi_{(j, m)}`. -/
theorem mptTransformMap_feSingleBasis (hmesh : IsConformingMesh Ω mesh σ Q) (k J : ℕ) {M : ℕ}
    (Φ : Fin M → zeroOnBoundaryScalarSubmodule hmesh k) (T : Matrix (Fin J) (Fin J) ℝ)
    (l : Fin J) (m : Fin M) :
    mptTransformMap T (feSingleBasis hmesh k J Φ (l, m)) =
      ∑ j : Fin J, T j l • feSingleBasis hmesh k J Φ (j, m) := by
  rw [feSingleBasis_eq_singleBasis]
  exact mptTransformMap_singleBasis _ T l m

/-- Kronecker congruence of Galerkin stiffness matrices under `T \otimes I_M`:
`(T \otimes I_M)^T K_{a, \Psi} (T \otimes I_M) = K_{\tilde{a}, \Psi}`. -/
theorem galerkinStiffness_transformed_eq_congr (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) {J M : ℕ} (Φ : Fin M → zeroOnBoundaryScalarSubmodule hmesh k)
    (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (T : Matrix (Fin J) (Fin J) ℝ) :
    (kronTransform T M)ᵀ *
        Matrix.galerkinStiffness
          (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
          (feSingleBasis hmesh k J Φ) *
        kronTransform T M =
      Matrix.galerkinStiffness
        (mptTransformedFormLM (mu := volume) (Omega := meshOpens hmesh) K xi T)
        (feSingleBasis hmesh k J Φ) := by
  rw [feSingleBasis_eq_singleBasis]
  exact galerkinStiffness_singleBasis_congr _ K xi T

/-- Exact block-diagonal decoupling of the transformed Galerkin stiffness matrix across
compartments under simultaneous congruence diagonalization. -/
theorem galerkinStiffness_transformed_blockDiag (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) {J M : ℕ} (Φ : Fin M → zeroOnBoundaryScalarSubmodule hmesh k)
    {K Ktilde xitilde : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ}
    (hdiag : ∀ j, xi j j = 0)
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (p q : Fin J × Fin M) :
    Matrix.galerkinStiffness
        (mptTransformedFormLM (mu := volume) (Omega := meshOpens hmesh) K xi T)
        (feSingleBasis hmesh k J Φ) p q =
      if p.1 = q.1 then
        Ktilde p.1 * ⟪W1p.gradient ((zeroBoundaryScalarToW1p0 hmesh k (Φ q.2) :
            W1p volume (meshOpens hmesh) 2)),
          W1p.gradient ((zeroBoundaryScalarToW1p0 hmesh k (Φ p.2) :
            W1p volume (meshOpens hmesh) 2))⟫_ℝ +
        xitilde p.1 * ⟪W1p.value ((zeroBoundaryScalarToW1p0 hmesh k (Φ q.2) :
            W1p volume (meshOpens hmesh) 2)),
          W1p.value ((zeroBoundaryScalarToW1p0 hmesh k (Φ p.2) :
            W1p volume (meshOpens hmesh) 2))⟫_ℝ
      else 0 := by
  rw [feSingleBasis_eq_singleBasis]
  exact galerkinStiffness_singleBasis_blockDiag _ hdiag hTKT hTET p q

end GalerkinAndConditioning

/-! ### 2. Symmetric Preconditioning, Condition Number Bounds, and CG Convergence -/

section SymmPrecondAndSpectral

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Symmetrically preconditioned matrix `B^{-1/2} A B^{-1/2}` defined canonically using the matrix
inverse square root `(CFC.sqrt B)⁻¹`. -/
def symmPrecondMatrix (A B : Matrix I I ℝ) : Matrix I I ℝ :=
  (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹

/-- Unfolding identity for `symmPrecondMatrix`. -/
theorem symmPrecondMatrix_def (A B : Matrix I I ℝ) :
    symmPrecondMatrix A B = (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ := by
  unfold symmPrecondMatrix; rfl

private lemma isSymm_cfcSqrt_inv (B : Matrix I I ℝ) : ((CFC.sqrt B)⁻¹).IsSymm := by
  have hR_symm : (CFC.sqrt B).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR_symm.eq]

private lemma cfcSqrt_inv_mul_self_mul_inv {B : Matrix I I ℝ} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹ = 1 := by
  let R : Matrix I I ℝ := CFC.sqrt B
  have hR_unit : IsUnit R := hB.isStrictlyPositive.isUnit_cfcSqrt B
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  change R⁻¹ * B * R⁻¹ = 1
  rw [← hR_sq, ← Matrix.mul_assoc R⁻¹ R R, Matrix.nonsing_inv_mul R hR_det,
    Matrix.one_mul, Matrix.mul_nonsing_inv R hR_det]

/-- Exact congruence expression `Rᵀ * A * R` for `symmPrecondMatrix A B`. -/
theorem symmPrecondMatrix_eq_transpose_mul (A B : Matrix I I ℝ) :
    symmPrecondMatrix A B = ((CFC.sqrt B)⁻¹)ᵀ * A * (CFC.sqrt B)⁻¹ := by
  rw [symmPrecondMatrix_def, (isSymm_cfcSqrt_inv B).eq]

/-- Self-preconditioning yields the identity matrix: `symmPrecondMatrix B B = 1` for `B.PosDef`. -/
@[simp]
theorem symmPrecondMatrix_self_eq_one {B : Matrix I I ℝ} (hB : B.PosDef) :
    symmPrecondMatrix B B = 1 := by
  rw [symmPrecondMatrix_def]
  exact cfcSqrt_inv_mul_self_mul_inv hB

/-- Rayleigh-quotient transport between `symmPrecondMatrix A B` and `(A, B)`:
`y ⬝ᵥ y = c ⬝ᵥ (B *ᵥ c)` and `y ⬝ᵥ (symmPrecondMatrix A B *ᵥ y) = c ⬝ᵥ (A *ᵥ c)` for
`c = (CFC.sqrt B)⁻¹ *ᵥ y`. -/
theorem dotProduct_symmPrecondMatrix_mulVec {A B : Matrix I I ℝ} (hB : B.PosDef) (y : I → ℝ) :
    let c := (CFC.sqrt B)⁻¹ *ᵥ y
    y ⬝ᵥ y = c ⬝ᵥ (B *ᵥ c) ∧
      y ⬝ᵥ (symmPrecondMatrix A B *ᵥ y) = c ⬝ᵥ (A *ᵥ c) := by
  intro c
  have hR_symm : ((CFC.sqrt B)⁻¹).IsSymm := isSymm_cfcSqrt_inv B
  have hB1 : ((CFC.sqrt B)⁻¹)ᵀ * B * (CFC.sqrt B)⁻¹ = 1 := by
    rw [hR_symm.eq]
    exact cfcSqrt_inv_mul_self_mul_inv hB
  have hdot : ∀ M : Matrix I I ℝ,
      y ⬝ᵥ ((((CFC.sqrt B)⁻¹)ᵀ * M * (CFC.sqrt B)⁻¹) *ᵥ y) = c ⬝ᵥ (M *ᵥ c) := fun M ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  refine ⟨?_, ?_⟩
  · have h := hdot B
    rw [hB1, Matrix.one_mulVec] at h
    exact h
  · rw [symmPrecondMatrix_eq_transpose_mul]
    exact hdot A

/-- Positive definiteness of `symmPrecondMatrix A B` directly from `A.PosDef` and `B.PosDef`. -/
theorem posDef_symmPrecondMatrix_of_posDef {A B : Matrix I I ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (symmPrecondMatrix A B).PosDef := by
  have hR_unit : IsUnit (CFC.sqrt B) := hB.isStrictlyPositive.isUnit_cfcSqrt B
  have hR_inv_unit : IsUnit (CFC.sqrt B)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hR_unit
  have hS_symm : (symmPrecondMatrix A B).IsSymm := by
    rw [symmPrecondMatrix_eq_transpose_mul, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hA.isHermitian.isSymm.eq,
      Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS_symm)
    fun y hy ↦ ?_
  have hc_ne : (CFC.sqrt B)⁻¹ *ᵥ y ≠ 0 := fun hc0 ↦
    hy ((Matrix.mulVec_injective_iff_isUnit.mpr hR_inv_unit) (by simpa using hc0))
  rw [star_trivial, (dotProduct_symmPrecondMatrix_mulVec (A := A) hB y).2]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hc_ne

/-- Spectral condition number upper bound `\kappa_2(B^{-1/2} A B^{-1/2}) \le \beta / \alpha` from
two-sided Rayleigh equivalence `α B \le A \le β B`. -/
theorem spectralCond_symmPrecondMatrix_of_posDef_le [Nonempty I] {A B : Matrix I I ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {α β : ℝ} (hα : 0 < α)
    (hlo : ∀ c : I → ℝ, α * (c ⬝ᵥ (B *ᵥ c)) ≤ c ⬝ᵥ (A *ᵥ c))
    (hhi : ∀ c : I → ℝ, c ⬝ᵥ (A *ᵥ c) ≤ β * (c ⬝ᵥ (B *ᵥ c))) :
    (posDef_symmPrecondMatrix_of_posDef hA hB).spectralCond ≤ β / α :=
  (posDef_symmPrecondMatrix_of_posDef hA hB).spectralCond_le_of_rayleigh_bounds hα
    (fun y ↦ by
      obtain ⟨h1, h2⟩ := dotProduct_symmPrecondMatrix_mulVec (A := A) hB y
      rw [h1, h2]
      exact hlo ((CFC.sqrt B)⁻¹ *ᵥ y))
    (fun y ↦ by
      obtain ⟨h1, h2⟩ := dotProduct_symmPrecondMatrix_mulVec (A := A) hB y
      rw [h1, h2]
      exact hhi ((CFC.sqrt B)⁻¹ *ᵥ y))

/-- Chebyshev Conjugate Gradient energy-error convergence rate for `symmPrecondMatrix A B` under
two-sided spectral equivalence `α B \le A \le β B`. -/
theorem energyNorm_cgIterate_symmPrecondMatrix_le [Nonempty I] {A B : Matrix I I ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hlo : ∀ c : I → ℝ, α * (c ⬝ᵥ (B *ᵥ c)) ≤ c ⬝ᵥ (A *ᵥ c))
    (hhi : ∀ c : I → ℝ, c ⬝ᵥ (A *ᵥ c) ≤ β * (c ⬝ᵥ (B *ᵥ c)))
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let S := symmPrecondMatrix A B
    let x_star := S⁻¹.toEuclideanLin b
    let κ := β / α
    S.energyNorm (S.cgIterate b x₀ k - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * S.energyNorm (x₀ - x_star) := by
  have hS : (symmPrecondMatrix A B).PosDef := posDef_symmPrecondMatrix_of_posDef hA hB
  have hS_symm : (symmPrecondMatrix A B).IsSymm := hS.isHermitian.isSymm
  have hlo_y : α ≤ hS_symm.minEigenvalue :=
    hS_symm.le_minEigenvalue_of_forall_dotProduct_le fun y ↦ by
      obtain ⟨h1, h2⟩ := dotProduct_symmPrecondMatrix_mulVec (A := A) hB y
      rw [h1, h2]
      exact hlo ((CFC.sqrt B)⁻¹ *ᵥ y)
  have hhi_y : hS_symm.maxEigenvalue ≤ β :=
    hS_symm.maxEigenvalue_le_of_forall_le_dotProduct fun y ↦ by
      obtain ⟨h1, h2⟩ := dotProduct_symmPrecondMatrix_mulVec (A := A) hB y
      rw [h1, h2]
      exact hhi ((CFC.sqrt B)⁻¹ *ᵥ y)
  have heig : ∀ i : I, Matrix.IsHermitian.eigenvalues hS.isHermitian i ∈ Set.Icc α β :=
    fun i ↦ by
      have hmin_le : hS_symm.minEigenvalue ≤ Matrix.IsHermitian.eigenvalues hS.isHermitian i := by
        rw [Matrix.IsSymm.minEigenvalue_def]
        exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
      have hle_max : Matrix.IsHermitian.eigenvalues hS.isHermitian i ≤ hS_symm.maxEigenvalue := by
        rw [Matrix.IsSymm.maxEigenvalue_def]
        exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
      exact ⟨hlo_y.trans hmin_le, hle_max.trans hhi_y⟩
  exact Matrix.energyNorm_cgIterate_sub_le_chebyshev hS hα hαβ heig b x₀ k

end SymmPrecondAndSpectral

private lemma pos_of_isCoercive_ne_zero {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {J : ℕ}
    {B : H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ}
    {f : H10Vec mu Omega J → H10Vec mu Omega J → ℝ}
    (hB : IsCoercive B) (hf : ∀ p, B p p = f p p)
    {p : H10Vec mu Omega J} (hp : p ≠ 0) :
    0 < f p p := by
  obtain ⟨c, hc, hcoer⟩ := hB
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rw [← hf p]
  exact lt_of_lt_of_le (mul_pos (mul_pos hc hnorm_pos) hnorm_pos) (hcoer p)

section DiscreteMPTPreconditioning

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {J : ℕ}

private lemma mptDiagForm_sum_left (Ktilde xitilde : Fin J → ℝ) {ι : Type*}
    (s : Finset ι) (f : ι → H10Vec mu Omega J) (q : H10Vec mu Omega J) :
    mptDiagForm Ktilde xitilde (∑ i ∈ s, f i) q =
      ∑ i ∈ s, mptDiagForm Ktilde xitilde (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← mptDiagFormL_apply, ContinuousLinearMap.map_zero, zero_apply,
      Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← mptDiagFormL_apply, map_add, add_apply,
      mptDiagFormL_apply, mptDiagFormL_apply, ih, Finset.sum_insert ha]

private lemma mptDiagForm_sum_right (Ktilde xitilde : Fin J → ℝ) {ι : Type*}
    (s : Finset ι) (p : H10Vec mu Omega J) (g : ι → H10Vec mu Omega J) :
    mptDiagForm Ktilde xitilde p (∑ i ∈ s, g i) =
      ∑ i ∈ s, mptDiagForm Ktilde xitilde p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← mptDiagFormL_apply, ContinuousLinearMap.map_zero, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← mptDiagFormL_apply, map_add,
      mptDiagFormL_apply, mptDiagFormL_apply, ih, Finset.sum_insert ha]

/-- Quadratic form identity connecting the Galerkin matrix `galerkinStiffness (mptFormLM K xi) Ψ`
to `mptForm K xi` evaluated on the spanned FE field `∑ i, c i • Ψ i`. -/
theorem mptForm_quad {I : Type*} [Fintype I] (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (Ψ : I → H10Vec mu Omega J) (c : I → ℝ) :
    c ⬝ᵥ (Matrix.galerkinStiffness
        (mptFormLM (mu := mu) (Omega := Omega) K xi) Ψ *ᵥ c) =
      mptForm K xi (∑ i : I, c i • Ψ i) (∑ i : I, c i • Ψ i) := by
  have hL : c ⬝ᵥ (Matrix.galerkinStiffness
        (mptFormLM (mu := mu) (Omega := Omega) K xi) Ψ *ᵥ c) =
      ∑ i : I, ∑ j : I, c i * (c j * mptForm K xi (Ψ j) (Ψ i)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hent : Matrix.galerkinStiffness
        (mptFormLM (mu := mu) (Omega := Omega) K xi) Ψ i j =
        mptForm K xi (Ψ j) (Ψ i) :=
      mptFormLM_apply (mu := mu) (Omega := Omega) K xi (Ψ j) (Ψ i)
    rw [hent]; ring
  have hR : mptForm K xi (∑ j : I, c j • Ψ j) (∑ i : I, c i • Ψ i) =
      ∑ i : I, ∑ j : I, c i * (c j * mptForm K xi (Ψ j) (Ψ i)) := by
    rw [mptForm_sum_left]
    have hterm : ∀ j : I, mptForm K xi (c j • Ψ j) (∑ i : I, c i • Ψ i) =
        ∑ i : I, c i * (c j * mptForm K xi (Ψ j) (Ψ i)) := fun j ↦ by
      rw [mptForm_smul_left, mptForm_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mptForm_smul_right]; ring
    simp_rw [hterm]
    exact Finset.sum_comm
  exact hL.trans hR.symm

/-- Quadratic form identity connecting `galerkinStiffness (mptPrecondFormLM K xi) Ψ` to
`mptPrecondForm K xi`. -/
theorem mptPrecondForm_quad {I : Type*} [Fintype I] (K : Fin J → ℝ)
    (xi : Fin J → Fin J → ℝ) (Ψ : I → H10Vec mu Omega J) (c : I → ℝ) :
    c ⬝ᵥ (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := mu) (Omega := Omega) K xi) Ψ *ᵥ c) =
      mptPrecondForm K xi (∑ i : I, c i • Ψ i) (∑ i : I, c i • Ψ i) := by
  have hL : c ⬝ᵥ (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := mu) (Omega := Omega) K xi) Ψ *ᵥ c) =
      ∑ i : I, ∑ j : I, c i * (c j * mptPrecondForm K xi (Ψ j) (Ψ i)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hent : Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := mu) (Omega := Omega) K xi) Ψ i j =
        mptPrecondForm K xi (Ψ j) (Ψ i) :=
      mptPrecondFormLM_apply (mu := mu) (Omega := Omega) K xi (Ψ j) (Ψ i)
    rw [hent]; ring
  have hR : mptPrecondForm K xi (∑ j : I, c j • Ψ j) (∑ i : I, c i • Ψ i) =
      ∑ i : I, ∑ j : I, c i * (c j * mptPrecondForm K xi (Ψ j) (Ψ i)) := by
    rw [mptPrecondForm_sum_left]
    have hterm : ∀ j : I, mptPrecondForm K xi (c j • Ψ j) (∑ i : I, c i • Ψ i) =
        ∑ i : I, c i * (c j * mptPrecondForm K xi (Ψ j) (Ψ i)) := fun j ↦ by
      rw [mptPrecondForm_smul_left, mptPrecondForm_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mptPrecondForm_smul_right]; ring
    simp_rw [hterm]
    exact Finset.sum_comm
  exact hL.trans hR.symm

/-- Quadratic form identity connecting `galerkinStiffness (mptDiagFormLM Ktilde xitilde) Ψ` to
`mptDiagForm Ktilde xitilde`. -/
theorem mptDiagForm_quad {I : Type*} [Fintype I] (Ktilde xitilde : Fin J → ℝ)
    (Ψ : I → H10Vec mu Omega J) (c : I → ℝ) :
    c ⬝ᵥ (Matrix.galerkinStiffness
        (mptDiagFormLM (mu := mu) (Omega := Omega) Ktilde xitilde) Ψ *ᵥ c) =
      mptDiagForm Ktilde xitilde (∑ i : I, c i • Ψ i) (∑ i : I, c i • Ψ i) := by
  have hL : c ⬝ᵥ (Matrix.galerkinStiffness
        (mptDiagFormLM (mu := mu) (Omega := Omega) Ktilde xitilde) Ψ *ᵥ c) =
      ∑ i : I, ∑ j : I, c i * (c j * mptDiagForm Ktilde xitilde (Ψ j) (Ψ i)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hent : Matrix.galerkinStiffness
        (mptDiagFormLM (mu := mu) (Omega := Omega) Ktilde xitilde) Ψ i j =
        mptDiagForm Ktilde xitilde (Ψ j) (Ψ i) :=
      mptDiagFormLM_apply (mu := mu) (Omega := Omega) Ktilde xitilde (Ψ j) (Ψ i)
    rw [hent]; ring
  have hR : mptDiagForm Ktilde xitilde (∑ j : I, c j • Ψ j) (∑ i : I, c i • Ψ i) =
      ∑ i : I, ∑ j : I, c i * (c j * mptDiagForm Ktilde xitilde (Ψ j) (Ψ i)) := by
    rw [mptDiagForm_sum_left]
    have hterm : ∀ j : I,
        mptDiagForm Ktilde xitilde (c j • Ψ j) (∑ i : I, c i • Ψ i) =
        ∑ i : I, c i * (c j * mptDiagForm Ktilde xitilde (Ψ j) (Ψ i)) := fun j ↦ by
      rw [← mptDiagFormL_apply, map_smul, smul_apply, smul_eq_mul, mptDiagFormL_apply,
        mptDiagForm_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mptDiagFormL_apply, map_smul, smul_eq_mul, mptDiagFormL_apply]; ring
    simp_rw [hterm]
    exact Finset.sum_comm
  exact hL.trans hR.symm

private lemma mptFormLM_symm {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hxi_symm : ∀ j i, xi j i = xi i j) (p q : H10Vec mu Omega J) :
    mptFormLM (mu := mu) (Omega := Omega) K xi p q =
      mptFormLM (mu := mu) (Omega := Omega) K xi q p :=
  mptForm_comm K hxi_symm p q

/-- Positive definiteness of the Galerkin stiffness matrix `K_{a, \Psi}` for any linearly
independent family `\Psi : I → H10Vec` on a Poincaré domain. -/
theorem posDef_mptStiffness {I : Type*} [Finite I] {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    {P : ℝ} (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j)
    (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖)
    {Ψ : I → H10Vec mu Omega J} (hΨ : LinearIndependent ℝ Ψ) :
    (Matrix.galerkinStiffness
      (mptFormLM (mu := mu) (Omega := Omega) K xi) Ψ).PosDef := by
  classical
  cases nonempty_fintype I
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_galerkinStiffness Ψ fun u v ↦ mptFormLM_symm hxi_symm u v))
    fun d hd ↦ ?_
  rw [star_trivial, mptForm_quad]
  exact pos_of_isCoercive_ne_zero (isCoercive_mptFormL_of_poincare hK hxi_symm hxi_nonneg hP)
    (fun p ↦ mptFormL_apply K xi p p)
    (fun h0 ↦ hd (funext fun i ↦ Fintype.linearIndependent_iff.mp hΨ d h0 i))

/-- Positive definiteness of the standard block-diagonal preconditioner Galerkin matrix
`B_h = K_{\mathcal{B}, \Psi}` for any linearly independent family `\Psi : I → H10Vec`. -/
theorem posDef_mptPrecond {I : Type*} [Finite I] {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    {P : ℝ} (hK : ∀ j, 0 < K j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖)
    {Ψ : I → H10Vec mu Omega J} (hΨ : LinearIndependent ℝ Ψ) :
    (Matrix.galerkinStiffness
      (mptPrecondFormLM (mu := mu) (Omega := Omega) K xi) Ψ).PosDef := by
  classical
  cases nonempty_fintype I
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_galerkinStiffness Ψ fun u v ↦ mptPrecondForm_comm K xi u v))
    fun d hd ↦ ?_
  rw [star_trivial, mptPrecondForm_quad]
  exact pos_of_isCoercive_ne_zero (isCoercive_mptPrecondFormL_of_poincare hK hxi_nonneg hP)
    (fun p ↦ mptPrecondFormL_apply K xi p p)
    (fun h0 ↦ hd (funext fun i ↦ Fintype.linearIndependent_iff.mp hΨ d h0 i))

/-- Positive definiteness of the decoupled diagonal Galerkin matrix
`K_{\tilde{\mathcal{B}}, \Psi}` for any linearly independent family `\Psi : I → H10Vec` when
`\tilde{K}_j > 0` and `\tilde{\xi}_j \ge 0`. -/
theorem posDef_mptDiagStiffness {I : Type*} [Finite I] {Ktilde xitilde : Fin J → ℝ} {P : ℝ}
    (hKtilde : ∀ j, 0 < Ktilde j) (hxitilde : ∀ j, 0 ≤ xitilde j)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖)
    {Ψ : I → H10Vec mu Omega J} (hΨ : LinearIndependent ℝ Ψ) :
    (Matrix.galerkinStiffness
      (mptDiagFormLM (mu := mu) (Omega := Omega) Ktilde xitilde) Ψ).PosDef := by
  classical
  cases nonempty_fintype I
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_galerkinStiffness Ψ fun u v ↦ mptDiagForm_comm Ktilde xitilde u v))
    fun d hd ↦ ?_
  rw [star_trivial, mptDiagForm_quad]
  exact pos_of_isCoercive_ne_zero (isCoercive_mptDiagFormL_of_poincare hKtilde hxitilde hP)
    (fun p ↦ mptDiagFormL_apply Ktilde xitilde p p)
    (fun h0 ↦ hd (funext fun i ↦ Fintype.linearIndependent_iff.mp hΨ d h0 i))

/-- Sharp parameter-dependent condition number upper bound for the standard block-diagonal
preconditioner `\mathcal{B}` on any conforming Galerkin subspace (`\beta = 2` and `\beta = J + 1`):
`\kappa_2(B_h^{-1/2} A_h B_h^{-1/2}) \le 2 / \alpha` (`\le (J + 1) / \alpha`). -/
theorem spectralCond_mptStandardPrecond_le [NeZero J] {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {P : ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hxi_pos : ∀ j : Fin J, 0 < ∑ i : Fin J, xi j i) (hP_pos : 0 < P)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖)
    {Ψ : I → H10Vec mu Omega J} (hΨ : LinearIndependent ℝ Ψ) :
    let COmega := P⁻¹ ^ 2
    let alpha := (1 / 2 : ℝ) * min 1
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ COmega * K j / ∑ i : Fin J, xi j i)
    let Ah := Matrix.galerkinStiffness
      (mptFormLM (mu := mu) (Omega := Omega) K xi) Ψ
    let Bh := Matrix.galerkinStiffness
      (mptPrecondFormLM (mu := mu) (Omega := Omega) K xi) Ψ
    let hAh : Ah.PosDef := posDef_mptStiffness hK hxi_symm hxi_nonneg hP hΨ
    let hBh : Bh.PosDef := posDef_mptPrecond hK hxi_nonneg hP hΨ
    (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond ≤ 2 / alpha ∧
      (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond ≤ ((J : ℝ) + 1) / alpha := by
  intro COmega alpha Ah Bh hAh hBh
  have hratio_pos : ∀ j : Fin J, 0 < COmega * K j / ∑ i : Fin J, xi j i := fun j ↦
    div_pos (mul_pos (pow_pos (inv_pos.mpr hP_pos) 2) (hK j)) (hxi_pos j)
  have hα : 0 < alpha := mul_pos (by norm_num)
    (lt_min one_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hratio_pos j))
  have hlo : ∀ c : I → ℝ, alpha * (c ⬝ᵥ (Bh *ᵥ c)) ≤ c ⬝ᵥ (Ah *ᵥ c) := fun c ↦ by
    change alpha * (c ⬝ᵥ (Matrix.galerkinStiffness (mptPrecondFormLM K xi) Ψ *ᵥ c)) ≤
      c ⬝ᵥ (Matrix.galerkinStiffness (mptFormLM K xi) Ψ *ᵥ c)
    rw [mptForm_quad, mptPrecondForm_quad, ← mptPrecondNormSq_def]
    exact (mptPrecondNormSq_coercivity_explicit hK hxi_symm hxi_nonneg hxi_pos hP_pos hP
      (∑ i : I, c i • Ψ i)).2.2
  have hhi2 : ∀ c : I → ℝ, c ⬝ᵥ (Ah *ᵥ c) ≤ 2 * (c ⬝ᵥ (Bh *ᵥ c)) := fun c ↦ by
    change c ⬝ᵥ (Matrix.galerkinStiffness (mptFormLM K xi) Ψ *ᵥ c) ≤
      2 * (c ⬝ᵥ (Matrix.galerkinStiffness (mptPrecondFormLM K xi) Ψ *ᵥ c))
    rw [mptForm_quad, mptPrecondForm_quad, ← mptPrecondNormSq_def]
    have hcont := abs_mptForm_le_two_mul_mptPrecondNorm (fun j ↦ (hK j).le) hxi_symm hxi_nonneg
      (∑ i : I, c i • Ψ i) (∑ i : I, c i • Ψ i)
    rw [mul_assoc, ← sq, sq_mptPrecondNorm (fun j ↦ (hK j).le) hxi_nonneg] at hcont
    exact (le_abs_self _).trans hcont
  have hcond2 := spectralCond_symmPrecondMatrix_of_posDef_le hAh hBh hα hlo hhi2
  have hJ1 : (2 : ℝ) ≤ (J : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne J)
    linarith
  exact ⟨hcond2, hcond2.trans (div_le_div_of_nonneg_right hJ1 hα.le)⟩

/-- Lower bound on the standard preconditioned spectral condition number `\kappa_2(B_h^{-1/2} A_h
B_h^{-1/2})` from any pair of test coefficient vectors `c₁, c_eq` (`c_eq ≠ 0`, `c₁ ≠ 0`). -/
theorem spectralCond_symmPrecondMatrix_of_posDef_ge_of_vectors {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I]
    {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c₁ c_eq : I → ℝ} (hc₁ : c₁ ≠ 0) (hceq : c_eq ≠ 0)
    (h1_ge : c₁ ⬝ᵥ (B *ᵥ c₁) ≤ c₁ ⬝ᵥ (A *ᵥ c₁)) :
    (c_eq ⬝ᵥ (B *ᵥ c_eq)) / (c_eq ⬝ᵥ (A *ᵥ c_eq)) ≤
      (posDef_symmPrecondMatrix_of_posDef hA hB).spectralCond := by
  let S := symmPrecondMatrix A B
  let hS := posDef_symmPrecondMatrix_of_posDef hA hB
  let y₁ : I → ℝ := CFC.sqrt B *ᵥ c₁
  let y_eq : I → ℝ := CFC.sqrt B *ᵥ c_eq
  have hR_unit : IsUnit (CFC.sqrt B) := hB.isStrictlyPositive.isUnit_cfcSqrt B
  have hR_det : IsUnit (CFC.sqrt B).det := (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
  have hinv_c : ∀ v : I → ℝ, (CFC.sqrt B)⁻¹ *ᵥ (CFC.sqrt B *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR_det, Matrix.one_mulVec]
  have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ by
    have h0' := congrArg ((CFC.sqrt B)⁻¹ *ᵥ ·) h0
    rw [hinv_c c₁, Matrix.mulVec_zero] at h0'
    exact hc₁ h0'
  have hyeq_ne : y_eq ≠ 0 := fun h0 ↦ by
    have h0' := congrArg ((CFC.sqrt B)⁻¹ *ᵥ ·) h0
    rw [hinv_c c_eq, Matrix.mulVec_zero] at h0'
    exact hceq h0'
  have hy₁_pos : 0 < y₁ ⬝ᵥ y₁ := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y₁)).mpr hy₁_ne
  have hyeq_pos : 0 < y_eq ⬝ᵥ y_eq := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y_eq)).mpr hyeq_ne
  obtain ⟨h1B, h1A⟩ := dotProduct_symmPrecondMatrix_mulVec (A := A) hB y₁
  obtain ⟨heqB, heqA⟩ := dotProduct_symmPrecondMatrix_mulVec (A := A) hB y_eq
  rw [hinv_c c₁] at h1B h1A
  rw [hinv_c c_eq] at heqB heqA
  have hmax_ge : 1 ≤ hS.isHermitian.isSymm.maxEigenvalue := by
    have hhi := hS.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul y₁
    have hge : y₁ ⬝ᵥ y₁ ≤ y₁ ⬝ᵥ (S *ᵥ y₁) := by rw [h1B, h1A]; exact h1_ge
    exact le_of_mul_le_mul_right (by linarith) hy₁_pos
  have hmin_pos : 0 < hS.isHermitian.isSymm.minEigenvalue := hS.isSymm_minEigenvalue_pos
  have hmin_le : hS.isHermitian.isSymm.minEigenvalue ≤
      (c_eq ⬝ᵥ (A *ᵥ c_eq)) / (c_eq ⬝ᵥ (B *ᵥ c_eq)) := by
    have hlo_y := hS.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le y_eq
    rw [← heqA, ← heqB]
    exact (le_div_iff₀ hyeq_pos).mpr hlo_y
  rw [Matrix.PosDef.spectralCond_def]
  calc (c_eq ⬝ᵥ (B *ᵥ c_eq)) / (c_eq ⬝ᵥ (A *ᵥ c_eq))
      = 1 / ((c_eq ⬝ᵥ (A *ᵥ c_eq)) / (c_eq ⬝ᵥ (B *ᵥ c_eq))) := by rw [one_div_div]
    _ ≤ 1 / hS.isHermitian.isSymm.minEigenvalue :=
        one_div_le_one_div_of_le hmin_pos hmin_le
    _ ≤ hS.isHermitian.isSymm.maxEigenvalue / hS.isHermitian.isSymm.minEigenvalue :=
        div_le_div_of_nonneg_right hmax_ge hmin_pos.le

/-- Exact equality of the transformed Galerkin stiffness matrix `\tilde{A}_h` and the decoupled
preconditioner matrix `\tilde{B}_h` under simultaneous congruence diagonalization. -/
theorem galerkinStiffness_mptTransformedForm_eq_mptDiagForm
    {I : Type*} {K Ktilde xitilde : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    {T : Matrix (Fin J) (Fin J) ℝ}
    (hdiag : ∀ j, xi j j = 0)
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (Ψ : I → H10Vec mu Omega J) :
    Matrix.galerkinStiffness
        (mptTransformedFormLM (mu := mu) (Omega := Omega) K xi T) Ψ =
      Matrix.galerkinStiffness
        (mptDiagFormLM (mu := mu) (Omega := Omega) Ktilde xitilde) Ψ := by
  ext i j
  simp only [Matrix.galerkinStiffness_apply, mptTransformedFormLM_apply, mptDiagFormLM_apply]
  exact mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET (Ψ j) (Ψ i)

/-- **Exact unit conditioning of the transformed preconditioned system**:
`\tilde{B}_h^{-1/2} \tilde{A}_h \tilde{B}_h^{-1/2} = I`, with spectral condition number
`\kappa_2 = 1` completely independent of `K`, `\xi`, `J`, `\Omega`, and the mesh discretization. -/
theorem spectralCond_mptTransformedPrecond_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I]
    {K Ktilde xitilde : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {T : Matrix (Fin J) (Fin J) ℝ}
    {P : ℝ} (hdiag : ∀ j, xi j j = 0)
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (hKtilde : ∀ j, 0 < Ktilde j) (hxitilde : ∀ j, 0 ≤ xitilde j)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖)
    {Ψ : I → H10Vec mu Omega J} (hΨ : LinearIndependent ℝ Ψ) :
    let Atilde := Matrix.galerkinStiffness
      (mptTransformedFormLM (mu := mu) (Omega := Omega) K xi T) Ψ
    let Btilde := Matrix.galerkinStiffness
      (mptDiagFormLM (mu := mu) (Omega := Omega) Ktilde xitilde) Ψ
    let hBtilde : Btilde.PosDef := posDef_mptDiagStiffness hKtilde hxitilde hP hΨ
    let hAtilde : Atilde.PosDef := by
      dsimp only [Atilde]
      rw [galerkinStiffness_mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET Ψ]
      exact hBtilde
    symmPrecondMatrix Atilde Btilde = 1 ∧
      (posDef_symmPrecondMatrix_of_posDef hAtilde hBtilde).spectralCond = 1 ∧
      (∀ (b x₀ : EuclideanSpace ℝ I) {k : ℕ}, 1 ≤ k →
        (symmPrecondMatrix Atilde Btilde).cgIterate b x₀ k =
          (symmPrecondMatrix Atilde Btilde)⁻¹.toEuclideanLin b) := by
  intro Atilde Btilde hBtilde hAtilde
  have hAB : Atilde = Btilde :=
    galerkinStiffness_mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET Ψ
  have heq : symmPrecondMatrix Atilde Btilde = 1 := by
    rw [hAB]
    exact symmPrecondMatrix_self_eq_one hBtilde
  have hcond : (posDef_symmPrecondMatrix_of_posDef hAtilde hBtilde).spectralCond = 1 := by
    refine le_antisymm ?_ (posDef_symmPrecondMatrix_of_posDef hAtilde hBtilde).one_le_spectralCond
    have hlo : ∀ c : I → ℝ, 1 * (c ⬝ᵥ (Btilde *ᵥ c)) ≤ c ⬝ᵥ (Atilde *ᵥ c) := fun c ↦ by
      rw [hAB, one_mul]
    have hhi : ∀ c : I → ℝ, c ⬝ᵥ (Atilde *ᵥ c) ≤ 1 * (c ⬝ᵥ (Btilde *ᵥ c)) := fun c ↦ by
      rw [hAB, one_mul]
    simpa only [div_one] using
      spectralCond_symmPrecondMatrix_of_posDef_le hAtilde hBtilde one_pos hlo hhi
  refine ⟨heq, hcond, fun b x₀ k hk ↦ ?_⟩
  have hS_pos : (symmPrecondMatrix Atilde Btilde).PosDef :=
    posDef_symmPrecondMatrix_of_posDef hAtilde hBtilde
  have hlo : ∀ c : I → ℝ, 1 * (c ⬝ᵥ (Btilde *ᵥ c)) ≤ c ⬝ᵥ (Atilde *ᵥ c) := fun c ↦ by
    rw [hAB, one_mul]
  have hhi : ∀ c : I → ℝ, c ⬝ᵥ (Atilde *ᵥ c) ≤ 1 * (c ⬝ᵥ (Btilde *ᵥ c)) := fun c ↦ by
    rw [hAB, one_mul]
  have hcg := energyNorm_cgIterate_symmPrecondMatrix_le hAtilde hBtilde one_pos le_rfl hlo hhi
    b x₀ k
  dsimp only at hcg
  rw [div_self one_ne_zero, Real.sqrt_one, sub_self, zero_div, zero_pow (by omega : k ≠ 0),
    mul_zero, zero_mul] at hcg
  have hnorm0 : Matrix.energyNorm (symmPrecondMatrix Atilde Btilde)
      ((symmPrecondMatrix Atilde Btilde).cgIterate b x₀ k -
        (symmPrecondMatrix Atilde Btilde)⁻¹.toEuclideanLin b) = 0 :=
    le_antisymm hcg (Matrix.energyNorm_nonneg _ _)
  exact sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hS_pos).mp hnorm0)

end DiscreteMPTPreconditioning

section GeneralBlowupBound

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}

private lemma feSingleBasis_sum_single (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {J M : ℕ} (Φ : Module.Basis (Fin M) ℝ (zeroOnBoundaryScalarSubmodule hmesh k))
    (φ₀ : zeroOnBoundaryScalarSubmodule hmesh k) (j₀ : Fin J) :
    (∑ m : Fin M, Φ.repr φ₀ m • feSingleBasis hmesh k J Φ (j₀, m)) =
      feCompToH10Vec hmesh k J (Pi.single j₀ φ₀) := by
  refine (sum_feSingleBasis_eq hmesh k J Φ j₀ (fun m ↦ Φ.repr φ₀ m)).trans ?_
  rw [Φ.sum_repr φ₀]

private lemma feSingleBasis_sum_c1 (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {J M : ℕ} (Φ : Module.Basis (Fin M) ℝ (zeroOnBoundaryScalarSubmodule hmesh k))
    (φ₀ : zeroOnBoundaryScalarSubmodule hmesh k) (j0 : Fin J) :
    (∑ p : Fin J × Fin M, (if p.1 = j0 then Φ.repr φ₀ p.2 else 0) •
        feSingleBasis hmesh k J Φ p) =
      feCompToH10Vec hmesh k J (Pi.single j0 φ₀) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : Fin J,
      (∑ m, (if j = j0 then Φ.repr φ₀ m else 0) • feSingleBasis hmesh k J Φ (j, m)) =
        if j = j0 then feCompToH10Vec hmesh k J (Pi.single j0 φ₀) else 0 := fun j ↦ by
    by_cases hj : j = j0
    · subst hj
      simp only [↓reduceIte, feSingleBasis_sum_single]
    · simp only [hj, ↓reduceIte, zero_smul, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma mptPrecondForm_eq_mptForm_of_single
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {J : ℕ} (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (hdiag : ∀ j, xi j j = 0) (j0 : Fin J) (p₁ : H10Vec mu Omega J)
    (hp₁_ne : ∀ j : Fin J, j ≠ j0 → p₁ j = 0) :
    mptPrecondForm K xi p₁ p₁ = mptForm K xi p₁ p₁ := by
  have hval0 : W1p.value (0 : W1p mu Omega 2) = 0 := by
    rw [← W1p.valueL_apply, ContinuousLinearMap.map_zero]
  rw [mptPrecondForm_apply, Finset.sum_add_distrib, mptForm_apply, mptDiffusionForm_apply,
    mptExchangeForm_apply]
  congr 1
  have hL : (∑ j : Fin J, (∑ i : Fin J, xi j i) *
      ⟪W1p.value (p₁ j : W1p mu Omega 2), W1p.value (p₁ j : W1p mu Omega 2)⟫_ℝ) =
      (∑ i : Fin J, xi j0 i) *
        ⟪W1p.value (p₁ j0 : W1p mu Omega 2), W1p.value (p₁ j0 : W1p mu Omega 2)⟫_ℝ :=
    Finset.sum_eq_single j0
      (fun j _ hj ↦ by rw [hp₁_ne j hj, ZeroMemClass.coe_zero, hval0, inner_zero_left, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j0) h)
  have hR : (∑ j : Fin J, ∑ i : Fin J, xi j i *
      ⟪W1p.value (p₁ j : W1p mu Omega 2) - W1p.value (p₁ i : W1p mu Omega 2),
        W1p.value (p₁ j : W1p mu Omega 2)⟫_ℝ) =
      (∑ i : Fin J, xi j0 i) *
        ⟪W1p.value (p₁ j0 : W1p mu Omega 2), W1p.value (p₁ j0 : W1p mu Omega 2)⟫_ℝ := by
    rw [Finset.sum_eq_single j0]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hself0 : xi j0 j0 * ⟪W1p.value (p₁ j0 : W1p mu Omega 2) -
          W1p.value (p₁ j0 : W1p mu Omega 2),
          W1p.value (p₁ j0 : W1p mu Omega 2)⟫_ℝ = 0 := by
        rw [sub_self, inner_zero_left, mul_zero]
      have hsum_erase : (∑ i ∈ Finset.univ.erase j0, xi j0 i *
          ⟪W1p.value (p₁ j0 : W1p mu Omega 2) - W1p.value (p₁ i : W1p mu Omega 2),
            W1p.value (p₁ j0 : W1p mu Omega 2)⟫_ℝ) =
          ∑ i ∈ Finset.univ.erase j0, xi j0 i *
            ⟪W1p.value (p₁ j0 : W1p mu Omega 2),
              W1p.value (p₁ j0 : W1p mu Omega 2)⟫_ℝ :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hp₁_ne i (Finset.ne_of_mem_erase hi), ZeroMemClass.coe_zero, hval0, sub_zero]
      rw [hself0, zero_add, hsum_erase, ← Finset.sum_mul,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j0), hdiag j0, zero_add]
    · intro j _ hj
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [hp₁_ne j hj, ZeroMemClass.coe_zero, hval0, inner_zero_right, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j0) h
  exact hL.trans hR.symm

private lemma feSingleBasis_blowup_h1_eq (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {J M : ℕ} (hJ : 2 ≤ J) (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (hdiag : ∀ j, xi j j = 0)
    (Φ : Module.Basis (Fin M) ℝ (zeroOnBoundaryScalarSubmodule hmesh k))
    (φ₀ : zeroOnBoundaryScalarSubmodule hmesh k) :
    let j0 : Fin J := ⟨0, by omega⟩
    let c₁ : Fin J × Fin M → ℝ := fun jm ↦ if jm.1 = j0 then Φ.repr φ₀ jm.2 else 0
    c₁ ⬝ᵥ (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
        (feSingleBasis hmesh k J Φ) *ᵥ c₁) =
      c₁ ⬝ᵥ (Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
        (feSingleBasis hmesh k J Φ) *ᵥ c₁) := by
  intro j0 c₁
  let p₁ : H10Vec volume (meshOpens hmesh) J := feCompToH10Vec hmesh k J (Pi.single j0 φ₀)
  have hp₁_ne : ∀ j : Fin J, j ≠ j0 → p₁ j = 0 := fun j hj ↦ by
    change feCompToH10Vec hmesh k J (Pi.single j0 φ₀) j = 0
    rw [feCompToH10Vec_apply, Pi.single_eq_of_ne hj, map_zero]
  rw [mptPrecondForm_quad, mptForm_quad, feSingleBasis_sum_c1 hmesh k Φ φ₀ j0]
  exact mptPrecondForm_eq_mptForm_of_single K xi hdiag j0 p₁ hp₁_ne

private lemma feSingleBasis_sum_diag (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {J M : ℕ} (Φ : Module.Basis (Fin M) ℝ (zeroOnBoundaryScalarSubmodule hmesh k))
    (φ₀ : zeroOnBoundaryScalarSubmodule hmesh k) :
    (∑ p : Fin J × Fin M, Φ.repr φ₀ p.2 • feSingleBasis hmesh k J Φ p) =
      feCompToH10Vec hmesh k J (fun _ ↦ φ₀) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun j _ ↦ feSingleBasis_sum_single hmesh k Φ φ₀ j, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma feSingleBasis_blowup_A_eq (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {J M : ℕ} (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (Φ : Module.Basis (Fin M) ℝ (zeroOnBoundaryScalarSubmodule hmesh k))
    (φ₀ : zeroOnBoundaryScalarSubmodule hmesh k) :
    let wφ := zeroBoundaryScalarToW1p0 hmesh k φ₀
    let c_eq : Fin J × Fin M → ℝ := fun jm ↦ Φ.repr φ₀ jm.2
    c_eq ⬝ᵥ (Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
        (feSingleBasis hmesh k J Φ) *ᵥ c_eq) =
      (∑ j : Fin J, K j) * ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 := by
  intro wφ c_eq
  let p_eq : H10Vec volume (meshOpens hmesh) J := feCompToH10Vec hmesh k J (fun _ ↦ φ₀)
  have hpj : ∀ j : Fin J, p_eq j = wφ := fun j ↦ feCompToH10Vec_apply hmesh k J (fun _ ↦ φ₀) j
  rw [mptForm_quad, feSingleBasis_sum_diag]
  change mptForm K xi p_eq p_eq = _
  rw [mptForm_apply, mptDiffusionForm_self, mptExchangeForm_apply]
  have hexch0 : (∑ j : Fin J, ∑ i : Fin J, xi j i *
      ⟪W1p.value (p_eq j : W1p volume (meshOpens hmesh) 2) -
        W1p.value (p_eq i : W1p volume (meshOpens hmesh) 2),
        W1p.value (p_eq j : W1p volume (meshOpens hmesh) 2)⟫_ℝ) = 0 := by
    simp [hpj]
  rw [hexch0, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpj j]

private lemma feSingleBasis_blowup_B_eq (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {J M : ℕ} (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (Φ : Module.Basis (Fin M) ℝ (zeroOnBoundaryScalarSubmodule hmesh k))
    (φ₀ : zeroOnBoundaryScalarSubmodule hmesh k) :
    let wφ := zeroBoundaryScalarToW1p0 hmesh k φ₀
    let c_eq : Fin J × Fin M → ℝ := fun jm ↦ Φ.repr φ₀ jm.2
    c_eq ⬝ᵥ (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
        (feSingleBasis hmesh k J Φ) *ᵥ c_eq) =
      (∑ j : Fin J, K j) * ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 +
      (∑ j : Fin J, ∑ i : Fin J, xi j i) *
        ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 := by
  intro wφ c_eq
  let p_eq : H10Vec volume (meshOpens hmesh) J := feCompToH10Vec hmesh k J (fun _ ↦ φ₀)
  have hpj : ∀ j : Fin J, p_eq j = wφ := fun j ↦ feCompToH10Vec_apply hmesh k J (fun _ ↦ φ₀) j
  rw [mptPrecondForm_quad, feSingleBasis_sum_diag]
  change mptPrecondForm K xi p_eq p_eq = _
  rw [mptPrecondForm_apply, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_self_eq_norm_sq, hpj j]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_self_eq_norm_sq, hpj j]

private lemma div_blowup_ineq {S V G xi01 B A : ℝ} (hS : 0 < S) (hG : 0 < G)
    (hA : A = S * G) (hB : S * G + xi01 * V ≤ B) :
    1 + (xi01 / S) * (V / G) ≤ B / A := by
  have hSG : 0 < S * G := mul_pos hS hG
  calc 1 + (xi01 / S) * (V / G)
      = (S * G) / (S * G) + (xi01 * V) / (S * G) := by
        rw [div_self hSG.ne', div_mul_div_comm]
    _ = (S * G + xi01 * V) / (S * G) := (add_div _ _ _).symm
    _ ≤ B / A := by rw [hA]; exact div_le_div_of_nonneg_right hB hSG.le

/-- **General conforming-FEM standard preconditioner lower bound**: for any conforming mesh,
any basis `Φ` of `V_{h,0}`, any nonzero test element `φ₀ ∈ V_{h,0}`, positive permeabilities `K`,
and symmetric nonnegative exchange rates `xi` with `xi j j = 0`, the standard preconditioned matrix
condition number satisfies `1 + ((ξ_{01} + ξ_{10}) / ∑ K_j) * ‖φ₀‖² / ‖∇φ₀‖² ≤ κ_2`. -/
theorem feSingleBasis_blowup_lower_bound (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {J M : ℕ} (hJ : 2 ≤ J) [NeZero J] [NeZero M]
    (K : Fin J → ℝ) (hK : ∀ j, 0 < K j)
    (xi : Fin J → Fin J → ℝ) (hnn : ∀ j i, 0 ≤ xi j i) (hdiag : ∀ j, xi j j = 0)
    (Φ : Module.Basis (Fin M) ℝ (zeroOnBoundaryScalarSubmodule hmesh k))
    (φ₀ : zeroOnBoundaryScalarSubmodule hmesh k) (hφ₀ : φ₀ ≠ 0)
    (hgrad_pos : 0 < ‖W1p.gradient ((zeroBoundaryScalarToW1p0 hmesh k φ₀ :
      W1p0 volume (meshOpens hmesh) 2) : W1p volume (meshOpens hmesh) 2)‖)
    (hAh : (Matrix.galerkinStiffness
      (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
      (feSingleBasis hmesh k J Φ)).PosDef)
    (hBh : (Matrix.galerkinStiffness
      (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
      (feSingleBasis hmesh k J Φ)).PosDef) :
    let wφ := zeroBoundaryScalarToW1p0 hmesh k φ₀
    let ratio := ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 /
      ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2
    1 + ((xi ⟨0, by omega⟩ ⟨1, by omega⟩ + xi ⟨1, by omega⟩ ⟨0, by omega⟩) /
        ∑ j : Fin J, K j) * ratio ≤
      (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond := by
  intro wφ ratio
  have hd_hat_sum : ∑ m, Φ.repr φ₀ m • Φ m = φ₀ := Φ.sum_repr φ₀
  have hd_hat_ne : Φ.repr φ₀ ≠ 0 := fun h0 ↦ hφ₀ <| by
    rw [← hd_hat_sum]
    exact Finset.sum_eq_zero fun m _ ↦ by simp [h0]
  let j0 : Fin J := ⟨0, by omega⟩
  let j1 : Fin J := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h ↦ zero_ne_one (congrArg Fin.val h)
  let c₁ : Fin J × Fin M → ℝ := fun jm ↦ if jm.1 = j0 then Φ.repr φ₀ jm.2 else 0
  let c_eq : Fin J × Fin M → ℝ := fun jm ↦ Φ.repr φ₀ jm.2
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hd_hat_ne <| DFunLike.ext' <| funext fun m ↦ by
    have := congrFun h0 (j0, m); simpa [c₁] using this
  have hceq_ne : c_eq ≠ 0 := fun h0 ↦ hd_hat_ne <| DFunLike.ext' <| funext fun m ↦ by
    have := congrFun h0 (j0, m); simpa [c_eq] using this
  have h1_eq := feSingleBasis_blowup_h1_eq hmesh k hJ K xi hdiag Φ φ₀
  have hA_eq := feSingleBasis_blowup_A_eq hmesh k K xi Φ φ₀
  have hB_eq := feSingleBasis_blowup_B_eq hmesh k K xi Φ φ₀
  have hxi_ge : xi j0 j1 + xi j1 j0 ≤ ∑ j : Fin J, ∑ i : Fin J, xi j i := by
    calc xi j0 j1 + xi j1 j0
        ≤ (∑ i : Fin J, xi j0 i) + ∑ i : Fin J, xi j1 i :=
          add_le_add (Finset.single_le_sum (fun i _ ↦ hnn j0 i) (Finset.mem_univ j1))
            (Finset.single_le_sum (fun i _ ↦ hnn j1 i) (Finset.mem_univ j0))
      _ = ∑ j ∈ ({j0, j1} : Finset (Fin J)), ∑ i : Fin J, xi j i := by
          rw [Finset.sum_pair hj01]
      _ ≤ ∑ j : Fin J, ∑ i : Fin J, xi j i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
            Finset.sum_nonneg fun i _ ↦ hnn j i
  have hKsum_pos : 0 < ∑ j : Fin J, K j :=
    Finset.sum_pos (fun j _ ↦ hK j) Finset.univ_nonempty
  have hlower_ratio := spectralCond_symmPrecondMatrix_of_posDef_ge_of_vectors hAh hBh hc₁_ne
    hceq_ne h1_eq.le
  have hnum_ge : (∑ j : Fin J, K j) *
        ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 +
        (xi j0 j1 + xi j1 j0) * ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 ≤
      c_eq ⬝ᵥ (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
        (feSingleBasis hmesh k J Φ) *ᵥ c_eq) := by
    rw [hB_eq]
    have hmul := mul_le_mul_of_nonneg_right hxi_ge
      (sq_nonneg ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖)
    linarith
  exact (div_blowup_ineq hKsum_pos (sq_pos_of_pos hgrad_pos) hA_eq hnum_ge).trans hlower_ratio

end GeneralBlowupBound

end Papers.arxiv_2003_09633

end
