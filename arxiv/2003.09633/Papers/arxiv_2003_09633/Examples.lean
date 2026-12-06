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

public import Papers.arxiv_2003_09633.Discretization

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosDef

/-!
# Unit-Square `uniformTriMesh` (`N \ge 2`) Discretization, Blow-Up, and Network Witnesses

This module instantiates the continuous and conforming `P_1` Galerkin theory on the unit square
`\Omega = (0, 1)^2` triangulated by `uniformTriMesh N` for arbitrary `N \ge 2`:

1. **Rescaled Courant nodal hat finite element (`N \ge 2`)**: `courantHatScaledFun`,
   `courantHatScaledFun_mem_lagrange`, `courantHatScaledScalarFE`, and nontriviality of the
   homogeneous-Dirichlet `P_k` space `zeroOnBoundaryScalarSubmodule` on `uniformTriMesh N` for
   every `N \ge 2` and `k \ge 1`.
2. **Full `P_1` Dirichlet standard preconditioner blow-up**:
   `tendsto_spectralCond_mptStandardPrecond_uniformTriMesh_atTop`, proving an explicit linear
   lower bound in `\xi_{0 \leftarrow 1} = t` and divergence to `+\infty` for every `N \ge 2` and
   `J \ge 2`.
3. **Joint intended-domain witnesses (`J = 2` and `J = 3`)**:
   `unitSquare_twoNet_preconditioning_witness` (`K = (1, 10^{-6})`, `\xi = 10^6`, proving
   `\kappa_2^{\mathrm{std}} > 1950` vs `\kappa_2^{\mathrm{trans}} = 1` and 1-step CG
   convergence) and `unitSquare_threeNet_preconditioning_witness` (`K = (1, 10^{-2}, 10^{-4})`,
   `\xi_{01} = 1`, `\xi_{02} = 10^{-2}`, `\xi_{12} = 10^6`).

## Main declarations

* `Papers.arxiv_2003_09633.courantHatScaledFun`, `courantHatScaledScalarFE`,
  `nontrivial_zeroOnBoundaryScalarSubmodule_uniformTriMesh`.
* `Papers.arxiv_2003_09633.unitSquareP1Basis`, `unitSquareP1Psi`, `unitSquare_poincare`.
* `Papers.arxiv_2003_09633.tendsto_spectralCond_mptStandardPrecond_uniformTriMesh_atTop`.
* `Papers.arxiv_2003_09633.unitSquare_twoNet_preconditioning_witness`,
  `Papers.arxiv_2003_09633.unitSquare_threeNet_preconditioning_witness`.

## Source correspondence

* `MPT-preconditioning.tex`, Section 2 (Example 1) and Section 4 (Example 3, Example 4).

## Formalization notes

None (the diffusion-block sign discrepancy after Eq. (3) is documented in `WeakForm.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2003_09633

open MeasureTheory Set Filter TopologicalSpace TauCeti FiniteElement
open FiniteElement.TaylorHood PaperLib.FiniteElement.TaylorHood
open scoped Distributions ENNReal Gradient InnerProductSpace Laplacian Matrix MatrixOrder
open scoped RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

private lemma scaled_mem_polyFunSubmodule {k : ℕ} (c : ℝ) {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) :
    (fun x : Vec2 ↦ p (c • x)) ∈ Module.polyFunSubmodule Vec2 k := by
  obtain ⟨q, hq, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  rw [MvPolynomial.mem_restrictTotalDegree] at hq
  let f : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i ↦ MvPolynomial.C c * MvPolynomial.X i
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.aeval f q, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    have hqsum : MvPolynomial.aeval f q =
        ∑ s ∈ q.support, MvPolynomial.C (q.coeff s) * s.prod fun i e ↦ f i ^ e := by
      conv_lhs => rw [q.as_sum]
      simp only [map_sum, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod, map_pow]
    rw [hqsum]
    refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
    have hs_deg : s.degree ≤ k := (MvPolynomial.le_totalDegree hs).trans hq
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ s.support, (f i ^ s i).totalDegree
        ≤ ∑ i ∈ s.support, s i * (f i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ i ∈ s.support, s i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ ?_
          exact (MvPolynomial.totalDegree_mul _ _).trans <| by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact (MvPolynomial.totalDegree_X i).le
      _ = s.degree := by
          simp only [mul_one, Finsupp.degree_eq_sum]
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
            Finsupp.notMem_support_iff.mp hi
      _ ≤ k := hs_deg
  · rw [hpq (c • x)]
    have hev : (fun i : Fin 2 ↦ MvPolynomial.eval x.ofLp (f i)) = (c • x).ofLp := by
      ext i; simp [f, PiLp.smul_apply, smul_eq_mul]
    rw [← hev]
    conv_rhs =>
      rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp only [MvPolynomial.aeval_eq_eval]

/-- Rescaled Courant nodal hat function `\varphi_{(1/N, 1/N)}(x) = \varphi_{(1/2, 1/2)}((N/2) x)` on
the uniform `N \times N` triangular mesh (`N \ge 2`). -/
def courantHatScaledFun (N : ℕ) (x : Vec2) : ℝ :=
  courantHatUnitSquare2Fun (((N : ℝ) / 2) • x)

/-- Unfolding identity for `courantHatScaledFun`. -/
theorem courantHatScaledFun_def (N : ℕ) (x : Vec2) :
    courantHatScaledFun N x = courantHatUnitSquare2Fun (((N : ℝ) / 2) • x) := by
  unfold courantHatScaledFun; rfl

/-- Continuity of the rescaled Courant nodal hat function `courantHatScaledFun N`. -/
theorem continuous_courantHatScaledFun (N : ℕ) : Continuous (courantHatScaledFun N) :=
  continuous_courantHatUnitSquare2Fun.comp (continuous_const_smul _)

private lemma courantHatUnitSquare2Fun_eq_zero_of_outside {y : Vec2}
    (hy : y 0 ≤ 0 ∨ 1 ≤ y 0 ∨ y 1 ≤ 0 ∨ 1 ≤ y 1) :
    courantHatUnitSquare2Fun y = 0 := by
  rw [courantHatUnitSquare2Fun_def, max_eq_left]
  rcases hy with h | h | h | h
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      (by linarith)))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      (by linarith)))

/-- Membership of `courantHatScaledFun N` in `lagrangeSimplexSubmodule unitSquareOpen
(uniformTriMesh N hN) k` for every `N \ge 2` and `k \ge 1`. -/
theorem courantHatScaledFun_mem_lagrange {N : ℕ} (hN2 : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    courantHatScaledFun N ∈
      lagrangeSimplexSubmodule unitSquareOpen (uniformTriMesh N (by omega)) k := by
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨(continuous_courantHatScaledFun N).continuousOn, fun T hT ↦ ?_⟩
  obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff hN).mp hT
  · by_cases hij : i.1 < 2 ∧ j.1 < 2
    · let i' : Fin 2 := ⟨i.1, hij.1⟩
      let j' : Fin 2 := ⟨j.1, hij.2⟩
      obtain ⟨p, hp_mem, hp_eq⟩ := (courantHatUnitSquare2_mem_lagrange k hk).2
        (lowerTri 2 (by norm_num) i' j') (lowerTri_mem_uniformTriMesh (by norm_num) i' j')
      refine ⟨fun x ↦ p (((N : ℝ) / 2) • x), scaled_mem_polyFunSubmodule ((N : ℝ) / 2) hp_mem,
        fun x hx ↦ ?_⟩
      obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ := (mem_lowerTri_closedInterior_iff hN i j x).mp hx
      have hy_mem : ((N : ℝ) / 2) • x ∈ (lowerTri 2 (by norm_num) i' j').closedInterior := by
        rw [mem_lowerTri_closedInterior_iff (by norm_num) i' j']
        simp only [PiLp.smul_apply, smul_eq_mul, i', j']
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · calc ((i.1 : ℝ) / 2) = (N / 2) * ((i.1 : ℝ) / N) := by field_simp [hNpos.ne']
            _ ≤ (N / 2) * x 0 := mul_le_mul_of_nonneg_left hx0l (by positivity)
        · calc (N / 2) * x 0 ≤ (N / 2) * (((i.1 : ℝ) + 1) / N) :=
              mul_le_mul_of_nonneg_left hx0u (by positivity)
            _ = ((i.1 : ℝ) + 1) / 2 := by field_simp [hNpos.ne']
        · calc ((j.1 : ℝ) / 2) = (N / 2) * ((j.1 : ℝ) / N) := by field_simp [hNpos.ne']
            _ ≤ (N / 2) * x 1 := mul_le_mul_of_nonneg_left hx1l (by positivity)
        · calc (N / 2) * x 1 ≤ (N / 2) * (((j.1 : ℝ) + 1) / N) :=
              mul_le_mul_of_nonneg_left hx1u (by positivity)
            _ = ((j.1 : ℝ) + 1) / 2 := by field_simp [hNpos.ne']
        · have hsub : (N / 2) * (x 1 - (j.1 : ℝ) / N) ≤ (N / 2) * (x 0 - (i.1 : ℝ) / N) :=
            mul_le_mul_of_nonneg_left hdiag (by positivity)
          have hl : (N / 2) * x 1 - (j.1 : ℝ) / 2 = (N / 2) * (x 1 - (j.1 : ℝ) / N) := by
            field_simp [hNpos.ne']
          have hr : (N / 2) * x 0 - (i.1 : ℝ) / 2 = (N / 2) * (x 0 - (i.1 : ℝ) / N) := by
            field_simp [hNpos.ne']
          linarith
      exact hp_eq hy_mem
    · refine ⟨0, Submodule.zero_mem _, fun x hx ↦ ?_⟩
      obtain ⟨hx0l, _, hx1l, _, _⟩ := (mem_lowerTri_closedInterior_iff hN i j x).mp hx
      have hge : 2 ≤ i.1 ∨ 2 ≤ j.1 := by omega
      rw [courantHatScaledFun_def]
      refine courantHatUnitSquare2Fun_eq_zero_of_outside ?_
      rcases hge with hi | hj
      · right; left
        have hi2 : (2 : ℝ) ≤ i.1 := by exact_mod_cast hi
        calc (1 : ℝ) = (N / 2) * (2 / N) := by field_simp [hNpos.ne']
          _ ≤ (N / 2) * ((i.1 : ℝ) / N) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi2 hNpos.le) (by positivity)
          _ ≤ ((N : ℝ) / 2) * x 0 := mul_le_mul_of_nonneg_left hx0l (by positivity)
      · right; right; right
        have hj2 : (2 : ℝ) ≤ j.1 := by exact_mod_cast hj
        calc (1 : ℝ) = (N / 2) * (2 / N) := by field_simp [hNpos.ne']
          _ ≤ (N / 2) * ((j.1 : ℝ) / N) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hj2 hNpos.le) (by positivity)
          _ ≤ ((N : ℝ) / 2) * x 1 := mul_le_mul_of_nonneg_left hx1l (by positivity)
  · by_cases hij : i.1 < 2 ∧ j.1 < 2
    · let i' : Fin 2 := ⟨i.1, hij.1⟩
      let j' : Fin 2 := ⟨j.1, hij.2⟩
      obtain ⟨p, hp_mem, hp_eq⟩ := (courantHatUnitSquare2_mem_lagrange k hk).2
        (upperTri 2 (by norm_num) i' j') (upperTri_mem_uniformTriMesh (by norm_num) i' j')
      refine ⟨fun x ↦ p (((N : ℝ) / 2) • x), scaled_mem_polyFunSubmodule ((N : ℝ) / 2) hp_mem,
        fun x hx ↦ ?_⟩
      obtain ⟨hx0l, hx0u, hx1l, hx1u, hdiag⟩ := (mem_upperTri_closedInterior_iff hN i j x).mp hx
      have hy_mem : ((N : ℝ) / 2) • x ∈ (upperTri 2 (by norm_num) i' j').closedInterior := by
        rw [mem_upperTri_closedInterior_iff (by norm_num) i' j']
        simp only [PiLp.smul_apply, smul_eq_mul, i', j']
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · calc ((i.1 : ℝ) / 2) = (N / 2) * ((i.1 : ℝ) / N) := by field_simp [hNpos.ne']
            _ ≤ (N / 2) * x 0 := mul_le_mul_of_nonneg_left hx0l (by positivity)
        · calc (N / 2) * x 0 ≤ (N / 2) * (((i.1 : ℝ) + 1) / N) :=
              mul_le_mul_of_nonneg_left hx0u (by positivity)
            _ = ((i.1 : ℝ) + 1) / 2 := by field_simp [hNpos.ne']
        · calc ((j.1 : ℝ) / 2) = (N / 2) * ((j.1 : ℝ) / N) := by field_simp [hNpos.ne']
            _ ≤ (N / 2) * x 1 := mul_le_mul_of_nonneg_left hx1l (by positivity)
        · calc (N / 2) * x 1 ≤ (N / 2) * (((j.1 : ℝ) + 1) / N) :=
              mul_le_mul_of_nonneg_left hx1u (by positivity)
            _ = ((j.1 : ℝ) + 1) / 2 := by field_simp [hNpos.ne']
        · have hsub : (N / 2) * (x 0 - (i.1 : ℝ) / N) ≤ (N / 2) * (x 1 - (j.1 : ℝ) / N) :=
            mul_le_mul_of_nonneg_left hdiag (by positivity)
          have hl : (N / 2) * x 0 - (i.1 : ℝ) / 2 = (N / 2) * (x 0 - (i.1 : ℝ) / N) := by
            field_simp [hNpos.ne']
          have hr : (N / 2) * x 1 - (j.1 : ℝ) / 2 = (N / 2) * (x 1 - (j.1 : ℝ) / N) := by
            field_simp [hNpos.ne']
          linarith
      exact hp_eq hy_mem
    · refine ⟨0, Submodule.zero_mem _, fun x hx ↦ ?_⟩
      obtain ⟨hx0l, _, hx1l, _, _⟩ := (mem_upperTri_closedInterior_iff hN i j x).mp hx
      have hge : 2 ≤ i.1 ∨ 2 ≤ j.1 := by omega
      rw [courantHatScaledFun_def]
      refine courantHatUnitSquare2Fun_eq_zero_of_outside ?_
      rcases hge with hi | hj
      · right; left
        have hi2 : (2 : ℝ) ≤ i.1 := by exact_mod_cast hi
        calc (1 : ℝ) = (N / 2) * (2 / N) := by field_simp [hNpos.ne']
          _ ≤ (N / 2) * ((i.1 : ℝ) / N) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi2 hNpos.le) (by positivity)
          _ ≤ ((N : ℝ) / 2) * x 0 := mul_le_mul_of_nonneg_left hx0l (by positivity)
      · right; right; right
        have hj2 : (2 : ℝ) ≤ j.1 := by exact_mod_cast hj
        calc (1 : ℝ) = (N / 2) * (2 / N) := by field_simp [hNpos.ne']
          _ ≤ (N / 2) * ((j.1 : ℝ) / N) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hj2 hNpos.le) (by positivity)
          _ ≤ ((N : ℝ) / 2) * x 1 := mul_le_mul_of_nonneg_left hx1l (by positivity)

/-- Rescaled Courant nodal hat finite element function in `zeroOnBoundaryScalarSubmodule` on the
`N \times N` uniform unit-square triangulation (`N \ge 2`, `k \ge 1`). -/
def courantHatScaledScalarFE {N : ℕ} (hN2 : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    zeroOnBoundaryScalarSubmodule (isConformingMesh_uniformTriMesh N (by omega)) k :=
  ⟨toConformingScalarFE (isConformingMesh_uniformTriMesh N (by omega))
      ⟨courantHatScaledFun N, courantHatScaledFun_mem_lagrange hN2 hk⟩,
    (mem_zeroOnBoundaryScalarSubmodule_iff _).mpr fun x hx ↦ by
      have hcl : x ∈ closure unitSquareOpen := frontier_subset_closure hx
      rw [toConformingScalarFE_apply_of_mem_closure _ _ hcl]
      dsimp only
      rw [courantHatScaledFun_def]
      change x ∈ unitSquareBoundary at hx
      rw [mem_unitSquareBoundary_iff] at hx
      have hNge : (1 : ℝ) ≤ (N : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      refine courantHatUnitSquare2Fun_eq_zero_of_outside ?_
      rcases hx.2 with hx0 | hx0 | hx1 | hx1
      · left; simp [PiLp.smul_apply, hx0]
      · right; left; simp [PiLp.smul_apply, hx0, hNge]
      · right; right; left; simp [PiLp.smul_apply, hx1]
      · right; right; right; simp [PiLp.smul_apply, hx1, hNge]⟩

/-- The rescaled Courant nodal hat finite element function is nonzero (`value(1/N, 1/N) = 1`). -/
theorem courantHatScaledScalarFE_ne_zero {N : ℕ} (hN2 : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    courantHatScaledScalarFE hN2 hk ≠ 0 := by
  intro h0
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmem : vec2 ((1 : ℝ) / N) ((1 : ℝ) / N) ∈ closure unitSquareOpen := by
    rw [closure_unitSquareOpen, mem_unitSquareClosed_iff, vec2_zero, vec2_one]
    have hle : (1 : ℝ) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast (by omega : 1 ≤ N))
    exact ⟨⟨by positivity, hle⟩, ⟨by positivity, hle⟩⟩
  have hval := congrArg
    (fun q : zeroOnBoundaryScalarSubmodule (isConformingMesh_uniformTriMesh N hN) k ↦
      q.1 (vec2 ((1 : ℝ) / N) ((1 : ℝ) / N))) h0
  have h1 : (courantHatScaledScalarFE hN2 hk).1 (vec2 ((1 : ℝ) / N) ((1 : ℝ) / N)) = 1 := by
    change toConformingScalarFE (isConformingMesh_uniformTriMesh N hN) _
      (vec2 ((1 : ℝ) / N) ((1 : ℝ) / N)) = 1
    rw [toConformingScalarFE_apply_of_mem_closure _ _ hmem]
    dsimp only
    rw [courantHatScaledFun_def]
    have hvec : ((N : ℝ) / 2) • vec2 ((1 : ℝ) / N) ((1 : ℝ) / N) = vec2 (1 / 2) (1 / 2) := by
      rw [vec2_smul]
      congr 1 <;> field_simp [hNpos.ne']
    rw [hvec, courantHatUnitSquare2Fun_def]
    norm_num
  rw [h1] at hval
  exact one_ne_zero hval

/-- Nontriviality of the conforming homogeneous-Dirichlet `P_k` space on `unitSquareOpen` with
`uniformTriMesh N` for every `N \ge 2` and `k \ge 1`. -/
theorem nontrivial_zeroOnBoundaryScalarSubmodule_uniformTriMesh {N : ℕ} (hN2 : 2 ≤ N)
    {k : ℕ} (hk : 1 ≤ k) :
    Nontrivial (zeroOnBoundaryScalarSubmodule (isConformingMesh_uniformTriMesh N (by omega)) k) :=
  ⟨⟨courantHatScaledScalarFE hN2 hk, 0, courantHatScaledScalarFE_ne_zero hN2 hk⟩⟩

/-- Canonical full `P_1` Dirichlet finite element basis on `(0, 1)^2` with `uniformTriMesh N`. -/
def unitSquareP1Basis (N : ℕ) (hN : 0 < N) :
    Module.Basis (Fin (Module.finrank ℝ
      (zeroOnBoundaryScalarSubmodule (isConformingMesh_uniformTriMesh N hN) 1))) ℝ
      (zeroOnBoundaryScalarSubmodule (isConformingMesh_uniformTriMesh N hN) 1) :=
  Module.finBasis ℝ (zeroOnBoundaryScalarSubmodule (isConformingMesh_uniformTriMesh N hN) 1)

/-- Full `P_1` `J`-compartment Dirichlet product basis on `(0, 1)^2` with `uniformTriMesh N`. -/
def unitSquareP1Psi (N : ℕ) (hN : 0 < N) (J : ℕ) :
    Fin J × Fin (Module.finrank ℝ
      (zeroOnBoundaryScalarSubmodule (isConformingMesh_uniformTriMesh N hN) 1)) →
      H10Vec volume (meshOpens (isConformingMesh_uniformTriMesh N hN)) J :=
  feSingleBasis (isConformingMesh_uniformTriMesh N hN) 1 J (unitSquareP1Basis N hN)

/-- Linear independence of the full `P_1` `J`-compartment Dirichlet product basis
`unitSquareP1Psi N hN J`. -/
theorem linearIndependent_unitSquareP1Psi (N : ℕ) (hN : 0 < N) (J : ℕ) :
    LinearIndependent ℝ (unitSquareP1Psi N hN J) :=
  linearIndependent_feSingleBasis (isConformingMesh_uniformTriMesh N hN) 1 J
    (unitSquareP1Basis N hN).linearIndependent

/-- Positive finite element space dimension (`NeZero finrank`) on `uniformTriMesh N` (`N \ge 2`).
-/
theorem neZero_finrank_unitSquareP1 {N : ℕ} (hN2 : 2 ≤ N) :
    NeZero (Module.finrank ℝ
      (zeroOnBoundaryScalarSubmodule (isConformingMesh_uniformTriMesh N (by omega)) 1)) := by
  have _ : Nontrivial
      (zeroOnBoundaryScalarSubmodule (isConformingMesh_uniformTriMesh N (by omega)) 1) :=
    nontrivial_zeroOnBoundaryScalarSubmodule_uniformTriMesh hN2 le_rfl
  exact ⟨Module.finrank_pos.ne'⟩

/-- Poincaré bound `\|u\|_{L^2((0,1)^2)} \le \|\nabla u\|_{L^2((0,1)^2)}` (`P = 1`,
`C_\Omega = 1`) on `unitSquareOpen`. -/
theorem unitSquare_poincare {N : ℕ} {hN : 0 < N}
    (u : W1p0 volume (meshOpens (isConformingMesh_uniformTriMesh N hN)) 2) :
    ‖W1p.value (u : W1p volume (meshOpens (isConformingMesh_uniformTriMesh N hN)) 2)‖ ≤
      1 * ‖W1p.gradient (u : W1p volume (meshOpens (isConformingMesh_uniformTriMesh N hN)) 2)‖ := by
  have hslab : ∀ x ∈ (meshOpens (isConformingMesh_uniformTriMesh N hN) : Set Vec2),
      x 0 ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    change x ∈ unitSquareOpen at hx
    exact ⟨hx.1.1.le, hx.1.2.le⟩
  simpa only [sub_zero] using
    W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)

private lemma pos_value_and_gradient_courantHatScaled {N : ℕ} (hN2 : 2 ≤ N) :
    let hmesh := isConformingMesh_uniformTriMesh N (by omega)
    let wφ := zeroBoundaryScalarToW1p0 hmesh 1 (courantHatScaledScalarFE hN2 le_rfl)
    0 < ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ∧
      0 < ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ := by
  intro hmesh wφ
  have hval_ne : W1p.value (wφ : W1p volume (meshOpens hmesh) 2) ≠ 0 := fun h0 ↦ by
    have h0ae : (W1p.value (wφ : W1p volume (meshOpens hmesh) 2) : Vec2 → ℝ) =ᵐ[volume.restrict
        unitSquareOpen] 0 := by
      have h0z : (W1p.value (wφ : W1p volume (meshOpens hmesh) 2) : Vec2 → ℝ) =ᵐ[volume.restrict
          (meshOpens hmesh : Set Vec2)] (0 : Lp ℝ 2 (volume.restrict (meshOpens hmesh))) := by
        rw [h0]
      exact h0z.trans (Lp.coeFn_zero ℝ 2 (volume.restrict unitSquareOpen))
    have hae : ((courantHatScaledScalarFE hN2 le_rfl).1 : Vec2 → ℝ) =ᵐ[volume.restrict
        unitSquareOpen] 0 :=
      (value_scalarFEToW1p_ae hmesh _).symm.trans h0ae
    have heq := Measure.eqOn_open_of_ae_eq hae hmesh.isOpen
      ((courantHatScaledScalarFE hN2 le_rfl).1.continuousOn_closure.mono subset_closure)
      continuousOn_const
    exact courantHatScaledScalarFE_ne_zero hN2 le_rfl
      (Subtype.ext (ConformingFE.ext_iff_eqOn_domain.mpr heq))
  have hval_pos : 0 < ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ :=
    norm_pos_iff.mpr hval_ne
  have hgrad_pos : 0 < ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ := by
    have hpo := unitSquare_poincare wφ
    linarith
  exact ⟨hval_pos, hgrad_pos⟩

private lemma blowup_lower_bound {N : ℕ} {hN : 0 < N} {J : ℕ} (hJ : 2 ≤ J)
    (hmesh : IsConformingMesh unitSquareOpen (uniformTriMesh N hN) (2 + 2 * √2) 1)
    [NeZero J] [NeZero (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1))]
    (K : Fin J → ℝ) (hK : ∀ j, 0 < K j)
    {xi₀ : Fin J → Fin J → ℝ} (hxi₀_nonneg : ∀ j i, 0 ≤ xi₀ j i)
    (hxi₀_diag : ∀ j, xi₀ j j = 0)
    (Φ : Module.Basis (Fin (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1))) ℝ
      (zeroOnBoundaryScalarSubmodule hmesh 1))
    (Ψ : Fin J × Fin (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1)) →
      H10Vec volume (meshOpens hmesh) J)
    (hΨ : Ψ = feSingleBasis hmesh 1 J Φ)
    (φ₀ : zeroOnBoundaryScalarSubmodule hmesh 1) (hφ₀ : φ₀ ≠ 0)
    (hgrad_pos : 0 < ‖W1p.gradient ((zeroBoundaryScalarToW1p0 hmesh 1 φ₀ :
      W1p0 volume (meshOpens hmesh) 2) : W1p volume (meshOpens hmesh) 2)‖)
    (t : ℝ) (ht : 0 ≤ t) :
    let xiOf : ℝ → Fin J → Fin J → ℝ := fun t j i ↦
      xi₀ j i + if (j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0) then t else 0
    let wφ := zeroBoundaryScalarToW1p0 hmesh 1 φ₀
    let ratio := ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 /
      ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2
    ∀ (hAh : (Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K (xiOf t)) Ψ).PosDef)
      (hBh : (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K (xiOf t)) Ψ).PosDef),
      1 + (2 * t / ∑ j : Fin J, K j) * ratio ≤
        (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond := by
  intro xiOf wφ ratio hAh hBh
  subst hΨ
  have hdiag_t : ∀ j, xiOf t j j = 0 := fun j ↦ by
    dsimp only [xiOf]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero, hxi₀_diag j]
  have hnn : ∀ j i, 0 ≤ xiOf t j i := fun j i ↦
    add_nonneg (hxi₀_nonneg j i) (by split_ifs <;> linarith)
  have hgen := feSingleBasis_blowup_lower_bound hmesh 1 hJ K hK (xiOf t) hnn hdiag_t Φ φ₀ hφ₀
    hgrad_pos hAh hBh
  have h01 : xiOf t ⟨0, by omega⟩ ⟨1, by omega⟩ = xi₀ ⟨0, by omega⟩ ⟨1, by omega⟩ + t := by
    simp [xiOf]
  have h10 : xiOf t ⟨1, by omega⟩ ⟨0, by omega⟩ = xi₀ ⟨1, by omega⟩ ⟨0, by omega⟩ + t := by
    simp [xiOf]
  have hxi_ge : 2 * t ≤
      xiOf t ⟨0, by omega⟩ ⟨1, by omega⟩ + xiOf t ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    rw [h01, h10]
    linarith [hxi₀_nonneg ⟨0, by omega⟩ ⟨1, by omega⟩, hxi₀_nonneg ⟨1, by omega⟩ ⟨0, by omega⟩]
  have hKsum_pos : 0 < ∑ j : Fin J, K j :=
    Finset.sum_pos (fun j _ ↦ hK j) Finset.univ_nonempty
  have hratio_nn : 0 ≤ ratio := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmono : (2 * t / ∑ j : Fin J, K j) * ratio ≤
      ((xiOf t ⟨0, by omega⟩ ⟨1, by omega⟩ + xiOf t ⟨1, by omega⟩ ⟨0, by omega⟩) /
        ∑ j : Fin J, K j) * ratio :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxi_ge hKsum_pos.le) hratio_nn
  exact le_trans (add_le_add_right hmono 1) hgen

private lemma tendsto_atTop_of_ge_linear {a b : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → b + a * t ≤ f t) :
    Tendsto f atTop atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ b + a * t) atTop atTop :=
    tendsto_atTop_add_const_left atTop b (tendsto_id.const_mul_atTop ha)
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hf t ht

/-- **Full `P_1` FEM standard preconditioner blow-up on `(0, 1)^2`**: for every mesh size `N \ge 2`,
every number of compartments `J \ge 2`, positive permeabilities `K`, and base symmetric nonnegative
exchange `\xi_0` with `\xi_0 j j = 0`, increasing `\xi_{0 \leftarrow 1} = t` drives the
preconditioned spectral condition number `\kappa_2(B_h^{-1/2} A_h B_h^{-1/2})` of the full
`P_1` Dirichlet system linearly to `+\infty`. -/
theorem tendsto_spectralCond_mptStandardPrecond_uniformTriMesh_atTop
    {N : ℕ} (hN2 : 2 ≤ N) {J : ℕ} (hJ : 2 ≤ J)
    (K : Fin J → ℝ) (hK : ∀ j, 0 < K j)
    {xi₀ : Fin J → Fin J → ℝ} (hxi₀_symm : ∀ j i, xi₀ j i = xi₀ i j)
    (hxi₀_nonneg : ∀ j i, 0 ≤ xi₀ j i) (hxi₀_diag : ∀ j, xi₀ j j = 0) :
    let hN : 0 < N := by omega
    let hmesh := isConformingMesh_uniformTriMesh N hN
    let Ψ := unitSquareP1Psi N hN J
    let xiOf : ℝ → Fin J → Fin J → ℝ := fun t j i ↦
      xi₀ j i + if (j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0) then t else 0
    let _ : NeZero J := ⟨by omega⟩
    let _ := neZero_finrank_unitSquareP1 hN2
    let wφ := zeroBoundaryScalarToW1p0 hmesh 1 (courantHatScaledScalarFE hN2 le_rfl)
    let ratio := ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 /
      ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2
    0 < ratio ∧
    (∀ (t : ℝ) (ht : 0 ≤ t),
      let hsymm : ∀ j i, xiOf t j i = xiOf t i j := fun j i ↦ by
        simp only [xiOf, hxi₀_symm j i, or_comm, and_comm]
      let hnn : ∀ j i, 0 ≤ xiOf t j i := fun j i ↦
        add_nonneg (hxi₀_nonneg j i) (by split_ifs <;> linarith)
      let Ah := Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K (xiOf t)) Ψ
      let Bh := Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K (xiOf t)) Ψ
      let hAh : Ah.PosDef := posDef_mptStiffness hK hsymm hnn unitSquare_poincare
        (linearIndependent_unitSquareP1Psi N hN J)
      let hBh : Bh.PosDef := posDef_mptPrecond hK hnn unitSquare_poincare
        (linearIndependent_unitSquareP1Psi N hN J)
      1 + (2 * t / ∑ j : Fin J, K j) * ratio ≤
        (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond) ∧
    Tendsto (fun t : ℝ ↦
      if ht : 0 ≤ t then
        let hsymm : ∀ j i, xiOf t j i = xiOf t i j := fun j i ↦ by
          simp only [xiOf, hxi₀_symm j i, or_comm, and_comm]
        let hnn : ∀ j i, 0 ≤ xiOf t j i := fun j i ↦
          add_nonneg (hxi₀_nonneg j i) (by split_ifs <;> linarith)
        let Ah := Matrix.galerkinStiffness
          (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K (xiOf t)) Ψ
        let Bh := Matrix.galerkinStiffness
          (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K (xiOf t)) Ψ
        let hAh : Ah.PosDef := posDef_mptStiffness hK hsymm hnn unitSquare_poincare
          (linearIndependent_unitSquareP1Psi N hN J)
        let hBh : Bh.PosDef := posDef_mptPrecond hK hnn unitSquare_poincare
          (linearIndependent_unitSquareP1Psi N hN J)
        (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond
      else 0) atTop atTop := by
  intro hN hmesh Ψ xiOf _ _ wφ ratio
  have _ : NeZero J := ⟨by omega⟩
  have _ := neZero_finrank_unitSquareP1 hN2
  have hval_pos := (pos_value_and_gradient_courantHatScaled hN2).1
  have hgrad_pos := (pos_value_and_gradient_courantHatScaled hN2).2
  have hratio_pos : 0 < ratio := div_pos (sq_pos_of_pos hval_pos) (sq_pos_of_pos hgrad_pos)
  have hbound : ∀ (t : ℝ) (ht : 0 ≤ t),
      let hsymm : ∀ j i, xiOf t j i = xiOf t i j := fun j i ↦ by
        simp only [xiOf, hxi₀_symm j i, or_comm, and_comm]
      let hnn : ∀ j i, 0 ≤ xiOf t j i := fun j i ↦
        add_nonneg (hxi₀_nonneg j i) (by split_ifs <;> linarith)
      let Ah := Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K (xiOf t)) Ψ
      let Bh := Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K (xiOf t)) Ψ
      let hAh : Ah.PosDef := posDef_mptStiffness hK hsymm hnn unitSquare_poincare
        (linearIndependent_unitSquareP1Psi N hN J)
      let hBh : Bh.PosDef := posDef_mptPrecond hK hnn unitSquare_poincare
        (linearIndependent_unitSquareP1Psi N hN J)
      1 + (2 * t / ∑ j : Fin J, K j) * ratio ≤
        (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond := by
    intro t ht hsymm hnn Ah Bh hAh hBh
    exact blowup_lower_bound hJ hmesh K hK hxi₀_nonneg hxi₀_diag (unitSquareP1Basis N hN) Ψ rfl
      (courantHatScaledScalarFE hN2 le_rfl) (courantHatScaledScalarFE_ne_zero hN2 le_rfl)
      hgrad_pos t ht hAh hBh
  have hKsum_pos : 0 < ∑ j : Fin J, K j :=
    Finset.sum_pos (fun j _ ↦ hK j) Finset.univ_nonempty
  have hslope_pos : 0 < (2 / ∑ j : Fin J, K j) * ratio := by positivity
  refine ⟨hratio_pos, hbound, tendsto_atTop_of_ge_linear (b := 1) hslope_pos fun t ht ↦ ?_⟩
  rw [dite_eq_left ht]
  exact le_trans (le_of_eq (by ring)) (hbound t ht)

private lemma courantHatUnitSquare2Fun_eq_of_le (y : Vec2) (r : ℝ)
    (h1 : r = 2 * y 0 ∨ r = 2 * y 1 ∨ r = 2 - 2 * y 0 ∨ r = 2 - 2 * y 1 ∨
      r = 1 - 2 * y 0 + 2 * y 1 ∨ r = 1 + 2 * y 0 - 2 * y 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 2 * y 0) (hr2 : r ≤ 2 * y 1) (hr3 : r ≤ 2 - 2 * y 0)
    (hr4 : r ≤ 2 - 2 * y 1) (hr5 : r ≤ 1 - 2 * y 0 + 2 * y 1)
    (hr6 : r ≤ 1 + 2 * y 0 - 2 * y 1) :
    courantHatUnitSquare2Fun y = r := by
  rw [courantHatUnitSquare2Fun_def]
  refine le_antisymm (max_le hr0 ?_) (le_max_of_le_right (le_min (le_min hr1 hr2)
    (le_min (le_min hr3 hr4) (le_min hr5 hr6))))
  rcases h1 with h | h | h | h | h | h
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans h.symm.le)
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans h.symm.le)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans h.symm.le))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans h.symm.le))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans h.symm.le))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans h.symm.le))

private lemma courantHatUnitSquare2_grad_sq_le_eight :
    let φ := (courantHatScaledScalarFE (N := 2) le_rfl le_rfl).1
    ∀ x ∈ unitSquareOpen, ‖φ.grad x‖ ^ 2 ≤ 8 := by
  intro φ x hx
  let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
  have hφ_eq : ∀ y ∈ closure unitSquareOpen, φ y = courantHatUnitSquare2Fun y := fun y hy ↦ by
    change toConformingScalarFE hmesh _ y = _
    rw [toConformingScalarFE_apply_of_mem_closure hmesh _ hy]
    dsimp only
    rw [courantHatScaledFun_def]
    simp
  by_cases hx_cell : ∃ T ∈ uniformTriMesh 2 (by norm_num), x ∈ interior T.closedInterior
  · obtain ⟨T, hT, hxT⟩ := hx_cell
    have hpiece : φ.grad x = gradient (localPolyRep hT (ConformingFE.toSubmoduleLM φ) :
        Vec2 → ℝ) x :=
      hmesh.piecewiseGrad_eq_of_mem_interior hT (ConformingFE.toSubmoduleLM φ) hxT
    rw [hpiece]
    have haff : ∀ (a b c : ℝ),
        (∀ y ∈ T.closedInterior, φ y = a + b * y 0 + c * y 1) →
        b ^ 2 + c ^ 2 ≤ 8 →
        ‖gradient (localPolyRep hT (ConformingFE.toSubmoduleLM φ) : Vec2 → ℝ) x‖ ^ 2 ≤ 8 := by
      intro a b c heq hbc
      let p : Module.polyFunSubmodule Vec2 1 := ⟨fun y ↦ a + b * y 0 + c * y 1, by
        let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
          MvPolynomial.C c * MvPolynomial.X 1
        refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨P, ?_, fun y ↦ by simp [P]⟩
        rw [MvPolynomial.mem_restrictTotalDegree]
        have h0 : (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) :
            MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
          exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le h0
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))⟩
      have hrep : localPolyRep hT (ConformingFE.toSubmoduleLM φ) = p :=
        localPolyRep_eq_of_eqOn hT fun y hy ↦ heq y hy
      have hgrad_vec : gradient (p : Vec2 → ℝ) x = vec2 b c := by
        have hp_lin : (p : Vec2 → ℝ) = fun y : Vec2 ↦ (innerSL ℝ (vec2 b c)) y + a :=
          funext fun y ↦ by
            simp only [p, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
              Fin.sum_univ_two, vec2_zero, vec2_one]
            ring
        rw [hp_lin]
        apply ext_inner_right ℝ; intro v
        rw [inner_gradient_left, ((innerSL ℝ (vec2 b c)).hasFDerivAt.add_const a).fderiv,
          innerSL_apply_apply, real_inner_comm]
      rw [hrep, hgrad_vec, norm_vec2_sq]
      exact hbc
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff (by norm_num)).mp hT
    · fin_cases i <;> fin_cases j
      · refine haff 0 0 2 (fun y hy ↦ ?_) (by norm_num)
        rw [hφ_eq y (hmesh.closedInterior_subset_closure hT hy)]
        obtain ⟨h0l, h0u, h1l, h1u, hd⟩ :=
          (mem_lowerTri_closedInterior_iff (by norm_num) 0 0 y).mp hy
        norm_num at h0l h0u h1l h1u hd
        calc courantHatUnitSquare2Fun y = 2 * y 1 :=
              courantHatUnitSquare2Fun_eq_of_le y (2 * y 1) (Or.inr (Or.inl rfl))
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith)
          _ = 0 + 0 * y 0 + 2 * y 1 := by ring
      · refine haff 1 2 (-2) (fun y hy ↦ ?_) (by norm_num)
        rw [hφ_eq y (hmesh.closedInterior_subset_closure hT hy)]
        obtain ⟨h0l, h0u, h1l, h1u, hd⟩ :=
          (mem_lowerTri_closedInterior_iff (by norm_num) 0 1 y).mp hy
        norm_num at h0l h0u h1l h1u hd
        calc courantHatUnitSquare2Fun y = 1 + 2 * y 0 - 2 * y 1 :=
              courantHatUnitSquare2Fun_eq_of_le y (1 + 2 * y 0 - 2 * y 1)
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith)
          _ = 1 + 2 * y 0 + (-2) * y 1 := by ring
      · refine haff 0 0 0 (fun y hy ↦ ?_) (by norm_num)
        rw [hφ_eq y (hmesh.closedInterior_subset_closure hT hy)]
        obtain ⟨h0l, h0u, h1l, h1u, hd⟩ :=
          (mem_lowerTri_closedInterior_iff (by norm_num) 1 0 y).mp hy
        norm_num at h0l h0u h1l h1u hd
        calc courantHatUnitSquare2Fun y = 0 := by
              rw [courantHatUnitSquare2Fun_def, max_eq_left]
              exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans
                (by linarith)))
          _ = 0 + 0 * y 0 + 0 * y 1 := by ring
      · refine haff 2 (-2) 0 (fun y hy ↦ ?_) (by norm_num)
        rw [hφ_eq y (hmesh.closedInterior_subset_closure hT hy)]
        obtain ⟨h0l, h0u, h1l, h1u, hd⟩ :=
          (mem_lowerTri_closedInterior_iff (by norm_num) 1 1 y).mp hy
        norm_num at h0l h0u h1l h1u hd
        calc courantHatUnitSquare2Fun y = 2 - 2 * y 0 :=
              courantHatUnitSquare2Fun_eq_of_le y (2 - 2 * y 0) (Or.inr (Or.inr (Or.inl rfl)))
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith)
          _ = 2 + (-2) * y 0 + 0 * y 1 := by ring
    · fin_cases i <;> fin_cases j
      · refine haff 0 2 0 (fun y hy ↦ ?_) (by norm_num)
        rw [hφ_eq y (hmesh.closedInterior_subset_closure hT hy)]
        obtain ⟨h0l, h0u, h1l, h1u, hd⟩ :=
          (mem_upperTri_closedInterior_iff (by norm_num) 0 0 y).mp hy
        norm_num at h0l h0u h1l h1u hd
        calc courantHatUnitSquare2Fun y = 2 * y 0 :=
              courantHatUnitSquare2Fun_eq_of_le y (2 * y 0) (Or.inl rfl)
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith)
          _ = 0 + 2 * y 0 + 0 * y 1 := by ring
      · refine haff 0 0 0 (fun y hy ↦ ?_) (by norm_num)
        rw [hφ_eq y (hmesh.closedInterior_subset_closure hT hy)]
        obtain ⟨h0l, h0u, h1l, h1u, hd⟩ :=
          (mem_upperTri_closedInterior_iff (by norm_num) 0 1 y).mp hy
        norm_num at h0l h0u h1l h1u hd
        calc courantHatUnitSquare2Fun y = 0 := by
              rw [courantHatUnitSquare2Fun_def, max_eq_left]
              exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
                (by linarith)))
          _ = 0 + 0 * y 0 + 0 * y 1 := by ring
      · refine haff 1 (-2) 2 (fun y hy ↦ ?_) (by norm_num)
        rw [hφ_eq y (hmesh.closedInterior_subset_closure hT hy)]
        obtain ⟨h0l, h0u, h1l, h1u, hd⟩ :=
          (mem_upperTri_closedInterior_iff (by norm_num) 1 0 y).mp hy
        norm_num at h0l h0u h1l h1u hd
        calc courantHatUnitSquare2Fun y = 1 - 2 * y 0 + 2 * y 1 :=
              courantHatUnitSquare2Fun_eq_of_le y (1 - 2 * y 0 + 2 * y 1)
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith)
          _ = 1 + (-2) * y 0 + 2 * y 1 := by ring
      · refine haff 2 0 (-2) (fun y hy ↦ ?_) (by norm_num)
        rw [hφ_eq y (hmesh.closedInterior_subset_closure hT hy)]
        obtain ⟨h0l, h0u, h1l, h1u, hd⟩ :=
          (mem_upperTri_closedInterior_iff (by norm_num) 1 1 y).mp hy
        norm_num at h0l h0u h1l h1u hd
        calc courantHatUnitSquare2Fun y = 2 - 2 * y 1 :=
              courantHatUnitSquare2Fun_eq_of_le y (2 - 2 * y 1)
                (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith)
          _ = 2 + 0 * y 0 + (-2) * y 1 := by ring
  · have hx_not : x ∉ ⋃ T ∈ uniformTriMesh 2 (by norm_num), interior T.closedInterior := by
      simpa only [mem_iUnion, exists_prop] using hx_cell
    have h0 : φ.grad x = 0 :=
      FiniteElement.piecewiseGrad_eq_zero_of_notMem hx_not
    rw [h0, norm_zero]
    norm_num

private lemma courantHatUnitSquare2_lower_and_grad_bounds :
    let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
    let wφ := zeroBoundaryScalarToW1p0 hmesh 1 (courantHatScaledScalarFE (N := 2) le_rfl le_rfl)
    (1 / 64 : ℝ) ≤ ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 ∧
      ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 ≤ 8 := by
  intro hmesh wφ
  let φ := (courantHatScaledScalarFE (N := 2) le_rfl le_rfl).1
  have hφ_eq : ∀ x ∈ closure unitSquareOpen, φ x = courantHatUnitSquare2Fun x := fun x hx ↦ by
    change toConformingScalarFE hmesh _ x = _
    rw [toConformingScalarFE_apply_of_mem_closure hmesh _ hx]
    dsimp only
    rw [courantHatScaledFun_def]
    simp
  have hval_sq : ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 =
      ∫ x in unitSquareOpen, (φ x) ^ 2 := by
    calc ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2
        = ‖W1p.value (scalarFEToW1p hmesh φ)‖ ^ 2 := rfl
      _ = ‖φ‖ ^ 2 := norm_value_scalarFEToW1p_sq hmesh φ
      _ = ∫ x in unitSquareOpen, (φ x) ^ 2 := by
          rw [ConformingFE.norm_sq_eq_setIntegral]
          refine setIntegral_congr_fun isOpen_unitSquareOpen.measurableSet fun x _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
  let box : Set Vec2 := {x | x 0 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ x 1 ∈ Icc (1 / 4 : ℝ) (1 / 2)}
  have hbox_meas : MeasurableSet box :=
    ((measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2)).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)).measurable))
  have hbox_sub : box ⊆ unitSquareOpen := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hbox_vol : volume.real box = 1 / 16 := by
    have hrect : box = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (univ.pi fun _ : Fin 2 ↦ Icc (1 / 4 : ℝ) (1 / 2)) := by
      ext x
      simp only [box, Set.mem_preimage, MeasurableEquiv.coe_toLp_symm, Set.mem_pi, Set.mem_univ,
        forall_true_left, Set.mem_ofPred_eq, Fin.forall_fin_two]
    have hm : MeasurableSet (univ.pi fun _ : Fin 2 ↦ Icc (1 / 4 : ℝ) (1 / 2)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [Measure.real, hrect,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        hm.nullMeasurableSet]
    change ((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
      (univ.pi fun _ : Fin 2 ↦ Icc (1 / 4 : ℝ) (1 / 2))).toReal = _
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_fin, Real.volume_Icc]
    norm_num
  have hbox_ge : ∀ x ∈ box, (1 / 4 : ℝ) ≤ (φ x) ^ 2 := fun x hx ↦ by
    have hcl : x ∈ closure unitSquareOpen := subset_closure (hbox_sub hx)
    rw [hφ_eq x hcl, courantHatUnitSquare2Fun_def]
    have hle : (1 / 2 : ℝ) ≤ max 0 (min (min (2 * x 0) (2 * x 1))
        (min (min (2 - 2 * x 0) (2 - 2 * x 1))
          (min (1 - 2 * x 0 + 2 * x 1) (1 + 2 * x 0 - 2 * x 1)))) :=
      le_max_of_le_right (le_min (le_min (by linarith [hx.1.1]) (by linarith [hx.2.1]))
        (le_min (le_min (by linarith [hx.1.2]) (by linarith [hx.2.2]))
          (le_min (by linarith [hx.1.2, hx.2.1]) (by linarith [hx.1.1, hx.2.2]))))
    nlinarith
  have hval_int : IntegrableOn (fun x : Vec2 ↦ (φ x) ^ 2) unitSquareOpen volume :=
    (memLp_scalarFE_value hmesh φ).integrable_sq
  have hbox_int : (1 / 64 : ℝ) ≤ ∫ x in box, (φ x) ^ 2 := by
    calc (1 / 64 : ℝ) = (1 / 4 : ℝ) * volume.real box := by rw [hbox_vol]; norm_num
      _ = ∫ _ in box, (1 / 4 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in box, (φ x) ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const (by
            have : volume box < ⊤ := (measure_mono hbox_sub).trans_lt (by simp)
            exact this.ne)) (hval_int.mono_set hbox_sub) hbox_meas hbox_ge
  have hval_ge : (1 / 64 : ℝ) ≤ ‖W1p.value (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 := by
    rw [hval_sq]
    exact hbox_int.trans (setIntegral_mono_set hval_int (.of_forall fun _ ↦ sq_nonneg _)
      hbox_sub.eventuallySubset)
  have hgrad_sq : ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 =
      ∫ x in unitSquareOpen, ‖φ.grad x‖ ^ 2 := by
    calc ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2
        = ‖W1p.gradient (scalarFEToW1p hmesh φ)‖ ^ 2 := rfl
      _ = ∫ x in unitSquareOpen, ‖φ.grad x‖ ^ 2 := norm_gradient_scalarFEToW1p_sq hmesh φ
  have hgrad_int : IntegrableOn (fun x : Vec2 ↦ ‖φ.grad x‖ ^ 2) unitSquareOpen volume :=
    (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM φ)).norm.integrable_sq
  have hgrad_le : ‖W1p.gradient (wφ : W1p volume (meshOpens hmesh) 2)‖ ^ 2 ≤ 8 := by
    rw [hgrad_sq]
    calc ∫ x in unitSquareOpen, ‖φ.grad x‖ ^ 2
        ≤ ∫ _ in unitSquareOpen, (8 : ℝ) :=
          setIntegral_mono_on hgrad_int (integrableOn_const (by simp))
            isOpen_unitSquareOpen.measurableSet courantHatUnitSquare2_grad_sq_le_eight
      _ = 8 := by
          rw [setIntegral_const, smul_eq_mul]
          rw [Measure.real, volume_unitSquareOpen, ENNReal.toReal_one, one_mul]
  exact ⟨hval_ge, hgrad_le⟩

private lemma twoNet_sol_helper (Omega : Opens Vec2)
    (K : Fin 2 → ℝ) (xi : Fin 2 → Fin 2 → ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : ∀ j : Fin 2, 0 < K j) (hsymm : ∀ j i : Fin 2, xi j i = xi i j)
    (hnn : ∀ j i : Fin 2, 0 ≤ xi j i) (hT : IsUnit T)
    (hpo : ∀ u : W1p0 volume Omega 2,
      ‖W1p.value (u : W1p volume Omega 2)‖ ≤ 1 * ‖W1p.gradient (u : W1p volume Omega 2)‖) :
    ∀ g : Fin 2 → Lp ℝ 2 (volume.restrict (Omega : Set Vec2)),
      ∃! ptilde : H10Vec volume Omega 2,
        IsMPTTransformedWeakSolution K xi T g ptilde ∧
        IsMPTWeakSolution K xi g (mptTransformMap T ptilde) :=
  existsUnique_isMPTTransformedWeakSolution_equiv_of_poincare hK hsymm hnn hT hpo

private lemma twoNet_1950_aux
    (hmesh : IsConformingMesh unitSquareOpen (uniformTriMesh 2 (by norm_num)) (2 + 2 * √2) 1)
    [NeZero (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1))]
    (K : Fin 2 → ℝ) (xi : Fin 2 → Fin 2 → ℝ)
    (Φ : Module.Basis (Fin (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1))) ℝ
      (zeroOnBoundaryScalarSubmodule hmesh 1))
    (Ψ : Fin 2 × Fin (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1)) →
      H10Vec volume (meshOpens hmesh) 2)
    (hΨ : Ψ = feSingleBasis hmesh 1 2 Φ)
    (φ₀ : zeroOnBoundaryScalarSubmodule hmesh 1) (hφ₀ : φ₀ ≠ 0)
    (hgrad_pos : 0 < ‖W1p.gradient ((zeroBoundaryScalarToW1p0 hmesh 1 φ₀ :
      W1p0 volume (meshOpens hmesh) 2) : W1p volume (meshOpens hmesh) 2)‖)
    (hval_ge : (1 / 64 : ℝ) ≤ ‖W1p.value ((zeroBoundaryScalarToW1p0 hmesh 1 φ₀ :
      W1p0 volume (meshOpens hmesh) 2) : W1p volume (meshOpens hmesh) 2)‖ ^ 2)
    (hgrad_le : ‖W1p.gradient ((zeroBoundaryScalarToW1p0 hmesh 1 φ₀ :
      W1p0 volume (meshOpens hmesh) 2) : W1p volume (meshOpens hmesh) 2)‖ ^ 2 ≤ 8)
    (hK : ∀ j : Fin 2, 0 < K j) (hsymm : ∀ j i : Fin 2, xi j i = xi i j)
    (hnn : ∀ j i : Fin 2, 0 ≤ xi j i) (hdiag : ∀ j : Fin 2, xi j j = 0)
    (hKsum : ∑ j : Fin 2, K j = 1 + 1e-6)
    (h01 : xi ⟨0, by omega⟩ ⟨1, by omega⟩ = 1e6)
    (h10 : xi ⟨1, by omega⟩ ⟨0, by omega⟩ = 1e6)
    (hpo : ∀ u : W1p0 volume (meshOpens hmesh) 2,
      ‖W1p.value (u : W1p volume (meshOpens hmesh) 2)‖ ≤
        1 * ‖W1p.gradient (u : W1p volume (meshOpens hmesh) 2)‖) :
    ∃ (hAh : (Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef)
      (hBh : (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef),
      1950 < (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond := by
  subst hΨ
  have hPsi : LinearIndependent ℝ (feSingleBasis hmesh 1 2 Φ) :=
    linearIndependent_feSingleBasis hmesh 1 2 Φ.linearIndependent
  have hAh : (Matrix.galerkinStiffness
      (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
      (feSingleBasis hmesh 1 2 Φ)).PosDef :=
    posDef_mptStiffness hK hsymm hnn hpo hPsi
  have hBh : (Matrix.galerkinStiffness
      (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi)
      (feSingleBasis hmesh 1 2 Φ)).PosDef :=
    posDef_mptPrecond hK hnn hpo hPsi
  have hlower := feSingleBasis_blowup_lower_bound hmesh 1 (J := 2) le_rfl K hK xi hnn hdiag
    Φ φ₀ hφ₀ hgrad_pos hAh hBh
  let wφ2 := zeroBoundaryScalarToW1p0 hmesh 1 φ₀
  have hratio_ge : (1 / 512 : ℝ) ≤
      ‖W1p.value (wφ2 : W1p volume (meshOpens hmesh) 2)‖ ^ 2 /
        ‖W1p.gradient (wφ2 : W1p volume (meshOpens hmesh) 2)‖ ^ 2 := by
    calc (1 / 512 : ℝ) = (1 / 64) / 8 := by norm_num
      _ ≤ _ := div_le_div₀ (by norm_num) hval_ge (sq_pos_of_pos hgrad_pos) hgrad_le
  have hcalc : (1950 : ℝ) < 1 + ((1e6 + 1e6 : ℝ) / ∑ j : Fin 2, K j) * (1 / 512) := by
    rw [hKsum]; norm_num
  have hmul : 1 + ((1e6 + 1e6 : ℝ) / ∑ j : Fin 2, K j) * (1 / 512) ≤
      1 + ((xi ⟨0, by omega⟩ ⟨1, by omega⟩ + xi ⟨1, by omega⟩ ⟨0, by omega⟩) /
        ∑ j : Fin 2, K j) *
        (‖W1p.value (wφ2 : W1p volume (meshOpens hmesh) 2)‖ ^ 2 /
          ‖W1p.gradient (wφ2 : W1p volume (meshOpens hmesh) 2)‖ ^ 2) := by
    rw [h01, h10]
    have hpos : 0 ≤ (1e6 + 1e6 : ℝ) / ∑ j : Fin 2, K j := by rw [hKsum]; norm_num
    linarith [mul_le_mul_of_nonneg_left hratio_ge hpos]
  exact ⟨hAh, hBh, by linarith [hlower]⟩

private lemma twoNet_1950_bound :
    let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
    let K : Fin 2 → ℝ := ![1, 1e-6]
    let xi : Fin 2 → Fin 2 → ℝ := ![![0, 1e6], ![1e6, 0]]
    let Ψ := unitSquareP1Psi 2 (by norm_num) 2
    let _ := neZero_finrank_unitSquareP1 (N := 2) le_rfl
    ∃ (hAh : (Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef)
      (hBh : (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef),
      1950 < (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond := by
  intro hmesh K xi Ψ _
  have _ := neZero_finrank_unitSquareP1 (N := 2) le_rfl
  have hK : ∀ j : Fin 2, 0 < K j := fun j ↦ by fin_cases j <;> norm_num [K]
  have hsymm : ∀ j i : Fin 2, xi j i = xi i j := fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl
  have hnn : ∀ j i : Fin 2, 0 ≤ xi j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> norm_num [xi]
  have hdiag : ∀ j : Fin 2, xi j j = 0 := fun j ↦ by fin_cases j <;> rfl
  have hKsum : ∑ j : Fin 2, K j = 1 + 1e-6 := by simp [K, Fin.sum_univ_two]
  exact twoNet_1950_aux hmesh K xi (unitSquareP1Basis 2 (by norm_num)) Ψ rfl
    (courantHatScaledScalarFE (N := 2) le_rfl le_rfl)
    (courantHatScaledScalarFE_ne_zero (N := 2) le_rfl le_rfl)
    (pos_value_and_gradient_courantHatScaled (N := 2) le_rfl).2
    courantHatUnitSquare2_lower_and_grad_bounds.1
    courantHatUnitSquare2_lower_and_grad_bounds.2
    hK hsymm hnn hdiag hKsum rfl rfl unitSquare_poincare

set_option maxHeartbeats 1600000 in
-- `whnf`/`isDefEq` over `H10Vec` and `Matrix.PosDef` requires extra heartbeats
private lemma twoNet_witness_helper
    (hmesh : IsConformingMesh unitSquareOpen (uniformTriMesh 2 (by norm_num)) (2 + 2 * √2) 1)
    [NeZero (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1))]
    (K : Fin 2 → ℝ) (xi : Fin 2 → Fin 2 → ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℝ) (Ktilde xitilde : Fin 2 → ℝ)
    (Ψ : Fin 2 × Fin (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1)) →
      H10Vec volume (meshOpens hmesh) 2)
    (hPsi : LinearIndependent ℝ Ψ)
    (hK : ∀ j : Fin 2, 0 < K j) (hsymm : ∀ j i : Fin 2, xi j i = xi i j)
    (hnn : ∀ j i : Fin 2, 0 ≤ xi j i) (hdiag : ∀ j : Fin 2, xi j j = 0)
    (hT : IsUnit T)
    (hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde)
    (hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde)
    (hKtilde : ∀ j : Fin 2, 0 < Ktilde j) (hxitilde : ∀ j : Fin 2, 0 ≤ xitilde j)
    (hform : ∀ ptilde qtilde : H10Vec volume (meshOpens hmesh) 2,
      mptTransformedForm K xi T ptilde qtilde = mptDiagForm Ktilde xitilde ptilde qtilde)
    (h1950 : ∃ (hAh : (Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef)
      (hBh : (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef),
      1950 < (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond)
    (hpo : ∀ u : W1p0 volume (meshOpens hmesh) 2,
      ‖W1p.value (u : W1p volume (meshOpens hmesh) 2)‖ ≤
        1 * ‖W1p.gradient (u : W1p volume (meshOpens hmesh) 2)‖) :
    IsUnit T ∧
    (∀ ptilde qtilde : H10Vec volume (meshOpens hmesh) 2,
      mptTransformedForm K xi T ptilde qtilde = mptDiagForm Ktilde xitilde ptilde qtilde) ∧
    (∀ g : Fin 2 → Lp ℝ 2 (volume.restrict unitSquareOpen),
      ∃! ptilde : H10Vec volume (meshOpens hmesh) 2,
        IsMPTTransformedWeakSolution K xi T g ptilde ∧
        IsMPTWeakSolution K xi g (mptTransformMap T ptilde)) ∧
    (∃ (hAh : (Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef)
      (hBh : (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef),
      1950 < (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond) ∧
    (let Atilde := Matrix.galerkinStiffness
        (mptTransformedFormLM (mu := volume) (Omega := meshOpens hmesh) K xi T) Ψ
      let Btilde := Matrix.galerkinStiffness
        (mptDiagFormLM (mu := volume) (Omega := meshOpens hmesh) Ktilde xitilde) Ψ
      ∃ (hAt : Atilde.PosDef) (hBt : Btilde.PosDef),
        symmPrecondMatrix Atilde Btilde = 1 ∧
        (posDef_symmPrecondMatrix_of_posDef hAt hBt).spectralCond = 1 ∧
        ∀ (b x₀ : EuclideanSpace ℝ (Fin 2 × Fin (Module.finrank ℝ
            (zeroOnBoundaryScalarSubmodule hmesh 1)))),
          (symmPrecondMatrix Atilde Btilde).cgIterate b x₀ 1 =
          (symmPrecondMatrix Atilde Btilde)⁻¹.toEuclideanLin b) := by
  rcases spectralCond_mptTransformedPrecond_eq_one
      (P := 1) hdiag hTKT hTET hKtilde hxitilde hpo hPsi
    with ⟨heq, hcond, hcg⟩
  have hBt : (Matrix.galerkinStiffness
      (mptDiagFormLM (mu := volume) (Omega := meshOpens hmesh) Ktilde xitilde) Ψ).PosDef :=
    posDef_mptDiagStiffness hKtilde hxitilde hpo hPsi
  have hAt : (Matrix.galerkinStiffness
      (mptTransformedFormLM (mu := volume) (Omega := meshOpens hmesh) K xi T) Ψ).PosDef :=
    (galerkinStiffness_mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET Ψ).symm ▸ hBt
  exact ⟨hT, hform,
    fun g ↦ existsUnique_isMPTTransformedWeakSolution_equiv_of_poincare hK hsymm hnn hT hpo g,
    h1950, hAt, hBt, heq, hcond, fun b x₀ ↦ hcg b x₀ le_rfl⟩

/-- **Joint two-network intended-domain witness on `(0, 1)^2`** (Example 3, Example 2): with
`K = ![1, 10^(-6)]`, `\xi = 10^6`, and the full conforming `P_1` Dirichlet space on
`uniformTriMesh 2`, the continuous problem has a unique transformed weak solution decoupling via
`twoNetT`, the standard preconditioned `P_1` matrix has condition number `> 1950`, whereas the
transformed preconditioned matrix equals `1` with `\kappa_2 = 1` and exact 1-step CG termination.
-/
theorem unitSquare_twoNet_preconditioning_witness :
    let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
    let K : Fin 2 → ℝ := ![1, 1e-6]
    let xi : Fin 2 → Fin 2 → ℝ := ![![0, 1e6], ![1e6, 0]]
    let T := twoNetT (1 : ℝ) 1e-6
    let Ktilde := ![1 + (1e-6 : ℝ), 1e-6 * (1 + 1e-6) / 1]
    let xitilde := ![0, (1e6 : ℝ) * (1 + 1e-6) ^ 2 / 1 ^ 2]
    let Ψ := unitSquareP1Psi 2 (by norm_num) 2
    let _ := neZero_finrank_unitSquareP1 (N := 2) le_rfl
    IsUnit T ∧
    (∀ ptilde qtilde : H10Vec volume (meshOpens hmesh) 2,
      mptTransformedForm K xi T ptilde qtilde = mptDiagForm Ktilde xitilde ptilde qtilde) ∧
    (∀ g : Fin 2 → Lp ℝ 2 (volume.restrict unitSquareOpen),
      ∃! ptilde : H10Vec volume (meshOpens hmesh) 2,
        IsMPTTransformedWeakSolution K xi T g ptilde ∧
        IsMPTWeakSolution K xi g (mptTransformMap T ptilde)) ∧
    (∃ (hAh : (Matrix.galerkinStiffness
        (mptFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef)
      (hBh : (Matrix.galerkinStiffness
        (mptPrecondFormLM (mu := volume) (Omega := meshOpens hmesh) K xi) Ψ).PosDef),
      1950 < (posDef_symmPrecondMatrix_of_posDef hAh hBh).spectralCond) ∧
    (let Atilde := Matrix.galerkinStiffness
        (mptTransformedFormLM (mu := volume) (Omega := meshOpens hmesh) K xi T) Ψ
      let Btilde := Matrix.galerkinStiffness
        (mptDiagFormLM (mu := volume) (Omega := meshOpens hmesh) Ktilde xitilde) Ψ
      ∃ (hAt : Atilde.PosDef) (hBt : Btilde.PosDef),
        symmPrecondMatrix Atilde Btilde = 1 ∧
        (posDef_symmPrecondMatrix_of_posDef hAt hBt).spectralCond = 1 ∧
        ∀ (b x₀ : EuclideanSpace ℝ (Fin 2 × Fin (Module.finrank ℝ
            (zeroOnBoundaryScalarSubmodule hmesh 1)))),
          (symmPrecondMatrix Atilde Btilde).cgIterate b x₀ 1 =
          (symmPrecondMatrix Atilde Btilde)⁻¹.toEuclideanLin b) := by
  intro hmesh K xi T Ktilde xitilde Ψ _
  have _ := neZero_finrank_unitSquareP1 (N := 2) le_rfl
  have hK : ∀ j : Fin 2, 0 < K j := fun j ↦ by fin_cases j <;> norm_num [K]
  have hsymm : ∀ j i : Fin 2, xi j i = xi i j := fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl
  have hnn : ∀ j i : Fin 2, 0 ≤ xi j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> norm_num [xi]
  have hdiag : ∀ j : Fin 2, xi j j = 0 := fun j ↦ by fin_cases j <;> rfl
  have hT := isUnit_twoNetT (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1e-6)
  have hTKT : Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde := by
    have hKeq : mptPermeabilityMatrix K = twoNetK 1 1e-6 := by
      rw [mptPermeabilityMatrix_def, twoNetK_def]
    have h := twoNetT_transpose_mul_twoNetK_mul_twoNetT (K₂ := 1e-6) (by norm_num : (1 : ℝ) ≠ 0)
    rwa [← hKeq, twoNetKtilde_def] at h
  have hTET : Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde := by
    have hEeq : mptExchangeMat xi = twoNetE 1e6 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [xi]
    have h := twoNetT_transpose_mul_twoNetE_mul_twoNetT (K₂ := 1e-6) (by norm_num : (1 : ℝ) ≠ 0)
      1e6
    rwa [← hEeq, twoNetEtilde_eq_diagonal_sq 1 1e-6 1e6] at h
  have hKtilde : ∀ j : Fin 2, 0 < Ktilde j := fun j ↦ by fin_cases j <;> norm_num [Ktilde]
  have hxitilde : ∀ j : Fin 2, 0 ≤ xitilde j := fun j ↦ by fin_cases j <;> norm_num [xitilde]
  exact twoNet_witness_helper hmesh K xi T Ktilde xitilde Ψ
    (linearIndependent_unitSquareP1Psi 2 (by norm_num) 2)
    hK hsymm hnn hdiag hT hTKT hTET hKtilde hxitilde
    (mptTransformedForm_twoNetT (by norm_num) 1e6) twoNet_1950_bound unitSquare_poincare

set_option maxHeartbeats 800000 in
-- `whnf`/`isDefEq` over `H10Vec` and `Matrix.PosDef` requires extra heartbeats
private lemma threeNet_witness_helper
    (hmesh : IsConformingMesh unitSquareOpen (uniformTriMesh 2 (by norm_num)) (2 + 2 * √2) 1)
    [NeZero (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1))]
    (K : Fin 3 → ℝ) (xi : Fin 3 → Fin 3 → ℝ)
    (hK : ∀ j : Fin 3, 0 < K j) (hsymm : ∀ j i : Fin 3, xi j i = xi i j)
    (hnn : ∀ j i : Fin 3, 0 ≤ xi j i) (hdiag : ∀ j : Fin 3, xi j j = 0)
    (Ψ : Fin 3 × Fin (Module.finrank ℝ (zeroOnBoundaryScalarSubmodule hmesh 1)) →
      H10Vec volume (meshOpens hmesh) 3)
    (hPsi : LinearIndependent ℝ Ψ)
    (hpo : ∀ u : W1p0 volume (meshOpens hmesh) 2,
      ‖W1p.value (u : W1p volume (meshOpens hmesh) 2)‖ ≤
        1 * ‖W1p.gradient (u : W1p volume (meshOpens hmesh) 2)‖) :
    ∃ (T : Matrix (Fin 3) (Fin 3) ℝ) (Ktilde xitilde : Fin 3 → ℝ),
      IsUnit T ∧ (∀ j, 0 < Ktilde j) ∧ (∀ j, 0 ≤ xitilde j) ∧
      Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde ∧
      Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde ∧
      (∀ ptilde qtilde : H10Vec volume (meshOpens hmesh) 3,
        mptTransformedForm K xi T ptilde qtilde = mptDiagForm Ktilde xitilde ptilde qtilde) ∧
      (∀ g : Fin 3 → Lp ℝ 2 (volume.restrict unitSquareOpen),
        ∃! ptilde : H10Vec volume (meshOpens hmesh) 3,
          IsMPTTransformedWeakSolution K xi T g ptilde ∧
          IsMPTWeakSolution K xi g (mptTransformMap T ptilde)) ∧
      (let Atilde := Matrix.galerkinStiffness
          (mptTransformedFormLM (mu := volume) (Omega := meshOpens hmesh) K xi T) Ψ
        let Btilde := Matrix.galerkinStiffness
          (mptDiagFormLM (mu := volume) (Omega := meshOpens hmesh) Ktilde xitilde) Ψ
        ∃ (hAt : Atilde.PosDef) (hBt : Btilde.PosDef),
          symmPrecondMatrix Atilde Btilde = 1 ∧
          (posDef_symmPrecondMatrix_of_posDef hAt hBt).spectralCond = 1 ∧
          ∀ (b x₀ : EuclideanSpace ℝ (Fin 3 × Fin (Module.finrank ℝ
              (zeroOnBoundaryScalarSubmodule hmesh 1)))),
            (symmPrecondMatrix Atilde Btilde).cgIterate b x₀ 1 =
            (symmPrecondMatrix Atilde Btilde)⁻¹.toEuclideanLin b) := by
  have hsys := exists_transformed_decoupled_system (mu := volume) (Omega := meshOpens hmesh)
    hK hsymm hnn hdiag hpo
  obtain ⟨T, Ktilde, xitilde, hT, hKtilde, hxitilde, hTKT, hTET, hform, -, -, hsol⟩ := hsys
  rcases spectralCond_mptTransformedPrecond_eq_one
      (P := 1) hdiag hTKT hTET hKtilde hxitilde hpo hPsi
    with ⟨heq, hcond, hcg⟩
  have hBt : (Matrix.galerkinStiffness
      (mptDiagFormLM (mu := volume) (Omega := meshOpens hmesh) Ktilde xitilde) Ψ).PosDef :=
    posDef_mptDiagStiffness hKtilde hxitilde hpo hPsi
  have hAt : (Matrix.galerkinStiffness
      (mptTransformedFormLM (mu := volume) (Omega := meshOpens hmesh) K xi T) Ψ).PosDef :=
    (galerkinStiffness_mptTransformedForm_eq_mptDiagForm hdiag hTKT hTET Ψ).symm ▸ hBt
  exact ⟨T, Ktilde, xitilde, hT, hKtilde, hxitilde, hTKT, hTET, hform, hsol,
    hAt, hBt, heq, hcond, fun b x₀ ↦ hcg b x₀ le_rfl⟩

/-- **Joint three-network intended-domain witness on `(0, 1)^2`** (Example 4): with
`K = ![1, 10^(-2), 10^(-4)]` and symmetric exchange rates (`\xi_{01} = 1, \xi_{02} = 10^(-2),
\xi_{12} = 10^6`) on `uniformTriMesh 2`, simultaneous congruence diagonalization yields a
parameter-robust decoupled weak formulation, unique continuous and transformed weak solutions, SPD
`P_1` Galerkin matrices, and exact `\kappa_2 = 1` preconditioning with 1-step CG termination. -/
theorem unitSquare_threeNet_preconditioning_witness :
    let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
    let K : Fin 3 → ℝ := ![1, 1e-2, 1e-4]
    let xi : Fin 3 → Fin 3 → ℝ :=
      ![![0, 1, 1e-2], ![1, 0, 1e6], ![1e-2, 1e6, 0]]
    let Ψ := unitSquareP1Psi 2 (by norm_num) 3
    let _ := neZero_finrank_unitSquareP1 (N := 2) le_rfl
    ∃ (T : Matrix (Fin 3) (Fin 3) ℝ) (Ktilde xitilde : Fin 3 → ℝ),
      IsUnit T ∧ (∀ j, 0 < Ktilde j) ∧ (∀ j, 0 ≤ xitilde j) ∧
      Tᵀ * mptPermeabilityMatrix K * T = Matrix.diagonal Ktilde ∧
      Tᵀ * mptExchangeMat xi * T = Matrix.diagonal xitilde ∧
      (∀ ptilde qtilde : H10Vec volume (meshOpens hmesh) 3,
        mptTransformedForm K xi T ptilde qtilde = mptDiagForm Ktilde xitilde ptilde qtilde) ∧
      (∀ g : Fin 3 → Lp ℝ 2 (volume.restrict unitSquareOpen),
        ∃! ptilde : H10Vec volume (meshOpens hmesh) 3,
          IsMPTTransformedWeakSolution K xi T g ptilde ∧
          IsMPTWeakSolution K xi g (mptTransformMap T ptilde)) ∧
      (let Atilde := Matrix.galerkinStiffness
          (mptTransformedFormLM (mu := volume) (Omega := meshOpens hmesh) K xi T) Ψ
        let Btilde := Matrix.galerkinStiffness
          (mptDiagFormLM (mu := volume) (Omega := meshOpens hmesh) Ktilde xitilde) Ψ
        ∃ (hAt : Atilde.PosDef) (hBt : Btilde.PosDef),
          symmPrecondMatrix Atilde Btilde = 1 ∧
          (posDef_symmPrecondMatrix_of_posDef hAt hBt).spectralCond = 1 ∧
          ∀ (b x₀ : EuclideanSpace ℝ (Fin 3 × Fin (Module.finrank ℝ
              (zeroOnBoundaryScalarSubmodule hmesh 1)))),
            (symmPrecondMatrix Atilde Btilde).cgIterate b x₀ 1 =
            (symmPrecondMatrix Atilde Btilde)⁻¹.toEuclideanLin b) := by
  intro hmesh K xi Ψ _
  have _ := neZero_finrank_unitSquareP1 (N := 2) le_rfl
  have hK : ∀ j : Fin 3, 0 < K j := fun j ↦ by fin_cases j <;> norm_num [K]
  have hsymm : ∀ j i : Fin 3, xi j i = xi i j := fun j i ↦ by fin_cases j <;> fin_cases i <;> rfl
  have hnn : ∀ j i : Fin 3, 0 ≤ xi j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> norm_num [xi]
  have hdiag : ∀ j : Fin 3, xi j j = 0 := fun j ↦ by fin_cases j <;> rfl
  exact threeNet_witness_helper hmesh K xi hK hsymm hnn hdiag Ψ
    (linearIndependent_unitSquareP1Psi 2 (by norm_num) 3) unitSquare_poincare

end Papers.arxiv_2003_09633

end
