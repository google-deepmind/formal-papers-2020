module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Anjali Shriwastawa,
   Bankteshwar Tiwari, "On equivalence of two non-Riemannian curvatures in warped product
   Finsler metrics", arXiv:2011.12045v1, https://arxiv.org/abs/2011.12045. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12045.SCurvatureAndEquivalence
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import PaperLib.Geometry.Finsler.ManifoldMetric
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Abstract-Manifold Warped Product Finsler Metrics on `M = I × M̄`

Lifts the warped product Finsler metric `F = ᾱ φ(r, s) = ᾱ √(w(r, s))` and the fundamental
tensor, spray, and isotropic $E$-curvature characterizations from local coordinate charts to an
arbitrary abstract product manifold `M = ↥I × Mbar`, where `I : TopologicalSpace.Opens ℝ` is an
open interval of `ℝ` and `(Mbar, ᾱ)` is a smooth `m`-dimensional (`n = m + 1`) Riemannian
manifold:

- Product tangent splitting, `manifoldWarpedFinslerOfPhi`, `manifoldWarpedFinslerOfW`, and
  product chart equivalence `isManifoldProductFinsler_iff_chart`;
- Chart-level fundamental matrix determinant (Eq. (3)), geodesic spray coefficients
  (Lemma 2.1, Eq. (5)), and spray divergence (Eq. (21));
- Global isotropic $E$-curvature characterization (Theorem 3.1).
-/

public section

open Bundle Filter Manifold Matrix Set TopologicalSpace FinslerGeometry
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix.Norms.Operator
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12045

/-! ### 1. Product Coordinate Equivalence and Chart Fiber Metric Matrix -/

section ChartBridge

variable {m : ℕ}

/-- Continuous linear equivalence between `ℝ × ℝ^m` and `ℝ^{m + 1}` given by `joinVec` and
`(headCoord, tailVec)`. -/
noncomputable def splitJoinCLE :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  { toFun := fun p ↦ joinVec p.1 p.2
    invFun := fun x ↦ (x 0, tailVec x)
    left_inv := fun p ↦ Prod.ext rfl (tailVec_joinVec p.1 p.2)
    right_inv := fun x ↦ joinVec_headCoord_tailVec x
    map_add' := fun p q ↦ joinVecCLM.map_add p q
    map_smul' := fun c p ↦ joinVecCLM.map_smul c p
    continuous_toFun := joinVecCLM.continuous
    continuous_invFun := (EuclideanSpace.proj (0 : Fin (m + 1))).continuous.prodMk
      tailVecCLM.continuous }

@[simp]
lemma splitJoinCLE_apply (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    splitJoinCLE p = joinVec p.1 p.2 := by rfl

@[simp]
lemma splitJoinCLE_symm_apply (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (splitJoinCLE (m := m)).symm x = (x 0, tailVec x) := by rfl

end ChartBridge

section ManifoldProductDefs

variable {m : ℕ} {I : TopologicalSpace.Opens ℝ}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]

/-- The radial component `v¹ ∈ ℝ` of a tangent vector `v ∈ T_{(r, x̄)}(I × M̄)`. -/
noncomputable def radialTangent
    (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) : ℝ :=
  NormedSpace.fromTangentSpace p.1.1
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
      (TauCeti.Manifold.tangentSpaceProdEquiv p v).1)

/-- Definitional formula for `radialTangent`. -/
theorem radialTangent_def (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    radialTangent p v = NormedSpace.fromTangentSpace p.1.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) := by rfl

/-- The fiber component `v̄ ∈ T_{x̄} M̄` of a tangent vector `v ∈ T_{(r, x̄)}(I × M̄)`. -/
noncomputable def fiberTangent
    (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) : TangentSpace (𝓡 m) p.2 :=
  (TauCeti.Manifold.tangentSpaceProdEquiv p v).2

/-- Definitional formula for `fiberTangent`. -/
theorem fiberTangent_def (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    fiberTangent p v = (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 := by rfl

section WithFiberMetric

variable [Bundle.RiemannianBundle (fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar)]

/-- The intrinsic warped ratio `s = v¹ / ᾱ(x̄, v̄)` on `I × M̄`. -/
noncomputable def manifoldWarpedRatio
    (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) : ℝ :=
  radialTangent p v / ‖fiberTangent p v‖

/-- Definitional formula for `manifoldWarpedRatio`. -/
theorem manifoldWarpedRatio_def (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    manifoldWarpedRatio p v = radialTangent p v / ‖fiberTangent p v‖ := by rfl

variable (I Mbar) in
/-- Intrinsic warped product Finsler metric `F((r, x̄), (v¹, v̄)) = ᾱ(x̄, v̄) φ(r, s)`
on `M = ↥I × Mbar` (`s = v¹ / ᾱ`), extended radially along `{v̄ = 0}` by directional limits. -/
noncomputable def manifoldWarpedFinslerOfPhi
    (phi : ℝ → ℝ → ℝ) (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) : ℝ := by
  classical
  exact if fiberTangent p v = 0 then
    if 0 ≤ radialTangent p v then
      radialTangent p v * Filter.limUnder Filter.atTop (fun s ↦ phi p.1.1 s / s)
    else
      (-radialTangent p v) * Filter.limUnder Filter.atBot (fun s ↦ phi p.1.1 s / (-s))
  else
    ‖fiberTangent p v‖ * phi p.1.1 (manifoldWarpedRatio p v)

/-- Definitional formula for `manifoldWarpedFinslerOfPhi`. -/
theorem manifoldWarpedFinslerOfPhi_def (phi : ℝ → ℝ → ℝ) (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    manifoldWarpedFinslerOfPhi I Mbar phi p v = (by
      classical
      exact if fiberTangent p v = 0 then
        if 0 ≤ radialTangent p v then
          radialTangent p v * Filter.limUnder Filter.atTop (fun s ↦ phi p.1.1 s / s)
        else
          (-radialTangent p v) * Filter.limUnder Filter.atBot (fun s ↦ phi p.1.1 s / (-s))
      else
        ‖fiberTangent p v‖ * phi p.1.1 (manifoldWarpedRatio p v)) := by rfl

/-- Evaluation of `manifoldWarpedFinslerOfPhi` off the radial axis (`fiberTangent p v ≠ 0`). -/
theorem manifoldWarpedFinslerOfPhi_of_fiberTangent_ne_zero
    {phi : ℝ → ℝ → ℝ} {p : ↥I × Mbar}
    {v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p} (hv : fiberTangent p v ≠ 0) :
    manifoldWarpedFinslerOfPhi I Mbar phi p v =
      ‖fiberTangent p v‖ * phi p.1.1 (manifoldWarpedRatio p v) := by
  classical
  simp only [manifoldWarpedFinslerOfPhi_def, hv, ↓reduceIte]

variable (I Mbar) in
/-- Intrinsic warped product Finsler metric `F = ᾱ √(w(r, s))` (Eq. (1)) on `I × M̄`. -/
noncomputable def manifoldWarpedFinslerOfW
    (w : ℝ → ℝ → ℝ) (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) : ℝ :=
  manifoldWarpedFinslerOfPhi I Mbar (fun r s ↦ Real.sqrt (w r s)) p v

/-- Definitional formula for `manifoldWarpedFinslerOfW`. -/
theorem manifoldWarpedFinslerOfW_def (w : ℝ → ℝ → ℝ) (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    manifoldWarpedFinslerOfW I Mbar w p v =
      manifoldWarpedFinslerOfPhi I Mbar (fun r s ↦ Real.sqrt (w r s)) p v := by rfl

variable (I Mbar) in
lemma manifoldWarpedFinslerOfW_eq_manifoldWarpedFinslerOfPhi
    (w : ℝ → ℝ → ℝ) (p : ↥I × Mbar)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    manifoldWarpedFinslerOfW I Mbar w p v =
      manifoldWarpedFinslerOfPhi I Mbar (fun r s ↦ Real.sqrt (w r s)) p v := by rfl

section ChartGramMatrix

variable [IsManifold (𝓡 m) 1 Mbar]

/-- Coordinate Gram matrix `Ā(u)_{ij} = ᾱ(φ_{x̄₀}⁻¹(u))(∂_i, ∂_j)` of the Riemannian metric on
`M̄` in the extended chart `extChartAt (𝓡 m) xbar₀`. -/
noncomputable def chartFiberMatrix (xbar₀ : Mbar) (u : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  let L := (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) xbar₀).symmL ℝ
    ((extChartAt (𝓡 m) xbar₀).symm u)
  Matrix.of fun i j : Fin m ↦
    ⟪L (EuclideanSpace.single i 1), L (EuclideanSpace.single j 1)⟫_ℝ

/-- Definitional formula for `chartFiberMatrix`. -/
theorem chartFiberMatrix_def (xbar₀ : Mbar) (u : EuclideanSpace ℝ (Fin m)) :
    chartFiberMatrix xbar₀ u =
      let L := (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) xbar₀).symmL ℝ
        ((extChartAt (𝓡 m) xbar₀).symm u)
      Matrix.of fun i j : Fin m ↦
        ⟪L (EuclideanSpace.single i 1), L (EuclideanSpace.single j 1)⟫_ℝ := by rfl

lemma posDef_chartFiberMatrix (xbar₀ : Mbar)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ (extChartAt (𝓡 m) xbar₀).target) :
    (chartFiberMatrix xbar₀ u).PosDef := by
  let e := extChartAt (𝓡 m) xbar₀
  let triv := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) xbar₀
  let L := triv.symmL ℝ (e.symm u)
  have hsymm : (chartFiberMatrix xbar₀ u).IsSymm := by
    ext i j
    simp only [chartFiberMatrix, Matrix.transpose_apply, Matrix.of_apply]
    exact real_inner_comm _ _
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ x i)
  have hv : v ≠ 0 := fun hv0 ↦ hx (by
    ext i; exact congrFun (congrArg WithLp.ofLp hv0) i)
  have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * chartFiberMatrix xbar₀ u i j * xj) = ⟪L v, L v⟫_ℝ := by
    have hv_sum : v = ∑ i : Fin m, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [v, EuclideanSpace.single, Pi.single_apply]
    conv_rhs => rw [hv_sum, map_sum, sum_inner]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, star_trivial,
      chartFiberMatrix, Matrix.of_apply]
    dsimp only [L, e, triv]
    ring
  rw [hquad]
  have hxb : e.symm u ∈ triv.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hu
  have hne : L v ≠ 0 := by
    intro h0
    apply hv
    have h0' : triv.symm (e.symm u) v = 0 := by
      simpa [L, triv.symmL_apply (R := ℝ) hxb v] using h0
    rw [← triv.continuousLinearEquivAt_symm_apply ℝ (e.symm u) hxb] at h0'
    exact (triv.continuousLinearEquivAt ℝ (e.symm u) hxb).symm.map_eq_zero_iff.mp h0'
  exact real_inner_self_pos.mpr hne

end ChartGramMatrix

end WithFiberMetric

variable [IsManifold (𝓡 m) ∞ Mbar]
  [Bundle.RiemannianBundle (fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar)]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    (fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar)]

lemma contDiffOn_chartFiberMatrix_entry (xbar₀ : Mbar) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun u ↦ chartFiberMatrix xbar₀ u i j) (extChartAt (𝓡 m) xbar₀).target := by
  let e := extChartAt (𝓡 m) xbar₀
  let triv := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) xbar₀
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have : IsManifold (𝓡 m) ((∞ : ℕ∞ω) + 1) Mbar := by
    simpa using (inferInstance : IsManifold (𝓡 m) ∞ Mbar)
  let _ : ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m) : Mbar → Type _)
      (𝓡 m) := TangentBundle.contMDiffVectorBundle
  have hmaps : MapsTo e.symm e.target triv.baseSet := fun u hu ↦
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hu
  have hb_eq : ∀ k : Fin m, b k = EuclideanSpace.single k 1 := fun k ↦ by
    ext l; simp [b, EuclideanSpace.single]
  have hsec : ∀ k : Fin m, ContMDiffOn (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) ∞
      (fun xbar ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin m)) xbar (triv.localFrame b k xbar))
      triv.baseSet := fun k ↦ triv.contMDiffOn_localFrame_baseSet (n := ∞) b k
  have hinner : ContMDiffOn (𝓡 m) 𝓘(ℝ) ∞
      (fun xbar ↦ ⟪triv.localFrame b i xbar, triv.localFrame b j xbar⟫_ℝ) triv.baseSet :=
    ContMDiffOn.inner_bundle (IB := 𝓡 m) (n := ∞) (F := EuclideanSpace ℝ (Fin m))
      (E := fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar) (hsec i) (hsec j)
  have hcomp : ContDiffOn ℝ ∞
      (fun u ↦ ⟪triv.localFrame b i (e.symm u), triv.localFrame b j (e.symm u)⟫_ℝ) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hinner.comp (contMDiffOn_extChartAt_symm xbar₀) hmaps)
  refine hcomp.congr fun u hu ↦ ?_
  have hxb : e.symm u ∈ triv.baseSet := hmaps hu
  simp only [chartFiberMatrix, Matrix.of_apply, ← hb_eq]
  rw [TauCeti.Manifold.symmL_basis_eq_localFrame b hxb,
    TauCeti.Manifold.symmL_basis_eq_localFrame b hxb]

lemma contDiffOn_chartFiberMatrix (xbar₀ : Mbar) :
    ContDiffOn ℝ ∞ (chartFiberMatrix xbar₀) (extChartAt (𝓡 m) xbar₀).target := by
  have hsum : chartFiberMatrix xbar₀ =
      fun u ↦ ∑ i : Fin m, ∑ j : Fin m,
        chartFiberMatrix xbar₀ u i j • Matrix.single i j (1 : ℝ) := by
    ext u i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hsum]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (contDiffOn_chartFiberMatrix_entry xbar₀ i j).smul contDiffOn_const

end ManifoldProductDefs

/-! ### 2. Product Chart Pullback Bridge -/

section ProductChartBridge

variable (m : ℕ) (I : TopologicalSpace.Opens ℝ)
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]

/-- Coordinate domain `(I : Set ℝ) × extChartAt x̄₀.target` read in `ℝ^{m+1}` via `splitJoinCLE`.
-/
def prodChartDomain (xbar₀ : Mbar) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {z | z 0 ∈ (I : Set ℝ) ∧ tailVec z ∈ (extChartAt (𝓡 m) xbar₀).target}

/-- Definitional formula for `prodChartDomain`. -/
theorem prodChartDomain_def (xbar₀ : Mbar) :
    prodChartDomain m I xbar₀ =
      {z | z 0 ∈ (I : Set ℝ) ∧ tailVec z ∈ (extChartAt (𝓡 m) xbar₀).target} := by rfl

lemma isOpen_prodChartDomain (xbar₀ : Mbar) :
    IsOpen (prodChartDomain m I xbar₀) := by
  have h1 : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) | z 0 ∈ (I : Set ℝ)} :=
    I.isOpen.preimage (EuclideanSpace.proj (0 : Fin (m + 1))).continuous
  have h2 : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) |
      tailVec z ∈ (extChartAt (𝓡 m) xbar₀).target} :=
    (isOpen_extChartAt_target xbar₀).preimage tailVecCLM.continuous
  exact h1.inter h2

/-- Inverse product chart `ℝ^{m + 1} → ↥I × Mbar` centered at `p₀`. -/
noncomputable def prodChartSymm (p₀ : ↥I × Mbar) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    ↥I × Mbar :=
  (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).symm (splitJoinCLE.symm z)

/-- Forward product chart `↥I × Mbar → ℝ^{m + 1}` centered at `p₀`. -/
noncomputable def prodChartApply (p₀ : ↥I × Mbar) (p : ↥I × Mbar) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  splitJoinCLE (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀ p)

lemma prodChartSymm_def (p₀ : ↥I × Mbar) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    prodChartSymm m I p₀ z = (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).symm (splitJoinCLE.symm z) := by
  rfl

lemma prodChartApply_def (p₀ : ↥I × Mbar) (p : ↥I × Mbar) :
    prodChartApply m I p₀ p = splitJoinCLE (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀ p) := by rfl

lemma splitJoinCLE_symm_prodChartApply (p₀ p : ↥I × Mbar) :
    splitJoinCLE.symm (prodChartApply m I p₀ p) = extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀ p := by
  simp only [prodChartApply, ContinuousLinearEquiv.symm_apply_apply]

lemma splitJoinCLE_symm_mem_target {p₀ : ↥I × Mbar} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) :
    splitJoinCLE.symm z ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).target := by
  rw [extChartAt_prod, PartialEquiv.prod_target, TopologicalSpace.Opens.extChartAt_opens_target]
  exact ⟨hz.1, hz.2⟩

lemma prodChartSymm_mem_source {p₀ : ↥I × Mbar} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) :
    prodChartSymm m I p₀ z ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source := by
  refine (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).map_target ?_
  exact splitJoinCLE_symm_mem_target m I hz

lemma prodChartSymm_fst_val {p₀ : ↥I × Mbar} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) :
    (prodChartSymm m I p₀ z).1.1 = z 0 := by
  rw [prodChartSymm, extChartAt_prod, PartialEquiv.prod_coe_symm]
  simp only [splitJoinCLE_symm_apply]
  rw [TopologicalSpace.Opens.coe_extChartAt_symm_apply I p₀.1
    (by rw [TopologicalSpace.Opens.extChartAt_opens_target]; exact hz.1)]
  simp

lemma prodChartSymm_snd (p₀ : ↥I × Mbar) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    (prodChartSymm m I p₀ z).2 = (extChartAt (𝓡 m) p₀.2).symm (tailVec z) := by
  rw [prodChartSymm, extChartAt_prod, PartialEquiv.prod_coe_symm]
  rfl

lemma prodChartApply_zero (p₀ p : ↥I × Mbar) :
    prodChartApply m I p₀ p 0 = p.1.1 := by
  rw [prodChartApply, extChartAt_prod, PartialEquiv.prod_coe, splitJoinCLE_apply,
    joinVec_apply_zero]
  simp [TopologicalSpace.Opens.chartAt_eq]

lemma tailVec_prodChartApply (p₀ p : ↥I × Mbar) :
    tailVec (prodChartApply m I p₀ p) = extChartAt (𝓡 m) p₀.2 p.2 := by
  rw [prodChartApply, extChartAt_prod, PartialEquiv.prod_coe, splitJoinCLE_apply, tailVec_joinVec]

lemma prodChartApply_mem_prodChartDomain {p₀ p : ↥I × Mbar}
    (hp : p ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source) :
    prodChartApply m I p₀ p ∈ prodChartDomain m I p₀.2 := by
  have hp_tgt := (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).map_source hp
  rw [extChartAt_prod, PartialEquiv.prod_target,
    TopologicalSpace.Opens.extChartAt_opens_target] at hp_tgt
  refine ⟨?_, ?_⟩
  · change prodChartApply m I p₀ p 0 ∈ (I : Set ℝ)
    rw [prodChartApply_zero]; exact p.1.2
  · rw [tailVec_prodChartApply]; exact hp_tgt.2

lemma prodChartApply_prodChartSymm {p₀ : ↥I × Mbar} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) :
    prodChartApply m I p₀ (prodChartSymm m I p₀ z) = z := by
  simp only [prodChartApply, prodChartSymm]
  rw [(extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).right_inv (splitJoinCLE_symm_mem_target m I hz)]
  simp

lemma prodChartSymm_prodChartApply {p₀ p : ↥I × Mbar}
    (hp : p ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source) :
    prodChartSymm m I p₀ (prodChartApply m I p₀ p) = p := by
  simp only [prodChartSymm, prodChartApply, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).left_inv hp

lemma measurableSet_inter_preimage_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {U : Set α} (hU : IsOpen U) {f : α → β} (hf : ContinuousOn f U)
    {s : Set β} (hs : MeasurableSet s) :
    MeasurableSet (U ∩ f ⁻¹' s) := by
  have hres : Measurable (U.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  have himg : MeasurableSet (Subtype.val '' ((U.domRestrict f) ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr (hres hs)
  have heq : Subtype.val '' ((U.domRestrict f) ⁻¹' s) = U ∩ f ⁻¹' s := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy⟩, hmem, rfl⟩; exact ⟨hy, hmem⟩
    · rintro ⟨hxU, hxpre⟩; exact ⟨⟨x, hxU⟩, hxpre, rfl⟩
  rwa [heq] at himg

lemma measurableSet_prodChartApply_image
    [MeasurableSpace Mbar] [BorelSpace Mbar]
    (p₀ : ↥I × Mbar) {s : Set (↥I × Mbar)} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source) :
    MeasurableSet ((prodChartApply m I p₀) '' s) := by
  have heq : (prodChartApply m I p₀) '' s =
      prodChartDomain m I p₀.2 ∩ (prodChartSymm m I p₀) ⁻¹' s := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hp_src : p ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source := hs_sub hp
      refine ⟨prodChartApply_mem_prodChartDomain m I hp_src, ?_⟩
      change prodChartSymm m I p₀ (prodChartApply m I p₀ p) ∈ s
      rwa [prodChartSymm_prodChartApply m I hp_src]
    · rintro ⟨hz, hz_pre⟩
      exact ⟨prodChartSymm m I p₀ z, hz_pre, prodChartApply_prodChartSymm m I hz⟩
  rw [heq]
  have hcont : ContinuousOn (prodChartSymm m I p₀) (prodChartDomain m I p₀.2) := by
    have hsplit : Continuous (splitJoinCLE (m := m)).symm :=
      (splitJoinCLE (m := m)).symm.continuous
    refine (continuousOn_extChartAt_symm p₀).comp hsplit.continuousOn ?_
    intro z hz
    exact splitJoinCLE_symm_mem_target m I hz
  exact measurableSet_inter_preimage_of_continuousOn
    (isOpen_prodChartDomain m I p₀.2) hcont hs_meas

variable [IsManifold (𝓡 m) ∞ Mbar]

/-- Pullback of a tangent-bundle functional `F` on `↥I × Mbar` to `ℝ^{m + 1}` in the product
chart centered at `p₀`. -/
noncomputable def prodChartFinsler
    (F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ)
    (p₀ : ↥I × Mbar) (z y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  F (prodChartSymm m I p₀ z)
    ((trivializationAt (ℝ × EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m))) p₀).symm
        (prodChartSymm m I p₀ z) (splitJoinCLE.symm y))

/-- Definitional formula for `prodChartFinsler`. -/
theorem prodChartFinsler_def
    (F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ)
    (p₀ : ↥I × Mbar) (z y : EuclideanSpace ℝ (Fin (m + 1))) :
    prodChartFinsler m I F p₀ z y =
      F (prodChartSymm m I p₀ z)
        ((trivializationAt (ℝ × EuclideanSpace ℝ (Fin m))
          (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m))) p₀).symm
            (prodChartSymm m I p₀ z) (splitJoinCLE.symm y)) := by rfl

private lemma trivializationAt_opens_real_symmL (r₀ r : ↥I) (v : ℝ) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) r
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) r₀).symmL ℝ r v) =
      (NormedSpace.fromTangentSpace (r : ℝ)).symm v := by
  have hmem : r ∈ (chartAt ℝ r₀).source := by
    simp [Opens.chartAt_eq]
  rw [TangentBundle.symmL_trivializationAt_eq_core hmem, tangentBundleCore_coordChange_achart]
  have heq : (fun t : ℝ ↦ extChartAt 𝓘(ℝ, ℝ) r ((extChartAt 𝓘(ℝ, ℝ) r₀).symm t)) =ᶠ[𝓝
      (extChartAt 𝓘(ℝ, ℝ) r₀ r)] id := by
    have hI_mem : extChartAt 𝓘(ℝ, ℝ) r₀ r ∈ (I : Set ℝ) := by
      simp [Opens.chartAt_eq]
    filter_upwards [I.isOpen.mem_nhds hI_mem] with t ht
    change ((extChartAt 𝓘(ℝ, ℝ) r₀).symm t : ↥I).1 = t
    rw [TopologicalSpace.Opens.coe_extChartAt_symm_apply I r₀
      (by rw [TopologicalSpace.Opens.extChartAt_opens_target]; exact ht)]
    simp
  have hderiv : fderivWithin ℝ (extChartAt 𝓘(ℝ, ℝ) r ∘ (extChartAt 𝓘(ℝ, ℝ) r₀).symm)
      (Set.range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) r₀ r) = ContinuousLinearMap.id ℝ ℝ := by
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    change fderiv ℝ (fun t : ℝ ↦ extChartAt 𝓘(ℝ, ℝ) r ((extChartAt 𝓘(ℝ, ℝ) r₀).symm t))
      (extChartAt 𝓘(ℝ, ℝ) r₀ r) = ContinuousLinearMap.id ℝ ℝ
    rw [heq.fderiv_eq, fderiv_id]
  have h1 : tangentCoordChange 𝓘(ℝ, ℝ) r₀ r r v = v := by
    rw [tangentCoordChange_def]
    exact DFunLike.congr_fun hderiv v
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact h1

lemma prodChartFinsler_manifoldWarpedFinslerOfPhi
    [Bundle.RiemannianBundle (fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar)]
    (phi : ℝ → ℝ → ℝ) (p₀ : ↥I × Mbar) {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀ z y =
      warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi z y := by
  let Iprod := 𝓘(ℝ, ℝ).prod (𝓡 m)
  let p := prodChartSymm m I p₀ z
  let triv := trivializationAt (ℝ × EuclideanSpace ℝ (Fin m)) (TangentSpace Iprod) p₀
  have hp_src : p ∈ (extChartAt Iprod p₀).source := prodChartSymm_mem_source m I hz
  have hp_csrc : p ∈ (chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) p₀).source := by
    simpa [extChartAt_source] using hp_src
  have hp_base : p ∈ triv.baseSet := by
    simpa [triv, TangentBundle.trivializationAt_baseSet] using hp_csrc
  let w : TangentSpace Iprod p := triv.symm p (splitJoinCLE.symm y)
  have hw_eq : w = triv.symmL ℝ p (splitJoinCLE.symm y) :=
    (triv.symmL_apply (R := ℝ) hp_base (splitJoinCLE.symm y)).symm
  have hprod := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
    (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) hp_csrc (splitJoinCLE.symm y)
  rw [← hw_eq] at hprod
  have hrad : radialTangent p w = y 0 := by
    rw [radialTangent, hprod]
    simp only [splitJoinCLE_symm_apply]
    rw [trivializationAt_opens_real_symmL I p₀.1 p.1 (y 0)]
    simp
  have hfib : fiberTangent p w =
      (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p₀.2).symmL ℝ p.2
        (tailVec y) := by
    rw [fiberTangent, hprod]; rfl
  have hp2_src : p.2 ∈ (chartAt (EuclideanSpace ℝ (Fin m)) p₀.2).source := by
    have hp' := hp_csrc
    rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] at hp'
    exact hp'.2
  have hp2_base : p.2 ∈
      (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p₀.2).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hp2_src
  let triv2 := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p₀.2
  have hfib_zero : fiberTangent p w = 0 ↔ tailVec y = 0 := by
    rw [hfib, triv2.symmL_apply (R := ℝ) hp2_base (tailVec y),
      ← triv2.continuousLinearEquivAt_symm_apply ℝ p.2 hp2_base]
    exact (triv2.continuousLinearEquivAt ℝ p.2 hp2_base).symm.map_eq_zero_iff
  have hnorm : ‖fiberTangent p w‖ = baseAlpha (chartFiberMatrix p₀.2) (tailVec z) (tailVec y) := by
    rw [hfib, norm_eq_sqrt_real_inner, baseAlpha_apply, riemannianNorm_apply]
    congr 1
    have hy_sum : tailVec y = ∑ i : Fin m, (tailVec y i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    have hp2_eq : p.2 = (extChartAt (𝓡 m) p₀.2).symm (tailVec z) := prodChartSymm_snd m I p₀ z
    have hinner_eq :
        ⟪triv2.symmL ℝ p.2 (tailVec y), triv2.symmL ℝ p.2 (tailVec y)⟫_ℝ =
          ⟪triv2.symmL ℝ ((extChartAt (𝓡 m) p₀.2).symm (tailVec z)) (tailVec y),
            triv2.symmL ℝ ((extChartAt (𝓡 m) p₀.2).symm (tailVec z)) (tailVec y)⟫_ℝ := by
      rw [hp2_eq]
    calc ⟪triv2.symmL ℝ p.2 (tailVec y), triv2.symmL ℝ p.2 (tailVec y)⟫_ℝ
        = ⟪triv2.symmL ℝ ((extChartAt (𝓡 m) p₀.2).symm (tailVec z))
              (∑ i : Fin m, (tailVec y i) • EuclideanSpace.single i (1 : ℝ)),
            triv2.symmL ℝ ((extChartAt (𝓡 m) p₀.2).symm (tailVec z))
              (∑ j : Fin m, (tailVec y j) • EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
          rw [hinner_eq, ← hy_sum]
      _ = ∑ i : Fin m, (tailVec y i) * ∑ j : Fin m,
            chartFiberMatrix p₀.2 (tailVec z) i j * (tailVec y j) := by
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [map_smul, real_inner_smul_left, real_inner_smul_right,
            chartFiberMatrix, Matrix.of_apply]
          dsimp only [triv2]
          ring
      _ = (tailVec y).ofLp ⬝ᵥ (chartFiberMatrix p₀.2 (tailVec z) *ᵥ (tailVec y).ofLp) := by
          simp [dotProduct, Matrix.mulVec]
  have hp1_val : p.1.1 = z 0 := prodChartSymm_fst_val m I hz
  dsimp only [prodChartFinsler]
  change manifoldWarpedFinslerOfPhi I Mbar phi p w =
    warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi z y
  classical
  rw [manifoldWarpedFinslerOfPhi_def, warpedFinslerOfPhi_def]
  by_cases htv : tailVec y = 0
  · have hft : fiberTangent p w = 0 := hfib_zero.mpr htv
    simp only [hft, htv, ↓reduceIte, hrad, hp1_val]
  · have hft : fiberTangent p w ≠ 0 := mt hfib_zero.mp htv
    simp only [hft, htv, ↓reduceIte, manifoldWarpedRatio, hrad, hnorm, hp1_val, warpedRatio_def]

lemma prodChartFinsler_manifoldWarpedFinslerOfW
    [Bundle.RiemannianBundle (fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar)]
    (w : ℝ → ℝ → ℝ) (p₀ : ↥I × Mbar) {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    prodChartFinsler m I (manifoldWarpedFinslerOfW I Mbar w) p₀ z y =
      warpedFinslerOfW (chartFiberMatrix p₀.2) w z y :=
  prodChartFinsler_manifoldWarpedFinslerOfPhi m I _ p₀ hz y

/-- An intrinsic smooth Finsler metric on `M = ↥I × Mbar` is a fiberwise Minkowski norm that is
`C^∞` on the slit tangent bundle `TM \ 0`. -/
def IsManifoldProductFinsler
    (F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ) : Prop :=
  (∀ p : ↥I × Mbar,
    IsMinkowskiNorm (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
      F p ((tangentSpaceCastModel (𝓘(ℝ, ℝ).prod (𝓡 m)) p).symm (splitJoinCLE.symm y)))) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)).tangent 𝓘(ℝ) ∞
    (fun q : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) (↥I × Mbar) ↦ F q.proj q.snd)
    {q : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) (↥I × Mbar) | q.snd ≠ 0}

private lemma isMinkowskiNorm_prodChartFinsler_iff
    (F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ)
    (p₀ : ↥I × Mbar) {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) :
    IsMinkowskiNorm (prodChartFinsler m I F p₀ z) ↔
      IsMinkowskiNorm (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        F (prodChartSymm m I p₀ z)
          ((tangentSpaceCastModel (𝓘(ℝ, ℝ).prod (𝓡 m))
            (prodChartSymm m I p₀ z)).symm (splitJoinCLE.symm y))) := by
  let Iprod := 𝓘(ℝ, ℝ).prod (𝓡 m)
  let p := prodChartSymm m I p₀ z
  let triv := trivializationAt (ℝ × EuclideanSpace ℝ (Fin m)) (TangentSpace Iprod) p₀
  have hp_base : p ∈ triv.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
      (splitJoinCLE_symm_mem_target m I hz)
  let e1 : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] TangentSpace Iprod p :=
    splitJoinCLE.symm.trans (triv.continuousLinearEquivAt ℝ p hp_base).symm
  let e2 : TangentSpace Iprod p ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (tangentSpaceCastModel Iprod p).trans splitJoinCLE
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := e1.trans e2
  have h1 : (fun y ↦ F p ((tangentSpaceCastModel Iprod p).symm (splitJoinCLE.symm y))) ∘ e =
      prodChartFinsler m I F p₀ z := by
    ext y
    simp only [Function.comp_apply, e, ContinuousLinearEquiv.trans_apply, e2, e1,
      ContinuousLinearEquiv.symm_apply_apply, prodChartFinsler]
    dsimp only [triv]
    rw [triv.continuousLinearEquivAt_symm_apply ℝ p hp_base]
  have h2 : prodChartFinsler m I F p₀ z ∘ e.symm =
      fun y ↦ F p ((tangentSpaceCastModel Iprod p).symm (splitJoinCLE.symm y)) := by
    ext y
    simp only [Function.comp_apply, prodChartFinsler, e, e2, e1,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.symm_apply_apply]
    dsimp only [triv]
    rw [← triv.continuousLinearEquivAt_symm_apply ℝ p hp_base,
      ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨fun hc ↦ h2 ▸ hc.comp_continuousLinearMap (L := e.symm.toContinuousLinearMap)
      e.symm.injective,
    fun hm ↦ h1 ▸ hm.comp_continuousLinearMap (L := e.toContinuousLinearMap) e.injective⟩

theorem isManifoldProductFinsler_iff_chart
    (F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ) :
    IsManifoldProductFinsler m I F ↔
      ∀ p₀ : ↥I × Mbar,
        IsSmoothFinslerMetricOn (prodChartFinsler m I F p₀) (prodChartDomain m I p₀.2) := by
  let Iprod := 𝓘(ℝ, ℝ).prod (𝓡 m)
  constructor
  · rintro ⟨hmink, hcont⟩ p₀
    let triv := trivializationAt (ℝ × EuclideanSpace ℝ (Fin m)) (TangentSpace Iprod) p₀
    let S : Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
      prodChartDomain m I p₀.2 ×ˢ ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ : Set _)
    let Ψ : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) →
        TangentBundle Iprod (↥I × Mbar) :=
      fun q ↦ TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin m)) (prodChartSymm m I p₀ q.1)
        (triv.symm (prodChartSymm m I p₀ q.1) (splitJoinCLE.symm q.2))
    have hΨ_src : MapsTo Ψ S triv.source := fun _ hq ↦
      triv.mem_source.mpr (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
        (splitJoinCLE_symm_mem_target m I hq.1))
    have hΨ_smooth : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) Iprod.tangent ∞ Ψ S := by
      refine (triv.contMDiffOn_iff hΨ_src).mpr ⟨?_, ?_⟩
      · have hsplit : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
            𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ (splitJoinCLE (m := m)).symm :=
          (splitJoinCLE (m := m)).symm.toContinuousLinearMap.contDiff.contMDiff
        exact (contMDiffOn_extChartAt_symm p₀).comp
          (hsplit.comp contMDiff_fst).contMDiffOn fun q hq ↦ splitJoinCLE_symm_mem_target m I hq.1
      · have hsplit : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (m + 1)) ×
            EuclideanSpace ℝ (Fin (m + 1)) ↦ (splitJoinCLE (m := m)).symm q.2) :=
          (splitJoinCLE (m := m)).symm.toContinuousLinearMap.contDiff.comp contDiff_snd
        refine (contMDiffOn_prod_modelWithCornersSelf_iff.mpr hsplit.contMDiff.contMDiffOn).congr
          fun q hq ↦ ?_
        have hxb := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
          (splitJoinCLE_symm_mem_target m I hq.1)
        exact congrArg Prod.snd (triv.apply_mk_symm hxb (splitJoinCLE.symm q.2))
    have hΨ_slit : MapsTo Ψ S {q : TangentBundle Iprod (↥I × Mbar) | q.snd ≠ 0} :=
      fun q hq hzero ↦ hq.2 (by
        have hxb := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
          (splitJoinCLE_symm_mem_target m I hq.1)
        have h0 : (triv ⟨prodChartSymm m I p₀ q.1, (Ψ q).snd⟩).2 = 0 := by
          rw [hzero]; exact (triv.linear ℝ hxb).map_zero
        have hmk : (triv ⟨prodChartSymm m I p₀ q.1, (Ψ q).snd⟩).2 = splitJoinCLE.symm q.2 :=
          congrArg Prod.snd (triv.apply_mk_symm hxb (splitJoinCLE.symm q.2))
        rw [hmk] at h0
        exact (splitJoinCLE (m := m)).symm.map_eq_zero_iff.mp h0)
    have hcomp : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) 𝓘(ℝ) ∞
        (Function.uncurry (prodChartFinsler m I F p₀)) S :=
      (hcont.comp hΨ_smooth hΨ_slit).congr fun q _ ↦ by
        simp only [Function.comp_apply, Ψ, triv]
        rfl
    refine ⟨contMDiffOn_iff_contDiffOn.mp (contMDiffOn_prod_modelWithCornersSelf_iff.mp hcomp),
      fun z hz ↦ ?_⟩
    exact (isMinkowskiNorm_prodChartFinsler_iff m I F p₀ hz).mpr (hmink _)
  · intro hchart
    refine ⟨fun p ↦ ?_, fun q hq ↦ ?_⟩
    · have hp_dom : prodChartApply m I p p ∈ prodChartDomain m I p.2 := by
        simp only [prodChartDomain, mem_ofPred_eq, prodChartApply_zero, tailVec_prodChartApply]
        exact ⟨p.1.2, (extChartAt (𝓡 m) p.2).map_source (mem_extChartAt_source p.2)⟩
      have hmink := (isMinkowskiNorm_prodChartFinsler_iff m I F p hp_dom).mp ((hchart p).2 _ hp_dom)
      have hself : prodChartSymm m I p (prodChartApply m I p p) = p :=
        prodChartSymm_prodChartApply m I (mem_extChartAt_source p)
      rw [hself] at hmink
      exact hmink
    · let p₀ := q.proj
      let triv := trivializationAt (ℝ × EuclideanSpace ℝ (Fin m)) (TangentSpace Iprod) p₀
      let S : Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
        prodChartDomain m I p₀.2 ×ˢ ({(0 : EuclideanSpace ℝ (Fin (m + 1)))}ᶜ : Set _)
      let Θ : TangentBundle Iprod (↥I × Mbar) →
          EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) :=
        fun r ↦ (prodChartApply m I p₀ r.proj, splitJoinCLE (triv r).2)
      have hq_base : q.proj ∈ triv.baseSet := mem_baseSet_trivializationAt _ _ p₀
      have hq_src : q ∈ triv.source := triv.mem_source.mpr hq_base
      have hΘ_maps : MapsTo Θ (triv.source ∩ {r | r.snd ≠ 0}) S := by
        rintro r ⟨hr_src, hr_ne⟩
        have hr_base : r.proj ∈ triv.baseSet := triv.mem_source.mp hr_src
        have hr_csrc : r.proj ∈ (extChartAt Iprod p₀).source := by
          simpa [triv, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hr_base
        have hr_tgt := (extChartAt Iprod p₀).map_source hr_csrc
        rw [extChartAt_prod, PartialEquiv.prod_target, PartialEquiv.prod_coe,
          TopologicalSpace.Opens.extChartAt_opens_target] at hr_tgt
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change prodChartApply m I p₀ r.proj 0 ∈ (I : Set ℝ)
          rw [prodChartApply_zero m I p₀ r.proj]
          exact r.proj.1.2
        · change tailVec (prodChartApply m I p₀ r.proj) ∈ (extChartAt (𝓡 m) p₀.2).target
          rw [tailVec_prodChartApply]
          exact hr_tgt.2
        · intro h0
          apply hr_ne
          have hlin : (triv r).2 = 0 := (splitJoinCLE (m := m)).map_eq_zero_iff.mp h0
          have hr_eq : triv.symm r.proj (triv r).2 = r.snd := by
            rw [← triv.continuousLinearEquivAt_symm_apply ℝ r.proj hr_base]
            exact (triv.continuousLinearEquivAt ℝ r.proj hr_base).symm_apply_apply r.snd
          rw [← hr_eq, hlin, ← triv.symmL_apply (R := ℝ) hr_base 0]
          exact (triv.symmL ℝ r.proj).map_zero
      have hΘ_smooth : ContMDiffOn Iprod.tangent
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) ∞
          Θ (triv.source ∩ {r | r.snd ≠ 0}) := by
        have h1 : ContMDiffOn Iprod.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
            (fun r ↦ prodChartApply m I p₀ r.proj) (triv.source ∩ {r | r.snd ≠ 0}) := by
          have hsplit : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m))
              𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ (splitJoinCLE (m := m)) :=
            (splitJoinCLE (m := m)).toContinuousLinearMap.contDiff.contMDiff
          have hmaps_csrc : MapsTo TotalSpace.proj (triv.source ∩ {r | r.snd ≠ 0})
              (chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) p₀).source := fun r hr ↦ by
            simpa [triv, TangentBundle.trivializationAt_baseSet] using triv.mem_source.mp hr.1
          exact hsplit.comp_contMDiffOn ((contMDiffOn_extChartAt (I := Iprod) (x := p₀)).comp
            ((contMDiffOn_proj _).mono inter_subset_left) hmaps_csrc)
        have h2 : ContMDiffOn Iprod.tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
            (fun r ↦ splitJoinCLE ((triv r).2)) (triv.source ∩ {r | r.snd ≠ 0}) := by
          have hsplit : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m))
              𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ (splitJoinCLE (m := m)) :=
            (splitJoinCLE (m := m)).toContinuousLinearMap.contDiff.contMDiff
          have htriv_snd : ContMDiffOn Iprod.tangent 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞
              (fun r ↦ (triv r).2) triv.source :=
            ((triv.contMDiffOn_iff (mapsTo_id triv.source)).mp contMDiffOn_id).2
          exact hsplit.comp_contMDiffOn (htriv_snd.mono inter_subset_left)
        exact h1.prodMk h2
      have hchart_md : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) 𝓘(ℝ) ∞
          (Function.uncurry (prodChartFinsler m I F p₀)) S :=
        contMDiffOn_prod_modelWithCornersSelf_iff.mpr (contMDiffOn_iff_contDiffOn.mpr (hchart p₀).1)
      have hF_smooth : ContMDiffOn Iprod.tangent 𝓘(ℝ) ∞
          (Function.uncurry (prodChartFinsler m I F p₀) ∘ Θ) (triv.source ∩ {r | r.snd ≠ 0}) :=
        hchart_md.comp hΘ_smooth hΘ_maps
      have h_congr : EqOn (fun r ↦ F r.proj r.snd)
          (Function.uncurry (prodChartFinsler m I F p₀) ∘ Θ) (triv.source ∩ {r | r.snd ≠ 0}) := by
        intro r hr
        have hr_base : r.proj ∈ triv.baseSet := triv.mem_source.mp hr.1
        have hr_csrc : r.proj ∈ (extChartAt Iprod p₀).source := by
          simpa [triv, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hr_base
        have hr_eq : triv.symm r.proj (triv r).2 = r.snd := by
          rw [← triv.continuousLinearEquivAt_symm_apply ℝ r.proj hr_base]
          exact (triv.continuousLinearEquivAt ℝ r.proj hr_base).symm_apply_apply r.snd
        have hsym : prodChartSymm m I p₀ (prodChartApply m I p₀ r.proj) = r.proj :=
          prodChartSymm_prodChartApply m I hr_csrc
        simp only [Function.comp_apply, Function.uncurry_apply_pair, Θ, prodChartFinsler,
          ContinuousLinearEquiv.symm_apply_apply]
        rw [hsym]
        dsimp only [triv]
        rw [hr_eq]
      have h_eq_set : triv.source ∩ {r : TangentBundle Iprod (↥I × Mbar) | r.snd ≠ 0} =
          triv.source ∩ (fun r : TangentBundle Iprod (↥I × Mbar) ↦ (triv r).2) ⁻¹'
            ({(0 : ℝ × EuclideanSpace ℝ (Fin m))}ᶜ) := by
        ext r
        refine ⟨fun hr ↦ ⟨hr.1, fun h0 ↦ hr.2 ?_⟩, fun hr ↦ ⟨hr.1, fun h0 ↦ hr.2 ?_⟩⟩
        · have hr_base : r.proj ∈ triv.baseSet := triv.mem_source.mp hr.1
          have hr_eq : triv.symm r.proj (triv r).2 = r.snd := by
            rw [← triv.continuousLinearEquivAt_symm_apply ℝ r.proj hr_base]
            exact (triv.continuousLinearEquivAt ℝ r.proj hr_base).symm_apply_apply r.snd
          rw [← hr_eq, show (triv r).2 = 0 from h0, ← triv.symmL_apply (R := ℝ) hr_base 0]
          exact (triv.symmL ℝ r.proj).map_zero
        · have hr_base : r.proj ∈ triv.baseSet := triv.mem_source.mp hr.1
          have hr_r : r = ⟨r.proj, 0⟩ := TotalSpace.ext rfl (heq_of_eq h0)
          change (triv r).2 = 0
          rw [hr_r]
          exact (triv.linear ℝ hr_base).map_zero
      have htriv_cont : ContinuousOn (fun r : TangentBundle Iprod (↥I × Mbar) ↦ (triv r).2)
          triv.source := continuousOn_snd.comp triv.continuousOn_toFun (mapsTo_univ _ _)
      have hopen : IsOpen (triv.source ∩ {r : TangentBundle Iprod (↥I × Mbar) | r.snd ≠ 0}) := by
        rw [h_eq_set]
        exact htriv_cont.isOpen_inter_preimage triv.open_source isOpen_compl_singleton
      exact ((hF_smooth.congr h_congr).contMDiffAt (hopen.mem_nhds ⟨hq_src, hq⟩)).contMDiffWithinAt

end ProductChartBridge

/-! ### 3. Chart-Level Fundamental Determinant, Spray, and Isotropic $E$-Curvature -/

section CongruenceHelpers

private lemma sprayRHS_congr {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hEq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) (y : EuclideanSpace ℝ (Fin n)) :
    sprayRHS F₁ x y = sprayRHS F₂ x y := by
  have h1 : (fun z' ↦ velDerivHalfSq F₁ z' y) =ᶠ[𝓝 x]
      fun z' ↦ velDerivHalfSq F₂ z' y := by
    filter_upwards [hU.mem_nhds hx] with z' hz'
    have hFz : F₁ z' = F₂ z' := funext (hEq z' hz')
    rw [velDerivHalfSq_def, velDerivHalfSq_def, hFz]
  have h2 : (fun z' ↦ halfSq (F₁ z') y) =ᶠ[𝓝 x] fun z' ↦ halfSq (F₂ z') y := by
    filter_upwards [hU.mem_nhds hx] with z' hz'
    rw [halfSq_apply, halfSq_apply, hEq z' hz']
  ext u
  rw [sprayRHS_apply, sprayRHS_apply, posDerivHalfSq_apply, posDerivHalfSq_apply,
    h1.fderiv_eq, h2.fderiv_eq]

private lemma sprayCoeff_congr {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hEq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) (y : EuclideanSpace ℝ (Fin n)) :
    sprayCoeff F₁ x y = sprayCoeff F₂ x y := by
  have hFx : F₁ x = F₂ x := funext (hEq x hx)
  ext i
  rw [sprayCoeff_apply, sprayCoeff_apply, hFx]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [sprayRHS_congr hU hx hEq]

private lemma sprayDiv_congr {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hEq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) (y : EuclideanSpace ℝ (Fin n)) :
    sprayDiv F₁ x y = sprayDiv F₂ x y := by
  have hs : sprayCoeff F₁ x = sprayCoeff F₂ x := funext (sprayCoeff_congr hU hx hEq)
  simp only [sprayDiv_def, nonlinearConn_def, hs]

private lemma meanBerwaldCurvature_congr {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hEq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) (y : EuclideanSpace ℝ (Fin n)) :
    meanBerwaldCurvature F₁ x y = meanBerwaldCurvature F₂ x y := by
  have hs : sprayCoeff F₁ x = sprayCoeff F₂ x := funext (sprayCoeff_congr hU hx hEq)
  have hn : nonlinearConn F₁ x = nonlinearConn F₂ x := funext fun w ↦ by
    rw [nonlinearConn_def, nonlinearConn_def, hs]
  have hb : berwaldConn F₁ x = berwaldConn F₂ x := funext fun w ↦ by
    rw [berwaldConn_def, berwaldConn_def, hn]
  have hB : berwaldCurvature F₁ x y = berwaldCurvature F₂ x y := by
    rw [berwaldCurvature_def, berwaldCurvature_def, hb]
  rw [meanBerwaldCurvature_def, meanBerwaldCurvature_def, hB]

lemma isIsotropicECurvatureOn_congr {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hEq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hc : ∀ z ∈ U, c₁ z = c₂ z) :
    IsIsotropicECurvatureOn F₁ U c₁ ↔ IsIsotropicECurvatureOn F₂ U c₂ := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have hFx : F₁ x = F₂ x := funext (hEq x hx)
    rw [← meanBerwaldCurvature_congr hU hx hEq y, ← hFx, ← hc x hx]
    exact h x hx y hy
  · have hFx : F₁ x = F₂ x := funext (hEq x hx)
    rw [meanBerwaldCurvature_congr hU hx hEq y, hFx, hc x hx]
    exact h x hx y hy

lemma sCurvatureWith_congr {n : ℕ}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hσ : ∀ z ∈ U, σ₁ z = σ₂ z) (hEq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w)
    (y : EuclideanSpace ℝ (Fin n)) :
    sCurvatureWith σ₁ F₁ x y = sCurvatureWith σ₂ F₂ x y := by
  have h_ev : Function.uncurry (distortionWith σ₁ F₁) =ᶠ[𝓝 (x, y)]
      Function.uncurry (distortionWith σ₂ F₂) := by
    have hnh : ∀ᶠ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in 𝓝 (x, y),
        q.1 ∈ U := continuousAt_fst.eventually (hU.mem_nhds hx)
    filter_upwards [hnh] with q hq
    have hFq : F₁ q.1 = F₂ q.1 := funext (hEq q.1 hq)
    dsimp only [Function.uncurry]
    rw [distortionWith_apply, distortionWith_apply, hσ q.1 hq, hFq]
  rw [sCurvatureWith_def, sCurvatureWith_def, h_ev.fderiv_eq, sprayCoeff_congr hU hx hEq]

lemma isIsotropicSCurvatureOn_congr {n : ℕ}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hσ : ∀ z ∈ U, σ₁ z = σ₂ z) (hEq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hc : ∀ z ∈ U, c₁ z = c₂ z) :
    IsIsotropicSCurvatureOn σ₁ F₁ U c₁ ↔ IsIsotropicSCurvatureOn σ₂ F₂ U c₂ := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [← sCurvatureWith_congr hU hx hσ hEq y, ← hc x hx, ← hEq x hx y]
    exact h x hx y hy
  · rw [sCurvatureWith_congr hU hx hσ hEq y, hc x hx, hEq x hx y]
    exact h x hx y hy

lemma isSmoothFinslerMetricOn_congr {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hEq : ∀ z ∈ U, ∀ w, F₁ z w = F₂ z w) :
    IsSmoothFinslerMetricOn F₁ U ↔ IsSmoothFinslerMetricOn F₂ U := by
  refine ⟨fun ⟨hc, hm⟩ ↦ ⟨hc.congr fun q hq ↦ (hEq q.1 hq.1 q.2).symm, fun x hx ↦ ?_⟩,
    fun ⟨hc, hm⟩ ↦ ⟨hc.congr fun q hq ↦ hEq q.1 hq.1 q.2, fun x hx ↦ ?_⟩⟩
  · rw [← funext (hEq x hx)]; exact hm x hx
  · rw [funext (hEq x hx)]; exact hm x hx

end CongruenceHelpers

section ManifoldCurvatureLift

variable {m : ℕ} {I : TopologicalSpace.Opens ℝ}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
  [IsManifold (𝓡 m) ∞ Mbar] [Bundle.RiemannianBundle (fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar)]

/-- **Determinant of the fundamental tensor in `w`-form on `M = I × M̄` (Section 2).** -/
theorem det_fundamentalMatrix_prodChartFinsler_manifoldWarpedFinslerOfW
    {w ws wss : ℝ → ℝ → ℝ} (p₀ : ↥I × Mbar)
    {z y : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) (hy : tailVec y ≠ 0)
    (hw_nonneg : ∀ᶠ s' in 𝓝 (warpedRatio (chartFiberMatrix p₀.2) z y), 0 ≤ w (z 0) s')
    (hws : ∀ᶠ s' in 𝓝 (warpedRatio (chartFiberMatrix p₀.2) z y),
      HasDerivAt (w (z 0)) (ws (z 0) s') s')
    (hwss : HasDerivAt (ws (z 0)) (wss (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y))
      (warpedRatio (chartFiberMatrix p₀.2) z y)) :
    (fundamentalMatrix (prodChartFinsler m I (manifoldWarpedFinslerOfW I Mbar w) p₀ z) y).det =
      (1 / 2 ^ (m + 1) : ℝ) *
        (warpedChi w ws (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y)) ^ (m - 1) *
        warpedLambda w ws wss (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y) *
        (chartFiberMatrix p₀.2 (tailVec z)).det := by
  have hFz : prodChartFinsler m I (manifoldWarpedFinslerOfW I Mbar w) p₀ z =
      warpedFinslerOfW (chartFiberMatrix p₀.2) w z :=
    funext fun v ↦ prodChartFinsler_manifoldWarpedFinslerOfW m I w p₀ hz v
  rw [hFz]
  exact det_fundamentalMatrix_warpedFinslerOfW (posDef_chartFiberMatrix p₀.2 hz.2) hy
    hw_nonneg hws hwss

/-- **Determinant of the fundamental tensor in `φ`-form on `M = I × M̄` (Eq. (3)).** -/
theorem det_fundamentalMatrix_prodChartFinsler_manifoldWarpedFinslerOfPhi
    {phi phis phiss : ℝ → ℝ → ℝ} (p₀ : ↥I × Mbar)
    {z y : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) (hy : tailVec y ≠ 0)
    (hphi_nonneg : ∀ s', 0 ≤ phi (z 0) s')
    (hphis : ∀ᶠ s' in 𝓝 (warpedRatio (chartFiberMatrix p₀.2) z y),
      HasDerivAt (phi (z 0)) (phis (z 0) s') s')
    (hphiss : HasDerivAt (phis (z 0)) (phiss (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y))
      (warpedRatio (chartFiberMatrix p₀.2) z y)) :
    (fundamentalMatrix
        (prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀ z) y).det =
      (phi (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y)) ^ (m + 2) *
        phiss (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y) *
        (phi (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y) -
          warpedRatio (chartFiberMatrix p₀.2) z y *
            phis (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y)) ^ (m - 1) *
        (chartFiberMatrix p₀.2 (tailVec z)).det := by
  have hFz : prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀ z =
      warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi z :=
    funext fun v ↦ prodChartFinsler_manifoldWarpedFinslerOfPhi m I phi p₀ hz v
  rw [hFz]
  exact det_fundamentalMatrix_warpedFinslerOfPhi (posDef_chartFiberMatrix p₀.2 hz.2) hy
    hphi_nonneg hphis hphiss

variable [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
  (fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar)]

/-- **Lemma 2.1 (geodesic spray coefficients on `M = I × M̄`, Eq. (5)).** -/
theorem sprayCoeff_prodChartFinsler_manifoldWarpedFinslerOfW_eq
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    (p₀ : ↥I × Mbar) {z y : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) (hy : tailVec y ≠ 0)
    (hzW : (z 0, warpedRatio (chartFiberMatrix p₀.2) z y) ∈ Wdom)
    (hFz : IsMinkowskiNorm (prodChartFinsler m I (manifoldWarpedFinslerOfW I Mbar w) p₀ z))
    (hΛ : warpedLambda w ws wss (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y) ≠ 0) :
    sprayCoeff (prodChartFinsler m I (manifoldWarpedFinslerOfW I Mbar w) p₀) z y =
      joinVec
        (warpedPhi w ws wss wr wrs (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y) *
          (baseAlpha (chartFiberMatrix p₀.2) (tailVec z) (tailVec y)) ^ 2)
        (sprayCoeff (fun xbar ybar ↦ baseAlpha (chartFiberMatrix p₀.2) xbar ybar)
            (tailVec z) (tailVec y) +
          (warpedPsi w ws wss wr wrs (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y) *
            baseAlpha (chartFiberMatrix p₀.2) (tailVec z) (tailVec y)) • tailVec y) := by
  have hEq : ∀ z' ∈ prodChartDomain m I p₀.2, ∀ v,
      prodChartFinsler m I (manifoldWarpedFinslerOfW I Mbar w) p₀ z' v =
        warpedFinslerOfW (chartFiberMatrix p₀.2) w z' v :=
    fun z' hz' v ↦ prodChartFinsler_manifoldWarpedFinslerOfW m I w p₀ hz' v
  rw [sprayCoeff_congr (isOpen_prodChartDomain m I p₀.2) hz hEq]
  have hFz' : IsMinkowskiNorm (warpedFinslerOfW (chartFiberMatrix p₀.2) w z) := by
    rwa [← funext (hEq z hz)]
  exact sprayCoeff_warpedFinslerOfW_eq (isOpen_extChartAt_target p₀.2)
    ((contDiffOn_chartFiberMatrix p₀.2).of_le (by simp)) hWdom hw_cd hw_nonneg hws hwss hwr hwrs
    hz.2 (fun _ hu ↦ posDef_chartFiberMatrix p₀.2 hu) hy hzW hFz' hΛ

/-- **Spray divergence on `M = I × M̄` (Eq. (21)).** -/
theorem sprayDiv_prodChartFinsler_manifoldWarpedFinslerOfW
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hw_nonneg : ∀ p ∈ Wdom, 0 ≤ w p.1 p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfW I Mbar w))
    (p₀ : ↥I × Mbar) {z y : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ prodChartDomain m I p₀.2) (hy : tailVec y ≠ 0)
    (hzW : (z 0, warpedRatio (chartFiberMatrix p₀.2) z y) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : HasDerivAt (warpedPhi w ws wss wr wrs (z 0))
      (Phis (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y))
      (warpedRatio (chartFiberMatrix p₀.2) z y))
    (hPsis : HasDerivAt (warpedPsi w ws wss wr wrs (z 0))
      (Psis (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y))
      (warpedRatio (chartFiberMatrix p₀.2) z y)) :
    sprayDiv (prodChartFinsler m I (manifoldWarpedFinslerOfW I Mbar w) p₀) z y =
      sprayDiv (fun xbar ybar ↦ baseAlpha (chartFiberMatrix p₀.2) xbar ybar)
          (tailVec z) (tailVec y) +
        baseAlpha (chartFiberMatrix p₀.2) (tailVec z) (tailVec y) *
          warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
            (z 0) (warpedRatio (chartFiberMatrix p₀.2) z y) := by
  have hEq : ∀ z' ∈ prodChartDomain m I p₀.2, ∀ v,
      prodChartFinsler m I (manifoldWarpedFinslerOfW I Mbar w) p₀ z' v =
        warpedFinslerOfW (chartFiberMatrix p₀.2) w z' v :=
    fun z' hz' v ↦ prodChartFinsler_manifoldWarpedFinslerOfW m I w p₀ hz' v
  rw [sprayDiv_congr (isOpen_prodChartDomain m I p₀.2) hz hEq]
  have hFp₀ : IsSmoothFinslerMetricOn (warpedFinslerOfW (chartFiberMatrix p₀.2) w)
      (prodChartDomain m I p₀.2) :=
    (isSmoothFinslerMetricOn_congr hEq).mp ((isManifoldProductFinsler_iff_chart m I _).mp hF p₀)
  exact sprayDiv_warpedFinslerOfW (isOpen_extChartAt_target p₀.2)
    (contDiffOn_chartFiberMatrix p₀.2) hWdom hw_cd hw_nonneg hws hwss hwr hwrs
    (isOpen_prodChartDomain m I p₀.2) hFp₀ hz hz.2 (fun _ hu ↦ posDef_chartFiberMatrix p₀.2 hu)
    hy hzW hΛ hPhis hPsis

end ManifoldCurvatureLift

/-! ### 4. Global Isotropic $E$-Curvature on `M = I × M̄` (Theorem 3.1) -/

section ManifoldIsotropicE

variable (m : ℕ) (I : TopologicalSpace.Opens ℝ)
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
  [IsManifold (𝓡 m) ∞ Mbar]

/-- Global isotropic $E$-curvature on the abstract product manifold `M = ↥I × Mbar` with scalar
factor `c : ↥I × Mbar → ℝ`: in every product chart centered at `p₀ : ↥I × Mbar`,
`E_{ij} = ((n + 1) / 2) c(x) F_{v^i v^j}` on the chart domain. -/
def IsIsotropicManifoldProductECurvature
    (F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ)
    (c : ↥I × Mbar → ℝ) : Prop :=
  ∀ p₀ : ↥I × Mbar,
    IsIsotropicECurvatureOn (prodChartFinsler m I F p₀) (prodChartDomain m I p₀.2)
      (fun z ↦ c (prodChartSymm m I p₀ z))

/-- Definitional formula for `IsIsotropicManifoldProductECurvature`. -/
theorem isIsotropicManifoldProductECurvature_def
    (F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ)
    (c : ↥I × Mbar → ℝ) :
    IsIsotropicManifoldProductECurvature m I F c =
      ∀ p₀ : ↥I × Mbar,
        IsIsotropicECurvatureOn (prodChartFinsler m I F p₀) (prodChartDomain m I p₀.2)
          (fun z ↦ c (prodChartSymm m I p₀ z)) := by rfl

/-- Characterization of `IsIsotropicManifoldProductECurvature`. -/
@[simp, grind =]
theorem isIsotropicManifoldProductECurvature_iff
    {F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ}
    {c : ↥I × Mbar → ℝ} :
    IsIsotropicManifoldProductECurvature m I F c ↔
      ∀ p₀ : ↥I × Mbar,
        IsIsotropicECurvatureOn (prodChartFinsler m I F p₀) (prodChartDomain m I p₀.2)
          (fun z ↦ c (prodChartSymm m I p₀ z)) := by exact Iff.rfl

variable {m I}
  [Bundle.RiemannianBundle (fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar)]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    (fun xbar : Mbar ↦ TangentSpace (𝓡 m) xbar)]

/-- **Theorem 3.1 on `M = I × M̄` (sufficiency of the PDE).** -/
theorem isIsotropicManifoldProductECurvature_manifoldWarpedFinslerOfPhi_of_pde
    (hm : 1 ≤ m) {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hphiss_cont : ∀ r, ContinuousOn (phiss r) {s' | (r, s') ∈ Wdom})
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hW_all : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, (r, s) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ Wdom, HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ Wdom, HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    (hPhisss_cont : ∀ r, ContinuousOn (Phisss r) {s' | (r, s') ∈ Wdom})
    (hPsiss_cont : ∀ r, ContinuousOn (Psiss r) {s' | (r, s') ∈ Wdom})
    (hPsisss_cont : ∀ r, ContinuousOn (Psisss r) {s' | (r, s') ∈ Wdom})
    {c : ↥I × Mbar → ℝ}
    (hpde : ∀ p : ↥I × Mbar, ∀ s : ℝ, ((p.1 : ℝ), s) ∈ Wdom →
      warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis (p.1 : ℝ) s -
          s * warpedSprayDivProfileS m Phiss Psis Psiss (p.1 : ℝ) s =
        (m + 2 : ℝ) * c p * (phi (p.1 : ℝ) s - s * phis (p.1 : ℝ) s)) :
    IsIsotropicManifoldProductECurvature m I (manifoldWarpedFinslerOfPhi I Mbar phi) c := by
  intro p₀
  have hEq : ∀ z ∈ prodChartDomain m I p₀.2, ∀ v,
      prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀ z v =
        warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi z v :=
    fun z hz v ↦ prodChartFinsler_manifoldWarpedFinslerOfPhi m I phi p₀ hz v
  rw [isIsotropicECurvatureOn_congr (isOpen_prodChartDomain m I p₀.2) hEq (fun _ _ ↦ rfl)]
  have hFp₀ : IsSmoothFinslerMetricOn (warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi)
      (prodChartDomain m I p₀.2) :=
    (isSmoothFinslerMetricOn_congr hEq).mp ((isManifoldProductFinsler_iff_chart m I _).mp hF p₀)
  refine isIsotropicECurvatureOn_warpedFinslerOfPhi_of_pde hm (isOpen_extChartAt_target p₀.2)
    (contDiffOn_chartFiberMatrix p₀.2) hWdom hw_cd hphi_pos hw_eq hphis hphiss hphiss_cont hws
    hwss hwr hwrs (isOpen_prodChartDomain m I p₀.2) hFp₀ (fun _ hz ↦ hz.2)
    (fun _ hu ↦ posDef_chartFiberMatrix p₀.2 hu)
    (fun z hz _ _ ↦ hW_all (z 0) hz.1 _) hΛ hPhis hPsis hPhiss hPsiss hPhisss hPsisss
    hPhisss_cont hPsiss_cont hPsisss_cont fun z hz s hsW ↦ ?_
  rw [warpedIsotropicECurvaturePDE_def]
  have h1 := hpde (prodChartSymm m I p₀ z) s (by
    rw [prodChartSymm_fst_val m I hz]; exact hsW)
  rwa [prodChartSymm_fst_val m I hz] at h1

/-- **Theorem 3.1 on `M = I × M̄` (necessity of the PDE for `n = m + 1 ≥ 3`).** -/
theorem warpedIsotropicECurvaturePDE_of_isIsotropicManifoldProductECurvature
    (hm : 2 ≤ m) {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hW_all : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, (r, s) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ Wdom, HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ Wdom, HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    {c : ↥I × Mbar → ℝ}
    (hiso : IsIsotropicManifoldProductECurvature m I (manifoldWarpedFinslerOfPhi I Mbar phi) c)
    {p : ↥I × Mbar} {s : ℝ} (hsW : ((p.1 : ℝ), s) ∈ Wdom) :
    warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis (p.1 : ℝ) s -
        s * warpedSprayDivProfileS m Phiss Psis Psiss (p.1 : ℝ) s =
      (m + 2 : ℝ) * c p * (phi (p.1 : ℝ) s - s * phis (p.1 : ℝ) s) := by
  have hEq : ∀ z ∈ prodChartDomain m I p.2, ∀ v,
      prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p z v =
        warpedFinslerOfPhi (chartFiberMatrix p.2) phi z v :=
    fun z hz v ↦ prodChartFinsler_manifoldWarpedFinslerOfPhi m I phi p hz v
  have hiso_p : IsIsotropicECurvatureOn (warpedFinslerOfPhi (chartFiberMatrix p.2) phi)
      (prodChartDomain m I p.2) (fun z ↦ c (prodChartSymm m I p z)) :=
    (isIsotropicECurvatureOn_congr (isOpen_prodChartDomain m I p.2) hEq
      (fun _ _ ↦ rfl)).mp (hiso p)
  have hFp : IsSmoothFinslerMetricOn (warpedFinslerOfPhi (chartFiberMatrix p.2) phi)
      (prodChartDomain m I p.2) :=
    (isSmoothFinslerMetricOn_congr hEq).mp ((isManifoldProductFinsler_iff_chart m I _).mp hF p)
  let z₀ := prodChartApply m I p p
  have hz₀ : z₀ ∈ prodChartDomain m I p.2 := by
    refine ⟨?_, ?_⟩
    · change prodChartApply m I p p 0 ∈ (I : Set ℝ)
      rw [prodChartApply_zero]; exact p.1.2
    · change tailVec (prodChartApply m I p p) ∈ (extChartAt (𝓡 m) p.2).target
      rw [tailVec_prodChartApply]
      exact (extChartAt (𝓡 m) p.2).map_source (mem_extChartAt_source p.2)
  have hz₀_0 : z₀ 0 = (p.1 : ℝ) := prodChartApply_zero m I p p
  have hsym_p : prodChartSymm m I p z₀ = p :=
    prodChartSymm_prodChartApply m I (mem_extChartAt_source p)
  have hpde := warpedIsotropicECurvaturePDE_of_isIsotropicECurvatureOn hm
    (isOpen_extChartAt_target p.2) (contDiffOn_chartFiberMatrix p.2) hWdom hw_cd hphi_pos hw_eq
    hphis hphiss hws hwss hwr hwrs (isOpen_prodChartDomain m I p.2) hFp (fun _ hz ↦ hz.2)
    (fun _ hu ↦ posDef_chartFiberMatrix p.2 hu) (fun z hz _ _ ↦ hW_all (z 0) hz.1 _)
    hΛ hPhis hPsis hPhiss hPsiss hPhisss hPsisss hiso_p hz₀ (by rwa [hz₀_0])
  rw [warpedIsotropicECurvaturePDE_def, hz₀_0, hsym_p] at hpde
  exact hpde

/-- **Theorem 3.1 on `M = I × M̄` (full equivalence in dimension `n = m + 1 ≥ 3`).** -/
theorem isIsotropicManifoldProductECurvature_manifoldWarpedFinslerOfPhi_iff
    (hm : 2 ≤ m) {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hphiss_cont : ∀ r, ContinuousOn (phiss r) {s' | (r, s') ∈ Wdom})
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hW_all : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, (r, s) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ Wdom, HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ Wdom, HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ Wdom, HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ Wdom, HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    (hPhisss_cont : ∀ r, ContinuousOn (Phisss r) {s' | (r, s') ∈ Wdom})
    (hPsiss_cont : ∀ r, ContinuousOn (Psiss r) {s' | (r, s') ∈ Wdom})
    (hPsisss_cont : ∀ r, ContinuousOn (Psisss r) {s' | (r, s') ∈ Wdom})
    (c : ↥I × Mbar → ℝ) :
    IsIsotropicManifoldProductECurvature m I (manifoldWarpedFinslerOfPhi I Mbar phi) c ↔
      ∀ p : ↥I × Mbar, ∀ s : ℝ, ((p.1 : ℝ), s) ∈ Wdom →
        warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis (p.1 : ℝ) s -
            s * warpedSprayDivProfileS m Phiss Psis Psiss (p.1 : ℝ) s =
          (m + 2 : ℝ) * c p * (phi (p.1 : ℝ) s - s * phis (p.1 : ℝ) s) :=
  ⟨fun hiso _ _ hsW ↦
    warpedIsotropicECurvaturePDE_of_isIsotropicManifoldProductECurvature hm hWdom hw_cd hphi_pos
      hw_eq hphis hphiss hws hwss hwr hwrs hF hW_all hΛ hPhis hPsis hPhiss hPsiss hPhisss hPsisss
      hiso hsW,
   fun hpde ↦
    isIsotropicManifoldProductECurvature_manifoldWarpedFinslerOfPhi_of_pde (by omega) hWdom hw_cd
      hphi_pos hw_eq hphis hphiss hphiss_cont hws hwss hwr hwrs hF hW_all hΛ hPhis hPsis hPhiss
      hPsiss hPhisss hPsisss hPhisss_cont hPsiss_cont hPsisss_cont hpde⟩

end ManifoldIsotropicE

end Papers.arxiv_2011_12045
