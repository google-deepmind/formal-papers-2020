module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova,
   "Hyperspheres in Euclidean and Minkowski 4-spaces as almost paracontact almost paracomplex
   Riemannian manifolds", arXiv:2012.00523, https://arxiv.org/abs/2012.00523v1, DOI:
   https://doi.org/10.30755/NSJOM.12136. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.Paracontact
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Almost Paracontact Almost Paracomplex Riemannian Manifolds

General reusable algebraic and smooth differential-geometric theory of **almost paracontact almost
paracomplex Riemannian manifolds** `(M, φ, ξ, η, g)` (Sato 1976; Manev–Staikova 2001;
Manev–Tavkova 2018), built directly on `TauCeti.ParacontactStructure` and
`TauCeti.Manifold.ContMDiffNondegenerateMetric` with pointwise positive-definiteness `metric_pos`
(avoiding `[RiemannianBundle]` typeclass diamonds).

## Main declarations

- **Pointwise algebra (`TauCeti.ParacontactStructure`)**:
  `IsParacomplex`, `trace_φ_eq_finrank_sub`, `isParacomplex_iff_finrank_plusEigen_eq_minusEigen`,
  `IsParacomplex.exists_finrank_eq_two_mul_add_one`, `IsParacomplex.odd_finrank`, `horizProj`,
  `horizProj_eq_φ_φ`, `IsRiemannianCompatible`, `IsRiemannianCompatible.nondegenerate`,
  `IsRiemannianCompatible.apply_ξ_right`, `IsRiemannianCompatible.apply_φ_left`,
  `IsRiemannianCompatible.nondegenerate_restrict_ker`, `IsRiemannianCompatible.metricSharp_η`,
  `IsRiemannianCompatible.metricTrace_etaMulEta`, `IsPhiBasis3`, `ofOrthonormalBasis3`,
  `isParacomplex_ofOrthonormalBasis3`, `isRiemannianCompatible_ofOrthonormalBasis3`,
  `isPhiBasis3_ofOrthonormalBasis3`.
- **Smooth manifold structure (`Manifold`)**:
  `AlmostParacontactRiemannianStructure`, `halfDim`, `finrank_eq_two_mul_halfDim_add_one`,
  `φ`, `ξ`, `η`, `φCLM`, `ηCLM`, `horizProj`, `isRiemannianCompatible`, smoothness helpers,
  Levi-Civita connection `cov`, `covDerivPhi`, `tensorF`, `η_cov_ξ`, `covDerivPhi_ξ`,
  `tensorF_comm_right`, `tensorF_eq_neg_φ_φ`, `tensorF_ξ_ξ`, `tensorF_φ_left_ξ`, `covDerivEta`,
  `covDerivEta_eq_mvfderiv`, `covDerivEta_eq_neg_tensorF`, `extDerivEta`, `extDerivEta_eq_tensorF`,
  `extDerivEta_eq_mvfderiv`, `IsClosedEta`, `IsGeodesicReeb`, `lieDerivMetric_ξ_apply`.
- **Basis-free Lee 1-forms**:
  `leeFormOmega`, `leeFormTheta`, `leeFormThetaStar`,
  `isGeodesicReeb_iff_leeFormOmega_eq_zero`, `leeFormThetaStar_φ`,
  orthonormal basis and 3D `φ`-basis evaluation formulas.
- **Nijenhuis tensors**:
  `nijenhuisTorsionPhi`, `nijenhuisVec`, `nijenhuisTensor`,
  `metric_nijenhuisVec_eq_nijenhuisTensor`, `symmBracket`, `assocNijenhuisTorsionPhi`,
  `assocNijenhuisVec`, `assocNijenhuisTensor`, `metric_assocNijenhuisVec_eq_assocNijenhuisTensor`.
- **`*`-Ricci / `*`-scalar curvature & constant-curvature space forms**:
  `starRicciTensor`, `starScalarCurvature`, `IsStarScalarFlat`, orthonormal basis trace formulas,
  Kulkarni–Nomizu equivalence `curvatureTensor_eq_const_iff_kulkarniNomizu`, constant-curvature
  Ricci, scalar, `*`-Ricci, `*`-scalar-flatness, and sectional curvature theorems.
- **Concrete witnesses**:
  `flatAlmostParacontactRiemannianR3` on `EuclideanSpace ℝ (Fin 3)` (zero `tensorF`, flat
  curvature, `*`-scalar-flat) and `nonParacomplexWitness3` (`tr(φ) = 2 ≠ 0`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

private lemma bilin_nondegenerate_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} (hS : g.IsSymm) (hpos : ∀ u : V, u ≠ 0 → 0 < g u u) :
    g.Nondegenerate := by
  have hL : ∀ u : V, (∀ v, g u v = 0) → u = 0 := fun u hu ↦ by
    by_contra hne; exact (ne_of_gt (hpos u hne)) (hu u)
  exact ⟨hL, fun v hv ↦ hL v fun u ↦ by rw [hS.eq]; exact hv u⟩

/-! ### 1. Pointwise Almost Paracontact Almost Paracomplex Riemannian Algebra -/

namespace TauCeti.ParacontactStructure

section Pointwise
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : ParacontactStructure V)

/-- Horizontal projection `u ↦ u - η u • ξ = φ² u` onto the contact hyperplane `ker η`. -/
def horizProj : V →ₗ[ℝ] V := LinearMap.id - S.η.smulRight S.ξ
theorem horizProj_def : S.horizProj = LinearMap.id - S.η.smulRight S.ξ := by rfl
@[simp, grind =] theorem horizProj_apply (u : V) : S.horizProj u = u - S.η u • S.ξ := by rfl
theorem horizProj_eq_φ_φ (u : V) : S.horizProj u = S.φ (S.φ u) := (S.φ_apply_φ u).symm
@[grind =] theorem horizProj_ξ : S.horizProj S.ξ = 0 := by simp [horizProj_apply]
@[grind =] theorem η_horizProj (u : V) : S.η (S.horizProj u) = 0 := by simp [horizProj_apply]
theorem horizProj_mem_ker_η (u : V) : S.horizProj u ∈ LinearMap.ker S.η :=
  LinearMap.mem_ker.mpr (S.η_horizProj u)
@[grind =] theorem φ_horizProj (u : V) : S.φ (S.horizProj u) = S.φ u := by simp
@[grind =] theorem horizProj_φ (u : V) : S.horizProj (S.φ u) = S.φ u := by simp
@[grind =] theorem horizProj_horizProj (u : V) :
    S.horizProj (S.horizProj u) = S.horizProj u := by simp
theorem horizProj_add_smul_ξ (u : V) : S.horizProj u + S.η u • S.ξ = u := by simp

/-- A real bilinear form `g` on `V` is **Riemannian compatible** with an almost paracontact
structure `S = (φ, ξ, η)` if `g` is symmetric, positive-definite, and satisfies
`g (φ u) (φ v) = g u v - η u * η v`. -/
def IsRiemannianCompatible (g : LinearMap.BilinForm ℝ V) : Prop :=
  g.IsSymm ∧ (∀ u : V, u ≠ 0 → 0 < g u u) ∧
    ∀ u v : V, g (S.φ u) (S.φ v) = g u v - S.η u * S.η v

theorem isRiemannianCompatible_def (g : LinearMap.BilinForm ℝ V) :
    S.IsRiemannianCompatible g ↔
      g.IsSymm ∧ (∀ u : V, u ≠ 0 → 0 < g u u) ∧
        ∀ u v : V, g (S.φ u) (S.φ v) = g u v - S.η u * S.η v := Iff.rfl

@[simp, grind =] theorem isRiemannianCompatible_iff (g : LinearMap.BilinForm ℝ V) :
    S.IsRiemannianCompatible g ↔
      g.IsSymm ∧ (∀ u : V, u ≠ 0 → 0 < g u u) ∧
        ∀ u v : V, g (S.φ u) (S.φ v) = g u v - S.η u * S.η v := Iff.rfl

namespace IsRiemannianCompatible
variable {S} {g : LinearMap.BilinForm ℝ V}

theorem isSymm (hg : S.IsRiemannianCompatible g) : g.IsSymm := hg.1
theorem posDef (hg : S.IsRiemannianCompatible g) {u : V} (hu : u ≠ 0) : 0 < g u u := hg.2.1 u hu
theorem apply_φ_φ (hg : S.IsRiemannianCompatible g) (u v : V) :
    g (S.φ u) (S.φ v) = g u v - S.η u * S.η v := hg.2.2 u v
theorem apply_comm (hg : S.IsRiemannianCompatible g) (u v : V) : g u v = g v u := hg.isSymm.eq u v
theorem nondegenerate (hg : S.IsRiemannianCompatible g) : g.Nondegenerate :=
  bilin_nondegenerate_of_posDef hg.isSymm hg.2.1
theorem apply_ξ_right (hg : S.IsRiemannianCompatible g) (u : V) : g u S.ξ = S.η u := by
  have h := hg.apply_φ_φ u S.ξ; rw [S.φ_ξ, map_zero, S.η_ξ, mul_one] at h; linarith
theorem apply_ξ_left (hg : S.IsRiemannianCompatible g) (u : V) : g S.ξ u = S.η u := by
  rw [hg.apply_comm, hg.apply_ξ_right]
theorem apply_ξ_ξ (hg : S.IsRiemannianCompatible g) : g S.ξ S.ξ = 1 := by
  rw [hg.apply_ξ_right, S.η_ξ]
theorem apply_φ_ξ (hg : S.IsRiemannianCompatible g) (u : V) : g (S.φ u) S.ξ = 0 := by
  rw [hg.apply_ξ_right, S.η_φ]
theorem apply_ξ_φ (hg : S.IsRiemannianCompatible g) (u : V) : g S.ξ (S.φ u) = 0 := by
  rw [hg.apply_ξ_left, S.η_φ]

/-- **Self-adjointness of `φ`** with respect to a Riemannian compatible metric `g`:
`g(φ u, v) = g(u, φ v)`. -/
theorem apply_φ_left (hg : S.IsRiemannianCompatible g) (u v : V) : g (S.φ u) v = g u (S.φ v) := by
  have h := hg.apply_φ_φ u (S.φ v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, sub_zero, map_sub, map_smul, smul_eq_mul, hg.apply_φ_ξ,
    mul_zero, sub_zero] at h
  exact h

theorem apply_φ_apply_φ_left (hg : S.IsRiemannianCompatible g) (u v : V) :
    g (S.φ (S.φ u)) v = g u v - S.η u * S.η v := by rw [hg.apply_φ_left, hg.apply_φ_φ]
theorem apply_φ_apply_φ_right (hg : S.IsRiemannianCompatible g) (u v : V) :
    g u (S.φ (S.φ v)) = g u v - S.η u * S.η v := by rw [← hg.apply_φ_left, hg.apply_φ_φ]

/-- Restriction of `g` to the contact hyperplane `ker η` is nondegenerate. -/
theorem nondegenerate_restrict_ker (hg : S.IsRiemannianCompatible g) :
    (g.restrict (LinearMap.ker S.η)).Nondegenerate :=
  bilin_nondegenerate_of_posDef ⟨fun u v ↦ hg.apply_comm u v⟩ fun _ hu ↦
    hg.posDef fun h0 ↦ hu (Subtype.ext h0)

end IsRiemannianCompatible

/-- A basis `b : Fin 3 → V` is an **adapted 3D `φ`-basis** for `(S, g)` if `b` is `g`-orthonormal
with `ξ = b 0`, `η(b 0) = 1`, `η(b 1) = η(b 2) = 0`, `φ(b 0) = 0`, `φ(b 1) = b 2`, and
`φ(b 2) = b 1`. -/
def IsPhiBasis3 (g : LinearMap.BilinForm ℝ V) (b : Module.Basis (Fin 3) ℝ V) : Prop :=
  S.φ (b 0) = 0 ∧ S.φ (b 1) = b 2 ∧ S.φ (b 2) = b 1 ∧ S.ξ = b 0 ∧
    S.η (b 0) = 1 ∧ S.η (b 1) = 0 ∧ S.η (b 2) = 0 ∧
    ∀ i j : Fin 3, g (b i) (b j) = if i = j then 1 else 0

theorem isPhiBasis3_def (g : LinearMap.BilinForm ℝ V) (b : Module.Basis (Fin 3) ℝ V) :
    S.IsPhiBasis3 g b ↔
      S.φ (b 0) = 0 ∧ S.φ (b 1) = b 2 ∧ S.φ (b 2) = b 1 ∧ S.ξ = b 0 ∧
        S.η (b 0) = 1 ∧ S.η (b 1) = 0 ∧ S.η (b 2) = 0 ∧
        ∀ i j : Fin 3, g (b i) (b j) = if i = j then 1 else 0 := Iff.rfl

@[simp, grind =] theorem isPhiBasis3_iff (g : LinearMap.BilinForm ℝ V)
    (b : Module.Basis (Fin 3) ℝ V) :
    S.IsPhiBasis3 g b ↔
      S.φ (b 0) = 0 ∧ S.φ (b 1) = b 2 ∧ S.φ (b 2) = b 1 ∧ S.ξ = b 0 ∧
        S.η (b 0) = 1 ∧ S.η (b 1) = 0 ∧ S.η (b 2) = 0 ∧
        ∀ i j : Fin 3, g (b i) (b j) = if i = j then 1 else 0 := Iff.rfl

/-- Construct a 3D almost paracontact structure from any basis `b : Module.Basis (Fin 3) ℝ V`,
setting `φ(b 0) = 0`, `φ(b 1) = b 2`, `φ(b 2) = b 1`, `ξ = b 0`, and `η = b.coord 0`. -/
def ofOrthonormalBasis3 (b : Module.Basis (Fin 3) ℝ V) : ParacontactStructure V where
  φ := b.constr ℝ ![0, b 2, b 1]
  ξ := b 0
  η := b.coord 0
  η_ξ := by simp
  φ_apply_φ v := by
    have h0 : b.constr ℝ ![0, b 2, b 1] (b 0) = 0 := by simp
    have h1 : b.constr ℝ ![0, b 2, b 1] (b 1) = b 2 := by simp
    have h2 : b.constr ℝ ![0, b 2, b 1] (b 2) = b 1 := by simp
    conv_lhs => rw [← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr v]
    simp only [Fin.sum_univ_three, map_add, map_smul, h0, h1, h2, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2), smul_zero, zero_add, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    module

@[simp, grind =] theorem ofOrthonormalBasis3_φ_zero (b : Module.Basis (Fin 3) ℝ V) :
    (ofOrthonormalBasis3 b).φ (b 0) = 0 := by simp [ofOrthonormalBasis3]
@[simp, grind =] theorem ofOrthonormalBasis3_φ_one (b : Module.Basis (Fin 3) ℝ V) :
    (ofOrthonormalBasis3 b).φ (b 1) = b 2 := by simp [ofOrthonormalBasis3]
@[simp, grind =] theorem ofOrthonormalBasis3_φ_two (b : Module.Basis (Fin 3) ℝ V) :
    (ofOrthonormalBasis3 b).φ (b 2) = b 1 := by simp [ofOrthonormalBasis3]
@[simp, grind =] theorem ofOrthonormalBasis3_ξ (b : Module.Basis (Fin 3) ℝ V) :
    (ofOrthonormalBasis3 b).ξ = b 0 := by rfl
@[simp, grind =] theorem ofOrthonormalBasis3_η (b : Module.Basis (Fin 3) ℝ V) :
    (ofOrthonormalBasis3 b).η = b.coord 0 := by rfl

theorem isPhiBasis3_ofOrthonormalBasis3 {g : LinearMap.BilinForm ℝ V}
    (b : Module.Basis (Fin 3) ℝ V)
    (hb : ∀ i j : Fin 3, g (b i) (b j) = if i = j then 1 else 0) :
    (ofOrthonormalBasis3 b).IsPhiBasis3 g b := by
  refine ⟨by simp, by simp, by simp, rfl, by simp, ?_, ?_, hb⟩ <;>
    simp [Module.Basis.coord_apply]

theorem isRiemannianCompatible_ofOrthonormalBasis3 {g : LinearMap.BilinForm ℝ V}
    (hS : g.IsSymm) (b : Module.Basis (Fin 3) ℝ V)
    (hb : ∀ i j : Fin 3, g (b i) (b j) = if i = j then 1 else 0) :
    (ofOrthonormalBasis3 b).IsRiemannianCompatible g := by
  have hg_repr (u v : V) :
      g u v = b.repr u 0 * b.repr v 0 + b.repr u 1 * b.repr v 1 + b.repr u 2 * b.repr v 2 := by
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hb]
    norm_num; ring
  refine ⟨hS, fun u hu ↦ ?_, fun u v ↦ ?_⟩
  · rw [hg_repr u u]
    have h0sq := mul_self_nonneg (b.repr u 0)
    have h1sq := mul_self_nonneg (b.repr u 1)
    have h2sq := mul_self_nonneg (b.repr u 2)
    have hne : b.repr u 0 ≠ 0 ∨ b.repr u 1 ≠ 0 ∨ b.repr u 2 ≠ 0 := by
      by_contra hall; push Not at hall; apply hu
      rw [← b.sum_repr u, Fin.sum_univ_three, hall.1, hall.2.1, hall.2.2]; simp
    rcases hne with h0 | h1 | h2
    · nlinarith [mul_self_pos.mpr h0]
    · nlinarith [mul_self_pos.mpr h1]
    · nlinarith [mul_self_pos.mpr h2]
  · have hφu (w : V) : (ofOrthonormalBasis3 b).φ w = b.repr w 1 • b 2 + b.repr w 2 • b 1 := by
      conv_lhs => rw [← b.sum_repr w, Fin.sum_univ_three]
      simp only [map_add, map_smul, ofOrthonormalBasis3_φ_zero, ofOrthonormalBasis3_φ_one,
        ofOrthonormalBasis3_φ_two, smul_zero, zero_add]
    rw [hφu u, hφu v, hg_repr u v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb,
      ofOrthonormalBasis3_η, Module.Basis.coord_apply]
    norm_num; ring

end Pointwise

section FiniteDim
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An almost paracontact structure `S` on a finite-dimensional real space `V` is
**almost paracomplex** if `tr(φ) = 0` (equivalently, the `±1`-eigenspaces have equal dimension). -/
def IsParacomplex (S : ParacontactStructure V) : Prop := LinearMap.trace ℝ V S.φ = 0

theorem isParacomplex_def (S : ParacontactStructure V) :
    S.IsParacomplex ↔ LinearMap.trace ℝ V S.φ = 0 := Iff.rfl

@[simp, grind =] theorem isParacomplex_iff (S : ParacontactStructure V) :
    S.IsParacomplex ↔ LinearMap.trace ℝ V S.φ = 0 := Iff.rfl

variable [FiniteDimensional ℝ V]

private def eigenTripleEquiv (S : ParacontactStructure V) :
    (ℝ × S.plusEigen × S.minusEigen) ≃ₗ[ℝ] V where
  toFun p := p.1 • S.ξ + p.2.1.1 + p.2.2.1
  invFun w := (S.η w,
    ⟨(1 / 2 : ℝ) • (S.horizProj w + S.φ w), (S.mem_plusEigen).mpr ⟨by simp, by
      rw [map_smul, map_add, S.φ_horizProj, S.φ_apply_φ, S.horizProj_apply]; module⟩⟩,
    ⟨(1 / 2 : ℝ) • (S.horizProj w - S.φ w), (S.mem_minusEigen).mpr ⟨by simp, by
      rw [map_smul, map_sub, S.φ_horizProj, S.φ_apply_φ, S.horizProj_apply]; module⟩⟩)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, smul_eq_mul,
      RingHom.id_apply]; module
  left_inv := fun ⟨c, u, v⟩ ↦ by
    rcases (S.mem_plusEigen).mp u.2 with ⟨huη, huφ⟩
    rcases (S.mem_minusEigen).mp v.2 with ⟨hvη, hvφ⟩
    have hη : S.η (c • S.ξ + u.1 + v.1) = c := by simp [huη, hvη]
    have hφ : S.φ (c • S.ξ + u.1 + v.1) = u.1 - v.1 := by
      rw [map_add, map_add, map_smul, S.φ_ξ, smul_zero, zero_add, huφ, hvφ, sub_eq_add_neg]
    refine Prod.ext hη (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      · dsimp only; rw [S.horizProj_apply, hη, hφ]; module
  right_inv w := by dsimp only; rw [S.horizProj_apply]; module

/-- Dimension splitting `dim V = 1 + dim V⁺¹ + dim V⁻¹` for any almost paracontact structure. -/
theorem finrank_eq_one_add_plusEigen_add_minusEigen (S : ParacontactStructure V) :
    Module.finrank ℝ V = 1 + Module.finrank ℝ S.plusEigen + Module.finrank ℝ S.minusEigen := by
  have h := (eigenTripleEquiv S).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
  omega

/-- Explicit trace formula `tr(φ) = dim(V⁺¹) - dim(V⁻¹)` for any almost paracontact structure. -/
theorem trace_φ_eq_finrank_sub (S : ParacontactStructure V) :
    LinearMap.trace ℝ V S.φ =
      (Module.finrank ℝ S.plusEigen : ℝ) - (Module.finrank ℝ S.minusEigen : ℝ) := by
  let e := eigenTripleEquiv S
  let b0 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let bp := Module.finBasis ℝ S.plusEigen
  let bm := Module.finBasis ℝ S.minusEigen
  let c := (b0.prod (bp.prod bm)).map e
  rw [LinearMap.trace_eq_matrix_trace ℝ c]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  have h0 : ∑ u : Unit, c.repr (S.φ (c (Sum.inl u))) (Sum.inl u) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hcu : c (Sum.inl u) = S.ξ := by simp [c, e, b0, eigenTripleEquiv]
    rw [hcu, S.φ_ξ, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hp : ∑ i : Fin (Module.finrank ℝ S.plusEigen),
      c.repr (S.φ (c (Sum.inr (Sum.inl i)))) (Sum.inr (Sum.inl i)) =
      (Module.finrank ℝ S.plusEigen : ℝ) := by
    have hterm (i : Fin (Module.finrank ℝ S.plusEigen)) :
        c.repr (S.φ (c (Sum.inr (Sum.inl i)))) (Sum.inr (Sum.inl i)) = 1 := by
      have hφ : S.φ (c (Sum.inr (Sum.inl i))) = c (Sum.inr (Sum.inl i)) := by
        have hmem : c (Sum.inr (Sum.inl i)) = (bp i : V) := by simp [c, e, eigenTripleEquiv]
        rw [hmem]; exact ((S.mem_plusEigen).mp (bp i).2).2
      rw [hφ, c.repr_self, Finsupp.single_eq_same]
    simp [hterm]
  have hm : ∑ j : Fin (Module.finrank ℝ S.minusEigen),
      c.repr (S.φ (c (Sum.inr (Sum.inr j)))) (Sum.inr (Sum.inr j)) =
      -(Module.finrank ℝ S.minusEigen : ℝ) := by
    have hterm (j : Fin (Module.finrank ℝ S.minusEigen)) :
        c.repr (S.φ (c (Sum.inr (Sum.inr j)))) (Sum.inr (Sum.inr j)) = -1 := by
      have hφ : S.φ (c (Sum.inr (Sum.inr j))) = -c (Sum.inr (Sum.inr j)) := by
        have hmem : c (Sum.inr (Sum.inr j)) = (bm j : V) := by simp [c, e, eigenTripleEquiv]
        rw [hmem]; exact ((S.mem_minusEigen).mp (bm j).2).2
      rw [hφ, map_neg, Finsupp.coe_neg, Pi.neg_apply, c.repr_self, Finsupp.single_eq_same]
    simp [hterm]
  rw [h0, hp, hm]; ring

/-- `S` is almost paracomplex (`tr(φ) = 0`) if and only if its `±1`-eigenspaces have equal
dimension. -/
theorem isParacomplex_iff_finrank_plusEigen_eq_minusEigen (S : ParacontactStructure V) :
    S.IsParacomplex ↔ Module.finrank ℝ S.plusEigen = Module.finrank ℝ S.minusEigen := by
  rw [isParacomplex_def, S.trace_φ_eq_finrank_sub, sub_eq_zero, Nat.cast_inj]

/-- Every finite-dimensional almost paracomplex almost paracontact space has odd dimension
`2n + 1`. -/
theorem IsParacomplex.exists_finrank_eq_two_mul_add_one {S : ParacontactStructure V}
    (h : S.IsParacomplex) : ∃ n : ℕ, Module.finrank ℝ V = 2 * n + 1 := by
  have heq := (S.isParacomplex_iff_finrank_plusEigen_eq_minusEigen).1 h
  have hdim := S.finrank_eq_one_add_plusEigen_add_minusEigen
  exact ⟨Module.finrank ℝ S.plusEigen, by omega⟩

theorem IsParacomplex.odd_finrank {S : ParacontactStructure V} (h : S.IsParacomplex) :
    Odd (Module.finrank ℝ V) :=
  let ⟨n, hn⟩ := h.exists_finrank_eq_two_mul_add_one; ⟨n, hn⟩

omit [FiniteDimensional ℝ V] in
theorem isParacomplex_ofOrthonormalBasis3 (b : Module.Basis (Fin 3) ℝ V) :
    (ofOrthonormalBasis3 b).IsParacomplex := by
  rw [isParacomplex_def, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fin.sum_univ_three,
    ofOrthonormalBasis3_φ_zero, ofOrthonormalBasis3_φ_one, ofOrthonormalBasis3_φ_two,
    map_zero, Finsupp.coe_zero, Pi.zero_apply, Module.Basis.repr_self, Finsupp.single_apply]
  norm_num

namespace IsRiemannianCompatible
variable {S : ParacontactStructure V} {g : LinearMap.BilinForm ℝ V}

theorem metricSharp_η (hg : S.IsRiemannianCompatible g) :
    g.metricSharp hg.nondegenerate S.η = S.ξ :=
  ((LinearMap.BilinForm.eq_metricSharp_iff hg.nondegenerate S.ξ S.η).2 hg.apply_ξ_left).symm

/-- `tr_g(η ⊗ η) = 1`. -/
theorem metricTrace_etaMulEta (hg : S.IsRiemannianCompatible g) :
    g.metricTrace hg.nondegenerate (S.η.smulRight S.η) = 1 := by
  rw [LinearMap.BilinForm.metricTrace_smulRight, hg.metricSharp_η, S.η_ξ]

end IsRiemannianCompatible
end FiniteDim
end TauCeti.ParacontactStructure

/-! ### 2. Smooth Almost Paracontact Almost Paracomplex Riemannian Manifolds -/

namespace Manifold

section Definition
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **almost paracontact almost paracomplex Riemannian structure** `(φ, ξ, η, g)` on a
finite-dimensional smooth manifold `M`, built directly on `TauCeti.ParacontactStructure` and
`ContMDiffNondegenerateMetric` with positive-definiteness `metric_pos`. -/
structure AlmostParacontactRiemannianStructure where
  /-- The underlying pointwise almost paracontact structure at each point. -/
  toParacontact : ∀ x : M, TauCeti.ParacontactStructure (TangentSpace I x)
  /-- Almost paracomplex condition `tr(φ) = 0` at each point. -/
  trace_φ_eq_zero : ∀ x : M, LinearMap.trace ℝ (TangentSpace I x) (toParacontact x).φ = 0
  /-- The smooth symmetric nondegenerate Riemannian metric `g`. -/
  metric : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Positive-definiteness of `g`. -/
  metric_pos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < metric x u u
  /-- Smoothness of the characteristic (Reeb) vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toParacontact x).ξ)
  /-- Smoothness of `φ` as a section of `Hom(TM, TM)`. -/
  contMDiff_φ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (toParacontact x).φ.toContinuousLinearMap)
  /-- Riemannian compatibility `g(φ u, φ v) = g(u, v) - η(u) η(v)`. -/
  metric_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    metric x ((toParacontact x).φ u) ((toParacontact x).φ v) =
      metric x u v - (toParacontact x).η u * (toParacontact x).η v

end Definition

namespace AlmostParacontactRiemannianStructure

section Core
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Half-dimension `n = (dim M - 1) / 2` of an almost paracontact Riemannian manifold. -/
def halfDim : AlmostParacontactRiemannianStructure I M → ℕ :=
  fun _ ↦ (Module.finrank ℝ E - 1) / 2
theorem halfDim_def (S : AlmostParacontactRiemannianStructure I M) :
    S.halfDim = (Module.finrank ℝ E - 1) / 2 := by rfl

variable (S : AlmostParacontactRiemannianStructure I M)

/-- The `(1, 1)`-tensor field `φ` at `x : M`. -/
@[expose] def φ (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toParacontact x).φ
/-- The characteristic (Reeb) vector field `ξ`. -/
@[expose] def ξ (x : M) : TangentSpace I x := (S.toParacontact x).ξ
/-- The contact `1`-form `η` at `x : M`. -/
@[expose] def η (x : M) : Module.Dual ℝ (TangentSpace I x) := (S.toParacontact x).η
/-- Continuous-linear-map view of `φ` at `x : M`. -/
@[expose] def φCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (S.toParacontact x).φ.toContinuousLinearMap
/-- Continuous-linear-map view of `η` at `x : M`, realized via `g(ξ, ·)`. -/
def ηCLM (x : M) : TangentSpace I x →L[ℝ] ℝ := S.metric x (S.ξ x)
/-- Horizontal projection `u ↦ u - η u • ξ = φ² u` at `x : M`. -/
@[expose] def horizProj (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.toParacontact x).horizProj

theorem φ_def (x : M) : S.φ x = (S.toParacontact x).φ := by rfl
theorem ξ_def (x : M) : S.ξ x = (S.toParacontact x).ξ := by rfl
theorem η_def (x : M) : S.η x = (S.toParacontact x).η := by rfl
theorem φCLM_def (x : M) : S.φCLM x = (S.toParacontact x).φ.toContinuousLinearMap := by rfl
theorem ηCLM_def (x : M) : S.ηCLM x = S.metric x (S.ξ x) := by rfl
theorem horizProj_def (x : M) : S.horizProj x = (S.toParacontact x).horizProj := by rfl

/-- Two almost paracontact Riemannian structures with the same `(φ, ξ, η, g)` are equal. -/
@[ext] theorem ext {S₁ S₂ : AlmostParacontactRiemannianStructure I M}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ x, S₁.ξ x = S₂.ξ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) (hg : ∀ x u v, S₁.metric x u v = S₂.metric x u v) :
    S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨funext fun x ↦ TauCeti.ParacontactStructure.ext (hφ x) (hξ x) (hη x),
    ContMDiffNondegenerateMetric.ext hg⟩

theorem isParacomplex (x : M) : (S.toParacontact x).IsParacomplex := S.trace_φ_eq_zero x

theorem isRiemannianCompatible (x : M) :
    (S.toParacontact x).IsRiemannianCompatible (S.metric x).toBilinForm :=
  ⟨S.metric.symm x, S.metric_pos x, S.metric_φ_φ x⟩

@[simp, grind =] theorem φCLM_apply (x : M) (u : TangentSpace I x) : S.φCLM x u = S.φ x u := by rfl
@[simp, grind =] theorem φ_apply_φ (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = u - S.η x u • S.ξ x := (S.toParacontact x).φ_apply_φ u
@[simp, grind =] theorem η_ξ (x : M) : S.η x (S.ξ x) = 1 := (S.toParacontact x).η_ξ
@[simp, grind =] theorem φ_ξ (x : M) : S.φ x (S.ξ x) = 0 := (S.toParacontact x).φ_ξ
@[simp, grind =] theorem η_φ (x : M) (u : TangentSpace I x) :
    S.η x (S.φ x u) = 0 := (S.toParacontact x).η_φ u
@[simp, grind =] theorem metric_apply_ξ (x : M) (u : TangentSpace I x) :
    S.metric x u (S.ξ x) = S.η x u := (S.isRiemannianCompatible x).apply_ξ_right u
@[simp, grind =] theorem metric_ξ_apply (x : M) (u : TangentSpace I x) :
    S.metric x (S.ξ x) u = S.η x u := (S.isRiemannianCompatible x).apply_ξ_left u
@[grind =] theorem metric_ξ_ξ (x : M) :
    S.metric x (S.ξ x) (S.ξ x) = 1 := (S.isRiemannianCompatible x).apply_ξ_ξ
theorem metric_φ_apply (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) v = S.metric x u (S.φ x v) :=
  (S.isRiemannianCompatible x).apply_φ_left u v
theorem metric_φ_φ' (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) (S.φ x v) = S.metric x u v - S.η x u * S.η x v := S.metric_φ_φ x u v
@[simp, grind =] theorem ηCLM_apply (x : M) (u : TangentSpace I x) :
    S.ηCLM x u = S.η x u := S.metric_ξ_apply x u
@[simp, grind =] theorem horizProj_apply (x : M) (u : TangentSpace I x) :
    S.horizProj x u = u - S.η x u • S.ξ x := by rfl
theorem horizProj_eq_φ_φ (x : M) (u : TangentSpace I x) :
    S.horizProj x u = S.φ x (S.φ x u) := (S.toParacontact x).horizProj_eq_φ_φ u
@[grind =] theorem horizProj_ξ (x : M) : S.horizProj x (S.ξ x) = 0 :=
  (S.toParacontact x).horizProj_ξ
@[grind =] theorem η_horizProj (x : M) (u : TangentSpace I x) :
    S.η x (S.horizProj x u) = 0 := (S.toParacontact x).η_horizProj u
@[grind =] theorem φ_horizProj (x : M) (u : TangentSpace I x) :
    S.φ x (S.horizProj x u) = S.φ x u := (S.toParacontact x).φ_horizProj u
@[grind =] theorem horizProj_φ (x : M) (u : TangentSpace I x) :
    S.horizProj x (S.φ x u) = S.φ x u := (S.toParacontact x).horizProj_φ u
theorem horizProj_add_smul_ξ (x : M) (u : TangentSpace I x) :
    S.horizProj x u + S.η x u • S.ξ x = u := (S.toParacontact x).horizProj_add_smul_ξ u

/-- On any nonempty almost paracontact Riemannian manifold, `dim M = 2 * halfDim + 1`. -/
theorem finrank_eq_two_mul_halfDim_add_one [Nonempty M] :
    Module.finrank ℝ E = 2 * S.halfDim + 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  obtain ⟨n, hn⟩ := (S.isParacomplex x).exists_finrank_eq_two_mul_add_one
  change Module.finrank ℝ E = 2 * n + 1 at hn; rw [halfDim_def]; omega

/-! #### Smoothness helpers -/

theorem contMDiff_φ_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.φ x (X x)) := S.contMDiff_φ.clm_bundle_apply hX
theorem contMDiff_ηCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.ηCLM x)) :=
  S.metric.contMDiff.clm_bundle_apply S.contMDiff_ξ
theorem contMDiff_η_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) := by
  rw [show (fun x ↦ S.η x (X x)) = fun x ↦ S.metric x (S.ξ x) (X x) from
    funext fun x ↦ (S.metric_ξ_apply x (X x)).symm]
  exact fun x ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((S.contMDiff_ηCLM x).clm_bundle_apply (hX x))).2
theorem mdifferentiableAt_ξ (x : M) : MDiffAt (T% S.ξ) x :=
  S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)
theorem mdifferentiableAt_φ (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.φCLM y)) x :=
  (S.contMDiff_φ x).mdifferentiableAt (by simp)
theorem mdifferentiableAt_φ_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.φ y (Y y)) x :=
  (S.mdifferentiableAt_φ x).clm_bundle_apply hY
theorem mdifferentiableAt_η_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ S.η y (Y y)) x := by
  rw [show (fun y ↦ S.η y (Y y)) = fun y ↦ S.metric y (S.ξ y) (Y y) from
    funext fun y ↦ (S.metric_ξ_apply y (Y y)).symm]
  exact S.metric.mdifferentiableAt_apply (S.mdifferentiableAt_ξ x) hY

/-! ### 3. Levi-Civita Connection, Fundamental Tensor `F`, `∇η`, and `dη` -/

/-- The Levi-Civita connection `∇` of the Riemannian metric `S.metric`. -/
def cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) := S.metric.leviCivitaConnection
theorem cov_def : S.cov = S.metric.leviCivitaConnection := by rfl
theorem isLeviCivitaConnection : S.metric.IsLeviCivitaConnection S.cov :=
  S.metric.isLeviCivitaConnection_leviCivitaConnection
theorem isMetricCompatible : S.metric.IsMetricCompatible S.cov :=
  S.isLeviCivitaConnection.isMetricCompatible
instance instContMDiffCovariantDerivative : ContMDiffCovariantDerivative S.cov ∞ :=
  S.isLeviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- The covariant derivative `∇φ` at `x : M`, viewed as `u ↦ v ↦ (∇_u φ)(v)`. -/
def covDerivPhi (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.cov.hom S.cov S.φCLM x).toLinearMap₁₂
theorem covDerivPhi_def (x : M) :
    S.covDerivPhi x = (S.cov.hom S.cov S.φCLM x).toLinearMap₁₂ := by rfl
theorem covDerivPhi_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivPhi x u (Y x) = S.cov (fun y ↦ S.φ y (Y y)) x u - S.φ x (S.cov Y x u) :=
  S.cov.hom_apply S.cov (S.mdifferentiableAt_φ x) hY u

/-- The fundamental `(0, 3)`-tensor `F(u, v, w) = g((∇_u φ) v, w)`. -/
def tensorF (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (S.covDerivPhi x).compr₂ (S.metric x).toBilinForm
theorem tensorF_def (x : M) :
    S.tensorF x = (S.covDerivPhi x).compr₂ (S.metric x).toBilinForm := by rfl
theorem tensorF_apply_eq (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.metric x (S.covDerivPhi x u v) w := by rfl
theorem tensorF_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u w : TangentSpace I x) :
    S.tensorF x u (Y x) w =
      S.metric x (S.cov (fun y ↦ S.φ y (Y y)) x u - S.φ x (S.cov Y x u)) w := by
  rw [tensorF_apply_eq, S.covDerivPhi_apply hY u]

/-- Since `g(ξ, ξ) = 1`, `∇_u ξ` is `g`-orthogonal to `ξ`: `η(∇_u ξ) = 0`. -/
@[simp, grind =] theorem η_cov_ξ (x : M) (u : TangentSpace I x) : S.η x (S.cov S.ξ x u) = 0 := by
  have hm := S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_ξ x) u
  have hc : (fun y ↦ S.metric y (S.ξ y) (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.metric_ξ_ξ
  rw [hc, mvfderiv_const, zero_apply, S.metric_apply_ξ, S.metric_ξ_apply] at hm; linarith

/-- `(∇_u φ)(ξ) = -φ(∇_u ξ)`. -/
@[simp, grind =] theorem covDerivPhi_ξ (x : M) (u : TangentSpace I x) :
    S.covDerivPhi x u (S.ξ x) = -S.φ x (S.cov S.ξ x u) := by
  have hzero : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  rw [S.covDerivPhi_apply (S.mdifferentiableAt_ξ x) u, hzero, S.cov.zero, Pi.zero_apply,
    zero_apply, zero_sub]

/-- **Symmetry of `F` in its last two slots**: `F(u, v, w) = F(u, w, v)`. -/
theorem tensorF_comm_right (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.tensorF x u w v := by
  let Y := extend E v; let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hm1 := S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_φ_apply hY) hZ u
  have hm2 := S.isMetricCompatible.mvfderiv_eq hY (S.mdifferentiableAt_φ_apply hZ) u
  rw [show (fun y ↦ S.metric y (S.φ y (Y y)) (Z y)) =
      fun y ↦ S.metric y (Y y) (S.φ y (Z y)) from funext fun y ↦ S.metric_φ_apply y _ _] at hm1
  have heq := hm1.symm.trans hm2
  have hv : Y x = v := extend_apply_self ..; have hw : Z x = w := extend_apply_self ..
  rw [hv, hw] at heq
  rw [← hv, ← hw, S.tensorF_apply hY u (Z x), S.tensorF_apply hZ u (Y x), hv, hw]
  simp only [map_sub, sub_apply]
  have h1 := S.metric_φ_apply x (S.cov Y x u) w
  have h2 : S.metric x (S.φ x v) (S.cov Z x u) = S.metric x (S.φ x (S.cov Z x u)) v := by
    rw [S.metric.apply_comm, S.metric_φ_apply x _ v]
  have h3 := S.metric.apply_comm x v (S.cov (fun y ↦ S.φ y (Z y)) x u)
  linarith

@[grind =] theorem tensorF_ξ_ξ (x : M) (u : TangentSpace I x) :
    S.tensorF x u (S.ξ x) (S.ξ x) = 0 := by
  rw [tensorF_apply_eq, S.covDerivPhi_ξ, map_neg, neg_apply, S.metric_apply_ξ, S.η_φ, neg_zero]

theorem tensorF_apply_ξ_eq (x : M) (u v : TangentSpace I x) :
    S.tensorF x u v (S.ξ x) = -S.metric x (S.cov S.ξ x u) (S.φ x v) := by
  rw [S.tensorF_comm_right, tensorF_apply_eq, S.covDerivPhi_ξ, map_neg, neg_apply,
    S.metric_φ_apply]

theorem tensorF_ξ_apply_eq (x : M) (u v : TangentSpace I x) :
    S.tensorF x u (S.ξ x) v = -S.metric x (S.cov S.ξ x u) (S.φ x v) := by
  rw [S.tensorF_comm_right, S.tensorF_apply_ξ_eq]

/-- `F(u, φ v, ξ) = -g(∇_u ξ, v)`. -/
theorem tensorF_φ_left_ξ (x : M) (u v : TangentSpace I x) :
    S.tensorF x u (S.φ x v) (S.ξ x) = -S.metric x (S.cov S.ξ x u) v := by
  rw [S.tensorF_apply_ξ_eq, S.φ_apply_φ, map_sub, map_smul, smul_eq_mul, S.metric_apply_ξ,
    S.η_cov_ξ, mul_zero, sub_zero]

theorem tensorF_φ_right_ξ (x : M) (u v : TangentSpace I x) :
    S.tensorF x u (S.ξ x) (S.φ x v) = -S.metric x (S.cov S.ξ x u) v := by
  rw [S.tensorF_comm_right, S.tensorF_φ_left_ξ]

/-- Covariant derivative `(∇_u η)(v) = g(∇_u ξ, v)` of the contact `1`-form `η`. -/
def covDerivEta (x : M) (u v : TangentSpace I x) : ℝ := S.metric x (S.cov S.ξ x u) v
theorem covDerivEta_def (x : M) (u v : TangentSpace I x) :
    S.covDerivEta x u v = S.metric x (S.cov S.ξ x u) v := by rfl

theorem covDerivEta_eq_mvfderiv {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivEta x u (Y x) = mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u) := by
  rw [covDerivEta_def, show (fun y ↦ S.η y (Y y)) = fun y ↦ S.metric y (S.ξ y) (Y y) from
      funext fun y ↦ (S.metric_ξ_apply y (Y y)).symm,
    S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_ξ x) hY u, S.metric_ξ_apply]
  ring

theorem covDerivEta_eq_neg_tensorF (x : M) (u v : TangentSpace I x) :
    S.covDerivEta x u v = -S.tensorF x u (S.φ x v) (S.ξ x) := by
  rw [S.tensorF_φ_left_ξ, neg_neg]; rfl

/-- Differentiated `φ² = id - η ⊗ ξ` identity:
`(∇_u φ)(φ v) + φ((∇_u φ)(v)) = -g(∇_u ξ, v) • ξ - η(v) • ∇_u ξ`. -/
theorem covDerivPhi_φ_add_φ_covDerivPhi (x : M) (u v : TangentSpace I x) :
    S.covDerivPhi x u (S.φ x v) + S.φ x (S.covDerivPhi x u v) =
      -(S.metric x (S.cov S.ξ x u) v • S.ξ x + S.η x v • S.cov S.ξ x u) := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY
  have hηY : MDiffAt (fun y ↦ S.η y (Y y)) x := S.mdifferentiableAt_η_apply hY
  have hcov := S.cov.isCovariantDerivativeOnUniv
  have hneg_smul : (fun y ↦ -(S.η y (Y y) • S.ξ y)) = (fun y ↦ -S.η y (Y y)) • S.ξ := by
    ext y; simp
  have hnegη : MDiffAt (fun y ↦ -S.η y (Y y)) x := hηY.neg
  have hderiv : S.cov (fun y ↦ S.φ y (S.φ y (Y y))) x u =
      S.cov Y x u - (mvfderiv I (fun y ↦ S.η y (Y y)) x u • S.ξ x +
        S.η x (Y x) • S.cov S.ξ x u) := by
    have hfun : (fun y ↦ S.φ y (S.φ y (Y y))) = Y + (fun y ↦ -S.η y (Y y)) • S.ξ :=
      funext fun y ↦ by simp [S.φ_apply_φ y (Y y), sub_eq_add_neg]
    rw [hfun, hcov.add hY (hnegη.smul_section (S.mdifferentiableAt_ξ x)) (Set.mem_univ x),
      add_apply, hcov.leibniz (S.mdifferentiableAt_ξ x) hnegη (Set.mem_univ x), add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_fun_neg, neg_apply]
    module
  have hv : Y x = v := extend_apply_self ..
  have h1 := S.covDerivPhi_apply hφY u; have h2 := S.covDerivPhi_apply hY u
  have hηeq := S.covDerivEta_eq_mvfderiv hY u
  rw [hv] at h1 h2 hηeq hderiv
  rw [h1, h2, map_sub, S.φ_apply_φ, hderiv]
  have hsm : mvfderiv I (fun y ↦ S.η y (Y y)) x u • S.ξ x - S.η x (S.cov Y x u) • S.ξ x =
      S.metric x (S.cov S.ξ x u) v • S.ξ x := by rw [← sub_smul, ← hηeq]; rfl
  rw [← hsm]; module

/-- **Fundamental identity** for `F`:
`F(u, v, w) = -F(u, φ v, φ w) + η(v) F(u, ξ, w) + η(w) F(u, v, ξ)`. -/
theorem tensorF_eq_neg_φ_φ (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w =
      -S.tensorF x u (S.φ x v) (S.φ x w) + S.η x v * S.tensorF x u (S.ξ x) w +
        S.η x w * S.tensorF x u v (S.ξ x) := by
  have h := congrArg (fun a ↦ S.metric x a (S.φ x w)) (S.covDerivPhi_φ_add_φ_covDerivPhi x u v)
  simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.η_φ, mul_zero, zero_add] at h
  have hφφ := S.metric_φ_φ' x (S.covDerivPhi x u v) w
  have hξw : S.metric x (S.cov S.ξ x u) (S.φ x w) = -S.tensorF x u (S.ξ x) w := by
    linarith [S.tensorF_ξ_apply_eq x u w]
  have hηd : S.η x (S.covDerivPhi x u v) = S.tensorF x u v (S.ξ x) := by
    rw [← S.metric_apply_ξ]; exact (S.tensorF_apply_eq x u v (S.ξ x)).symm
  rw [← S.tensorF_apply_eq, hφφ, ← S.tensorF_apply_eq, hηd, hξw] at h; linarith

theorem tensorF_φ_φ (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u (S.φ x v) (S.φ x w) =
      -S.tensorF x u v w + S.η x v * S.tensorF x u (S.ξ x) w +
        S.η x w * S.tensorF x u v (S.ξ x) := by linarith [S.tensorF_eq_neg_φ_φ x u v w]

/-- Exterior derivative `dη(u, v) = (∇_u η)(v) - (∇_v η)(u)` (Cartan normalization without
`1 / 2`). -/
def extDerivEta (x : M) (u v : TangentSpace I x) : ℝ :=
  S.covDerivEta x u v - S.covDerivEta x v u
theorem extDerivEta_def (x : M) (u v : TangentSpace I x) :
    S.extDerivEta x u v = S.covDerivEta x u v - S.covDerivEta x v u := by rfl

theorem extDerivEta_eq_tensorF (x : M) (u v : TangentSpace I x) :
    S.extDerivEta x u v =
      S.tensorF x v (S.φ x u) (S.ξ x) - S.tensorF x u (S.φ x v) (S.ξ x) := by
  rw [extDerivEta_def, S.covDerivEta_eq_neg_tensorF, S.covDerivEta_eq_neg_tensorF]; ring

/-- Cartan formula for `dη` on differentiable vector fields `X, Y`:
`dη(X, Y) = X(η(Y)) - Y(η(X)) - η([X, Y])`. -/
theorem extDerivEta_eq_mvfderiv {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.extDerivEta x (X x) (Y x) =
      mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x) := by
  have ht := (torsion_eq_zero_iff S.cov).1 S.isLeviCivitaConnection.torsion hX hY
  rw [extDerivEta_def, S.covDerivEta_eq_mvfderiv hY (X x), S.covDerivEta_eq_mvfderiv hX (Y x),
    ← ht, map_sub]
  ring

/-- Closedness of the contact `1`-form `η`: `dη = 0` everywhere. -/
def IsClosedEta : Prop := ∀ (x : M) (u v : TangentSpace I x), S.extDerivEta x u v = 0
theorem isClosedEta_def :
    S.IsClosedEta ↔ ∀ (x : M) (u v : TangentSpace I x), S.extDerivEta x u v = 0 := Iff.rfl
@[simp, grind =] theorem isClosedEta_iff :
    S.IsClosedEta ↔ ∀ (x : M) (u v : TangentSpace I x), S.extDerivEta x u v = 0 := Iff.rfl

/-- Geodesicity of the characteristic vector field `ξ`: `∇_ξ ξ = 0` everywhere. -/
def IsGeodesicReeb : Prop := ∀ x : M, S.cov S.ξ x (S.ξ x) = 0
theorem isGeodesicReeb_def : S.IsGeodesicReeb ↔ ∀ x : M, S.cov S.ξ x (S.ξ x) = 0 := Iff.rfl
@[simp, grind =] theorem isGeodesicReeb_iff :
    S.IsGeodesicReeb ↔ ∀ x : M, S.cov S.ξ x (S.ξ x) = 0 := Iff.rfl

/-- Metric Lie derivative `(𝓛_ξ g)(u, v) = -F(u, φ v, ξ) - F(v, φ u, ξ)`. -/
theorem lieDerivMetric_ξ_apply (x : M) (u v : TangentSpace I x) :
    S.metric.lieDerivMetric S.cov S.ξ x u v =
      -S.tensorF x u (S.φ x v) (S.ξ x) - S.tensorF x v (S.φ x u) (S.ξ x) := by
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, S.metric.apply_comm x u,
    S.tensorF_φ_left_ξ, S.tensorF_φ_left_ξ]
  ring

/-! ### 4. Basis-Free Lee 1-Forms (`ω`, `θ`, `θ^*`) -/

/-- The Lee `1`-form `ω(z) = F(ξ, ξ, z)`. -/
def leeFormOmega (x : M) : TangentSpace I x →ₗ[ℝ] ℝ := S.tensorF x (S.ξ x) (S.ξ x)
theorem leeFormOmega_def (x : M) : S.leeFormOmega x = S.tensorF x (S.ξ x) (S.ξ x) := by rfl
@[simp, grind =] theorem leeFormOmega_apply (x : M) (z : TangentSpace I x) :
    S.leeFormOmega x z = S.tensorF x (S.ξ x) (S.ξ x) z := by rfl
@[grind =] theorem leeFormOmega_ξ (x : M) : S.leeFormOmega x (S.ξ x) = 0 :=
  S.tensorF_ξ_ξ x (S.ξ x)
theorem leeFormOmega_eq (x : M) (z : TangentSpace I x) :
    S.leeFormOmega x z = -S.metric x (S.cov S.ξ x (S.ξ x)) (S.φ x z) :=
  S.tensorF_ξ_apply_eq x (S.ξ x) z

/-- The Reeb field `ξ` is geodesic (`∇_ξ ξ = 0`) if and only if the Lee form `ω` vanishes. -/
theorem isGeodesicReeb_iff_leeFormOmega_eq_zero :
    S.IsGeodesicReeb ↔ ∀ x : M, S.leeFormOmega x = 0 := by
  refine ⟨fun h x ↦ LinearMap.ext fun z ↦ by
      rw [S.leeFormOmega_eq, h x, map_zero, zero_apply, neg_zero, LinearMap.zero_apply],
    fun h x ↦ (S.metric.nondegenerate x).1 _ fun v ↦ ?_⟩
  have h1 := congrArg (fun f ↦ f (S.φ x v)) (h x)
  rw [LinearMap.zero_apply, S.leeFormOmega_eq, S.φ_apply_φ, map_sub, map_smul, smul_eq_mul,
    S.metric_apply_ξ, S.η_cov_ξ, mul_zero, sub_zero, neg_eq_zero] at h1
  exact h1

private def tensorFSlice (x : M) (z : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private def traceF (x : M) (L₁ L₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] ℝ where
  toFun z := (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (LinearMap.BilinForm.comp (S.tensorFSlice x z) L₁ L₂)
  map_add' z₁ z₂ := by
    have h : LinearMap.BilinForm.comp (S.tensorFSlice x (z₁ + z₂)) L₁ L₂ =
        LinearMap.BilinForm.comp (S.tensorFSlice x z₁) L₁ L₂ +
          LinearMap.BilinForm.comp (S.tensorFSlice x z₂) L₁ L₂ := by
      ext u v; exact map_add (S.tensorF x (L₁ u) (L₂ v)) z₁ z₂
    rw [h, LinearMap.BilinForm.metricTrace_add]
  map_smul' c z := by
    have h : LinearMap.BilinForm.comp (S.tensorFSlice x (c • z)) L₁ L₂ =
        c • LinearMap.BilinForm.comp (S.tensorFSlice x z) L₁ L₂ := by
      ext u v; exact map_smul (S.tensorF x (L₁ u) (L₂ v)) c z
    rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl

/-- The **horizontal Lee `1`-form** `θ(z) = tr_g((u, v) ↦ F(horizProj u, horizProj v, z))`. -/
def leeFormTheta (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  S.traceF x (S.horizProj x) (S.horizProj x)

/-- The **associated Lee `1`-form** `θ^*(z) = tr_g((u, v) ↦ F(horizProj u, φ v, z))`. -/
def leeFormThetaStar (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  S.traceF x (S.horizProj x) (S.φ x)

theorem leeFormTheta_def (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.horizProj x) (S.horizProj x)) := by rfl

theorem leeFormThetaStar_def (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.horizProj x) (S.φ x)) := by rfl

/-- **Unconditional Lee-form identity**: `θ^*(φ z) = -θ(φ² z)`. -/
theorem leeFormThetaStar_φ (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x (S.φ x z) = -S.leeFormTheta x (S.φ x (S.φ x z)) := by
  have heq : LinearMap.BilinForm.comp (S.tensorFSlice x (S.φ x z)) (S.horizProj x) (S.φ x) =
      -LinearMap.BilinForm.comp (S.tensorFSlice x (S.φ x (S.φ x z)))
        (S.horizProj x) (S.horizProj x) := by
    ext u v
    change S.tensorF x (S.horizProj x u) (S.φ x v) (S.φ x z) =
      -S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.φ x (S.φ x z))
    have h1 := S.tensorF_φ_φ x (S.horizProj x u) (S.horizProj x v) z
    rw [S.η_horizProj, zero_mul, add_zero, S.φ_horizProj] at h1
    rw [h1, S.φ_apply_φ, map_sub, map_smul, smul_eq_mul]; ring
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) _ =
    -(S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) _
  rw [heq, LinearMap.BilinForm.metricTrace_neg]

/-- Orthonormal basis formula for `θ`: `θ(z) = ∑ i, F(horizProj(b i), horizProj(b i), z)`. -/
theorem leeFormTheta_eq_sum_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then 1 else 0) (z : TangentSpace I x) :
    S.leeFormTheta x z =
      ∑ i, S.tensorF x (S.horizProj x (b i)) (S.horizProj x (b i)) z := by
  have hsum := LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x)
    (LinearMap.BilinForm.comp (S.tensorFSlice x z) (S.horizProj x) (S.horizProj x)) b
    (fun _ ↦ 1) (fun _ ↦ one_pow 2) hb
  rw [show S.leeFormTheta x z = _ from hsum]
  exact Finset.sum_congr rfl fun i _ ↦ one_mul _

/-- Orthonormal basis formula for `θ^*`: `θ^*(z) = ∑ i, F(horizProj(b i), φ(b i), z)`. -/
theorem leeFormThetaStar_eq_sum_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then 1 else 0) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = ∑ i, S.tensorF x (S.horizProj x (b i)) (S.φ x (b i)) z := by
  have hsum := LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x)
    (LinearMap.BilinForm.comp (S.tensorFSlice x z) (S.horizProj x) (S.φ x)) b
    (fun _ ↦ 1) (fun _ ↦ one_pow 2) hb
  rw [show S.leeFormThetaStar x z = _ from hsum]
  exact Finset.sum_congr rfl fun i _ ↦ one_mul _

/-! #### 3D `φ`-basis Lee-form formulas -/

section PhiBasis3Lee
variable {x : M} {b : Module.Basis (Fin 3) ℝ (TangentSpace I x)}

theorem leeFormTheta_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b) (z : TangentSpace I x) :
    S.leeFormTheta x z = S.tensorF x (b 1) (b 1) z + S.tensorF x (b 2) (b 2) z := by
  rcases hb with ⟨_, _, _, hξ, _, hη1, hη2, hg⟩
  rw [S.leeFormTheta_eq_sum_orthonormal x b hg z, Fin.sum_univ_three]
  have hp0 : S.horizProj x (b 0) = 0 := by rw [← hξ, ← S.ξ_def, S.horizProj_ξ]
  have hp1 : S.horizProj x (b 1) = b 1 := by rw [S.horizProj_apply, S.η_def, hη1]; simp
  have hp2 : S.horizProj x (b 2) = b 2 := by rw [S.horizProj_apply, S.η_def, hη2]; simp
  rw [hp0, hp1, hp2]; simp

theorem leeFormThetaStar_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = S.tensorF x (b 1) (b 2) z + S.tensorF x (b 2) (b 1) z := by
  rcases hb with ⟨_, hφ1, hφ2, hξ, _, hη1, hη2, hg⟩
  rw [S.leeFormThetaStar_eq_sum_orthonormal x b hg z, Fin.sum_univ_three]
  have hp0 : S.horizProj x (b 0) = 0 := by rw [← hξ, ← S.ξ_def, S.horizProj_ξ]
  have hp1 : S.horizProj x (b 1) = b 1 := by rw [S.horizProj_apply, S.η_def, hη1]; simp
  have hp2 : S.horizProj x (b 2) = b 2 := by rw [S.horizProj_apply, S.η_def, hη2]; simp
  rw [hp0, hp1, hp2, S.φ_def, hφ1, hφ2]; simp

/-- Exact 3D `φ`-basis identities for the Lee forms `θ`, `θ^*`, and `ω`:
`θ(e₀) = F₁₁₀ + F₂₂₀`, `θ(e₁) = F₁₁₁ = -F₁₂₂ = -θ^*(e₂)`,
`θ(e₂) = F₂₂₂ = -F₂₁₁ = -θ^*(e₁)`, `θ^*(e₀) = F₁₂₀ + F₂₁₀`, `ω(e₀) = 0`, `ω(e₁) = F₀₀₁`,
`ω(e₂) = F₀₀₂`. -/
theorem leeForms_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b) :
    S.leeFormTheta x (b 0) = S.tensorF x (b 1) (b 1) (b 0) + S.tensorF x (b 2) (b 2) (b 0) ∧
    S.leeFormTheta x (b 1) = S.tensorF x (b 1) (b 1) (b 1) ∧
    S.tensorF x (b 1) (b 1) (b 1) = -S.tensorF x (b 1) (b 2) (b 2) ∧
    S.leeFormTheta x (b 1) = -S.leeFormThetaStar x (b 2) ∧
    S.leeFormTheta x (b 2) = S.tensorF x (b 2) (b 2) (b 2) ∧
    S.tensorF x (b 2) (b 2) (b 2) = -S.tensorF x (b 2) (b 1) (b 1) ∧
    S.leeFormTheta x (b 2) = -S.leeFormThetaStar x (b 1) ∧
    S.leeFormThetaStar x (b 0) = S.tensorF x (b 1) (b 2) (b 0) + S.tensorF x (b 2) (b 1) (b 0) ∧
    S.leeFormOmega x (b 0) = 0 ∧
    S.leeFormOmega x (b 1) = S.tensorF x (b 0) (b 0) (b 1) ∧
    S.leeFormOmega x (b 2) = S.tensorF x (b 0) (b 0) (b 2) := by
  have hθ := S.leeFormTheta_of_isPhiBasis3 hb
  have hθs := S.leeFormThetaStar_of_isPhiBasis3 hb
  rcases hb with ⟨_, hφ1, hφ2, hξ, _, hη1, hη2, _⟩
  have h122 : S.tensorF x (b 1) (b 1) (b 1) = -S.tensorF x (b 1) (b 2) (b 2) := by
    have h := S.tensorF_eq_neg_φ_φ x (b 1) (b 1) (b 1)
    rw [S.φ_def, S.η_def, hφ1, hη1] at h; linarith
  have h211 : S.tensorF x (b 2) (b 2) (b 2) = -S.tensorF x (b 2) (b 1) (b 1) := by
    have h := S.tensorF_eq_neg_φ_φ x (b 2) (b 2) (b 2)
    rw [S.φ_def, S.η_def, hφ2, hη2] at h; linarith
  have h112 : S.tensorF x (b 1) (b 1) (b 2) = 0 := by
    have h := S.tensorF_eq_neg_φ_φ x (b 1) (b 1) (b 2)
    rw [S.φ_def, S.η_def, hφ1, hφ2, hη1, hη2, S.tensorF_comm_right x (b 1) (b 2) (b 1)] at h
    linarith
  have h221 : S.tensorF x (b 2) (b 2) (b 1) = 0 := by
    have h := S.tensorF_eq_neg_φ_φ x (b 2) (b 2) (b 1)
    rw [S.φ_def, S.η_def, hφ1, hφ2, hη1, hη2, S.tensorF_comm_right x (b 2) (b 1) (b 2)] at h
    linarith
  refine ⟨hθ (b 0), ?_, h122, ?_, ?_, h211, ?_, hθs (b 0), ?_, ?_, ?_⟩
  · rw [hθ (b 1), h221, add_zero]
  · rw [hθ (b 1), hθs (b 2), h221, S.tensorF_comm_right x (b 2) (b 1) (b 2), h122]; linarith
  · rw [hθ (b 2), h112, zero_add]
  · rw [hθ (b 2), hθs (b 1), h112, S.tensorF_comm_right x (b 1) (b 2) (b 1), h211]; linarith
  · rw [← hξ, ← S.ξ_def, S.leeFormOmega_ξ]
  · rw [S.leeFormOmega_apply, S.ξ_def, hξ]
  · rw [S.leeFormOmega_apply, S.ξ_def, hξ]

end PhiBasis3Lee

/-! ### 5. Nijenhuis Tensor `N` and Associated Nijenhuis Tensor `N̂` -/

/-- Intrinsic Nijenhuis torsion `[φ, φ](X, Y)` of `φ`:
`[φ X, φ Y] + φ²([X, Y]) - φ([φ X, Y]) - φ([X, φ Y])`. -/
def nijenhuisTorsionPhi (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
    S.φ x (S.φ x (mlieBracket I X Y x)) -
    S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
    S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x)

theorem nijenhuisTorsionPhi_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.nijenhuisTorsionPhi X Y x =
      mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
        S.φ x (S.φ x (mlieBracket I X Y x)) -
        S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
        S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x) := by rfl

/-- The `(1, 2)` Nijenhuis vector tensor `N(X, Y) = [φ, φ](X, Y) - dη(X, Y) • ξ`. -/
def nijenhuisVec (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  S.nijenhuisTorsionPhi X Y x - S.extDerivEta x (X x) (Y x) • S.ξ x

theorem nijenhuisVec_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.nijenhuisVec X Y x = S.nijenhuisTorsionPhi X Y x - S.extDerivEta x (X x) (Y x) • S.ξ x :=
  by rfl

/-- The `(0, 3)` Nijenhuis tensor `N(u, v, w)` expressed via `F`:
`F(φ u, v, w) - F(φ v, u, w) - F(u, v, φ w) + F(v, u, φ w) + η(w) (F(u, φ v, ξ) - F(v, φ u, ξ))`. -/
def nijenhuisTensor (x : M) (u v w : TangentSpace I x) : ℝ :=
  S.tensorF x (S.φ x u) v w - S.tensorF x (S.φ x v) u w -
    S.tensorF x u v (S.φ x w) + S.tensorF x v u (S.φ x w) +
    S.η x w * (S.tensorF x u (S.φ x v) (S.ξ x) - S.tensorF x v (S.φ x u) (S.ξ x))

theorem nijenhuisTensor_def (x : M) (u v w : TangentSpace I x) :
    S.nijenhuisTensor x u v w =
      S.tensorF x (S.φ x u) v w - S.tensorF x (S.φ x v) u w -
        S.tensorF x u v (S.φ x w) + S.tensorF x v u (S.φ x w) +
        S.η x w * (S.tensorF x u (S.φ x v) (S.ξ x) - S.tensorF x v (S.φ x u) (S.ξ x)) := by rfl

private theorem nijenhuisTorsionPhi_eq_covDerivPhi {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.nijenhuisTorsionPhi X Y x =
      S.covDerivPhi x (S.φ x (X x)) (Y x) - S.covDerivPhi x (S.φ x (Y x)) (X x) -
        S.φ x (S.covDerivPhi x (X x) (Y x)) + S.φ x (S.covDerivPhi x (Y x) (X x)) := by
  have ht : ∀ {U V : Π y : M, TangentSpace I y}, MDiffAt (T% U) x → MDiffAt (T% V) x →
      S.cov V x (U x) - S.cov U x (V x) = mlieBracket I U V x :=
    fun hU hV ↦ (torsion_eq_zero_iff S.cov).1 S.isLeviCivitaConnection.torsion hU hV
  have hφX := S.mdifferentiableAt_φ_apply hX
  have hφY := S.mdifferentiableAt_φ_apply hY
  rw [nijenhuisTorsionPhi_def, ← ht hφX hφY, ← ht hX hY, ← ht hφX hY, ← ht hX hφY,
    S.covDerivPhi_apply hY (S.φ x (X x)), S.covDerivPhi_apply hX (S.φ x (Y x)),
    S.covDerivPhi_apply hY (X x), S.covDerivPhi_apply hX (Y x)]
  simp only [map_sub]; abel

/-- **Nijenhuis pairing identity**: for differentiable vector fields `X, Y`,
`g(N(X, Y), w) = N(X_x, Y_x, w)`. -/
theorem metric_nijenhuisVec_eq_nijenhuisTensor {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (w : TangentSpace I x) :
    S.metric x (S.nijenhuisVec X Y x) w = S.nijenhuisTensor x (X x) (Y x) w := by
  rw [nijenhuisVec_def, S.nijenhuisTorsionPhi_eq_covDerivPhi hX hY, S.extDerivEta_eq_tensorF,
    nijenhuisTensor_def]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.metric_φ_apply, ← S.tensorF_apply_eq]
  ring

/-- Symmetric Levi-Civita bracket `{X, Y} = ∇_X Y + ∇_Y X`. -/
def symmBracket (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  S.cov Y x (X x) + S.cov X x (Y x)
theorem symmBracket_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.symmBracket X Y x = S.cov Y x (X x) + S.cov X x (Y x) := by rfl

/-- Associated symmetric Nijenhuis torsion `{φ, φ}(X, Y)`:
`{φ X, φ Y} + φ²({X, Y}) - φ({φ X, Y}) - φ({X, φ Y})`. -/
def assocNijenhuisTorsionPhi (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  S.symmBracket (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
    S.φ x (S.φ x (S.symmBracket X Y x)) -
    S.φ x (S.symmBracket (fun y ↦ S.φ y (X y)) Y x) -
    S.φ x (S.symmBracket X (fun y ↦ S.φ y (Y y)) x)

theorem assocNijenhuisTorsionPhi_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.assocNijenhuisTorsionPhi X Y x =
      S.symmBracket (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
        S.φ x (S.φ x (S.symmBracket X Y x)) -
        S.φ x (S.symmBracket (fun y ↦ S.φ y (X y)) Y x) -
        S.φ x (S.symmBracket X (fun y ↦ S.φ y (Y y)) x) := by rfl

/-- The `(1, 2)` associated Nijenhuis vector tensor
`N̂(X, Y) = {φ, φ}(X, Y) - (𝓛_ξ g)(X, Y) • ξ`. -/
def assocNijenhuisVec (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  S.assocNijenhuisTorsionPhi X Y x - S.metric.lieDerivMetric S.cov S.ξ x (X x) (Y x) • S.ξ x

theorem assocNijenhuisVec_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.assocNijenhuisVec X Y x =
      S.assocNijenhuisTorsionPhi X Y x -
        S.metric.lieDerivMetric S.cov S.ξ x (X x) (Y x) • S.ξ x := by rfl

/-- The `(0, 3)` associated Nijenhuis tensor `N̂(u, v, w)` expressed via `F`:
`F(φ u, v, w) + F(φ v, u, w) - F(u, v, φ w) - F(v, u, φ w) + η(w) (F(u, φ v, ξ) + F(v, φ u, ξ))`. -/
def assocNijenhuisTensor (x : M) (u v w : TangentSpace I x) : ℝ :=
  S.tensorF x (S.φ x u) v w + S.tensorF x (S.φ x v) u w -
    S.tensorF x u v (S.φ x w) - S.tensorF x v u (S.φ x w) +
    S.η x w * (S.tensorF x u (S.φ x v) (S.ξ x) + S.tensorF x v (S.φ x u) (S.ξ x))

theorem assocNijenhuisTensor_def (x : M) (u v w : TangentSpace I x) :
    S.assocNijenhuisTensor x u v w =
      S.tensorF x (S.φ x u) v w + S.tensorF x (S.φ x v) u w -
        S.tensorF x u v (S.φ x w) - S.tensorF x v u (S.φ x w) +
        S.η x w * (S.tensorF x u (S.φ x v) (S.ξ x) + S.tensorF x v (S.φ x u) (S.ξ x)) := by rfl

private theorem assocNijenhuisTorsionPhi_eq_covDerivPhi {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.assocNijenhuisTorsionPhi X Y x =
      S.covDerivPhi x (S.φ x (X x)) (Y x) + S.covDerivPhi x (S.φ x (Y x)) (X x) -
        S.φ x (S.covDerivPhi x (X x) (Y x)) - S.φ x (S.covDerivPhi x (Y x) (X x)) := by
  rw [assocNijenhuisTorsionPhi_def, symmBracket_def, symmBracket_def, symmBracket_def,
    symmBracket_def, S.covDerivPhi_apply hY (S.φ x (X x)), S.covDerivPhi_apply hX (S.φ x (Y x)),
    S.covDerivPhi_apply hY (X x), S.covDerivPhi_apply hX (Y x)]
  simp only [map_add, map_sub]; abel

/-- **Associated Nijenhuis pairing identity**: for differentiable vector fields `X, Y`,
`g(N̂(X, Y), w) = N̂(X_x, Y_x, w)`. -/
theorem metric_assocNijenhuisVec_eq_assocNijenhuisTensor {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (w : TangentSpace I x) :
    S.metric x (S.assocNijenhuisVec X Y x) w = S.assocNijenhuisTensor x (X x) (Y x) w := by
  rw [assocNijenhuisVec_def, S.assocNijenhuisTorsionPhi_eq_covDerivPhi hX hY,
    S.lieDerivMetric_ξ_apply, assocNijenhuisTensor_def]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.metric_φ_apply, ← S.tensorF_apply_eq]
  ring

/-! ### 6. `*`-Ricci Tensor, `*`-Scalar Curvature, and Constant-Curvature Space Forms -/

section Curvature
variable [T2Space M]

private def starRicciBilin (x : M) (u v : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  ((S.metric x).toBilinForm.compRight (S.φ x)).compLeft (((S.cov.curvatureTensor x).flip u).flip v)

/-- The **`*`-Ricci tensor** `Ric*(u, v) = tr_g((a, b) ↦ g(R(a, u) v, φ b))`. -/
def starRicciTensor (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (S.starRicciBilin x u v))
    (fun u₁ u₂ v ↦ by
      have h : S.starRicciBilin x (u₁ + u₂) v =
          S.starRicciBilin x u₁ v + S.starRicciBilin x u₂ v := by
        ext a b
        change S.metric x (S.cov.curvatureTensor x a (u₁ + u₂) v) (S.φ x b) =
          S.metric x (S.cov.curvatureTensor x a u₁ v) (S.φ x b) +
            S.metric x (S.cov.curvatureTensor x a u₂ v) (S.φ x b)
        simp
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun c u v ↦ by
      have h : S.starRicciBilin x (c • u) v = c • S.starRicciBilin x u v := by
        ext a b
        change S.metric x (S.cov.curvatureTensor x a (c • u) v) (S.φ x b) =
          c * S.metric x (S.cov.curvatureTensor x a u v) (S.φ x b)
        simp
      rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl)
    (fun u v₁ v₂ ↦ by
      have h : S.starRicciBilin x u (v₁ + v₂) =
          S.starRicciBilin x u v₁ + S.starRicciBilin x u v₂ := by
        ext a b
        change S.metric x (S.cov.curvatureTensor x a u (v₁ + v₂)) (S.φ x b) =
          S.metric x (S.cov.curvatureTensor x a u v₁) (S.φ x b) +
            S.metric x (S.cov.curvatureTensor x a u v₂) (S.φ x b)
        simp
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun c u v ↦ by
      have h : S.starRicciBilin x u (c • v) = c • S.starRicciBilin x u v := by
        ext a b
        change S.metric x (S.cov.curvatureTensor x a u (c • v)) (S.φ x b) =
          c * S.metric x (S.cov.curvatureTensor x a u v) (S.φ x b)
        simp
      rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl)

theorem starRicciTensor_def (x : M) (u v : TangentSpace I x) :
    S.starRicciTensor x u v =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        (((S.metric x).toBilinForm.compRight (S.φ x)).compLeft
          (((S.cov.curvatureTensor x).flip u).flip v)) := by rfl

/-- The **`*`-scalar curvature** `τ* = tr_g(Ric*)`. -/
def starScalarCurvature (x : M) : ℝ :=
  (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.starRicciTensor x)

theorem starScalarCurvature_def (x : M) :
    S.starScalarCurvature x =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.starRicciTensor x) :=
  by rfl

/-- A manifold is **`*`-scalar-flat** if its `*`-scalar curvature vanishes everywhere. -/
def IsStarScalarFlat : Prop := ∀ x : M, S.starScalarCurvature x = 0
theorem isStarScalarFlat_def : S.IsStarScalarFlat ↔ ∀ x : M, S.starScalarCurvature x = 0 := Iff.rfl
@[simp, grind =] theorem isStarScalarFlat_iff :
    S.IsStarScalarFlat ↔ ∀ x : M, S.starScalarCurvature x = 0 := Iff.rfl

/-- Orthonormal basis formula for `Ric*`: `Ric*(u, v) = ∑ i, g(R(b i, u) v, φ (b i))`. -/
theorem starRicciTensor_eq_sum_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then 1 else 0) (u v : TangentSpace I x) :
    S.starRicciTensor x u v =
      ∑ i, S.metric x (S.cov.curvatureTensor x (b i) u v) (S.φ x (b i)) := by
  have hsum := LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x) (S.starRicciBilin x u v) b (fun _ ↦ 1) (fun _ ↦ one_pow 2) hb
  simpa [starRicciTensor_def, starRicciBilin] using hsum

/-- Orthonormal basis formula for `τ*`: `τ* = ∑ i, Ric*(b i, b i)`. -/
theorem starScalarCurvature_eq_sum_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then 1 else 0) :
    S.starScalarCurvature x = ∑ i, S.starRicciTensor x (b i) (b i) := by
  have hsum := LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x) (S.starRicciTensor x) b (fun _ ↦ 1) (fun _ ↦ one_pow 2) hb
  simpa [starScalarCurvature_def] using hsum

/-- Constant-curvature tensor form `R(u, v)w = κ (g(v, w) u - g(u, w) v)` is equivalent to the
lowered Kulkarni–Nomizu form `g(R(u, v)w, z) = (κ / 2) * (g ⊙ g)(u, v, w, z)`. -/
theorem curvatureTensor_eq_const_iff_kulkarniNomizu (x : M) (κ : ℝ) :
    (∀ u v w : TangentSpace I x,
      S.cov.curvatureTensor x u v w = κ • (S.metric x v w • u - S.metric x u w • v)) ↔
      ∀ u v w z : TangentSpace I x,
        S.metric x (S.cov.curvatureTensor x u v w) z =
          (κ / 2) * LinearMap.BilinForm.kulkarniNomizu (S.metric x).toBilinForm
            (S.metric x).toBilinForm u v w z := by
  refine ⟨fun h u v w z ↦ ?_, fun h u v w ↦ ?_⟩
  · rw [h u v w, LinearMap.BilinForm.kulkarniNomizu_apply]
    simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply]
    ring
  · refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun z ↦ ?_)
    change S.metric x (S.cov.curvatureTensor x u v w -
      κ • (S.metric x v w • u - S.metric x u w • v)) z = 0
    rw [map_sub, sub_apply, h u v w z, LinearMap.BilinForm.kulkarniNomizu_apply]
    simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply]
    ring

section ConstCurv
variable {κ : ℝ}

/-- Constant curvature `κ` implies `Ric(u, v) = ((dim M - 1) * κ) * g(u, v)`. -/
theorem ricciTensor_eq_of_const_curv (x : M)
    (hR : ∀ u v w : TangentSpace I x,
      S.cov.curvatureTensor x u v w = κ • (S.metric x v w • u - S.metric x u w • v))
    (u v : TangentSpace I x) :
    S.cov.ricciTensor x u v = ((Module.finrank ℝ E - 1 : ℝ) * κ) * S.metric x u v := by
  have htr : ((S.metric x).toBilinForm.compLeft (((S.cov.curvatureTensor x).flip u).flip v)) =
      (κ * S.metric x u v) • (S.metric x).toBilinForm -
        κ • ((S.metric x v).toLinearMap.smulRight (S.metric x u).toLinearMap) := by
    ext a b
    change S.metric x (S.cov.curvatureTensor x a u v) b = _
    rw [hR a u v]
    simp only [map_smul, map_sub, smul_apply, sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul, S.metric.apply_comm x a v,
      S.metric.apply_comm x u b]
    ring
  have hsharp : (S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x)
      (S.metric x u).toLinearMap = u :=
    ((LinearMap.BilinForm.eq_metricSharp_iff (S.metric.nondegenerate x) u
      (S.metric x u).toLinearMap).2 fun w ↦ rfl).symm
  rw [ContMDiffNondegenerateMetric.ricciTensor_eq_metricTrace S.metric S.cov x u v, htr,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    LinearMap.BilinForm.metricTrace_smulRight, hsharp]
  change (κ * S.metric x u v) * (Module.finrank ℝ E : ℝ) - κ * S.metric x v u = _
  rw [S.metric.apply_comm x v u]; ring

/-- Constant curvature `κ` implies `Scal = dim M * (dim M - 1) * κ`. -/
theorem scalarCurvature_eq_of_const_curv (x : M)
    (hR : ∀ u v w : TangentSpace I x,
      S.cov.curvatureTensor x u v w = κ • (S.metric x v w • u - S.metric x u w • v)) :
    S.metric.scalarCurvature S.cov x =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ := by
  have hric : S.cov.ricciTensor x =
      (((Module.finrank ℝ E : ℝ) - 1) * κ) • (S.metric x).toBilinForm := by
    ext u v; exact S.ricciTensor_eq_of_const_curv x hR u v
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def, hric,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self]
  change ((Module.finrank ℝ E : ℝ) - 1) * κ * (Module.finrank ℝ E : ℝ) = _
  ring

/-- Constant curvature `κ` implies `Ric*(u, v) = -κ * g(φ u, v)` (since `tr(φ) = 0`). -/
theorem starRicciTensor_eq_of_const_curv (x : M)
    (hR : ∀ u v w : TangentSpace I x,
      S.cov.curvatureTensor x u v w = κ • (S.metric x v w • u - S.metric x u w • v))
    (u v : TangentSpace I x) :
    S.starRicciTensor x u v = -κ * S.metric x (S.φ x u) v := by
  have hbilin : S.starRicciBilin x u v =
      (κ * S.metric x u v) • ((S.metric x).toBilinForm.compRight (S.φ x)) -
        κ • ((S.metric x v).toLinearMap.smulRight ((S.metric x (S.φ x u)).toLinearMap)) := by
    ext a b
    change S.metric x (S.cov.curvatureTensor x a u v) (S.φ x b) = _
    rw [hR a u v]
    simp only [map_smul, map_sub, smul_apply, sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.BilinForm.compRight_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
      S.metric.apply_comm x a v, S.metric_φ_apply x u b]
    ring
  have hsharp : (S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x)
      (S.metric x (S.φ x u)).toLinearMap = S.φ x u :=
    ((LinearMap.BilinForm.eq_metricSharp_iff (S.metric.nondegenerate x) (S.φ x u)
      (S.metric x (S.φ x u)).toLinearMap).2 fun w ↦ rfl).symm
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (S.starRicciBilin x u v) = _
  rw [hbilin, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def, S.trace_φ_eq_zero x,
    mul_zero, zero_sub, LinearMap.BilinForm.metricTrace_smulRight, ← S.φ_def, hsharp]
  change -(κ * S.metric x v (S.φ x u)) = -κ * S.metric x (S.φ x u) v
  rw [S.metric.apply_comm x v]; ring

/-- Every constant-curvature almost paracontact almost paracomplex Riemannian manifold has
vanishing `*`-scalar curvature (`τ* = 0`). -/
theorem starScalarCurvature_eq_zero_of_const_curv (x : M)
    (hR : ∀ u v w : TangentSpace I x,
      S.cov.curvatureTensor x u v w = κ • (S.metric x v w • u - S.metric x u w • v)) :
    S.starScalarCurvature x = 0 := by
  have hstar : S.starRicciTensor x = (-κ) • ((S.metric x).toBilinForm.compLeft (S.φ x)) := by
    ext u v; exact S.starRicciTensor_eq_of_const_curv x hR u v
  rw [starScalarCurvature_def, hstar, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compLeft, S.φ_def, S.trace_φ_eq_zero x, mul_zero]

theorem isStarScalarFlat_of_const_curv
    (hR : ∀ (x : M) (u v w : TangentSpace I x),
      S.cov.curvatureTensor x u v w = κ • (S.metric x v w • u - S.metric x u w • v)) :
    S.IsStarScalarFlat := fun x ↦ S.starScalarCurvature_eq_zero_of_const_curv x (hR x)

theorem sectionalCurvature_eq_of_const_curv (x : M)
    (hR : ∀ u v w : TangentSpace I x,
      S.cov.curvatureTensor x u v w = κ • (S.metric x v w • u - S.metric x u w • v))
    {u v : TangentSpace I x} (hnd : S.metric.IsNonDegeneratePlane x u v) :
    S.metric.sectionalCurvature S.cov x u v = κ :=
  S.metric.sectionalCurvature_eq_of_curvatureTensor S.cov x κ hR hnd

end ConstCurv
end Curvature

end Core
end AlmostParacontactRiemannianStructure

/-! ### 7. Concrete Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

private def stdBasis3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private def stdInnerBilin3 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ

private theorem stdInnerBilin3_basis (i j : Fin 3) :
    stdInnerBilin3 (stdBasis3 i) (stdBasis3 j) = if i = j then 1 else 0 := by
  change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) = _
  rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal]

private def flatMetricR3 :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)) where
  toContMDiffSection :=
    ⟨fun _ ↦ stdInnerBilin3, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := EuclideanSpace ℝ (Fin 3)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (F₂ := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (W := fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ)
        (c := fun _ ↦ stdInnerBilin3) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ := stdInnerBilin3 u
      change ((trivializationAt (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ] ℝ) a).continuousLinearMapAt
        ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := ⟨fun u v ↦ real_inner_comm v u⟩
  nondegenerate _ := bilin_nondegenerate_of_posDef ⟨fun u v ↦ real_inner_comm v u⟩
    fun u hu ↦ real_inner_self_pos.mpr hu

private theorem flatMetricR3_apply (x : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    flatMetricR3 x u v = inner ℝ u v := rfl

private theorem contMDiff_const_hom_R3
    (L₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (E := fun y : EuclideanSpace ℝ (Fin 3) ↦
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ]
              TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) x L₀) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := EuclideanSpace ℝ (Fin 3)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (F₂ := EuclideanSpace ℝ (Fin 3)) (W := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (c := fun _ ↦ L₀) fun a x _ _ ↦ ?_
  ext u i
  simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
    TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- Standard flat almost paracontact almost paracomplex Riemannian structure on
`EuclideanSpace ℝ (Fin 3)` with `φ(e₀) = 0`, `φ(e₁) = e₂`, `φ(e₂) = e₁`, `ξ = e₀`, `η = e₀*`, and
the standard Euclidean inner product. -/
def flatAlmostParacontactRiemannianR3 :
    AlmostParacontactRiemannianStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) where
  toParacontact _ := TauCeti.ParacontactStructure.ofOrthonormalBasis3 stdBasis3
  trace_φ_eq_zero _ := TauCeti.ParacontactStructure.isParacomplex_ofOrthonormalBasis3 stdBasis3
  metric := flatMetricR3
  metric_pos x u hu := by rw [flatMetricR3_apply]; exact real_inner_self_pos.mpr hu
  contMDiff_ξ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  contMDiff_φ := contMDiff_const_hom_R3
    (TauCeti.ParacontactStructure.ofOrthonormalBasis3 stdBasis3).φ.toContinuousLinearMap
  metric_φ_φ x u v := by
    rw [flatMetricR3_apply, flatMetricR3_apply]
    exact (TauCeti.ParacontactStructure.isRiemannianCompatible_ofOrthonormalBasis3
      ⟨fun a b ↦ real_inner_comm b a⟩ stdBasis3 stdInnerBilin3_basis).apply_φ_φ u v

theorem flatAlmostParacontactRiemannianR3_cov_eq_leviCivita
    (Y : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
    {x : EuclideanSpace ℝ (Fin 3)} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    flatAlmostParacontactRiemannianR3.cov Y x u =
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) Y x u :=
  flatMetricR3.leviCivitaConnection_apply_eq_of_apply_eq_inner flatMetricR3_apply hY u

/-- On `flatAlmostParacontactRiemannianR3`, the fundamental tensor `F` vanishes identically. -/
theorem flatAlmostParacontactRiemannianR3_tensorF_eq_zero (x : EuclideanSpace ℝ (Fin 3))
    (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    flatAlmostParacontactRiemannianR3.tensorF x u v w = 0 := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := v
  let w₀ : EuclideanSpace ℝ (Fin 3) :=
    (TauCeti.ParacontactStructure.ofOrthonormalBasis3 stdBasis3).φ v₀
  let Y : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun _ ↦ v₀
  let Z : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun _ ↦ w₀
  have hY : MDiffAt (T% Y) x :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
  have hZ : MDiffAt (T% Z) x :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
  have hcovY : flatAlmostParacontactRiemannianR3.cov Y x u = 0 := by
    rw [flatAlmostParacontactRiemannianR3_cov_eq_leviCivita Y hY u,
      leviCivitaConnection_const_model_space v₀ x, zero_apply]
  have hcovZ : flatAlmostParacontactRiemannianR3.cov Z x u = 0 := by
    rw [flatAlmostParacontactRiemannianR3_cov_eq_leviCivita Z hZ u,
      leviCivitaConnection_const_model_space w₀ x, zero_apply]
  have hφY_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      flatAlmostParacontactRiemannianR3.φ y (Y y)) = Z := rfl
  change flatAlmostParacontactRiemannianR3.tensorF x u (Y x) w = 0
  rw [flatAlmostParacontactRiemannianR3.tensorF_apply hY u w, hφY_eq, hcovY, hcovZ]; simp

/-- On `flatAlmostParacontactRiemannianR3`, the curvature tensor vanishes identically. -/
theorem flatAlmostParacontactRiemannianR3_curvatureTensor_eq_zero (x : EuclideanSpace ℝ (Fin 3))
    (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    flatAlmostParacontactRiemannianR3.cov.curvatureTensor x u v w = 0 := by
  let u₀ : EuclideanSpace ℝ (Fin 3) := u
  let v₀ : EuclideanSpace ℝ (Fin 3) := v
  let w₀ : EuclideanSpace ℝ (Fin 3) := w
  let X : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun _ ↦ u₀
  let Y : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun _ ↦ v₀
  let Z : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun _ ↦ w₀
  have hX : CMDiff ∞ (T% X) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hY : CMDiff ∞ (T% Y) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hZ : CMDiff ∞ (T% Z) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hcovZ (W : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
      (y : EuclideanSpace ℝ (Fin 3)) :
      flatAlmostParacontactRiemannianR3.cov Z y (W y) = 0 := by
    rw [flatAlmostParacontactRiemannianR3_cov_eq_leviCivita Z (hZ.mdifferentiable (by simp) y),
      leviCivitaConnection_const_model_space w₀ y, zero_apply]
  change flatAlmostParacontactRiemannianR3.cov.curvatureTensor x (X x) (Y x) (Z x) = 0
  rw [flatAlmostParacontactRiemannianR3.cov.curvatureTensor_apply x hX hY hZ,
    curvatureOperator_apply]
  have hz1 : (fun y ↦ flatAlmostParacontactRiemannianR3.cov Z y (Y y)) = 0 := funext (hcovZ Y)
  have hz2 : (fun y ↦ flatAlmostParacontactRiemannianR3.cov Z y (X y)) = 0 := funext (hcovZ X)
  rw [hz1, hz2, flatAlmostParacontactRiemannianR3.cov.zero,
    hcovZ (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) X Y) x]
  simp

/-- `flatAlmostParacontactRiemannianR3` is `*`-scalar-flat. -/
theorem flatAlmostParacontactRiemannianR3_isStarScalarFlat :
    flatAlmostParacontactRiemannianR3.IsStarScalarFlat :=
  flatAlmostParacontactRiemannianR3.isStarScalarFlat_of_const_curv (κ := 0) fun x u v w ↦ by
    rw [flatAlmostParacontactRiemannianR3_curvatureTensor_eq_zero, zero_smul]

/-- Negative pointwise witness: an almost paracontact structure on `EuclideanSpace ℝ (Fin 3)` with
`φ = horizProj` (`φ(e₀) = 0`, `φ(e₁) = e₁`, `φ(e₂) = e₂`) has `tr(φ) = 2 ≠ 0` and is therefore
NOT almost paracomplex. -/
def nonParacomplexWitness3 : TauCeti.ParacontactStructure (EuclideanSpace ℝ (Fin 3)) where
  φ := stdBasis3.constr ℝ ![0, stdBasis3 1, stdBasis3 2]
  ξ := stdBasis3 0
  η := stdBasis3.coord 0
  η_ξ := by simp
  φ_apply_φ v := by
    have h0 : stdBasis3.constr ℝ ![0, stdBasis3 1, stdBasis3 2] (stdBasis3 0) = 0 := by simp
    have h1 : stdBasis3.constr ℝ ![0, stdBasis3 1, stdBasis3 2] (stdBasis3 1) = stdBasis3 1 := by
      simp
    have h2 : stdBasis3.constr ℝ ![0, stdBasis3 1, stdBasis3 2] (stdBasis3 2) = stdBasis3 2 := by
      simp
    conv_lhs => rw [← stdBasis3.sum_repr v]
    conv_rhs => rw [← stdBasis3.sum_repr v]
    simp only [Fin.sum_univ_three, map_add, map_smul, h0, h1, h2, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2), smul_zero, zero_add, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    module

theorem nonParacomplexWitness3_trace_eq_two :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) nonParacomplexWitness3.φ = 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ stdBasis3]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fin.sum_univ_three,
    nonParacomplexWitness3, Module.Basis.constr_basis, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_zero, Finsupp.coe_zero, Pi.zero_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]
  norm_num

theorem not_isParacomplex_nonParacomplexWitness3 : ¬ nonParacomplexWitness3.IsParacomplex := by
  rw [TauCeti.ParacontactStructure.isParacomplex_def, nonParacomplexWitness3_trace_eq_two]
  norm_num

end Witnesses

end Manifold
