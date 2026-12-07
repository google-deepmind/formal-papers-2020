module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "New cosmological
   solutions in hybrid metric-Palatini gravity from dynamical symmetries", arXiv:2011.05615
   (v1), https://arxiv.org/abs/2011.05615, DOI: https://doi.org/10.1142/S0217732321501005.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Dynamical Lie-Bracket Symmetries on First Jet Space

This module formalizes `Eqs. (12)`–`(14)` (`FL.0`, `fl.01`, `fl.02`) of Section 3 (`sec3`,
`main.tex:302-340`) of *New cosmological solutions in hybrid metric-Palatini gravity from dynamical
symmetries* (`arXiv:2011.05615v2`), under standard Lean axioms.

## Main contents

1. **Jet-space vector fields (`Eqs. (12)`–`(13)`, `FL.0`, `fl.01`, `main.tex:307-315`)**:
   `jetVectorField` (`Γ = ∂_t + v ∂_q + ω ∂_v`), `jetTotalDeriv` (`d/dt` along `Γ`), and
   `firstProlongation` (`X^{[1]} = ξ ∂_t + η ∂_q + (Γ η - (Γ ξ) v) ∂_v`).
2. **Lie-bracket symmetry condition (`Eq. (14)`, `fl.02`, `main.tex:327-340`)**:
   `jetLieBracket`, `jetLieBracket_eq_mlieBracket`, `IsDynamicalLieSymmetry`
   (`[X^{[1]}, Γ] = λ Γ`), component characterization `isDynamicalLieSymmetry_at_iff`,
   gauge-fixed specialization `ξ = 0` (`isDynamicalLieSymmetry_gauge_zero_iff`), and
   `hasDerivAt_along_secondOrderODE`.
3. **Non-vacuity witnesses**:
   `witness_dynamicalLieSymmetry_harmonicOscillator` (verifying both a genuine
   velocity-dependent contact/dynamical symmetry `ξ = 0, η = v` and scaling symmetry `η = q`
   for `ω(t, q, v) = -q` on `ℝ`).
-/

public section

namespace Papers.arxiv_2011_05615

open ContinuousLinearMap VectorField
open scoped Manifold

noncomputable section

section JetSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hamiltonian / dynamical vector field `Γ = ∂_t + v ∂_q + ω(t, q, v) ∂_v` on the first
jet space `ℝ × E × E` associated with the second-order ODE `q'' = ω(t, q, v)`
(`Eqs. (12)` and `(14)`, `main.tex:307-333`). -/
def jetVectorField (ω : ℝ × E × E → E) (z : ℝ × E × E) : ℝ × E × E :=
  (1, z.2.2, ω z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Unfolding formula for `jetVectorField`. -/
theorem jetVectorField_def (ω : ℝ × E × E → E) (z : ℝ × E × E) :
    jetVectorField ω z = (1, z.2.2, ω z) := by rfl

/-- Total time derivative `Γ(F)(z) = DF_z(Γ(z))` along `jetVectorField ω`
(`main.tex:331-336`). -/
def jetTotalDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ω : ℝ × E × E → E) (F : ℝ × E × E → G) (z : ℝ × E × E) : G :=
  fderiv ℝ F z (jetVectorField ω z)

/-- Unfolding formula for `jetTotalDeriv`. -/
theorem jetTotalDeriv_def {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ω : ℝ × E × E → E) (F : ℝ × E × E → G) (z : ℝ × E × E) :
    jetTotalDeriv ω F z = fderiv ℝ F z (jetVectorField ω z) := by rfl

/-- First prolongation `X^{[1]} = ξ ∂_t + η ∂_q + (Γ(η) - Γ(ξ) v) ∂_v` of the generator
`X = ξ ∂_t + η ∂_q` (`Eq. (13)` and `main.tex:333-336`). -/
def firstProlongation (ω : ℝ × E × E → E) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (z : ℝ × E × E) : ℝ × E × E :=
  (ξ z, η z, jetTotalDeriv ω η z - jetTotalDeriv ω ξ z • z.2.2)

/-- Unfolding formula for `firstProlongation`. -/
theorem firstProlongation_def (ω : ℝ × E × E → E) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (z : ℝ × E × E) :
    firstProlongation ω ξ η z = (ξ z, η z, jetTotalDeriv ω η z - jetTotalDeriv ω ξ z • z.2.2) :=
  by rfl

/-- Along any solution `q` of `q'' = ω(t, q, q')` (`Eq. (12)`, `main.tex:307-309`), the total
derivative of `F(t, q(t), q'(t))` equals `jetTotalDeriv ω F (t, q(t), q'(t))`. -/
theorem hasDerivAt_along_secondOrderODE {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ω : ℝ × E × E → E} {F : ℝ × E × E → G} {q q' : ℝ → E} {t : ℝ}
    (hq : HasDerivAt q (q' t) t) (hq' : HasDerivAt q' (ω (t, q t, q' t)) t)
    (hF : DifferentiableAt ℝ F (t, q t, q' t)) :
    HasDerivAt (fun s ↦ F (s, q s, q' s)) (jetTotalDeriv ω F (t, q t, q' t)) t := by
  have hpath : HasDerivAt (fun s ↦ (s, q s, q' s)) (jetVectorField ω (t, q t, q' t)) t :=
    (hasDerivAt_id t).prodMk (hq.prodMk hq')
  exact hF.hasFDerivAt.comp_hasDerivAt t hpath

/-- Lie bracket `[U, V](z) = DV_z(U z) - DU_z(V z)` of vector fields on `ℝ × E × E`. -/
def jetLieBracket (U V : ℝ × E × E → ℝ × E × E) (z : ℝ × E × E) : ℝ × E × E :=
  fderiv ℝ V z (U z) - fderiv ℝ U z (V z)

/-- Unfolding formula for `jetLieBracket`. -/
theorem jetLieBracket_def (U V : ℝ × E × E → ℝ × E × E) (z : ℝ × E × E) :
    jetLieBracket U V z = fderiv ℝ V z (U z) - fderiv ℝ U z (V z) := by rfl

/-- `jetLieBracket` coincides with TauCeti/Mathlib's manifold Lie bracket
`VectorField.mlieBracket` on `ℝ × E × E`. -/
theorem jetLieBracket_eq_mlieBracket (U V : ℝ × E × E → ℝ × E × E) :
    jetLieBracket U V =
      VectorField.mlieBracket 𝓘(ℝ, ℝ × E × E)
        (U : ∀ y : ℝ × E × E, TangentSpace 𝓘(ℝ, ℝ × E × E) y)
        (V : ∀ y : ℝ × E × E, TangentSpace 𝓘(ℝ, ℝ × E × E) y) := by
  have h := VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := ℝ × E × E) (V := U) (W := V)
  exact h.symm

/-- **Dynamical / Lie symmetry condition (`Eq. (14)`, `main.tex:327-330`)**:
`[X^{[1]}, Γ] = λ Γ` on `U ⊆ ℝ × E × E`. -/
def IsDynamicalLieSymmetry (ω : ℝ × E × E → E) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (lam : ℝ × E × E → ℝ) (U : Set (ℝ × E × E)) : Prop :=
  ∀ z ∈ U, jetLieBracket (firstProlongation ω ξ η) (jetVectorField ω) z =
    lam z • jetVectorField ω z

/-- Unfolding characterization of `IsDynamicalLieSymmetry`. -/
theorem isDynamicalLieSymmetry_def (ω : ℝ × E × E → E) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (lam : ℝ × E × E → ℝ) (U : Set (ℝ × E × E)) :
    IsDynamicalLieSymmetry ω ξ η lam U ↔
      ∀ z ∈ U, jetLieBracket (firstProlongation ω ξ η) (jetVectorField ω) z =
        lam z • jetVectorField ω z :=
  Iff.rfl

private theorem fderiv_jetVectorField {ω : ℝ × E × E → E} {z : ℝ × E × E}
    (hω : DifferentiableAt ℝ ω z) (w : ℝ × E × E) :
    fderiv ℝ (jetVectorField ω) z w = (0, w.2.2, fderiv ℝ ω z w) := by
  let projV : ℝ × E × E →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ × E |> fun _ ↦ E × E))
  have hd : HasFDerivAt (jetVectorField ω)
      ((0 : ℝ × E × E →L[ℝ] ℝ).prod (projV.prod (fderiv ℝ ω z))) z :=
    (hasFDerivAt_const (1 : ℝ) z).prodMk (projV.hasFDerivAt.prodMk hω.hasFDerivAt)
  rw [hd.fderiv]
  rfl

private theorem fderiv_firstProlongation {ω : ℝ × E × E → E} {ξ : ℝ × E × E → ℝ}
    {η : ℝ × E × E → E} {z : ℝ × E × E} (hξ : DifferentiableAt ℝ ξ z)
    (hη : DifferentiableAt ℝ η z)
    (hζ : DifferentiableAt ℝ (fun y ↦ jetTotalDeriv ω η y - jetTotalDeriv ω ξ y • y.2.2) z)
    (w : ℝ × E × E) :
    fderiv ℝ (firstProlongation ω ξ η) z w =
      (fderiv ℝ ξ z w, fderiv ℝ η z w,
        fderiv ℝ (fun y ↦ jetTotalDeriv ω η y - jetTotalDeriv ω ξ y • y.2.2) z w) := by
  have hd : HasFDerivAt (firstProlongation ω ξ η)
      ((fderiv ℝ ξ z).prod ((fderiv ℝ η z).prod
        (fderiv ℝ (fun y ↦ jetTotalDeriv ω η y - jetTotalDeriv ω ξ y • y.2.2) z))) z :=
    hξ.hasFDerivAt.prodMk (hη.hasFDerivAt.prodMk hζ.hasFDerivAt)
  rw [hd.fderiv]
  rfl

/-- **Component characterization of `Eq. (14)` (`main.tex:327-336`)**:
Because the `q`-component of `[X^{[1]}, Γ] = λ Γ` holds automatically from the prolongation
formula, `[X^{[1]}, Γ] = λ Γ` holds at `z` iff `λ(z) = -Γ(ξ)(z)` and the acceleration
determining equation `fderiv ω (X^{[1]}) - Γ(Γ(η) - Γ(ξ) v) = -(Γ(ξ)) ω` holds. -/
theorem isDynamicalLieSymmetry_at_iff {ω : ℝ × E × E → E} {ξ : ℝ × E × E → ℝ}
    {η : ℝ × E × E → E} {lam : ℝ × E × E → ℝ} {z : ℝ × E × E}
    (hω : DifferentiableAt ℝ ω z) (hξ : DifferentiableAt ℝ ξ z)
    (hη : DifferentiableAt ℝ η z)
    (hζ : DifferentiableAt ℝ (fun y ↦ jetTotalDeriv ω η y - jetTotalDeriv ω ξ y • y.2.2) z) :
    jetLieBracket (firstProlongation ω ξ η) (jetVectorField ω) z =
        lam z • jetVectorField ω z ↔
      lam z = -jetTotalDeriv ω ξ z ∧
        fderiv ℝ ω z (firstProlongation ω ξ η z) -
          jetTotalDeriv ω (fun y ↦ jetTotalDeriv ω η y - jetTotalDeriv ω ξ y • y.2.2) z =
            (-jetTotalDeriv ω ξ z) • ω z := by
  rw [jetLieBracket_def, fderiv_jetVectorField hω, fderiv_firstProlongation hξ hη hζ]
  simp only [firstProlongation_def, jetTotalDeriv_def, jetVectorField_def, Prod.smul_mk,
    smul_eq_mul, mul_one, Prod.mk_sub_mk, zero_sub, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, _, h3⟩
    refine ⟨h1.symm, ?_⟩
    rw [h3, ← h1]
  · rintro ⟨hlam, h3⟩
    refine ⟨hlam.symm, ?_, ?_⟩
    · rw [hlam]; module
    · rw [hlam]; exact h3

/-- **Gauge-fixed `ξ = 0` dynamical symmetry (`main.tex:336-340`)**:
When `ξ = 0`, `λ = 0` and `[X^{[1]}, Γ] = 0` holds iff `Γ(Γ(η)) = X^{[1]}(ω)`. -/
theorem isDynamicalLieSymmetry_gauge_zero_iff {ω : ℝ × E × E → E} {η : ℝ × E × E → E}
    {lam : ℝ × E × E → ℝ} {z : ℝ × E × E} (hω : DifferentiableAt ℝ ω z)
    (hη : DifferentiableAt ℝ η z) (hΓη : DifferentiableAt ℝ (jetTotalDeriv ω η) z) :
    jetLieBracket (firstProlongation ω 0 η) (jetVectorField ω) z =
        lam z • jetVectorField ω z ↔
      lam z = 0 ∧
        jetTotalDeriv ω (jetTotalDeriv ω η) z = fderiv ℝ ω z (firstProlongation ω 0 η z) := by
  have h0fun : jetTotalDeriv ω (0 : ℝ × E × E → ℝ) = 0 := by
    funext y
    rw [jetTotalDeriv_def, show (0 : ℝ × E × E → ℝ) = fun _ ↦ 0 from rfl,
      (hasFDerivAt_const (0 : ℝ) y).fderiv]
    rfl
  have hζ : DifferentiableAt ℝ
      (fun y ↦ jetTotalDeriv ω η y - jetTotalDeriv ω (0 : ℝ × E × E → ℝ) y • y.2.2) z := by
    simpa [h0fun] using hΓη
  have hξ0 : DifferentiableAt ℝ (0 : ℝ × E × E → ℝ) z := differentiableAt_const (0 : ℝ)
  rw [isDynamicalLieSymmetry_at_iff hω hξ0 hη hζ]
  simp only [h0fun, Pi.zero_apply, zero_smul, sub_zero, neg_zero]
  constructor
  · rintro ⟨hlam, h3⟩
    exact ⟨hlam, (sub_eq_zero.mp h3).symm⟩
  · rintro ⟨hlam, h3⟩
    exact ⟨hlam, sub_eq_zero.mpr h3.symm⟩

end JetSymmetry

/-! ### 2. Non-Vacuity Witness for `Eq. (14)` -/

/-- Concrete non-vacuity witness for `Eq. (14)` on the 1D harmonic oscillator `q'' = -q`
(`ω(t, q, v) = -q`), verifying both the genuine velocity-dependent dynamical/contact symmetry
`ξ = 0, η = v` (`[X^{[1]}, Γ] = 0`) and the point scaling symmetry `ξ = 0, η = q`
(`[X^{[1]}, Γ] = 0`). -/
theorem witness_dynamicalLieSymmetry_harmonicOscillator :
    let ω : ℝ × ℝ × ℝ → ℝ := fun z ↦ -z.2.1
    let ηDyn : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.2
    let ηScale : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.1
    IsDynamicalLieSymmetry ω 0 ηDyn 0 Set.univ ∧
      IsDynamicalLieSymmetry ω 0 ηScale 0 Set.univ := by
  intro ω ηDyn ηScale
  let projQ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let projV : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hω : Differentiable ℝ ω := (-projQ).differentiable
  have hηDyn : Differentiable ℝ ηDyn := projV.differentiable
  have hηScale : Differentiable ℝ ηScale := projQ.differentiable
  have hΓηDyn : jetTotalDeriv ω ηDyn = fun z ↦ -z.2.1 := by
    funext z
    rw [jetTotalDeriv_def, show ηDyn = projV from rfl, projV.hasFDerivAt.fderiv]
    rfl
  have hΓηScale : jetTotalDeriv ω ηScale = fun z ↦ z.2.2 := by
    funext z
    rw [jetTotalDeriv_def, show ηScale = projQ from rfl, projQ.hasFDerivAt.fderiv]
    rfl
  refine ⟨fun z _ ↦ ?_, fun z _ ↦ ?_⟩
  · rw [isDynamicalLieSymmetry_gauge_zero_iff (hω z) (hηDyn z) (by rw [hΓηDyn]; exact hω z)]
    refine ⟨rfl, ?_⟩
    rw [hΓηDyn, jetTotalDeriv_def,
      show (fun z : ℝ × ℝ × ℝ ↦ -z.2.1) = (-projQ : ℝ × ℝ × ℝ →L[ℝ] ℝ) from rfl,
      show ω = (-projQ : ℝ × ℝ × ℝ →L[ℝ] ℝ) from rfl, (-projQ).hasFDerivAt.fderiv]
    simp [firstProlongation_def, jetVectorField_def, projQ, ηDyn]
  · rw [isDynamicalLieSymmetry_gauge_zero_iff (hω z) (hηScale z)
      (by rw [hΓηScale]; exact hηDyn z)]
    refine ⟨rfl, ?_⟩
    rw [hΓηScale, jetTotalDeriv_def, show (fun z : ℝ × ℝ × ℝ ↦ z.2.2) = projV from rfl,
      projV.hasFDerivAt.fderiv, show ω = (-projQ : ℝ × ℝ × ℝ →L[ℝ] ℝ) from rfl,
      (-projQ).hasFDerivAt.fderiv]
    simp [firstProlongation_def, jetVectorField_def, projQ, projV, ηScale]

end

end Papers.arxiv_2011_05615
