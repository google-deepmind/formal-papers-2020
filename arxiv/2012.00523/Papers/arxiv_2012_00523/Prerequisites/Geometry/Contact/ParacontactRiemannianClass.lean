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

public import Papers.arxiv_2012_00523.Prerequisites.Geometry.Contact.ParacontactRiemannian

/-!
# Manev–Staikova 11-Class Decomposition for Almost Paracontact Riemannian Manifolds

Basis-free formalization of the Manev–Staikova (2001) orthogonal classification of almost
paracontact almost paracomplex Riemannian manifolds `(M, φ, ξ, η, g)` into 11 basic classes
`𝓕₁, …, 𝓕₁₁` (indexed by `k : Fin 11`, with `k = 0` for `𝓕₁`, …, `k = 10` for `𝓕₁₁`), together
with the three-dimensional specialization (Manev–Tavkova 2018, eq. (2.4)) where `F² = F³ = F⁶ =
F⁷ = 0` identically and the remaining seven components take explicit `φ`-basis coordinate forms.

## Main declarations

- **Manev–Staikova 11-component projectors**
  (`Manifold.AlmostParacontactRiemannianStructure`):
  `component`, evaluation lemmas `component_zero`–`component_ten`, `component_comm_right`,
  `sum_component_eq_tensorF`, `component_ξ_left`, `component_horiz_right`, `component_horiz_left`,
  `component_horiz`, `component_eq_zero_of_tensorF_eq_zero`.
- **Class predicates**:
  `IsInClassSet`, `IsBasicClass`, `isInClassSet_def`, `isInClassSet_iff`, `isBasicClass_def`,
  `isBasicClass_iff`, `IsInClassSet.mono`, `IsInClassSet.inter`, `IsInClassSet.tensorF_eq_sum`,
  `IsBasicClass.tensorF_eq`, `isInClassSet_univ`, `isInClassSet_empty_iff_tensorF_eq_zero`.
- **3D specialization (Manev–Tavkova eq. (2.4))**:
  Given any adapted 3D `φ`-basis `b` with
  `(S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b`:
  - Vanishing of `F²`, `F³`, `F⁶`, `F⁷`:
    `component_one_eq_zero_of_isPhiBasis3`, `component_two_eq_zero_of_isPhiBasis3`,
    `component_five_eq_zero_of_isPhiBasis3`, `component_six_eq_zero_of_isPhiBasis3`,
    `isInClassSet_3d_of_isPhiBasis3`.
  - Explicit coordinate formulas matching eq. (2.4) for the seven surviving components:
    `component_zero_of_isPhiBasis3`, `component_three_of_isPhiBasis3`,
    `component_four_of_isPhiBasis3`, `component_seven_of_isPhiBasis3`,
    `component_eight_of_isPhiBasis3`, `component_nine_of_isPhiBasis3`,
    `component_ten_of_isPhiBasis3`.
- **Flat `ℝ³` witness**:
  `flatAlmostParacontactRiemannianR3_isInClassSet_empty`.
-/

public section

open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Manifold.AlmostParacontactRiemannianStructure

section Components
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostParacontactRiemannianStructure I M)

/-! ### 1. Manev–Staikova 11-Component Projectors -/

private def comp0 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (1 / (2 * (S.halfDim : ℝ))) *
    (S.metric x (S.φ x u) (S.φ x v) * S.leeFormTheta x (S.φ x (S.φ x w)) +
      S.metric x (S.φ x u) (S.φ x w) * S.leeFormTheta x (S.φ x (S.φ x v)) -
      S.metric x u (S.φ x v) * S.leeFormTheta x (S.φ x w) -
      S.metric x u (S.φ x w) * S.leeFormTheta x (S.φ x v))

private def comp2 (x : M) (u v w : TangentSpace I x) : ℝ :=
  let fh := fun a b c ↦ S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c)
  (1 / 4 : ℝ) *
    (2 * fh u v w - fh v w u - fh w u v +
      fh (S.φ x v) (S.φ x w) u + fh (S.φ x w) (S.φ x v) u)

private def comp3 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
    (S.metric x (S.φ x u) (S.φ x v) * S.η x w + S.metric x (S.φ x u) (S.φ x w) * S.η x v)

private def comp4 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
    (S.metric x u (S.φ x v) * S.η x w + S.metric x u (S.φ x w) * S.η x v)

private def compB (σ₁ σ₂ : ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  let B := fun a b ↦ S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x)
  (1 / 4 : ℝ) *
    (B u v + σ₁ * B v u + σ₂ * B (S.φ x u) (S.φ x v) + σ₁ * σ₂ * B (S.φ x v) (S.φ x u))

/-- The `k`-th Manev–Staikova component `F^{k+1}(u, v, w)` (`k : Fin 11`) of the fundamental
`(0, 3)`-tensor `F` at `x : M`. -/
def component (k : Fin 11) (x : M) (u v w : TangentSpace I x) : ℝ :=
  match k with
  | ⟨0, _⟩ => S.comp0 x u v w
  | ⟨1, _⟩ =>
    S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) -
      S.comp0 x u v w - S.comp2 x u v w
  | ⟨2, _⟩ => S.comp2 x u v w
  | ⟨3, _⟩ => S.comp3 x u v w
  | ⟨4, _⟩ => S.comp4 x u v w
  | ⟨5, _⟩ =>
    S.compB 1 1 x u v * S.η x w + S.compB 1 1 x u w * S.η x v -
      S.comp3 x u v w - S.comp4 x u v w
  | ⟨6, _⟩ => S.compB (-1) 1 x u v * S.η x w + S.compB (-1) 1 x u w * S.η x v
  | ⟨7, _⟩ => S.compB 1 (-1) x u v * S.η x w + S.compB 1 (-1) x u w * S.η x v
  | ⟨8, _⟩ => S.compB (-1) (-1) x u v * S.η x w + S.compB (-1) (-1) x u w * S.η x v
  | ⟨9, _⟩ => S.η x u * S.tensorF x (S.ξ x) (S.horizProj x v) (S.horizProj x w)
  | ⟨10, _⟩ => S.η x u * (S.η x v * S.leeFormOmega x w + S.η x w * S.leeFormOmega x v)

theorem component_zero (x : M) (u v w : TangentSpace I x) :
    S.component 0 x u v w =
      (1 / (2 * (S.halfDim : ℝ))) *
        (S.metric x (S.φ x u) (S.φ x v) * S.leeFormTheta x (S.φ x (S.φ x w)) +
          S.metric x (S.φ x u) (S.φ x w) * S.leeFormTheta x (S.φ x (S.φ x v)) -
          S.metric x u (S.φ x v) * S.leeFormTheta x (S.φ x w) -
          S.metric x u (S.φ x w) * S.leeFormTheta x (S.φ x v)) := by rfl

theorem component_one (x : M) (u v w : TangentSpace I x) :
    S.component 1 x u v w =
      S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) -
        S.component 0 x u v w - S.component 2 x u v w := by rfl

theorem component_two (x : M) (u v w : TangentSpace I x) :
    S.component 2 x u v w =
      (1 / 4 : ℝ) *
        (2 * S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) -
          S.tensorF x (S.horizProj x v) (S.horizProj x w) (S.horizProj x u) -
          S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.horizProj x v) +
          S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x w)) (S.horizProj x u) +
          S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x v)) (S.horizProj x u)) := by
  rfl

theorem component_three (x : M) (u v w : TangentSpace I x) :
    S.component 3 x u v w =
      (S.leeFormTheta x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
        (S.metric x (S.φ x u) (S.φ x v) * S.η x w +
          S.metric x (S.φ x u) (S.φ x w) * S.η x v) := by rfl

theorem component_four (x : M) (u v w : TangentSpace I x) :
    S.component 4 x u v w =
      (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
        (S.metric x u (S.φ x v) * S.η x w + S.metric x u (S.φ x w) * S.η x v) := by rfl

theorem component_five (x : M) (u v w : TangentSpace I x) :
    S.component 5 x u v w =
      (1 / 4 : ℝ) *
        (S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) +
          1 * S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) +
          1 * S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) +
          1 * 1 * S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x)) *
          S.η x w +
        (1 / 4 : ℝ) *
          (S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) +
            1 * S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) +
            1 * S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) +
            1 * 1 * S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x)) *
            S.η x v -
        S.component 3 x u v w - S.component 4 x u v w := by rfl

theorem component_six (x : M) (u v w : TangentSpace I x) :
    S.component 6 x u v w =
      (1 / 4 : ℝ) *
        (S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) +
          (-1) * S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) +
          1 * S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) +
          (-1) * 1 * S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x)) *
          S.η x w +
        (1 / 4 : ℝ) *
          (S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) +
            (-1) * S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) +
            1 * S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) +
            (-1) * 1 * S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x)) *
            S.η x v := by rfl

theorem component_seven (x : M) (u v w : TangentSpace I x) :
    S.component 7 x u v w =
      (1 / 4 : ℝ) *
        (S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) +
          1 * S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) +
          (-1) * S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) +
          1 * (-1) * S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x)) *
          S.η x w +
        (1 / 4 : ℝ) *
          (S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) +
            1 * S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) +
            (-1) * S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) +
            1 * (-1) * S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x)) *
            S.η x v := by rfl

theorem component_eight (x : M) (u v w : TangentSpace I x) :
    S.component 8 x u v w =
      (1 / 4 : ℝ) *
        (S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) +
          (-1) * S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) +
          (-1) * S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) +
          (-1) * (-1) * S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x)) *
          S.η x w +
        (1 / 4 : ℝ) *
          (S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) +
            (-1) * S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) +
            (-1) * S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) +
            (-1) * (-1) *
              S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x)) *
            S.η x v := by rfl

theorem component_nine (x : M) (u v w : TangentSpace I x) :
    S.component 9 x u v w =
      S.η x u * S.tensorF x (S.ξ x) (S.horizProj x v) (S.horizProj x w) := by rfl

theorem component_ten (x : M) (u v w : TangentSpace I x) :
    S.component 10 x u v w =
      S.η x u * (S.η x v * S.leeFormOmega x w + S.η x w * S.leeFormOmega x v) := by rfl

private theorem component_two_comm_right (x : M) (u v w : TangentSpace I x) :
    S.component 2 x u v w = S.component 2 x u w v := by
  rw [component_two, component_two,
    S.tensorF_comm_right x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w),
    S.tensorF_comm_right x (S.horizProj x v) (S.horizProj x w) (S.horizProj x u),
    S.tensorF_comm_right x (S.horizProj x w) (S.horizProj x u) (S.horizProj x v)]
  ring

/-- Every Manev–Staikova component `F^{k+1}` is symmetric in its last two tangent slots. -/
theorem component_comm_right (k : Fin 11) (x : M) (u v w : TangentSpace I x) :
    S.component k x u v w = S.component k x u w v := by
  fin_cases k
  · change S.component 0 x u v w = S.component 0 x u w v
    rw [component_zero, component_zero]; ring
  · change S.component 1 x u v w = S.component 1 x u w v
    rw [component_one, component_one, S.tensorF_comm_right, S.component_two_comm_right,
      component_zero, component_zero]; ring
  · exact S.component_two_comm_right x u v w
  · change S.component 3 x u v w = S.component 3 x u w v
    rw [component_three, component_three]; ring
  · change S.component 4 x u v w = S.component 4 x u w v
    rw [component_four, component_four]; ring
  · change S.component 5 x u v w = S.component 5 x u w v
    rw [component_five, component_five, component_three, component_three,
      component_four, component_four]; ring
  · change S.component 6 x u v w = S.component 6 x u w v
    rw [component_six, component_six]; ring
  · change S.component 7 x u v w = S.component 7 x u w v
    rw [component_seven, component_seven]; ring
  · change S.component 8 x u v w = S.component 8 x u w v
    rw [component_eight, component_eight]; ring
  · change S.component 9 x u v w = S.component 9 x u w v
    rw [component_nine, component_nine, S.tensorF_comm_right]
  · change S.component 10 x u v w = S.component 10 x u w v
    rw [component_ten, component_ten]; ring

/-- **Manev–Staikova 11-component decomposition**: `∑ k : Fin 11, F^{k+1}(u, v, w) = F(u, v, w)`
holds unconditionally on every almost paracontact almost paracomplex Riemannian manifold. -/
theorem sum_component_eq_tensorF (x : M) (u v w : TangentSpace I x) :
    ∑ k : Fin 11, S.component k x u v w = S.tensorF x u v w := by
  have hsum : ∑ k : Fin 11, S.component k x u v w =
      S.component 0 x u v w + S.component 1 x u v w + S.component 2 x u v w +
      S.component 3 x u v w + S.component 4 x u v w + S.component 5 x u v w +
      S.component 6 x u v w + S.component 7 x u v w + S.component 8 x u v w +
      S.component 9 x u v w + S.component 10 x u v w := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]
    change S.component 0 x u v w + (S.component 1 x u v w + (S.component 2 x u v w +
      (S.component 3 x u v w + (S.component 4 x u v w + (S.component 5 x u v w +
      (S.component 6 x u v w + (S.component 7 x u v w + (S.component 8 x u v w +
      (S.component 9 x u v w + S.component 10 x u v w))))))))) = _
    ring
  rw [hsum, component_one, component_five, component_six, component_seven,
    component_eight, component_nine, component_ten]
  have hωh (z : TangentSpace I x) : S.leeFormOmega x (S.horizProj x z) = S.leeFormOmega x z := by
    rw [S.horizProj_apply, map_sub, map_smul, S.leeFormOmega_ξ, smul_zero, sub_zero]
  conv_rhs =>
    rw [← S.horizProj_add_smul_ξ x u, ← S.horizProj_add_smul_ξ x v, ← S.horizProj_add_smul_ξ x w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    S.tensorF_ξ_ξ, mul_zero, add_zero]
  rw [S.tensorF_comm_right x (S.horizProj x u) (S.ξ x) (S.horizProj x w),
    S.tensorF_comm_right x (S.ξ x) (S.horizProj x v) (S.ξ x),
    ← S.leeFormOmega_apply x (S.horizProj x v), ← S.leeFormOmega_apply x (S.horizProj x w),
    hωh v, hωh w]
  ring

/-- The first nine Manev–Staikova components (`k ≤ 8`) vanish when the first argument is `ξ`. -/
theorem component_ξ_left {k : Fin 11} (hk : k ≤ 8) (x : M) (v w : TangentSpace I x) :
    S.component k x (S.ξ x) v w = 0 := by
  have h0 : S.component 0 x (S.ξ x) v w = 0 := by simp [component_zero]
  have h2 : S.component 2 x (S.ξ x) v w = 0 := by simp [component_two, S.horizProj_ξ]
  have h3 : S.component 3 x (S.ξ x) v w = 0 := by simp [component_three]
  have h4 : S.component 4 x (S.ξ x) v w = 0 := by simp [component_four]
  fin_cases k
  · exact h0
  · change S.component 1 x (S.ξ x) v w = 0; rw [component_one, h0, h2]; simp [S.horizProj_ξ]
  · exact h2
  · exact h3
  · exact h4
  · change S.component 5 x (S.ξ x) v w = 0; rw [component_five, h3, h4]; simp [S.horizProj_ξ]
  · change S.component 6 x (S.ξ x) v w = 0; rw [component_six]; simp [S.horizProj_ξ]
  · change S.component 7 x (S.ξ x) v w = 0; rw [component_seven]; simp [S.horizProj_ξ]
  · change S.component 8 x (S.ξ x) v w = 0; rw [component_eight]; simp [S.horizProj_ξ]
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)

/-- Components `F⁴, …, F⁹` (`3 ≤ k ≤ 8`) vanish when the last two arguments are horizontal. -/
theorem component_horiz_right {k : Fin 11} (hk₁ : 3 ≤ k) (hk₂ : k ≤ 8) (x : M)
    (u v w : TangentSpace I x) :
    S.component k x u (S.horizProj x v) (S.horizProj x w) = 0 := by
  have h3 : S.component 3 x u (S.horizProj x v) (S.horizProj x w) = 0 := by simp [component_three]
  have h4 : S.component 4 x u (S.horizProj x v) (S.horizProj x w) = 0 := by simp [component_four]
  fin_cases k
  · exact absurd hk₁ (by decide)
  · exact absurd hk₁ (by decide)
  · exact absurd hk₁ (by decide)
  · exact h3
  · exact h4
  · change S.component 5 x u (S.horizProj x v) (S.horizProj x w) = 0
    rw [component_five, h3, h4]; simp
  · change S.component 6 x u (S.horizProj x v) (S.horizProj x w) = 0; simp [component_six]
  · change S.component 7 x u (S.horizProj x v) (S.horizProj x w) = 0; simp [component_seven]
  · change S.component 8 x u (S.horizProj x v) (S.horizProj x w) = 0; simp [component_eight]
  · exact absurd hk₂ (by decide)
  · exact absurd hk₂ (by decide)

/-- Components `F¹⁰, F¹¹` (`9 ≤ k`) vanish when the first argument is horizontal. -/
theorem component_horiz_left {k : Fin 11} (hk : 9 ≤ k) (x : M) (u v w : TangentSpace I x) :
    S.component k x (S.horizProj x u) v w = 0 := by
  fin_cases k
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · change S.component 9 x (S.horizProj x u) v w = 0; simp [component_nine]
  · change S.component 10 x (S.horizProj x u) v w = 0; simp [component_ten]

/-- Components `F⁴, …, F¹¹` (`3 ≤ k`) vanish on triples of horizontal tangent vectors. -/
theorem component_horiz {k : Fin 11} (hk : 3 ≤ k) (x : M) (u v w : TangentSpace I x) :
    S.component k x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) = 0 := by
  by_cases h8 : k ≤ 8
  · exact S.component_horiz_right hk h8 x (S.horizProj x u) v w
  · have h9 : 9 ≤ k := by
      have hlt : 8 < k.val := by rw [Fin.le_iff_val_le_val] at h8; exact Nat.lt_of_not_ge h8
      rw [Fin.le_iff_val_le_val]; exact hlt
    exact S.component_horiz_left h9 x u (S.horizProj x v) (S.horizProj x w)

/-- If `F = 0` at `x`, then all 11 Manev–Staikova components vanish at `x`. -/
theorem component_eq_zero_of_tensorF_eq_zero (x : M)
    (hF : ∀ a b c : TangentSpace I x, S.tensorF x a b c = 0)
    (k : Fin 11) (u v w : TangentSpace I x) : S.component k x u v w = 0 := by
  have hθ (z : TangentSpace I x) : S.leeFormTheta x z = 0 := by
    rw [S.leeFormTheta_def]
    have hz : LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp)) (S.horizProj x) (S.horizProj x) = 0 := by ext a b; exact hF _ _ z
    rw [hz, LinearMap.BilinForm.metricTrace_zero]
  have hθs (z : TangentSpace I x) : S.leeFormThetaStar x z = 0 := by
    rw [S.leeFormThetaStar_def]
    have hz : LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp)) (S.horizProj x) (S.φ x) = 0 := by ext a b; exact hF _ _ z
    rw [hz, LinearMap.BilinForm.metricTrace_zero]
  have hω (z : TangentSpace I x) : S.leeFormOmega x z = 0 := by
    rw [S.leeFormOmega_apply]; exact hF _ _ z
  have h0 : S.component 0 x u v w = 0 := by simp [component_zero, hθ]
  have h2 : S.component 2 x u v w = 0 := by simp [component_two, hF]
  have h3 : S.component 3 x u v w = 0 := by simp [component_three, hθ]
  have h4 : S.component 4 x u v w = 0 := by simp [component_four, hθs]
  fin_cases k
  · exact h0
  · change S.component 1 x u v w = 0; simp [component_one, hF, h0, h2]
  · exact h2
  · exact h3
  · exact h4
  · change S.component 5 x u v w = 0; simp [component_five, hF, h3, h4]
  · change S.component 6 x u v w = 0; simp [component_six, hF]
  · change S.component 7 x u v w = 0; simp [component_seven, hF]
  · change S.component 8 x u v w = 0; simp [component_eight, hF]
  · change S.component 9 x u v w = 0; simp [component_nine, hF]
  · change S.component 10 x u v w = 0; simp [component_ten, hω]

/-! ### 2. Manev–Staikova Class Predicates -/

/-- Membership of `S` in the direct-sum Manev–Staikova class `⨁_{k ∈ J} 𝓕_{k+1}`: every component
`F^{k+1}` with `k ∉ J` vanishes identically. -/
def IsInClassSet (J : Finset (Fin 11)) : Prop :=
  ∀ (k : Fin 11), k ∉ J → ∀ (x : M) (u v w : TangentSpace I x), S.component k x u v w = 0

/-- Membership of `S` in the `k`-th basic Manev–Staikova class `𝓕_{k+1}` (`IsInClassSet {k}`). -/
def IsBasicClass (k : Fin 11) : Prop := S.IsInClassSet {k}

theorem isInClassSet_def (J : Finset (Fin 11)) :
    S.IsInClassSet J ↔
      ∀ (k : Fin 11), k ∉ J → ∀ (x : M) (u v w : TangentSpace I x), S.component k x u v w = 0 :=
  Iff.rfl

@[simp, grind =] theorem isInClassSet_iff (J : Finset (Fin 11)) :
    S.IsInClassSet J ↔
      ∀ (k : Fin 11), k ∉ J → ∀ (x : M) (u v w : TangentSpace I x), S.component k x u v w = 0 :=
  Iff.rfl

theorem isBasicClass_def (k : Fin 11) : S.IsBasicClass k ↔ S.IsInClassSet {k} := Iff.rfl

@[simp, grind =] theorem isBasicClass_iff (k : Fin 11) :
    S.IsBasicClass k ↔
      ∀ (j : Fin 11), j ≠ k → ∀ (x : M) (u v w : TangentSpace I x), S.component j x u v w = 0 :=
  by simp [isBasicClass_def]

theorem IsInClassSet.mono {S : AlmostParacontactRiemannianStructure I M} {J₁ J₂ : Finset (Fin 11)}
    (hsub : J₁ ⊆ J₂) (h : S.IsInClassSet J₁) : S.IsInClassSet J₂ :=
  fun k hk x u v w ↦ h k (fun h1 ↦ hk (hsub h1)) x u v w

theorem IsInClassSet.inter {S : AlmostParacontactRiemannianStructure I M} {J₁ J₂ : Finset (Fin 11)}
    (h₁ : S.IsInClassSet J₁) (h₂ : S.IsInClassSet J₂) : S.IsInClassSet (J₁ ∩ J₂) := by
  intro k hk x u v w
  rw [Finset.mem_inter, not_and_or] at hk
  rcases hk with h1 | h2
  · exact h₁ k h1 x u v w
  · exact h₂ k h2 x u v w

/-- If `S ∈ ⨁_{k ∈ J} 𝓕_{k+1}`, then `F` equals the sum of its components indexed by `J`. -/
theorem IsInClassSet.tensorF_eq_sum {S : AlmostParacontactRiemannianStructure I M}
    {J : Finset (Fin 11)} (h : S.IsInClassSet J) (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = ∑ k ∈ J, S.component k x u v w := by
  rw [← S.sum_component_eq_tensorF, ← Finset.sum_subset (Finset.subset_univ J)]
  intro k _ hk; exact h k hk x u v w

/-- If `S ∈ 𝓕_{k+1}`, then `F` coincides identically with its `k`-th component. -/
theorem IsBasicClass.tensorF_eq {S : AlmostParacontactRiemannianStructure I M} {k : Fin 11}
    (h : S.IsBasicClass k) (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.component k x u v w := by
  simpa using IsInClassSet.tensorF_eq_sum h x u v w

theorem isInClassSet_univ : S.IsInClassSet Finset.univ :=
  fun _ hk ↦ (hk (Finset.mem_univ _)).elim

/-- Class `𝓕₀ = IsInClassSet ∅` is equivalent to `F = 0` everywhere. -/
theorem isInClassSet_empty_iff_tensorF_eq_zero :
    S.IsInClassSet ∅ ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0 :=
  ⟨fun h x u v w ↦ by simpa using h.tensorF_eq_sum x u v w,
   fun h k _ x u v w ↦ S.component_eq_zero_of_tensorF_eq_zero x (h x) k u v w⟩

/-! ### 3. Three-Dimensional Specialization (Manev–Tavkova eq. (2.4)) -/

section DimThree
variable {x : M} {b : Module.Basis (Fin 3) ℝ (TangentSpace I x)}

private lemma halfDim_eq_one_of_basis3 (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) :
    S.halfDim = 1 := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  change Module.finrank ℝ E = 3 at hdim
  rw [S.halfDim_def, hdim]

private lemma coord_expand (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u : TangentSpace I x) :
    S.η x u = b.repr u 0 ∧
    S.horizProj x u = b.repr u 1 • b 1 + b.repr u 2 • b 2 ∧
    S.φ x u = b.repr u 1 • b 2 + b.repr u 2 • b 1 := by
  rcases (TauCeti.ParacontactStructure.isPhiBasis3_iff _ _ _).mp hb with
    ⟨hφ0, hφ1, hφ2, hξ, hη0, hη1, hη2, _⟩
  have hη : S.η x u = b.repr u 0 := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, S.η_def, hη0, hη1, hη2]
    ring
  have hH : S.horizProj x u = b.repr u 1 • b 1 + b.repr u 2 • b 2 := by
    have hu := (b.sum_repr u).symm
    rw [Fin.sum_univ_three] at hu
    rw [S.horizProj_apply, hη, S.ξ_def, hξ]
    exact sub_eq_of_eq_add' (hu.trans (add_assoc _ _ _))
  have hφ : S.φ x u = b.repr u 1 • b 2 + b.repr u 2 • b 1 := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [Fin.sum_univ_three, map_add, map_smul, S.φ_def, hφ0, hφ1, hφ2, smul_zero, zero_add]
  exact ⟨hη, hH, hφ⟩

private lemma metric_φ_expand (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v : TangentSpace I x) :
    S.metric x (S.φ x u) (S.φ x v) = b.repr u 1 * b.repr v 1 + b.repr u 2 * b.repr v 2 ∧
    S.metric x u (S.φ x v) = b.repr u 1 * b.repr v 2 + b.repr u 2 * b.repr v 1 := by
  have ⟨_, _, hφu⟩ := S.coord_expand hb u
  have ⟨_, _, hφv⟩ := S.coord_expand hb v
  have hg (i j : Fin 3) : S.metric x (b i) (b j) = if i = j then 1 else 0 :=
    ((TauCeti.ParacontactStructure.isPhiBasis3_iff _ _ _).mp hb).2.2.2.2.2.2.2 i j
  have h1 : S.metric x (S.φ x u) (S.φ x v) =
      b.repr u 1 * b.repr v 1 + b.repr u 2 * b.repr v 2 := by
    rw [hφu, hφv]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg]
    norm_num; ring
  have h2 : S.metric x u (S.φ x v) = b.repr u 1 * b.repr v 2 + b.repr u 2 * b.repr v 1 := by
    rw [hφv]; conv_lhs => rw [← b.sum_repr u]
    simp only [Fin.sum_univ_three, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg]
    norm_num; ring
  exact ⟨h1, h2⟩

private lemma tensorF_horiz_expand
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) :
    S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) =
      b.repr u 1 * (b.repr v 1 * b.repr w 1 - b.repr v 2 * b.repr w 2) *
        S.tensorF x (b 1) (b 1) (b 1) +
      b.repr u 2 * (b.repr v 2 * b.repr w 2 - b.repr v 1 * b.repr w 1) *
        S.tensorF x (b 2) (b 2) (b 2) := by
  rcases (TauCeti.ParacontactStructure.isPhiBasis3_iff _ _ _).mp hb with
    ⟨_, hφ1, hφ2, _, _, hη1, hη2, _⟩
  have ⟨_, hHu, _⟩ := S.coord_expand hb u
  have ⟨_, hHv, _⟩ := S.coord_expand hb v
  have ⟨_, hHw, _⟩ := S.coord_expand hb w
  have hlee := S.leeForms_of_isPhiBasis3 hb
  have h122 : S.tensorF x (b 1) (b 2) (b 2) = -S.tensorF x (b 1) (b 1) (b 1) := by
    linarith [hlee.2.2.1]
  have h211 : S.tensorF x (b 2) (b 1) (b 1) = -S.tensorF x (b 2) (b 2) (b 2) := by
    linarith [hlee.2.2.2.2.2.1]
  have h112 : S.tensorF x (b 1) (b 1) (b 2) = 0 := by
    have h := S.tensorF_eq_neg_φ_φ x (b 1) (b 1) (b 2)
    rw [S.φ_def, S.η_def, hφ1, hφ2, hη1, hη2, S.tensorF_comm_right x (b 1) (b 2) (b 1)] at h
    linarith
  have h121 : S.tensorF x (b 1) (b 2) (b 1) = 0 := by rw [S.tensorF_comm_right, h112]
  have h221 : S.tensorF x (b 2) (b 2) (b 1) = 0 := by
    have h := S.tensorF_eq_neg_φ_φ x (b 2) (b 2) (b 1)
    rw [S.φ_def, S.η_def, hφ1, hφ2, hη1, hη2, S.tensorF_comm_right x (b 2) (b 1) (b 2)] at h
    linarith
  have h212 : S.tensorF x (b 2) (b 1) (b 2) = 0 := by rw [S.tensorF_comm_right, h221]
  rw [hHu, hHv, hHw]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h112, h121, h212, h221, h122, h211]
  ring

private lemma tensorF_horiz_ξ_expand
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v : TangentSpace I x) :
    S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) =
      b.repr u 1 * b.repr v 1 * S.tensorF x (b 1) (b 1) (b 0) +
      b.repr u 1 * b.repr v 2 * S.tensorF x (b 1) (b 2) (b 0) +
      b.repr u 2 * b.repr v 1 * S.tensorF x (b 2) (b 1) (b 0) +
      b.repr u 2 * b.repr v 2 * S.tensorF x (b 2) (b 2) (b 0) := by
  have hξ := ((TauCeti.ParacontactStructure.isPhiBasis3_iff _ _ _).mp hb).2.2.2.1
  have ⟨_, hHu, _⟩ := S.coord_expand hb u
  have ⟨_, hHv, _⟩ := S.coord_expand hb v
  rw [hHu, hHv, S.ξ_def, hξ]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **3D coordinate formula for `F¹`** (Manev–Tavkova eq. (2.4)):
`F¹(u, v, w) = (u₁ (v₁ w₁ - v₂ w₂)) F₁₁₁ + (u₂ (v₂ w₂ - v₁ w₁)) F₂₂₂`. -/
theorem component_zero_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) :
    S.component 0 x u v w =
      b.repr u 1 * (b.repr v 1 * b.repr w 1 - b.repr v 2 * b.repr w 2) *
        S.tensorF x (b 1) (b 1) (b 1) +
      b.repr u 2 * (b.repr v 2 * b.repr w 2 - b.repr v 1 * b.repr w 1) *
        S.tensorF x (b 2) (b 2) (b 2) := by
  have hn := S.halfDim_eq_one_of_basis3 b
  have hlee := S.leeForms_of_isPhiBasis3 hb
  have ⟨hθ1, hθ2⟩ : S.leeFormTheta x (b 1) = S.tensorF x (b 1) (b 1) (b 1) ∧
      S.leeFormTheta x (b 2) = S.tensorF x (b 2) (b 2) (b 2) :=
    ⟨hlee.2.1, hlee.2.2.2.2.1⟩
  have hθφφ (z : TangentSpace I x) :
      S.leeFormTheta x (S.φ x (S.φ x z)) =
        b.repr z 1 * S.tensorF x (b 1) (b 1) (b 1) +
          b.repr z 2 * S.tensorF x (b 2) (b 2) (b 2) := by
    rw [← S.horizProj_eq_φ_φ, (S.coord_expand hb z).2.1]
    simp only [map_add, map_smul, smul_eq_mul, hθ1, hθ2]
  have hθφ (z : TangentSpace I x) :
      S.leeFormTheta x (S.φ x z) =
        b.repr z 1 * S.tensorF x (b 2) (b 2) (b 2) +
          b.repr z 2 * S.tensorF x (b 1) (b 1) (b 1) := by
    rw [(S.coord_expand hb z).2.2]
    simp only [map_add, map_smul, smul_eq_mul, hθ1, hθ2]
  rw [S.component_zero, hn, (S.metric_φ_expand hb u v).1, (S.metric_φ_expand hb u w).1,
    (S.metric_φ_expand hb u v).2, (S.metric_φ_expand hb u w).2, hθφφ v, hθφφ w, hθφ v, hθφ w]
  norm_num; ring

/-- **3D vanishing of `F³`**: in dimension 3, `F³ = 0` identically. -/
theorem component_two_eq_zero_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) : S.component 2 x u v w = 0 := by
  have hφ_repr (z : TangentSpace I x) :
      b.repr (S.φ x z) 1 = b.repr z 2 ∧ b.repr (S.φ x z) 2 = b.repr z 1 := by
    rw [(S.coord_expand hb z).2.2, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    simp
  rw [S.component_two,
    S.tensorF_horiz_expand hb u v w, S.tensorF_horiz_expand hb v w u,
    S.tensorF_horiz_expand hb w u v, S.tensorF_horiz_expand hb (S.φ x v) (S.φ x w) u,
    S.tensorF_horiz_expand hb (S.φ x w) (S.φ x v) u,
    (hφ_repr v).1, (hφ_repr v).2, (hφ_repr w).1, (hφ_repr w).2]
  ring

/-- **3D vanishing of `F²`**: in dimension 3, `F² = 0` identically. -/
theorem component_one_eq_zero_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) : S.component 1 x u v w = 0 := by
  rw [S.component_one, S.tensorF_horiz_expand hb u v w, S.component_zero_of_isPhiBasis3 hb u v w,
    S.component_two_eq_zero_of_isPhiBasis3 hb u v w]
  ring

/-- **3D coordinate formula for `F⁴`** (Manev–Tavkova eq. (2.4)):
`F⁴(u, v, w) = ((F₁₁₀ + F₂₂₀) / 2) ((u₁ v₁ + u₂ v₂) w₀ + (u₁ w₁ + u₂ w₂) v₀)`. -/
theorem component_three_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) :
    S.component 3 x u v w =
      ((S.tensorF x (b 1) (b 1) (b 0) + S.tensorF x (b 2) (b 2) (b 0)) / 2) *
        ((b.repr u 1 * b.repr v 1 + b.repr u 2 * b.repr v 2) * b.repr w 0 +
          (b.repr u 1 * b.repr w 1 + b.repr u 2 * b.repr w 2) * b.repr v 0) := by
  have hn := S.halfDim_eq_one_of_basis3 b
  have hξ := ((TauCeti.ParacontactStructure.isPhiBasis3_iff _ _ _).mp hb).2.2.2.1
  have hθ0 : S.leeFormTheta x (S.ξ x) =
      S.tensorF x (b 1) (b 1) (b 0) + S.tensorF x (b 2) (b 2) (b 0) := by
    rw [S.ξ_def, hξ]; exact (S.leeForms_of_isPhiBasis3 hb).1
  rw [S.component_three, hn, hθ0, (S.metric_φ_expand hb u v).1, (S.metric_φ_expand hb u w).1,
    (S.coord_expand hb v).1, (S.coord_expand hb w).1]
  norm_num

/-- **3D coordinate formula for `F⁵`** (Manev–Tavkova eq. (2.4)):
`F⁵(u, v, w) = ((F₁₂₀ + F₂₁₀) / 2) ((u₁ v₂ + u₂ v₁) w₀ + (u₁ w₂ + u₂ w₁) v₀)`. -/
theorem component_four_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) :
    S.component 4 x u v w =
      ((S.tensorF x (b 1) (b 2) (b 0) + S.tensorF x (b 2) (b 1) (b 0)) / 2) *
        ((b.repr u 1 * b.repr v 2 + b.repr u 2 * b.repr v 1) * b.repr w 0 +
          (b.repr u 1 * b.repr w 2 + b.repr u 2 * b.repr w 1) * b.repr v 0) := by
  have hn := S.halfDim_eq_one_of_basis3 b
  have hξ := ((TauCeti.ParacontactStructure.isPhiBasis3_iff _ _ _).mp hb).2.2.2.1
  have hθs0 : S.leeFormThetaStar x (S.ξ x) =
      S.tensorF x (b 1) (b 2) (b 0) + S.tensorF x (b 2) (b 1) (b 0) := by
    rw [S.ξ_def, hξ]; exact (S.leeForms_of_isPhiBasis3 hb).2.2.2.2.2.2.2.1
  rw [S.component_four, hn, hθs0, (S.metric_φ_expand hb u v).2, (S.metric_φ_expand hb u w).2,
    (S.coord_expand hb v).1, (S.coord_expand hb w).1]
  norm_num

private lemma compB_expand (σ₁ σ₂ : ℝ)
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v : TangentSpace I x) :
    S.compB σ₁ σ₂ x u v =
      (1 / 4 : ℝ) *
        ((b.repr u 1 * b.repr v 1 * S.tensorF x (b 1) (b 1) (b 0) +
          b.repr u 1 * b.repr v 2 * S.tensorF x (b 1) (b 2) (b 0) +
          b.repr u 2 * b.repr v 1 * S.tensorF x (b 2) (b 1) (b 0) +
          b.repr u 2 * b.repr v 2 * S.tensorF x (b 2) (b 2) (b 0)) +
        σ₁ * (b.repr v 1 * b.repr u 1 * S.tensorF x (b 1) (b 1) (b 0) +
          b.repr v 1 * b.repr u 2 * S.tensorF x (b 1) (b 2) (b 0) +
          b.repr v 2 * b.repr u 1 * S.tensorF x (b 2) (b 1) (b 0) +
          b.repr v 2 * b.repr u 2 * S.tensorF x (b 2) (b 2) (b 0)) +
        σ₂ * (b.repr u 2 * b.repr v 2 * S.tensorF x (b 1) (b 1) (b 0) +
          b.repr u 2 * b.repr v 1 * S.tensorF x (b 1) (b 2) (b 0) +
          b.repr u 1 * b.repr v 2 * S.tensorF x (b 2) (b 1) (b 0) +
          b.repr u 1 * b.repr v 1 * S.tensorF x (b 2) (b 2) (b 0)) +
        σ₁ * σ₂ * (b.repr v 2 * b.repr u 2 * S.tensorF x (b 1) (b 1) (b 0) +
          b.repr v 2 * b.repr u 1 * S.tensorF x (b 1) (b 2) (b 0) +
          b.repr v 1 * b.repr u 2 * S.tensorF x (b 2) (b 1) (b 0) +
          b.repr v 1 * b.repr u 1 * S.tensorF x (b 2) (b 2) (b 0))) := by
  have hφ_repr (z : TangentSpace I x) :
      b.repr (S.φ x z) 1 = b.repr z 2 ∧ b.repr (S.φ x z) 2 = b.repr z 1 := by
    rw [(S.coord_expand hb z).2.2, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    simp
  dsimp only [compB]
  rw [S.tensorF_horiz_ξ_expand hb u v, S.tensorF_horiz_ξ_expand hb v u,
    S.tensorF_horiz_ξ_expand hb (S.φ x u) (S.φ x v),
    S.tensorF_horiz_ξ_expand hb (S.φ x v) (S.φ x u),
    (hφ_repr u).1, (hφ_repr u).2, (hφ_repr v).1, (hφ_repr v).2]

/-- **3D vanishing of `F⁶`**: in dimension 3, `F⁶ = 0` identically. -/
theorem component_five_eq_zero_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) : S.component 5 x u v w = 0 := by
  change S.compB 1 1 x u v * S.η x w + S.compB 1 1 x u w * S.η x v -
      S.component 3 x u v w - S.component 4 x u v w = 0
  rw [S.compB_expand 1 1 hb u v, S.compB_expand 1 1 hb u w,
    S.component_three_of_isPhiBasis3 hb u v w, S.component_four_of_isPhiBasis3 hb u v w,
    (S.coord_expand hb v).1, (S.coord_expand hb w).1]
  ring

/-- **3D vanishing of `F⁷`**: in dimension 3, `F⁷ = 0` identically. -/
theorem component_six_eq_zero_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) : S.component 6 x u v w = 0 := by
  change S.compB (-1) 1 x u v * S.η x w + S.compB (-1) 1 x u w * S.η x v = 0
  rw [S.compB_expand (-1) 1 hb u v, S.compB_expand (-1) 1 hb u w]
  ring

/-- **3D coordinate formula for `F⁸`** (Manev–Tavkova eq. (2.4)):
`F⁸(u, v, w) = ((F₁₁₀ - F₂₂₀) / 2) ((u₁ v₁ - u₂ v₂) w₀ + (u₁ w₁ - u₂ w₂) v₀)`. -/
theorem component_seven_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) :
    S.component 7 x u v w =
      ((S.tensorF x (b 1) (b 1) (b 0) - S.tensorF x (b 2) (b 2) (b 0)) / 2) *
        ((b.repr u 1 * b.repr v 1 - b.repr u 2 * b.repr v 2) * b.repr w 0 +
          (b.repr u 1 * b.repr w 1 - b.repr u 2 * b.repr w 2) * b.repr v 0) := by
  change S.compB 1 (-1) x u v * S.η x w + S.compB 1 (-1) x u w * S.η x v = _
  rw [S.compB_expand 1 (-1) hb u v, S.compB_expand 1 (-1) hb u w,
    (S.coord_expand hb v).1, (S.coord_expand hb w).1]
  ring

/-- **3D coordinate formula for `F⁹`** (Manev–Tavkova eq. (2.4)):
`F⁹(u, v, w) = ((F₁₂₀ - F₂₁₀) / 2) ((u₁ v₂ - u₂ v₁) w₀ + (u₁ w₂ - u₂ w₁) v₀)`. -/
theorem component_eight_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) :
    S.component 8 x u v w =
      ((S.tensorF x (b 1) (b 2) (b 0) - S.tensorF x (b 2) (b 1) (b 0)) / 2) *
        ((b.repr u 1 * b.repr v 2 - b.repr u 2 * b.repr v 1) * b.repr w 0 +
          (b.repr u 1 * b.repr w 2 - b.repr u 2 * b.repr w 1) * b.repr v 0) := by
  change S.compB (-1) (-1) x u v * S.η x w + S.compB (-1) (-1) x u w * S.η x v = _
  rw [S.compB_expand (-1) (-1) hb u v, S.compB_expand (-1) (-1) hb u w,
    (S.coord_expand hb v).1, (S.coord_expand hb w).1]
  ring

/-- **3D coordinate formula for `F¹⁰`** (Manev–Tavkova eq. (2.4)):
`F¹⁰(u, v, w) = u₀ (v₁ w₁ - v₂ w₂) F₀₁₁`. -/
theorem component_nine_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) :
    S.component 9 x u v w =
      b.repr u 0 * (b.repr v 1 * b.repr w 1 - b.repr v 2 * b.repr w 2) *
        S.tensorF x (b 0) (b 1) (b 1) := by
  rcases (TauCeti.ParacontactStructure.isPhiBasis3_iff _ _ _).mp hb with
    ⟨_, hφ1, hφ2, hξ, _, hη1, hη2, _⟩
  have h022 : S.tensorF x (b 0) (b 2) (b 2) = -S.tensorF x (b 0) (b 1) (b 1) := by
    have h := S.tensorF_eq_neg_φ_φ x (b 0) (b 1) (b 1)
    rw [S.φ_def, S.η_def, hφ1, hη1] at h; linarith
  have h012 : S.tensorF x (b 0) (b 1) (b 2) = 0 := by
    have h := S.tensorF_eq_neg_φ_φ x (b 0) (b 1) (b 2)
    rw [S.φ_def, S.η_def, hφ1, hφ2, hη1, hη2, S.tensorF_comm_right x (b 0) (b 2) (b 1)] at h
    linarith
  have h021 : S.tensorF x (b 0) (b 2) (b 1) = 0 := by rw [S.tensorF_comm_right, h012]
  rw [S.component_nine, (S.coord_expand hb u).1, S.ξ_def, hξ,
    (S.coord_expand hb v).2.1, (S.coord_expand hb w).2.1]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h012, h021, h022]
  ring

/-- **3D coordinate formula for `F¹¹`** (Manev–Tavkova eq. (2.4)):
`F¹¹(u, v, w) = u₀ ((v₀ w₁ + w₀ v₁) F₀₀₁ + (v₀ w₂ + w₀ v₂) F₀₀₂)`. -/
theorem component_ten_of_isPhiBasis3
    (hb : (S.toParacontact x).IsPhiBasis3 (S.metric x).toBilinForm b)
    (u v w : TangentSpace I x) :
    S.component 10 x u v w =
      b.repr u 0 * ((b.repr v 0 * b.repr w 1 + b.repr w 0 * b.repr v 1) *
          S.tensorF x (b 0) (b 0) (b 1) +
        (b.repr v 0 * b.repr w 2 + b.repr w 0 * b.repr v 2) *
          S.tensorF x (b 0) (b 0) (b 2)) := by
  have hlee := S.leeForms_of_isPhiBasis3 hb
  have hω_expand (z : TangentSpace I x) :
      S.leeFormOmega x z =
        b.repr z 1 * S.tensorF x (b 0) (b 0) (b 1) +
          b.repr z 2 * S.tensorF x (b 0) (b 0) (b 2) := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, hlee.2.2.2.2.2.2.2.2.1,
      hlee.2.2.2.2.2.2.2.2.2.1, hlee.2.2.2.2.2.2.2.2.2.2]
    ring
  rw [S.component_ten, (S.coord_expand hb u).1, (S.coord_expand hb v).1, (S.coord_expand hb w).1,
    hω_expand v, hω_expand w]
  ring

/-- Every 3D almost paracontact almost paracomplex Riemannian manifold (admitting a `φ`-basis at
each point) belongs to `𝓕₁ ⊕ 𝓕₄ ⊕ 𝓕₅ ⊕ 𝓕₈ ⊕ 𝓕₉ ⊕ 𝓕₁₀ ⊕ 𝓕₁₁`. -/
theorem isInClassSet_3d_of_isPhiBasis3
    (hb : ∀ y : M, ∃ c : Module.Basis (Fin 3) ℝ (TangentSpace I y),
      (S.toParacontact y).IsPhiBasis3 (S.metric y).toBilinForm c) :
    S.IsInClassSet {0, 3, 4, 7, 8, 9, 10} := by
  intro k hk y u v w
  obtain ⟨c, hc⟩ := hb y
  fin_cases k
  · exact absurd (by decide : (0 : Fin 11) ∈ ({0, 3, 4, 7, 8, 9, 10} : Finset (Fin 11))) hk
  · exact S.component_one_eq_zero_of_isPhiBasis3 hc u v w
  · exact S.component_two_eq_zero_of_isPhiBasis3 hc u v w
  · exact absurd (by decide : (3 : Fin 11) ∈ ({0, 3, 4, 7, 8, 9, 10} : Finset (Fin 11))) hk
  · exact absurd (by decide : (4 : Fin 11) ∈ ({0, 3, 4, 7, 8, 9, 10} : Finset (Fin 11))) hk
  · exact S.component_five_eq_zero_of_isPhiBasis3 hc u v w
  · exact S.component_six_eq_zero_of_isPhiBasis3 hc u v w
  · exact absurd (by decide : (7 : Fin 11) ∈ ({0, 3, 4, 7, 8, 9, 10} : Finset (Fin 11))) hk
  · exact absurd (by decide : (8 : Fin 11) ∈ ({0, 3, 4, 7, 8, 9, 10} : Finset (Fin 11))) hk
  · exact absurd (by decide : (9 : Fin 11) ∈ ({0, 3, 4, 7, 8, 9, 10} : Finset (Fin 11))) hk
  · exact absurd (by decide : (10 : Fin 11) ∈ ({0, 3, 4, 7, 8, 9, 10} : Finset (Fin 11))) hk

end DimThree

end Components

end AlmostParacontactRiemannianStructure

/-- The flat witness `flatAlmostParacontactRiemannianR3` lies in class `𝓕₀ = IsInClassSet ∅`. -/
theorem flatAlmostParacontactRiemannianR3_isInClassSet_empty :
    flatAlmostParacontactRiemannianR3.IsInClassSet ∅ :=
  flatAlmostParacontactRiemannianR3.isInClassSet_empty_iff_tensorF_eq_zero.mpr
    flatAlmostParacontactRiemannianR3_tensorF_eq_zero

end Manifold
