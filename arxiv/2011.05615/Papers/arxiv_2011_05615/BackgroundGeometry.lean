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

public import PaperLib.Geometry.PseudoRiemannian.ConformalRescale
public import PaperLib.Geometry.PseudoRiemannian.EinsteinTensor
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# General 4D Curved Lorentzian Hybrid Metric-Palatini Framework

This module formalizes `Eqs. (1)`–`(6)` of Section 2 (`sec2`, `main.tex:169-240`) of *New
cosmological solutions in hybrid metric-Palatini gravity from dynamical symmetries*
(`arXiv:2011.05615v2`) on arbitrary smooth four-dimensional curved pseudo-Riemannian and
Lorentzian manifolds `(M, g)` with matter action `S_m` and energy-momentum tensor `T`, under
standard Lean axioms.

## Main contents

1. **Conformal Palatini metric and Ricci / scalar curvature identities (`Eq. (3)`, `s.03`,
   `main.tex:196-202`, and inline scalar trace `main.tex:229-232`)**:
   - `palatiniConformalMetric`: conformal metric `h = φ g` for `φ > 0` smooth, preserving
     4D Lorentzian signature `(3, 1)` (`isLorentzianMetric_palatiniConformalMetric`).
   - `palatiniConformalMetric_ricciTensor`: exact 4D conformal Ricci identity (with `φ = f'(R)`
     in place of `f(R)`) on arbitrary smooth 4D manifolds.
   - `palatiniConformalMetric_scalarCurvature`, `metricTrace_palatiniConformalMetric_ricci`, and
     `palatiniConformalMetric_ricci_gTrace`: exact 4D scalar curvature and `g`-trace
     `g^{μν} R_{μν}(h)` identities.
2. **Action functionals, field equations, and scalar-tensor equivalence (`Eqs. (1)`–`(2)`,
   `s.01`–`s.02`, and `(4)`–`(6)`, `s.04`, `s.05`, `s.07`, `main.tex:181-240`)**:
   - `hybridMetricPalatiniDensity` and `hybridMetricPalatiniAction` (`Eq. (1)`, `s.01`,
     `main.tex:181-183`).
   - `hybridMetricPalatiniFieldLHS`, `SatisfiesHybridMetricPalatiniFieldEq`, and
     `hybridMetricPalatiniFieldLHS_eq_scalarTensor` (`Eq. (2)`, `s.02`, `main.tex:188-191`).
   - `hybridLagrangeMultiplierDensity` / `hybridLagrangeMultiplierAction` (`Eq. (4)`, `s.04`,
     `main.tex:215-218`), variation wrt `R_hat` (`Eq. (5)`, `s.05`, `main.tex:225-228`), and
     scalar-tensor equivalence `hybridScalarTensorDensity` / `hybridScalarTensorAction`
     (`Eq. (6)`, `s.07`, `main.tex:237-240`) up to the divergence `-3 □_g φ`
     (`integral_divVec_eq_zero`).
3. **Curved 4D Lorentzian non-vacuity witness**:
   - `witness_curved4D_lorentzian_conformal_and_action`: non-scalar-flat 4D Lorentzian spacetime
     with nonzero matter `S_m`, nonzero stress-energy `T`, and compactly supported scalar variation.
-/

public section

namespace Papers.arxiv_2011_05615

open Bundle CovariantDerivative FiberBundle Manifold MeasureTheory TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Conformal Palatini Metric `h = φ g` on General 4D Manifolds -/

section GeneralManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contMDiff_sqrt_pos {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_pos : ∀ x, 0 < φ x) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.sqrt (φ x)) :=
  fun x ↦ ((Real.contDiffAt_sqrt (hφ_pos x).ne').contMDiffAt).comp x (hφ x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_comp_hasDerivAt_bg {F : ℝ → ℝ} {f' : ℝ} {ψ : M → ℝ} {x : M}
    (hF : HasDerivAt F f' (ψ x)) (hψ : MDiffAt ψ x) (v : TangentSpace I x) :
    mvfderiv I (F ∘ ψ) x v = f' * mvfderiv I ψ x v := by
  rw [TauCeti.mvfderiv_scalar_comp hψ hF.differentiableAt, hF.deriv, smul_apply, smul_eq_mul]

private theorem lorentzGrad_comp_hasDerivAt_bg
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {F : ℝ → ℝ} {f' : ℝ} {ψ : M → ℝ} {x : M} (hF : HasDerivAt F f' (ψ x)) (hψ : MDiffAt ψ x) :
    TauCeti.Manifold.lorentzGrad g (F ∘ ψ) x = f' • TauCeti.Manifold.lorentzGrad g ψ x := by
  refine ((eq_lorentzGrad_iff g (F ∘ ψ) x _).2 fun v ↦ ?_).symm
  rw [map_smul, smul_apply, smul_eq_mul, apply_lorentzGrad_apply,
    mvfderiv_comp_hasDerivAt_bg hF hψ v]

private theorem hessian_and_dalembertian_sqrt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) (x : M) :
    (∀ u v : TangentSpace I x,
      g.hessian (fun y ↦ Real.sqrt (φ y)) x u v =
        (1 / (2 * Real.sqrt (φ x))) * g.hessian φ x u v -
          (1 / (4 * φ x * Real.sqrt (φ x))) * mvfderiv I φ x u * mvfderiv I φ x v) ∧
      g.dalembertian (fun y ↦ Real.sqrt (φ y)) x =
        (1 / (2 * Real.sqrt (φ x))) * g.dalembertian φ x -
          (1 / (4 * φ x * Real.sqrt (φ x))) *
            g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x) := by
  let F : ℝ → ℝ := Real.sqrt
  let F' : ℝ → ℝ := fun t ↦ (2 * Real.sqrt t)⁻¹
  have hF' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' t) t := fun t ht ↦ by
    simpa [F, F', one_div] using Real.hasDerivAt_sqrt (ne_of_gt ht)
  have hF'diff : ContDiffOn ℝ ∞ F' (Set.Ioi (0 : ℝ)) := by
    intro t ht
    refine ((contDiffAt_const.mul (Real.contDiffAt_sqrt (ne_of_gt ht))).inv ?_).contDiffWithinAt
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht).ne'
  have hF'' : HasDerivAt F' (-(1 / (4 * φ x * Real.sqrt (φ x)))) (φ x) := by
    have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt (φ x))⁻¹ (φ x) := by
      simpa [one_div] using Real.hasDerivAt_sqrt (hφ_pos x).ne'
    have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt t) (2 * (2 * Real.sqrt (φ x))⁻¹) (φ x) :=
      hsqrt.const_mul 2
    have hne : 2 * Real.sqrt (φ x) ≠ 0 :=
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hφ_pos x)).ne'
    convert hden.inv hne using 1
    have hsqrt_ne : Real.sqrt (φ x) ≠ 0 := (Real.sqrt_pos.mpr (hφ_pos x)).ne'
    field_simp [hne, hsqrt_ne, (hφ_pos x).ne']
    rw [Real.sq_sqrt (hφ_pos x).le]
    ring
  have hF'φ : ContMDiff I 𝓘(ℝ) ∞ (F' ∘ φ) := fun y ↦
    ((hF'diff.contDiffAt (isOpen_Ioi.mem_nhds (hφ_pos y))).contMDiffAt).comp y (hφ y)
  have hhess (u v : TangentSpace I x) :
      g.hessian (F ∘ φ) x u v =
        (1 / (2 * Real.sqrt (φ x))) * g.hessian φ x u v -
          (1 / (4 * φ x * Real.sqrt (φ x))) * mvfderiv I φ x u * mvfderiv I φ x v := by
    rw [g.hessian_apply, show TauCeti.Manifold.lorentzGrad g (F ∘ φ) =
        (F' ∘ φ) • TauCeti.Manifold.lorentzGrad g φ from funext fun y ↦
        lorentzGrad_comp_hasDerivAt_bg g (hF' (φ y) (hφ_pos y))
          ((hφ y).mdifferentiableAt (by simp)),
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
        (((contMDiff_lorentzGrad g hφ) x).mdifferentiableAt (by simp))
        ((hF'φ x).mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul, Function.comp_apply,
      mvfderiv_comp_hasDerivAt_bg hF'' ((hφ x).mdifferentiableAt (by simp)) u,
      apply_lorentzGrad_apply, ← g.hessian_apply]
    simp only [F', one_div]
    ring
  let α := (g x).toBilinForm.toDual (g.nondegenerate x) (TauCeti.Manifold.lorentzGrad g φ x)
  refine ⟨hhess, ?_⟩
  rw [← g.metricTrace_hessian_eq_dalembertian,
    show (fun y ↦ Real.sqrt (φ y)) = F ∘ φ from rfl,
    ← g.metricTrace_hessian_eq_dalembertian]
  have hbilin : g.hessian (F ∘ φ) x =
      (1 / (2 * Real.sqrt (φ x))) • g.hessian φ x -
        (1 / (4 * φ x * Real.sqrt (φ x))) • α.smulRight α := by
    ext u v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul,
      hhess u v, show α u = mvfderiv I φ x u from apply_lorentzGrad_apply g φ x u,
      show α v = mvfderiv I φ x v from apply_lorentzGrad_apply g φ x v]
    ring
  rw [hbilin, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, g.metricTrace_hessian_eq_dalembertian,
    LinearMap.BilinForm.metricTrace_smulRight, LinearMap.BilinForm.metricSharp_toDual_apply]
  rfl

/-- The conformally related Palatini metric `h = φ g` on an arbitrary smooth manifold `(M, g)` for
a strictly positive smooth scalar field `φ = f'(R)` (`Eqs. (2)`–`(3)`, `main.tex:193-202`). -/
def palatiniConformalMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  g.rescaleSq (fun x ↦ Real.sqrt (φ x)) (contMDiff_sqrt_pos hφ hφ_pos)
    (fun x ↦ (Real.sqrt_pos.mpr (hφ_pos x)).ne')

omit [FiniteDimensional ℝ E] in
/-- Pointwise bilinear pairing of `h = φ g`: `h_x(u, v) = φ(x) * g_x(u, v)`. -/
@[simp]
theorem palatiniConformalMetric_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (x : M) (u v : TangentSpace I x) :
    palatiniConformalMetric g φ hφ hφ_pos x u v = φ x * g x u v := by
  simp only [palatiniConformalMetric, ContMDiffNondegenerateMetric.rescaleSq_apply,
    Real.sq_sqrt (hφ_pos x).le]

omit [FiniteDimensional ℝ E] in
/-- Conformal rescaling by `φ > 0` preserves Lorentzian signature `(k, 1)` (in particular `(3, 1)`
for 4D spacetimes). -/
theorem isLorentzianMetric_palatiniConformalMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (k : ℕ)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) :
    IsLorentzianMetric k (palatiniConformalMetric g φ hφ hφ_pos) ↔ IsLorentzianMetric k g :=
  g.isLorentzianMetric_rescaleSq k (contMDiff_sqrt_pos hφ hφ_pos)
    (fun x ↦ (Real.sqrt_pos.mpr (hφ_pos x)).ne')

section CurvatureAndActions

variable [T2Space M]

/-- **Conformal Ricci tensor identity (`Eq. (3)` repaired, `main.tex:196-202`) on an arbitrary
curved 4D manifold `(M, g)`**: for `h = φ g` with `φ = f'(R) > 0` and `dim M = 4`,
`Ric(h)(u, v) = Ric(g)(u, v) + 3 / (2 φ²) (dφ u)(dφ v) - (1 / φ) Hess_g φ(u, v) -
(1 / (2 φ)) (□_g φ) g(u, v)`. -/
theorem palatiniConformalMetric_ricciTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (x : M) (u v : TangentSpace I x) :
    (palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor x u v =
      g.leviCivitaConnection.ricciTensor x u v +
        3 / (2 * φ x ^ 2) * (mvfderiv I φ x u * mvfderiv I φ x v) -
        1 / φ x * g.hessian φ x u v -
        1 / (2 * φ x) * g.dalembertian φ x * g x u v := by
  let Ω : M → ℝ := fun y ↦ Real.sqrt (φ y)
  have hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω := contMDiff_sqrt_pos hφ hφ_pos
  have hΩ_pos : ∀ y, 0 < Ω y := fun y ↦ Real.sqrt_pos.mpr (hφ_pos y)
  change (g.rescaleSq Ω hΩ (fun y ↦ (hΩ_pos y).ne')).leviCivitaConnection.ricciTensor x u v = _
  rw [g.ricciTensor_rescaleSq hΩ hΩ_pos x u v, hE]
  have hdΩ : HasDerivAt Real.sqrt (2 * Real.sqrt (φ x))⁻¹ (φ x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt (hφ_pos x).ne'
  have hmvu : mvfderiv I Ω x u = (2 * Real.sqrt (φ x))⁻¹ * mvfderiv I φ x u :=
    mvfderiv_comp_hasDerivAt_bg hdΩ ((hφ x).mdifferentiableAt (by simp)) u
  have hmvv : mvfderiv I Ω x v = (2 * Real.sqrt (φ x))⁻¹ * mvfderiv I φ x v :=
    mvfderiv_comp_hasDerivAt_bg hdΩ ((hφ x).mdifferentiableAt (by simp)) v
  have hgrad : TauCeti.Manifold.lorentzGrad g Ω x =
      (2 * Real.sqrt (φ x))⁻¹ • TauCeti.Manifold.lorentzGrad g φ x :=
    lorentzGrad_comp_hasDerivAt_bg g hdΩ ((hφ x).mdifferentiableAt (by simp))
  have ⟨hhess, hdal⟩ := hessian_and_dalembertian_sqrt g hφ hφ_pos x
  rw [hhess u v, hdal, hmvu, hmvv, hgrad]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hφ0 : φ x ≠ 0 := (hφ_pos x).ne'
  have hΩ0 : Ω x ≠ 0 := (hΩ_pos x).ne'
  have hsq : Ω x ^ 2 = φ x := Real.sq_sqrt (hφ_pos x).le
  have hsq4 : Ω x ^ 4 = φ x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  change g.leviCivitaConnection.ricciTensor x u v -
      ((4 : ℝ) - 2) / Ω x *
        (1 / (2 * Ω x) * g.hessian φ x u v -
          1 / (4 * φ x * Ω x) * mvfderiv I φ x u * mvfderiv I φ x v) +
      2 * ((4 : ℝ) - 2) / Ω x ^ 2 *
        ((2 * Ω x)⁻¹ * mvfderiv I φ x u * ((2 * Ω x)⁻¹ * mvfderiv I φ x v)) -
      ((1 / (2 * Ω x) * g.dalembertian φ x -
          1 / (4 * φ x * Ω x) *
            g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x)) / Ω x +
        ((4 : ℝ) - 3) / Ω x ^ 2 *
          ((2 * Ω x)⁻¹ * ((2 * Ω x)⁻¹ *
            g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x)))) *
        g x u v = _
  field_simp [hφ0, hΩ0]
  rw [hsq, hsq4]
  ring

/-- **Conformal Ricci scalar identity on an arbitrary curved 4D manifold `(M, g)`**:
`Scal(h) = (1 / φ) (Scal(g) + 3 / (2 φ²) g(grad φ, grad φ) - (3 / φ) □_g φ)`. -/
theorem palatiniConformalMetric_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) (x : M) :
    (palatiniConformalMetric g φ hφ hφ_pos).scalarCurvature
        (palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection x =
      1 / φ x * (g.scalarCurvature g.leviCivitaConnection x +
        3 / (2 * φ x ^ 2) *
          g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x) -
        3 / φ x * g.dalembertian φ x) := by
  let Ω : M → ℝ := fun y ↦ Real.sqrt (φ y)
  have hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω := contMDiff_sqrt_pos hφ hφ_pos
  have hΩ_pos : ∀ y, 0 < Ω y := fun y ↦ Real.sqrt_pos.mpr (hφ_pos y)
  change (g.rescaleSq Ω hΩ (fun y ↦ (hΩ_pos y).ne')).scalarCurvature
    (g.rescaleSq Ω hΩ (fun y ↦ (hΩ_pos y).ne')).leviCivitaConnection x = _
  rw [g.scalarCurvature_rescaleSq_of_finrank_eq_four hE hΩ hΩ_pos x]
  have ⟨_, hdal⟩ := hessian_and_dalembertian_sqrt g hφ hφ_pos x
  rw [hdal]
  have hφ0 : φ x ≠ 0 := (hφ_pos x).ne'
  have hΩ0 : Ω x ≠ 0 := (hΩ_pos x).ne'
  have hsq : Ω x ^ 2 = φ x := Real.sq_sqrt (hφ_pos x).le
  change g.scalarCurvature g.leviCivitaConnection x / Ω x ^ 2 -
      6 * (1 / (2 * Ω x) * g.dalembertian φ x -
        1 / (4 * φ x * Ω x) *
          g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x)) /
        Ω x ^ 3 = _
  have hΩ3 : Ω x ^ 3 = Ω x * Ω x ^ 2 := by ring
  rw [hΩ3, hsq]
  field_simp [hφ0, hΩ0]
  rw [hsq]
  ring

/-- The `g`-metric trace `g^{μν} R_{μν}(h)` equals `φ * Scal(h)` for `h = φ g`. -/
theorem metricTrace_palatiniConformalMetric_ricci
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        ((palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor x) =
      φ x * (palatiniConformalMetric g φ hφ hφ_pos).scalarCurvature
        (palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection x := by
  let h := palatiniConformalMetric g φ hφ hφ_pos
  let B := h.leviCivitaConnection.ricciTensor x
  have hop : (h x).toBilinForm.metricOp (h.nondegenerate x) B =
      (φ x)⁻¹ • ((g x).toBilinForm.metricOp (g.nondegenerate x) B) := by
    refine ((LinearMap.BilinForm.eq_metricOp_iff (h.nondegenerate x) B _).2 fun u v ↦ ?_).symm
    change h x ((φ x)⁻¹ • ((g x).toBilinForm.metricOp (g.nondegenerate x) B u)) v = B u v
    rw [palatiniConformalMetric_apply, map_smul, smul_apply, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (hφ_pos x).ne', one_mul]
    exact LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x) B u v
  have h1 : h.scalarCurvature h.leviCivitaConnection x =
      (φ x)⁻¹ * (g x).toBilinForm.metricTrace (g.nondegenerate x) B := by
    rw [h.scalarCurvature_def h.leviCivitaConnection x, LinearMap.BilinForm.metricTrace_def, hop,
      map_smul, smul_eq_mul, ← LinearMap.BilinForm.metricTrace_def]
  rw [h1, ← mul_assoc, mul_inv_cancel₀ (hφ_pos x).ne', one_mul]

/-- **Repaired inline Palatini scalar contraction (`main.tex:229-232`) on an arbitrary curved 4D
manifold `(M, g)`**:
`g^{μν} R_{μν}(h) = Scal(g) + 3 / (2 φ²) g(grad φ, grad φ) - (3 / φ) □_g φ`. -/
theorem palatiniConformalMetric_ricci_gTrace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        ((palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor x) =
      g.scalarCurvature g.leviCivitaConnection x +
        3 / (2 * φ x ^ 2) *
          g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x) -
        3 / φ x * g.dalembertian φ x := by
  rw [metricTrace_palatiniConformalMetric_ricci g hφ hφ_pos x,
    palatiniConformalMetric_scalarCurvature g hE hφ hφ_pos x,
    ← mul_assoc, mul_one_div_cancel (hφ_pos x).ne', one_mul]

/-! ### 2. Actions, Field Equations, and Scalar-Tensor Equivalence (`Eqs. (1)`–`(6)`) -/

/-- Hybrid metric-Palatini gravitational action integrand `R(g) + f(R_Pal)` (`Eq. (1)`, `s.01`,
`main.tex:181-183`). -/
def hybridMetricPalatiniDensity (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rPal : M → ℝ) (x : M) : ℝ :=
  g.scalarCurvature g.leviCivitaConnection x + f (rPal x)

/-- Unfolding formula for `hybridMetricPalatiniDensity`. -/
theorem hybridMetricPalatiniDensity_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rPal : M → ℝ) (x : M) :
    hybridMetricPalatiniDensity g f rPal x =
      g.scalarCurvature g.leviCivitaConnection x + f (rPal x) := by rfl

/-- Total hybrid metric-Palatini action `S = ∫ (R(g) + f(R_Pal)) dV_g + S_m` (`Eq. (1)`, `s.01`,
`main.tex:181-183`) on an arbitrary manifold `(M, g)` with matter action `S_m`. -/
def hybridMetricPalatiniAction [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rPal : M → ℝ) (Sm : ℝ) : ℝ :=
  (∫ x, hybridMetricPalatiniDensity g f rPal x ∂g.volume) + Sm

/-- Unfolding formula for `hybridMetricPalatiniAction`. -/
theorem hybridMetricPalatiniAction_def [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rPal : M → ℝ) (Sm : ℝ) :
    hybridMetricPalatiniAction g f rPal Sm =
      (∫ x, hybridMetricPalatiniDensity g f rPal x ∂g.volume) + Sm := by rfl

/-- Left-hand side `G_{μν} + f'(R) R_{μν}(h) - (1/2) f(R) g_{μν}` of the hybrid metric-Palatini
field equation (`Eq. (2)`, `s.02`, `main.tex:188-191`). -/
def hybridMetricPalatiniFieldLHS (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rPal : M → ℝ)
    (ricPal : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) (u v : TangentSpace I x) : ℝ :=
  PaperLib.PseudoRiemannian.einsteinTensor g g.leviCivitaConnection x u v +
    deriv f (rPal x) * ricPal x u v - (1 / 2 : ℝ) * f (rPal x) * g x u v

/-- Unfolding formula for `hybridMetricPalatiniFieldLHS`. -/
theorem hybridMetricPalatiniFieldLHS_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rPal : M → ℝ)
    (ricPal : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) (u v : TangentSpace I x) :
    hybridMetricPalatiniFieldLHS g f rPal ricPal x u v =
      PaperLib.PseudoRiemannian.einsteinTensor g g.leviCivitaConnection x u v +
        deriv f (rPal x) * ricPal x u v - (1 / 2 : ℝ) * f (rPal x) * g x u v := by rfl

/-- Hybrid metric-Palatini field equations `Eq. (2)` (`s.02`, `main.tex:188-191`) with matter
energy-momentum tensor `T_{μν}` on an arbitrary curved 4D manifold `(M, g)`. -/
def SatisfiesHybridMetricPalatiniFieldEq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rPal : M → ℝ)
    (ricPal : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    hybridMetricPalatiniFieldLHS g f rPal ricPal x u v = T x u v

/-- Unfolding characterization for `SatisfiesHybridMetricPalatiniFieldEq`. -/
theorem satisfiesHybridMetricPalatiniFieldEq_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rPal : M → ℝ)
    (ricPal : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    SatisfiesHybridMetricPalatiniFieldEq g f rPal ricPal T ↔
      ∀ (x : M) (u v : TangentSpace I x),
        hybridMetricPalatiniFieldLHS g f rPal ricPal x u v = T x u v := by rfl

/-- **Scalar-tensor equivalence of the field equation `Eq. (2)` (`s.02`, `main.tex:188-191`) on an
arbitrary curved 4D manifold `(M, g)`**: substituting `h = φ g` with `φ = f'(R) > 0`,
`R = g^{μν} R_{μν}(h)`, and `V(φ) = R φ - f(R)` converts `G + f'(R) Ric(h) - (1/2) f(R) g` into
`(1 + φ) G - Hess_g φ + (□_g φ) g + (3/(2φ)) dφ ⊗ dφ - (3/(4φ)) g(∇φ, ∇φ) g + (1/2) V(φ) g`. -/
theorem hybridMetricPalatiniFieldLHS_eq_scalarTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4)
    {f V : ℝ → ℝ} {φ rPal : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_deriv : ∀ x, φ x = deriv f (rPal x))
    (hrPal : ∀ x, rPal x = (g x).toBilinForm.metricTrace (g.nondegenerate x)
      ((palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor x))
    (hV : ∀ x, V (φ x) = rPal x * φ x - f (rPal x))
    (x : M) (u v : TangentSpace I x) :
    hybridMetricPalatiniFieldLHS g f rPal
        (fun y ↦ (palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor y)
        x u v =
      (1 + φ x) * PaperLib.PseudoRiemannian.einsteinTensor g g.leviCivitaConnection x u v -
        g.hessian φ x u v + g.dalembertian φ x * g x u v +
        3 / (2 * φ x) * (mvfderiv I φ x u * mvfderiv I φ x v) -
        3 / (4 * φ x) *
          g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x) *
          g x u v +
        (1 / 2 : ℝ) * V (φ x) * g x u v := by
  have hRic := palatiniConformalMetric_ricciTensor g hE hφ hφ_pos x u v
  have hTr := palatiniConformalMetric_ricci_gTrace g hE hφ hφ_pos x
  have hEin := PaperLib.PseudoRiemannian.einsteinTensor_apply g g.leviCivitaConnection x u v
  have hf_eq : f (rPal x) = rPal x * φ x - V (φ x) := by linarith [hV x]
  have hr_eq : rPal x = g.scalarCurvature g.leviCivitaConnection x +
      3 / (2 * φ x ^ 2) *
        g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x) -
      3 / φ x * g.dalembertian φ x := by rw [hrPal x, hTr]
  rw [hybridMetricPalatiniFieldLHS, ← hφ_deriv x, hRic, hf_eq, hr_eq, hEin]
  have hφ0 : φ x ≠ 0 := (hφ_pos x).ne'
  field_simp [hφ0]
  ring

/-- `g`-trace of `Eq. (2)` on an arbitrary curved 4D manifold `(M, g)`:
`tr_g(G + f'(R) Ric(h) - (1/2) f(R) g) = -Scal(g) + φ R - 2 f(R)`. -/
theorem metricTrace_hybridMetricPalatiniFieldLHS
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4)
    {f : ℝ → ℝ} {φ rPal : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_deriv : ∀ x, φ x = deriv f (rPal x))
    (hrPal : ∀ x, rPal x = (g x).toBilinForm.metricTrace (g.nondegenerate x)
      ((palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor x))
    (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (PaperLib.PseudoRiemannian.einsteinTensor g g.leviCivitaConnection x +
          deriv f (rPal x) •
            (palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor x -
          ((1 / 2 : ℝ) * f (rPal x)) • (g x).toBilinForm) =
      -g.scalarCurvature g.leviCivitaConnection x + φ x * rPal x - 2 * f (rPal x) := by
  have hfin : Module.finrank ℝ (TangentSpace I x) = 4 := by
    rw [TauCeti.finrank_tangentSpace, hE]
  rw [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    PaperLib.PseudoRiemannian.metricTrace_einsteinTensor, hfin,
    LinearMap.BilinForm.metricTrace_smul, ← hφ_deriv x, ← hrPal x,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self, hfin]
  ring

/-- Lagrange-multiplier action integrand `R(g) + f(R̂) + λ (R_Pal - R̂)` (`Eq. (4)`, `s.04`,
`main.tex:215-218`). -/
def hybridLagrangeMultiplierDensity (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rHat lam rPal : M → ℝ) (x : M) : ℝ :=
  g.scalarCurvature g.leviCivitaConnection x + f (rHat x) + lam x * (rPal x - rHat x)

/-- Unfolding formula for `hybridLagrangeMultiplierDensity`. -/
theorem hybridLagrangeMultiplierDensity_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rHat lam rPal : M → ℝ) (x : M) :
    hybridLagrangeMultiplierDensity g f rHat lam rPal x =
      g.scalarCurvature g.leviCivitaConnection x + f (rHat x) + lam x * (rPal x - rHat x) := by
  rfl

/-- Lagrange-multiplier action `S = ∫ (R(g) + f(R̂) + λ (R_Pal - R̂)) dV_g + S_m` (`Eq. (4)`,
`s.04`, `main.tex:215-218`). -/
def hybridLagrangeMultiplierAction [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rHat lam rPal : M → ℝ) (Sm : ℝ) : ℝ :=
  (∫ x, hybridLagrangeMultiplierDensity g f rHat lam rPal x ∂g.volume) + Sm

/-- Unfolding formula for `hybridLagrangeMultiplierAction`. -/
theorem hybridLagrangeMultiplierAction_def [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : ℝ → ℝ) (rHat lam rPal : M → ℝ) (Sm : ℝ) :
    hybridLagrangeMultiplierAction g f rHat lam rPal Sm =
      (∫ x, hybridLagrangeMultiplierDensity g f rHat lam rPal x ∂g.volume) + Sm := by rfl

/-- Variation of the Lagrange-multiplier density (`Eq. (4)`) wrt `R̂` gives `λ = f'(R̂)`
(`Eq. (5)`, `s.05`, `main.tex:221-228`). -/
theorem hybridLagrangeMultiplier_variation_rHat {f : ℝ → ℝ} {R0 rHat0 f'0 lam0 rPal0 : ℝ}
    (hf : HasDerivAt f f'0 rHat0) :
    HasDerivAt (fun r ↦ R0 + f r + lam0 * (rPal0 - r)) (f'0 - lam0) rHat0 ∧
      (f'0 - lam0 = 0 ↔ lam0 = f'0) := by
  refine ⟨?_, sub_eq_zero.trans eq_comm⟩
  have h1 : HasDerivAt (fun r ↦ R0 + f r) f'0 rHat0 := hf.const_add R0
  have h2 : HasDerivAt (fun r ↦ lam0 * (rPal0 - r)) (-lam0) rHat0 := by
    have hsub : HasDerivAt (fun r ↦ rPal0 - r) (-1) rHat0 := (hasDerivAt_id rHat0).const_sub rPal0
    simpa using hsub.const_mul lam0
  convert (h1.add h2).congr_deriv (sub_eq_add_neg f'0 lam0).symm using 1

/-- Scalar-tensor action integrand `(1 + φ) R(g) + 3 / (2 φ) g(∇φ, ∇φ) - V(φ)` (`Eq. (6)`,
`s.07`, `main.tex:237-240`). -/
def hybridScalarTensorDensity (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : ℝ → ℝ) (φ : M → ℝ) (x : M) : ℝ :=
  (1 + φ x) * g.scalarCurvature g.leviCivitaConnection x +
    3 / (2 * φ x) *
      g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x) -
    V (φ x)

/-- Unfolding formula for `hybridScalarTensorDensity`. -/
theorem hybridScalarTensorDensity_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : ℝ → ℝ) (φ : M → ℝ) (x : M) :
    hybridScalarTensorDensity g V φ x =
      (1 + φ x) * g.scalarCurvature g.leviCivitaConnection x +
        3 / (2 * φ x) *
          g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x) -
        V (φ x) := by rfl

/-- Scalar-tensor action `S = ∫ ((1 + φ) R + 3/(2φ) g(∇φ, ∇φ) - V(φ)) dV_g + S_m` (`Eq. (6)`,
`s.07`, `main.tex:237-240`). -/
def hybridScalarTensorAction [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : ℝ → ℝ) (φ : M → ℝ) (Sm : ℝ) : ℝ :=
  (∫ x, hybridScalarTensorDensity g V φ x ∂g.volume) + Sm

/-- Unfolding formula for `hybridScalarTensorAction`. -/
theorem hybridScalarTensorAction_def [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : ℝ → ℝ) (φ : M → ℝ) (Sm : ℝ) :
    hybridScalarTensorAction g V φ Sm =
      (∫ x, hybridScalarTensorDensity g V φ x ∂g.volume) + Sm := by rfl

/-- **Pointwise equivalence between `Eq. (5)` and `Eq. (6)` on an arbitrary curved 4D manifold
`(M, g)`**: with `φ = f'(R̂) > 0`, `R_Pal = g^{μν} R_{μν}(φ g)`, and `V(φ) = R̂ φ - f(R̂)`, the
Lagrange-multiplier density equals `hybridScalarTensorDensity - 3 □_g φ`. -/
theorem hybridLagrangeMultiplierDensity_eq_scalarTensorDensity
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4)
    {f V : ℝ → ℝ} {rHat φ rPal : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_deriv : ∀ x, φ x = deriv f (rHat x))
    (hrPal : ∀ x, rPal x = (g x).toBilinForm.metricTrace (g.nondegenerate x)
      ((palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor x))
    (hV : ∀ x, V (φ x) = rHat x * φ x - f (rHat x)) (x : M) :
    hybridLagrangeMultiplierDensity g f rHat (fun y ↦ deriv f (rHat y)) rPal x =
      hybridScalarTensorDensity g V φ x - 3 * g.dalembertian φ x := by
  have hTr := palatiniConformalMetric_ricci_gTrace g hE hφ hφ_pos x
  have hφ0 : φ x ≠ 0 := (hφ_pos x).ne'
  rw [hybridLagrangeMultiplierDensity, hybridScalarTensorDensity, ← hφ_deriv x, hrPal x, hTr]
  have hf_eq : f (rHat x) = rHat x * φ x - V (φ x) := by linarith [hV x]
  rw [hf_eq]
  field_simp [hφ0]
  ring

/-- **Global action equivalence `Eq. (5) = Eq. (6)` on an arbitrary curved 4D manifold `(M, g)`
with matter action `S_m`**: when `grad_g φ` is compactly supported and the scalar-tensor density is
integrable against `g.volume`, the boundary divergence `-3 ∫ □_g φ dV_g` vanishes and both actions
with `S_m` agree identically. -/
theorem hybridLagrangeMultiplierAction_eq_scalarTensorAction
    [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4)
    {f V : ℝ → ℝ} {rHat φ rPal : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_deriv : ∀ x, φ x = deriv f (rHat x))
    (hrPal : ∀ x, rPal x = (g x).toBilinForm.metricTrace (g.nondegenerate x)
      ((palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor x))
    (hV : ∀ x, V (φ x) = rHat x * φ x - f (rHat x))
    (hsupp : HasCompactSupport (β := E) (TauCeti.Manifold.lorentzGrad g φ))
    (hint : Integrable (hybridScalarTensorDensity g V φ) g.volume) (Sm : ℝ) :
    hybridLagrangeMultiplierAction g f rHat (fun y ↦ deriv f (rHat y)) rPal Sm =
      hybridScalarTensorAction g V φ Sm := by
  have hgrad_diff : ContMDiff I I.tangent 1 (T% (TauCeti.Manifold.lorentzGrad g φ)) :=
    (TauCeti.Manifold.contMDiff_lorentzGrad g hφ).of_le (by simp)
  have hdal_eq : g.dalembertian φ =
      TauCeti.Manifold.divVec g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g φ) :=
    funext fun x ↦ g.dalembertian_def φ x
  have hdal_int : Integrable (g.dalembertian φ) g.volume := by
    rw [hdal_eq]
    exact g.integrable_divVec hgrad_diff hsupp
  have hdal_zero : ∫ x, g.dalembertian φ x ∂g.volume = 0 := by
    rw [hdal_eq]
    exact g.integral_divVec_eq_zero hgrad_diff hsupp
  have hfun : hybridLagrangeMultiplierDensity g f rHat (fun y ↦ deriv f (rHat y)) rPal =
      fun x ↦ hybridScalarTensorDensity g V φ x - 3 * g.dalembertian φ x :=
    funext (hybridLagrangeMultiplierDensity_eq_scalarTensorDensity g hE hφ hφ_pos hφ_deriv hrPal hV)
  simp only [hybridLagrangeMultiplierAction, hybridScalarTensorAction]
  rw [hfun, integral_sub hint (hdal_int.const_mul 3), integral_const_mul, hdal_zero, mul_zero,
    sub_zero]

/-- **Global action equivalence `Eq. (5) = Eq. (6)` on any compact boundaryless 4D manifold
`(M, g)` with matter action `S_m`**. -/
theorem hybridLagrangeMultiplierAction_eq_scalarTensorAction_of_compactSpace
    [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4)
    {f V : ℝ → ℝ} {rHat φ rPal : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_deriv : ∀ x, φ x = deriv f (rHat x))
    (hrPal : ∀ x, rPal x = (g x).toBilinForm.metricTrace (g.nondegenerate x)
      ((palatiniConformalMetric g φ hφ hφ_pos).leviCivitaConnection.ricciTensor x))
    (hV : ∀ x, V (φ x) = rHat x * φ x - f (rHat x))
    (hint : Integrable (hybridScalarTensorDensity g V φ) g.volume) (Sm : ℝ) :
    hybridLagrangeMultiplierAction g f rHat (fun y ↦ deriv f (rHat y)) rPal Sm =
      hybridScalarTensorAction g V φ Sm := by
  have hgrad_diff : ContMDiff I I.tangent 1 (T% (TauCeti.Manifold.lorentzGrad g φ)) :=
    (TauCeti.Manifold.contMDiff_lorentzGrad g hφ).of_le (by simp)
  have hsupp : HasCompactSupport (β := E) (TauCeti.Manifold.lorentzGrad g φ) :=
    HasCompactSupport.of_compactSpace _
  have hdal_eq : g.dalembertian φ =
      TauCeti.Manifold.divVec g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g φ) :=
    funext fun x ↦ g.dalembertian_def φ x
  have hdal_int : Integrable (g.dalembertian φ) g.volume := by
    rw [hdal_eq]
    exact g.integrable_divVec hgrad_diff hsupp
  have hdal_zero : ∫ x, g.dalembertian φ x ∂g.volume = 0 := by
    rw [hdal_eq]
    exact g.integral_divVec_eq_zero_of_compactSpace hgrad_diff
  have hfun : hybridLagrangeMultiplierDensity g f rHat (fun y ↦ deriv f (rHat y)) rPal =
      fun x ↦ hybridScalarTensorDensity g V φ x - 3 * g.dalembertian φ x :=
    funext (hybridLagrangeMultiplierDensity_eq_scalarTensorDensity g hE hφ hφ_pos hφ_deriv hrPal hV)
  simp only [hybridLagrangeMultiplierAction, hybridScalarTensorAction]
  rw [hfun, integral_sub hint (hdal_int.const_mul 3), integral_const_mul, hdal_zero, mul_zero,
    sub_zero]

end CurvatureAndActions

end GeneralManifold

/-! ### 3. Curved 4D Lorentzian Non-Vacuity Witness -/

/-- **Curved 4D Lorentzian non-vacuity witness** for `Eqs. (1)`–`(6)`:
on the non-scalar-flat 4D Lorentzian spacetime `g' = exp(-2 x₀) • η₄` (`IsLorentzianMetric 3 g'`,
`Scal(g')(x) = 6 exp(2 x₀) ≠ 0`) with `f(R) = R² / 4`, `V(φ) = φ²`, nonzero matter `S_m = 7`,
and non-constant smooth scalar field `φ(x) = 1 + b(x)` built from a `ContDiffBump 0`:
1. Both `g'` and `h = φ g'` are curved 4D Lorentzian metrics (`IsLorentzianMetric 3`).
2. `Eq. (3)` and `g^{μν} R_{μν}(h)` hold pointwise everywhere, with nonzero curvature
   `Scal(g') 0 = 6`.
3. `Eq. (2)` holds everywhere for the induced nonzero matter stress-energy `T` (`T 0 ≠ 0`).
4. `Eqs. (4)`–`(6)` hold pointwise everywhere, and the divergence integral `∫ □_{g'} φ dV_{g'} = 0`
   so `∫ (L_LM - L_ST) dV_{g'} = 0` with nonzero `S_m = 7`. -/
theorem witness_curved4D_lorentzian_conformal_and_action :
    let hΩ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-y 0)) :=
      (Real.contDiff_exp.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.neg).contMDiff
    let g' := minkowskiMetric4.rescaleSq
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-y 0)) hΩ (fun y ↦ Real.exp_ne_zero (-y 0))
    let f : ℝ → ℝ := fun R ↦ R ^ 2 / 4
    let V : ℝ → ℝ := fun u ↦ u ^ 2
    let Sm : ℝ := 7
    ∃ (φ : EuclideanSpace ℝ (Fin 4) → ℝ)
      (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ φ)
      (hφ_pos : ∀ x : EuclideanSpace ℝ (Fin 4), 0 < φ x)
      (rHat : EuclideanSpace ℝ (Fin 4) → ℝ)
      (T : (x : EuclideanSpace ℝ (Fin 4)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →ₗ[ℝ] ℝ),
      let h := palatiniConformalMetric g' φ hφ hφ_pos
      let rPal : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦
        (g' x).toBilinForm.metricTrace (g'.nondegenerate x) (h.leviCivitaConnection.ricciTensor x)
      IsLorentzianMetric 3 g' ∧
        IsLorentzianMetric 3 h ∧
        g'.scalarCurvature g'.leviCivitaConnection 0 = 6 ∧
        φ 0 = 2 ∧
        φ (EuclideanSpace.single 0 (3 : ℝ)) = 1 ∧
        SatisfiesHybridMetricPalatiniFieldEq g' f rPal
          (fun x ↦ h.leviCivitaConnection.ricciTensor x) T ∧
        T 0 ≠ 0 ∧
        (∀ x : EuclideanSpace ℝ (Fin 4),
          hybridLagrangeMultiplierDensity g' f rHat (fun y ↦ deriv f (rHat y)) rPal x =
            hybridScalarTensorDensity g' V φ x - 3 * g'.dalembertian φ x) ∧
        (∫ x : EuclideanSpace ℝ (Fin 4),
          (hybridLagrangeMultiplierDensity g' f rHat (fun y ↦ deriv f (rHat y)) rPal x -
            hybridScalarTensorDensity g' V φ x) ∂g'.volume) = 0 ∧
        Sm ≠ 0 := by
  intro hΩ g' f V Sm
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ 1 + b x
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ φ :=
    (contDiff_const.add b.contDiff).contMDiff
  have hφ_pos : ∀ x : EuclideanSpace ℝ (Fin 4), 0 < φ x := fun x ↦ by
    linarith [b.nonneg' x]
  let h := palatiniConformalMetric g' φ hφ hφ_pos
  let rPal : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦
    (g' x).toBilinForm.metricTrace (g'.nondegenerate x) (h.leviCivitaConnection.ricciTensor x)
  let rHat : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ 2 * φ x
  let T : (x : EuclideanSpace ℝ (Fin 4)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →ₗ[ℝ] ℝ :=
    fun x ↦ (PaperLib.PseudoRiemannian.einsteinTensor g' g'.leviCivitaConnection x +
      deriv f (rPal x) • h.leviCivitaConnection.ricciTensor x -
      ((1 / 2 : ℝ) * f (rPal x)) • (g' x).toBilinForm)
  refine ⟨φ, hφ, hφ_pos, rHat, T, ?_⟩
  have hLor : IsLorentzianMetric 3 g' :=
    (minkowskiMetric4.isLorentzianMetric_rescaleSq 3 hΩ _).2 isLorentzianMetric_minkowskiMetric4
  have hLorH : IsLorentzianMetric 3 h :=
    (isLorentzianMetric_palatiniConformalMetric g' 3 hφ hφ_pos).2 hLor
  have hScal0 : g'.scalarCurvature g'.leviCivitaConnection 0 = 6 := by
    simpa [g', hΩ] using
      ContMDiffNondegenerateMetric.scalarCurvature_minkowskiMetric4_rescaleSq_exp_neg_time 0
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hφ0 : φ 0 = 2 := by simp [φ, hb0]; norm_num
  have hb3 : b (EuclideanSpace.single 0 (3 : ℝ)) = 0 := by
    apply b.zero_of_le_dist
    rw [dist_zero_right, EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    norm_num [b]
  have hφ3 : φ (EuclideanSpace.single 0 (3 : ℝ)) = 1 := by simp [φ, hb3]
  have hSat : SatisfiesHybridMetricPalatiniFieldEq g' f rPal
      (fun x ↦ h.leviCivitaConnection.ricciTensor x) T := fun x u v ↦ rfl
  have hT0 : T 0 ≠ 0 := by
    intro hzero
    have htr : (g' 0).toBilinForm.metricTrace (g'.nondegenerate 0) (T 0) = -6 := by
      have hfin4 : Module.finrank ℝ
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4))) = 4 := by
        rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
      simp only [T]
      rw [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
        PaperLib.PseudoRiemannian.metricTrace_einsteinTensor, hfin4, hScal0,
        LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
        LinearMap.BilinForm.metricTrace_self, hfin4]
      have hder : deriv f (rPal 0) = rPal 0 / 2 := by
        have hd : HasDerivAt f (rPal 0 / 2) (rPal 0) := by
          simpa [f] using
            ((hasDerivAt_id (rPal 0)).pow 2).div_const 4 |>.congr_deriv (by simp; ring)
        exact hd.deriv
      have hrp : (g' 0).toBilinForm.metricTrace (g'.nondegenerate 0)
          (h.leviCivitaConnection.ricciTensor 0) = rPal 0 := rfl
      rw [hrp, hder]
      simp [f]
      ring
    have h0 : (0 : LinearMap.BilinForm ℝ
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4)))) =
        (0 : ℝ) • (g' 0).toBilinForm := (zero_smul ℝ _).symm
    rw [hzero, h0, LinearMap.BilinForm.metricTrace_smul, zero_mul] at htr
    norm_num at htr
  have hf_deriv : ∀ x : EuclideanSpace ℝ (Fin 4), φ x = deriv f (rHat x) := fun x ↦ by
    have hd : HasDerivAt f (rHat x / 2) (rHat x) := by
      simpa [f] using
        ((hasDerivAt_id (rHat x)).pow 2).div_const 4 |>.congr_deriv (by simp; ring)
    rw [hd.deriv]
    simp [rHat]
  have hV_eq : ∀ x : EuclideanSpace ℝ (Fin 4), V (φ x) = rHat x * φ x - f (rHat x) := fun x ↦ by
    simp [V, f, rHat]; ring
  have hE4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 4),
      hybridLagrangeMultiplierDensity g' f rHat (fun y ↦ deriv f (rHat y)) rPal x =
        hybridScalarTensorDensity g' V φ x - 3 * g'.dalembertian φ x :=
    hybridLagrangeMultiplierDensity_eq_scalarTensorDensity g' hE4 hφ hφ_pos hf_deriv
      (fun _ ↦ rfl) hV_eq
  have hsupp_grad : HasCompactSupport (β := EuclideanSpace ℝ (Fin 4))
      (TauCeti.Manifold.lorentzGrad g' φ) := by
    refine HasCompactSupport.mono' b.hasCompactSupport ?_
    intro x hx
    by_contra hnot
    have hev : b =ᶠ[𝓝 x] 0 := by
      have hcl : IsClosed (tsupport (b : EuclideanSpace ℝ (Fin 4) → ℝ)) :=
        isClosed_tsupport (b : EuclideanSpace ℝ (Fin 4) → ℝ)
      exact Filter.Eventually.mono (hcl.isOpen_compl.mem_nhds hnot) fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy
    have hφ_ev : φ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := hev.mono fun y hy ↦ by simp [φ, hy]
    have hgrad0 : TauCeti.Manifold.lorentzGrad g' φ x = 0 := by
      rw [TauCeti.Manifold.lorentzGrad_def, mvfderiv_eq_fderiv, hφ_ev.fderiv_eq,
        (hasFDerivAt_const (1 : ℝ) x).fderiv]
      simp
    exact hx hgrad0
  have hgrad_diff :
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).tangent 1
        (T% (TauCeti.Manifold.lorentzGrad g' φ)) :=
    (TauCeti.Manifold.contMDiff_lorentzGrad g' hφ).of_le (by simp)
  have hdal_eq : g'.dalembertian φ =
      TauCeti.Manifold.divVec g'.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g' φ) :=
    funext fun x ↦ g'.dalembertian_def φ x
  have hdal_zero : ∫ x : EuclideanSpace ℝ (Fin 4), g'.dalembertian φ x ∂g'.volume = 0 := by
    rw [hdal_eq]
    exact g'.integral_divVec_eq_zero hgrad_diff hsupp_grad
  have hdiff_int : ∫ x : EuclideanSpace ℝ (Fin 4),
      (hybridLagrangeMultiplierDensity g' f rHat (fun y ↦ deriv f (rHat y)) rPal x -
        hybridScalarTensorDensity g' V φ x) ∂g'.volume = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 4) ↦
        hybridLagrangeMultiplierDensity g' f rHat (fun y ↦ deriv f (rHat y)) rPal x -
          hybridScalarTensorDensity g' V φ x) = fun x ↦ (-3 : ℝ) * g'.dalembertian φ x := by
      funext x; rw [hpt x]; ring
    rw [hfun, integral_const_mul, hdal_zero, mul_zero]
  exact ⟨hLor, hLorH, hScal0, hφ0, hφ3, hSat, hT0, hpt, hdiff_int, by norm_num [Sm]⟩

end

end Papers.arxiv_2011_05615
