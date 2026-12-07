module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Naoya Takeishi, "An MCMC
   Method for Uncertainty Set Generation via Operator-Theoretic Metrics", arXiv:2006.03795 (v2),
   https://arxiv.org/abs/2006.03795, DOI: https://doi.org/10.1109/CDC42340.2020.9304222.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ExteriorPower.Complex
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Kernel.Basic

import PaperLib.LinearAlgebra.Determinant.Compound
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transfer Operators, Stochastic Duality, and Dynamical System Kernels

Formalizes Section III.A–III.C of Srinivasan & Takeishi (`arXiv:2006.03795v2`):

1. **Deterministic Koopman**: `koopmanEval`, `koopmanLin`, functoriality, eigenfunction iterates,
   and `MeasureTheory.koopmanL2CLM` bridges (`root.tex:153-179`).
2. **Stochastic Koopman & Perron–Frobenius**: general measurable-space `IsTransitionDensity`,
   `stochasticKoopmanInt`, `perronFrobeniusInt`, `stochasticKoopmanKernel`, `L²` integrability,
   Fubini pairing duality, mass conservation, `[0, 1]` continuous witness
   `unitIntervalTransitionDensity_witness`; plus finite-state `IsTransitionMatrix`,
   `stochasticKoopmanMat`, `perronFrobeniusMat`, counting-measure and
   `MeasureTheory.stochasticKoopman` bridges, and `twoStateMarkovMat_witness` (`root.tex:180-203`,
   Eq. (1)).
3. **Observables & regularized DMD/EDMD**: `crossCovMat`, `empiricalCrossCovMat`, PSD `C_XX`,
   PD `posDef_add_smul_one_of_posSemidef`, `IsUnit (C_XX + ε • 1)`, `dmdKoopmanEst`,
   `dmdPerronFrobeniusEst`, exact linear-subspace recovery, and `finTwoDmd_witness`
   (`root.tex:204-211`, Eqs. (2)–(3)).
4. **Dynamical kernels**: `traceKernel` (`root.tex:218`), general complex Hilbert-space (including
   infinite-dimensional RKHS) PF Binet–Cauchy kernel `pfBinetCauchyKernelOp` via `pfCrossGramOp`
   (`root.tex:222-225`, Eq. (4)), minor expansion, conjugate symmetry, self-nonnegativity,
   Cauchy–Schwarz, matrix bridge `pfBinetCauchyKernelOp_eq_pfBinetCauchyKernel`, `ℓ²(ℕ, ℂ)` witness
   `l2ShiftBinetCauchy_witness`, and real-matrix `pfCrossGram` / `pfBinetCauchyKernel`.

See `README.md` (`## Formalization Notes`) for the Section III.B PF pushforward variable
clarification (`root.tex:192`) and cross-covariance ordering (`root.tex:204,517`).
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2006_03795

/-! ### 1. Deterministic Composition Koopman Operators -/

section DeterministicKoopman

section Pointwise

variable {M α : Type*}

/-- Pointwise deterministic composition Koopman operator `φ ↦ φ ∘ F` for `F : M → M`. -/
@[expose] def koopmanEval (F : M → M) (φ : M → α) : M → α := fun x ↦ φ (F x)

/-- Definitional unfolding of `koopmanEval`. -/
lemma koopmanEval_def (F : M → M) (φ : M → α) : koopmanEval F φ = fun x ↦ φ (F x) := rfl

/-- Pointwise evaluation of `koopmanEval F φ` at `x`. -/
@[simp, grind =]
lemma koopmanEval_apply (F : M → M) (φ : M → α) (x : M) : koopmanEval F φ x = φ (F x) := rfl

/-- The identity dynamics induces the identity Koopman pullback. -/
@[simp]
theorem koopmanEval_id (φ : M → α) : koopmanEval (id : M → M) φ = φ := rfl

/-- Contravariant functoriality of the deterministic Koopman operator under map composition. -/
theorem koopmanEval_comp (F G : M → M) (φ : M → α) :
    koopmanEval (F ∘ G) φ = koopmanEval G (koopmanEval F φ) := rfl

/-- Evaluating observables along `F^[t]` agrees with iterating `koopmanEval F` `t` times. -/
theorem koopmanEval_iterate (F : M → M) (t : ℕ) (φ : M → α) :
    koopmanEval (F^[t]) φ = (koopmanEval F)^[t] φ := by
  induction t generalizing φ with
  | zero => rfl
  | succ t ih =>
    ext x; rw [koopmanEval_apply, Function.iterate_succ_apply', Function.iterate_succ_apply]
    exact congrArg (fun h ↦ h x) (ih (koopmanEval F φ))

end Pointwise

section Linear

variable (R : Type*) [Semiring R] {M : Type*}

/-- The deterministic Koopman operator on scalar observables `M → R` as an `R`-linear map. -/
@[expose] def koopmanLin (F : M → M) : (M → R) →ₗ[R] (M → R) where
  toFun := koopmanEval F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `koopmanLin`. -/
lemma koopmanLin_def (F : M → M) (φ : M → R) : koopmanLin R F φ = koopmanEval F φ := rfl

/-- Pointwise evaluation of `koopmanLin R F φ`. -/
@[simp, grind =]
lemma koopmanLin_apply (F : M → M) (φ : M → R) (x : M) : koopmanLin R F φ x = φ (F x) := rfl

/-- The identity dynamics induces the identity linear Koopman operator. -/
@[simp]
theorem koopmanLin_id : koopmanLin R (id : M → M) = LinearMap.id := rfl

/-- Contravariant composition law for `koopmanLin`: `K_{F ∘ G} = K_G ∘ K_F`. -/
theorem koopmanLin_comp (F G : M → M) :
    koopmanLin R (F ∘ G) = (koopmanLin R G).comp (koopmanLin R F) := rfl

/-- Powers of `koopmanLin R F` act as composition with the `t`-fold iterate `F^[t]`. -/
theorem koopmanLin_pow_apply (F : M → M) (t : ℕ) (φ : M → R) :
    (koopmanLin R F ^ t) φ = koopmanEval (F^[t]) φ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]; ext x
    rw [koopmanLin_apply, koopmanEval_apply, koopmanEval_apply, Function.iterate_succ_apply]

end Linear

/-- Scalar Koopman eigenfunction propagation: `φ (F x) = lam * φ x` implies
`φ (F^[t] x) = lam ^ t * φ x`. -/
theorem koopman_scalar_eigenfunction_iterate {R M : Type*} [Semiring R] {F : M → M}
    {φ : M → R} {lam : R} (heig : ∀ x, φ (F x) = lam * φ x) (t : ℕ) (x : M) :
    φ (F^[t] x) = lam ^ t * φ x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', heig, ih, pow_succ', mul_assoc]

/-- Vector-valued Koopman eigenfunction propagation: `Φ (F x) = Λ *ᵥ Φ x` implies
`Φ (F^[t] x) = (Λ ^ t) *ᵥ Φ x`. -/
theorem koopman_vec_eigenfunction_iterate {R M : Type*} [CommRing R] {d : ℕ} {F : M → M}
    {Φ : M → (Fin d → R)} {Λ : Matrix (Fin d) (Fin d) R}
    (heig : ∀ x, Φ (F x) = Λ *ᵥ Φ x) (t : ℕ) (x : M) :
    Φ (F^[t] x) = (Λ ^ t) *ᵥ Φ x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', heig, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Almost-everywhere bridge between `MeasureTheory.koopmanL2CLM` and `koopmanEval`. -/
theorem coeFn_koopmanL2CLM_eq_koopmanEval {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} (F : X → X) (hF : MeasureTheory.MeasurePreserving F μ μ)
    (φ : MeasureTheory.Lp ℂ 2 μ) :
    ⇑(MeasureTheory.koopmanL2CLM F hF φ) =ᵐ[μ] koopmanEval F ⇑φ :=
  MeasureTheory.coeFn_koopmanL2 F hF φ

/-- Almost-everywhere iterate bridge between powers `(MeasureTheory.koopmanL2CLM F hF ^ t)` and
iterates `(koopmanEval F)^[t]`. -/
theorem coeFn_koopmanL2CLM_pow_eq_koopmanEval {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} (F : X → X) (hF : MeasureTheory.MeasurePreserving F μ μ)
    (t : ℕ) (φ : MeasureTheory.Lp ℂ 2 μ) :
    ⇑((MeasureTheory.koopmanL2CLM F hF ^ t) φ) =ᵐ[μ] (koopmanEval F)^[t] ⇑φ := by
  rw [← koopmanEval_iterate]
  exact MeasureTheory.coeFn_koopmanL2CLM_pow F hF t φ

end DeterministicKoopman

/-! ### 2. Measurable-Space and Finite-State Stochastic Transfer Operators -/

section StochasticTransfer

section MeasurableState

variable {X : Type*} [MeasurableSpace X]

/-- Markov transition density predicate on `(X, μ)` supported on a measurable subspace `Ω`:
`p x y` represents the transition density `p(y | x)` with respect to `μ` on `Ω`, satisfying
nonnegativity, integrability on `Ω`, and unit normalization `∫ y in Ω, p x y ∂μ = 1` for
every `x ∈ Ω` (`root.tex:185-191`, Eq. (1)). -/
structure IsTransitionDensity (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) : Prop where
  /-- Nonnegativity of transition densities `p x y` on `Ω × Ω`. -/
  nonneg : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ p x y
  /-- Integrability of `y ↦ p x y` on `Ω` for every `x ∈ Ω`. -/
  integrable_on : ∀ x ∈ Ω, IntegrableOn (p x) Ω μ
  /-- Unit integral normalization `∫ y in Ω, p x y ∂μ = 1` for every `x ∈ Ω`. -/
  integral_eq_one : ∀ x ∈ Ω, ∫ y in Ω, p x y ∂μ = 1

/-- Characterization of `IsTransitionDensity`. -/
theorem isTransitionDensity_iff (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) :
    IsTransitionDensity μ Ω p ↔
      (∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ p x y) ∧
      (∀ x ∈ Ω, IntegrableOn (p x) Ω μ) ∧
      (∀ x ∈ Ω, ∫ y in Ω, p x y ∂μ = 1) :=
  ⟨fun h ↦ ⟨h.nonneg, h.integrable_on, h.integral_eq_one⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- General measurable-space stochastic Koopman operator (`root.tex:188-191`, Eq. (1)):
`stochasticKoopmanInt μ Ω p g x = ∫ y in Ω, algebraMap ℝ 𝕜 (p x y) * g y ∂μ` for observables
`g : X → 𝕜` (`[RCLike 𝕜]`, including `ℝ` and `ℂ`, e.g., `g ∈ L²(μ)`). -/
@[expose] noncomputable def stochasticKoopmanInt {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) (g : X → 𝕜) (x : X) : 𝕜 :=
  ∫ y in Ω, algebraMap ℝ 𝕜 (p x y) * g y ∂μ

/-- Definitional unfolding of `stochasticKoopmanInt`. -/
theorem stochasticKoopmanInt_def {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) (g : X → 𝕜) (x : X) :
    stochasticKoopmanInt μ Ω p g x = ∫ y in Ω, algebraMap ℝ 𝕜 (p x y) * g y ∂μ := rfl

/-- Additivity of `stochasticKoopmanInt` under `IntegrableOn` hypotheses. -/
theorem stochasticKoopmanInt_add {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) {g₁ g₂ : X → 𝕜} (x : X)
    (h₁ : IntegrableOn (fun y ↦ algebraMap ℝ 𝕜 (p x y) * g₁ y) Ω μ)
    (h₂ : IntegrableOn (fun y ↦ algebraMap ℝ 𝕜 (p x y) * g₂ y) Ω μ) :
    stochasticKoopmanInt μ Ω p (fun y ↦ g₁ y + g₂ y) x =
      stochasticKoopmanInt μ Ω p g₁ x + stochasticKoopmanInt μ Ω p g₂ x := by
  simp only [stochasticKoopmanInt_def, mul_add]; exact integral_add h₁ h₂

/-- `𝕜`-scalar homogeneity of `stochasticKoopmanInt`. -/
theorem stochasticKoopmanInt_smul {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) (c : 𝕜) (g : X → 𝕜) (x : X) :
    stochasticKoopmanInt μ Ω p (fun y ↦ c * g y) x =
      c * stochasticKoopmanInt μ Ω p g x := by
  simp only [stochasticKoopmanInt_def]
  have hmul : (fun y ↦ algebraMap ℝ 𝕜 (p x y) * (c * g y)) =
      fun y ↦ c * (algebraMap ℝ 𝕜 (p x y) * g y) := by ext y; ring
  rw [hmul, integral_const_mul]

/-- `stochasticKoopmanInt` preserves constant observables `x ↦ c` at every `x ∈ Ω` when
`IsTransitionDensity μ Ω p`. -/
theorem stochasticKoopmanInt_const {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure X} {Ω : Set X} {p : X → X → ℝ}
    (hp : IsTransitionDensity μ Ω p) (c : 𝕜) {x : X} (hx : x ∈ Ω) :
    stochasticKoopmanInt μ Ω p (fun _ ↦ c) x = c := by
  simp only [stochasticKoopmanInt_def]
  have h1 : (fun y ↦ algebraMap ℝ 𝕜 (p x y) * c) = fun y ↦ p x y • c := by
    ext y; simp [Algebra.smul_def]
  rw [h1, integral_smul_const, hp.integral_eq_one x hx, one_smul]

/-- Order monotonicity of real `stochasticKoopmanInt` on measurable `Ω`. -/
theorem stochasticKoopmanInt_mono {μ : Measure X} {Ω : Set X} (hΩ : MeasurableSet Ω)
    {p : X → X → ℝ} {g₁ g₂ : X → ℝ} {x : X} (hp : ∀ y ∈ Ω, 0 ≤ p x y)
    (hg : ∀ y ∈ Ω, g₁ y ≤ g₂ y)
    (h₁ : IntegrableOn (fun y ↦ p x y * g₁ y) Ω μ)
    (h₂ : IntegrableOn (fun y ↦ p x y * g₂ y) Ω μ) :
    stochasticKoopmanInt μ Ω p g₁ x ≤ stochasticKoopmanInt μ Ω p g₂ x := by
  simp only [stochasticKoopmanInt_def, Algebra.algebraMap_self, RingHom.id_apply]
  exact setIntegral_mono_on h₁ h₂ hΩ fun y hy ↦ mul_le_mul_of_nonneg_left (hg y hy) (hp y hy)

/-- Positivity preservation of real `stochasticKoopmanInt` on measurable `Ω`. -/
theorem stochasticKoopmanInt_nonneg {μ : Measure X} {Ω : Set X} (hΩ : MeasurableSet Ω)
    {p : X → X → ℝ} {g : X → ℝ} {x : X} (hp : ∀ y ∈ Ω, 0 ≤ p x y) (hg : ∀ y ∈ Ω, 0 ≤ g y) :
    0 ≤ stochasticKoopmanInt μ Ω p g x := by
  simp only [stochasticKoopmanInt_def, Algebra.algebraMap_self, RingHom.id_apply]
  exact setIntegral_nonneg hΩ fun y hy ↦ mul_nonneg (hp y hy) (hg y hy)

/-- Pointwise bound `‖stochasticKoopmanInt μ Ω p g x‖ ≤ C` when `x ∈ Ω`, `‖g y‖ ≤ C` on `Ω`,
and `p x · * g` is integrable on `Ω`. -/
theorem norm_stochasticKoopmanInt_apply_le {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure X} {Ω : Set X} (hΩ : MeasurableSet Ω) {p : X → X → ℝ}
    (hp : IsTransitionDensity μ Ω p) {g : X → 𝕜} {x : X} (hx : x ∈ Ω) {C : ℝ}
    (hC : ∀ y ∈ Ω, ‖g y‖ ≤ C)
    (hint : IntegrableOn (fun y ↦ algebraMap ℝ 𝕜 (p x y) * g y) Ω μ) :
    ‖stochasticKoopmanInt μ Ω p g x‖ ≤ C := by
  rw [stochasticKoopmanInt_def]
  calc
    ‖∫ y in Ω, algebraMap ℝ 𝕜 (p x y) * g y ∂μ‖
      ≤ ∫ y in Ω, ‖algebraMap ℝ 𝕜 (p x y) * g y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ω, p x y * C ∂μ := by
      refine setIntegral_mono_on hint.norm ((hp.integrable_on x hx).mul_const C) hΩ fun y hy ↦ ?_
      rw [norm_mul, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one,
        Real.norm_of_nonneg (hp.nonneg x hx y hy)]
      exact mul_le_mul_of_nonneg_left (hC y hy) (hp.nonneg x hx y hy)
    _ = (∫ y in Ω, p x y ∂μ) * C := integral_mul_const C _
    _ = C := by rw [hp.integral_eq_one x hx, one_mul]

/-- `L²` integrability of `(algebraMap ℝ 𝕜 (p x y)) * g y` on `Ω` for `g ∈ L²(Ω, μ)` when
`p x ∈ L²(Ω, μ)`. -/
theorem integrableOn_stochasticKoopmanInt_of_memLp {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure X} {Ω : Set X} {p : X → X → ℝ} {g : X → 𝕜} {x : X}
    (hp : MemLp (p x) 2 (μ.restrict Ω)) (hg : MemLp g 2 (μ.restrict Ω)) :
    IntegrableOn (fun y ↦ algebraMap ℝ 𝕜 (p x y) * g y) Ω μ := by
  have hmap : MemLp (fun y ↦ algebraMap ℝ 𝕜 (p x y)) 2 (μ.restrict Ω) := by
    simpa [Function.comp_def, RCLike.ofReal_alg, Algebra.algebraMap_eq_smul_one] using
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).comp_memLp' hp
  exact hmap.integrable_mul hg

/-- General measurable-space Perron–Frobenius pushforward (`root.tex:192`, pushed forward to next
state `y`): `perronFrobeniusInt μ Ω p ρ y = ∫ x in Ω, algebraMap ℝ 𝕜 (p x y) * ρ x ∂μ`. -/
@[expose] noncomputable def perronFrobeniusInt {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) (ρ : X → 𝕜) (y : X) : 𝕜 :=
  ∫ x in Ω, algebraMap ℝ 𝕜 (p x y) * ρ x ∂μ

/-- Definitional unfolding of `perronFrobeniusInt`. -/
theorem perronFrobeniusInt_def {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) (ρ : X → 𝕜) (y : X) :
    perronFrobeniusInt μ Ω p ρ y = ∫ x in Ω, algebraMap ℝ 𝕜 (p x y) * ρ x ∂μ := rfl

/-- Additivity of `perronFrobeniusInt` under `IntegrableOn` hypotheses. -/
theorem perronFrobeniusInt_add {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) {ρ₁ ρ₂ : X → 𝕜} (y : X)
    (h₁ : IntegrableOn (fun x ↦ algebraMap ℝ 𝕜 (p x y) * ρ₁ x) Ω μ)
    (h₂ : IntegrableOn (fun x ↦ algebraMap ℝ 𝕜 (p x y) * ρ₂ x) Ω μ) :
    perronFrobeniusInt μ Ω p (fun x ↦ ρ₁ x + ρ₂ x) y =
      perronFrobeniusInt μ Ω p ρ₁ y + perronFrobeniusInt μ Ω p ρ₂ y := by
  simp only [perronFrobeniusInt_def, mul_add]; exact integral_add h₁ h₂

/-- `𝕜`-scalar homogeneity of `perronFrobeniusInt`. -/
theorem perronFrobeniusInt_smul {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure X) (Ω : Set X) (p : X → X → ℝ) (c : 𝕜) (ρ : X → 𝕜) (y : X) :
    perronFrobeniusInt μ Ω p (fun x ↦ c * ρ x) y = c * perronFrobeniusInt μ Ω p ρ y := by
  simp only [perronFrobeniusInt_def]
  have hmul : (fun x ↦ algebraMap ℝ 𝕜 (p x y) * (c * ρ x)) =
      fun x ↦ c * (algebraMap ℝ 𝕜 (p x y) * ρ x) := by ext x; ring
  rw [hmul, integral_const_mul]

/-- Positivity preservation of real `perronFrobeniusInt` on measurable `Ω`. -/
theorem perronFrobeniusInt_nonneg {μ : Measure X} {Ω : Set X} (hΩ : MeasurableSet Ω)
    {p : X → X → ℝ} {ρ : X → ℝ} {y : X} (hp : ∀ x ∈ Ω, 0 ≤ p x y) (hρ : ∀ x ∈ Ω, 0 ≤ ρ x) :
    0 ≤ perronFrobeniusInt μ Ω p ρ y := by
  simp only [perronFrobeniusInt_def, Algebra.algebraMap_self, RingHom.id_apply]
  exact setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hp x hx) (hρ x hx)

/-- Exact Fubini pairing duality between `stochasticKoopmanInt` and its right adjoint
`perronFrobeniusInt` on `(X, μ)` over `Ω`:
`∫ x in Ω, ρ x * stochasticKoopmanInt μ Ω p g x ∂μ =
  ∫ y in Ω, perronFrobeniusInt μ Ω p ρ y * g y ∂μ`. -/
theorem integral_mul_stochasticKoopmanInt_eq_integral_perronFrobeniusInt_mul
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure X} [SFinite μ] (Ω : Set X) (p : X → X → ℝ)
    (ρ g : X → 𝕜)
    (hint : Integrable (fun z : X × X ↦ ρ z.1 * (algebraMap ℝ 𝕜 (p z.1 z.2) * g z.2))
      ((μ.restrict Ω).prod (μ.restrict Ω))) :
    ∫ x in Ω, ρ x * stochasticKoopmanInt μ Ω p g x ∂μ =
      ∫ y in Ω, perronFrobeniusInt μ Ω p ρ y * g y ∂μ := by
  simp only [stochasticKoopmanInt_def, perronFrobeniusInt_def]
  have hL : (fun x ↦ ρ x * ∫ y in Ω, algebraMap ℝ 𝕜 (p x y) * g y ∂μ) =
      fun x ↦ ∫ y in Ω, ρ x * (algebraMap ℝ 𝕜 (p x y) * g y) ∂μ := by
    ext x; rw [integral_const_mul]
  have hR : (fun y ↦ (∫ x in Ω, algebraMap ℝ 𝕜 (p x y) * ρ x ∂μ) * g y) =
      fun y ↦ ∫ x in Ω, ρ x * (algebraMap ℝ 𝕜 (p x y) * g y) ∂μ := by
    ext y; rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hL, hR]; exact integral_integral_swap hint

/-- Total-mass conservation of `perronFrobeniusInt` on measurable `Ω` when `IsTransitionDensity`
and joint product integrability hold. -/
theorem integral_perronFrobeniusInt {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure X} [SFinite μ] {Ω : Set X} (hΩ : MeasurableSet Ω) {p : X → X → ℝ}
    (hp : IsTransitionDensity μ Ω p) (ρ : X → 𝕜)
    (hint : Integrable (fun z : X × X ↦ ρ z.1 * (algebraMap ℝ 𝕜 (p z.1 z.2) * (1 : 𝕜)))
      ((μ.restrict Ω).prod (μ.restrict Ω))) :
    ∫ y in Ω, perronFrobeniusInt μ Ω p ρ y ∂μ = ∫ x in Ω, ρ x ∂μ := by
  have hdual := integral_mul_stochasticKoopmanInt_eq_integral_perronFrobeniusInt_mul
    Ω p ρ (fun _ ↦ (1 : 𝕜)) hint
  simp only [mul_one] at hdual
  rw [← hdual]
  exact setIntegral_congr_fun hΩ fun x hx ↦ by
    rw [stochasticKoopmanInt_const hp (1 : 𝕜) hx, mul_one]

/-- Markov-kernel stochastic Koopman operator `(stochasticKoopmanKernel κ g) x = ∫ y, g y ∂(κ x)`
expressing `E[g(F(X)) | X = x]` for any `Kernel X X` (`root.tex:188-191`, Eq. (1)). -/
@[expose] noncomputable def stochasticKoopmanKernel
    {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (κ : ProbabilityTheory.Kernel X X) (g : X → 𝕜) (x : X) : 𝕜 :=
  ∫ y, g y ∂(κ x)

/-- Definitional unfolding of `stochasticKoopmanKernel`. -/
theorem stochasticKoopmanKernel_def {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (κ : ProbabilityTheory.Kernel X X) (g : X → 𝕜) (x : X) :
    stochasticKoopmanKernel κ g x = ∫ y, g y ∂(κ x) := rfl

/-- A Markov kernel preserves constant observables `x ↦ c`. -/
theorem stochasticKoopmanKernel_const {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    [CompleteSpace 𝕜] (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    (c : 𝕜) (x : X) :
    stochasticKoopmanKernel κ (fun _ ↦ c) x = c := by
  rw [stochasticKoopmanKernel_def, integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Pointwise bound `‖stochasticKoopmanKernel κ g x‖ ≤ C` for a Markov kernel when `‖g y‖ ≤ C`. -/
theorem norm_stochasticKoopmanKernel_apply_le {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {g : X → 𝕜} (x : X) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    ‖stochasticKoopmanKernel κ g x‖ ≤ C := by
  rw [stochasticKoopmanKernel_def]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hC)).trans_eq (by simp)

/-- Coincidence between `stochasticKoopmanKernel` and `stochasticKoopmanInt` when `κ x` has
density `p x ·` with respect to `μ.restrict Ω`. -/
theorem stochasticKoopmanKernel_withDensity_eq {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure X} {Ω : Set X} {p : X → X → ℝ}
    (κ : ProbabilityTheory.Kernel X X) (x : X)
    (hp_meas : Measurable (p x)) (hp_nonneg : ∀ y, 0 ≤ p x y)
    (hκ : κ x = (μ.restrict Ω).withDensity (fun y ↦ ENNReal.ofReal (p x y)))
    (g : X → 𝕜) :
    stochasticKoopmanKernel κ g x = stochasticKoopmanInt μ Ω p g x := by
  rw [stochasticKoopmanKernel_def, hκ, stochasticKoopmanInt_def,
    integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal hp_meas)
      (Eventually.of_forall fun y ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hp_nonneg y), Algebra.smul_def]

end MeasurableState

section FiniteState

variable {S : Type*} [Fintype S]

/-- Row-stochastic Markov transition matrix predicate on a finite state space `S`. -/
structure IsTransitionMatrix (P : Matrix S S ℝ) : Prop where
  /-- Nonnegativity of transition probabilities `P x y`. -/
  nonneg : ∀ x y, 0 ≤ P x y
  /-- Row-sum normalization `∑ y, P x y = 1`. -/
  row_sum : ∀ x, ∑ y, P x y = 1

/-- Characterization of `IsTransitionMatrix` by entrywise nonnegativity and unit row sums. -/
theorem isTransitionMatrix_iff (P : Matrix S S ℝ) :
    IsTransitionMatrix P ↔ (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1) :=
  ⟨fun h ↦ ⟨h.nonneg, h.row_sum⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The identity matrix on a finite state space is a Markov transition matrix. -/
theorem isTransitionMatrix_one [DecidableEq S] : IsTransitionMatrix (1 : Matrix S S ℝ) where
  nonneg x y := by by_cases h : x = y <;> simp [Matrix.one_apply, h]
  row_sum x := by simp [Matrix.one_apply]

/-- The product of two Markov transition matrices is a Markov transition matrix. -/
theorem IsTransitionMatrix.mul {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q) :
    IsTransitionMatrix (P * Q) where
  nonneg x z := Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP.nonneg x y) (hQ.nonneg y z)
  row_sum x := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.row_sum, mul_one]
    exact hP.row_sum x

/-- Every nonnegative matrix power `P ^ t` of a Markov transition matrix is a transition matrix. -/
theorem IsTransitionMatrix.pow [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (t : ℕ) : IsTransitionMatrix (P ^ t) := by
  induction t with
  | zero => exact isTransitionMatrix_one
  | succ t ih => rw [pow_succ]; exact ih.mul hP

/-- Finite-state stochastic Koopman operator `(stochasticKoopmanMat P g) x = ∑ y, P x y * g y`. -/
@[expose] def stochasticKoopmanMat (P : Matrix S S ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun g x := ∑ y, P x y * g y
  map_add' g₁ g₂ := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c g := by ext x; simp [Finset.mul_sum, mul_left_comm]

/-- Definitional unfolding of `stochasticKoopmanMat`. -/
lemma stochasticKoopmanMat_def (P : Matrix S S ℝ) (g : S → ℝ) :
    stochasticKoopmanMat P g = fun x ↦ ∑ y, P x y * g y := rfl

/-- Pointwise evaluation of `stochasticKoopmanMat P g` at state `x`. -/
@[simp, grind =]
lemma stochasticKoopmanMat_apply (P : Matrix S S ℝ) (g : S → ℝ) (x : S) :
    stochasticKoopmanMat P g x = ∑ y, P x y * g y := rfl

/-- Matrix-vector product form `stochasticKoopmanMat P g = P *ᵥ g`. -/
theorem stochasticKoopmanMat_eq_mulVec (P : Matrix S S ℝ) (g : S → ℝ) :
    stochasticKoopmanMat P g = P *ᵥ g := rfl

/-- `stochasticKoopmanMat P` preserves constant observables when `IsTransitionMatrix P`. -/
theorem stochasticKoopmanMat_const {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (c : ℝ) :
    stochasticKoopmanMat P (fun _ ↦ c) = fun _ ↦ c := by
  ext x; rw [stochasticKoopmanMat_apply, ← Finset.sum_mul, hP.row_sum x, one_mul]

/-- `stochasticKoopmanMat P` fixes the unit observable `1` when `IsTransitionMatrix P`. -/
@[simp]
theorem stochasticKoopmanMat_one {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) :
    stochasticKoopmanMat P 1 = 1 :=
  stochasticKoopmanMat_const hP 1

/-- Order monotonicity of `stochasticKoopmanMat P` for a Markov transition matrix `P`. -/
theorem stochasticKoopmanMat_mono {P : Matrix S S ℝ} (hP : IsTransitionMatrix P)
    {g₁ g₂ : S → ℝ} (hg : g₁ ≤ g₂) :
    stochasticKoopmanMat P g₁ ≤ stochasticKoopmanMat P g₂ := fun x ↦
  Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hg y) (hP.nonneg x y)

/-- Positivity preservation of `stochasticKoopmanMat P` for a Markov transition matrix `P`. -/
theorem stochasticKoopmanMat_nonneg {P : Matrix S S ℝ} (hP : IsTransitionMatrix P)
    {g : S → ℝ} (hg : 0 ≤ g) : 0 ≤ stochasticKoopmanMat P g := fun x ↦
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP.nonneg x y) (hg y)

/-- Pointwise bound `|stochasticKoopmanMat P g x| ≤ ‖g‖` in the sup norm on `S → ℝ`. -/
theorem abs_stochasticKoopmanMat_apply_le {P : Matrix S S ℝ} (hP : IsTransitionMatrix P)
    (g : S → ℝ) (x : S) :
    |stochasticKoopmanMat P g x| ≤ ‖g‖ := by
  calc
    |∑ y, P x y * g y| ≤ ∑ y, |P x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, P x y * |g y| :=
      Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hP.nonneg x y)]
    _ ≤ ∑ y, P x y * ‖g‖ := Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm g y) (hP.nonneg x y)
    _ = (∑ y, P x y) * ‖g‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖g‖ := by rw [hP.row_sum x, one_mul]

/-- Sup-norm contractivity `‖stochasticKoopmanMat P g‖ ≤ ‖g‖` on `S → ℝ`. -/
theorem norm_stochasticKoopmanMat_le {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (g : S → ℝ) :
    ‖stochasticKoopmanMat P g‖ ≤ ‖g‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg g)]
  exact fun x ↦ by rw [Real.norm_eq_abs]; exact abs_stochasticKoopmanMat_apply_le hP g x

/-- Multi-step iterate law `(stochasticKoopmanMat P ^ t) g x = ∑ y, (P ^ t) x y * g y`. -/
theorem stochasticKoopmanMat_pow_apply [DecidableEq S] (P : Matrix S S ℝ) (t : ℕ) (g : S → ℝ)
    (x : S) :
    (stochasticKoopmanMat P ^ t) g x = ∑ y, (P ^ t) x y * g y := by
  have hvec : ∀ k : ℕ, (stochasticKoopmanMat P ^ k) g = (P ^ k) *ᵥ g := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, stochasticKoopmanMat_eq_mulVec,
        Matrix.mulVec_mulVec, ← pow_succ']
  rw [hvec t, Matrix.mulVec, dotProduct]

/-- Finite-state Perron–Frobenius pushforward `(perronFrobeniusMat P ρ) y = ∑ x, P x y * ρ x`. -/
@[expose] def perronFrobeniusMat (P : Matrix S S ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun ρ y := ∑ x, P x y * ρ x
  map_add' ρ₁ ρ₂ := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ρ := by ext y; simp [Finset.mul_sum, mul_left_comm]

/-- Definitional unfolding of `perronFrobeniusMat`. -/
lemma perronFrobeniusMat_def (P : Matrix S S ℝ) (ρ : S → ℝ) :
    perronFrobeniusMat P ρ = fun y ↦ ∑ x, P x y * ρ x := rfl

/-- Pointwise evaluation of `perronFrobeniusMat P ρ` at state `y`. -/
@[simp, grind =]
lemma perronFrobeniusMat_apply (P : Matrix S S ℝ) (ρ : S → ℝ) (y : S) :
    perronFrobeniusMat P ρ y = ∑ x, P x y * ρ x := rfl

/-- Transpose matrix-vector product form `perronFrobeniusMat P ρ = Pᵀ *ᵥ ρ`. -/
theorem perronFrobeniusMat_eq_transpose_mulVec (P : Matrix S S ℝ) (ρ : S → ℝ) :
    perronFrobeniusMat P ρ = Pᵀ *ᵥ ρ := rfl

/-- Exact pairing duality between `stochasticKoopmanMat P` and its right adjoint
`perronFrobeniusMat P`:
`∑ x, ρ x * stochasticKoopmanMat P g x = ∑ y, perronFrobeniusMat P ρ y * g y`. -/
theorem sum_mul_stochasticKoopmanMat_eq_sum_perronFrobeniusMat_mul (P : Matrix S S ℝ)
    (ρ g : S → ℝ) :
    ∑ x, ρ x * stochasticKoopmanMat P g x = ∑ y, perronFrobeniusMat P ρ y * g y := by
  simp only [stochasticKoopmanMat_apply, perronFrobeniusMat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Total mass conservation of `perronFrobeniusMat P` when `IsTransitionMatrix P`. -/
theorem sum_perronFrobeniusMat {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (ρ : S → ℝ) :
    ∑ y, perronFrobeniusMat P ρ y = ∑ x, ρ x := by
  have hdual := sum_mul_stochasticKoopmanMat_eq_sum_perronFrobeniusMat_mul P ρ 1
  have h1 : ∀ x : S, stochasticKoopmanMat P 1 x = 1 := fun x ↦ by
    rw [stochasticKoopmanMat_one hP, Pi.one_apply]
  simpa [h1] using hdual.symm

/-- Multi-step iterate law `(perronFrobeniusMat P ^ t) ρ y = ∑ x, (P ^ t) x y * ρ x`. -/
theorem perronFrobeniusMat_pow_apply [DecidableEq S] (P : Matrix S S ℝ) (t : ℕ) (ρ : S → ℝ)
    (y : S) :
    (perronFrobeniusMat P ^ t) ρ y = ∑ x, (P ^ t) x y * ρ x := by
  have hvec : ∀ k : ℕ, (perronFrobeniusMat P ^ k) ρ = (P ^ k)ᵀ *ᵥ ρ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, perronFrobeniusMat_eq_transpose_mulVec,
        Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← pow_succ]
  rw [hvec t, Matrix.mulVec, dotProduct]; rfl

end FiniteState

/-- Transition matrix induced on `S` by a random map `f : Ω → S → S` over `(Ω, μ)`. -/
@[expose] noncomputable def transitionMatrixOfRandomMap {Ω S : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DecidableEq S] (μ : MeasureTheory.Measure Ω) (f : Ω → S → S) :
    Matrix S S ℝ :=
  Matrix.of fun x y ↦ ∑ ω, if f ω x = y then μ.real {ω} else 0

/-- Entry formula for `transitionMatrixOfRandomMap`. -/
@[simp, grind =]
lemma transitionMatrixOfRandomMap_apply {Ω S : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DecidableEq S] (μ : MeasureTheory.Measure Ω) (f : Ω → S → S) (x y : S) :
    transitionMatrixOfRandomMap μ f x y = ∑ ω, if f ω x = y then μ.real {ω} else 0 := rfl

/-- Any random map `f : Ω → S → S` on a finite probability space `(Ω, μ)` induces a Markov
transition matrix `transitionMatrixOfRandomMap μ f`. -/
theorem isTransitionMatrix_transitionMatrixOfRandomMap {Ω S : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype S] [DecidableEq S]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → S → S) :
    IsTransitionMatrix (transitionMatrixOfRandomMap μ f) where
  nonneg x y := Finset.sum_nonneg fun ω _ ↦ by
    split_ifs <;> [exact MeasureTheory.measureReal_nonneg; exact le_rfl]
  row_sum x := by
    simp only [transitionMatrixOfRandomMap_apply]; rw [Finset.sum_comm]
    simp_rw [fun ω : Ω ↦ (by simp : (∑ y : S, if f ω x = y then μ.real {ω} else 0) = μ.real {ω})]
    rw [(by simp [MeasureTheory.sum_measureReal_singleton] :
      (∑ ω : Ω, μ.real {ω}) = μ.real Set.univ), MeasureTheory.probReal_univ]

/-- Bridge between `MeasureTheory.stochasticKoopman` and `stochasticKoopmanMat` on a finite
discrete state space `S` driven by a random map `f : Ω → S → S` on a finite probability space. -/
theorem stochasticKoopman_eq_stochasticKoopmanMat {Ω S : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace S] [DiscreteTopology S]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → S → S)
    (φ : S →ᵇ ℝ) (x : S) :
    MeasureTheory.stochasticKoopman μ f (fun _ ↦ continuous_of_discreteTopology)
        (fun _ ↦ measurable_of_countable _) φ x =
      stochasticKoopmanMat (transitionMatrixOfRandomMap μ f) φ x := by
  rw [MeasureTheory.stochasticKoopman_apply,
    MeasureTheory.integral_fintype (hf := MeasureTheory.Integrable.of_finite),
    stochasticKoopmanMat_apply]
  simp only [transitionMatrixOfRandomMap_apply, Finset.sum_mul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ by simp

/-- Concrete asymmetric two-state Markov transition matrix on `Fin 2` with transition probabilities
`P 0 0 = 3/4`, `P 0 1 = 1/4`, `P 1 0 = 1/2`, `P 1 1 = 1/2`. -/
@[expose] noncomputable def twoStateMarkovMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (3 / 4 : ℝ) else 1 / 4) else (1 / 2 : ℝ)

/-- Witness verifying `IsTransitionMatrix twoStateMarkovMat`, stationary distribution `(2/3, 1/3)`,
and strict asymmetry between `stochasticKoopmanMat` and `perronFrobeniusMat`. -/
theorem twoStateMarkovMat_witness :
    IsTransitionMatrix twoStateMarkovMat ∧
      perronFrobeniusMat twoStateMarkovMat (![(2 / 3 : ℝ), 1 / 3]) = ![(2 / 3 : ℝ), 1 / 3] ∧
      stochasticKoopmanMat twoStateMarkovMat (![(1 : ℝ), 0]) 1 ≠
        perronFrobeniusMat twoStateMarkovMat (![(1 : ℝ), 0]) 1 := by
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [twoStateMarkovMat]; norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two, twoStateMarkovMat]; norm_num
  · ext j; fin_cases j <;> simp [Fin.sum_univ_two, twoStateMarkovMat] <;> norm_num
  · simp [Fin.sum_univ_two, twoStateMarkovMat]

section BridgesAndMeasurableWitness

/-- On a finite discrete state space `S` with counting measure `Measure.count`,
`stochasticKoopmanInt` specializes to `stochasticKoopmanMat`. -/
theorem stochasticKoopmanInt_count_eq_stochasticKoopmanMat {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (P : Matrix S S ℝ) (g : S → ℝ) (x : S) :
    stochasticKoopmanInt Measure.count Set.univ P g x = stochasticKoopmanMat P g x := by
  change ∫ y in Set.univ, P x y * g y ∂Measure.count = ∑ y, P x y * g y
  rw [setIntegral_univ, integral_count]

/-- On a finite discrete state space `S` with counting measure `Measure.count`,
`perronFrobeniusInt` specializes to `perronFrobeniusMat`. -/
theorem perronFrobeniusInt_count_eq_perronFrobeniusMat {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (P : Matrix S S ℝ) (ρ : S → ℝ) (y : S) :
    perronFrobeniusInt Measure.count Set.univ P ρ y = perronFrobeniusMat P ρ y := by
  change ∫ x in Set.univ, P x y * ρ x ∂Measure.count = ∑ x, P x y * ρ x
  rw [setIntegral_univ, integral_count]

/-- Asymmetric continuous-space Markov transition density on `Ω = [0, 1] ⊆ ℝ`:
`p(y | x) = (1 - x) * (2 * y) + x * (2 * (1 - y))` on `[0, 1] × [0, 1]`. -/
@[expose] noncomputable def unitIntervalTransitionDensity (x y : ℝ) : ℝ :=
  (1 - x) * (2 * y) + x * (2 * (1 - y))

/-- Witness verifying `IsTransitionDensity volume (Icc 0 1) unitIntervalTransitionDensity`,
non-constancy of `stochasticKoopmanInt` (`2/3 ≠ 1/3`), and exact Fubini duality on `[0, 1]`. -/
theorem unitIntervalTransitionDensity_witness :
    IsTransitionDensity volume (Icc (0 : ℝ) 1) unitIntervalTransitionDensity ∧
      stochasticKoopmanInt volume (Icc (0 : ℝ) 1) unitIntervalTransitionDensity (fun y ↦ y) 0 =
        (2 / 3 : ℝ) ∧
      stochasticKoopmanInt volume (Icc (0 : ℝ) 1) unitIntervalTransitionDensity (fun y ↦ y) 1 =
        (1 / 3 : ℝ) ∧
      ∫ x in Icc (0 : ℝ) 1, x *
          stochasticKoopmanInt volume (Icc (0 : ℝ) 1) unitIntervalTransitionDensity
            (fun y ↦ y) x =
        ∫ y in Icc (0 : ℝ) 1,
          perronFrobeniusInt volume (Icc (0 : ℝ) 1) unitIntervalTransitionDensity
            (fun x ↦ x) y * y := by
  have hInt : ∀ a b c : ℝ,
      ∫ y in Icc (0 : ℝ) 1, (a * y ^ 2 + b * y + c) = a / 3 + b / 2 + c := fun a b c ↦ by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ a / 3 * t ^ 3 + b / 2 * t ^ 2 + c * t)
          (a * y ^ 2 + b * y + c) y := fun y _ ↦ by
      have hd := ((((hasDerivAt_id y).fun_pow 3).const_mul (a / 3)).add
        (((hasDerivAt_id y).fun_pow 2).const_mul (b / 2))).add ((hasDerivAt_id y).const_mul c)
      convert hd using 1
      · ext t; simp
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun x hx y hy ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · simp only [mem_Icc] at hx hy; unfold unitIntervalTransitionDensity
      nlinarith [hx.1, hx.2, hy.1, hy.2]
    · exact ((by unfold unitIntervalTransitionDensity; fun_prop :
        Continuous (unitIntervalTransitionDensity x)).continuousOn).integrableOn_Icc
    · have heq : unitIntervalTransitionDensity x = fun y ↦ 0 * y ^ 2 + (2 - 4 * x) * y + 2 * x := by
        ext y; unfold unitIntervalTransitionDensity; ring
      rw [heq, hInt]; ring
  · have heq : (fun y ↦ algebraMap ℝ ℝ (unitIntervalTransitionDensity 0 y) * y) =
        fun y ↦ 2 * y ^ 2 + 0 * y + 0 := by ext y; simp [unitIntervalTransitionDensity]; ring
    rw [stochasticKoopmanInt_def, heq, hInt]; norm_num
  · have heq : (fun y ↦ algebraMap ℝ ℝ (unitIntervalTransitionDensity 1 y) * y) =
        fun y ↦ (-2) * y ^ 2 + 2 * y + 0 := by ext y; simp [unitIntervalTransitionDensity]; ring
    rw [stochasticKoopmanInt_def, heq, hInt]; norm_num
  · refine integral_mul_stochasticKoopmanInt_eq_integral_perronFrobeniusInt_mul
      (Icc (0 : ℝ) 1) unitIntervalTransitionDensity (fun x ↦ x) (fun y ↦ y) ?_
    have hcont : Continuous fun z : ℝ × ℝ ↦
        z.1 * (unitIntervalTransitionDensity z.1 z.2 * z.2) := by
      unfold unitIntervalTransitionDensity; fun_prop
    simpa [IntegrableOn, Measure.prod_restrict] using
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end BridgesAndMeasurableWitness

end StochasticTransfer

/-! ### 3. Observable Dictionaries, Cross-Covariances, and Regularized DMD/EDMD -/

section CrossCovarianceDMD

section SampleCov

variable {M ι : Type*} [Fintype ι] {d : ℕ}

/-- Weighted sample cross-covariance matrix `∑ i, w i • vecMulVec (Φ (x i)) (Ψ (y i))`. -/
@[expose] def crossCovMat (w : ι → ℝ) (Φ Ψ : M → (Fin d → ℝ)) (x y : ι → M) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, w i • Matrix.vecMulVec (Φ (x i)) (Ψ (y i))

/-- Definitional unfolding of `crossCovMat`. -/
lemma crossCovMat_def (w : ι → ℝ) (Φ Ψ : M → (Fin d → ℝ)) (x y : ι → M) :
    crossCovMat w Φ Ψ x y = ∑ i, w i • Matrix.vecMulVec (Φ (x i)) (Ψ (y i)) := rfl

/-- Entrywise formula `(crossCovMat w Φ Ψ x y) j k = ∑ i, w i * Φ (x i) j * Ψ (y i) k`. -/
@[simp, grind =]
lemma crossCovMat_apply (w : ι → ℝ) (Φ Ψ : M → (Fin d → ℝ)) (x y : ι → M) (j k : Fin d) :
    crossCovMat w Φ Ψ x y j k = ∑ i, w i * Φ (x i) j * Ψ (y i) k := by
  simp [crossCovMat_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Transposing `crossCovMat w Φ Ψ x y` swaps `(Φ, x)` and `(Ψ, y)`. -/
theorem crossCovMat_transpose (w : ι → ℝ) (Φ Ψ : M → (Fin d → ℝ)) (x y : ι → M) :
    (crossCovMat w Φ Ψ x y)ᵀ = crossCovMat w Ψ Φ y x := by
  ext j k; simp [mul_left_comm, mul_comm]

/-- The auto-covariance Gramian `C_XX := crossCovMat w Φ Φ x x` is symmetric. -/
theorem crossCovMat_self_isSymm (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M) :
    (crossCovMat w Φ Φ x x).IsSymm :=
  crossCovMat_transpose w Φ Φ x x

/-- Quadratic form identity `v ⬝ᵥ (crossCovMat w Φ Φ x x *ᵥ v) = ∑ i, w i * (Φ (x i) ⬝ᵥ v) ^ 2`. -/
theorem dotProduct_mulVec_crossCovMat_self (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M)
    (v : Fin d → ℝ) :
    v ⬝ᵥ (crossCovMat w Φ Φ x x *ᵥ v) = ∑ i, w i * (Φ (x i) ⬝ᵥ v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, crossCovMat_apply, Finset.mul_sum, Finset.sum_mul, sq]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 :
      (∑ j : Fin d, ∑ k : Fin d, v j * (w i * Φ (x i) j * Φ (x i) k * v k)) =
        ∑ j : Fin d, (w i * (Φ (x i) j * v j)) * ∑ k : Fin d, Φ (x i) k * v k :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 :
      (∑ j : Fin d, w i * (Φ (x i) j * v j)) = w i * ∑ j : Fin d, Φ (x i) j * v j :=
    (Finset.mul_sum Finset.univ (fun j ↦ Φ (x i) j * v j) (w i)).symm
  rw [h1, ← Finset.sum_mul, h2]; simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- For nonnegative weights `w i ≥ 0`, `crossCovMat w Φ Φ x x` is positive semidefinite. -/
theorem crossCovMat_self_posSemidef {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (Φ : M → (Fin d → ℝ))
    (x : ι → M) :
    (crossCovMat w Φ Φ x x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨crossCovMat_self_isSymm w Φ x, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_crossCovMat_self]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- When `Φ (F z) = K *ᵥ Φ z`, `crossCovMat w Φ Φ (F ∘ x) x = K * crossCovMat w Φ Φ x x`. -/
theorem crossCovMat_future_past_eq_mul (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M) {F : M → M}
    {K : Matrix (Fin d) (Fin d) ℝ} (hlin : ∀ z, Φ (F z) = K *ᵥ Φ z) :
    crossCovMat w Φ Φ (fun i ↦ F (x i)) x = K * crossCovMat w Φ Φ x x := by
  ext j k
  simp only [crossCovMat_apply, hlin, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- When `Φ (F z) = K *ᵥ Φ z`, `crossCovMat w Φ Φ x (F ∘ x) = crossCovMat w Φ Φ x x * Kᵀ`. -/
theorem crossCovMat_past_future_eq_mul_transpose (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M)
    {F : M → M} {K : Matrix (Fin d) (Fin d) ℝ} (hlin : ∀ z, Φ (F z) = K *ᵥ Φ z) :
    crossCovMat w Φ Φ x (fun i ↦ F (x i)) = crossCovMat w Φ Φ x x * Kᵀ := by
  rw [← crossCovMat_transpose w Φ Φ (fun i ↦ F (x i)) x,
    crossCovMat_future_past_eq_mul w Φ x hlin, Matrix.transpose_mul, crossCovMat_self_isSymm]

end SampleCov

/-- Empirical cross-covariance matrix with uniform snapshot weights `1 / N` on `Fin N`. -/
@[expose] noncomputable def empiricalCrossCovMat {M : Type*} {N d : ℕ}
    (Φ Ψ : M → (Fin d → ℝ)) (x y : Fin N → M) : Matrix (Fin d) (Fin d) ℝ :=
  crossCovMat (fun _ ↦ (N : ℝ)⁻¹) Φ Ψ x y

/-- Definitional unfolding of `empiricalCrossCovMat`. -/
lemma empiricalCrossCovMat_def {M : Type*} {N d : ℕ}
    (Φ Ψ : M → (Fin d → ℝ)) (x y : Fin N → M) :
    empiricalCrossCovMat Φ Ψ x y = crossCovMat (fun _ ↦ (N : ℝ)⁻¹) Φ Ψ x y := rfl

/-- The empirical auto-covariance matrix `empiricalCrossCovMat Φ Φ x x` is positive
semidefinite. -/
theorem empiricalCrossCovMat_self_posSemidef {M : Type*} {N d : ℕ}
    (Φ : M → (Fin d → ℝ)) (x : Fin N → M) :
    (empiricalCrossCovMat Φ Φ x x).PosSemidef :=
  crossCovMat_self_posSemidef (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N)) Φ x

section RegularizedEst

variable {d : ℕ}

/-- Tikhonov regularization `C + ε • 1` of any positive semidefinite `C` is positive definite
for `ε > 0`. -/
theorem posDef_add_smul_one_of_posSemidef {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (C + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hC (Matrix.PosDef.one.smul hε)

/-- Tikhonov regularization `C + ε • 1` of any positive semidefinite `C` is invertible (`IsUnit`)
for `ε > 0`. -/
theorem isUnit_add_smul_one_of_posSemidef {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (C + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  (posDef_add_smul_one_of_posSemidef hC hε).isUnit

/-- Regularized DMD/EDMD finite-dimensional Koopman matrix estimator `C_XY * (C_XX + ε • 1)⁻¹`. -/
@[expose] noncomputable def dmdKoopmanEst (C_XY C_XX : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  C_XY * (C_XX + ε • 1)⁻¹

/-- Definitional unfolding of `dmdKoopmanEst`. -/
lemma dmdKoopmanEst_def (C_XY C_XX : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    dmdKoopmanEst C_XY C_XX ε = C_XY * (C_XX + ε • 1)⁻¹ := rfl

/-- Regularized DMD/EDMD Perron–Frobenius matrix estimator `C_YX * (C_XX + ε • 1)⁻¹`. -/
@[expose] noncomputable def dmdPerronFrobeniusEst (C_YX C_XX : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  C_YX * (C_XX + ε • 1)⁻¹

/-- Definitional unfolding of `dmdPerronFrobeniusEst`. -/
lemma dmdPerronFrobeniusEst_def (C_YX C_XX : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    dmdPerronFrobeniusEst C_YX C_XX ε = C_YX * (C_XX + ε • 1)⁻¹ := rfl

/-- Exact ridge-regularized identity `dmdKoopmanEst C_XY C_XX ε = K - ε • (K * (C_XX + ε • 1)⁻¹)`
whenever `C_XY = K * C_XX` and `IsUnit (C_XX + ε • 1)`. -/
theorem dmdKoopmanEst_eq_of_eq_mul {C_XY C_XX K : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hXY : C_XY = K * C_XX) (hunit : IsUnit (C_XX + ε • 1)) :
    dmdKoopmanEst C_XY C_XX ε = K - ε • (K * (C_XX + ε • 1)⁻¹) := by
  have hdet : IsUnit (C_XX + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsplit : C_XX = (C_XX + ε • 1) - ε • 1 := by abel
  calc
    dmdKoopmanEst C_XY C_XX ε = (K * C_XX) * (C_XX + ε • 1)⁻¹ := by rw [dmdKoopmanEst_def, hXY]
    _ = K * (((C_XX + ε • 1) - ε • 1) * (C_XX + ε • 1)⁻¹) := by
      rw [Matrix.mul_assoc]; nth_rw 1 [hsplit]
    _ = K * ((C_XX + ε • 1) * (C_XX + ε • 1)⁻¹ - (ε • 1) * (C_XX + ε • 1)⁻¹) := by
      rw [Matrix.sub_mul]
    _ = K * (1 - ε • (C_XX + ε • 1)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.smul_mul, Matrix.one_mul]
    _ = K - ε • (K * (C_XX + ε • 1)⁻¹) := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]

/-- Exact unregularized recovery `dmdKoopmanEst C_XY C_XX 0 = K` when `C_XY = K * C_XX` and
`IsUnit C_XX`. -/
theorem dmdKoopmanEst_zero_eq_of_eq_mul {C_XY C_XX K : Matrix (Fin d) (Fin d) ℝ}
    (hXY : C_XY = K * C_XX) (hunit : IsUnit C_XX) :
    dmdKoopmanEst C_XY C_XX 0 = K := by
  have h := dmdKoopmanEst_eq_of_eq_mul (ε := 0) hXY (by simpa using hunit)
  simpa using h

end RegularizedEst

/-- Exact ridge-regularized estimator formula on linear-invariant observables
`Φ (F x) = K *ᵥ Φ x` with nonnegative weights `w` and `ε > 0`. -/
theorem dmdKoopmanEst_eq_of_linear_observable {M ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (Φ : M → (Fin d → ℝ)) (x : ι → M) {F : M → M}
    {K : Matrix (Fin d) (Fin d) ℝ} (hlin : ∀ z, Φ (F z) = K *ᵥ Φ z) {ε : ℝ} (hε : 0 < ε) :
    let C_XX := crossCovMat w Φ Φ x x
    let C_YX := crossCovMat w Φ Φ (fun i ↦ F (x i)) x
    dmdKoopmanEst C_YX C_XX ε = K - ε • (K * (C_XX + ε • 1)⁻¹) :=
  dmdKoopmanEst_eq_of_eq_mul (crossCovMat_future_past_eq_mul w Φ x hlin)
    (isUnit_add_smul_one_of_posSemidef (crossCovMat_self_posSemidef hw Φ x) hε)

/-- Exact unregularized Koopman recovery `dmdKoopmanEst C_YX C_XX 0 = K` on linear-invariant
observables `Φ (F x) = K *ᵥ Φ x` when `IsUnit C_XX`. -/
theorem dmdKoopmanEst_zero_eq_of_linear_observable {M ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M) {F : M → M}
    {K : Matrix (Fin d) (Fin d) ℝ} (hlin : ∀ z, Φ (F z) = K *ᵥ Φ z)
    (hunit : IsUnit (crossCovMat w Φ Φ x x)) :
    dmdKoopmanEst (crossCovMat w Φ Φ (fun i ↦ F (x i)) x) (crossCovMat w Φ Φ x x) 0 = K :=
  dmdKoopmanEst_zero_eq_of_eq_mul (crossCovMat_future_past_eq_mul w Φ x hlin) hunit

/-- Concrete non-diagonal `2 × 2` linear dynamics matrix `[[2, 1], [0, 3]]` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def finTwoShearMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (2 : ℝ) else 1) else (if j = 0 then 0 else 3)

/-- Standard basis snapshot pair `x 0 = (1, 0)`, `x 1 = (0, 1)` in `Fin 2 → ℝ`. -/
@[expose] def finTwoBasisSnapshots : Fin 2 → (Fin 2 → ℝ)
  | 0 => ![1, 0]
  | 1 => ![0, 1]

/-- Concrete `Fin 2` witness demonstrating positive definiteness of `C_XX` and `C_XX + ε • 1`,
and exact recovery `dmdKoopmanEst C_YX C_XX 0 = finTwoShearMat` on `finTwoBasisSnapshots`. -/
theorem finTwoDmd_witness :
    let Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ finTwoShearMat *ᵥ v
    let C_XX := empiricalCrossCovMat Φ Φ finTwoBasisSnapshots finTwoBasisSnapshots
    let C_YX := empiricalCrossCovMat Φ Φ (fun i ↦ F (finTwoBasisSnapshots i)) finTwoBasisSnapshots
    C_XX = ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      C_XX.PosDef ∧
      IsUnit (C_XX + (1 / 2 : ℝ) • 1) ∧
      dmdKoopmanEst C_YX C_XX 0 = finTwoShearMat := by
  intro Φ F C_XX C_YX
  have hCXX : C_XX = ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C_XX, empiricalCrossCovMat_def, crossCovMat_apply, finTwoBasisSnapshots,
        Fin.sum_univ_two, Φ]
  have hPosDef : C_XX.PosDef := by rw [hCXX]; exact Matrix.PosDef.one.smul (by norm_num)
  exact ⟨hCXX, hPosDef, isUnit_add_smul_one_of_posSemidef hPosDef.posSemidef (by norm_num),
    dmdKoopmanEst_zero_eq_of_linear_observable _ Φ finTwoBasisSnapshots (fun _ ↦ rfl)
      hPosDef.isUnit⟩

end CrossCovarianceDMD

/-! ### 4. Frobenius Trace Kernel and Perron–Frobenius Binet–Cauchy Kernel -/

section DynamicalKernels

section TraceKernel

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Baseline Frobenius trace inner product `traceKernel A B = (Aᵀ * B).trace`. -/
@[expose] def traceKernel (A B : Matrix m n ℝ) : ℝ := (Aᵀ * B).trace

/-- Definitional unfolding of `traceKernel`. -/
lemma traceKernel_def (A B : Matrix m n ℝ) : traceKernel A B = (Aᵀ * B).trace := rfl

/-- Double-sum entry expansion `traceKernel A B = ∑ i, ∑ j, A i j * B i j`. -/
theorem traceKernel_eq_sum (A B : Matrix m n ℝ) :
    traceKernel A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [traceKernel_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Symmetry `traceKernel A B = traceKernel B A`. -/
theorem traceKernel_symm (A B : Matrix m n ℝ) : traceKernel A B = traceKernel B A := by
  simp only [traceKernel_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Left additivity of `traceKernel`. -/
theorem traceKernel_add_left (A₁ A₂ B : Matrix m n ℝ) :
    traceKernel (A₁ + A₂) B = traceKernel A₁ B + traceKernel A₂ B := by
  simp [traceKernel_def, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

/-- Right additivity of `traceKernel`. -/
theorem traceKernel_add_right (A B₁ B₂ : Matrix m n ℝ) :
    traceKernel A (B₁ + B₂) = traceKernel A B₁ + traceKernel A B₂ := by
  simp [traceKernel_def, Matrix.mul_add, Matrix.trace_add]

/-- Left scalar homogeneity of `traceKernel`. -/
theorem traceKernel_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    traceKernel (c • A) B = c * traceKernel A B := by
  simp [traceKernel_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- Right scalar homogeneity of `traceKernel`. -/
theorem traceKernel_smul_right (c : ℝ) (A B : Matrix m n ℝ) :
    traceKernel A (c • B) = c * traceKernel A B := by
  simp [traceKernel_def, Matrix.mul_smul, Matrix.trace_smul]

/-- Nonnegativity of `traceKernel A A`. -/
theorem traceKernel_self_nonneg (A : Matrix m n ℝ) : 0 ≤ traceKernel A A := by
  rw [traceKernel_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-- Positive definiteness characterization: `traceKernel A A = 0 ↔ A = 0`. -/
theorem traceKernel_self_eq_zero_iff (A : Matrix m n ℝ) : traceKernel A A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, traceKernel_def]⟩
  rw [traceKernel_eq_sum] at h
  have hrow : ∀ i ∈ (Finset.univ : Finset m), (∑ j : n, A i j * A i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _).mp h
  ext i j
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg _).mp
    (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j))

/-- Strict positivity `0 < traceKernel A A ↔ A ≠ 0`. -/
theorem traceKernel_self_pos_iff (A : Matrix m n ℝ) : 0 < traceKernel A A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]; simp [traceKernel_self_nonneg, traceKernel_self_eq_zero_iff]

/-- Cauchy–Schwarz inequality `(traceKernel A B) ^ 2 ≤ traceKernel A A * traceKernel B B`. -/
theorem traceKernel_sq_le (A B : Matrix m n ℝ) :
    (traceKernel A B) ^ 2 ≤ traceKernel A A * traceKernel B B := by
  have h : ∀ X Y : Matrix m n ℝ, traceKernel X Y = ∑ p : m × n, X p.1 p.2 * Y p.1 p.2 :=
    fun X Y ↦ by rw [traceKernel_eq_sum, Fintype.sum_prod_type]
  rw [h A B, h A A, h B B]; simp only [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : m × n ↦ A p.1 p.2) _

end TraceKernel

/-- Horizon-`T` trajectory cross-Gram matrix
`∑ t ∈ Finset.range T, (L₁ * P₁ ^ t * I₁)ᵀ * (L₂ * P₂ ^ t * I₂)` appearing inside the
Ishikawa–Fujii–Hashimoto–Kawahara Perron–Frobenius Binet–Cauchy kernel. -/
@[expose] def pfCrossGram (T : ℕ) {n d₁ d₂ p : ℕ}
    (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
    (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ t ∈ Finset.range T, (L₁ * P₁ ^ t * I₁)ᵀ * (L₂ * P₂ ^ t * I₂)

/-- Definitional unfolding of `pfCrossGram`. -/
lemma pfCrossGram_def (T : ℕ) {n d₁ d₂ p : ℕ}
    (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
    (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ) :
    pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂ =
      ∑ t ∈ Finset.range T, (L₁ * P₁ ^ t * I₁)ᵀ * (L₂ * P₂ ^ t * I₂) := rfl

/-- Finite-dimensional Perron–Frobenius Binet–Cauchy kernel of exterior order `m` and horizon `T`:
`Tr(⋀^m ∑_{t=0}^{T-1} (L₁ P₁^t I₁)ᵀ (L₂ P₂^t I₂))`, formalized via `Matrix.compound m`. -/
@[expose] noncomputable def pfBinetCauchyKernel (m T : ℕ) {n d₁ d₂ p : ℕ}
    (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
    (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ) : ℝ :=
  (Matrix.compound m (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂)).trace

/-- Definitional unfolding of `pfBinetCauchyKernel`. -/
lemma pfBinetCauchyKernel_def (m T : ℕ) {n d₁ d₂ p : ℕ}
    (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
    (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ) :
    pfBinetCauchyKernel m T L₁ P₁ I₁ L₂ P₂ I₂ =
      (Matrix.compound m (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂)).trace := rfl

section BinetCauchy

variable {n d₁ d₂ p : ℕ}
  (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
  (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
  (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ)

/-- Transposing `pfCrossGram` swaps `(L₁, P₁, I₁)` and `(L₂, P₂, I₂)`. -/
theorem pfCrossGram_transpose (T : ℕ) :
    (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂)ᵀ = pfCrossGram T L₂ P₂ I₂ L₁ P₁ I₁ := by
  simp only [pfCrossGram_def, Matrix.transpose_sum, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Principal-minor expansion of `pfBinetCauchyKernel` as the sum of all `m × m` principal minors
of `pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂`. -/
theorem pfBinetCauchyKernel_eq_sum_principalMinor (m T : ℕ) :
    pfBinetCauchyKernel m T L₁ P₁ I₁ L₂ P₂ I₂ =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂).principalMinor s :=
  Matrix.trace_compound_eq_sum_principalMinor m _

/-- Symmetry of `pfBinetCauchyKernel` under swapping `(L₁, P₁, I₁)` and `(L₂, P₂, I₂)`. -/
theorem pfBinetCauchyKernel_symm (m T : ℕ) :
    pfBinetCauchyKernel m T L₁ P₁ I₁ L₂ P₂ I₂ =
      pfBinetCauchyKernel m T L₂ P₂ I₂ L₁ P₁ I₁ := by
  rw [pfBinetCauchyKernel_def, pfBinetCauchyKernel_def, ← pfCrossGram_transpose,
    Matrix.compound_transpose, Matrix.trace_transpose]

/-- Order-`0` normalization `pfBinetCauchyKernel 0 T L₁ P₁ I₁ L₂ P₂ I₂ = 1`. -/
theorem pfBinetCauchyKernel_zero_order (T : ℕ) :
    pfBinetCauchyKernel 0 T L₁ P₁ I₁ L₂ P₂ I₂ = 1 := by
  rw [pfBinetCauchyKernel_eq_sum_principalMinor, Finset.powersetCard_zero, Finset.sum_singleton]
  simp [Matrix.principalMinor_def]

/-- Order-`1` reduction of `pfBinetCauchyKernel` to the cumulative Frobenius trace kernel. -/
theorem pfBinetCauchyKernel_one_order (T : ℕ) :
    pfBinetCauchyKernel 1 T L₁ P₁ I₁ L₂ P₂ I₂ =
      ∑ t ∈ Finset.range T, traceKernel (L₁ * P₁ ^ t * I₁) (L₂ * P₂ ^ t * I₂) := by
  have hsing : ∀ x : Fin n,
      (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂).principalMinor ({x} : Finset (Fin n)) =
        pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂ x x := fun x ↦ by
    rw [Matrix.principalMinor_def, Matrix.det_unique]
    have hdef : (default : ({x} : Finset (Fin n))) = ⟨x, Finset.mem_singleton_self x⟩ :=
      Subsingleton.elim _ _
    simp [hdef]
  rw [pfBinetCauchyKernel_eq_sum_principalMinor, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, hsing]
  simp only [pfCrossGram_def, traceKernel_def, Matrix.trace, Matrix.diag, Matrix.sum_apply]
  rw [Finset.sum_comm]

end BinetCauchy

/-- Nonnegativity of the diagonal self-kernel `pfBinetCauchyKernel m T L P I L P I ≥ 0`. -/
theorem pfBinetCauchyKernel_self_nonneg (m T : ℕ) {n d p : ℕ}
    (L : Matrix (Fin p) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (I : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ pfBinetCauchyKernel m T L P I L P I := by
  rw [pfBinetCauchyKernel_eq_sum_principalMinor]
  have hpsd : (pfCrossGram T L P I L P I).PosSemidef := by
    rw [pfCrossGram_def]
    refine Matrix.posSemidef_sum (Finset.range T) fun t _ ↦ ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (L * P ^ t * I)
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [Matrix.principalMinor_def]; exact (hpsd.submatrix (Subtype.val : s → Fin n)).det_nonneg

/-- Concrete `Fin 2` witness evaluating `pfBinetCauchyKernel` at order `m = 2`, horizon `T = 2`
for `P = finTwoShearMat` with identity embeddings `L = 1`, `I = 1`, yielding `51`. -/
theorem finTwoBinetCauchy_witness :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    pfBinetCauchyKernel 2 2 I₂ finTwoShearMat I₂ I₂ finTwoShearMat I₂ = 51 := by
  intro I₂
  let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
  rw [pfBinetCauchyKernel_eq_sum_principalMinor, hpow, Finset.sum_singleton,
    Matrix.principalMinor_def]
  change ((pfCrossGram 2 I₂ finTwoShearMat I₂ I₂ finTwoShearMat I₂).submatrix e e).det = 51
  rw [Matrix.det_submatrix_equiv_self e]
  have hgram : pfCrossGram 2 I₂ finTwoShearMat I₂ I₂ finTwoShearMat I₂ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (5 : ℝ) else 2) else (if j = 0 then 2 else 11) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pfCrossGram_def, Finset.sum_range_succ, finTwoShearMat, I₂, Matrix.mul_apply,
        Function.swap, Fin.sum_univ_two] <;> norm_num
  rw [hgram, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num

section HilbertBinetCauchy

variable {n : ℕ} {H₁ H₂ H_ob : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H_ob] [InnerProductSpace ℂ H_ob] [CompleteSpace H_ob]

/-- General complex Hilbert-space Perron–Frobenius cross-Gram operator (`root.tex:222-225`,
Eq. (4)): `∑ t ∈ range T, (L₁ ∘ P₁^t ∘ I₁)† ∘ (L₂ ∘ P₂^t ∘ I₂)` on `ℂ^n` for arbitrary
(possibly infinite-dimensional) complex inner product / Hilbert spaces `H₁`, `H₂`, and `H_ob`. -/
@[expose] noncomputable def pfCrossGramOp (T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  ∑ t ∈ Finset.range T,
    (L₁.comp ((P₁ ^ t).comp I₁)).adjoint.comp (L₂.comp ((P₂ ^ t).comp I₂))

/-- Definitional unfolding of `pfCrossGramOp`. -/
theorem pfCrossGramOp_def (T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    pfCrossGramOp T L₁ P₁ I₁ L₂ P₂ I₂ =
      ∑ t ∈ Finset.range T,
        (L₁.comp ((P₁ ^ t).comp I₁)).adjoint.comp (L₂.comp ((P₂ ^ t).comp I₂)) := rfl

/-- Taking the Hilbert-space adjoint of `pfCrossGramOp` swaps systems `1` and `2`. -/
theorem pfCrossGramOp_adjoint (T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    (pfCrossGramOp T L₁ P₁ I₁ L₂ P₂ I₂).adjoint = pfCrossGramOp T L₂ P₂ I₂ L₁ P₁ I₁ := by
  simp [pfCrossGramOp_def, map_sum, ContinuousLinearMap.adjoint_comp]

/-- Standard-basis `n × n` complex Gram matrix of `pfCrossGramOp`. -/
@[expose] noncomputable def pfCrossGramOpMat (T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    ∑ t ∈ Finset.range T,
      ⟪(L₁.comp ((P₁ ^ t).comp I₁)) (EuclideanSpace.basisFun (Fin n) ℂ i),
       (L₂.comp ((P₂ ^ t).comp I₂)) (EuclideanSpace.basisFun (Fin n) ℂ j)⟫_ℂ

/-- Entrywise adjoint-inner-product identity linking `pfCrossGramOp` to `pfCrossGramOpMat`. -/
theorem pfCrossGramOpMat_apply (T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂)
    (i j : Fin n) :
    pfCrossGramOpMat T L₁ P₁ I₁ L₂ P₂ I₂ i j =
      ⟪EuclideanSpace.basisFun (Fin n) ℂ i,
       pfCrossGramOp T L₁ P₁ I₁ L₂ P₂ I₂ (EuclideanSpace.basisFun (Fin n) ℂ j)⟫_ℂ := by
  simp only [pfCrossGramOpMat, Matrix.of_apply, pfCrossGramOp_def, sum_apply,
    inner_sum, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- General complex Hilbert-space Perron–Frobenius Binet–Cauchy kernel (`root.tex:222-225`,
Eq. (4)): `Tr(⋀^m ∑_{t=0}^{T-1} (L₁ P₁^t I₁)* (L₂ P₂^t I₂))` for arbitrary (possibly
infinite-dimensional) complex Hilbert spaces `H₁`, `H₂`, and `H_ob`. -/
@[expose] noncomputable def pfBinetCauchyKernelOp (m T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) : ℂ :=
  LinearMap.trace ℂ (⋀[ℂ]^m (EuclideanSpace ℂ (Fin n)))
    (exteriorPower.map m (pfCrossGramOp T L₁ P₁ I₁ L₂ P₂ I₂).toLinearMap)

/-- Definitional unfolding of `pfBinetCauchyKernelOp`. -/
theorem pfBinetCauchyKernelOp_def (m T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    pfBinetCauchyKernelOp m T L₁ P₁ I₁ L₂ P₂ I₂ =
      LinearMap.trace ℂ (⋀[ℂ]^m (EuclideanSpace ℂ (Fin n)))
        (exteriorPower.map m (pfCrossGramOp T L₁ P₁ I₁ L₂ P₂ I₂).toLinearMap) := rfl

/-- Principal-minor expansion of `pfBinetCauchyKernelOp` in the standard basis of `ℂ^n`. -/
theorem pfBinetCauchyKernelOp_eq_sum_principalMinor (m T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    pfBinetCauchyKernelOp m T L₁ P₁ I₁ L₂ P₂ I₂ =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (pfCrossGramOpMat T L₁ P₁ I₁ L₂ P₂ I₂).principalMinor s := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let bm := b.exteriorPowerComplex m
  let G := pfCrossGramOp T L₁ P₁ I₁ L₂ P₂ I₂
  rw [pfBinetCauchyKernelOp_def, LinearMap.trace_eq_matrix_trace ℂ bm.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  have hdiag : ∀ s : Set.powersetCard (Fin n) m,
      bm.repr (exteriorPower.map m G.toLinearMap (bm s)) s =
        (pfCrossGramOpMat T L₁ P₁ I₁ L₂ P₂ I₂).principalMinor s.1 := fun s ↦ by
    rw [bm.repr_apply_apply, OrthonormalBasis.exteriorPowerComplex_apply]
    change ⟪exteriorPower.ιMulti ℂ m (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s),
      exteriorPower.map m G.toLinearMap
        (exteriorPower.ιMulti ℂ m (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s))⟫_ℂ = _
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.inner_ιMulti_ιMulti_complex]
    simp only [Function.comp_apply, ContinuousLinearMap.coe_coe]
    have hmat : (Matrix.of fun i j : Fin m ↦ ⟪b (Set.powersetCard.ofFinEmbEquiv.symm s j),
        G (b (Set.powersetCard.ofFinEmbEquiv.symm s i))⟫_ℂ) =
          ((pfCrossGramOpMat T L₁ P₁ I₁ L₂ P₂ I₂).submatrix
            (Set.powersetCard.ofFinEmbEquiv.symm s)
            (Set.powersetCard.ofFinEmbEquiv.symm s))ᵀ := by
      ext i j; rw [Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        pfCrossGramOpMat_apply]
    rw [hmat, Matrix.det_transpose, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Matrix.principalMinor_def,
      ← Matrix.det_submatrix_equiv_self (s.1.orderIsoOfFin s.2).toEquiv,
      Matrix.submatrix_submatrix]; rfl
  change (∑ s : Set.powersetCard (Fin n) m,
      bm.repr (exteriorPower.map m G.toLinearMap (bm s)) s) = _
  simp_rw [hdiag]; symm
  exact Finset.sum_bij
    (fun s hs ↦ (⟨s, (Finset.mem_powersetCard.mp hs).2⟩ : Set.powersetCard (Fin n) m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun t _ ↦ ⟨t.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, t.2⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Compound-trace identity `pfBinetCauchyKernelOp = (Matrix.compound m pfCrossGramOpMat).trace`.
-/
theorem pfBinetCauchyKernelOp_eq_trace_compound (m T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    pfBinetCauchyKernelOp m T L₁ P₁ I₁ L₂ P₂ I₂ =
      (Matrix.compound m (pfCrossGramOpMat T L₁ P₁ I₁ L₂ P₂ I₂)).trace := by
  rw [pfBinetCauchyKernelOp_eq_sum_principalMinor, Matrix.trace_compound_eq_sum_principalMinor]

private lemma compound_conjTranspose {m k n : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) :
    Matrix.compound m Aᴴ = (Matrix.compound m A)ᴴ := by
  have h1 : Aᴴ = (A.map (starRingEnd ℂ))ᵀ := by ext i j; simp
  have h2 : (Matrix.compound m A)ᴴ = ((Matrix.compound m A).map (starRingEnd ℂ))ᵀ := by
    ext i j; simp
  rw [h1, h2, Matrix.compound_transpose, Matrix.map_compound]

/-- Conjugate symmetry of `pfBinetCauchyKernelOp` under swapping systems `1` and `2`. -/
theorem pfBinetCauchyKernelOp_symm (m T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    pfBinetCauchyKernelOp m T L₁ P₁ I₁ L₂ P₂ I₂ =
      star (pfBinetCauchyKernelOp m T L₂ P₂ I₂ L₁ P₁ I₁) := by
  have hconj : pfCrossGramOpMat T L₁ P₁ I₁ L₂ P₂ I₂ =
      (pfCrossGramOpMat T L₂ P₂ I₂ L₁ P₁ I₁)ᴴ := by
    ext i j
    simp only [pfCrossGramOpMat, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum,
      Complex.star_def, inner_conj_symm]
  rw [pfBinetCauchyKernelOp_eq_trace_compound, pfBinetCauchyKernelOp_eq_trace_compound,
    hconj, compound_conjTranspose, Matrix.trace_conjTranspose]

omit [CompleteSpace H_ob] in
private lemma exists_compound_gram_factorization (m T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    ∃ (k : ℕ) (C₁ C₂ : Matrix (Fin (k.choose m)) (Fin (n.choose m)) ℂ),
      Matrix.compound m (pfCrossGramOpMat T L₁ P₁ I₁ L₂ P₂ I₂) = C₁ᴴ * C₂ ∧
      Matrix.compound m (pfCrossGramOpMat T L₁ P₁ I₁ L₁ P₁ I₁) = C₁ᴴ * C₁ ∧
      Matrix.compound m (pfCrossGramOpMat T L₂ P₂ I₂ L₂ P₂ I₂) = C₂ᴴ * C₂ := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let E_T := PiLp 2 (fun _ : Fin T ↦ H_ob)
  let u : Fin n → E_T := fun i ↦
    WithLp.toLp 2 (fun t : Fin T ↦ (L₁.comp ((P₁ ^ (t : ℕ)).comp I₁)) (b i))
  let v : Fin n → E_T := fun j ↦
    WithLp.toLp 2 (fun t : Fin T ↦ (L₂.comp ((P₂ ^ (t : ℕ)).comp I₂)) (b j))
  let S : Finset E_T := Finset.univ.image u ∪ Finset.univ.image v
  let W := Submodule.span ℂ (S : Set E_T)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ S.finite_toSet
  let k := Module.finrank ℂ W
  let bW := stdOrthonormalBasis ℂ W
  have huW : ∀ i, u i ∈ W := fun i ↦
    Submodule.subset_span (Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))
  have hvW : ∀ j, v j ∈ W := fun j ↦
    Submodule.subset_span (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j)))
  let M₁ : Matrix (Fin k) (Fin n) ℂ := Matrix.of fun r i ↦ ⟪bW r, ⟨u i, huW i⟩⟫_ℂ
  let M₂ : Matrix (Fin k) (Fin n) ℂ := Matrix.of fun r j ↦ ⟪bW r, ⟨v j, hvW j⟩⟫_ℂ
  have hgram : ∀ {a₁ a₂ : Fin n → E_T} (ha₁ : ∀ i, a₁ i ∈ W) (ha₂ : ∀ j, a₂ j ∈ W)
      (Ma₁ Ma₂ : Matrix (Fin k) (Fin n) ℂ)
      (hMa₁ : ∀ r i, Ma₁ r i = ⟪bW r, ⟨a₁ i, ha₁ i⟩⟫_ℂ)
      (hMa₂ : ∀ r j, Ma₂ r j = ⟪bW r, ⟨a₂ j, ha₂ j⟩⟫_ℂ),
      (Matrix.of fun i j ↦ ⟪a₁ i, a₂ j⟫_ℂ) = Ma₁ᴴ * Ma₂ := by
    intro a₁ a₂ ha₁ ha₂ Ma₁ Ma₂ hMa₁ hMa₂; ext i j
    rw [Matrix.of_apply, Matrix.mul_apply]
    change ⟪(⟨a₁ i, ha₁ i⟩ : W), (⟨a₂ j, ha₂ j⟩ : W)⟫_ℂ = _
    rw [← bW.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Matrix.conjTranspose_apply, hMa₁, hMa₂, ← starRingEnd_apply, inner_conj_symm]
  have h12 : pfCrossGramOpMat T L₁ P₁ I₁ L₂ P₂ I₂ = M₁ᴴ * M₂ := by
    rw [← hgram huW hvW M₁ M₂ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    ext i j; rw [Matrix.of_apply, PiLp.inner_apply, pfCrossGramOpMat, Matrix.of_apply]
    exact (Fin.sum_univ_eq_sum_range (fun t ↦
      ⟪(L₁.comp ((P₁ ^ t).comp I₁)) (b i), (L₂.comp ((P₂ ^ t).comp I₂)) (b j)⟫_ℂ) T).symm
  have h11 : pfCrossGramOpMat T L₁ P₁ I₁ L₁ P₁ I₁ = M₁ᴴ * M₁ := by
    rw [← hgram huW huW M₁ M₁ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    ext i j; rw [Matrix.of_apply, PiLp.inner_apply, pfCrossGramOpMat, Matrix.of_apply]
    exact (Fin.sum_univ_eq_sum_range (fun t ↦
      ⟪(L₁.comp ((P₁ ^ t).comp I₁)) (b i), (L₁.comp ((P₁ ^ t).comp I₁)) (b j)⟫_ℂ) T).symm
  have h22 : pfCrossGramOpMat T L₂ P₂ I₂ L₂ P₂ I₂ = M₂ᴴ * M₂ := by
    rw [← hgram hvW hvW M₂ M₂ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    ext i j; rw [Matrix.of_apply, PiLp.inner_apply, pfCrossGramOpMat, Matrix.of_apply]
    exact (Fin.sum_univ_eq_sum_range (fun t ↦
      ⟪(L₂.comp ((P₂ ^ t).comp I₂)) (b i), (L₂.comp ((P₂ ^ t).comp I₂)) (b j)⟫_ℂ) T).symm
  exact ⟨k, Matrix.compound m M₁, Matrix.compound m M₂,
    by rw [h12, Matrix.compound_mul, compound_conjTranspose],
    by rw [h11, Matrix.compound_mul, compound_conjTranspose],
    by rw [h22, Matrix.compound_mul, compound_conjTranspose]⟩

/-- Diagonal `pfBinetCauchyKernelOp` has zero imaginary part on arbitrary complex Hilbert spaces
`H` and `H_ob`. -/
theorem pfBinetCauchyKernelOp_self_im_eq_zero (m T : ℕ)
    (L : H₁ →L[ℂ] H_ob) (P : H₁ →L[ℂ] H₁) (I : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁) :
    (pfBinetCauchyKernelOp m T L P I L P I).im = 0 := by
  obtain ⟨k, C, _, _, hCC, _⟩ := exists_compound_gram_factorization m T L P I L P I
  rw [pfBinetCauchyKernelOp_eq_trace_compound, hCC]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.im_sum]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]

/-- Nonnegativity `0 ≤ (pfBinetCauchyKernelOp m T L P I L P I).re` of the diagonal self-kernel on
arbitrary complex Hilbert spaces `H` and `H_ob`. -/
theorem pfBinetCauchyKernelOp_self_nonneg (m T : ℕ)
    (L : H₁ →L[ℂ] H_ob) (P : H₁ →L[ℂ] H₁) (I : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁) :
    0 ≤ (pfBinetCauchyKernelOp m T L P I L P I).re := by
  obtain ⟨k, C, _, _, hCC, _⟩ := exists_compound_gram_factorization m T L P I L P I
  rw [pfBinetCauchyKernelOp_eq_trace_compound, hCC]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast; exact sq_nonneg _

/-- Cauchy–Schwarz inequality for `pfBinetCauchyKernelOp` on arbitrary (possibly
infinite-dimensional) complex Hilbert spaces `H₁`, `H₂`, and `H_ob`. -/
theorem pfBinetCauchyKernelOp_sq_le (m T : ℕ)
    (L₁ : H₁ →L[ℂ] H_ob) (P₁ : H₁ →L[ℂ] H₁) (I₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₁)
    (L₂ : H₂ →L[ℂ] H_ob) (P₂ : H₂ →L[ℂ] H₂) (I₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] H₂) :
    ‖pfBinetCauchyKernelOp m T L₁ P₁ I₁ L₂ P₂ I₂‖ ^ 2 ≤
      (pfBinetCauchyKernelOp m T L₁ P₁ I₁ L₁ P₁ I₁).re *
        (pfBinetCauchyKernelOp m T L₂ P₂ I₂ L₂ P₂ I₂).re := by
  obtain ⟨k, C₁, C₂, h12, h11, h22⟩ := exists_compound_gram_factorization m T L₁ P₁ I₁ L₂ P₂ I₂
  rw [pfBinetCauchyKernelOp_eq_trace_compound, pfBinetCauchyKernelOp_eq_trace_compound,
    pfBinetCauchyKernelOp_eq_trace_compound, h12, h11, h22]
  have hnorm : ‖(C₁ᴴ * C₂).trace‖ ≤
      ∑ p : Fin (n.choose m) × Fin (k.choose m), ‖C₁ p.2 p.1‖ * ‖C₂ p.2 p.1‖ := by
    calc
      ‖(C₁ᴴ * C₂).trace‖ = ‖∑ p : Fin (n.choose m) × Fin (k.choose m),
          star (C₁ p.2 p.1) * C₂ p.2 p.1‖ := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type]
      _ ≤ ∑ p : Fin (n.choose m) × Fin (k.choose m), ‖star (C₁ p.2 p.1) * C₂ p.2 p.1‖ :=
        norm_sum_le _ _
      _ = ∑ p : Fin (n.choose m) × Fin (k.choose m), ‖C₁ p.2 p.1‖ * ‖C₂ p.2 p.1‖ :=
        Finset.sum_congr rfl fun p _ ↦ by rw [norm_mul, norm_star]
  have hsq : ∀ C : Matrix (Fin (k.choose m)) (Fin (n.choose m)) ℂ,
      (Cᴴ * C).trace.re = ∑ p : Fin (n.choose m) × Fin (k.choose m), ‖C p.2 p.1‖ ^ 2 := fun C ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsq C₁, hsq C₂]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)

end HilbertBinetCauchy

section HilbertMatrixBridgeAndWitness

/-- Real matrix `A : Matrix (Fin a) (Fin b) ℝ` lifted to a `ℂ`-continuous linear map
`EuclideanSpace ℂ (Fin b) →L[ℂ] EuclideanSpace ℂ (Fin a)`. -/
@[expose] noncomputable def realMatCLM {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    EuclideanSpace ℂ (Fin b) →L[ℂ] EuclideanSpace ℂ (Fin a) :=
  ((A.map (algebraMap ℝ ℂ)).mulVecLin.comp
    (WithLp.linearEquiv 2 ℂ (Fin b → ℂ)).toLinearMap |>.comp
    (LinearMap.id : EuclideanSpace ℂ (Fin b) →ₗ[ℂ] EuclideanSpace ℂ (Fin b)) |> fun f ↦
      ((WithLp.linearEquiv 2 ℂ (Fin a → ℂ)).symm.toLinearMap.comp f).toContinuousLinearMap)

private lemma realMatCLM_apply {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (x : EuclideanSpace ℂ (Fin b)) (i : Fin a) :
    realMatCLM A x i = ∑ j : Fin b, ((A i j : ℝ) : ℂ) * x j := by
  simp [realMatCLM, Matrix.mulVec, dotProduct]

private lemma realMatCLM_comp {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) :
    (realMatCLM A).comp (realMatCLM B) = realMatCLM (A * B) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, realMatCLM_apply, Matrix.mul_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bridge specializing `pfBinetCauchyKernelOp` to `EuclideanSpace ℂ` with real-matrix
operators `(L₁, P₁, I₁)` and `(L₂, P₂, I₂)`, recovering `(pfBinetCauchyKernel m T ... : ℂ)`. -/
theorem pfBinetCauchyKernelOp_eq_pfBinetCauchyKernel (m T : ℕ) {n d₁ d₂ p : ℕ}
    (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
    (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ) :
    pfBinetCauchyKernelOp m T (realMatCLM L₁) (realMatCLM P₁) (realMatCLM I₁)
        (realMatCLM L₂) (realMatCLM P₂) (realMatCLM I₂) =
      (pfBinetCauchyKernel m T L₁ P₁ I₁ L₂ P₂ I₂ : ℂ) := by
  have hpow : ∀ {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (t : ℕ),
      realMatCLM P ^ t = realMatCLM (P ^ t) := fun {d} P t ↦ by
    induction t with
    | zero => ext x i; simp [realMatCLM_apply, Matrix.one_apply, apply_ite]
    | succ t ih => rw [pow_succ, ContinuousLinearMap.mul_def, ih, realMatCLM_comp, ← pow_succ]
  have hgram :
      pfCrossGramOpMat T (realMatCLM L₁) (realMatCLM P₁) (realMatCLM I₁)
          (realMatCLM L₂) (realMatCLM P₂) (realMatCLM I₂) =
        (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂).map (algebraMap ℝ ℂ) := by
    ext i j
    rw [pfCrossGramOpMat, Matrix.of_apply, Matrix.map_apply, pfCrossGram_def, Matrix.sum_apply,
      map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcomp : ∀ a : ℕ, ∀ (A : Matrix (Fin p) (Fin a) ℝ) (B : Matrix (Fin a) (Fin a) ℝ)
        (C : Matrix (Fin a) (Fin n) ℝ) (u : Fin n) (r : Fin p),
        ((realMatCLM A).comp ((realMatCLM B).comp (realMatCLM C))
            (EuclideanSpace.basisFun (Fin n) ℂ u)) r =
          (((A * B * C) r u : ℝ) : ℂ) := fun _ A B C u r ↦ by
      rw [realMatCLM_comp, realMatCLM_comp, Matrix.mul_assoc]
      simp [realMatCLM_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    simp only [hpow, PiLp.inner_apply, RCLike.inner_apply, hcomp, map_sum, map_mul,
      Complex.conj_ofReal, Matrix.mul_apply, Matrix.transpose_apply, Complex.coe_algebraMap,
      Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [pfBinetCauchyKernelOp_eq_trace_compound, hgram, ← Matrix.map_compound,
    pfBinetCauchyKernel_def]
  simp [Matrix.trace, Matrix.diag]

/-- Concrete infinite-dimensional complex Hilbert-space witness on `ℓ²(ℕ, ℂ)` evaluating
`pfBinetCauchyKernelOp 2 2` with scaling dynamics `P = 2 • id` and coordinate embedding
`ℂ² ↪ ℓ²(ℕ, ℂ)` to `25`. -/
theorem l2ShiftBinetCauchy_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let I : EuclideanSpace ℂ (Fin 2) →L[ℂ] H :=
      ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 (0 : ℕ)).comp
          (EuclideanSpace.proj (0 : Fin 2))) +
        ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 (1 : ℕ)).comp
          (EuclideanSpace.proj (1 : Fin 2)))
    let P : H →L[ℂ] H := (2 : ℂ) • ContinuousLinearMap.id ℂ H
    let L : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
    ¬ FiniteDimensional ℂ H ∧ pfBinetCauchyKernelOp 2 2 L P I L P I = 25 := by
  intro H I P L
  have hnotfd : ¬ FiniteDimensional ℂ H := by
    intro hfd
    have hlin : LinearIndependent ℂ (fun k : Fin (Module.finrank ℂ H + 1) ↦
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ)) := by
      refine linearIndependent_iff.mpr fun l hl ↦ ?_; ext k
      have hk := congrArg (fun f : H ↦ f (k : ℕ)) hl
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, lp.coeFn_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lp.single_apply, lp.coeFn_zero,
        Pi.zero_apply] at hk
      have hsum : (∑ c ∈ l.support, l c *
          Pi.single (M := fun _ : ℕ ↦ ℂ) (c : ℕ) (1 : ℂ) (k : ℕ)) = l k := by
        by_cases hmem : k ∈ l.support
        · rw [Finset.sum_eq_single k (fun c _ h ↦ by simp [Fin.val_inj.ne.mpr h])
            (fun h ↦ absurd hmem h)]; simp
        · rw [Finsupp.notMem_support_iff.mp hmem]
          exact Finset.sum_eq_zero fun c hc ↦ by
            simp [(Fin.val_inj.ne.mpr (fun (h : c = k) ↦ hmem (h ▸ hc))).symm]
      exact hsum ▸ hk
    have hcard := hlin.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard; exact Nat.not_succ_le_self _ hcard
  have hgram : pfCrossGramOpMat 2 L P I L P I = (5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [pfCrossGramOpMat, Matrix.of_apply, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pow_zero, pow_one, ContinuousLinearMap.comp_apply]
    fin_cases i <;> fin_cases j <;>
      simp [I, P, L, smul_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_smul,
        inner_smul_left, inner_smul_right, lp.inner_single_left (𝕜 := ℂ)] <;> norm_num
  have hker : pfBinetCauchyKernelOp 2 2 L P I L P I = 25 := by
    let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
      ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
    rw [pfBinetCauchyKernelOp_eq_sum_principalMinor, hgram, hpow, Finset.sum_singleton,
      Matrix.principalMinor_def]
    change (((5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix e e).det = 25
    rw [Matrix.det_submatrix_equiv_self e, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  exact ⟨hnotfd, hker⟩

end HilbertMatrixBridgeAndWitness

end DynamicalKernels

end Papers.arxiv_2006_03795
