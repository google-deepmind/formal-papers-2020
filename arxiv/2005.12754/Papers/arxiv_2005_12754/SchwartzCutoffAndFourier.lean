module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshio Nagano, Naoya Miyazaki, "Generalized
   Fresnel integrals as oscillatory integrals with positive real power phase functions and
   applications to asymptotic expansions", arXiv:2005.12754, https://arxiv.org/abs/2005.12754.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Schwartz Cutoff Estimates, Unitary Fourier Transform, and Quadratic Phase Distributions

This module formalizes the analytic preliminaries from Section 2 of Nagano and Miyazaki
(`arXiv:2005.12754`):

1. Multi-index partial derivatives `partialDeriv`, the Japanese bracket `japaneseBracket`, and the
   oscillatory integral predicate `HasOscillatoryIntegral` / value `oscillatoryIntegral`.
2. Cutoff scaling estimates for $\chi(\varepsilon x)$ with $\chi \in \mathcal{S}(\mathbb{R}^n)$
   and $\chi(0) = 1$: uniform convergence to $1$ on compact sets, uniform decay
   $O(\langle x \rangle^{-|\alpha|})$ in $0 < \varepsilon < 1$, and global uniform convergence of
   nonzero-order derivatives to $0$ as $\varepsilon \to +0$.
3. The $(2\pi)^{-n/2}$-normalized unitary Fourier transform `unitaryFourier`, its continuous linear
   maps `unitaryFourierCLM` / `unitaryFourierInvCLM` on Schwartz space, and its extension
   `unitaryFourierTD` / `unitaryFourierInvTD` to tempered distributions.
4. The explicit Fourier transform of the quadratic phase distribution $e^{i\langle Ax, x\rangle/2}$
   for real symmetric nonsingular $A$ in terms of $|\det A|^{-1/2}$ and
   $e^{i \frac{\pi}{4} \mathrm{sgn}\,A}$, together with the one-dimensional specialization
   $A = \pm 1$.

## Main declarations

* `Papers.arxiv_2005_12754.japaneseBracket`: the Japanese bracket `(1 + ‖x‖ ^ 2) ^ (1 / 2)`.
* `Papers.arxiv_2005_12754.partialDeriv`: multi-index coordinate derivative on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2005_12754.HasOscillatoryIntegral`, `oscillatoryIntegral`: cutoff-independent
  oscillatory integral $\tilde{I}_\phi[a](\lambda)$.
* `Papers.arxiv_2005_12754.tendstoUniformlyOn_comp_smul`,
  `exists_norm_iteratedFDeriv_comp_smul_le`, `tendstoUniformly_iteratedFDeriv_comp_smul`:
  Schwartz cutoff scaling estimates.
* `Papers.arxiv_2005_12754.unitaryFourier`, `unitaryFourierCLM`, `unitaryFourierTD`: unitary
  Fourier transform on functions, Schwartz space, and tempered distributions.
* `Papers.arxiv_2005_12754.unitaryFourierTD_quadExpTD`,
  `unitaryFourierTD_quadExpRealTD_one`, `unitaryFourierTD_quadExpRealTD_neg_one`:
  Fourier transform of $e^{i\langle Ax, x\rangle/2}$ and the 1D $e^{\pm i x^2 / 2}$ case.

## Source correspondence

* Section 2 (Preliminaries): multi-index notation, Japanese bracket $\langle x \rangle$,
  Definition 2.1 ($\tilde{I}_\phi[a](\lambda)$), Proposition 2.2 (cutoff scaling),
  Definition 2.3 (unitary Fourier transform), and Proposition 2.4 (quadratic-phase Fourier
  transform).

All results in this module are proved in Lean with standard Lean axioms.
-/

@[expose] public section

open scoped ContDiff FourierTransform LineDeriv RealInnerProductSpace SchwartzMap Topology
open Filter MeasureTheory

namespace Papers.arxiv_2005_12754

/-! ### Multi-index derivatives and Japanese bracket -/

section MultiIndexAndBracket

section MultiIndex
variable {n : ℕ}

/-- The length $|\alpha| = \sum_j \alpha_j$ of a multi-index
$\alpha : \mathrm{Fin}\, n \to \mathbb{N}$. -/
def multiIndexAbs (α : Fin n → ℕ) : ℕ := ∑ j : Fin n, α j

theorem multiIndexAbs_def (α : Fin n → ℕ) : multiIndexAbs α = ∑ j : Fin n, α j := rfl

@[simp] theorem multiIndexAbs_zero : multiIndexAbs (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexAbs]

@[simp] theorem multiIndexAbs_eq_zero_iff {α : Fin n → ℕ} : multiIndexAbs α = 0 ↔ α = 0 := by
  simp [multiIndexAbs, Finset.sum_eq_zero_iff, funext_iff]

@[simp] theorem multiIndexAbs_single (j : Fin n) (k : ℕ) :
    multiIndexAbs (Pi.single j k) = k := by simp [multiIndexAbs]

@[simp] theorem multiIndexAbs_add (α β : Fin n → ℕ) :
    multiIndexAbs (α + β) = multiIndexAbs α + multiIndexAbs β := by
  simp [multiIndexAbs, Finset.sum_add_distrib]

/-- The canonical coordinate word corresponding to a multi-index
$\alpha : \mathrm{Fin}\, n \to \mathbb{N}$. -/
def multiIndexWord (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun j ↦ List.replicate (α j) j

theorem multiIndexWord_def (α : Fin n → ℕ) :
    multiIndexWord α = (List.finRange n).flatMap fun j ↦ List.replicate (α j) j := rfl

private lemma sum_map_finRange (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.finRange_succ, Fin.sum_univ_succ, ih]

@[simp] theorem multiIndexWord_length (α : Fin n → ℕ) :
    (multiIndexWord α).length = multiIndexAbs α := by
  rw [multiIndexWord, List.length_flatMap,
    show (List.finRange n).map (fun j ↦ (List.replicate (α j) j).length) = (List.finRange n).map α
      from by simp, sum_map_finRange, multiIndexAbs]

@[simp] theorem multiIndexWord_zero : multiIndexWord (0 : Fin n → ℕ) = [] := by
  simp [multiIndexWord]

@[simp] theorem multiIndexWord_eq_nil_iff {α : Fin n → ℕ} : multiIndexWord α = [] ↔ α = 0 := by
  rw [← List.length_eq_zero_iff, multiIndexWord_length, multiIndexAbs_eq_zero_iff]

section PartialDeriv
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The iterated partial derivative $\partial_x^\alpha f$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def partialDeriv (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → A) :
    EuclideanSpace ℝ (Fin n) → A := TauCeti.coordinateDeriv (multiIndexWord α) f

theorem partialDeriv_def (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → A) :
    partialDeriv α f = TauCeti.coordinateDeriv (multiIndexWord α) f := rfl

@[simp] theorem partialDeriv_zero (f : EuclideanSpace ℝ (Fin n) → A) : partialDeriv 0 f = f := by
  simp [partialDeriv]

theorem contDiff_partialDeriv {f : EuclideanSpace ℝ (Fin n) → A} (hf : ContDiff ℝ ∞ f)
    (α : Fin n → ℕ) : ContDiff ℝ ∞ (partialDeriv α f) :=
  ContDiff.coordinateDeriv hf (multiIndexWord α)

theorem partialDeriv_eq_iteratedFDeriv (α : Fin n → ℕ) {f : EuclideanSpace ℝ (Fin n) → A}
    (hf : ContDiff ℝ (multiIndexAbs α) f) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv α f x = iteratedFDeriv ℝ (multiIndexWord α).length f x
        fun i ↦ EuclideanSpace.single ((multiIndexWord α).get i) 1 :=
  TauCeti.coordinateDeriv_eq_iteratedFDeriv (multiIndexWord α)
    (by simpa [multiIndexWord_length] using hf) x

theorem norm_partialDeriv_le (α : Fin n → ℕ) {f : EuclideanSpace ℝ (Fin n) → A}
    (hf : ContDiff ℝ (multiIndexAbs α) f) (x : EuclideanSpace ℝ (Fin n)) :
    ‖partialDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ (multiIndexAbs α) f x‖ := by
  have h := TauCeti.norm_coordinateDeriv_le (multiIndexWord α)
    (by simpa [multiIndexWord_length] using hf) x
  rw [← partialDeriv_def, multiIndexWord_length] at h; exact h

end PartialDeriv
end MultiIndex

section JapaneseBracket
variable {E : Type*} [NormedAddCommGroup E]

/-- The Japanese bracket $\langle x \rangle := (1 + \|x\|^2)^{1/2}$. -/
noncomputable def japaneseBracket (x : E) : ℝ := (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)

theorem japaneseBracket_def (x : E) : japaneseBracket x = (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := rfl

theorem japaneseBracket_eq_sqrt (x : E) : japaneseBracket x = √(1 + ‖x‖ ^ 2) := by
  rw [japaneseBracket, Real.sqrt_eq_rpow]

theorem one_le_japaneseBracket (x : E) : 1 ≤ japaneseBracket x := by
  rw [japaneseBracket]; exact Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)

theorem japaneseBracket_pos (x : E) : 0 < japaneseBracket x :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket x)

theorem japaneseBracket_ne_zero (x : E) : japaneseBracket x ≠ 0 := (japaneseBracket_pos x).ne'

theorem japaneseBracket_sq (x : E) : japaneseBracket x ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [japaneseBracket_eq_sqrt, Real.sq_sqrt (by positivity)]

theorem japaneseBracket_rpow (x : E) (s : ℝ) :
    japaneseBracket x ^ s = (1 + ‖x‖ ^ 2) ^ (s / 2) := by
  rw [japaneseBracket, ← Real.rpow_mul (by positivity)]; ring_nf

theorem japaneseBracket_rpow_neg_nat (x : E) (k : ℕ) :
    japaneseBracket x ^ (-(k : ℝ)) = (1 + ‖x‖ ^ 2) ^ (-(k : ℝ) / 2) :=
  japaneseBracket_rpow x (-(k : ℝ))

theorem japaneseBracket_le_one_add_norm (x : E) : japaneseBracket x ≤ 1 + ‖x‖ := by
  rw [japaneseBracket_eq_sqrt]; exact sqrt_one_add_norm_sq_le x

theorem one_add_norm_le_sqrt_two_mul_japaneseBracket (x : E) :
    1 + ‖x‖ ≤ √2 * japaneseBracket x := by
  rw [japaneseBracket_eq_sqrt]; exact one_add_norm_le_sqrt_two_mul_sqrt x

theorem norm_le_japaneseBracket (x : E) : ‖x‖ ≤ japaneseBracket x := by
  rw [japaneseBracket_eq_sqrt]; exact Real.le_sqrt_of_sq_le (by linarith)

theorem japaneseBracket_le_sqrt_two_mul_norm {x : E} (hx : 1 ≤ ‖x‖) :
    japaneseBracket x ≤ √2 * ‖x‖ := by
  rw [japaneseBracket_eq_sqrt]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith

@[fun_prop] theorem hasTemperateGrowth_japaneseBracket_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : ℝ) : (fun x : H ↦ japaneseBracket x ^ s).HasTemperateGrowth := by
  simp_rw [japaneseBracket_rpow]; exact Function.hasTemperateGrowth_one_add_norm_sq_rpow H (s / 2)

end JapaneseBracket
end MultiIndexAndBracket

/-! ### Cutoff filter helpers and existence of Schwartz cutoffs -/

section CutoffHelpers

private lemma nhdsWithin_Ioo_zero_one :
    𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
  rw [← Set.Ioi_inter_Iio, nhdsWithin_inter_of_mem']
  exact nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (zero_lt_one : (0 : ℝ) < 1))

/-- There exists a Schwartz function on `E` taking the value `1` at `0`. -/
theorem exists_cutoff_schwartz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ χ : 𝓢(E, ℂ), χ 0 = 1 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b.hasCompactSupport.comp_left rfl |>.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_⟩
  change Complex.ofRealCLM (b 0) = 1
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]; simp

end CutoffHelpers

/-! ### Oscillatory integrals -/

section OscillatoryIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `HasOscillatoryIntegralOn s phi a lam val` holds when for every Schwartz cutoff `χ` with
`χ 0 = 1`, the damped integrand `exp (i * lam * phi x) * a x * χ (ε • x)` is integrable on `s`
for all `ε ∈ (0, 1)` and its integral over `s` converges to `val` as `ε → 0⁺`. -/
structure HasOscillatoryIntegralOn (s : Set E) (phi : E → ℝ) (a : E → ℂ) (lam : ℝ)
    (val : ℂ) : Prop where
  integrable_cutoff : ∀ χ : 𝓢(E, ℂ), χ 0 = 1 → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    IntegrableOn (fun x : E ↦ Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ))) * a x *
      χ (ε • x)) s
  tendsto_cutoff : ∀ χ : 𝓢(E, ℂ), χ 0 = 1 →
    Tendsto (fun ε : ℝ ↦ ∫ x in s,
      Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ))) * a x * χ (ε • x))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 val)

/-- `HasOscillatoryIntegral phi a lam val` is the oscillatory integral predicate on the whole
space. -/
def HasOscillatoryIntegral (phi : E → ℝ) (a : E → ℂ) (lam : ℝ) (val : ℂ) : Prop :=
  HasOscillatoryIntegralOn Set.univ phi a lam val

theorem hasOscillatoryIntegral_def (phi : E → ℝ) (a : E → ℂ) (lam : ℝ) (val : ℂ) :
    HasOscillatoryIntegral phi a lam val ↔
      HasOscillatoryIntegralOn Set.univ phi a lam val := Iff.rfl

theorem hasOscillatoryIntegral_iff (phi : E → ℝ) (a : E → ℂ) (lam : ℝ) (val : ℂ) :
    HasOscillatoryIntegral phi a lam val ↔
      (∀ χ : 𝓢(E, ℂ), χ 0 = 1 → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Integrable (fun x : E ↦
          Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ))) * a x * χ (ε • x))) ∧
      (∀ χ : 𝓢(E, ℂ), χ 0 = 1 →
        Tendsto (fun ε : ℝ ↦ ∫ x : E,
          Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ))) * a x * χ (ε • x))
          (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 val)) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun χ hχ ε hε ↦ integrableOn_univ.mp (h1 χ hχ ε hε),
    fun χ hχ ↦ by simpa [setIntegral_univ] using h2 χ hχ⟩, fun ⟨h1, h2⟩ ↦
    ⟨fun χ hχ ε hε ↦ integrableOn_univ.mpr (h1 χ hχ ε hε),
      fun χ hχ ↦ by simpa [setIntegral_univ] using h2 χ hχ⟩⟩

theorem HasOscillatoryIntegralOn.unique {s : Set E} {phi : E → ℝ} {a : E → ℂ} {lam : ℝ}
    {v₁ v₂ : ℂ} (h₁ : HasOscillatoryIntegralOn s phi a lam v₁)
    (h₂ : HasOscillatoryIntegralOn s phi a lam v₂) : v₁ = v₂ := by
  obtain ⟨χ, hχ⟩ := exists_cutoff_schwartz E
  have hne : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by rw [nhdsWithin_Ioo_zero_one]; infer_instance
  exact tendsto_nhds_unique (h₁.tendsto_cutoff χ hχ) (h₂.tendsto_cutoff χ hχ)

theorem HasOscillatoryIntegral.unique {phi : E → ℝ} {a : E → ℂ} {lam : ℝ} {v₁ v₂ : ℂ}
    (h₁ : HasOscillatoryIntegral phi a lam v₁) (h₂ : HasOscillatoryIntegral phi a lam v₂) :
    v₁ = v₂ := HasOscillatoryIntegralOn.unique h₁ h₂

/-- The value of the oscillatory integral $\int_s e^{i\lambda \phi(x)} a(x)\,dx$ when it exists,
and `0` otherwise. -/
noncomputable def oscillatoryIntegralOn (s : Set E) (phi : E → ℝ) (a : E → ℂ) (lam : ℝ) : ℂ := by
  classical
  exact if h : ∃ v, HasOscillatoryIntegralOn s phi a lam v then h.choose else 0

/-- The value of the oscillatory integral $\tilde{I}_\phi[a](\lambda)$ on the whole space when it
exists, and `0` otherwise. -/
noncomputable def oscillatoryIntegral (phi : E → ℝ) (a : E → ℂ) (lam : ℝ) : ℂ :=
  oscillatoryIntegralOn Set.univ phi a lam

theorem oscillatoryIntegral_def (phi : E → ℝ) (a : E → ℂ) (lam : ℝ) :
    oscillatoryIntegral phi a lam = oscillatoryIntegralOn Set.univ phi a lam := rfl

theorem HasOscillatoryIntegralOn.oscillatoryIntegralOn_eq {s : Set E} {phi : E → ℝ} {a : E → ℂ}
    {lam : ℝ} {v : ℂ} (h : HasOscillatoryIntegralOn s phi a lam v) :
    oscillatoryIntegralOn s phi a lam = v := by
  classical
  have hex : ∃ w, HasOscillatoryIntegralOn s phi a lam w := ⟨v, h⟩
  simpa [oscillatoryIntegralOn, hex] using hex.choose_spec.unique h

theorem HasOscillatoryIntegral.oscillatoryIntegral_eq {phi : E → ℝ} {a : E → ℂ} {lam : ℝ}
    {v : ℂ} (h : HasOscillatoryIntegral phi a lam v) : oscillatoryIntegral phi a lam = v :=
  HasOscillatoryIntegralOn.oscillatoryIntegralOn_eq h

theorem HasOscillatoryIntegralOn.add {s : Set E} {phi : E → ℝ} {a b : E → ℂ} {lam : ℝ}
    {va vb : ℂ} (ha : HasOscillatoryIntegralOn s phi a lam va)
    (hb : HasOscillatoryIntegralOn s phi b lam vb) :
    HasOscillatoryIntegralOn s phi (a + b) lam (va + vb) := by
  refine ⟨fun χ hχ ε hε ↦ ((ha.integrable_cutoff χ hχ ε hε).add
    (hb.integrable_cutoff χ hχ ε hε)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring), fun χ hχ ↦ ?_⟩
  refine ((ha.tendsto_cutoff χ hχ).add (hb.tendsto_cutoff χ hχ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_add (ha.integrable_cutoff χ hχ ε hε) (hb.integrable_cutoff χ hχ ε hε)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)

theorem HasOscillatoryIntegralOn.const_smul {s : Set E} {phi : E → ℝ} {a : E → ℂ} {lam : ℝ}
    {v : ℂ} (c : ℂ) (ha : HasOscillatoryIntegralOn s phi a lam v) :
    HasOscillatoryIntegralOn s phi (c • a) lam (c * v) := by
  refine ⟨fun χ hχ ε hε ↦ ((ha.integrable_cutoff χ hχ ε hε).const_mul c).congr
    (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring),
    fun χ hχ ↦ ?_⟩
  refine ((ha.tendsto_cutoff χ hχ).const_mul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem hasOscillatoryIntegralOn_of_integrableOn {s : Set E} {phi : E → ℝ} (hphi : Continuous phi)
    {a : E → ℂ} (ha : IntegrableOn a s) (lam : ℝ) :
    HasOscillatoryIntegralOn s phi a lam
      (∫ x in s, Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ))) * a x) := by
  have hnorm_exp (x : E) : ‖Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hbd (χ : 𝓢(E, ℂ)) (ε : ℝ) (x : E) :
      ‖Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ))) * a x * χ (ε • x)‖ ≤
        SchwartzMap.seminorm ℝ 0 0 χ * ‖a x‖ := by
    rw [norm_mul, norm_mul, hnorm_exp x, one_mul, mul_comm (‖a x‖)]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ χ (ε • x)) (norm_nonneg _)
  have haes (χ : 𝓢(E, ℂ)) (ε : ℝ) : AEStronglyMeasurable (fun x : E ↦
      Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ))) * a x * χ (ε • x))
      (volume.restrict s) :=
    ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul ha.1).mul
      (χ.continuous.comp (continuous_const_smul ε)).aestronglyMeasurable
  refine ⟨fun χ _ ε _ ↦ (ha.norm.const_mul _).mono' (haes χ ε)
      (Filter.Eventually.of_forall (hbd χ ε)), fun χ hχ ↦ ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ SchwartzMap.seminorm ℝ 0 0 χ * ‖a x‖)
      (Filter.Eventually.of_forall fun ε ↦ haes χ ε)
      (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall (hbd χ ε))
      (ha.norm.const_mul _) ?_
  filter_upwards with x
  have ht : Tendsto (fun ε : ℝ ↦ χ (ε • x)) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) := by
    rw [← hχ]; refine (χ.continuous.continuousAt (x := 0)).tendsto.comp ?_
    rw [← zero_smul ℝ x]
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul tendsto_const_nhds
  simpa using (tendsto_const_nhds.mul ht)

theorem hasOscillatoryIntegral_of_integrable {phi : E → ℝ} (hphi : Continuous phi)
    {a : E → ℂ} (ha : Integrable a) (lam : ℝ) :
    HasOscillatoryIntegral phi a lam
      (∫ x : E, Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ))) * a x) := by
  simpa [HasOscillatoryIntegral, setIntegral_univ] using
    hasOscillatoryIntegralOn_of_integrableOn (s := Set.univ) hphi ha.integrableOn lam

theorem oscillatoryIntegral_eq_integral_of_integrable {phi : E → ℝ} (hphi : Continuous phi)
    {a : E → ℂ} (ha : Integrable a) (lam : ℝ) :
    oscillatoryIntegral phi a lam =
      ∫ x : E, Complex.exp (Complex.I * ((lam : ℂ) * (phi x : ℂ))) * a x :=
  (hasOscillatoryIntegral_of_integrable hphi ha lam).oscillatoryIntegral_eq

end OscillatoryIntegral

/-! ### Schwartz cutoff scaling estimates -/

section CutoffScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaled Schwartz cutoff functions `χ (ε • x)` converge uniformly on compact sets to `1`
as `ε → 0`. -/
theorem tendstoUniformlyOn_comp_smul_nhds (χ : 𝓢(E, ℂ)) (hχ : χ 0 = 1) {K : Set E}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (ε : ℝ) (x : E) ↦ χ (ε • x)) (fun _ ↦ (1 : ℂ)) (𝓝 (0 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hK_bound : ∀ x ∈ K, ‖x‖ ≤ R' := fun x hx ↦
    (by simpa [dist_zero_right] using hR hx : ‖x‖ ≤ R).trans (le_max_left R 1)
  obtain ⟨r, hr, hχr⟩ := Metric.continuousAt_iff.mp (χ.continuous.continuousAt (x := 0)) δ hδ
  rw [Metric.eventually_nhds_iff]
  refine ⟨r / R', div_pos hr hR', fun ε hε x hx ↦ ?_⟩
  rw [dist_comm, ← hχ]; apply hχr; rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
  rw [Real.dist_eq, sub_zero] at hε
  calc |ε| * ‖x‖ ≤ |ε| * R' := mul_le_mul_of_nonneg_left (hK_bound x hx) (abs_nonneg ε)
    _ < (r / R') * R' := mul_lt_mul_of_pos_right hε hR'
    _ = r := div_mul_cancel₀ r hR'.ne'

/-- Rescaled Schwartz cutoff functions `χ (ε • x)` converge uniformly on compact sets to `1`
as `ε → 0⁺` in `(0, 1)`. -/
theorem tendstoUniformlyOn_comp_smul (χ : 𝓢(E, ℂ)) (hχ : χ 0 = 1) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (ε : ℝ) (x : E) ↦ χ (ε • x)) (fun _ ↦ (1 : ℂ))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) K := by
  rw [tendstoUniformlyOn_iff_tendstoUniformlyOnFilter]
  exact (tendstoUniformlyOn_comp_smul_nhds χ hχ hK).tendstoUniformlyOnFilter.mono_left
    nhdsWithin_le_nhds

/-- For `χ ∈ 𝓢(E, ℂ)` and `k : ℕ`, there exists `C > 0` independent of `ε ∈ (0, 1)` such that
`‖D^k (x ↦ χ (ε • x))‖ ≤ C * ⟨x⟩^(-k)` for all `x ∈ E`. -/
theorem exists_norm_iteratedFDeriv_comp_smul_le (χ : 𝓢(E, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : E,
      ‖iteratedFDeriv ℝ k (fun y : E ↦ χ (ε • y)) x‖ ≤ C * japaneseBracket x ^ (-(k : ℝ)) := by
  let S : ℝ := 2 ^ k * (Finset.Iic (k, k)).sup (schwartzSeminormFamily ℝ E ℂ) χ
  refine ⟨max S 1, lt_of_lt_of_le zero_lt_one (le_max_right S 1), fun ε hε x ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le
  have hbound : ∀ y : E, japaneseBracket y ^ (k : ℝ) * ‖iteratedFDeriv ℝ k χ y‖ ≤ max S 1 :=
    fun y ↦ ((mul_le_mul_of_nonneg_right
      (by rw [japaneseBracket_rpow]; exact TauCeti.one_add_norm_sq_rpow_le_one_add_norm_pow y k)
      (norm_nonneg _)).trans
      (SchwartzMap.one_add_le_sup_seminorm_apply (m := (k, k)) le_rfl le_rfl χ y)).trans
      (le_max_left S 1)
  have hscale : ε ^ k * japaneseBracket x ^ (k : ℝ) ≤ japaneseBracket (ε • x) ^ (k : ℝ) := by
    rw [japaneseBracket_rpow, japaneseBracket_rpow]
    have hsq : ε ^ 2 * (1 + ‖x‖ ^ 2) ≤ 1 + ‖ε • x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0, mul_pow]
      nlinarith [sq_nonneg ‖x‖, mul_le_mul_of_nonneg_left hε1 hε0.le]
    have hpow := Real.rpow_le_rpow (by positivity) hsq (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ε 2,
      ← Real.rpow_mul hε0.le] at hpow
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_natCast] using hpow
  have hderiv : ‖iteratedFDeriv ℝ k (fun y : E ↦ χ (ε • y)) x‖ =
      ε ^ k * ‖iteratedFDeriv ℝ k χ (ε • x)‖ := by
    rw [TauCeti.norm_iteratedFDeriv_comp_const_smul, Real.norm_of_nonneg hε0.le]
  have hjb : 0 < japaneseBracket x ^ (k : ℝ) := Real.rpow_pos_of_pos (japaneseBracket_pos x) _
  rw [hderiv, Real.rpow_neg (japaneseBracket_pos x).le, ← div_eq_mul_inv, le_div_iff₀ hjb]
  calc ε ^ k * ‖iteratedFDeriv ℝ k χ (ε • x)‖ * japaneseBracket x ^ (k : ℝ)
      = (ε ^ k * japaneseBracket x ^ (k : ℝ)) * ‖iteratedFDeriv ℝ k χ (ε • x)‖ := by ring
    _ ≤ japaneseBracket (ε • x) ^ (k : ℝ) * ‖iteratedFDeriv ℝ k χ (ε • x)‖ :=
        mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
    _ ≤ max S 1 := hbound (ε • x)

/-- Multi-index coordinate version of `exists_norm_iteratedFDeriv_comp_smul_le` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_norm_partialDeriv_comp_smul_le {n : ℕ}
    (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (α : Fin n → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖partialDeriv α (fun y ↦ χ (ε • y)) x‖ ≤
        C * japaneseBracket x ^ (-(multiIndexAbs α : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_comp_smul_le χ (multiIndexAbs α)
  exact ⟨C, hC, fun ε hε x ↦
    (norm_partialDeriv_le α ((χ.smooth _).comp (contDiff_const_smul ε)) x).trans (hbd ε hε x)⟩

/-- One-dimensional `iteratedDeriv` specialization of
`exists_norm_iteratedFDeriv_comp_smul_le`. -/
theorem exists_norm_iteratedDeriv_comp_smul_le (χ : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ,
      ‖iteratedDeriv k (fun y : ℝ ↦ χ (ε * y)) x‖ ≤ C * japaneseBracket x ^ (-(k : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_comp_smul_le χ k
  exact ⟨C, hC, fun ε hε x ↦ by
    simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, smul_eq_mul] using hbd ε hε x⟩

/-- For `k ≠ 0`, `D^k (x ↦ χ (ε • x))` converges uniformly on `E` to `0` as `ε → 0`. -/
theorem tendstoUniformly_iteratedFDeriv_comp_smul_nhds (χ : 𝓢(E, ℂ)) {k : ℕ} (hk : k ≠ 0) :
    TendstoUniformly (fun (ε : ℝ) (x : E) ↦ iteratedFDeriv ℝ k (fun y : E ↦ χ (ε • y)) x)
      0 (𝓝 (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]; intro δ hδ
  let M : ℝ := SchwartzMap.seminorm ℝ 0 k χ
  have hpow : Tendsto (fun ε : ℝ ↦ |ε| ^ k * M) (𝓝 0) (𝓝 0) := by
    simpa [hk] using ((continuous_abs.tendsto (0 : ℝ)).pow k).mul_const M
  filter_upwards [hpow.eventually (gt_mem_nhds hδ)] with ε hε x
  rw [Pi.zero_apply, dist_zero_left, TauCeti.norm_iteratedFDeriv_comp_const_smul]
  have hχbd : ‖iteratedFDeriv ℝ k χ (ε • x)‖ ≤ M :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ k _
  exact (mul_le_mul_of_nonneg_left hχbd (by positivity)).trans_lt
    (by simpa [Real.norm_eq_abs] using hε)

/-- For `k ≠ 0`, `D^k (x ↦ χ (ε • x))` converges uniformly on `E` to `0` as `ε → 0⁺` in `(0, 1)`. -/
theorem tendstoUniformly_iteratedFDeriv_comp_smul (χ : 𝓢(E, ℂ)) {k : ℕ} (hk : k ≠ 0) :
    TendstoUniformly (fun (ε : ℝ) (x : E) ↦ iteratedFDeriv ℝ k (fun y : E ↦ χ (ε • y)) x)
      0 (𝓝[Set.Ioo (0 : ℝ) 1] 0) := by
  rw [tendstoUniformly_iff_tendstoUniformlyOnFilter]
  exact (tendstoUniformly_iteratedFDeriv_comp_smul_nhds χ hk).tendstoUniformlyOnFilter.mono_left
    nhdsWithin_le_nhds

/-- Multi-index coordinate version of `tendstoUniformly_iteratedFDeriv_comp_smul`: for `α ≠ 0`,
`∂_x^α (χ (ε • x)) → 0` uniformly on `ℝⁿ` as `ε → 0⁺`. -/
theorem tendstoUniformly_partialDeriv_comp_smul {n : ℕ}
    (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {α : Fin n → ℕ} (hα : α ≠ 0) :
    TendstoUniformly (fun (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
      partialDeriv α (fun y ↦ χ (ε • y)) x) 0 (𝓝[Set.Ioo (0 : ℝ) 1] 0) := by
  have hk : multiIndexAbs α ≠ 0 := by simpa [multiIndexAbs_eq_zero_iff] using hα
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_iteratedFDeriv_comp_smul χ hk)
  rw [Metric.tendstoUniformly_iff]; intro δ hδ
  filter_upwards [hu δ hδ] with ε hε x
  have hle : ‖partialDeriv α (fun y ↦ χ (ε • y)) x‖ ≤
      ‖iteratedFDeriv ℝ (multiIndexAbs α) (fun y ↦ χ (ε • y)) x‖ :=
    norm_partialDeriv_le α ((χ.smooth _).comp (contDiff_const_smul ε)) x
  have hε' : ‖iteratedFDeriv ℝ (multiIndexAbs α) (fun y ↦ χ (ε • y)) x‖ < δ := by
    simpa [dist_zero_left] using hε x
  rw [Pi.zero_apply, dist_zero_left]
  exact hle.trans_lt hε'

/-- One-dimensional `iteratedDeriv` specialization of
`tendstoUniformly_iteratedFDeriv_comp_smul`. -/
theorem tendstoUniformly_iteratedDeriv_comp_smul (χ : 𝓢(ℝ, ℂ)) {k : ℕ} (hk : k ≠ 0) :
    TendstoUniformly (fun (ε : ℝ) (x : ℝ) ↦ iteratedDeriv k (fun y : ℝ ↦ χ (ε * y)) x)
      0 (𝓝[Set.Ioo (0 : ℝ) 1] 0) := by
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_iteratedFDeriv_comp_smul χ hk)
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  filter_upwards [hu δ hδ] with ε hε x
  simpa [dist_zero_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv, smul_eq_mul] using hε x

/-- Combined cutoff scaling proposition for `χ ∈ 𝓢(ℝⁿ, ℂ)` with `χ(0) = 1`. -/
theorem prop_cutoff_scaling {n : ℕ} (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hχ : χ 0 = 1) :
    (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      TendstoUniformlyOn (fun (ε : ℝ) x ↦ χ (ε • x)) (fun _ ↦ (1 : ℂ))
        (𝓝[Set.Ioo (0 : ℝ) 1] 0) K) ∧
    (∀ α : Fin n → ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖partialDeriv α (fun y ↦ χ (ε • y)) x‖ ≤
          C * japaneseBracket x ^ (-(multiIndexAbs α : ℝ))) ∧
    (∀ α : Fin n → ℕ, α ≠ 0 →
      TendstoUniformly (fun (ε : ℝ) x ↦ partialDeriv α (fun y ↦ χ (ε • y)) x)
        0 (𝓝[Set.Ioo (0 : ℝ) 1] 0)) :=
  ⟨fun _ hK ↦ tendstoUniformlyOn_comp_smul χ hχ hK,
    fun α ↦ exists_norm_partialDeriv_comp_smul_le χ α,
    fun _ hα ↦ tendstoUniformly_partialDeriv_comp_smul χ hα⟩

end CutoffScaling

/-! ### Unitary Fourier transform on functions, Schwartz space, and tempered distributions -/

section UnitaryFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The $(2\pi)^{-d/2}$-normalized Fourier transform:
$\mathcal{F}[f](\xi) = (2\pi)^{-d/2} \int_E e^{-i\langle x, \xi \rangle} f(x)\,dx$. -/
noncomputable def unitaryFourier (f : E → ℂ) (ξ : E) : ℂ :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ x : E, Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * f x

theorem unitaryFourier_def (f : E → ℂ) (ξ : E) :
    unitaryFourier f ξ = ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
      ∫ x : E, Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * f x := rfl

theorem unitaryFourier_euclideanSpace_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourier f ξ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
      ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * f x := by
  simp [unitaryFourier]

theorem unitaryFourier_eq_fourier (f : E → ℂ) (ξ : E) :
    unitaryFourier f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [unitaryFourier, Real.fourier_eq]
  congr 2; ext x
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  rw [real_inner_smul_right]; push_cast; field_simp [hpi]

/-- The inverse unitary Fourier transform:
$\mathcal{F}^{-1}[f](x) = (2\pi)^{-d/2} \int_E e^{i\langle x, \xi \rangle} f(\xi)\,d\xi$. -/
noncomputable def unitaryFourierInv (f : E → ℂ) (x : E) : ℂ :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ ξ : E, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * f ξ

theorem unitaryFourierInv_def (f : E → ℂ) (x : E) :
    unitaryFourierInv f x = ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
      ∫ ξ : E, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * f ξ := rfl

theorem unitaryFourierInv_eq_unitaryFourier_neg (f : E → ℂ) (x : E) :
    unitaryFourierInv f x = unitaryFourier f (-x) := by
  rw [unitaryFourierInv, unitaryFourier]; congr 2; ext ξ; simp [real_inner_comm]

theorem unitaryFourierInv_eq_fourierInv (f : E → ℂ) (x : E) :
    unitaryFourierInv f x =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • 𝓕⁻ f ((2 * Real.pi)⁻¹ • x) := by
  rw [unitaryFourierInv_eq_unitaryFourier_neg, unitaryFourier_eq_fourier,
    Real.fourierInv_eq_fourier_neg, smul_neg]

variable (E) in
/-- The unitary Fourier transform as a continuous `ℂ`-linear map on `𝓢(E, ℂ)`. -/
noncomputable def unitaryFourierCLM : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi)⁻¹ (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹).ne') :
      E ≃L[ℝ] E)) ∘L (SchwartzMap.fourierTransformCLM ℂ))

@[simp] theorem unitaryFourierCLM_apply (f : 𝓢(E, ℂ)) (ξ : E) :
    unitaryFourierCLM E f ξ = unitaryFourier f ξ := by
  rw [unitaryFourier_eq_fourier]
  have heq : (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹
      (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹).ne') : E ≃L[ℝ] E) ξ = (2 * Real.pi)⁻¹ • ξ := rfl
  rw [unitaryFourierCLM, smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, heq,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]

theorem unitaryFourierCLM_coe (f : 𝓢(E, ℂ)) :
    (unitaryFourierCLM E f : E → ℂ) = unitaryFourier f := funext (unitaryFourierCLM_apply f)

variable (E) in
/-- The inverse unitary Fourier transform as a continuous `ℂ`-linear map on `𝓢(E, ℂ)`. -/
noncomputable def unitaryFourierInvCLM : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (-(2 * Real.pi)⁻¹) (neg_ne_zero.mpr
        (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹).ne')) : E ≃L[ℝ] E)) ∘L
      (SchwartzMap.fourierTransformCLM ℂ))

@[simp] theorem unitaryFourierInvCLM_apply (f : 𝓢(E, ℂ)) (x : E) :
    unitaryFourierInvCLM E f x = unitaryFourierInv f x := by
  rw [unitaryFourierInv_eq_unitaryFourier_neg, unitaryFourier_eq_fourier]
  have heq : (ContinuousLinearEquiv.smulLeft (Units.mk0 (-(2 * Real.pi)⁻¹) (neg_ne_zero.mpr
      (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹).ne')) : E ≃L[ℝ] E) x =
      (2 * Real.pi)⁻¹ • (-x) := by
    change -(2 * Real.pi)⁻¹ • x = (2 * Real.pi)⁻¹ • (-x); rw [neg_smul, smul_neg]
  rw [unitaryFourierInvCLM, smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, heq,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]

theorem unitaryFourierInvCLM_coe (f : 𝓢(E, ℂ)) :
    (unitaryFourierInvCLM E f : E → ℂ) = unitaryFourierInv f :=
  funext (unitaryFourierInvCLM_apply f)

private lemma integral_comp_twoPi_smul (h : E → ℂ) :
    ∫ ξ : E, h ξ = ((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) • ∫ w : E, h ((2 * Real.pi) • w) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Measure.integral_comp_smul volume h (2 * Real.pi),
    abs_of_pos (inv_pos.mpr (pow_pos h2pi _)), smul_smul, mul_inv_cancel₀ (pow_pos h2pi _).ne',
    one_smul]

/-- Self-adjointness of `unitaryFourierCLM` with respect to the bilinear integral pairing on
`𝓢(E, ℂ)`. -/
theorem integral_unitaryFourierCLM_mul_eq (f g : 𝓢(E, ℂ)) :
    ∫ ξ : E, unitaryFourierCLM E f ξ * g ξ = ∫ x : E, f x * unitaryFourierCLM E g x := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let g_dil : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) h2pi.ne') : E ≃L[ℝ] E) g
  have hg_dil_coe : (g_dil : E → ℂ) = fun w ↦ g ((2 * Real.pi) • w) := rfl
  have hL : ∫ ξ : E, unitaryFourierCLM E f ξ * g ξ =
      ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • ∫ w : E, 𝓕 f w * g_dil w := by
    simp_rw [unitaryFourierCLM_apply, unitaryFourier_eq_fourier]
    rw [integral_comp_twoPi_smul (fun ξ : E ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • 𝓕 (⇑f) ((2 * Real.pi)⁻¹ • ξ) * g ξ)]
    simp_rw [inv_smul_smul₀ h2pi.ne', Complex.real_smul, mul_assoc]
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    have hpowR : (2 * Real.pi) ^ Module.finrank ℝ E *
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
        (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add h2pi]; congr 1; ring
    exact_mod_cast hpowR
  have hF_dil (x : E) : 𝓕 (g_dil : E → ℂ) x =
      |(2 * Real.pi) ^ Module.finrank ℝ E|⁻¹ • 𝓕 g ((2 * Real.pi)⁻¹ • x) := by
    rw [hg_dil_coe]; exact TauCeti.fourier_comp_smul (g : E → ℂ) (2 * Real.pi) x
  rw [hL, SchwartzMap.integral_fourier_mul_eq f g_dil]
  simp_rw [SchwartzMap.fourier_coe, hF_dil, Complex.real_smul,
    abs_of_pos (pow_pos h2pi (Module.finrank ℝ E))]
  have hfact (x : E) :
      f x * ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) * 𝓕 g ((2 * Real.pi)⁻¹ • x)) =
        (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) * (f x * 𝓕 g ((2 * Real.pi)⁻¹ • x)) := by
    ring
  simp_rw [hfact, integral_const_mul, ← mul_assoc]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpowR : (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg h2pi.le, ← Real.rpow_add h2pi]; congr 1; ring
  have hpow :
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by exact_mod_cast hpowR
  dsimp only
  rw [hpow, unitaryFourierCLM_apply, unitaryFourier_eq_fourier, Complex.real_smul,
    SchwartzMap.fourier_coe, mul_left_comm]

private noncomputable def negCLE : E ≃L[ℝ] E :=
  (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv

private lemma unitaryFourierInvCLM_eq_comp_neg (h : 𝓢(E, ℂ)) :
    unitaryFourierInvCLM E h =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negCLE (E := E)) (unitaryFourierCLM E h) := by
  ext x; change unitaryFourierInvCLM E h x = unitaryFourierCLM E h (-x)
  simp [unitaryFourierInv_eq_unitaryFourier_neg]

private lemma unitaryFourierCLM_comp_neg (g : 𝓢(E, ℂ)) :
    unitaryFourierCLM E (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negCLE (E := E)) g) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negCLE (E := E)) (unitaryFourierCLM E g) := by
  ext y
  have hcoe : (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negCLE (E := E)) g) : E → ℂ) =
      fun z ↦ g (-z) := funext fun _ ↦ rfl
  have hneg : (negCLE (E := E)) y = -y := rfl
  simp only [unitaryFourierCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, unitaryFourier, hcoe, hneg]; congr 1
  rw [← integral_neg_eq_self (μ := (volume : Measure E))
    (fun z : E ↦ Complex.exp (-Complex.I * (⟪z, y⟫ : ℂ)) * g (-z))]
  simp [real_inner_comm]

/-- Self-adjointness of `unitaryFourierInvCLM` with respect to the bilinear integral pairing on
`𝓢(E, ℂ)`. -/
theorem integral_unitaryFourierInvCLM_mul_eq (f g : 𝓢(E, ℂ)) :
    ∫ x : E, unitaryFourierInvCLM E f x * g x = ∫ ξ : E, f ξ * unitaryFourierInvCLM E g ξ := by
  rw [unitaryFourierInvCLM_eq_comp_neg f, unitaryFourierInvCLM_eq_comp_neg g]
  let gNeg : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negCLE (E := E)) g
  have hcov : ∫ x : E, (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negCLE (E := E))
      (unitaryFourierCLM E f)) x * g x = ∫ x : E, unitaryFourierCLM E f x * gNeg x := by
    rw [← integral_neg_eq_self (μ := (volume : Measure E))
      (fun x : E ↦ unitaryFourierCLM E f x * gNeg x)]
    change ∫ x : E, unitaryFourierCLM E f (-x) * g x =
      ∫ x : E, unitaryFourierCLM E f (-x) * g (-(-x))
    simp
  have hgNeg : ∀ x : E, (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negCLE (E := E))
      (unitaryFourierCLM E g)) x = unitaryFourierCLM E gNeg x := fun x ↦ by
    rw [← unitaryFourierCLM_comp_neg g]
  simp_rw [hgNeg]; exact hcov.trans (integral_unitaryFourierCLM_mul_eq f gNeg)

/-- Fourier inversion on `𝓢(E, ℂ)` for `unitaryFourierCLM` and `unitaryFourierInvCLM`. -/
@[simp] theorem unitaryFourierInvCLM_unitaryFourierCLM (f : 𝓢(E, ℂ)) :
    unitaryFourierInvCLM E (unitaryFourierCLM E f) = f := by
  ext x
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [unitaryFourierInvCLM_apply, unitaryFourierInv_eq_fourierInv, Real.fourierInv_eq]
  simp_rw [Circle.smul_def, smul_eq_mul]
  rw [integral_comp_twoPi_smul (fun ξ : E ↦
    ((𝐞 ⟪ξ, (2 * Real.pi)⁻¹ • x⟫ : Submonoid.unitSphere ℂ) : ℂ) *
      (unitaryFourierCLM E f : E → ℂ) ξ),
    Complex.real_smul, Complex.real_smul]
  have hinner (w : E) : ⟪(2 * Real.pi) • w, (2 * Real.pi)⁻¹ • x⟫ = ⟪w, x⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul]
  simp_rw [hinner, unitaryFourierCLM_apply, unitaryFourier_eq_fourier, inv_smul_smul₀ h2pi.ne',
    Complex.real_smul]
  have hpull :
      ∫ w : E, ((𝐞 ⟪w, x⟫ : Submonoid.unitSphere ℂ) : ℂ) *
          ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * 𝓕 (⇑f) w) =
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          ∫ w : E, ((𝐞 ⟪w, x⟫ : Submonoid.unitSphere ℂ) : ℂ) * 𝓕 (⇑f) w := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
  rw [hpull, ← mul_assoc, ← mul_assoc]
  have hcancelR : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (2 * Real.pi) ^ Module.finrank ℝ E * (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2pi, ← Real.rpow_add h2pi]
    convert Real.rpow_zero (2 * Real.pi) using 2; ring
  have hcancel :
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hcancelR
  rw [hcancel, one_mul]
  have hinv := f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable
  simpa [Real.fourierInv_eq, Circle.smul_def, SchwartzMap.fourier_coe] using congrFun hinv x

/-- Inverse Fourier inversion on `𝓢(E, ℂ)` for `unitaryFourierCLM` and `unitaryFourierInvCLM`. -/
@[simp] theorem unitaryFourierCLM_unitaryFourierInvCLM (f : 𝓢(E, ℂ)) :
    unitaryFourierCLM E (unitaryFourierInvCLM E f) = f := by
  rw [unitaryFourierInvCLM_eq_comp_neg, unitaryFourierCLM_comp_neg,
    ← unitaryFourierInvCLM_eq_comp_neg]
  exact unitaryFourierInvCLM_unitaryFourierCLM f

/-- Differentiation rule for `unitaryFourierCLM`:
`unitaryFourierCLM E (∂_{m} f) ξ = (Complex.I * ⟪ξ, m⟫) * unitaryFourierCLM E f ξ`. -/
theorem unitaryFourierCLM_lineDerivOp (f : 𝓢(E, ℂ)) (m : E) (ξ : E) :
    unitaryFourierCLM E (∂_{m} f) ξ = (Complex.I * (⟪ξ, m⟫ : ℂ)) * unitaryFourierCLM E f ξ := by
  simp only [unitaryFourierCLM_apply, unitaryFourier_eq_fourier, ← SchwartzMap.fourier_coe]
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have hm : (inner ℝ · m : E → ℝ).HasTemperateGrowth := by fun_prop
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hm, real_inner_smul_left,
    Complex.real_smul, Complex.real_smul, smul_eq_mul, SchwartzMap.fourier_coe]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  push_cast; field_simp [hpi]
  rw [Complex.real_smul]; ring

/-- Continuous linear equivalence between `𝓢(E, ℂ)` and itself given by `unitaryFourierCLM`. -/
noncomputable def unitaryFourierCLE : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) where
  toFun := unitaryFourierCLM E; map_add' := (unitaryFourierCLM E).map_add
  map_smul' := (unitaryFourierCLM E).map_smul; invFun := unitaryFourierInvCLM E
  left_inv := unitaryFourierInvCLM_unitaryFourierCLM
  right_inv := unitaryFourierCLM_unitaryFourierInvCLM
  continuous_toFun := (unitaryFourierCLM E).continuous
  continuous_invFun := (unitaryFourierInvCLM E).continuous

variable (E) in
/-- The unitary Fourier transform on tempered distributions `𝓢'(E, ℂ)`. -/
noncomputable def unitaryFourierTD : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (unitaryFourierCLM E)

@[simp] theorem unitaryFourierTD_apply (u : 𝓢'(E, ℂ)) (g : 𝓢(E, ℂ)) :
    unitaryFourierTD E u g = u (unitaryFourierCLM E g) := rfl

variable (E) in
/-- The inverse unitary Fourier transform on tempered distributions `𝓢'(E, ℂ)`. -/
noncomputable def unitaryFourierInvTD : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (unitaryFourierInvCLM E)

@[simp] theorem unitaryFourierInvTD_apply (u : 𝓢'(E, ℂ)) (g : 𝓢(E, ℂ)) :
    unitaryFourierInvTD E u g = u (unitaryFourierInvCLM E g) := rfl

/-- `unitaryFourierTD` extends `unitaryFourierCLM` on `𝓢(E, ℂ)`. -/
theorem unitaryFourierTD_coe_schwartz (f : 𝓢(E, ℂ)) :
    unitaryFourierTD E (f : 𝓢'(E, ℂ)) = (unitaryFourierCLM E f : 𝓢'(E, ℂ)) := by
  ext g; simp only [unitaryFourierTD_apply, SchwartzMap.coe_apply, smul_eq_mul]
  exact integral_unitaryFourierCLM_mul_eq g f

@[simp] theorem unitaryFourierInvTD_unitaryFourierTD (u : 𝓢'(E, ℂ)) :
    unitaryFourierInvTD E (unitaryFourierTD E u) = u := by ext g; simp

@[simp] theorem unitaryFourierTD_unitaryFourierInvTD (u : 𝓢'(E, ℂ)) :
    unitaryFourierTD E (unitaryFourierInvTD E u) = u := by ext g; simp

end UnitaryFourier

/-! ### Quadratic phase distributions and their Fourier transforms -/

section QuadraticPhase

section QuadExpBasic
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- The oscillatory quadratic exponential $e^{i \frac{1}{2} \langle A x, x \rangle}$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadExp (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (Complex.I * (1 / 2) * (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ))

theorem quadExp_def (x : EuclideanSpace ℝ (Fin n)) :
    quadExp A x = Complex.exp (Complex.I * (1 / 2) * (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) := rfl

theorem quadExp_apply (x : EuclideanSpace ℝ (Fin n)) :
    quadExp A x = Complex.exp (Complex.I * (1 / 2) * (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) := rfl

theorem quadExp_neg (x : EuclideanSpace ℝ (Fin n)) :
    quadExp (-A) x = Complex.exp (-Complex.I * (1 / 2) * (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) := by
  simp only [quadExp, map_neg, LinearMap.neg_apply, inner_neg_left, Complex.ofReal_neg]
  congr 1; ring

@[simp] theorem norm_quadExp (x : EuclideanSpace ℝ (Fin n)) : ‖quadExp A x‖ = 1 := by
  rw [quadExp, Complex.norm_exp]; simp [Complex.mul_re]

@[fun_prop] theorem hasTemperateGrowth_quadExp : (quadExp A).HasTemperateGrowth := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • ((innerSL ℝ).comp (Matrix.toEuclideanLin A).toContinuousLinearMap)
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ L x x
  have hq_fderiv (x : EuclideanSpace ℝ (Fin n)) : HasFDerivAt q (L x + L.flip x) x := by
    have h1 := (L.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
    have h2 : L x ∘L ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + L.flip x =
        L x + L.flip x := by ext h; simp
    exact h2 ▸ h1
  have hq_tg : q.HasTemperateGrowth := by
    refine Function.HasTemperateGrowth.of_fderiv (k := 2) (C := ‖L‖) ?_
      (fun x ↦ (hq_fderiv x).differentiableAt) fun x ↦ ?_
    · rw [show fderiv ℝ q = fun x ↦ (L + L.flip) x from funext fun x ↦ (hq_fderiv x).fderiv]
      exact (L + L.flip).hasTemperateGrowth
    · calc ‖L x x‖ ≤ ‖L‖ * ‖x‖ * ‖x‖ := L.le_opNorm₂ x x
        _ = ‖L‖ * ‖x‖ ^ 2 := by ring
        _ ≤ ‖L‖ * (1 + ‖x‖) ^ 2 := by gcongr; linarith [norm_nonneg x]
  have hcomp : quadExp A = (fun t : ℝ ↦ Complex.exp (t * Complex.I)) ∘ q := by
    ext x; simp [quadExp, q, L, innerSL_apply_apply, mul_comm, mul_assoc]
  rw [hcomp]; exact Complex.hasTemperateGrowth_exp_mul_I.comp hq_tg

/-- The tempered distribution associated to the quadratic exponential `quadExp A`. -/
noncomputable def quadExpTD : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  (hasTemperateGrowth_quadExp A).toTemperedDistribution volume

@[simp] theorem quadExpTD_apply (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    quadExpTD A g = ∫ x : EuclideanSpace ℝ (Fin n), g x * quadExp A x :=
  Function.HasTemperateGrowth.toTemperedDistribution_apply volume
    (hasTemperateGrowth_quadExp A) g

end QuadExpBasic

section SymmSignature
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- For a real symmetric matrix `A`, `Matrix.signature A` equals the sum of signs of its
eigenvalues from `Matrix.IsHermitian.eigenvalues`. -/
theorem isSymm_signature_eq_sum_sign (hA : A.IsSymm) :
    Matrix.signature A = ∑ i : Fin n,
      if 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i then (1 : ℤ)
      else if (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i < 0 then -1 else 0 := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU : U.transpose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hP : IsUnit U.transpose.det :=
    isUnit_iff_exists_inv.mpr ⟨U.det, by rw [← Matrix.det_mul, hU, Matrix.det_one]⟩
  have hdiag : U.transpose * A * U.transpose.transpose = Matrix.diagonal hH.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.transpose_transpose] using hH.conjStarAlgAut_star_eigenvectorUnitary
  exact Matrix.signature_eq_of_congr_diagonal hP hdiag

private lemma isHermitian_eigenvalues_ne_zero (hA : A.IsSymm) (hdet : A.det ≠ 0) (i : Fin n) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ≠ 0 := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hprod : A.det = ∏ j : Fin n, hH.eigenvalues j := by simpa using hH.det_eq_prod_eigenvalues
  rw [hprod, Finset.prod_ne_zero_iff] at hdet; exact hdet i (Finset.mem_univ i)

private lemma isHermitian_card_neg_eigenvalues (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    (Finset.univ.filter fun i : Fin n ↦
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i < 0).card =
      n - (Finset.univ.filter fun i : Fin n ↦
        0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i).card := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hunion : (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i) ∪
      (Finset.univ.filter fun i : Fin n ↦ hH.eigenvalues i < 0) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (isHermitian_eigenvalues_ne_zero hA hdet i).symm
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i)
      (Finset.univ.filter fun i : Fin n ↦ hH.eigenvalues i < 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_fin] at hcard; omega

/-- For a real symmetric nonsingular matrix `A` with `p` positive and `n - p` negative
eigenvalues, `Matrix.signature A = p - (n - p)`. -/
theorem isSymm_signature_eq_pos_sub_neg (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let p : ℕ := (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i).card
    Matrix.signature A = (p : ℤ) - ((n - p : ℕ) : ℤ) := by
  intro hH p; rw [isSymm_signature_eq_sum_sign hA]
  have hsplit : (∑ i : Fin n, if 0 < hH.eigenvalues i then (1 : ℤ)
        else if hH.eigenvalues i < 0 then -1 else 0) =
      (∑ i : Fin n, if 0 < hH.eigenvalues i then (1 : ℤ) else 0) -
        (∑ i : Fin n, if hH.eigenvalues i < 0 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rcases lt_or_gt_of_ne (isHermitian_eigenvalues_ne_zero hA hdet i) with hi | hi <;>
        simp [hi, hi.not_gt]
  rw [hsplit]; simp only [Finset.sum_boole]; rw [isHermitian_card_neg_eigenvalues hA hdet]

/-- Equivalence with the root-multiplicity definition of signature from `A.charpoly.roots`. -/
theorem isSymm_signature_eq_charpoly_roots_count (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    Matrix.signature A =
      ((A.charpoly.roots.countP (fun r ↦ decide (0 < r)) : ℕ) : ℤ) -
        ((A.charpoly.roots.countP (fun r ↦ decide (r < 0)) : ℕ) : ℤ) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hroots : A.charpoly.roots = Multiset.map hH.eigenvalues Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id, Function.comp_id] using hH.roots_charpoly_eq_eigenvalues
  rw [hroots, Multiset.countP_map, Multiset.countP_map,
    isSymm_signature_eq_pos_sub_neg hA hdet, ← isHermitian_card_neg_eigenvalues hA hdet]
  simp only [Finset.card_def, Finset.filter_val]; congr 2

end SymmSignature

private lemma twoPi_half_cancel {c : ℝ} (hc : 0 < c) :
    (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi / c) ^ (1 / 2 : ℝ) = c ^ (-(1 / 2 : ℝ)) := by
  rw [Real.div_rpow (by positivity) hc.le, mul_div_assoc', ← Real.rpow_add (by positivity),
    neg_add_cancel, Real.rpow_zero, one_div, ← Real.rpow_neg hc.le]

private noncomputable def dampedGauss1D (r : ℝ) (ε w : ℝ) : ℂ :=
  ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) *
    ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I * ((r / 2 : ℝ) : ℂ))) ^ (1 / 2 : ℂ) *
    Complex.exp (-((w : ℂ) ^ 2) / (4 * ((ε : ℂ) - Complex.I * ((r / 2 : ℝ) : ℂ))))

private noncomputable def targetQuad1D (r w : ℝ) : ℂ :=
  ((|r| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (Real.pi / 4 * ((if 0 < r then (1 : ℤ) else -1 : ℤ) : ℂ))) *
    Complex.exp (-Complex.I * (1 / 2) * ((r⁻¹ : ℝ) : ℂ) * (w : ℂ) ^ 2)

private lemma norm_dampedGauss1D_le {r : ℝ} (hr : r ≠ 0) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    ‖dampedGauss1D r ε w‖ ≤ |r| ^ (-(1 / 2 : ℝ)) := by
  let z : ℂ := (ε : ℂ) - Complex.I * ((r / 2 : ℝ) : ℂ)
  have hz_ne : z ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [z] at this; linarith
  have hz_norm_ge : |r| / 2 ≤ ‖z‖ := by simpa [z, abs_div] using Complex.abs_im_le_norm z
  have hexp_le : ‖Complex.exp (-((w : ℂ) ^ 2) / (4 * z))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have h1 : ((w : ℂ) ^ 2 / (4 * z)) = (((w ^ 2 / 4 : ℝ) : ℂ) * z⁻¹) := by
      push_cast; rw [div_mul_eq_div_div, div_eq_mul_inv]
    have hdiv : (-((w : ℂ) ^ 2) / (4 * z)).re = -((w ^ 2 / 4) * (z.re / Complex.normSq z)) := by
      rw [neg_div, Complex.neg_re, h1, Complex.re_ofReal_mul, Complex.inv_re]
    rw [hdiv, Left.neg_nonpos_iff]
    have hnsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
    have hz_re : z.re = ε := by simp [z]
    rw [hz_re]; positivity
  have hpi_z_ne : (Real.pi : ℂ) / z ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz_ne
  have hcpow_le : ‖((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ)‖ ≤ (2 * Real.pi / |r|) ^ (1 / 2 : ℝ) := by
    have hnorm : ‖((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ)‖ = (Real.pi / ‖z‖) ^ (1 / 2 : ℝ) := by
      rw [Complex.cpow_def_of_ne_zero hpi_z_ne, Complex.norm_exp]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.log_re, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hpi_z_ne)]
      simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [hnorm]; refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [div_le_div_iff₀ (norm_pos_iff.mpr hz_ne) (abs_pos.mpr hr)]
    calc Real.pi * |r| = (2 * Real.pi) * (|r| / 2) := by ring
      _ ≤ (2 * Real.pi) * ‖z‖ := mul_le_mul_of_nonneg_left hz_norm_ge (by positivity)
  rw [dampedGauss1D, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ‖((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ)‖ *
        ‖Complex.exp (-((w : ℂ) ^ 2) / (4 * z))‖
      ≤ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi / |r|) ^ (1 / 2 : ℝ) * 1 := by gcongr
    _ = |r| ^ (-(1 / 2 : ℝ)) := by rw [mul_one, twoPi_half_cancel (abs_pos.mpr hr)]

private lemma tendsto_dampedGauss1D {r : ℝ} (hr : r ≠ 0) (w : ℝ) :
    Tendsto (fun ε : ℝ ↦ dampedGauss1D r ε w) (𝓝[>] 0) (𝓝 (targetQuad1D r w)) := by
  let z : ℝ → ℂ := fun ε ↦ (ε : ℂ) - Complex.I * ((r / 2 : ℝ) : ℂ)
  let z₀ : ℂ := -Complex.I * ((r / 2 : ℝ) : ℂ)
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (div_ne_zero hr two_ne_zero))
  have hpi_z₀ : (Real.pi : ℂ) / z₀ = Complex.I * ((2 * Real.pi / r : ℝ) : ℂ) := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    push_cast [z₀]; field_simp [hrC, Complex.I_ne_zero]; rw [Complex.I_sq]
  have hslit : (Real.pi : ℂ) / z₀ ∈ Complex.slitPlane := by
    right; rw [hpi_z₀]; simp [div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hr]
  have hz_tend : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
    have hz0 : z 0 = z₀ := by simp [z, z₀]
    rw [← hz0]
    exact tendsto_nhdsWithin_of_tendsto_nhds
      ((Complex.continuous_ofReal.sub continuous_const).tendsto 0)
  have hcpow_tend :=
    (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).tendsto.comp
      (tendsto_const_nhds.div hz_tend hz₀_ne)
  have hexp_tend :
      Tendsto (fun ε : ℝ ↦ Complex.exp (-((w : ℂ) ^ 2) / (4 * z ε))) (𝓝[>] 0)
        (𝓝 (Complex.exp (-((w : ℂ) ^ 2) / (4 * z₀)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.div (tendsto_const_nhds.mul hz_tend)
        (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hz₀_ne))
  have hexp_eq : -((w : ℂ) ^ 2) / (4 * z₀) =
      -Complex.I * (1 / 2) * ((r⁻¹ : ℝ) : ℂ) * (w : ℂ) ^ 2 := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    push_cast [z₀]; field_simp [hrC, Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num
  have hlog_calc {c : ℝ} (hc : 0 < c) {u : ℂ} (hu1 : ‖u‖ = 1) :
      (((c : ℂ) * u) ^ (1 / 2 : ℂ)) =
        ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp ((u.arg / 2 : ℝ) * Complex.I) := by
    have hcu : (c : ℂ) * u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
      (norm_ne_zero_iff.mp (by rw [hu1]; exact one_ne_zero))
    have hnorm_cu : ‖(c : ℂ) * u‖ = c := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hu1, mul_one]
    rw [Complex.cpow_def_of_ne_zero hcu, Complex.log, hnorm_cu, Complex.arg_real_mul u hc]
    have hmul : (↑(Real.log c) + ↑u.arg * Complex.I) * (1 / 2 : ℂ) =
        ↑(Real.log c * (1 / 2)) + ↑(u.arg / 2) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hc]
  have hpre_eq :
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.pi : ℂ) / z₀) ^ (1 / 2 : ℂ)) =
        ((|r| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi / 4 * ((if 0 < r then (1 : ℤ) else -1 : ℤ) : ℂ))) := by
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · have hc : 0 < 2 * Real.pi / (-r) := div_pos (by positivity) (neg_pos.mpr hrneg)
      rw [show (Real.pi : ℂ) / z₀ = ((2 * Real.pi / (-r) : ℝ) : ℂ) * (-Complex.I) by
          rw [hpi_z₀]; push_cast; ring, hlog_calc hc (by simp), Complex.arg_neg_I, ← mul_assoc,
        show (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((2 * Real.pi / (-r)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((|r| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) by
          norm_cast; rw [abs_of_neg hrneg, twoPi_half_cancel (neg_pos.mpr hrneg)]]
      congr 2; simp [hrneg.not_gt]; ring
    · have hc : 0 < 2 * Real.pi / r := div_pos (by positivity) hrpos
      rw [show (Real.pi : ℂ) / z₀ = ((2 * Real.pi / r : ℝ) : ℂ) * Complex.I by
          rw [hpi_z₀, mul_comm], hlog_calc hc (by simp), Complex.arg_I, ← mul_assoc,
        show (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((2 * Real.pi / r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((|r| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) by
          norm_cast; rw [abs_of_pos hrpos, twoPi_half_cancel hrpos]]
      congr 2; simp [hrpos]; ring
  dsimp only [targetQuad1D]; rw [← hexp_eq, ← hpre_eq]
  exact (tendsto_const_nhds.mul hcpow_tend).mul hexp_tend

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_finset_prod' {ι α M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_prod' {ι α M : Type*} [CommMonoid M] [TopologicalSpace α]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Pairing identity for the Fourier transform of the quadratic exponential `quadExp A`:
for a real symmetric nonsingular matrix `A` and any Schwartz test function `g`,
`∫ x, unitaryFourierCLM _ g x * quadExp A x = C_A * ∫ ξ, g ξ * quadExp (-A⁻¹) ξ`
with `C_A = exp (I * (π / 4) * signature A) / |det A|^{1/2}`. -/
theorem integral_unitaryFourier_mul_quadExp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin n), unitaryFourierCLM _ g x * quadExp A x =
      (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
        ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        ∫ ξ : EuclideanSpace ℝ (Fin n), g ξ * quadExp (-A⁻¹) ξ := by
  let E := EuclideanSpace ℝ (Fin n)
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let b : OrthonormalBasis (Fin n) ℝ E := hH.eigenvectorBasis
  let a : Fin n → ℝ := hH.eigenvalues
  have ha_ne : ∀ i : Fin n, a i ≠ 0 := isHermitian_eigenvalues_ne_zero hA hdet
  have hAb (i : Fin n) : Matrix.toEuclideanLin A (b i) = a i • b i := by
    ext j; change (A.mulVec (b i).ofLp) j = a i * (b i).ofLp j
    exact congrFun (hH.mulVec_eigenvectorBasis i) j
  have hAinv_b (i : Fin n) : Matrix.toEuclideanLin A⁻¹ (b i) = (a i)⁻¹ • b i := by
    have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
    have hcomp : Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A (b i)) = b i := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hmul, Matrix.toLpLin_one]; rfl
    rw [hAb i, map_smul] at hcomp
    simpa [smul_smul, inv_mul_cancel₀ (ha_ne i)] using congrArg (fun v : E ↦ (a i)⁻¹ • v) hcomp
  have hquad_on (M : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
      (hMb : ∀ i, Matrix.toEuclideanLin M (b i) = μ i • b i) (x : E) :
      ⟪Matrix.toEuclideanLin M x, x⟫ = ∑ i : Fin n, μ i * (b.repr x i) ^ 2 := by
    have hx : x = ∑ i : Fin n, b.repr x i • b i := by
      simpa [b.repr_apply_apply] using (b.sum_repr' x).symm
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, hMb, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite_eq']; ring
  have hquad_A := hquad_on A a hAb
  have hquad_Ainv (ξ : E) :
      ⟪Matrix.toEuclideanLin (-A⁻¹) ξ, ξ⟫ = -∑ i : Fin n, (a i)⁻¹ * (b.repr ξ i) ^ 2 := by
    rw [map_neg, LinearMap.neg_apply, inner_neg_left, hquad_on A⁻¹ (fun i ↦ (a i)⁻¹) hAinv_b ξ]
  let φ : ℝ → E → ℂ := fun ε x ↦ Complex.exp (-(ε : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) * quadExp A x
  have hquad_cont : Continuous (quadExp A) := Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.inner
      continuous_id)))
  have hφ_cont (ε : ℝ) : Continuous (φ ε) := (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2)))).mul hquad_cont
  have hφ_norm (ε : ℝ) (x : E) : ‖φ ε x‖ = Real.exp (-ε * ‖x‖ ^ 2) := by
    dsimp only [φ]
    rw [norm_mul, norm_quadExp, mul_one, Complex.norm_exp,
      show (-(ε : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re = -ε * ‖x‖ ^ 2 by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]]
  have hφ_int (ε : ℝ) (hε : 0 < ε) : Integrable (φ ε) := by
    refine ⟨(hφ_cont ε).aestronglyMeasurable, ?_⟩
    rw [← hasFiniteIntegral_norm_iff]; simp_rw [hφ_norm ε]
    have hg : Integrable (fun x : E ↦ Complex.exp (-(ε : ℂ) * ((‖x‖ : ℂ) ^ 2))) := by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (show 0 < (ε : ℂ).re by simpa using hε) 0 (0 : E)
    have hgn : (fun x : E ↦ ‖Complex.exp (-(ε : ℂ) * ((‖x‖ : ℂ) ^ 2))‖) =
        fun x : E ↦ Real.exp (-ε * ‖x‖ ^ 2) := funext fun x ↦ by
      rw [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    exact (hgn ▸ hg.norm).2
  have hLHS_tend : Tendsto (fun ε : ℝ ↦ ∫ x : E, unitaryFourierCLM E g x * φ ε x) (𝓝[>] 0)
      (𝓝 (∫ x : E, unitaryFourierCLM E g x * quadExp A x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : E ↦ ‖unitaryFourierCLM E g x‖) ?_ ?_ (unitaryFourierCLM E g).integrable.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact ((unitaryFourierCLM E g).continuous.mul (hφ_cont ε)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); filter_upwards with x
      rw [norm_mul, hφ_norm ε x]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (sq_nonneg _))
    · filter_upwards with x
      have hc : Continuous (fun ε : ℝ ↦ φ ε x) :=
        (Complex.continuous_exp.comp (by fun_prop)).mul continuous_const
      have h1 : φ 0 x = quadExp A x := by dsimp [φ]; simp
      have h0 : Tendsto (fun ε : ℝ ↦ φ ε x) (𝓝[>] 0) (𝓝 (quadExp A x)) :=
        h1 ▸ tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
      simpa using tendsto_const_nhds.mul h0
  have hfubini (ε : ℝ) (hε : 0 < ε) :
      ∫ x : E, unitaryFourierCLM E g x * φ ε x = ∫ ξ : E, g ξ * unitaryFourier (φ ε) ξ := by
    let c : ℂ := (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)
    have hL : ∫ x : E, unitaryFourierCLM E g x * φ ε x =
        c * ∫ x : E, ∫ ξ : E, g ξ * (Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * φ ε x) := by
      dsimp only [E]
      simp_rw [unitaryFourierCLM_apply, unitaryFourier_euclideanSpace_apply, Complex.real_smul,
        mul_assoc]
      rw [integral_const_mul]
      refine congrArg (c * ·) (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
      dsimp only; rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [real_inner_comm]; ring)
    have hR : ∫ ξ : E, g ξ * unitaryFourier (φ ε) ξ =
        c * ∫ ξ : E, ∫ x : E, g ξ * (Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * φ ε x) := by
      dsimp only [E]
      simp_rw [unitaryFourier_euclideanSpace_apply, Complex.real_smul, mul_left_comm (g _)]
      rw [integral_const_mul]
      refine congrArg (c * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_))
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    have hint_prod :
        Integrable (fun p : E × E ↦ g p.2 * (Complex.exp (-Complex.I * (⟪p.1, p.2⟫ : ℂ)) * φ ε p.1))
          (volume.prod volume) := by
      refine ((hφ_int ε hε).norm.mul_prod g.integrable.norm).mono ?_ ?_
      · exact ((g.continuous.comp continuous_snd).mul (((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd))).cexp).mul
          ((hφ_cont ε).comp continuous_fst))).aestronglyMeasurable
      · filter_upwards with ⟨x, ξ⟩
        have hnorm : ‖Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp [Complex.mul_re]
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          norm_mul, norm_mul, hnorm, one_mul, mul_comm]
    rw [hL, hR, integral_integral_swap hint_prod]
  have heval (ε : ℝ) (hε : 0 < ε) (ξ : E) :
      unitaryFourier (φ ε) ξ = ∏ i : Fin n, dampedGauss1D (a i) ε (b.repr ξ i) := by
    dsimp only [E]; rw [unitaryFourier_euclideanSpace_apply, Complex.real_smul]
    let e₀ := b.repr.symm
    rw [← e₀.measurePreserving.integral_comp e₀.toHomeomorph.measurableEmbedding
        (fun x : E ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * φ ε x),
      ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
        (fun y : E ↦ Complex.exp (-Complex.I * (⟪e₀ y, ξ⟫ : ℂ)) * φ ε (e₀ y))]
    have hsimp :
        (fun v : Fin n → ℝ ↦
          Complex.exp (-Complex.I * (⟪e₀ (WithLp.toLp 2 v), ξ⟫ : ℂ)) * φ ε (e₀ (WithLp.toLp 2 v))) =
        fun v : Fin n → ℝ ↦ ∏ i : Fin n,
          Complex.exp (-((ε : ℂ) - Complex.I * ((a i / 2 : ℝ) : ℂ)) * (v i : ℂ) ^ 2 +
            (-Complex.I * (b.repr ξ i : ℂ)) * (v i : ℂ)) := by
      ext v; let x : E := e₀ (WithLp.toLp 2 v)
      have hrepr : b.repr x = WithLp.toLp 2 v := by simp [x, e₀]
      have hx_repr (i : Fin n) : b.repr x i = v i := by rw [hrepr]
      have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
        rw [← LinearIsometryEquiv.norm_map b.repr x, hrepr, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]
      have hx_inner : ⟪x, ξ⟫ = ∑ i : Fin n, v i * b.repr ξ i := by
        rw [← b.repr.inner_map_map x ξ, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hx_repr i]; change (b.repr ξ i) * v i = v i * b.repr ξ i; ring
      have hx_quad : ⟪Matrix.toEuclideanLin A x, x⟫ = ∑ i : Fin n, a i * (v i) ^ 2 := by
        rw [hquad_A x]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hx_repr i]
      rw [← Complex.exp_sum]; simp only [φ, quadExp, ← Complex.exp_add]; congr 1
      change -Complex.I * (⟪x, ξ⟫ : ℂ) + (-(ε : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * (1 / 2) * (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) =
        ∑ i : Fin n, (-((ε : ℂ) - Complex.I * ((a i / 2 : ℝ) : ℂ)) * (v i : ℂ) ^ 2 +
          (-Complex.I * (b.repr ξ i : ℂ)) * (v i : ℂ))
      rw [hx_norm, hx_inner, hx_quad]; push_cast; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    change (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ∫ v : Fin n → ℝ, Complex.exp
        (-Complex.I * (⟪e₀ (WithLp.toLp 2 v), ξ⟫ : ℂ)) * φ ε (e₀ (WithLp.toLp 2 v)) =
      ∏ i : Fin n, dampedGauss1D (a i) ε (b.repr ξ i)
    rw [hsimp, integral_fintype_prod_volume_eq_prod (f := fun i (t : ℝ) ↦ Complex.exp
      (-((ε : ℂ) - Complex.I * ((a i / 2 : ℝ) : ℂ)) * (t : ℂ) ^ 2 +
        (-Complex.I * (b.repr ξ i : ℂ)) * (t : ℂ)))]
    have hpow2pi : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        ∏ _i : Fin n, (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      have hpowR : (2 * Real.pi) ^ (-(n : ℝ) / 2) = ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ^ n := by
        rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) n, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow, hpowR]
    rw [hpow2pi, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hint1D := integral_cexp_quadratic
      (by simpa using hε : (-((ε : ℂ) - Complex.I * ((a i / 2 : ℝ) : ℂ))).re < 0)
      (-Complex.I * (b.repr ξ i : ℂ)) 0
    simp only [add_zero, neg_neg, zero_sub] at hint1D; rw [hint1D, ← mul_assoc]; congr 2
    have hsq : (-Complex.I * (b.repr ξ i : ℂ)) ^ 2 = -(b.repr ξ i : ℂ) ^ 2 := by
      calc (-Complex.I * (b.repr ξ i : ℂ)) ^ 2 = Complex.I ^ 2 * (b.repr ξ i : ℂ) ^ 2 := by ring
        _ = -(b.repr ξ i : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    have hden : (4 : ℂ) * -((ε : ℂ) - Complex.I * ((a i / 2 : ℝ) : ℂ)) =
        -(4 * ((ε : ℂ) - Complex.I * ((a i / 2 : ℝ) : ℂ))) := by ring
    rw [hsq, hden, neg_div_neg_eq, neg_div]
  have hdet_eq : |A.det| ^ (-(1 / 2 : ℝ)) = ∏ i : Fin n, |a i| ^ (-(1 / 2 : ℝ)) := by
    have hprod : A.det = ∏ i : Fin n, a i := by simpa using hH.det_eq_prod_eigenvalues
    rw [hprod, Finset.abs_prod]; exact finset_prod_rpow _ _ (fun i _ ↦ abs_nonneg _) _
  have hRHS_tend :
      Tendsto (fun ε : ℝ ↦ ∫ ξ : E, g ξ * unitaryFourier (φ ε) ξ) (𝓝[>] 0)
        (𝓝 ((Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
            ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * ∫ ξ : E, g ξ * quadExp (-A⁻¹) ξ)) := by
    have hlim_fn (ξ : E) :
        Tendsto (fun ε : ℝ ↦ g ξ * unitaryFourier (φ ε) ξ) (𝓝[>] 0)
          (𝓝 (g ξ * ((Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
              ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * quadExp (-A⁻¹) ξ))) := by
      have hprod_tend := tendsto_finset_prod' Finset.univ
        fun i (_ : i ∈ Finset.univ) ↦ tendsto_dampedGauss1D (ha_ne i) (b.repr ξ i)
      have htarget : ∏ i : Fin n, targetQuad1D (a i) (b.repr ξ i) =
          (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
            ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * quadExp (-A⁻¹) ξ := by
        simp_rw [targetQuad1D]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
        have h1 : (∏ i : Fin n, ((|a i| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
            (|A.det| ^ (1 / 2 : ℝ) : ℝ)⁻¹ := by
          norm_cast; rw [← hdet_eq, Real.rpow_neg (abs_nonneg A.det)]
        have h2 : (∑ i : Fin n,
            Complex.I * (Real.pi / 4 * ((if 0 < a i then (1 : ℤ) else -1 : ℤ) : ℂ))) =
            Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ)) := by
          rw [isSymm_signature_eq_sum_sign hA]; simp_rw [← Finset.mul_sum]; congr 2; push_cast
          refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [a, hH]
          rcases lt_or_gt_of_ne (ha_ne i) with hi | hi
          · have hlt : hH.eigenvalues i < 0 := hi; simp [hlt, hlt.not_gt]
          · have hgt : 0 < hH.eigenvalues i := hi; simp [hgt]
        have h3 : (∑ i : Fin n, -Complex.I * (1 / 2) * (((a i)⁻¹ : ℝ) : ℂ) * (b.repr ξ i : ℂ) ^ 2) =
            Complex.I * (1 / 2) * (⟪Matrix.toEuclideanLin (-A⁻¹) ξ, ξ⟫ : ℂ) := by
          rw [hquad_Ainv ξ]; push_cast; rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1, h2, h3, div_eq_mul_inv, quadExp, Complex.ofReal_inv]; ring
      rw [← htarget]
      exact (tendsto_const_nhds.mul hprod_tend).congr' (Filter.EventuallyEq.symm <|
        Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by dsimp only; rw [heval ε hε ξ])
    have hRHS_eq : ∫ ξ : E, g ξ * ((Complex.exp (Complex.I * (Real.pi / 4 *
            (Matrix.signature A : ℂ))) / ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          quadExp (-A⁻¹) ξ) = (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
          ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * ∫ ξ : E, g ξ * quadExp (-A⁻¹) ξ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
    rw [← hRHS_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ : E ↦ |A.det| ^ (-(1 / 2 : ℝ)) * ‖g ξ‖) ?_ ?_ (g.integrable.norm.const_mul _)
      (Filter.Eventually.of_forall hlim_fn)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [show (fun ξ : E ↦ g ξ * unitaryFourier (φ ε) ξ) =
          fun ξ : E ↦ g ξ * ∏ i : Fin n, dampedGauss1D (a i) ε (b.repr ξ i) from
        funext fun ξ ↦ congrArg (g ξ * ·) (heval ε hε ξ)]
      refine (g.continuous.mul (continuous_finset_prod' Finset.univ fun i _ ↦
        continuous_const.mul (Complex.continuous_exp.comp (by fun_prop)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); filter_upwards with ξ
      rw [heval ε hε ξ, norm_mul, norm_prod, mul_comm ‖g ξ‖]; gcongr; rw [hdet_eq]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ norm_dampedGauss1D_le (ha_ne i) hε (b.repr ξ i)
  have hL_eq_R : (fun ε : ℝ ↦ ∫ x : E, unitaryFourierCLM E g x * φ ε x) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ∫ ξ : E, g ξ * unitaryFourier (φ ε) ξ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hfubini ε hε
  exact tendsto_nhds_unique (hLHS_tend.congr' hL_eq_R) hRHS_tend

/-- **Fourier transform of the quadratic phase distribution**: for a real symmetric nonsingular
matrix `A`,
$\mathcal{F}[e^{i \frac{1}{2} \langle A x, x \rangle}] =
\frac{e^{i \frac{\pi}{4} \mathrm{sgn}\,A}}{|\det A|^{1/2}}
e^{-i \frac{1}{2} \langle A^{-1} \xi, \xi \rangle}$
in $\mathcal{S}'(\mathbb{R}^n)$. -/
theorem unitaryFourierTD_quadExpTD {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) :
    unitaryFourierTD _ (quadExpTD A) =
      (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
        ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) • quadExpTD (-A⁻¹) := by
  ext g; simp only [unitaryFourierTD_apply, quadExpTD_apply, smul_apply, smul_eq_mul]
  exact integral_unitaryFourier_mul_quadExp hA hdet g

/-- The one-dimensional oscillatory quadratic exponential $x \mapsto e^{i \frac{a}{2} x^2}$. -/
noncomputable def quadExpReal (a : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (1 / 2) * ((a * x ^ 2 : ℝ) : ℂ))

theorem quadExpReal_def (a x : ℝ) :
    quadExpReal a x = Complex.exp (Complex.I * (1 / 2) * ((a * x ^ 2 : ℝ) : ℂ)) := rfl

@[fun_prop]
theorem hasTemperateGrowth_quadExpReal (a : ℝ) : (quadExpReal a).HasTemperateGrowth := by
  have hcomp : quadExpReal a = (fun t : ℝ ↦ Complex.exp (t * Complex.I)) ∘
      fun x : ℝ ↦ (1 / 2 : ℝ) * (a * x ^ 2) := by
    ext x; simp only [quadExpReal, Function.comp_apply]; congr 1; push_cast; ring
  rw [hcomp]; exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).mul ((Function.HasTemperateGrowth.const a).mul
      ((ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth.pow 2)))

/-- The tempered distribution on `ℝ` associated to $x \mapsto e^{i \frac{a}{2} x^2}$. -/
noncomputable def quadExpRealTD (a : ℝ) : 𝓢'(ℝ, ℂ) :=
  (hasTemperateGrowth_quadExpReal a).toTemperedDistribution volume

@[simp] theorem quadExpRealTD_apply (a : ℝ) (g : 𝓢(ℝ, ℂ)) :
    quadExpRealTD a g = ∫ x : ℝ, g x * quadExpReal a x :=
  Function.HasTemperateGrowth.toTemperedDistribution_apply volume
    (hasTemperateGrowth_quadExpReal a) g

private noncomputable def finOneEuclideanEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x := by
    change |x 0| = ‖x‖; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma quadExp_diagonal_fin_one (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    quadExp (Matrix.diagonal (fun _ ↦ c)) x = quadExpReal c (x 0) := by
  simp only [quadExp, quadExpReal, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
    Finset.univ_unique, Finset.sum_singleton, Matrix.mulVec_diagonal, Fin.default_eq_zero]
  congr 1; change Complex.I * (1 / 2) * ↑(x 0 * (c * x 0)) = _; push_cast; ring

/-- General one-dimensional quadratic phase Fourier transform on `ℝ` for `a ≠ 0`. -/
theorem unitaryFourierTD_quadExpRealTD {a : ℝ} (ha : a ≠ 0) :
    unitaryFourierTD ℝ (quadExpRealTD a) =
      (Complex.exp (Complex.I * (Real.pi / 4 * ((if 0 < a then (1 : ℤ) else -1 : ℤ) : ℂ))) /
        ((|a| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) • quadExpRealTD (-a⁻¹) := by
  ext g; simp only [unitaryFourierTD_apply, quadExpRealTD_apply, smul_apply, smul_eq_mul]
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ := finOneEuclideanEquiv
  let G : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv g
  have hG_coe (x : EuclideanSpace ℝ (Fin 1)) : G x = g (x 0) := rfl
  have hG_F (x : EuclideanSpace ℝ (Fin 1)) :
      unitaryFourierCLM (EuclideanSpace ℝ (Fin 1)) G x = unitaryFourierCLM ℝ g (x 0) := by
    rw [unitaryFourierCLM_apply, unitaryFourierCLM_apply, unitaryFourier, unitaryFourier]
    simp only [finrank_euclideanSpace_fin, Complex.real_smul, Module.finrank_self]; congr 1
    rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (⟪t, x 0⟫ : ℂ)) * g t)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hinner : ⟪e y, x 0⟫ = ⟪y, x⟫ := by
      rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]; rfl
    dsimp only; rw [hinner]; rfl
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ a)
  have hA_det : A.det = a := by simp [A]
  have hA_sig : Matrix.signature A = if 0 < a then 1 else -1 := by
    rw [Matrix.signature_diagonal]; simp only [Finset.univ_unique, Finset.sum_singleton]
    rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.not_gt]
  have hA_inv : (-A⁻¹) = Matrix.diagonal (fun _ ↦ -a⁻¹) := by
    ext i j; fin_cases i; fin_cases j; simp [A]
  have hmain := integral_unitaryFourier_mul_quadExp (Matrix.isSymm_diagonal _) (hA_det ▸ ha) G
  have hLHS : ∫ t : ℝ, unitaryFourierCLM ℝ g t * quadExpReal a t =
      ∫ x : EuclideanSpace ℝ (Fin 1), unitaryFourierCLM _ G x * quadExp A x := by
    rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun t : ℝ ↦ unitaryFourierCLM ℝ g t * quadExpReal a t)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      change unitaryFourierCLM ℝ g (x 0) * quadExpReal a (x 0) = _
      rw [← hG_F, ← quadExp_diagonal_fin_one a x])
  have hRHS : ∫ t : ℝ, g t * quadExpReal (-a⁻¹) t =
      ∫ ξ : EuclideanSpace ℝ (Fin 1), G ξ * quadExp (-A⁻¹) ξ := by
    rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun t : ℝ ↦ g t * quadExpReal (-a⁻¹) t)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
      change g (ξ 0) * quadExpReal (-a⁻¹) (ξ 0) = _
      rw [← hG_coe, ← quadExp_diagonal_fin_one (-a⁻¹) ξ, ← hA_inv])
  rw [hLHS, hRHS, hmain, hA_det, hA_sig]

/-- One-dimensional case $A = +1$:
$\mathcal{F}[e^{i \frac{1}{2} x^2}](\xi) = e^{i \frac{\pi}{4}} e^{-i \frac{1}{2} \xi^2}$. -/
theorem unitaryFourierTD_quadExpRealTD_one : unitaryFourierTD ℝ (quadExpRealTD 1) =
    Complex.exp (Complex.I * (Real.pi / 4)) • quadExpRealTD (-1) := by
  simpa using unitaryFourierTD_quadExpRealTD (a := 1) one_ne_zero

/-- One-dimensional case $A = -1$:
$\mathcal{F}[e^{-i \frac{1}{2} x^2}](\xi) = e^{-i \frac{\pi}{4}} e^{i \frac{1}{2} \xi^2}$. -/
theorem unitaryFourierTD_quadExpRealTD_neg_one : unitaryFourierTD ℝ (quadExpRealTD (-1)) =
    Complex.exp (-Complex.I * (Real.pi / 4)) • quadExpRealTD 1 := by
  simpa [show ¬((0 : ℝ) < -1) by norm_num, neg_mul] using
    unitaryFourierTD_quadExpRealTD (a := -1) (by norm_num)

/-- One-dimensional `EuclideanSpace ℝ (Fin 1)` case $A = 1$:
$\mathcal{F}[e^{i \frac{1}{2} x^2}](\xi) = e^{i \frac{\pi}{4}} e^{-i \frac{1}{2} \xi^2}$. -/
theorem unitaryFourierTD_quadExpTD_one_fin_one :
    unitaryFourierTD (EuclideanSpace ℝ (Fin 1)) (quadExpTD (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Complex.exp (Complex.I * (Real.pi / 4)) • quadExpTD (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hsig : Matrix.signature (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [← Matrix.diagonal_one, Matrix.signature_diagonal]; simp
  simpa [hsig] using unitaryFourierTD_quadExpTD (A := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    Matrix.isSymm_one (by simp)

/-- One-dimensional `EuclideanSpace ℝ (Fin 1)` case $A = -1$:
$\mathcal{F}[e^{-i \frac{1}{2} x^2}](\xi) = e^{-i \frac{\pi}{4}} e^{i \frac{1}{2} \xi^2}$. -/
theorem unitaryFourierTD_quadExpTD_neg_one_fin_one :
    unitaryFourierTD (EuclideanSpace ℝ (Fin 1)) (quadExpTD (-1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Complex.exp (-Complex.I * (Real.pi / 4)) • quadExpTD (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hsig : Matrix.signature (-1 : Matrix (Fin 1) (Fin 1) ℝ) = -1 := by
    rw [Matrix.signature_neg, ← Matrix.diagonal_one, Matrix.signature_diagonal]; simp
  simpa [hsig, neg_mul] using unitaryFourierTD_quadExpTD (A := (-1 : Matrix (Fin 1) (Fin 1) ℝ))
    Matrix.isSymm_one.neg (by simp)

end QuadraticPhase

end Papers.arxiv_2005_12754
