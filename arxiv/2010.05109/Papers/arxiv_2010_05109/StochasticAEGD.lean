module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Xuping Tian, "AEGD: Adaptive
   Gradient Descent with Energy", arXiv:2010.05109, https://arxiv.org/abs/2010.05109. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Stochastic AEGD: Objectives, Sampling, Recursions, and Energy Stability

This module formalizes the finite-sum and arbitrary-sampling objectives, `b`-minibatch
combinatorics, pathwise and sampled stochastic AEGD / AEGDW recursions, and unconditional
stochastic energy stability (`Section 4`, `Appendix B.2`, and `arXiv:2010.05109`), in Lean with
standard axioms.

## Main declarations

1. **Objectives & sampling**: `finiteSumObj`, `sampledObj`, `stochAEGDDirection`,
   `sampledObj_integral_eq`, `sampledObj_gradient_integral_eq`,
   `stochAEGD_two_mul_integral_sqrt_smul_direction_eq`; `minibatchWeight`,
   `sampledObj_minibatchWeight`, `minibatchWeight_inv_sum_eq_one`,
   `minibatchWeight_inv_choose_eq_factorial`, `minibatchWeight_powersetCard_avg_eq_one`,
   `minibatchWeight_random_integrable`, `minibatchWeight_random_integral_eq_one`,
   `minibatchWeight_random_ae_inv_sum_eq_one`.
2. **Recursions**: `stochAEGDPathState`/`Iter`/`Energy` and pathwise stability identities;
   `stochAEGDSampledState`/`Iter`/`Energy`/`Dir`; `stochAEGDSingleSampleState`/`Iter`/`Energy`;
   `aegdwDirection`, `aegdwState`/`Iter`/`Energy`, `aegdw_energy_antitone`,
   `aegdw_energy_sq_eq`, `aegdw_mean_energy_antitone`.
3. **Unconditional stochastic energy stability**: `stochAEGD_mean_energy_sq_eq`,
   `stochAEGD_mean_energy_antitone`, `stochAEGD_mean_energy_strict_iff`,
   `stochAEGDMeanEnergyLim`, `stochAEGD_mean_energy_tendsto`, `stochAEGD_summable_mean_step_sq`,
   `stochAEGD_tsum_mean_step_sq_le`, `stochAEGD_tendsto_mean_step_sq_zero`, and their
   `stochAEGDSampled_*` specializations.

## Source correspondence

From `AEGD_article_revised.tex` (`arXiv:2010.05109`):
* , , Remark 4.1, : `finiteSumObj`, `sampledObj`,
  `minibatchWeight`, `stochAEGDDirection`, `stochAEGDPathState`, `stochAEGDSampledState`,
  `stochAEGDSingleSampleState`.
* , , : `stochAEGD_mean_energy_sq_eq`,
  `stochAEGD_mean_energy_antitone`, `stochAEGD_mean_energy_strict_iff`,
  `stochAEGD_mean_energy_tendsto`, `stochAEGD_tsum_mean_step_sq_le`,
  `stochAEGD_tendsto_mean_step_sq_zero`, and `stochAEGDSampled_*` specializations.
* Appendix B.2: `aegdwDirection`, `aegdwState`, `aegdw_mean_energy_antitone`.

## Formalization Notes

* In  (Section 4 of `arXiv:2010.05109`), $\mathbb{E}[r_{k,i}]$ is asserted to be
  strictly decreasing; when $r_{k,i} v_{k,i} = 0$ almost surely, $\mathbb{E}[r_{k+1,i}] =
  \mathbb{E}[r_{k,i}]$ (`stochAEGD_mean_energy_strict_iff`; see
  `stochAEGD_thm42_non_strict_energy_witness` in `StochasticAEGDRates.lean`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2010_05109

/-! ### Section 1: Finite-Sum and Arbitrary-Sampling Objectives -/

section Objectives

variable {m n : ℕ}

/-- Finite-sum objective function `f(θ) = m⁻¹ * ∑ j, f j θ`. -/
def finiteSumObj (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, f j θ

/-- Definitional expansion of `finiteSumObj`. -/
theorem finiteSumObj_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    finiteSumObj f θ = (m : ℝ)⁻¹ * ∑ j : Fin m, f j θ := rfl

/-- Fréchet gradient witness for the finite-sum objective `finiteSumObj f` at `θ`. -/
theorem finiteSumObj_hasGradientAt {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : ∀ j : Fin m, DifferentiableAt ℝ (f j) θ) :
    HasGradientAt (finiteSumObj f) ((m : ℝ)⁻¹ • ∑ j : Fin m, gradient (f j) θ) θ := by
  have hsum : HasFDerivAt (fun x ↦ ∑ j : Fin m, f j x) (∑ j : Fin m, fderiv ℝ (f j) θ) θ :=
    HasFDerivAt.fun_sum fun j _ ↦ (hf j).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hmul : HasFDerivAt (finiteSumObj f) ((m : ℝ)⁻¹ • ∑ j : Fin m, fderiv ℝ (f j) θ) θ :=
    hsum.const_mul (m : ℝ)⁻¹
  convert hmul using 1; rw [map_smul, map_sum]; simp [toDual_gradient]

/-- Gradient linearity for the finite-sum objective `finiteSumObj f`. -/
theorem finiteSumObj_gradient {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : ∀ j : Fin m, DifferentiableAt ℝ (f j) θ) :
    gradient (finiteSumObj f) θ = (m : ℝ)⁻¹ • ∑ j : Fin m, gradient (f j) θ :=
  (finiteSumObj_hasGradientAt hf).gradient

/-- Arbitrary-sampling objective `f_ξ(θ) = m⁻¹ * ∑ j, ξ j * f j θ`. -/
def sampledObj (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ξ : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j * f j θ

/-- Definitional expansion of `sampledObj`. -/
theorem sampledObj_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ξ : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    sampledObj f ξ θ = (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j * f j θ := rfl

/-- Fréchet gradient witness for `sampledObj f ξ` at `θ`. -/
theorem sampledObj_hasGradientAt {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (ξ : Fin m → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hf : ∀ j : Fin m, DifferentiableAt ℝ (f j) θ) :
    HasGradientAt (sampledObj f ξ) ((m : ℝ)⁻¹ • ∑ j : Fin m, ξ j • gradient (f j) θ) θ := by
  have hsum : HasFDerivAt (fun x ↦ ∑ j : Fin m, ξ j * f j x)
      (∑ j : Fin m, ξ j • fderiv ℝ (f j) θ) θ :=
    HasFDerivAt.fun_sum fun j _ ↦ (hf j).hasFDerivAt.const_mul (ξ j)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hmul : HasFDerivAt (sampledObj f ξ) ((m : ℝ)⁻¹ • ∑ j : Fin m, ξ j • fderiv ℝ (f j) θ) θ :=
    hsum.const_mul (m : ℝ)⁻¹
  convert hmul using 1; rw [map_smul, map_sum]; simp [map_smul, toDual_gradient]

/-- Gradient formula for the arbitrary-sampling objective `sampledObj f ξ`. -/
theorem sampledObj_gradient {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (ξ : Fin m → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hf : ∀ j : Fin m, DifferentiableAt ℝ (f j) θ) :
    gradient (sampledObj f ξ) θ = (m : ℝ)⁻¹ • ∑ j : Fin m, ξ j • gradient (f j) θ :=
  (sampledObj_hasGradientAt ξ hf).gradient

/-- Shifted arbitrary-sampling objective under unit sample-weight normalization. -/
theorem sampledObj_add_const_eq (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ξ : Fin m → ℝ}
    (hnorm : (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j = 1) (θ : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    sampledObj f ξ θ + c = (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j * (f j θ + c) := by
  calc
    sampledObj f ξ θ + c
        = (m : ℝ)⁻¹ * (∑ j : Fin m, ξ j * f j θ) + c * ((m : ℝ)⁻¹ * ∑ j : Fin m, ξ j) := by
          rw [sampledObj_def, hnorm, mul_one]
    _ = (m : ℝ)⁻¹ * ∑ j : Fin m, (ξ j * f j θ + ξ j * c) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
    _ = (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j * (f j θ + c) := by
          refine congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Uniform component lower bounds `a ≤ f j θ + c` transfer to `sampledObj f ξ θ + c` when sample
weights are nonnegative and unit-normalized. -/
theorem sampledObj_add_const_ge {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ξ : Fin m → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {c a : ℝ} (hnonneg : ∀ j : Fin m, 0 ≤ ξ j)
    (hnorm : (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j = 1) (ha : ∀ j : Fin m, a ≤ f j θ + c) :
    a ≤ sampledObj f ξ θ + c := by
  rw [sampledObj_add_const_eq f hnorm θ c]
  have hsum : a * ∑ j : Fin m, ξ j ≤ ∑ j : Fin m, ξ j * (f j θ + c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm a (ξ j)]
    exact mul_le_mul_of_nonneg_left (ha j) (hnonneg j)
  calc
    a = (m : ℝ)⁻¹ * (a * ∑ j : Fin m, ξ j) := by rw [mul_left_comm, hnorm, mul_one]
    _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j * (f j θ + c) := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Componentwise `ℓ∞` gradient bounds transfer to `sampledObj f ξ` under nonnegative
unit-normalized weights. -/
theorem sampledObj_gradient_coord_abs_le {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ξ : Fin m → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {G_inf : ℝ} (hnonneg : ∀ j : Fin m, 0 ≤ ξ j)
    (hnorm : (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j = 1)
    (hf : ∀ j : Fin m, DifferentiableAt ℝ (f j) θ)
    (hbound : ∀ j : Fin m, ∀ i : Fin n, |gradient (f j) θ i| ≤ G_inf) (i : Fin n) :
    |gradient (sampledObj f ξ) θ i| ≤ G_inf := by
  rw [sampledObj_gradient ξ hf, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]
  simp only [PiLp.smul_apply, smul_eq_mul]
  calc
    (m : ℝ)⁻¹ * |∑ j : Fin m, ξ j * gradient (f j) θ i|
        ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |ξ j * gradient (f j) θ i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j * |gradient (f j) θ i| := by
          refine congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hnonneg j)]
    _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j * G_inf :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hbound j i) (hnonneg j)) (by positivity)
    _ = G_inf := by rw [← Finset.sum_mul, ← mul_assoc, hnorm, one_mul]

/-- Unbiasedness of the sampled objective `sampledObj f (ξ · ω) θ` when each coordinate weight
has expectation `1`. -/
theorem sampledObj_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ξ : Fin m → Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (hint : ∀ j : Fin m, Integrable (ξ j) μ)
    (hmean : ∀ j : Fin m, ∫ ω, ξ j ω ∂μ = 1) :
    ∫ ω, sampledObj f (fun j ↦ ξ j ω) θ ∂μ = finiteSumObj f θ := by
  simp_rw [sampledObj_def, integral_const_mul]
  rw [integral_finsetSum _ fun j _ ↦ (hint j).mul_const (f j θ)]
  simp_rw [integral_mul_const, hmean, one_mul, finiteSumObj_def]

/-- Unbiasedness of the sampled gradient `gradient (sampledObj f (ξ · ω)) θ` when each component
objective is differentiable at `θ` and each coordinate weight has expectation `1`. -/
theorem sampledObj_gradient_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (ξ : Fin m → Ω → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hf : ∀ j : Fin m, DifferentiableAt ℝ (f j) θ)
    (hint : ∀ j : Fin m, Integrable (ξ j) μ) (hmean : ∀ j : Fin m, ∫ ω, ξ j ω ∂μ = 1) :
    ∫ ω, gradient (sampledObj f (fun j ↦ ξ j ω)) θ ∂μ = gradient (finiteSumObj f) θ := by
  have hg : ∀ ω, gradient (sampledObj f (fun j ↦ ξ j ω)) θ =
      (m : ℝ)⁻¹ • ∑ j : Fin m, ξ j ω • gradient (f j) θ :=
    fun ω ↦ sampledObj_gradient (fun j ↦ ξ j ω) hf
  simp_rw [hg, integral_smul]
  rw [integral_finsetSum _ fun j _ ↦ (hint j).smul_const (gradient (f j) θ)]
  simp_rw [integral_smul_const, hmean, one_smul, finiteSumObj_gradient hf]

/-- Stochastic AEGD search direction `v = ∇f_ξ(θ) / (2 * √(f_ξ(θ) + c))`. -/
def stochAEGDDirection (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (ξ : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.sqrt (sampledObj f ξ θ + c))⁻¹ • gradient (sampledObj f ξ) θ

/-- Definitional expansion of `stochAEGDDirection`. -/
theorem stochAEGDDirection_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (ξ : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    stochAEGDDirection f c ξ θ =
      (2 * Real.sqrt (sampledObj f ξ θ + c))⁻¹ • gradient (sampledObj f ξ) θ := rfl

/-- Nonlinear stochastic direction expectation identity `2 * 𝔼[√(f_ξ(θ) + c) * v] = ∇f(θ)`. -/
theorem stochAEGD_two_mul_integral_sqrt_smul_direction_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) (ξ : Fin m → Ω → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hf : ∀ j : Fin m, DifferentiableAt ℝ (f j) θ)
    (hint : ∀ j : Fin m, Integrable (ξ j) μ) (hmean : ∀ j : Fin m, ∫ ω, ξ j ω ∂μ = 1)
    (hpos : ∀ᵐ ω ∂μ, 0 < sampledObj f (fun j ↦ ξ j ω) θ + c) :
    (2 : ℝ) • ∫ ω, Real.sqrt (sampledObj f (fun j ↦ ξ j ω) θ + c) •
        stochAEGDDirection f c (fun j ↦ ξ j ω) θ ∂μ =
      gradient (finiteSumObj f) θ := by
  have hae : (fun ω ↦ Real.sqrt (sampledObj f (fun j ↦ ξ j ω) θ + c) •
      stochAEGDDirection f c (fun j ↦ ξ j ω) θ) =ᵐ[μ]
      fun ω ↦ (2 : ℝ)⁻¹ • gradient (sampledObj f (fun j ↦ ξ j ω)) θ := by
    filter_upwards [hpos] with ω hω
    have hsq : Real.sqrt (sampledObj f (fun j ↦ ξ j ω) θ + c) ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
    rw [stochAEGDDirection_def, smul_smul]; congr 1; field_simp [hsq]
  rw [integral_congr_ae hae, integral_smul, smul_smul]; norm_num
  exact sampledObj_gradient_integral_eq ξ hf hint hmean

end Objectives

/-! ### Section 2: `b`-Minibatch Sampling and Double-Counting Unbiasedness -/

section MinibatchSampling

variable {m n : ℕ}

/-- `b`-minibatch sampling weight vector `(m / b) * 1_{j ∈ B}` on `Fin m`. -/
def minibatchWeight (b : ℕ) (B : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ B then (m : ℝ) / b else 0

/-- Definitional expansion of `minibatchWeight`. -/
theorem minibatchWeight_def (b : ℕ) (B : Finset (Fin m)) (j : Fin m) :
    minibatchWeight b B j = if j ∈ B then (m : ℝ) / b else 0 := rfl

/-- Every `minibatchWeight` entry is nonnegative. -/
theorem minibatchWeight_nonneg (b : ℕ) (B : Finset (Fin m)) (j : Fin m) :
    0 ≤ minibatchWeight b B j := by
  unfold minibatchWeight; split_ifs <;> positivity

/-- Singleton specialization of `minibatchWeight` at `b = 1`. -/
@[simp, grind =]
theorem minibatchWeight_singleton (i j : Fin m) :
    minibatchWeight 1 ({i} : Finset (Fin m)) j = if j = i then (m : ℝ) else 0 := by
  simp [minibatchWeight_def]

/-- Equivalence between `sampledObj f (minibatchWeight b B) θ` and the empirical minibatch
average `b⁻¹ * ∑ j ∈ B, f j θ` for `#B = b ≥ 1`. -/
theorem sampledObj_minibatchWeight (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    {b : ℕ} {B : Finset (Fin m)} (hcard : #B = b) (hb : 1 ≤ b)
    (θ : EuclideanSpace ℝ (Fin n)) :
    sampledObj f (minibatchWeight b B) θ = (b : ℝ)⁻¹ * ∑ j ∈ B, f j θ := by
  have hm : 0 < m := lt_of_lt_of_le (by omega : 0 < #B) (by simpa using B.card_le_univ)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [sampledObj_def]
  have hsum : ∑ j : Fin m, minibatchWeight b B j * f j θ = ((m : ℝ) / b) * ∑ j ∈ B, f j θ := by
    have hsplit : ∀ j : Fin m, minibatchWeight b B j * f j θ =
        if j ∈ B then ((m : ℝ) / b) * f j θ else 0 := fun j ↦ by
      rw [minibatchWeight_def]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.mul_sum]
  rw [hsum, ← mul_assoc]
  congr 1; field_simp [hm_ne]

/-- Singleton `1`-minibatch specialization: `sampledObj f (minibatchWeight 1 {i}) θ = f i θ`. -/
@[simp, grind =]
theorem sampledObj_minibatchWeight_singleton (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin m) (θ : EuclideanSpace ℝ (Fin n)) :
    sampledObj f (minibatchWeight 1 ({i} : Finset (Fin m))) θ = f i θ := by
  rw [sampledObj_minibatchWeight f (Finset.card_singleton i) le_rfl θ]; simp

/-- Unit normalization `m⁻¹ * ∑ j, minibatchWeight b B j = 1` for `#B = b ≥ 1`. -/
theorem minibatchWeight_inv_sum_eq_one {b : ℕ} {B : Finset (Fin m)} (hcard : #B = b) (hb : 1 ≤ b) :
    (m : ℝ)⁻¹ * ∑ j : Fin m, minibatchWeight b B j = 1 := by
  have h := sampledObj_minibatchWeight (fun _ (_ : EuclideanSpace ℝ (Fin 0)) ↦ (1 : ℝ))
    hcard hb 0
  simp only [sampledObj_def, mul_one, Finset.sum_const, nsmul_eq_mul, hcard] at h
  rwa [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (b : ℝ) ≠ 0)] at h

/-- Inverse binomial coefficient identity `(choose m b)⁻¹ = (b! * (m - b)!) / m!` for `b ≤ m`. -/
theorem minibatchWeight_inv_choose_eq_factorial {b : ℕ} (hbm : b ≤ m) :
    (Nat.choose m b : ℝ)⁻¹ = (Nat.factorial b * Nat.factorial (m - b) : ℝ) / Nat.factorial m := by
  have hreal : (Nat.choose m b : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (m - b) : ℝ) =
      (Nat.factorial m : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hbm
  have hch_ne : (Nat.choose m b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbm).ne'
  have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  field_simp [hch_ne, hm_ne]; linarith

/-- Combinatorial double-counting unbiasedness: averaging `minibatchWeight b B j` uniformly over
`univ.powersetCard b` gives `1` for every `j : Fin m` whenever `1 ≤ b ≤ m`. -/
theorem minibatchWeight_powersetCard_avg_eq_one {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (j : Fin m) :
    (Nat.choose m b : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, minibatchWeight b B j = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hb1 hbm).ne'
  have havg := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin m))) hb1 (by simpa using hbm)
    (fun l : Fin m ↦ if l = j then (m : ℝ) else 0)
  rw [Finset.card_univ, Fintype.card_fin] at havg
  have hterm : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
      ProbabilityTheory.miniBatchAvg (fun l : Fin m ↦ if l = j then (m : ℝ) else 0) B =
        minibatchWeight b B j := fun B hB ↦ by
    rw [ProbabilityTheory.miniBatchAvg_def, (Finset.mem_powersetCard.mp hB).2,
      minibatchWeight_def, smul_eq_mul]
    by_cases hj : j ∈ B <;> simp [hj, Finset.sum_ite_eq', div_eq_inv_mul, mul_comm]
  have huniv : ProbabilityTheory.miniBatchAvg
      (fun l : Fin m ↦ if l = j then (m : ℝ) else 0) Finset.univ = 1 := by
    rw [ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp [hm_ne]
  rw [Finset.sum_congr rfl hterm, huniv, smul_eq_mul] at havg; exact havg

/-- On a probability space, a random subset `B_rv` assigning probability `(choose m b)⁻¹` to each
`B ∈ univ.powersetCard b` lies in `univ.powersetCard b` almost surely. -/
theorem minibatchWeight_ae_mem_powersetCard {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : ℕ} (hbm : b ≤ m) (B_rv : Ω → Finset (Fin m))
    (hmeas : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, MeasurableSet (B_rv ⁻¹' {B}))
    (hprob : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
      (μ (B_rv ⁻¹' {B})).toReal = (Nat.choose m b : ℝ)⁻¹) :
    ∀ᵐ ω ∂μ, B_rv ω ∈ (Finset.univ : Finset (Fin m)).powersetCard b := by
  let S : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard b
  let U : Set Ω := ⋃ B ∈ S, B_rv ⁻¹' {B}
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion S hmeas
  have hdisj : Set.PairwiseDisjoint (S : Set (Finset (Fin m))) fun B ↦ B_rv ⁻¹' {B} := by
    intro B₁ _ B₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne ((Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂))
  have hB_eq : ∀ B ∈ S, μ (B_rv ⁻¹' {B}) = ENNReal.ofReal (Nat.choose m b : ℝ)⁻¹ := fun B hB ↦ by
    have htoReal := hprob B hB
    have hne_top : μ (B_rv ⁻¹' {B}) ≠ ⊤ := fun htop ↦ by
      rw [htop, ENNReal.toReal_top] at htoReal
      linarith [show (0 : ℝ) < (Nat.choose m b : ℝ)⁻¹ by positivity [Nat.choose_pos hbm]]
    rw [← ENNReal.ofReal_toReal hne_top, htoReal]
  have hU_meas_val : μ U = 1 := by
    rw [measure_biUnion_finset hdisj hmeas, Finset.sum_congr rfl hB_eq, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_inv_of_pos (by positivity [Nat.choose_pos hbm]), ENNReal.ofReal_natCast,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hbm).ne')
        (ENNReal.natCast_ne_top _)]
  have hcompl : μ Uᶜ = 0 := by
    rw [measure_compl hU_meas (measure_ne_top μ U), hU_meas_val, measure_univ, tsub_self]
  rw [ae_iff]; convert hcompl using 2; ext ω; simp [U, S]

private lemma minibatchWeight_indicator_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B_rv : Ω → Finset (Fin m)}
    (B : Finset (Fin m)) (hB : MeasurableSet (B_rv ⁻¹' {B})) (b : ℕ) (j : Fin m) :
    Integrable (fun ω ↦ Set.indicator (B_rv ⁻¹' {B}) (fun _ ↦ minibatchWeight b B j) ω) μ :=
  (integrable_const (minibatchWeight b B j)).indicator hB

/-- Integrability of coordinate weights induced by a uniform `b`-minibatch random subset. -/
theorem minibatchWeight_random_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : ℕ} (hbm : b ≤ m) (B_rv : Ω → Finset (Fin m))
    (hmeas : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, MeasurableSet (B_rv ⁻¹' {B}))
    (hprob : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
      (μ (B_rv ⁻¹' {B})).toReal = (Nat.choose m b : ℝ)⁻¹) (j : Fin m) :
    Integrable (fun ω ↦ minibatchWeight b (B_rv ω) j) μ := by
  let S : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard b
  let g : Ω → ℝ := fun ω ↦ ∑ B ∈ S, Set.indicator (B_rv ⁻¹' {B}) (fun _ ↦ minibatchWeight b B j) ω
  have hae_eq : g =ᵐ[μ] fun ω ↦ minibatchWeight b (B_rv ω) j := by
    filter_upwards [minibatchWeight_ae_mem_powersetCard hbm B_rv hmeas hprob] with ω hω
    have hsum : ∑ B ∈ S, (if B = B_rv ω then minibatchWeight b B j else 0) =
        minibatchWeight b (B_rv ω) j := by
      simpa [eq_comm] using Finset.sum_ite_eq_of_mem S (B_rv ω) (fun B ↦ minibatchWeight b B j) hω
    simpa [g, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff] using hsum
  exact (integrable_finsetSum S fun B hB ↦
    minibatchWeight_indicator_integrable B (hmeas B hB) b j).congr hae_eq

/-- Unbiasedness on a probability space: a random subset `B_rv` uniformly distributed on
`univ.powersetCard b` satisfies `𝔼[minibatchWeight b (B_rv ω) j] = 1` for every `j : Fin m`. -/
theorem minibatchWeight_random_integral_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (B_rv : Ω → Finset (Fin m))
    (hmeas : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, MeasurableSet (B_rv ⁻¹' {B}))
    (hprob : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
      (μ (B_rv ⁻¹' {B})).toReal = (Nat.choose m b : ℝ)⁻¹) (j : Fin m) :
    ∫ ω, minibatchWeight b (B_rv ω) j ∂μ = 1 := by
  let S : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard b
  let g : Ω → ℝ := fun ω ↦ ∑ B ∈ S, Set.indicator (B_rv ⁻¹' {B}) (fun _ ↦ minibatchWeight b B j) ω
  have hae_eq : (fun ω ↦ minibatchWeight b (B_rv ω) j) =ᵐ[μ] g := by
    filter_upwards [minibatchWeight_ae_mem_powersetCard hbm B_rv hmeas hprob] with ω hω
    have hsum : ∑ B ∈ S, (if B = B_rv ω then minibatchWeight b B j else 0) =
        minibatchWeight b (B_rv ω) j := by
      simpa [eq_comm] using Finset.sum_ite_eq_of_mem S (B_rv ω) (fun B ↦ minibatchWeight b B j) hω
    simpa [g, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff] using hsum.symm
  have hterm_int : ∀ B ∈ S,
      Integrable (fun ω ↦ Set.indicator (B_rv ⁻¹' {B}) (fun _ ↦ minibatchWeight b B j) ω) μ :=
    fun B hB ↦ minibatchWeight_indicator_integrable B (hmeas B hB) b j
  calc
    ∫ ω, minibatchWeight b (B_rv ω) j ∂μ = ∫ ω, g ω ∂μ := integral_congr_ae hae_eq
    _ = ∑ B ∈ S, ∫ ω, Set.indicator (B_rv ⁻¹' {B}) (fun _ ↦ minibatchWeight b B j) ω ∂μ :=
          integral_finsetSum S hterm_int
    _ = ∑ B ∈ S, (μ (B_rv ⁻¹' {B})).toReal * minibatchWeight b B j :=
          Finset.sum_congr rfl fun B hB ↦ by
            rw [integral_indicator (hmeas B hB), setIntegral_const, smul_eq_mul, measureReal_def]
    _ = (Nat.choose m b : ℝ)⁻¹ * ∑ B ∈ S, minibatchWeight b B j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B hB ↦ by rw [hprob B hB]
    _ = 1 := minibatchWeight_powersetCard_avg_eq_one hb1 hbm j

/-- Almost-sure unit normalization of a uniform `b`-minibatch random weight vector. -/
theorem minibatchWeight_random_ae_inv_sum_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (B_rv : Ω → Finset (Fin m))
    (hmeas : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, MeasurableSet (B_rv ⁻¹' {B}))
    (hprob : ∀ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
      (μ (B_rv ⁻¹' {B})).toReal = (Nat.choose m b : ℝ)⁻¹) :
    ∀ᵐ ω ∂μ, (m : ℝ)⁻¹ * ∑ j : Fin m, minibatchWeight b (B_rv ω) j = 1 := by
  filter_upwards [minibatchWeight_ae_mem_powersetCard hbm B_rv hmeas hprob] with ω hω
  exact minibatchWeight_inv_sum_eq_one (Finset.mem_powersetCard.mp hω).2 hb1

end MinibatchSampling

/-! ### Section 3: Stochastic AEGD and AEGDW Recursions -/

section Recursions

variable {Ω : Type*} {m n : ℕ}

/-- General pathwise stochastic AEGD state `(θ_k(ω), r_k(ω))` driven by an arbitrary direction
process `v : ℕ → Ω → EuclideanSpace ℝ (Fin n)` and initial energy `r₀ : Ω → Fin n → ℝ`. -/
def stochAEGDPathState (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)
  | 0, ω => (θ₀, r₀ ω)
  | k + 1, ω =>
    let prev := stochAEGDPathState η θ₀ r₀ v k ω
    let rNext : Fin n → ℝ := fun i ↦ prev.2 i / (1 + 2 * η * (v k ω i) ^ 2)
    let θNext : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ prev.1 i - 2 * η * rNext i * v k ω i
    (θNext, rNext)

/-- Definitional expansion of `stochAEGDPathState` at step `0`. -/
@[simp, grind =]
theorem stochAEGDPathState_zero (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    stochAEGDPathState η θ₀ r₀ v 0 ω = (θ₀, r₀ ω) := rfl

/-- Parameter iterate `θ_k(ω)` of `stochAEGDPathState`. -/
def stochAEGDPathIter (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (stochAEGDPathState η θ₀ r₀ v k ω).1

/-- Definitional expansion of `stochAEGDPathIter`. -/
theorem stochAEGDPathIter_def (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    stochAEGDPathIter η θ₀ r₀ v k ω = (stochAEGDPathState η θ₀ r₀ v k ω).1 := rfl

/-- Energy iterate `r_k(ω)` of `stochAEGDPathState`. -/
def stochAEGDPathEnergy (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) : Fin n → ℝ :=
  (stochAEGDPathState η θ₀ r₀ v k ω).2

/-- Definitional expansion of `stochAEGDPathEnergy`. -/
theorem stochAEGDPathEnergy_def (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    stochAEGDPathEnergy η θ₀ r₀ v k ω = (stochAEGDPathState η θ₀ r₀ v k ω).2 := rfl

/-- Initial parameter iterate `θ_0(ω) = θ₀`. -/
@[simp, grind =]
theorem stochAEGDPathIter_zero (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    stochAEGDPathIter η θ₀ r₀ v 0 ω = θ₀ := rfl

/-- Initial energy `r_{0,i}(ω) = r₀ ω i`. -/
@[simp, grind =]
theorem stochAEGDPathEnergy_zero (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    stochAEGDPathEnergy η θ₀ r₀ v 0 ω = r₀ ω := rfl

/-- Coordinatewise energy update `r_{k+1,i} = r_{k,i} / (1 + 2 η v_{k,i}^2)`. -/
@[simp, grind =]
theorem stochAEGDPathEnergy_succ (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) (i : Fin n) :
    stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i =
      stochAEGDPathEnergy η θ₀ r₀ v k ω i / (1 + 2 * η * (v k ω i) ^ 2) := rfl

/-- Coordinatewise parameter update `θ_{k+1,i} = θ_{k,i} - 2 η r_{k+1,i} v_{k,i}`. -/
@[simp, grind =]
theorem stochAEGDPathIter_succ (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) (i : Fin n) :
    stochAEGDPathIter η θ₀ r₀ v (k + 1) ω i =
      stochAEGDPathIter η θ₀ r₀ v k ω i -
        2 * η * stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i * v k ω i := rfl

/-- Algebraic identity `r_{k+1,i} - r_{k,i} = v_{k,i} * (θ_{k+1,i} - θ_{k,i})`. -/
theorem stochAEGDPath_energy_sub_eq {η : ℝ} (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n))
    (r₀ : Ω → Fin n → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) (i : Fin n) :
    stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i - stochAEGDPathEnergy η θ₀ r₀ v k ω i =
      v k ω i *
        (stochAEGDPathIter η θ₀ r₀ v (k + 1) ω i - stochAEGDPathIter η θ₀ r₀ v k ω i) := by
  have hden : 1 + 2 * η * (v k ω i) ^ 2 ≠ 0 := by positivity
  rw [stochAEGDPathIter_succ, stochAEGDPathEnergy_succ]; field_simp [hden]; ring

/-- Nonnegativity of pathwise energy `0 ≤ r_{k,i}(ω)` when `0 ≤ r₀ ω i` and `0 ≤ η`. -/
theorem stochAEGDPath_energy_nonneg {η : ℝ} (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀ : ∀ ω i, 0 ≤ r₀ ω i)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) (i : Fin n) :
    0 ≤ stochAEGDPathEnergy η θ₀ r₀ v k ω i := by
  induction k with
  | zero => exact hr₀ ω i
  | succ k ih => rw [stochAEGDPathEnergy_succ]; exact div_nonneg ih (by positivity)

/-- Pathwise non-increasing energy `Antitone (fun k ↦ r_{k,i}(ω))`. -/
theorem stochAEGDPath_energy_antitone {η : ℝ} (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀ : ∀ ω i, 0 ≤ r₀ ω i)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) (i : Fin n) :
    Antitone (fun k ↦ stochAEGDPathEnergy η θ₀ r₀ v k ω i) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [stochAEGDPathEnergy_succ]
  have h_nonneg := stochAEGDPath_energy_nonneg hη θ₀ hr₀ v k ω i
  exact div_le_self h_nonneg (by
    have h1 : 0 ≤ 2 * η * (v k ω i) ^ 2 := by positivity
    linarith)

/-- Pathwise energy upper bound `r_{k,i}(ω) ≤ r₀ ω i`. -/
theorem stochAEGDPath_energy_le_init {η : ℝ} (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀ : ∀ ω i, 0 ≤ r₀ ω i)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) (i : Fin n) :
    stochAEGDPathEnergy η θ₀ r₀ v k ω i ≤ r₀ ω i :=
  stochAEGDPath_energy_antitone hη θ₀ hr₀ v ω i (Nat.zero_le k)

/-- Pathwise quadratic energy stability identity:
`r_{k+1,i}^2 = r_{k,i}^2 - (r_{k+1,i} - r_{k,i})^2 - η⁻¹ * (θ_{k+1,i} - θ_{k,i})^2`. -/
theorem stochAEGDPath_energy_sq_eq {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n))
    (r₀ : Ω → Fin n → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) (i : Fin n) :
    stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i ^ 2 =
      stochAEGDPathEnergy η θ₀ r₀ v k ω i ^ 2 -
        (stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i - stochAEGDPathEnergy η θ₀ r₀ v k ω i) ^ 2 -
        η⁻¹ * (stochAEGDPathIter η θ₀ r₀ v (k + 1) ω i -
          stochAEGDPathIter η θ₀ r₀ v k ω i) ^ 2 := by
  have hden : 1 + 2 * η * (v k ω i) ^ 2 ≠ 0 := by positivity
  rw [stochAEGDPathIter_succ, stochAEGDPathEnergy_succ]; field_simp [hden, hη.ne']; ring

/-- Pathwise absolute energy increment bound `|r_{k+1,i} - r_{k,i}| ≤ r₀ ω i`. -/
theorem stochAEGDPath_diff_energy_abs_le {η : ℝ} (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀ : ∀ ω i, 0 ≤ r₀ ω i)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) (i : Fin n) :
    |stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i - stochAEGDPathEnergy η θ₀ r₀ v k ω i| ≤ r₀ ω i := by
  have h0 := stochAEGDPath_energy_nonneg hη θ₀ hr₀ v (k + 1) ω i
  have hle := stochAEGDPath_energy_antitone hη θ₀ hr₀ v ω i (Nat.le_succ k)
  have hk := stochAEGDPath_energy_le_init hη θ₀ hr₀ v k ω i
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith

/-- Pathwise one-step squared parameter increment bound `η⁻¹ * (θ_{k+1,i} - θ_{k,i})^2 ≤ r₀^2`. -/
theorem stochAEGDPath_step_sq_le {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀ : ∀ ω i, 0 ≤ r₀ ω i)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) (i : Fin n) :
    η⁻¹ * (stochAEGDPathIter η θ₀ r₀ v (k + 1) ω i -
        stochAEGDPathIter η θ₀ r₀ v k ω i) ^ 2 ≤ r₀ ω i ^ 2 := by
  have hid := stochAEGDPath_energy_sq_eq hη θ₀ r₀ v k ω i
  have hk_le : stochAEGDPathEnergy η θ₀ r₀ v k ω i ^ 2 ≤ r₀ ω i ^ 2 := by
    have h1 := stochAEGDPath_energy_nonneg hη.le θ₀ hr₀ v k ω i
    have h2 := stochAEGDPath_energy_le_init hη.le θ₀ hr₀ v k ω i; nlinarith
  have hd_sq : 0 ≤ (stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i -
      stochAEGDPathEnergy η θ₀ r₀ v k ω i) ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg (stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i)]

/-- Pathwise telescoping sum of squared parameter increments:
`∑ j ∈ range N, (θ_{j+1,i} - θ_{j,i})^2 ≤ η * r₀ ω i ^ 2`. -/
theorem stochAEGDPath_sum_step_sq_le {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n))
    (r₀ : Ω → Fin n → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ω : Ω) (i : Fin n) :
    ∑ j ∈ Finset.range N,
        (stochAEGDPathIter η θ₀ r₀ v (j + 1) ω i - stochAEGDPathIter η θ₀ r₀ v j ω i) ^ 2 ≤
      η * r₀ ω i ^ 2 := by
  have hstep : ∀ j : ℕ,
      (stochAEGDPathIter η θ₀ r₀ v (j + 1) ω i -
          stochAEGDPathIter η θ₀ r₀ v j ω i) ^ 2 ≤
        η * (stochAEGDPathEnergy η θ₀ r₀ v j ω i ^ 2 -
          stochAEGDPathEnergy η θ₀ r₀ v (j + 1) ω i ^ 2) := fun j ↦ by
    have hid := stochAEGDPath_energy_sq_eq hη θ₀ r₀ v j ω i
    have hdiff : 0 ≤
        (stochAEGDPathEnergy η θ₀ r₀ v (j + 1) ω i - stochAEGDPathEnergy η θ₀ r₀ v j ω i) ^ 2 :=
      sq_nonneg _
    have hineq : η⁻¹ *
        (stochAEGDPathIter η θ₀ r₀ v (j + 1) ω i -
          stochAEGDPathIter η θ₀ r₀ v j ω i) ^ 2 ≤
        stochAEGDPathEnergy η θ₀ r₀ v j ω i ^ 2 -
          stochAEGDPathEnergy η θ₀ r₀ v (j + 1) ω i ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hineq hη.le
    rwa [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at hmul
  calc
    ∑ j ∈ Finset.range N,
        (stochAEGDPathIter η θ₀ r₀ v (j + 1) ω i - stochAEGDPathIter η θ₀ r₀ v j ω i) ^ 2
        ≤ ∑ j ∈ Finset.range N, η * (stochAEGDPathEnergy η θ₀ r₀ v j ω i ^ 2 -
            stochAEGDPathEnergy η θ₀ r₀ v (j + 1) ω i ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
    _ = η * (r₀ ω i ^ 2 - stochAEGDPathEnergy η θ₀ r₀ v N ω i ^ 2) := by
          rw [← Finset.mul_sum,
            Finset.sum_range_sub' (fun j ↦ stochAEGDPathEnergy η θ₀ r₀ v j ω i ^ 2) N]; simp
    _ ≤ η * r₀ ω i ^ 2 := by nlinarith [sq_nonneg (stochAEGDPathEnergy η θ₀ r₀ v N ω i)]

/-- Concrete arbitrary-sampling stochastic AEGD state `(θ_k(ω), r_k(ω))` driven by random weights
`ξ : ℕ → Ω → Fin m → ℝ`. -/
def stochAEGDSampledState (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)
  | 0, ω => (θ₀, fun _ ↦ Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c))
  | k + 1, ω =>
    let prev := stochAEGDSampledState f c η θ₀ ξ k ω
    let vk := stochAEGDDirection f c (ξ k ω) prev.1
    let rNext : Fin n → ℝ := fun i ↦ prev.2 i / (1 + 2 * η * (vk i) ^ 2)
    let θNext : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ prev.1 i - 2 * η * rNext i * vk i
    (θNext, rNext)

/-- Definitional expansion of `stochAEGDSampledState` at step `0`. -/
@[simp, grind =]
theorem stochAEGDSampledState_zero (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (ω : Ω) :
    stochAEGDSampledState f c η θ₀ ξ 0 ω =
      (θ₀, fun _ ↦ Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c)) := rfl

/-- Step equation for `stochAEGDSampledState` at `k + 1`. -/
theorem stochAEGDSampledState_succ (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) :
    stochAEGDSampledState f c η θ₀ ξ (k + 1) ω =
      (WithLp.toLp 2 fun i ↦ (stochAEGDSampledState f c η θ₀ ξ k ω).1 i -
          2 * η *
            ((stochAEGDSampledState f c η θ₀ ξ k ω).2 i /
              (1 + 2 * η *
                (stochAEGDDirection f c (ξ k ω)
                  (stochAEGDSampledState f c η θ₀ ξ k ω).1 i) ^ 2)) *
            stochAEGDDirection f c (ξ k ω) (stochAEGDSampledState f c η θ₀ ξ k ω).1 i,
       fun i ↦ (stochAEGDSampledState f c η θ₀ ξ k ω).2 i /
          (1 + 2 * η *
            (stochAEGDDirection f c (ξ k ω)
              (stochAEGDSampledState f c η θ₀ ξ k ω).1 i) ^ 2)) := rfl

/-- Parameter iterate `θ_k(ω)` of `stochAEGDSampledState`. -/
def stochAEGDSampledIter (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  (stochAEGDSampledState f c η θ₀ ξ k ω).1

/-- Definitional expansion of `stochAEGDSampledIter`. -/
theorem stochAEGDSampledIter_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) :
    stochAEGDSampledIter f c η θ₀ ξ k ω = (stochAEGDSampledState f c η θ₀ ξ k ω).1 := rfl

/-- Energy iterate `r_k(ω)` of `stochAEGDSampledState`. -/
def stochAEGDSampledEnergy (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) : Fin n → ℝ :=
  (stochAEGDSampledState f c η θ₀ ξ k ω).2

/-- Definitional expansion of `stochAEGDSampledEnergy`. -/
theorem stochAEGDSampledEnergy_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) :
    stochAEGDSampledEnergy f c η θ₀ ξ k ω = (stochAEGDSampledState f c η θ₀ ξ k ω).2 := rfl

/-- Search direction `v_k(ω)` evaluated along `stochAEGDSampledState`. -/
def stochAEGDSampledDir (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  stochAEGDDirection f c (ξ k ω) (stochAEGDSampledIter f c η θ₀ ξ k ω)

/-- Definitional expansion of `stochAEGDSampledDir`. -/
theorem stochAEGDSampledDir_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) :
    stochAEGDSampledDir f c η θ₀ ξ k ω =
      stochAEGDDirection f c (ξ k ω) (stochAEGDSampledIter f c η θ₀ ξ k ω) := rfl

/-- Initial parameter iterate `θ_0(ω) = θ₀` for `stochAEGDSampledIter`. -/
@[simp, grind =]
theorem stochAEGDSampledIter_zero (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (ω : Ω) :
    stochAEGDSampledIter f c η θ₀ ξ 0 ω = θ₀ := rfl

/-- Initial energy `r_{0,i}(ω) = √(f_{ξ_0}(θ₀) + c)` for `stochAEGDSampledEnergy`. -/
@[simp, grind =]
theorem stochAEGDSampledEnergy_zero (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (ω : Ω) (i : Fin n) :
    stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i = Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c) := rfl

/-- Energy update step for `stochAEGDSampledEnergy`. -/
@[simp, grind =]
theorem stochAEGDSampledEnergy_succ (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) (i : Fin n) :
    stochAEGDSampledEnergy f c η θ₀ ξ (k + 1) ω i =
      stochAEGDSampledEnergy f c η θ₀ ξ k ω i /
        (1 + 2 * η * (stochAEGDSampledDir f c η θ₀ ξ k ω i) ^ 2) := rfl

/-- Parameter update step for `stochAEGDSampledIter`. -/
@[simp, grind =]
theorem stochAEGDSampledIter_succ (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) (i : Fin n) :
    stochAEGDSampledIter f c η θ₀ ξ (k + 1) ω i =
      stochAEGDSampledIter f c η θ₀ ξ k ω i -
        2 * η * stochAEGDSampledEnergy f c η θ₀ ξ (k + 1) ω i *
          stochAEGDSampledDir f c η θ₀ ξ k ω i := rfl

/-- Exact identification between `stochAEGDSampledState` and `stochAEGDPathState`. -/
theorem stochAEGDSampledState_eq_pathState (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) :
    stochAEGDSampledState f c η θ₀ ξ k ω =
      stochAEGDPathState η θ₀ (fun ω _ ↦ Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c))
        (stochAEGDSampledDir f c η θ₀ ξ) k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (WithLp.toLp 2 _, _) = (WithLp.toLp 2 _, _)
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp [stochAEGDSampledDir, stochAEGDSampledIter, h1, h2]

/-- Identification of `stochAEGDSampledIter` with `stochAEGDPathIter`. -/
theorem stochAEGDSampledIter_eq_pathIter (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) :
    stochAEGDSampledIter f c η θ₀ ξ k ω =
      stochAEGDPathIter η θ₀ (fun ω _ ↦ Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c))
        (stochAEGDSampledDir f c η θ₀ ξ) k ω :=
  congrArg Prod.fst (stochAEGDSampledState_eq_pathState f c η θ₀ ξ k ω)

/-- Identification of `stochAEGDSampledEnergy` with `stochAEGDPathEnergy`. -/
theorem stochAEGDSampledEnergy_eq_pathEnergy (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ) (k : ℕ) (ω : Ω) :
    stochAEGDSampledEnergy f c η θ₀ ξ k ω =
      stochAEGDPathEnergy η θ₀ (fun ω _ ↦ Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c))
        (stochAEGDSampledDir f c η θ₀ ξ) k ω :=
  congrArg Prod.snd (stochAEGDSampledState_eq_pathState f c η θ₀ ξ k ω)

/-- Single-sample specialization of stochastic AEGD driven by `idx : ℕ → Ω → Fin m`. -/
def stochAEGDSingleSampleState (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) :=
  stochAEGDSampledState f c η θ₀ (fun k ω ↦ minibatchWeight 1 {idx k ω})

/-- Definitional expansion of `stochAEGDSingleSampleState`. -/
theorem stochAEGDSingleSampleState_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) :
    stochAEGDSingleSampleState f c η θ₀ idx =
      stochAEGDSampledState f c η θ₀ (fun k ω ↦ minibatchWeight 1 {idx k ω}) := rfl

/-- Parameter iterate of single-sample stochastic AEGD. -/
def stochAEGDSingleSampleIter (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  (stochAEGDSingleSampleState f c η θ₀ idx k ω).1

/-- Definitional expansion of `stochAEGDSingleSampleIter`. -/
theorem stochAEGDSingleSampleIter_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    stochAEGDSingleSampleIter f c η θ₀ idx k ω =
      (stochAEGDSingleSampleState f c η θ₀ idx k ω).1 := rfl

/-- Energy iterate of single-sample stochastic AEGD. -/
def stochAEGDSingleSampleEnergy (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) : Fin n → ℝ :=
  (stochAEGDSingleSampleState f c η θ₀ idx k ω).2

/-- Definitional expansion of `stochAEGDSingleSampleEnergy`. -/
theorem stochAEGDSingleSampleEnergy_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    stochAEGDSingleSampleEnergy f c η θ₀ idx k ω =
      (stochAEGDSingleSampleState f c η θ₀ idx k ω).2 := rfl

/-- Initial energy `r_{0,i}(ω) = √(f_{i_0}(θ₀) + c)` for single-sample stochastic AEGD. -/
theorem stochAEGDSingleSample_energy_zero (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (ω : Ω) (i : Fin n) :
    stochAEGDSingleSampleEnergy f c η θ₀ idx 0 ω i = Real.sqrt (f (idx 0 ω) θ₀ + c) := by
  simp [stochAEGDSingleSampleEnergy_def, stochAEGDSingleSampleState_def]

/-- Single-sample search direction equals `∇f_{i_k}(θ_k) / (2 * √(f_{i_k}(θ_k) + c))`. -/
theorem stochAEGDSingleSample_dir_eq {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m)
    (hf : ∀ l : Fin m, Differentiable ℝ (f l)) (k : ℕ) (ω : Ω) :
    stochAEGDSampledDir f c η θ₀ (fun j ω' ↦ minibatchWeight 1 {idx j ω'}) k ω =
      (2 * Real.sqrt (f (idx k ω) (stochAEGDSingleSampleIter f c η θ₀ idx k ω) + c))⁻¹ •
        gradient (f (idx k ω)) (stochAEGDSingleSampleIter f c η θ₀ idx k ω) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos (idx k ω)).ne'
  have hθ : stochAEGDSampledIter f c η θ₀ (fun j ω' ↦ minibatchWeight 1 {idx j ω'}) k ω =
      stochAEGDSingleSampleIter f c η θ₀ idx k ω := rfl
  rw [stochAEGDSampledDir_def, stochAEGDDirection_def, hθ, sampledObj_minibatchWeight_singleton,
    sampledObj_gradient _ (fun l ↦ (hf l).differentiableAt)]
  simp [hm_ne]

/-- Single-sample search direction for AEGDW: `∇f_i(θ) / (2 * √(f_i(θ) + c))`. -/
def aegdwDirection (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (i : Fin m)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.sqrt (f i θ + c))⁻¹ • gradient (f i) θ

/-- Definitional expansion of `aegdwDirection`. -/
theorem aegdwDirection_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (i : Fin m)
    (θ : EuclideanSpace ℝ (Fin n)) :
    aegdwDirection f c i θ = (2 * Real.sqrt (f i θ + c))⁻¹ • gradient (f i) θ := rfl

/-- AEGDW (stochastic AEGD with decoupled weight decay `λ`) state recursion `(θ_k(ω), r_k(ω))`
starting from `r_{0,i} = √(finiteSumObj f θ₀ + c)`. -/
def aegdwState (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)
  | 0, _ => (θ₀, fun _ ↦ Real.sqrt (finiteSumObj f θ₀ + c))
  | k + 1, ω =>
    let prev := aegdwState f c η lam θ₀ idx k ω
    let vk := aegdwDirection f c (idx k ω) prev.1
    let rNext : Fin n → ℝ := fun i ↦ prev.2 i / (1 + 2 * η * (vk i) ^ 2)
    let θNext : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ prev.1 i - η * (2 * rNext i * vk i + lam * prev.1 i)
    (θNext, rNext)

/-- Definitional expansion of `aegdwState` at step `0`. -/
@[simp, grind =]
theorem aegdwState_zero (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (ω : Ω) :
    aegdwState f c η lam θ₀ idx 0 ω = (θ₀, fun _ ↦ Real.sqrt (finiteSumObj f θ₀ + c)) := rfl

/-- Parameter iterate `θ_k(ω)` of AEGDW. -/
def aegdwIter (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  (aegdwState f c η lam θ₀ idx k ω).1

/-- Definitional expansion of `aegdwIter`. -/
theorem aegdwIter_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    aegdwIter f c η lam θ₀ idx k ω = (aegdwState f c η lam θ₀ idx k ω).1 := rfl

/-- Auxiliary energy iterate `r_k(ω)` of AEGDW. -/
def aegdwEnergy (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) : Fin n → ℝ :=
  (aegdwState f c η lam θ₀ idx k ω).2

/-- Definitional expansion of `aegdwEnergy`. -/
theorem aegdwEnergy_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    aegdwEnergy f c η lam θ₀ idx k ω = (aegdwState f c η lam θ₀ idx k ω).2 := rfl

/-- Initial parameter iterate `θ_0(ω) = θ₀` for AEGDW. -/
@[simp, grind =]
theorem aegdwIter_zero (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (ω : Ω) :
    aegdwIter f c η lam θ₀ idx 0 ω = θ₀ := rfl

/-- Initial energy `r_{0,i}(ω) = √(finiteSumObj f θ₀ + c)` for AEGDW. -/
@[simp, grind =]
theorem aegdwEnergy_zero (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (ω : Ω) (i : Fin n) :
    aegdwEnergy f c η lam θ₀ idx 0 ω i = Real.sqrt (finiteSumObj f θ₀ + c) := rfl

/-- Coordinatewise energy update for AEGDW. -/
@[simp, grind =]
theorem aegdwEnergy_succ (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) (i : Fin n) :
    aegdwEnergy f c η lam θ₀ idx (k + 1) ω i =
      aegdwEnergy f c η lam θ₀ idx k ω i /
        (1 + 2 * η * (aegdwDirection f c (idx k ω) (aegdwIter f c η lam θ₀ idx k ω) i) ^ 2) := rfl

/-- Coordinatewise parameter update with decoupled weight decay for AEGDW. -/
@[simp, grind =]
theorem aegdwIter_succ (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) (i : Fin n) :
    aegdwIter f c η lam θ₀ idx (k + 1) ω i =
      aegdwIter f c η lam θ₀ idx k ω i -
        η * (2 * aegdwEnergy f c η lam θ₀ idx (k + 1) ω i *
          aegdwDirection f c (idx k ω) (aegdwIter f c η lam θ₀ idx k ω) i +
          lam * aegdwIter f c η lam θ₀ idx k ω i) := rfl

/-- Nonnegativity of the AEGDW auxiliary energy `0 ≤ r_{k,i}(ω)`. -/
theorem aegdw_energy_nonneg (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (lam : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ)
    (ω : Ω) (i : Fin n) :
    0 ≤ aegdwEnergy f c η lam θ₀ idx k ω i := by
  induction k with
  | zero => exact Real.sqrt_nonneg _
  | succ k ih => rw [aegdwEnergy_succ]; exact div_nonneg ih (by positivity)

/-- Pathwise non-increasing decay of the AEGDW auxiliary energy for any weight decay `lam : ℝ`. -/
theorem aegdw_energy_antitone (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (lam : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (ω : Ω)
    (i : Fin n) :
    Antitone (fun k ↦ aegdwEnergy f c η lam θ₀ idx k ω i) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [aegdwEnergy_succ]
  have hnonneg := aegdw_energy_nonneg f c hη lam θ₀ idx k ω i
  exact div_le_self hnonneg (by
    have h1 : 0 ≤ 2 * η *
        (aegdwDirection f c (idx k ω) (aegdwIter f c η lam θ₀ idx k ω) i) ^ 2 := by positivity
    linarith)

/-- Exact auxiliary energy stability identity for AEGDW:
`r_{k+1,i}^2 = r_{k,i}^2 - (r_{k+1,i} - r_{k,i})^2 - 4 η r_{k+1,i}^2 v_{k,i}^2`. -/
theorem aegdw_energy_sq_eq (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) {η : ℝ}
    (hη : 0 ≤ η) (lam : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ)
    (ω : Ω) (i : Fin n) :
    aegdwEnergy f c η lam θ₀ idx (k + 1) ω i ^ 2 =
      aegdwEnergy f c η lam θ₀ idx k ω i ^ 2 -
        (aegdwEnergy f c η lam θ₀ idx (k + 1) ω i - aegdwEnergy f c η lam θ₀ idx k ω i) ^ 2 -
        4 * η * aegdwEnergy f c η lam θ₀ idx (k + 1) ω i ^ 2 *
          (aegdwDirection f c (idx k ω) (aegdwIter f c η lam θ₀ idx k ω) i) ^ 2 := by
  have hden : 1 + 2 * η *
      (aegdwDirection f c (idx k ω) (aegdwIter f c η lam θ₀ idx k ω) i) ^ 2 ≠ 0 := by
    positivity
  rw [aegdwEnergy_succ]; field_simp [hden]; ring

private lemma aegdw_measurable [MeasurableSpace Ω] {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (c η lam : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) {idx : ℕ → Ω → Fin m}
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (hidx : ∀ k : ℕ, ∀ l : Fin m, MeasurableSet (idx k ⁻¹' {l})) :
    ∀ k : ℕ, Measurable (aegdwIter f c η lam θ₀ idx k) ∧
      ∀ i : Fin n, Measurable (fun ω ↦ aegdwEnergy f c η lam θ₀ idx k ω i) := by
  intro k
  induction k with
  | zero => exact ⟨measurable_const, fun _ ↦ measurable_const⟩
  | succ k ih =>
    rcases ih with ⟨hθ, hr⟩
    have hgrad_f : ∀ l : Fin m, Measurable (gradient (f l)) := fun l ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ (f l))
    have hdir_piece : ∀ l : Fin m,
        Measurable (fun ω ↦ aegdwDirection f c l (aegdwIter f c η lam θ₀ idx k ω)) := fun l ↦
      ((((hf l).continuous.measurable.comp hθ).add_const c).sqrt.const_mul 2).inv.smul
        ((hgrad_f l).comp hθ)
    have hdir : Measurable (fun ω ↦
        aegdwDirection f c (idx k ω) (aegdwIter f c η lam θ₀ idx k ω)) := by
      have hsum : (fun ω ↦ aegdwDirection f c (idx k ω) (aegdwIter f c η lam θ₀ idx k ω)) =
          fun ω ↦ ∑ l : Fin m, Set.indicator (idx k ⁻¹' {l})
            (fun ω' ↦ aegdwDirection f c l (aegdwIter f c η lam θ₀ idx k ω')) ω := by
        ext ω i
        have hpt : (∑ x : Fin m, if idx k ω = x then
            aegdwDirection f c x (aegdwIter f c η lam θ₀ idx k ω) else 0) =
            aegdwDirection f c (idx k ω) (aegdwIter f c η lam θ₀ idx k ω) := by
          rw [Finset.sum_ite_eq Finset.univ (idx k ω)]; simp
        have hpt_i := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hpt
        rw [WithLp.ofLp_sum, Finset.sum_apply] at hpt_i ⊢
        simpa [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff] using hpt_i.symm
      rw [hsum]
      exact Finset.measurable_sum Finset.univ fun l _ ↦ (hdir_piece l).indicator (hidx k l)
    have hrNext : ∀ i : Fin n, Measurable (fun ω ↦ aegdwEnergy f c η lam θ₀ idx (k + 1) ω i) :=
      fun i ↦ (hr i).div (measurable_const.add
        ((((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hdir).pow_const
          2).const_mul (2 * η)))
    refine ⟨(WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun i ↦ ?_), hrNext⟩
    have hθi := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hθ
    have hvi := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hdir
    exact hθi.sub (((((hrNext i).const_mul 2).mul hvi).add (hθi.const_mul lam)).const_mul η)

/-- Mean auxiliary energy decay `Antitone (fun k ↦ ∫ ω, aegdwEnergy ... k ω i ∂μ)` for AEGDW on
any probability space. -/
theorem aegdw_mean_energy_antitone [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 ≤ η) (lam : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {idx : ℕ → Ω → Fin m}
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (hidx : ∀ k : ℕ, ∀ l : Fin m, MeasurableSet (idx k ⁻¹' {l})) (i : Fin n) :
    Antitone (fun k ↦ ∫ ω, aegdwEnergy f c η lam θ₀ idx k ω i ∂μ) := by
  have hint : ∀ k : ℕ, Integrable (fun ω ↦ aegdwEnergy f c η lam θ₀ idx k ω i) μ := fun k ↦ by
    refine Integrable.of_bound
      ((aegdw_measurable c η lam θ₀ hf hidx k).2 i).aestronglyMeasurable
      (Real.sqrt (finiteSumObj f θ₀ + c)) (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (aegdw_energy_nonneg f c hη lam θ₀ idx k ω i)]
    exact aegdw_energy_antitone f c hη lam θ₀ idx ω i (Nat.zero_le k)
  exact antitone_nat_of_succ_le fun k ↦ integral_mono (hint (k + 1)) (hint k) fun ω ↦
    aegdw_energy_antitone f c hη lam θ₀ idx ω i (Nat.le_succ k)

end Recursions

/-! ### Section 4: Unconditional Stochastic Energy Stability -/

section EnergyStability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}

private lemma stochAEGDPath_measurable_pair (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀ : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) (k : ℕ) :
    Measurable (stochAEGDPathIter η θ₀ r₀ v k) ∧
      ∀ i : Fin n, Measurable (fun ω ↦ stochAEGDPathEnergy η θ₀ r₀ v k ω i) := by
  induction k with
  | zero => exact ⟨measurable_const, hr₀⟩
  | succ k ih =>
    rcases ih with ⟨hθ, hr⟩
    have hvi : ∀ i : Fin n, Measurable (fun ω ↦ v k ω i) := fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hv k)
    have hrNext : ∀ i : Fin n, Measurable (fun ω ↦ stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i) :=
      fun i ↦ (hr i).div (measurable_const.add (((hvi i).pow_const 2).const_mul (2 * η)))
    refine ⟨(WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun i ↦ ?_), hrNext⟩
    exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hθ).sub
      (((hrNext i).const_mul (2 * η)).mul (hvi i))

/-- Measurability of pathwise parameter iterates `stochAEGDPathIter`. -/
theorem stochAEGDPath_iter_measurable (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀ : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) (k : ℕ) :
    Measurable (stochAEGDPathIter η θ₀ r₀ v k) :=
  (stochAEGDPath_measurable_pair η θ₀ hr₀ hv k).1

/-- Measurability of pathwise energy iterates `stochAEGDPathEnergy`. -/
theorem stochAEGDPath_energy_measurable (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀ : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k))
    (k : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ stochAEGDPathEnergy η θ₀ r₀ v k ω i) :=
  (stochAEGDPath_measurable_pair η θ₀ hr₀ hv k).2 i

/-- Integrability of `r_{k,i}^2` derived automatically from `Integrable (fun ω ↦ r₀ ω i ^ 2) μ`. -/
theorem stochAEGD_energy_sq_integrable {η : ℝ} (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) (k : ℕ) :
    Integrable (fun ω ↦ stochAEGDPathEnergy η θ₀ r₀ v k ω i ^ 2) μ := by
  have hm := (stochAEGDPath_energy_measurable η θ₀ hr₀_meas hv k i).pow_const 2
  refine hr₀_int.mono' hm.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := stochAEGDPath_energy_nonneg hη θ₀ hr₀_nonneg v k ω i
  have h2 := stochAEGDPath_energy_le_init hη θ₀ hr₀_nonneg v k ω i
  nlinarith

/-- Integrability of `(r_{k+1,i} - r_{k,i})^2` derived automatically from
`Integrable (fun ω ↦ r₀ ω i ^ 2) μ`. -/
theorem stochAEGD_diff_energy_sq_integrable {η : ℝ} (hη : 0 ≤ η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) (k : ℕ) :
    Integrable (fun ω ↦
      (stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i - stochAEGDPathEnergy η θ₀ r₀ v k ω i) ^ 2) μ := by
  have hm := ((stochAEGDPath_energy_measurable η θ₀ hr₀_meas hv (k + 1) i).sub
    (stochAEGDPath_energy_measurable η θ₀ hr₀_meas hv k i)).pow_const 2
  refine hr₀_int.mono' hm.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs := stochAEGDPath_diff_energy_abs_le hη θ₀ hr₀_nonneg v k ω i
  have hsq : |stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i - stochAEGDPathEnergy η θ₀ r₀ v k ω i| ^ 2 ≤
      r₀ ω i ^ 2 := by
    nlinarith [abs_nonneg (stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i -
      stochAEGDPathEnergy η θ₀ r₀ v k ω i), hr₀_nonneg ω i]
  simpa [sq_abs] using hsq

/-- Integrability of `(θ_{k+1,i} - θ_{k,i})^2` derived automatically from
`Integrable (fun ω ↦ r₀ ω i ^ 2) μ`. -/
theorem stochAEGD_step_sq_integrable {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) (k : ℕ) :
    Integrable (fun ω ↦
      (stochAEGDPathIter η θ₀ r₀ v (k + 1) ω i - stochAEGDPathIter η θ₀ r₀ v k ω i) ^ 2) μ := by
  have hθ_m : ∀ j, Measurable (fun ω ↦ stochAEGDPathIter η θ₀ r₀ v j ω i) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
      (stochAEGDPath_iter_measurable η θ₀ hr₀_meas hv j)
  refine (hr₀_int.const_mul η).mono'
    ((hθ_m (k + 1)).sub (hθ_m k) |>.pow_const 2).aestronglyMeasurable
    (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_left (stochAEGDPath_step_sq_le hη θ₀ hr₀_nonneg v k ω i)
    hη.le
  rwa [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at hmul

/-- Integrability of `r_{k,i}` derived on a probability space from
`Integrable (fun ω ↦ r₀ ω i ^ 2) μ`. -/
theorem stochAEGD_energy_integrable [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 ≤ η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) (k : ℕ) :
    Integrable (fun ω ↦ stochAEGDPathEnergy η θ₀ r₀ v k ω i) μ := by
  have hm := stochAEGDPath_energy_measurable η θ₀ hr₀_meas hv k i
  refine ((integrable_const 1).add hr₀_int).mono' hm.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (stochAEGDPath_energy_nonneg hη θ₀ hr₀_nonneg v k ω i)]
  have hle := stochAEGDPath_energy_le_init hη θ₀ hr₀_nonneg v k ω i
  have hsq : r₀ ω i ≤ 1 + r₀ ω i ^ 2 := by nlinarith [sq_nonneg (r₀ ω i - 1 / 2)]
  exact hle.trans hsq

/-- Unconditional stochastic energy stability identity in expectation:
`𝔼[r_{k+1,i}^2] = 𝔼[r_{k,i}^2] - 𝔼[(r_{k+1,i} - r_{k,i})^2] - η⁻¹ 𝔼[(θ_{k+1,i} - θ_{k,i})^2]`. -/
theorem stochAEGD_mean_energy_sq_eq {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) (k : ℕ) :
    ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i ^ 2 ∂μ =
      ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v k ω i ^ 2 ∂μ -
        ∫ ω, (stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i -
            stochAEGDPathEnergy η θ₀ r₀ v k ω i) ^ 2 ∂μ -
        η⁻¹ * ∫ ω, (stochAEGDPathIter η θ₀ r₀ v (k + 1) ω i -
            stochAEGDPathIter η θ₀ r₀ v k ω i) ^ 2 ∂μ := by
  have hint_r := stochAEGD_energy_sq_integrable hη.le θ₀ hr₀_nonneg hr₀_meas hv hr₀_int k
  have hint_dr := stochAEGD_diff_energy_sq_integrable hη.le θ₀ hr₀_nonneg hr₀_meas hv hr₀_int k
  have hint_dθ :=
    (stochAEGD_step_sq_integrable hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int k).const_mul η⁻¹
  let f1 : Ω → ℝ := fun ω ↦ stochAEGDPathEnergy η θ₀ r₀ v k ω i ^ 2 -
    (stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i - stochAEGDPathEnergy η θ₀ r₀ v k ω i) ^ 2
  let f2 : Ω → ℝ := fun ω ↦
    η⁻¹ * (stochAEGDPathIter η θ₀ r₀ v (k + 1) ω i - stochAEGDPathIter η θ₀ r₀ v k ω i) ^ 2
  have hid : (fun ω ↦ stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i ^ 2) = fun ω ↦ f1 ω - f2 ω :=
    funext fun ω ↦ stochAEGDPath_energy_sq_eq hη θ₀ r₀ v k ω i
  have hf1 : Integrable f1 μ := hint_r.sub hint_dr
  have h12 := integral_sub hf1 hint_dθ
  have h1 : ∫ ω, f1 ω ∂μ =
      ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v k ω i ^ 2 ∂μ -
        ∫ ω, (stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i -
          stochAEGDPathEnergy η θ₀ r₀ v k ω i) ^ 2 ∂μ :=
    integral_sub hint_r hint_dr
  have h2 : ∫ ω, f2 ω ∂μ =
      η⁻¹ * ∫ ω, (stochAEGDPathIter η θ₀ r₀ v (k + 1) ω i -
        stochAEGDPathIter η θ₀ r₀ v k ω i) ^ 2 ∂μ := integral_const_mul _ _
  rw [hid]; change ∫ ω, (f1 ω - f2 ω) ∂μ = _; rw [h12, h1, h2]

/-- Monotonicity of expected energy `Antitone (fun k ↦ 𝔼[r_{k,i}])` for any step size `η > 0`. -/
theorem stochAEGD_mean_energy_antitone [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 ≤ η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) :
    Antitone (fun k ↦ ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v k ω i ∂μ) :=
  antitone_nat_of_succ_le fun k ↦
    integral_mono (stochAEGD_energy_integrable hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int (k + 1))
      (stochAEGD_energy_integrable hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int k) fun ω ↦
      stochAEGDPath_energy_antitone hη θ₀ hr₀_nonneg v ω i (Nat.le_succ k)

/-- Exact characterization of strict decrease of expected energy:
`𝔼[r_{k+1,i}] < 𝔼[r_{k,i}] ↔ ¬ (∀ᵐ ω ∂μ, r_{k,i}(ω) * v_{k,i}(ω) = 0)`. -/
theorem stochAEGD_mean_energy_strict_iff [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) (k : ℕ) :
    ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i ∂μ <
        ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v k ω i ∂μ ↔
      ¬ (∀ᵐ ω ∂μ, stochAEGDPathEnergy η θ₀ r₀ v k ω i * v k ω i = 0) := by
  let d : Ω → ℝ := fun ω ↦
    stochAEGDPathEnergy η θ₀ r₀ v k ω i - stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i
  have h1 := stochAEGD_energy_integrable hη.le θ₀ hr₀_nonneg hr₀_meas hv hr₀_int k
  have h2 := stochAEGD_energy_integrable hη.le θ₀ hr₀_nonneg hr₀_meas hv hr₀_int (k + 1)
  have hd_nonneg : 0 ≤ᵐ[μ] d := ae_of_all μ fun ω ↦
    sub_nonneg.mpr (stochAEGDPath_energy_antitone hη.le θ₀ hr₀_nonneg v ω i (Nat.le_succ k))
  have hd_zero_iff : ∀ ω, d ω = 0 ↔ stochAEGDPathEnergy η θ₀ r₀ v k ω i * v k ω i = 0 := fun ω ↦ by
    have hden : 1 + 2 * η * (v k ω i) ^ 2 ≠ 0 := by positivity
    have hd_eq : d ω = 2 * η * stochAEGDPathEnergy η θ₀ r₀ v k ω i * (v k ω i) ^ 2 /
        (1 + 2 * η * (v k ω i) ^ 2) := by
      change stochAEGDPathEnergy η θ₀ r₀ v k ω i -
          stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i = _
      rw [stochAEGDPathEnergy_succ]; field_simp [hden]; ring
    rw [hd_eq, div_eq_zero_iff]
    refine ⟨?_, fun hrv ↦ by rcases mul_eq_zero.mp hrv with h | h <;> simp [h]⟩
    rintro (hnum | hbot)
    · have hmul : (2 * η) * (stochAEGDPathEnergy η θ₀ r₀ v k ω i * (v k ω i) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h2η | hrv
      · linarith
      · rcases mul_eq_zero.mp hrv with hr | hv2
        · simp [hr]
        · simp [pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hv2]
    · exact False.elim (hden hbot)
  have hint_pos :
      ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i ∂μ <
        ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v k ω i ∂μ ↔ 0 < ∫ ω, d ω ∂μ := by
    rw [show ∫ ω, d ω ∂μ = ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v k ω i ∂μ -
        ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v (k + 1) ω i ∂μ from integral_sub h1 h2, sub_pos]
  rw [hint_pos]
  refine ⟨fun hpos hae ↦ ?_, fun hnot ↦ ?_⟩
  · have h0 : ∫ ω, d ω ∂μ = 0 := by
      rw [integral_congr_ae (hae.mono fun ω hω ↦ (hd_zero_iff ω).mpr hω)]; simp
    linarith
  · rcases lt_or_eq_of_le (integral_nonneg_of_ae hd_nonneg) with hlt | heq
    · exact hlt
    · exfalso; apply hnot
      exact ((integral_eq_zero_iff_of_nonneg_ae hd_nonneg (h1.sub h2)).mp heq.symm).mono
        fun ω hω ↦ (hd_zero_iff ω).mp hω

/-- Limiting expected energy `r_i^* = ⨅ k, 𝔼[r_{k,i}]`. -/
def stochAEGDMeanEnergyLim (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  ⨅ k : ℕ, ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v k ω i ∂μ

/-- Definitional expansion of `stochAEGDMeanEnergyLim`. -/
theorem stochAEGDMeanEnergyLim_def (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Ω → Fin n → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    stochAEGDMeanEnergyLim (μ := μ) η θ₀ r₀ v i =
      ⨅ k : ℕ, ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v k ω i ∂μ := rfl

/-- Convergence of the expected energy sequence `𝔼[r_{k,i}] → r_i^*`. -/
theorem stochAEGD_mean_energy_tendsto [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 ≤ η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) :
    Tendsto (fun k ↦ ∫ ω, stochAEGDPathEnergy η θ₀ r₀ v k ω i ∂μ) atTop
      (𝓝 (stochAEGDMeanEnergyLim (μ := μ) η θ₀ r₀ v i)) :=
  tendsto_atTop_ciInf (stochAEGD_mean_energy_antitone (μ := μ) hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int)
    ⟨0, by rintro _ ⟨k, rfl⟩; exact integral_nonneg fun ω ↦
      stochAEGDPath_energy_nonneg hη θ₀ hr₀_nonneg v k ω i⟩

private lemma stochAEGD_sum_mean_step_sq_le {η : ℝ} (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∫ ω, (stochAEGDPathIter η θ₀ r₀ v (j + 1) ω i -
        stochAEGDPathIter η θ₀ r₀ v j ω i) ^ 2 ∂μ ≤ η * ∫ ω, r₀ ω i ^ 2 ∂μ := by
  have hint_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.range N,
      (stochAEGDPathIter η θ₀ r₀ v (j + 1) ω i - stochAEGDPathIter η θ₀ r₀ v j ω i) ^ 2) μ :=
    integrable_finsetSum _ fun j _ ↦
      stochAEGD_step_sq_integrable hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int j
  rw [← integral_finsetSum _ fun j _ ↦
    stochAEGD_step_sq_integrable hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int j]
  calc
    ∫ ω, ∑ j ∈ Finset.range N,
        (stochAEGDPathIter η θ₀ r₀ v (j + 1) ω i - stochAEGDPathIter η θ₀ r₀ v j ω i) ^ 2 ∂μ
        ≤ ∫ ω, η * r₀ ω i ^ 2 ∂μ :=
          integral_mono hint_sum (hr₀_int.const_mul η) fun ω ↦
            stochAEGDPath_sum_step_sq_le hη θ₀ r₀ v N ω i
    _ = η * ∫ ω, r₀ ω i ^ 2 ∂μ := integral_const_mul _ _

/-- Summability of expected squared parameter increments `∑' j, 𝔼[(θ_{j+1,i} - θ_{j,i})^2]`. -/
theorem stochAEGD_summable_mean_step_sq {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) :
    Summable (fun j ↦
      ∫ ω, (stochAEGDPathIter η θ₀ r₀ v (j + 1) ω i - stochAEGDPathIter η θ₀ r₀ v j ω i) ^ 2 ∂μ) :=
  summable_of_sum_range_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (stochAEGD_sum_mean_step_sq_le hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int)

/-- Infinite series bound `∑' j, 𝔼[(θ_{j+1,i} - θ_{j,i})^2] ≤ η * 𝔼[r_{0,i}^2]`. -/
theorem stochAEGD_tsum_mean_step_sq_le {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) :
    ∑' j, ∫ ω, (stochAEGDPathIter η θ₀ r₀ v (j + 1) ω i -
        stochAEGDPathIter η θ₀ r₀ v j ω i) ^ 2 ∂μ ≤ η * ∫ ω, r₀ ω i ^ 2 ∂μ :=
  (stochAEGD_summable_mean_step_sq hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int).tsum_le_of_sum_range_le
    (stochAEGD_sum_mean_step_sq_le hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int)

/-- Vanishing limit `𝔼[(θ_{k+1,i} - θ_{k,i})^2] → 0`. -/
theorem stochAEGD_tendsto_mean_step_sq_zero {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n))
    {r₀ : Ω → Fin n → ℝ} (hr₀_nonneg : ∀ ω i, 0 ≤ r₀ ω i)
    (hr₀_meas : ∀ i : Fin n, Measurable (fun ω ↦ r₀ ω i))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hv : ∀ k : ℕ, Measurable (v k)) {i : Fin n}
    (hr₀_int : Integrable (fun ω ↦ r₀ ω i ^ 2) μ) :
    Tendsto (fun k ↦ ∫ ω, (stochAEGDPathIter η θ₀ r₀ v (k + 1) ω i -
        stochAEGDPathIter η θ₀ r₀ v k ω i) ^ 2 ∂μ) atTop (𝓝 0) :=
  (stochAEGD_summable_mean_step_sq hη θ₀ hr₀_nonneg hr₀_meas hv hr₀_int).tendsto_atTop_zero

/-- Joint measurability of `stochAEGDSampledIter`, `stochAEGDSampledEnergy`, and
`stochAEGDSampledDir`. -/
theorem stochAEGDSampled_measurable {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ}
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (hξ : ∀ k : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ k ω l)) (k : ℕ) :
    Measurable (stochAEGDSampledIter f c η θ₀ ξ k) ∧
      (∀ i : Fin n, Measurable (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ k ω i)) ∧
      Measurable (stochAEGDSampledDir f c η θ₀ ξ k) := by
  have hgrad : ∀ l : Fin m, Measurable (gradient (f l)) := fun l ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (f l))
  have hm_dir : ∀ j : ℕ, Measurable (stochAEGDSampledIter f c η θ₀ ξ j) →
      Measurable (stochAEGDSampledDir f c η θ₀ ξ j) := fun j hθ ↦ by
    have hs : Measurable (fun ω ↦ sampledObj f (ξ j ω) (stochAEGDSampledIter f c η θ₀ ξ j ω)) := by
      simp_rw [sampledObj_def]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        (hξ j l).mul ((hf l).continuous.measurable.comp hθ))
    have hg : Measurable (fun ω ↦
        gradient (sampledObj f (ξ j ω)) (stochAEGDSampledIter f c η θ₀ ξ j ω)) := by
      have heq : (fun ω ↦ gradient (sampledObj f (ξ j ω)) (stochAEGDSampledIter f c η θ₀ ξ j ω)) =
          fun ω ↦ (m : ℝ)⁻¹ • ∑ l : Fin m,
            ξ j ω l • gradient (f l) (stochAEGDSampledIter f c η θ₀ ξ j ω) :=
        funext fun ω ↦ sampledObj_gradient (ξ j ω) (fun l ↦ (hf l).differentiableAt)
      rw [heq]
      exact (Finset.measurable_sum Finset.univ fun l _ ↦
        (hξ j l).smul ((hgrad l).comp hθ)).const_smul (m : ℝ)⁻¹
    exact ((hs.add_const c).sqrt.const_mul 2).inv.smul hg
  induction k with
  | zero =>
    have hr0 : ∀ i : Fin n, Measurable (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i) :=
      fun _ ↦ by
        simp_rw [stochAEGDSampledEnergy_zero, sampledObj_def]
        exact ((measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
          (hξ 0 l).mul measurable_const)).add_const c).sqrt
    exact ⟨measurable_const, hr0, hm_dir 0 measurable_const⟩
  | succ k ih =>
    rcases ih with ⟨hθ, hr, hdir⟩
    have hrNext : ∀ i : Fin n,
        Measurable (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ (k + 1) ω i) := fun i ↦
      (hr i).div (measurable_const.add
        ((((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hdir).pow_const
          2).const_mul (2 * η)))
    have hθNext : Measurable (stochAEGDSampledIter f c η θ₀ ξ (k + 1)) :=
      (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun i ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hθ).sub
          (((hrNext i).const_mul (2 * η)).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hdir)))
    exact ⟨hθNext, hrNext, hm_dir (k + 1) hθNext⟩

/-- Expected initial squared energy `𝔼[r_{0,i}^2] = f(θ₀) + c` when `f_{ξ_0}(θ₀) + c ≥ 0` a.e.
and `𝔼[ξ_0] = 1`. -/
theorem stochAEGDSampled_init_energy_sq_integral [IsProbabilityMeasure μ]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → Fin m → ℝ) (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ sampledObj f (ξ 0 ω) θ₀ + c)
    (hint : ∀ l : Fin m, Integrable (fun ω ↦ ξ 0 ω l) μ)
    (hmean : ∀ l : Fin m, ∫ ω, ξ 0 ω l ∂μ = 1) (i : Fin n) :
    Integrable (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ^ 2) μ ∧
      ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ^ 2 ∂μ = finiteSumObj f θ₀ + c := by
  have hae : (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ^ 2) =ᵐ[μ]
      fun ω ↦ sampledObj f (ξ 0 ω) θ₀ + c := by
    filter_upwards [hnonneg] with ω hω; rw [stochAEGDSampledEnergy_zero, Real.sq_sqrt hω]
  have hs0 : Integrable (fun ω ↦ sampledObj f (ξ 0 ω) θ₀) μ := by
    simp_rw [sampledObj_def]
    exact (integrable_finsetSum _ fun l _ ↦ (hint l).mul_const _).const_mul _
  refine ⟨(hs0.add (integrable_const c)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hs0 (integrable_const c),
    sampledObj_integral_eq f (fun l ω ↦ ξ 0 ω l) θ₀ hint hmean, integral_const]; simp

/-- Unconditional stochastic energy stability identity in expectation for `stochAEGDSampledState`.
-/
theorem stochAEGDSampled_mean_energy_sq_eq [IsProbabilityMeasure μ]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ}
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (hξ : ∀ k : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ k ω l))
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ sampledObj f (ξ 0 ω) θ₀ + c)
    (hint : ∀ l : Fin m, Integrable (fun ω ↦ ξ 0 ω l) μ)
    (hmean : ∀ l : Fin m, ∫ ω, ξ 0 ω l ∂μ = 1) (k : ℕ) (i : Fin n) :
    ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ (k + 1) ω i ^ 2 ∂μ =
      ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ^ 2 ∂μ -
        ∫ ω, (stochAEGDSampledEnergy f c η θ₀ ξ (k + 1) ω i -
            stochAEGDSampledEnergy f c η θ₀ ξ k ω i) ^ 2 ∂μ -
        η⁻¹ * ∫ ω, (stochAEGDSampledIter f c η θ₀ ξ (k + 1) ω i -
            stochAEGDSampledIter f c η θ₀ ξ k ω i) ^ 2 ∂μ := by
  simp_rw [stochAEGDSampledEnergy_eq_pathEnergy, stochAEGDSampledIter_eq_pathIter]
  exact stochAEGD_mean_energy_sq_eq hη θ₀ (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ 0).2.1 j)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ j).2.2)
    (stochAEGDSampled_init_energy_sq_integral f c η θ₀ ξ hnonneg hint hmean i).1 k

/-- Monotonicity of expected energy `Antitone (fun k ↦ 𝔼[r_{k,i}])` for `stochAEGDSampledState`. -/
theorem stochAEGDSampled_mean_energy_antitone [IsProbabilityMeasure μ]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ}
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (hξ : ∀ k : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ k ω l))
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ sampledObj f (ξ 0 ω) θ₀ + c)
    (hint : ∀ l : Fin m, Integrable (fun ω ↦ ξ 0 ω l) μ)
    (hmean : ∀ l : Fin m, ∫ ω, ξ 0 ω l ∂μ = 1) (i : Fin n) :
    Antitone (fun k ↦ ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ∂μ) := by
  have heq : (fun k ↦ ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ∂μ) =
      fun k ↦ ∫ ω, stochAEGDPathEnergy η θ₀
        (fun ω _ ↦ Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c))
        (stochAEGDSampledDir f c η θ₀ ξ) k ω i ∂μ := by
    ext k; simp_rw [stochAEGDSampledEnergy_eq_pathEnergy]
  rw [heq]
  exact stochAEGD_mean_energy_antitone hη θ₀ (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ 0).2.1 j)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ j).2.2)
    (stochAEGDSampled_init_energy_sq_integral f c η θ₀ ξ hnonneg hint hmean i).1

/-- Strict decrease characterization for expected energy of `stochAEGDSampledState`. -/
theorem stochAEGDSampled_mean_energy_strict_iff [IsProbabilityMeasure μ]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ}
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (hξ : ∀ k : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ k ω l))
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ sampledObj f (ξ 0 ω) θ₀ + c)
    (hint : ∀ l : Fin m, Integrable (fun ω ↦ ξ 0 ω l) μ)
    (hmean : ∀ l : Fin m, ∫ ω, ξ 0 ω l ∂μ = 1) (k : ℕ) (i : Fin n) :
    ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ (k + 1) ω i ∂μ <
        ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ∂μ ↔
      ¬ (∀ᵐ ω ∂μ,
        stochAEGDSampledEnergy f c η θ₀ ξ k ω i * stochAEGDSampledDir f c η θ₀ ξ k ω i = 0) := by
  simp_rw [stochAEGDSampledEnergy_eq_pathEnergy]
  exact stochAEGD_mean_energy_strict_iff hη θ₀ (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ 0).2.1 j)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ j).2.2)
    (stochAEGDSampled_init_energy_sq_integral f c η θ₀ ξ hnonneg hint hmean i).1 k

/-- Convergence of expected energy for `stochAEGDSampledState`. -/
theorem stochAEGDSampled_mean_energy_tendsto [IsProbabilityMeasure μ]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ}
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (hξ : ∀ k : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ k ω l))
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ sampledObj f (ξ 0 ω) θ₀ + c)
    (hint : ∀ l : Fin m, Integrable (fun ω ↦ ξ 0 ω l) μ)
    (hmean : ∀ l : Fin m, ∫ ω, ξ 0 ω l ∂μ = 1) (i : Fin n) :
    Tendsto (fun k ↦ ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ∂μ) atTop
      (𝓝 (⨅ k : ℕ, ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ∂μ)) := by
  have heq : (fun k ↦ ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ∂μ) =
      fun k ↦ ∫ ω, stochAEGDPathEnergy η θ₀
        (fun ω _ ↦ Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c))
        (stochAEGDSampledDir f c η θ₀ ξ) k ω i ∂μ := by
    ext k; simp_rw [stochAEGDSampledEnergy_eq_pathEnergy]
  rw [heq]
  exact stochAEGD_mean_energy_tendsto hη θ₀ (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ 0).2.1 j)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ j).2.2)
    (stochAEGDSampled_init_energy_sq_integral f c η θ₀ ξ hnonneg hint hmean i).1

/-- Exact infinite series bound `∑' j, 𝔼[(θ_{j+1,i} - θ_{j,i})^2] ≤ η * (f(θ₀) + c)` for
arbitrary-sampling stochastic AEGD. -/
theorem stochAEGDSampled_tsum_mean_step_sq_le [IsProbabilityMeasure μ]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ}
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (hξ : ∀ k : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ k ω l))
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ sampledObj f (ξ 0 ω) θ₀ + c)
    (hint : ∀ l : Fin m, Integrable (fun ω ↦ ξ 0 ω l) μ)
    (hmean : ∀ l : Fin m, ∫ ω, ξ 0 ω l ∂μ = 1) (i : Fin n) :
    ∑' j, ∫ ω, (stochAEGDSampledIter f c η θ₀ ξ (j + 1) ω i -
        stochAEGDSampledIter f c η θ₀ ξ j ω i) ^ 2 ∂μ ≤ η * (finiteSumObj f θ₀ + c) := by
  have hinit := stochAEGDSampled_init_energy_sq_integral f c η θ₀ ξ hnonneg hint hmean i
  simp_rw [stochAEGDSampledIter_eq_pathIter]
  calc
    ∑' j, ∫ ω, (stochAEGDPathIter η θ₀
        (fun ω _ ↦ Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c))
        (stochAEGDSampledDir f c η θ₀ ξ) (j + 1) ω i -
        stochAEGDPathIter η θ₀ (fun ω _ ↦ Real.sqrt (sampledObj f (ξ 0 ω) θ₀ + c))
          (stochAEGDSampledDir f c η θ₀ ξ) j ω i) ^ 2 ∂μ
        ≤ η * ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ^ 2 ∂μ :=
          stochAEGD_tsum_mean_step_sq_le hη θ₀ (fun _ _ ↦ Real.sqrt_nonneg _)
            (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ 0).2.1 j)
            (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ j).2.2) hinit.1
    _ = η * (finiteSumObj f θ₀ + c) := by rw [hinit.2]

/-- Vanishing limit `𝔼[(θ_{k+1,i} - θ_{k,i})^2] → 0` for `stochAEGDSampledState`. -/
theorem stochAEGDSampled_tendsto_mean_step_sq_zero [IsProbabilityMeasure μ]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ}
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (hξ : ∀ k : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ k ω l))
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ sampledObj f (ξ 0 ω) θ₀ + c)
    (hint : ∀ l : Fin m, Integrable (fun ω ↦ ξ 0 ω l) μ)
    (hmean : ∀ l : Fin m, ∫ ω, ξ 0 ω l ∂μ = 1) (i : Fin n) :
    Tendsto (fun k ↦ ∫ ω, (stochAEGDSampledIter f c η θ₀ ξ (k + 1) ω i -
        stochAEGDSampledIter f c η θ₀ ξ k ω i) ^ 2 ∂μ) atTop (𝓝 0) := by
  simp_rw [stochAEGDSampledIter_eq_pathIter]
  exact stochAEGD_tendsto_mean_step_sq_zero hη θ₀ (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ 0).2.1 j)
    (fun j ↦ (stochAEGDSampled_measurable c η θ₀ hf hξ j).2.2)
    (stochAEGDSampled_init_energy_sq_integral f c η θ₀ ξ hnonneg hint hmean i).1

end EnergyStability

end Papers.arxiv_2010_05109
