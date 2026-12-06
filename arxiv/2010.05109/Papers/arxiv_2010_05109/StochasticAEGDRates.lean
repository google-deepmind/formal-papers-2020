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

public import Papers.arxiv_2010_05109.StochasticAEGD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Stochastic AEGD Direction-Wise Convergence Rates and Unweighted Counterexample

This module formalizes the direction-wise convergence estimates for stochastic AEGD (`Section 4`
and `Appendix A.4` of `arXiv:2010.05109`), together with the explicit finite-dimensional
counterexample to unweighted expectation factorization and sharp repaired bounds, in Lean with
standard axioms.

## Main declarations

* `stochAEGD_thm43_unweighted_factorization_counterexample`: smooth `1`-dimensional,
  `6`-component finite-sum objective with i.i.d. uniform `1`-minibatch sampling at horizon `k = 2`
  showing failure of the unweighted factorization bound (for both `range 2` and `range 3`).
* `stochAEGDSampled_dir_sq_le`, `stochAEGDSampled_energy_diff_eq`,
  `stochAEGDSampled_energy_diff_ge`, `stochAEGDSampled_energy_pos`: pointwise step bounds under
  `a ≤ f_l + c` and `|∇f_l| ≤ G_inf`.
* `stochAEGDSampled_pathwise_dir_sq_avg_le`, `stochAEGDSampled_energy_weighted_dir_sq_avg_le`,
  `stochAEGDSampled_final_energy_weighted_dir_sq_avg_le`: pathwise and energy-weighted convergence
  rates without independence assumptions.
* `stochAEGDSampled_mean_dir_sq_avg_le_of_ae_lower`, `stochAEGDSampled_fullBatch_dir_sq_avg_le`:
  unweighted expectation rates under an almost-sure positive energy lower bound and for full-batch
  (`m`-minibatch) sampling.
* `stochAEGD_thm42_non_strict_energy_witness`: genuinely stochastic `2`-component `1`-minibatch
  non-stationary witness where expected energy strictly decreases on step `0` (`𝔼[r_1] < 𝔼[r_0]`)
  before plateauing (`𝔼[r_2] = 𝔼[r_1]`) after hitting the minimizer.

## Source correspondence

From `AEGD_article_revised.tex` (`arXiv:2010.05109`):

*  (Section 4): `stochAEGD_thm42_non_strict_energy_witness`.
*  and Appendix A.4:
  `stochAEGD_thm43_unweighted_factorization_counterexample`, `stochAEGDSampled_dir_sq_le`,
  `stochAEGDSampled_energy_diff_eq`, `stochAEGDSampled_energy_diff_ge`,
  `stochAEGDSampled_pathwise_dir_sq_avg_le`, `stochAEGDSampled_energy_weighted_dir_sq_avg_le`,
  `stochAEGDSampled_final_energy_weighted_dir_sq_avg_le`,
  `stochAEGDSampled_mean_dir_sq_avg_le_of_ae_lower`, `stochAEGDSampled_fullBatch_dir_sq_avg_le`.

## Formalization Notes

* In  (Section 4), $\mathbb{E}[r_{k,i}]$ is asserted to be strictly decreasing,
  whereas `stochAEGD_thm42_non_strict_energy_witness` shows on a non-constant, non-stationary
  `1`-minibatch problem that $\mathbb{E}[r_1] < \mathbb{E}[r_0]$ followed by
  $\mathbb{E}[r_2] = \mathbb{E}[r_1]$ once the minimizer is reached.
* In  and Appendix A.4, three issues occur:
  1. Appendix A.4 factors $\mathbb{E}[r_{j,i} v_{j,i}^2]$ as
     $\mathbb{E}[r_{j,i}]\,\mathbb{E}[v_{j,i}^2]$ and replaces $\mathbb{E}[r_{j,i}]$ by
     $\mathbb{E}[r_{k,i}]$, whereas $r_{j,i}$ and $v_{j,i}^2$ are correlated through $r_{0,i}$ and
     the trajectory $\theta_j$. As shown by
     `stochAEGD_thm43_unweighted_factorization_counterexample`, the unweighted expectation
     inequality can fail even when all standing assumptions hold.
  2. The statement  writes the sum upper index as $k$ (`\sum_{j=0}^k`) rather than
     $k - 1$ as derived in Appendix A.4.
  3. The bound $v_{j,i}^2 \le G_\infty^2 / (4 a)$ for arbitrary sampling requires sample weights to
     be nonnegative and unit-normalized ($m^{-1} \sum_l \xi_l = 1$).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2010_05109

section DirectionConvergence

/-! ### Part A: Counterexample to Unweighted Factorization -/

private def ramp (u : ℝ) : ℝ :=
  if u ≤ -(25 / 72) then 25 / 72
  else if u ≤ 0 then 25 / 144 - u - (36 / 25) * u ^ 2
  else if u ≤ 25 / 72 then 25 / 144 - u + (36 / 25) * u ^ 2
  else 0

private def rampDeriv (u : ℝ) : ℝ :=
  if u ≤ -(25 / 72) then 0
  else if u ≤ 0 then -1 - (72 / 25) * u
  else if u ≤ 25 / 72 then -1 + (72 / 25) * u
  else 0

private lemma ramp_nonneg (u : ℝ) : 0 ≤ ramp u := by
  unfold ramp; split_ifs with h1 h2 h3
  · norm_num
  · nlinarith
  · have hsq : 25 / 144 - u + (36 / 25) * u ^ 2 = (36 / 25) * (u - 25 / 72) ^ 2 := by ring
    rw [hsq]; positivity
  · norm_num

private lemma ramp_le (u : ℝ) : ramp u ≤ 25 / 72 := by
  unfold ramp; split_ifs with h1 h2 h3
  · norm_num
  · have hsq : 25 / 72 - (25 / 144 - u - (36 / 25) * u ^ 2) =
        (36 / 25) * (u + 25 / 72) ^ 2 := by ring
    linarith [show 0 ≤ (36 / 25) * (u + 25 / 72) ^ 2 by positivity]
  · nlinarith
  · norm_num

private lemma rampDeriv_abs_le_one (u : ℝ) : |rampDeriv u| ≤ 1 := by
  unfold rampDeriv; split_ifs with h1 h2 h3
  · norm_num
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · norm_num

private lemma hasDerivAt_of_glue {g p q : ℝ → ℝ} {u₀ d : ℝ}
    (hp : HasDerivAt p d u₀) (hq : HasDerivAt q d u₀)
    (hgp : g =ᶠ[𝓝[Iic u₀] u₀] p) (hgq : g =ᶠ[𝓝[Ici u₀] u₀] q) (hval : g u₀ = p u₀) :
    HasDerivAt g d u₀ := by
  have hleft := hp.hasDerivWithinAt.congr_of_eventuallyEq hgp hval
  have hright := hq.hasDerivWithinAt.congr_of_eventuallyEq hgq
    (hgq.eq_of_nhdsWithin Set.self_mem_Ici)
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := u₀)]
  exact hleft.union hright

private lemma hasDerivAt_ramp (u : ℝ) : HasDerivAt ramp (rampDeriv u) u := by
  let p₁ : ℝ → ℝ := fun _ ↦ 25 / 72
  let p₂ : ℝ → ℝ := fun x ↦ 25 / 144 - x - (36 / 25) * x ^ 2
  let p₃ : ℝ → ℝ := fun x ↦ 25 / 144 - x + (36 / 25) * x ^ 2
  let p₄ : ℝ → ℝ := fun _ ↦ 0
  have hp₁ : ∀ x, HasDerivAt p₁ 0 x := fun x ↦ hasDerivAt_const x (25 / 72)
  have hp₂ : ∀ x, HasDerivAt p₂ (-1 - (72 / 25) * x) x := fun x ↦ by
    have h := ((hasDerivAt_const x (25 / 144)).fun_sub (hasDerivAt_id x)).fun_sub
      ((hasDerivAt_pow 2 x).const_mul (36 / 25))
    have hd : 0 - 1 - (36 / 25) * ((↑(2 : ℕ) : ℝ) * x ^ (2 - 1)) = -1 - (72 / 25) * x := by
      norm_num; ring
    rw [hd] at h
    exact h
  have hp₃ : ∀ x, HasDerivAt p₃ (-1 + (72 / 25) * x) x := fun x ↦ by
    have h := ((hasDerivAt_const x (25 / 144)).fun_sub (hasDerivAt_id x)).fun_add
      ((hasDerivAt_pow 2 x).const_mul (36 / 25))
    have hd : 0 - 1 + (36 / 25) * ((↑(2 : ℕ) : ℝ) * x ^ (2 - 1)) = -1 + (72 / 25) * x := by
      norm_num; ring
    rw [hd] at h
    exact h
  have hp₄ : ∀ x, HasDerivAt p₄ 0 x := fun x ↦ hasDerivAt_const x 0
  rcases lt_trichotomy u (-(25 / 72)) with hu1 | rfl | hu1
  · rw [show rampDeriv u = 0 by simp [rampDeriv, le_of_lt hu1]]
    refine (hp₁ u).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu1] with x hx; simp [ramp, le_of_lt hx, p₁]
  · rw [show rampDeriv (-(25 / 72)) = 0 by simp [rampDeriv]]
    have hq_val : HasDerivAt p₂ 0 (-(25 / 72)) := by
      convert hp₂ (-(25 / 72)) using 1; norm_num
    have hval : ramp (-(25 / 72)) = p₁ (-(25 / 72)) := by simp [ramp, p₁]
    refine hasDerivAt_of_glue (hp₁ _) hq_val ?_ ?_ hval
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≤ -(25 / 72) := hx
      simp [ramp, hx', p₁]
    · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (by norm_num : -(25 / 72 : ℝ) < 0)] with x hx hge
      have hlt0 : x < 0 := hx
      have hge0 : -(25 / 72) ≤ x := hge
      rcases lt_or_eq_of_le hge0 with hlt | rfl
      · simp [ramp, not_le.mpr hlt, le_of_lt hlt0, p₂]
      · simp [ramp, p₂]; norm_num
  · rcases lt_trichotomy u 0 with hu2 | rfl | hu2
    · rw [show rampDeriv u = -1 - (72 / 25) * u by simp [rampDeriv, not_le.mpr hu1, le_of_lt hu2]]
      refine (hp₂ u).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu1, hu2⟩] with x hx
      simp [ramp, not_le.mpr hx.1, le_of_lt hx.2, p₂]
    · rw [show rampDeriv 0 = -1 by simp [rampDeriv]]
      have hp_val : HasDerivAt p₂ (-1) 0 := by convert hp₂ 0 using 1; norm_num
      have hq_val : HasDerivAt p₃ (-1) 0 := by convert hp₃ 0 using 1; norm_num
      have hval : ramp 0 = p₂ 0 := by simp [ramp, p₂]
      refine hasDerivAt_of_glue hp_val hq_val ?_ ?_ hval
      · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Ioi_mem_nhds (by norm_num : -(25 / 72 : ℝ) < 0)] with x hx hle
        have hgt0 : -(25 / 72) < x := hx
        have hle0 : x ≤ 0 := hle
        simp [ramp, not_le.mpr hgt0, hle0, p₂]
      · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 25 / 72)] with x hx hge
        have hlt25 : x < 25 / 72 := hx
        have hge0 : 0 ≤ x := hge
        rcases lt_or_eq_of_le hge0 with hlt | rfl
        · have h1 : ¬ x ≤ -(25 / 72) := not_le.mpr (by linarith)
          have h2 : ¬ x ≤ 0 := not_le.mpr hlt
          have h3 : x ≤ 25 / 72 := le_of_lt hlt25
          simp [ramp, h1, h2, h3, p₃]
        · simp [ramp, p₃]
    · rcases lt_trichotomy u (25 / 72) with hu3 | rfl | hu3
      · rw [show rampDeriv u = -1 + (72 / 25) * u by
            simp [rampDeriv, not_le.mpr (by linarith : -(25 / 72) < u),
              not_le.mpr hu2, le_of_lt hu3]]
        refine (hp₃ u).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hu2, hu3⟩] with x hx
        simp [ramp, not_le.mpr (by linarith [hx.1] : -(25 / 72) < x), not_le.mpr hx.1,
          le_of_lt hx.2, p₃]
      · rw [show rampDeriv (25 / 72) = 0 by simp [rampDeriv]]
        refine hasDerivAt_of_glue (by convert hp₃ (25 / 72) using 1; norm_num) (hp₄ _) ?_ ?_
          (by simp [ramp, p₃]; norm_num)
        · filter_upwards [Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 25 / 72)] with x hx
          simp [ramp, not_le.mpr (by linarith [hx.1] : -(25 / 72) < x),
            not_le.mpr hx.1, hx.2, p₃]
        · filter_upwards [self_mem_nhdsWithin] with x hx
          rcases lt_or_eq_of_le (Set.mem_Ici.mp hx) with hlt | rfl
          · simp [ramp, not_le.mpr (by linarith : -(25 / 72) < x),
              not_le.mpr (by linarith : 0 < x), not_le.mpr hlt, p₄]
          · simp [ramp, p₄]; norm_num
      · rw [show rampDeriv u = 0 by simp [rampDeriv, not_le.mpr (by linarith : -(25 / 72) < u),
            not_le.mpr (by linarith : 0 < u), not_le.mpr hu3]]
        refine (hp₄ u).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hu3] with x hx
        rw [Set.mem_Ioi] at hx
        simp [ramp, not_le.mpr (by linarith : -(25 / 72) < x),
          not_le.mpr (by linarith : 0 < x), not_le.mpr hx, p₄]

private def phiSmall (x : ℝ) : ℝ := ramp x + ramp (169 / 90 - x)
private def phiSmallDeriv (x : ℝ) : ℝ := rampDeriv x - rampDeriv (169 / 90 - x)
private def phiBig (x : ℝ) : ℝ := 999999 + 25 / 144 - phiSmall x

private lemma hasDerivAt_phiSmall (x : ℝ) : HasDerivAt phiSmall (phiSmallDeriv x) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ 169 / 90 - y) (-1) x := by
    simpa using (hasDerivAt_const x (169 / 90)).fun_sub (hasDerivAt_id x)
  have h := (hasDerivAt_ramp x).fun_add ((hasDerivAt_ramp (169 / 90 - x)).comp x hsub)
  have heq : phiSmallDeriv x = rampDeriv x + rampDeriv (169 / 90 - x) * -1 := by
    dsimp [phiSmallDeriv]; ring
  rw [heq]; exact h

private lemma hasDerivAt_phiBig (x : ℝ) : HasDerivAt phiBig (-phiSmallDeriv x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ 999999 + 25 / 144 - phiSmall y) (0 - phiSmallDeriv x) x :=
    (hasDerivAt_const x (999999 + 25 / 144)).fun_sub (hasDerivAt_phiSmall x)
  change HasDerivAt (fun y : ℝ ↦ 999999 + 25 / 144 - phiSmall y) (-phiSmallDeriv x) x
  simpa only [zero_sub] using h

private lemma phiSmall_nonneg (x : ℝ) : 0 ≤ phiSmall x :=
  add_nonneg (ramp_nonneg x) (ramp_nonneg _)

private lemma phiSmall_le (x : ℝ) : phiSmall x ≤ 25 / 72 := by
  unfold phiSmall
  rcases le_or_gt (25 / 72) x with hx | hx
  · have h0 : ramp x = 0 := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [ramp]; norm_num
      · simp [ramp, not_le.mpr (by linarith : -(25 / 72) < x),
          not_le.mpr (by linarith : 0 < x), not_le.mpr hlt]
    linarith [ramp_le (169 / 90 - x)]
  · have hy : 25 / 72 < 169 / 90 - x := by linarith
    have h0 : ramp (169 / 90 - x) = 0 := by
      simp [ramp, not_le.mpr (by linarith : -(25 / 72) < 169 / 90 - x),
        not_le.mpr (by linarith : 0 < 169 / 90 - x), not_le.mpr hy]
    linarith [ramp_le x]

private lemma phiBig_nonneg (x : ℝ) : 0 ≤ phiBig x := by unfold phiBig; linarith [phiSmall_le x]

private lemma phiSmallDeriv_abs_le_one (x : ℝ) : |phiSmallDeriv x| ≤ 1 := by
  unfold phiSmallDeriv
  rcases le_or_gt (25 / 72) x with hx | hx
  · have h0 : rampDeriv x = 0 := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [rampDeriv]
      · simp [rampDeriv, not_le.mpr (by linarith : -(25 / 72) < x),
          not_le.mpr (by linarith : 0 < x), not_le.mpr hlt]
    rw [h0, zero_sub, abs_neg]; exact rampDeriv_abs_le_one _
  · have hy : 25 / 72 < 169 / 90 - x := by linarith
    have h0 : rampDeriv (169 / 90 - x) = 0 := by
      simp [rampDeriv, not_le.mpr (by linarith : -(25 / 72) < 169 / 90 - x),
        not_le.mpr (by linarith : 0 < 169 / 90 - x), not_le.mpr hy]
    rw [h0, sub_zero]; exact rampDeriv_abs_le_one x

private lemma phiSmall_zero : phiSmall 0 = 25 / 144 := by
  simp [phiSmall, ramp]; norm_num

private lemma phiSmallDeriv_zero : phiSmallDeriv 0 = -1 := by
  simp [phiSmallDeriv, rampDeriv]; norm_num

private lemma phiSmall_t1 : phiSmall (169 / 90) = 25 / 144 := by
  simp [phiSmall, ramp]; norm_num

private lemma phiSmallDeriv_t1 : phiSmallDeriv (169 / 90) = 1 := by
  simp [phiSmallDeriv, rampDeriv]; norm_num

private lemma phiSmallDeriv_eq_zero_of_le {x : ℝ} (hx : x ≤ -(25 / 72)) : phiSmallDeriv x = 0 := by
  have hd1 : rampDeriv x = 0 := by simp [rampDeriv, hx]
  have hd2 : rampDeriv (169 / 90 - x) = 0 := by
    simp [rampDeriv, not_le.mpr (by linarith : -(25 / 72) < 169 / 90 - x),
      not_le.mpr (by linarith : 0 < 169 / 90 - x),
      not_le.mpr (by linarith : 25 / 72 < 169 / 90 - x)]
  simp [phiSmallDeriv, hd1, hd2]

private lemma hasGradientAt_fin1_comp {g : ℝ → ℝ} {g' : ℝ}
    (θ : EuclideanSpace ℝ (Fin 1)) (hg : HasDerivAt g g' (θ 0)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ g') θ := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0))
      (ContinuousLinearMap.toSpanSingleton ℝ g' ∘SL L) θ :=
    hg.hasFDerivAt.comp θ L.hasFDerivAt
  have hmap : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ g') =
      ContinuousLinearMap.toSpanSingleton ℝ g' ∘SL L := by
    ext h; simp [L, PiLp.inner_apply, smul_eq_mul, mul_comm]
  rwa [hmap]

private lemma unif6_cube_integral_ge {instM : MeasurableSpace (Fin 6 × Fin 6 × Fin 6)}
    [instS : MeasurableSingletonClass (Fin 6 × Fin 6 × Fin 6)]
    {p : PMF (Fin 6 × Fin 6 × Fin 6)} (hp : ∀ q, p q = (216 : ℝ≥0∞)⁻¹)
    (g h : Fin 6 × Fin 6 × Fin 6 → ℝ) (c : ℝ)
    (hle : ∀ q, h q ≤ g q) (hsum : c ≤ (216 : ℝ)⁻¹ * ∑ q, h q) :
    c ≤ ∫ q, g q ∂(@PMF.toMeasure _ instM p) := by
  rw [@PMF.integral_eq_sum _ instM instS]
  have hterm : ∀ q, (p q).toReal • g q = (216 : ℝ)⁻¹ * g q := fun q ↦ by
    rw [hp q]; simp [ENNReal.toReal_inv]
  simp_rw [hterm, ← Finset.mul_sum]
  exact hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hle q) (by norm_num))

/-- Counterexample showing that unweighted factorization in the stochastic direction-wise rate can
fail on a smooth `1`-dimensional, `6`-component finite-sum objective with i.i.d. uniform
`1`-minibatch sampling at horizon `k = 2` (both for sum upper index `k - 1` and `k`). -/
theorem stochAEGD_thm43_unweighted_factorization_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : Fin 6 → EuclideanSpace ℝ (Fin 1) → ℝ) (c a G_inf η : ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (B_rv : ℕ → Ω → Finset (Fin 6)),
      0 < a ∧ 0 ≤ G_inf ∧ 0 < η ∧
      (∀ l : Fin 6, Differentiable ℝ (f l)) ∧
      (∀ l : Fin 6, ∀ θ, a ≤ f l θ + c) ∧
      (∀ l : Fin 6, ∀ θ, ∀ i : Fin 1, |gradient (f l) θ i| ≤ G_inf) ∧
      (∀ j : ℕ, ∀ B ∈ (Finset.univ : Finset (Fin 6)).powersetCard 1,
        MeasurableSet (B_rv j ⁻¹' {B}) ∧
          (μ (B_rv j ⁻¹' {B})).toReal = (Nat.choose 6 1 : ℝ)⁻¹) ∧
      (∀ B₀ ∈ (Finset.univ : Finset (Fin 6)).powersetCard 1,
        ∀ B₁ ∈ (Finset.univ : Finset (Fin 6)).powersetCard 1,
          ∀ B₂ ∈ (Finset.univ : Finset (Fin 6)).powersetCard 1,
            (μ (B_rv 0 ⁻¹' {B₀} ∩ B_rv 1 ⁻¹' {B₁} ∩ B_rv 2 ⁻¹' {B₂})).toReal =
              ((Nat.choose 6 1 : ℝ)⁻¹) ^ 3) ∧
      let ξ : ℕ → Ω → Fin 6 → ℝ := fun j ω ↦ minibatchWeight 1 (B_rv j ω)
      let C₀ : ℝ :=
        (∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω 0 ∂μ) * (2 * a + η * G_inf ^ 2) /
          (4 * a * η)
      C₀ / ((2 : ℝ) * ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 2 ω 0 ∂μ) <
        (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range 2,
          ∫ ω, (stochAEGDSampledDir f c η θ₀ ξ j ω 0) ^ 2 ∂μ ∧
      C₀ / ((2 : ℝ) * ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 2 ω 0 ∂μ) <
        (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          ∫ ω, (stochAEGDSampledDir f c η θ₀ ξ j ω 0) ^ 2 ∂μ := by
  let Ω := Fin 6 × Fin 6 × Fin 6
  let instM : MeasurableSpace Ω := ⊤
  let instS : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let p : PMF Ω := PMF.ofFintype (fun _ : Ω ↦ (216 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num [ENNReal.mul_inv_cancel])
  let μ : Measure Ω := @PMF.toMeasure Ω instM p
  let f : Fin 6 → EuclideanSpace ℝ (Fin 1) → ℝ := fun l θ ↦
    if l.val < 5 then phiSmall (θ 0) else phiBig (θ 0)
  let idx : ℕ → Ω → Fin 6
    | 0, q => q.1
    | 1, q => q.2.1
    | _ + 2, q => q.2.2
  let B_rv : ℕ → Ω → Finset (Fin 6) := fun j q ↦ {idx j q}
  have hf_diff : ∀ l : Fin 6, Differentiable ℝ (f l) := fun l θ ↦ by
    by_cases hl : l.val < 5
    · have hfeq : f l = fun x ↦ phiSmall (x 0) :=
        funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hl h
      rw [hfeq]
      exact (hasGradientAt_fin1_comp θ (hasDerivAt_phiSmall (θ 0))).differentiableAt
    · have hfeq : f l = fun x ↦ phiBig (x 0) :=
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hl
      rw [hfeq]
      exact (hasGradientAt_fin1_comp θ (hasDerivAt_phiBig (θ 0))).differentiableAt
  refine ⟨Ω, instM, μ, @PMF.toMeasure.isProbabilityMeasure Ω instM p, f, 1, 1, 1, 169 / 18, 0,
    B_rv, by norm_num, by norm_num, by norm_num, hf_diff, ?_, ?_, ?_, ?_, ?_⟩
  · intro l θ; dsimp [f]; split_ifs
    · linarith [phiSmall_nonneg (θ 0)]
    · linarith [phiBig_nonneg (θ 0)]
  · intro l θ i; fin_cases i
    by_cases hl : l.val < 5
    · have hfeq : f l = fun x ↦ phiSmall (x 0) :=
        funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hl h
      rw [hfeq, (hasGradientAt_fin1_comp θ (hasDerivAt_phiSmall (θ 0))).gradient]
      simpa using phiSmallDeriv_abs_le_one (θ 0)
    · have hfeq : f l = fun x ↦ phiBig (x 0) :=
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hl
      rw [hfeq, (hasGradientAt_fin1_comp θ (hasDerivAt_phiBig (θ 0))).gradient]
      simpa [abs_neg] using phiSmallDeriv_abs_le_one (θ 0)
  · intro j B hB; refine ⟨trivial, ?_⟩
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hB).2 with ⟨b₀, rfl⟩
    have hpre : B_rv j ⁻¹' {({b₀} : Finset (Fin 6))} = {q : Ω | idx j q = b₀} := by
      ext q; simp [B_rv]
    rw [hpre]
    simp only [μ, @PMF.toMeasure_apply_fintype Ω instM p]
    have hsum : ∑ q : Ω, ({q' : Ω | idx j q' = b₀}.indicator p q) = 36 * (216 : ℝ≥0∞)⁻¹ := by
      have hind : ∀ q : Ω, ({q' : Ω | idx j q' = b₀}.indicator p q) =
          if idx j q = b₀ then (216 : ℝ≥0∞)⁻¹ else 0 := fun q ↦ by simp [p, Set.indicator]
      simp_rw [hind]; dsimp [Ω]
      have hcard6 : ∀ c₀ : Fin 6, (∑ x : Fin 6, if x = c₀ then (216 : ℝ≥0∞)⁻¹ else 0) =
          (216 : ℝ≥0∞)⁻¹ := fun c₀ ↦ by
        simp [Finset.sum_ite_eq']
      have hcard6_const : ∑ _ : Fin 6, (216 : ℝ≥0∞)⁻¹ = 6 * (216 : ℝ≥0∞)⁻¹ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases j with _ | _ | j
      · simp_rw [idx, Fintype.sum_prod_type]
        calc
          ∑ x : Fin 6, ∑ x_1 : Fin 6, ∑ y : Fin 6, (if x = b₀ then (216 : ℝ≥0∞)⁻¹ else 0)
              = ∑ x : Fin 6, if x = b₀ then 36 * (216 : ℝ≥0∞)⁻¹ else 0 := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ = 36 * (216 : ℝ≥0∞)⁻¹ := by simp [Finset.sum_ite_eq']
      · simp_rw [idx, Fintype.sum_prod_type]
        calc
          ∑ x : Fin 6, ∑ x₁ : Fin 6, ∑ _ : Fin 6, (if x₁ = b₀ then (216 : ℝ≥0∞)⁻¹ else 0)
              = ∑ _ : Fin 6, ∑ x₁ : Fin 6, if x₁ = b₀ then 6 * (216 : ℝ≥0∞)⁻¹ else 0 := by
                  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
                  split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ _ : Fin 6, (6 * (216 : ℝ≥0∞)⁻¹) := by
                refine Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite_eq']
          _ = 36 * (216 : ℝ≥0∞)⁻¹ := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
      · simp_rw [idx, Fintype.sum_prod_type, hcard6, hcard6_const]
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum, show (Nat.choose 6 1 : ℝ)⁻¹ = 1 / 6 by norm_num]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  · intro B₀ hB₀ B₁ hB₁ B₂ hB₂
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hB₀).2 with ⟨a₀, rfl⟩
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hB₁).2 with ⟨a₁, rfl⟩
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hB₂).2 with ⟨a₂, rfl⟩
    have hset : B_rv 0 ⁻¹' {({a₀} : Finset (Fin 6))} ∩ B_rv 1 ⁻¹' {({a₁} : Finset (Fin 6))} ∩
        B_rv 2 ⁻¹' {({a₂} : Finset (Fin 6))} = {((a₀, a₁, a₂) : Ω)} := by
      ext ⟨x₀, x₁, x₂⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, B_rv, idx,
        Finset.singleton_inj, and_assoc]
      exact ⟨fun ⟨h0, h1, h2⟩ ↦ by subst h0 h1 h2; rfl,
        fun h ↦ by injection h with h0 h12; injection h12 with h1 h2; exact ⟨h0, h1, h2⟩⟩
    rw [hset]
    change ((@PMF.toMeasure Ω instM p) {((a₀, a₁, a₂) : Ω)}).toReal = (Nat.choose 6 1 : ℝ)⁻¹ ^ 3
    rw [@PMF.toMeasure_apply_singleton Ω instM p _ trivial]
    simp [p, ENNReal.toReal_inv]; norm_num
  · dsimp only
    have hp_val : ∀ q : Ω, p q = (216 : ℝ≥0∞)⁻¹ := fun _ ↦ rfl
    have hgrad_small : ∀ θ : EuclideanSpace ℝ (Fin 1), ∀ l : Fin 6, l.val < 5 →
        gradient (f l) θ 0 = phiSmallDeriv (θ 0) := fun θ l hl ↦ by
      have hfeq : f l = fun x ↦ phiSmall (x 0) :=
        funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hl h
      rw [hfeq, (hasGradientAt_fin1_comp θ (hasDerivAt_phiSmall (θ 0))).gradient]
    have hgrad_big : ∀ θ : EuclideanSpace ℝ (Fin 1),
        gradient (f 5) θ 0 = -phiSmallDeriv (θ 0) := fun θ ↦ by
      have hfeq : f 5 = fun x ↦ phiBig (x 0) :=
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      rw [hfeq, (hasGradientAt_fin1_comp θ (hasDerivAt_phiBig (θ 0))).gradient]
    have hsampled_eq : ∀ j q θ,
        sampledObj f (minibatchWeight 1 (B_rv j q)) θ = f (idx j q) θ := fun j q θ ↦ by
      simp [B_rv]
    have hgrad_sampled : ∀ j q θ,
        gradient (sampledObj f (minibatchWeight 1 (B_rv j q))) θ = gradient (f (idx j q)) θ :=
      fun j q θ ↦ by
        dsimp [B_rv]; rw [sampledObj_gradient _ (fun l ↦ (hf_diff l).differentiableAt)]; simp
    have hr0_small : ∀ q : Ω, q.1.val < 5 →
        stochAEGDSampledEnergy f 1 (169 / 18) 0 (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 0 q 0 =
          13 / 12 := fun q hq ↦ by
      rw [stochAEGDSampledEnergy_zero]
      rw [show sampledObj f (minibatchWeight 1 (B_rv 0 q)) 0 = f (idx 0 q) 0 from
        hsampled_eq 0 q 0]
      have hz : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      change Real.sqrt (f q.1 0 + 1) = 13 / 12
      have hfq : f q.1 0 = 25 / 144 := by
        dsimp [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
        change phiSmall ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 25 / 144
        rw [hz, phiSmall_zero]
      rw [hfq, show (25 / 144 + 1 : ℝ) = (13 / 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hr0_big : ∀ q : Ω, q.1 = 5 →
        stochAEGDSampledEnergy f 1 (169 / 18) 0 (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 0 q 0 =
          1000 := fun q hq ↦ by
      rw [stochAEGDSampledEnergy_zero]
      rw [show sampledObj f (minibatchWeight 1 (B_rv 0 q)) 0 = f (idx 0 q) 0 from
        hsampled_eq 0 q 0]
      have hnot : ¬ q.1.val < 5 := by simp [hq]
      have hz : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      change Real.sqrt (f q.1 0 + 1) = 1000
      have hfq : f q.1 0 = 999999 := by
        dsimp [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        change phiBig ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 999999
        rw [hz, phiBig, phiSmall_zero]; norm_num
      rw [hfq, show (999999 + 1 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hv0_small : ∀ q : Ω, q.1.val < 5 →
        stochAEGDSampledDir f 1 (169 / 18) 0 (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 0 q 0 =
          -(6 / 13) := fun q hq ↦ by
      rw [stochAEGDSampledDir_def, stochAEGDDirection_def, stochAEGDSampledIter_zero]
      change (2 * Real.sqrt (sampledObj f (minibatchWeight 1 (B_rv 0 q)) 0 + 1))⁻¹ *
        (gradient (sampledObj f (minibatchWeight 1 (B_rv 0 q))) 0).ofLp 0 = -(6 / 13)
      rw [hsampled_eq 0 q, hgrad_sampled 0 q]
      have hidx0 : idx 0 q = q.1 := rfl
      have hz : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      have hf0 : f q.1 0 = 25 / 144 := by simp [f, hq, phiSmall_zero]
      rw [hidx0, hgrad_small 0 q.1 hq, hz, phiSmallDeriv_zero, hf0,
        show (25 / 144 + 1 : ℝ) = (13 / 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hθ1_small : ∀ q : Ω, q.1.val < 5 →
        stochAEGDSampledIter f 1 (169 / 18) 0 (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q 0 =
          169 / 90 := fun q hq ↦ by
      have hr1 : stochAEGDSampledEnergy f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q 0 = 13 / 60 := by
        rw [stochAEGDSampledEnergy_succ, hr0_small q hq, hv0_small q hq]; norm_num
      rw [stochAEGDSampledIter_succ, hr1, hv0_small q hq]
      change (0 : EuclideanSpace ℝ (Fin 1)) 0 - _ = _; norm_num
    have hv1_small : ∀ q : Ω, q.1.val < 5 → q.2.1.val < 5 →
        stochAEGDSampledDir f 1 (169 / 18) 0 (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q 0 =
          6 / 13 := fun q hq1 hq2 ↦ by
      rw [stochAEGDSampledDir_def, stochAEGDDirection_def]
      change (2 * Real.sqrt (sampledObj f (minibatchWeight 1 (B_rv 1 q)) _ + 1))⁻¹ *
        (gradient (sampledObj f (minibatchWeight 1 (B_rv 1 q))) _).ofLp 0 = 6 / 13
      rw [hsampled_eq 1 q, hgrad_sampled 1 q]
      have hidx1 : idx 1 q = q.2.1 := rfl
      have hθ := hθ1_small q hq1
      have hf1 : f q.2.1
          (stochAEGDSampledIter f 1 (169 / 18) 0
            (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q) = 25 / 144 := by
        dsimp [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq2 h)]
        change phiSmall
          ((stochAEGDSampledIter f 1 (169 / 18) 0
            (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q).ofLp 0) = 25 / 144
        rw [hθ, phiSmall_t1]
      rw [hidx1, hgrad_small _ q.2.1 hq2]
      have hg1 : phiSmallDeriv
          ((stochAEGDSampledIter f 1 (169 / 18) 0
            (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q).ofLp 0) = 1 := by
        rw [hθ, phiSmallDeriv_t1]
      rw [hg1, hf1, show (25 / 144 + 1 : ℝ) = (13 / 12) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have hv0_big : ∀ q : Ω, q.1 = 5 →
        stochAEGDSampledDir f 1 (169 / 18) 0 (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 0 q 0 =
          1 / 2000 := fun q hq ↦ by
      rw [stochAEGDSampledDir_def, stochAEGDDirection_def, stochAEGDSampledIter_zero]
      change (2 * Real.sqrt (sampledObj f (minibatchWeight 1 (B_rv 0 q)) 0 + 1))⁻¹ *
        (gradient (sampledObj f (minibatchWeight 1 (B_rv 0 q))) 0).ofLp 0 = 1 / 2000
      rw [hsampled_eq 0 q, hgrad_sampled 0 q]
      have hidx0 : idx 0 q = 5 := hq
      have hz : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      have hf5 : f 5 0 = 999999 := by
        have hnot : ¬ (5 : Fin 6).val < 5 := by decide
        have hfeq : f 5 0 = phiBig ((0 : EuclideanSpace ℝ (Fin 1)) 0) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        rw [hfeq, hz, phiBig, phiSmall_zero]; norm_num
      rw [hidx0, hgrad_big 0, hz, phiSmallDeriv_zero, hf5,
        show (999999 + 1 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hr1_big : ∀ q : Ω, q.1 = 5 →
        stochAEGDSampledEnergy f 1 (169 / 18) 0 (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q 0 =
          36000000000 / 36000169 := fun q hq ↦ by
      rw [stochAEGDSampledEnergy_succ, hr0_big q hq, hv0_big q hq]; norm_num
    have hθ1_big : ∀ q : Ω, q.1 = 5 →
        stochAEGDSampledIter f 1 (169 / 18) 0 (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q 0 ≤
          -(25 / 72) := fun q hq ↦ by
      rw [stochAEGDSampledIter_succ, hr1_big q hq, hv0_big q hq]
      change (0 : EuclideanSpace ℝ (Fin 1)) 0 - _ ≤ -(25 / 72); norm_num
    have hv1_big : ∀ q : Ω, q.1 = 5 →
        stochAEGDSampledDir f 1 (169 / 18) 0 (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q 0 = 0 :=
      fun q hq ↦ by
        rw [stochAEGDSampledDir_def, stochAEGDDirection_def]
        change (2 * Real.sqrt _)⁻¹ *
          (gradient (sampledObj f (minibatchWeight 1 (B_rv 1 q))) _).ofLp 0 = 0
        rw [hgrad_sampled 1 q]
        have hle := hθ1_big q hq
        have hgrad0 : gradient (f (idx 1 q))
            (stochAEGDSampledIter f 1 (169 / 18) 0
              (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q) 0 = 0 := by
          by_cases hl : (idx 1 q).val < 5
          · rw [hgrad_small _ _ hl, phiSmallDeriv_eq_zero_of_le hle]
          · rw [show idx 1 q = 5 by omega, hgrad_big, phiSmallDeriv_eq_zero_of_le hle, neg_zero]
        rw [hgrad0, mul_zero]
    have hr0_int_val :
        ∫ q, stochAEGDSampledEnergy f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 0 q 0 ∂μ = 12065 / 72 := by
      rw [@PMF.integral_eq_sum _ instM instS]
      have hterm : ∀ q : Ω, (p q).toReal • stochAEGDSampledEnergy f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 0 q 0 =
          (216 : ℝ)⁻¹ * if q.1.val < 5 then (13 / 12 : ℝ) else 1000 := fun q ↦ by
        rw [hp_val q]; simp only [ENNReal.toReal_inv, smul_eq_mul]
        congr 1; split_ifs with hq
        · exact hr0_small q hq
        · exact hr0_big q (by omega)
      simp_rw [hterm, ← Finset.mul_sum]
      dsimp [Ω]; simp [Fintype.sum_prod_type, Fin.sum_univ_six]; norm_num
    have hr2_int_lb : (333 : ℝ) / 2 ≤
        ∫ q, stochAEGDSampledEnergy f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 2 q 0 ∂μ :=
      unif6_cube_integral_ge (instM := instM) (instS := instS) hp_val
        (fun q ↦ stochAEGDSampledEnergy f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 2 q 0)
        (fun q ↦ if q.1 = 5 then 999 else 0) ((333 : ℝ) / 2)
        (fun q ↦ by
          split_ifs with hq
          · rw [stochAEGDSampledEnergy_succ, hv1_big q hq, hr1_big q hq]; norm_num
          · rw [stochAEGDSampledEnergy_eq_pathEnergy]
            exact stochAEGDPath_energy_nonneg (by norm_num) _ (fun _ _ ↦ Real.sqrt_nonneg _)
              _ _ _ _)
        (by simp [Fintype.sum_prod_type, Fin.sum_univ_six]; norm_num)
    have hv0_int_lb : (30 : ℝ) / 169 ≤
        ∫ q, (stochAEGDSampledDir f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 0 q 0) ^ 2 ∂μ :=
      unif6_cube_integral_ge (instM := instM) (instS := instS) hp_val
        (fun q ↦ (stochAEGDSampledDir f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 0 q 0) ^ 2)
        (fun q ↦ if q.1.val < 5 then 36 / 169 else 0) ((30 : ℝ) / 169) (fun q ↦ by
          dsimp only; split_ifs with hq
          · rw [hv0_small q hq]; norm_num
          · exact sq_nonneg _)
        (by simp [Fintype.sum_prod_type, Fin.sum_univ_six]; norm_num)
    have hv1_int_lb : (25 : ℝ) / 169 ≤
        ∫ q, (stochAEGDSampledDir f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q 0) ^ 2 ∂μ :=
      unif6_cube_integral_ge (instM := instM) (instS := instS) hp_val
        (fun q ↦ (stochAEGDSampledDir f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 1 q 0) ^ 2)
        (fun q ↦ if q.1.val < 5 ∧ q.2.1.val < 5 then 36 / 169 else 0) ((25 : ℝ) / 169)
        (fun q ↦ by
          split_ifs with hq
          · rw [hv1_small q hq.1 hq.2]; norm_num
          · exact sq_nonneg _)
        (by simp [Fintype.sum_prod_type, Fin.sum_univ_six]; norm_num)
    have hv2_int_nonneg :
        0 ≤ ∫ q, (stochAEGDSampledDir f 1 (169 / 18) 0
          (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 2 q 0) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hLHS_le :
        (∫ ω, stochAEGDSampledEnergy f 1 (169 / 18) 0
            (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 0 ω 0 ∂μ) *
            (2 * 1 + 169 / 18 * 1 ^ 2) / (4 * 1 * (169 / 18)) /
            ((2 : ℝ) * ∫ ω, stochAEGDSampledEnergy f 1 (169 / 18) 0
              (fun j ω ↦ minibatchWeight 1 (B_rv j ω)) 2 ω 0 ∂μ) ≤
          2473325 / 48672 / 333 := by
      rw [hr0_int_val, show (12065 / 72 : ℝ) * (2 * 1 + 169 / 18 * 1 ^ 2) / (4 * 1 * (169 / 18)) =
          2473325 / 48672 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hgap : (2473325 : ℝ) / 48672 / 333 < 55 / 338 := by norm_num
    refine ⟨lt_of_le_of_lt hLHS_le (lt_of_lt_of_le hgap ?_),
      lt_of_le_of_lt hLHS_le (lt_of_lt_of_le hgap ?_)⟩
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; linarith
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; linarith

/-! ### Part B: Sharp Repaired Direction-Wise Convergence Estimates -/

section RepairedRates

variable {Ω : Type*} {m n : ℕ}

/-- Pointwise bound `(v_{j,i}(ω))^2 ≤ G_inf^2 / (4 * a)` under `a ≤ f_l + c`, `|∇f_l| ≤ G_inf`,
and nonnegative unit-normalized sample weights. -/
theorem stochAEGDSampled_dir_sq_le {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ} {a G_inf : ℝ}
    (ha_pos : 0 < a) (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (ha : ∀ l : Fin m, ∀ θ, a ≤ f l θ + c)
    (hgrad : ∀ l : Fin m, ∀ θ, ∀ i : Fin n, |gradient (f l) θ i| ≤ G_inf)
    (hξ_nonneg : ∀ j : ℕ, ∀ ω : Ω, ∀ l : Fin m, 0 ≤ ξ j ω l)
    (hξ_norm : ∀ j : ℕ, ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ l : Fin m, ξ j ω l = 1)
    (j : ℕ) (ω : Ω) (i : Fin n) :
    (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ≤ G_inf ^ 2 / (4 * a) := by
  let θj := stochAEGDSampledIter f c η θ₀ ξ j ω
  have hs_pos : 0 < sampledObj f (ξ j ω) θj + c :=
    lt_of_lt_of_le ha_pos (sampledObj_add_const_ge (hξ_nonneg j ω) (hξ_norm j ω) (fun l ↦ ha l θj))
  have hg_abs := sampledObj_gradient_coord_abs_le (hξ_nonneg j ω) (hξ_norm j ω)
    (fun l ↦ (hf l).differentiableAt) (fun l ↦ hgrad l θj) i
  have hg_sq : (gradient (sampledObj f (ξ j ω)) θj i) ^ 2 ≤ G_inf ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hg_abs 2
  have hsq_dir : (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 =
      (gradient (sampledObj f (ξ j ω)) θj i) ^ 2 / (4 * (sampledObj f (ξ j ω) θj + c)) := by
    rw [stochAEGDSampledDir_def, stochAEGDDirection_def]
    change ((2 * Real.sqrt (sampledObj f (ξ j ω) θj + c))⁻¹ *
        gradient (sampledObj f (ξ j ω)) θj i) ^ 2 = _
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hs_pos.le]; ring
  rw [hsq_dir]
  exact (div_le_div_of_nonneg_right hg_sq (by positivity)).trans
    (div_le_div_of_nonneg_left (sq_nonneg G_inf) (by positivity) (by
      have := sampledObj_add_const_ge (hξ_nonneg j ω) (hξ_norm j ω) (fun l ↦ ha l θj); linarith))

/-- Exact one-step energy difference identity:
`r_{j,i} - r_{j+1,i} = 2 η r_{j,i} v_{j,i}^2 / (1 + 2 η v_{j,i}^2)`. -/
theorem stochAEGDSampled_energy_diff_eq (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    {η : ℝ} (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Fin m → ℝ)
    (j : ℕ) (ω : Ω) (i : Fin n) :
    stochAEGDSampledEnergy f c η θ₀ ξ j ω i - stochAEGDSampledEnergy f c η θ₀ ξ (j + 1) ω i =
      2 * η * stochAEGDSampledEnergy f c η θ₀ ξ j ω i *
        (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 /
        (1 + 2 * η * (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2) := by
  have hden : 1 + 2 * η * (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ≠ 0 := by positivity
  rw [stochAEGDSampledEnergy_succ]; field_simp [hden]; ring

/-- Pathwise one-step energy difference lower bound:
`(4 a η / (2 a + η G_inf^2)) * (r_{j,i} v_{j,i}^2) ≤ r_{j,i} - r_{j+1,i}`. -/
theorem stochAEGDSampled_energy_diff_ge {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ}
    {a G_inf : ℝ} (ha_pos : 0 < a) (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (ha : ∀ l : Fin m, ∀ θ, a ≤ f l θ + c)
    (hgrad : ∀ l : Fin m, ∀ θ, ∀ i : Fin n, |gradient (f l) θ i| ≤ G_inf)
    (hξ_nonneg : ∀ j : ℕ, ∀ ω : Ω, ∀ l : Fin m, 0 ≤ ξ j ω l)
    (hξ_norm : ∀ j : ℕ, ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ l : Fin m, ξ j ω l = 1)
    (j : ℕ) (ω : Ω) (i : Fin n) :
    (4 * a * η / (2 * a + η * G_inf ^ 2)) *
        (stochAEGDSampledEnergy f c η θ₀ ξ j ω i * (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2) ≤
      stochAEGDSampledEnergy f c η θ₀ ξ j ω i -
        stochAEGDSampledEnergy f c η θ₀ ξ (j + 1) ω i := by
  have hv2 := stochAEGDSampled_dir_sq_le c η θ₀ ha_pos hf ha hgrad hξ_nonneg hξ_norm j ω i
  have hden_pos : 0 < 1 + 2 * η * (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 := by positivity
  have hden_le : 1 + 2 * η * (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ≤
      (2 * a + η * G_inf ^ 2) / (2 * a) := by
    have hmul : 2 * η * (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ≤
        2 * η * (G_inf ^ 2 / (4 * a)) := mul_le_mul_of_nonneg_left hv2 (by positivity)
    have heq : 1 + 2 * η * (G_inf ^ 2 / (4 * a)) = (2 * a + η * G_inf ^ 2) / (2 * a) := by
      field_simp [ha_pos.ne']; ring
    linarith
  have hinv_le : (2 * a) / (2 * a + η * G_inf ^ 2) ≤
      (1 + 2 * η * (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2)⁻¹ := by
    simpa [inv_div] using inv_anti₀ hden_pos hden_le
  have hr_nonneg : 0 ≤ stochAEGDSampledEnergy f c η θ₀ ξ j ω i := by
    rw [stochAEGDSampledEnergy_eq_pathEnergy]
    exact stochAEGDPath_energy_nonneg hη.le _ (fun _ _ ↦ Real.sqrt_nonneg _) _ _ _ _
  have hmul := mul_le_mul_of_nonneg_left hinv_le
    (show 0 ≤ 2 * η * stochAEGDSampledEnergy f c η θ₀ ξ j ω i *
      (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 by positivity)
  rw [stochAEGDSampled_energy_diff_eq f c hη.le θ₀ ξ j ω i, div_eq_mul_inv]
  refine le_trans (le_of_eq (by ring)) hmul

/-- Positivity of `stochAEGDSampledEnergy` at every step when `f_l + c ≥ a > 0`. -/
theorem stochAEGDSampled_energy_pos {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    {η : ℝ} (hη : 0 ≤ η) (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ} {a : ℝ}
    (ha_pos : 0 < a) (ha : ∀ l : Fin m, ∀ θ, a ≤ f l θ + c)
    (hξ_nonneg : ∀ j : ℕ, ∀ ω : Ω, ∀ l : Fin m, 0 ≤ ξ j ω l)
    (hξ_norm : ∀ j : ℕ, ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ l : Fin m, ξ j ω l = 1)
    (k : ℕ) (ω : Ω) (i : Fin n) :
    0 < stochAEGDSampledEnergy f c η θ₀ ξ k ω i := by
  induction k with
  | zero =>
    rw [stochAEGDSampledEnergy_zero, Real.sqrt_pos]
    exact lt_of_lt_of_le ha_pos (sampledObj_add_const_ge (hξ_nonneg 0 ω) (hξ_norm 0 ω)
      (fun l ↦ ha l θ₀))
  | succ k ih => rw [stochAEGDSampledEnergy_succ]; exact div_pos ih (by positivity)

/-- Pathwise direction-wise convergence rate:
`k⁻¹ ∑_{j < k} v_{j,i}^2 ≤ (r_{0,i} * (2 a + η G_inf^2) / (4 a η)) / (k * r_{k,i})`. -/
theorem stochAEGDSampled_pathwise_dir_sq_avg_le {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (c : ℝ) {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ}
    {a G_inf : ℝ} (ha_pos : 0 < a) (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (ha : ∀ l : Fin m, ∀ θ, a ≤ f l θ + c)
    (hgrad : ∀ l : Fin m, ∀ θ, ∀ i : Fin n, |gradient (f l) θ i| ≤ G_inf)
    (hξ_nonneg : ∀ j : ℕ, ∀ ω : Ω, ∀ l : Fin m, 0 ≤ ξ j ω l)
    (hξ_norm : ∀ j : ℕ, ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ l : Fin m, ξ j ω l = 1)
    {k : ℕ} (hk : 0 < k) (ω : Ω) (i : Fin n) :
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ≤
      (stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i * (2 * a + η * G_inf ^ 2) / (4 * a * η)) /
        ((k : ℝ) * stochAEGDSampledEnergy f c η θ₀ ξ k ω i) := by
  let α : ℝ := 4 * a * η / (2 * a + η * G_inf ^ 2)
  have hα_pos : 0 < α := by positivity
  have hrk_pos := stochAEGDSampled_energy_pos c hη.le θ₀ ha_pos ha hξ_nonneg hξ_norm k ω i
  have htel : α * ∑ j ∈ Finset.range k, stochAEGDSampledEnergy f c η θ₀ ξ j ω i *
      (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ≤ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ Finset.range k, α * (stochAEGDSampledEnergy f c η θ₀ ξ j ω i *
          (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2)
          ≤ ∑ j ∈ Finset.range k, (stochAEGDSampledEnergy f c η θ₀ ξ j ω i -
              stochAEGDSampledEnergy f c η θ₀ ξ (j + 1) ω i) :=
            Finset.sum_le_sum fun j _ ↦
              stochAEGDSampled_energy_diff_ge c hη θ₀ ha_pos hf ha hgrad hξ_nonneg hξ_norm j ω i
      _ = stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i - stochAEGDSampledEnergy f c η θ₀ ξ k ω i :=
            Finset.sum_range_sub' (fun j ↦ stochAEGDSampledEnergy f c η θ₀ ξ j ω i) k
      _ ≤ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i := by linarith
  have hlow : stochAEGDSampledEnergy f c η θ₀ ξ k ω i *
      ∑ j ∈ Finset.range k, (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ≤
      ∑ j ∈ Finset.range k, stochAEGDSampledEnergy f c η θ₀ ξ j ω i *
        (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp_rw [stochAEGDSampledEnergy_eq_pathEnergy]
    exact stochAEGDPath_energy_antitone hη.le _ (fun _ _ ↦ Real.sqrt_nonneg _) _ ω i
      (Finset.mem_range.mp hj).le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv : ∑ j ∈ Finset.range k, (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ≤
      stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i / (α * stochAEGDSampledEnergy f c η θ₀ ξ k ω i) :=
    (le_div_iff₀ (mul_pos hα_pos hrk_pos)).mpr (by
      have := (mul_le_mul_of_nonneg_left hlow hα_pos.le).trans htel; linarith)
  refine (mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hk_pos.le)).trans_eq ?_
  dsimp [α]; field_simp [hk_pos.ne', hrk_pos.ne', ha_pos.ne', hη.ne',
    show (2 * a + η * G_inf ^ 2) ≠ 0 by positivity]

private lemma stochAEGDSampled_energy_mul_dir_sq_integrable [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ} {a G_inf : ℝ}
    (ha_pos : 0 < a) (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (ha : ∀ l : Fin m, ∀ θ, a ≤ f l θ + c)
    (hgrad : ∀ l : Fin m, ∀ θ, ∀ i : Fin n, |gradient (f l) θ i| ≤ G_inf)
    (hξ_meas : ∀ j : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ j ω l))
    (hξ_nonneg : ∀ j : ℕ, ∀ ω : Ω, ∀ l : Fin m, 0 ≤ ξ j ω l)
    (hξ_norm : ∀ j : ℕ, ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ l : Fin m, ξ j ω l = 1)
    {i : Fin n} (hr₀_int : Integrable (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i) μ)
    (r_step j : ℕ) :
    Integrable (fun ω ↦
      stochAEGDSampledEnergy f c η θ₀ ξ r_step ω i *
        (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2) μ := by
  have hm_r := (stochAEGDSampled_measurable c η θ₀ hf hξ_meas r_step).2.1 i
  have hm_v := ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
    (stochAEGDSampled_measurable c η θ₀ hf hξ_meas j).2.2).pow_const 2
  refine (hr₀_int.const_mul (G_inf ^ 2 / (4 * a))).mono' (hm_r.mul hm_v).aestronglyMeasurable
    (ae_of_all μ fun ω ↦ ?_)
  have hr_nonneg : 0 ≤ stochAEGDSampledEnergy f c η θ₀ ξ r_step ω i := by
    rw [stochAEGDSampledEnergy_eq_pathEnergy]
    exact stochAEGDPath_energy_nonneg hη.le _ (fun _ _ ↦ Real.sqrt_nonneg _) _ _ _ _
  have hr_le : stochAEGDSampledEnergy f c η θ₀ ξ r_step ω i ≤
      stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i := by
    simp_rw [stochAEGDSampledEnergy_eq_pathEnergy]
    exact stochAEGDPath_energy_le_init hη.le _ (fun _ _ ↦ Real.sqrt_nonneg _) _ r_step ω i
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_nonneg (sq_nonneg _)),
    mul_comm (G_inf ^ 2 / _)]
  have hr0_nonneg : 0 ≤ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i :=
    Real.sqrt_nonneg _
  exact mul_le_mul hr_le (stochAEGDSampled_dir_sq_le c η θ₀ ha_pos hf ha hgrad hξ_nonneg
    hξ_norm j ω i) (sq_nonneg _) hr0_nonneg

/-- Energy-weighted expectation rate with step energies `r_{j,i}` (valid without independence):
`k⁻¹ ∑_{j < k} 𝔼[r_{j,i} v_{j,i}^2] ≤ C_i / k`, where
`C_i = 𝔼[r_{0,i}] * (2 a + η G_inf^2) / (4 a η)`. -/
theorem stochAEGDSampled_energy_weighted_dir_sq_avg_le [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ} {a G_inf : ℝ}
    (ha_pos : 0 < a) (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (ha : ∀ l : Fin m, ∀ θ, a ≤ f l θ + c)
    (hgrad : ∀ l : Fin m, ∀ θ, ∀ i : Fin n, |gradient (f l) θ i| ≤ G_inf)
    (hξ_meas : ∀ j : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ j ω l))
    (hξ_nonneg : ∀ j : ℕ, ∀ ω : Ω, ∀ l : Fin m, 0 ≤ ξ j ω l)
    (hξ_norm : ∀ j : ℕ, ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ l : Fin m, ξ j ω l = 1)
    {i : Fin n} (hr₀_int : Integrable (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i) μ)
    {k : ℕ} (hk : 0 < k) :
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ j ω i *
          (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ ≤
      ((∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ∂μ) * (2 * a + η * G_inf ^ 2) /
        (4 * a * η)) / k := by
  let α : ℝ := 4 * a * η / (2 * a + η * G_inf ^ 2)
  have hα_pos : 0 < α := by positivity
  have hint_j : ∀ j : ℕ, Integrable (fun ω ↦
      stochAEGDSampledEnergy f c η θ₀ ξ j ω i * (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2) μ :=
    fun j ↦ stochAEGDSampled_energy_mul_dir_sq_integrable c hη θ₀ ha_pos hf ha hgrad hξ_meas
      hξ_nonneg hξ_norm hr₀_int j j
  have htel : ∀ ω : Ω,
      α * ∑ j ∈ Finset.range k,
        stochAEGDSampledEnergy f c η θ₀ ξ j ω i * (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ≤
        stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i := fun ω ↦ by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ Finset.range k, α * (stochAEGDSampledEnergy f c η θ₀ ξ j ω i *
          (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2)
          ≤ ∑ j ∈ Finset.range k, (stochAEGDSampledEnergy f c η θ₀ ξ j ω i -
              stochAEGDSampledEnergy f c η θ₀ ξ (j + 1) ω i) :=
            Finset.sum_le_sum fun j _ ↦
              stochAEGDSampled_energy_diff_ge c hη θ₀ ha_pos hf ha hgrad hξ_nonneg hξ_norm j ω i
      _ = stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i - stochAEGDSampledEnergy f c η θ₀ ξ k ω i :=
            Finset.sum_range_sub' (fun j ↦ stochAEGDSampledEnergy f c η θ₀ ξ j ω i) k
      _ ≤ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i := by
            have hk_nonneg : 0 ≤ stochAEGDSampledEnergy f c η θ₀ ξ k ω i := by
              rw [stochAEGDSampledEnergy_eq_pathEnergy]
              exact stochAEGDPath_energy_nonneg hη.le _ (fun _ _ ↦ Real.sqrt_nonneg _) _ _ _ _
            linarith
  have hint_ineq := integral_mono ((integrable_finsetSum _ fun j _ ↦ hint_j j).const_mul α)
    hr₀_int htel
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_j j] at hint_ineq
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv : ∑ j ∈ Finset.range k, ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ j ω i *
      (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ ≤
      (∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ∂μ) / α :=
    (le_div_iff₀ hα_pos).mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hk_pos.le)).trans_eq ?_
  dsimp [α]; field_simp [hk_pos.ne', ha_pos.ne', hη.ne',
    show (2 * a + η * G_inf ^ 2) ≠ 0 by positivity]

/-- Final-energy-weighted expectation rate:
`k⁻¹ ∑_{j < k} 𝔼[r_{k,i} v_{j,i}^2] ≤ C_i / k`, where
`C_i = 𝔼[r_{0,i}] * (2 a + η G_inf^2) / (4 a η)`. -/
theorem stochAEGDSampled_final_energy_weighted_dir_sq_avg_le [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ} (hη : 0 < η)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ} {a G_inf : ℝ}
    (ha_pos : 0 < a) (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (ha : ∀ l : Fin m, ∀ θ, a ≤ f l θ + c)
    (hgrad : ∀ l : Fin m, ∀ θ, ∀ i : Fin n, |gradient (f l) θ i| ≤ G_inf)
    (hξ_meas : ∀ j : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ j ω l))
    (hξ_nonneg : ∀ j : ℕ, ∀ ω : Ω, ∀ l : Fin m, 0 ≤ ξ j ω l)
    (hξ_norm : ∀ j : ℕ, ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ l : Fin m, ξ j ω l = 1)
    {i : Fin n} (hr₀_int : Integrable (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i) μ)
    {k : ℕ} (hk : 0 < k) :
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i *
          (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ ≤
      ((∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ∂μ) * (2 * a + η * G_inf ^ 2) /
        (4 * a * η)) / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmono : ∑ j ∈ Finset.range k,
      ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i *
        (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ ≤
      ∑ j ∈ Finset.range k,
        ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ j ω i *
          (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ := by
    refine Finset.sum_le_sum fun j hj ↦ integral_mono
      (stochAEGDSampled_energy_mul_dir_sq_integrable c hη θ₀ ha_pos hf ha hgrad
        hξ_meas hξ_nonneg hξ_norm hr₀_int k j)
      (stochAEGDSampled_energy_mul_dir_sq_integrable c hη θ₀ ha_pos hf ha hgrad
        hξ_meas hξ_nonneg hξ_norm hr₀_int j j) fun ω ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp_rw [stochAEGDSampledEnergy_eq_pathEnergy]
    exact stochAEGDPath_energy_antitone hη.le _ (fun _ _ ↦ Real.sqrt_nonneg _) _ ω i
      (Finset.mem_range.mp hj).le
  exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hk_pos.le)).trans
    (stochAEGDSampled_energy_weighted_dir_sq_avg_le c hη θ₀ ha_pos hf ha hgrad hξ_meas
      hξ_nonneg hξ_norm hr₀_int hk)

/-- Unweighted expectation rate under an almost-sure positive energy lower bound `r_low ≤ r_{k,i}`:
`k⁻¹ ∑_{j < k} 𝔼[v_{j,i}^2] ≤ C_i / (k * r_low)`. -/
theorem stochAEGDSampled_mean_dir_sq_avg_le_of_ae_lower [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) {η : ℝ}
    (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Fin m → ℝ} {a G_inf r_low : ℝ}
    (ha_pos : 0 < a) (hr_low : 0 < r_low)
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (ha : ∀ l : Fin m, ∀ θ, a ≤ f l θ + c)
    (hgrad : ∀ l : Fin m, ∀ θ, ∀ i : Fin n, |gradient (f l) θ i| ≤ G_inf)
    (hξ_meas : ∀ j : ℕ, ∀ l : Fin m, Measurable (fun ω ↦ ξ j ω l))
    (hξ_nonneg : ∀ j : ℕ, ∀ ω : Ω, ∀ l : Fin m, 0 ≤ ξ j ω l)
    (hξ_norm : ∀ j : ℕ, ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ l : Fin m, ξ j ω l = 1)
    {i : Fin n} (hr₀_int : Integrable (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i) μ)
    {k : ℕ} (hk : 0 < k)
    (hae_low : ∀ᵐ ω ∂μ, r_low ≤ stochAEGDSampledEnergy f c η θ₀ ξ k ω i) :
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        ∫ ω, (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ ≤
      ((∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ∂μ) * (2 * a + η * G_inf ^ 2) /
        (4 * a * η)) / ((k : ℝ) * r_low) := by
  have hint_v : ∀ j ∈ Finset.range k,
      Integrable (fun ω ↦ (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2) μ := fun j _ ↦ by
    have hm := ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
      (stochAEGDSampled_measurable c η θ₀ hf hξ_meas j).2.2).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable (G_inf ^ 2 / (4 * a))
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact stochAEGDSampled_dir_sq_le c η θ₀ ha_pos hf ha hgrad hξ_nonneg hξ_norm j ω i
  have hstep : ∀ j ∈ Finset.range k,
      r_low * ∫ ω, (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ ≤
        ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i *
          (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ := fun j hj ↦ by
    rw [← integral_const_mul]
    refine integral_mono_ae ((hint_v j hj).const_mul r_low)
      (stochAEGDSampled_energy_mul_dir_sq_integrable c hη θ₀ ha_pos hf ha hgrad
        hξ_meas hξ_nonneg hξ_norm hr₀_int k j) ?_
    filter_upwards [hae_low] with ω hω
    exact mul_le_mul_of_nonneg_right hω (sq_nonneg _)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum : r_low * ∑ j ∈ Finset.range k,
      ∫ ω, (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ ≤
      ∑ j ∈ Finset.range k,
        ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i *
          (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
  have hmul : r_low * ((k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
      ∫ ω, (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ) ≤
      ((∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ∂μ) * (2 * a + η * G_inf ^ 2) /
        (4 * a * η)) / k := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_pos.le)).trans
      (stochAEGDSampled_final_energy_weighted_dir_sq_avg_le c hη θ₀ ha_pos hf ha
        hgrad hξ_meas hξ_nonneg hξ_norm hr₀_int hk)
  rw [← div_div]
  exact (le_div_iff₀ hr_low).mpr (by linarith [mul_comm r_low ((k : ℝ)⁻¹ *
    ∑ j ∈ Finset.range k, ∫ ω, (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ)])

/-- Full-batch (`m`-minibatch, `ξ ≡ 1`) specialization recovering the exact unweighted bound
`k⁻¹ ∑_{j < k} 𝔼[v_{j,i}^2] ≤ C_i / (k * 𝔼[r_{k,i}])`. -/
theorem stochAEGDSampled_fullBatch_dir_sq_avg_le [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    {η : ℝ} (hη : 0 < η) (θ₀ : EuclideanSpace ℝ (Fin n)) {a G_inf : ℝ} (ha_pos : 0 < a)
    (hf : ∀ l : Fin m, Differentiable ℝ (f l))
    (ha : ∀ l : Fin m, ∀ θ, a ≤ f l θ + c)
    (hgrad : ∀ l : Fin m, ∀ θ, ∀ i : Fin n, |gradient (f l) θ i| ≤ G_inf)
    {k : ℕ} (hk : 0 < k) (i : Fin n) :
    let ξ : ℕ → Ω → Fin m → ℝ := fun _ _ _ ↦ 1
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
        ∫ ω, (stochAEGDSampledDir f c η θ₀ ξ j ω i) ^ 2 ∂μ ≤
      ((∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i ∂μ) * (2 * a + η * G_inf ^ 2) /
        (4 * a * η)) / ((k : ℝ) * ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ∂μ) := by
  dsimp only
  let ξ : ℕ → Ω → Fin m → ℝ := fun _ _ _ ↦ 1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hξ_norm : ∀ j : ℕ, ∀ ω : Ω, (m : ℝ)⁻¹ * ∑ l : Fin m, ξ j ω l = 1 := fun _ _ ↦ by
    simp [ξ, hm_ne]
  have hconst_state : ∀ j : ℕ, ∀ ω₁ ω₂ : Ω,
      stochAEGDSampledState f c η θ₀ ξ j ω₁ = stochAEGDSampledState f c η θ₀ ξ j ω₂ := by
    intro j ω₁ ω₂
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [stochAEGDSampledState_succ, stochAEGDSampledState_succ, ih]
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
    have h1 : μ Set.univ = 1 := measure_univ
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  have hconst_r : ∀ j : ℕ, ∀ ω : Ω,
      stochAEGDSampledEnergy f c η θ₀ ξ j ω i = stochAEGDSampledEnergy f c η θ₀ ξ j ω₀ i :=
    fun j ω ↦ congrArg (fun p ↦ p.2 i) (hconst_state j ω ω₀)
  have hint_val :
      ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ∂μ =
        stochAEGDSampledEnergy f c η θ₀ ξ k ω₀ i := by
    simp_rw [hconst_r k]; simp
  have hrk_pos : 0 < ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ k ω i ∂μ := by
    rw [hint_val]
    exact stochAEGDSampled_energy_pos c hη.le θ₀ ha_pos ha (fun _ _ _ ↦ zero_le_one) hξ_norm k ω₀ i
  have hr₀_int : Integrable (fun ω ↦ stochAEGDSampledEnergy f c η θ₀ ξ 0 ω i) μ := by
    simp_rw [hconst_r 0]; exact integrable_const _
  have hae_low : ∀ᵐ ω ∂μ,
      (∫ ω', stochAEGDSampledEnergy f c η θ₀ ξ k ω' i ∂μ) ≤
        stochAEGDSampledEnergy f c η θ₀ ξ k ω i := by
    filter_upwards with ω; rw [hint_val, hconst_r k ω]
  exact stochAEGDSampled_mean_dir_sq_avg_le_of_ae_lower c hη θ₀ ha_pos hrk_pos hf ha hgrad
    (fun _ _ ↦ measurable_const) (fun _ _ _ ↦ zero_le_one) hξ_norm hr₀_int hk hae_low

/-- Genuinely stochastic, non-constant, non-stationary `1`-minibatch witness showing that expected
energy `𝔼[r_{k,i}]` in stochastic AEGD strictly decreases on step `0` (`𝔼[r_1] < 𝔼[r_0]`) with
non-constant random `r_1`, then plateaus (`𝔼[r_2] = 𝔼[r_1]`) after hitting the minimizer `0` on
step `1`: `f_0(x) = \frac{1}{2} x^2` and `f_1(x) = \frac{7}{8} x^2 + \frac{3}{16} x^4` under
uniform `1`-minibatch sampling on `Fin 2` with `c = 1 / 2`, `η = 2`, and `θ₀ = (1)`. -/
theorem stochAEGD_thm42_non_strict_energy_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (c η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 1))
      (B_rv : ℕ → Ω → Finset (Fin 2)),
      0 < η ∧ (∀ l : Fin 2, Differentiable ℝ (f l)) ∧
      (∀ l : Fin 2, ∀ θ, 1 / 2 ≤ f l θ + c) ∧
      gradient (finiteSumObj f) θ₀ ≠ 0 ∧
      (∀ k : ℕ, ∀ B ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
        MeasurableSet (B_rv k ⁻¹' {B}) ∧
          (μ (B_rv k ⁻¹' {B})).toReal = (Nat.choose 2 1 : ℝ)⁻¹) ∧
      let ξ : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ minibatchWeight 1 (B_rv k ω)
      (∃ ω₁ ω₂ : Ω,
        stochAEGDSampledEnergy f c η θ₀ ξ 1 ω₁ 0 ≠
          stochAEGDSampledEnergy f c η θ₀ ξ 1 ω₂ 0) ∧
      ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 1 ω 0 ∂μ <
        ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 0 ω 0 ∂μ ∧
      ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 2 ω 0 ∂μ =
        ∫ ω, stochAEGDSampledEnergy f c η θ₀ ξ 1 ω 0 ∂μ := by
  let Ω := Fin 2
  let instM : MeasurableSpace Ω := ⊤
  let instS : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let p : PMF Ω := PMF.ofFintype (fun _ : Ω ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [ENNReal.mul_inv_cancel])
  let μ : Measure Ω := @PMF.toMeasure Ω instM p
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ
    | 0, θ => (1 / 2) * θ 0 ^ 2
    | 1, θ => (7 / 8) * θ 0 ^ 2 + (3 / 16) * θ 0 ^ 4
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
  let B_rv : ℕ → Ω → Finset (Fin 2) := fun _ ω ↦ {ω}
  have hd0 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (1 / 2) * x ^ 2) t t := fun t ↦ by
    simpa [mul_comm] using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
  have hd1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (7 / 8) * x ^ 2 + (3 / 16) * x ^ 4)
      ((7 / 4) * t + (3 / 4) * t ^ 3) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul (7 / 8 : ℝ)).fun_add
      ((hasDerivAt_pow 4 t).const_mul (3 / 16 : ℝ)) using 1
    norm_num; ring
  have hgrad0 : ∀ θ : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (f 0) (WithLp.toLp 2 fun _ : Fin 1 ↦ θ 0) θ :=
    fun θ ↦ hasGradientAt_fin1_comp θ (hd0 (θ 0))
  have hgrad1 : ∀ θ : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (f 1)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ (7 / 4) * θ 0 + (3 / 4) * θ 0 ^ 3) θ :=
    fun θ ↦ hasGradientAt_fin1_comp θ (hd1 (θ 0))
  have hf_diff : ∀ l : Fin 2, Differentiable ℝ (f l) := fun l θ ↦ by
    fin_cases l
    · exact (hgrad0 θ).differentiableAt
    · exact (hgrad1 θ).differentiableAt
  let ξ : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ minibatchWeight 1 (B_rv k ω)
  have hsamp : ∀ k : ℕ, ∀ ω : Ω, ∀ θ : EuclideanSpace ℝ (Fin 1),
      sampledObj f (ξ k ω) θ = f ω θ := fun k ω θ ↦ by
    rw [sampledObj_minibatchWeight f (Finset.card_singleton ω) le_rfl θ, Finset.sum_singleton,
      Nat.cast_one, inv_one, one_mul]
  have hsamp_grad : ∀ k : ℕ, ∀ ω : Ω, ∀ θ : EuclideanSpace ℝ (Fin 1),
      gradient (sampledObj f (ξ k ω)) θ = gradient (f ω) θ := fun k ω θ ↦ by
    congr 1; ext x; exact hsamp k ω x
  have hθ₀_val : θ₀ 0 = 1 := rfl
  have hr0_0 : stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 0 0 0 = 1 := by
    rw [stochAEGDSampledEnergy_zero, hsamp 0 0 θ₀]
    have hval : f 0 θ₀ + 1 / 2 = 1 ^ 2 := by dsimp [f]; rw [hθ₀_val]; norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  have hr0_1 : stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 0 1 0 = 5 / 4 := by
    rw [stochAEGDSampledEnergy_zero, hsamp 0 1 θ₀]
    have hval : f 1 θ₀ + 1 / 2 = (5 / 4 : ℝ) ^ 2 := by dsimp [f]; rw [hθ₀_val]; norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  have hv0_0 : stochAEGDSampledDir f (1 / 2) 2 θ₀ ξ 0 0 0 = 1 / 2 := by
    rw [stochAEGDSampledDir_def, stochAEGDSampledIter_zero, stochAEGDDirection_def, hsamp 0 0 θ₀,
      hsamp_grad 0 0 θ₀, (hgrad0 θ₀).gradient]
    have hval : f 0 θ₀ + 1 / 2 = 1 ^ 2 := by dsimp [f]; rw [hθ₀_val]; norm_num
    rw [hval, Real.sqrt_sq (by norm_num), PiLp.smul_apply, PiLp.toLp_apply, hθ₀_val]; norm_num
  have hv0_1 : stochAEGDSampledDir f (1 / 2) 2 θ₀ ξ 0 1 0 = 1 := by
    rw [stochAEGDSampledDir_def, stochAEGDSampledIter_zero, stochAEGDDirection_def, hsamp 0 1 θ₀,
      hsamp_grad 0 1 θ₀, (hgrad1 θ₀).gradient]
    have hval : f 1 θ₀ + 1 / 2 = (5 / 4 : ℝ) ^ 2 := by dsimp [f]; rw [hθ₀_val]; norm_num
    rw [hval, Real.sqrt_sq (by norm_num), PiLp.smul_apply, PiLp.toLp_apply, hθ₀_val]; norm_num
  have hr1_0 : stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 1 0 0 = 1 / 2 := by
    rw [stochAEGDSampledEnergy_succ, hr0_0, hv0_0]; norm_num
  have hr1_1 : stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 1 1 0 = 1 / 4 := by
    rw [stochAEGDSampledEnergy_succ, hr0_1, hv0_1]; norm_num
  have hθ1 : ∀ ω : Ω, stochAEGDSampledIter f (1 / 2) 2 θ₀ ξ 1 ω = 0 := fun ω ↦ by
    ext i; fin_cases i
    change stochAEGDSampledIter f (1 / 2) 2 θ₀ ξ 1 ω 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0
    rw [stochAEGDSampledIter_succ, stochAEGDSampledIter_zero, hθ₀_val, PiLp.zero_apply]
    fin_cases ω
    · change 1 - 2 * 2 * stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 1 0 0 *
        stochAEGDSampledDir f (1 / 2) 2 θ₀ ξ 0 0 0 = 0
      rw [hr1_0, hv0_0]; norm_num
    · change 1 - 2 * 2 * stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 1 1 0 *
        stochAEGDSampledDir f (1 / 2) 2 θ₀ ξ 0 1 0 = 0
      rw [hr1_1, hv0_1]; norm_num
  have hv1 : ∀ ω : Ω, stochAEGDSampledDir f (1 / 2) 2 θ₀ ξ 1 ω 0 = 0 := fun ω ↦ by
    rw [stochAEGDSampledDir_def, hθ1 ω, stochAEGDDirection_def, hsamp_grad 1 ω 0]
    fin_cases ω
    · rw [(hgrad0 0).gradient]; simp
    · rw [(hgrad1 0).gradient]; simp
  have hr2 : ∀ ω : Ω, stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 2 ω 0 =
      stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 1 ω 0 := fun ω ↦ by
    rw [stochAEGDSampledEnergy_succ, hv1 ω]; ring
  have hint_eval : ∀ g : Ω → ℝ, ∫ ω, g ω ∂μ = (1 / 2) * (g 0 + g 1) := fun g ↦ by
    dsimp only [μ]
    rw [@PMF.integral_eq_sum _ instM instS, Fin.sum_univ_two]
    simp [p, PMF.ofFintype_apply, ENNReal.toReal_inv]; ring
  refine ⟨Ω, instM, μ, @PMF.toMeasure.isProbabilityMeasure Ω instM p, f, 1 / 2, 2, θ₀, B_rv,
    by norm_num, hf_diff, ?_, ?_, ?_, ⟨0, 1, by rw [hr1_0, hr1_1]; norm_num⟩, ?_, ?_⟩
  · intro l θ; fin_cases l
    · dsimp [f]; linarith [sq_nonneg (θ 0)]
    · dsimp [f]; linarith [sq_nonneg (θ 0), show 0 ≤ θ 0 ^ 4 by positivity]
  · intro hgrad_zero
    have hfg : gradient (finiteSumObj f) θ₀ =
        (2 : ℝ)⁻¹ • (gradient (f 0) θ₀ + gradient (f 1) θ₀) := by
      rw [finiteSumObj_gradient (fun l ↦ (hf_diff l).differentiableAt), Fin.sum_univ_two,
        Nat.cast_two]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hgrad_zero
    rw [hfg, (hgrad0 θ₀).gradient, (hgrad1 θ₀).gradient, PiLp.smul_apply, PiLp.add_apply,
      PiLp.toLp_apply, PiLp.toLp_apply, PiLp.zero_apply] at h0
    change (2 : ℝ)⁻¹ * (θ₀ 0 + (7 / 4 * θ₀ 0 + 3 / 4 * θ₀ 0 ^ 3)) = 0 at h0
    rw [hθ₀_val] at h0
    norm_num at h0
  · intro k B hB; refine ⟨trivial, ?_⟩
    rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hB).2 with ⟨b₀, rfl⟩
    have hpre : B_rv k ⁻¹' {({b₀} : Finset (Fin 2))} = ({b₀} : Set Ω) := by ext ω; simp [B_rv]
    rw [hpre]
    simp [μ, @PMF.toMeasure_apply_fintype Ω instM p, p, PMF.ofFintype_apply, ENNReal.toReal_inv]
  · rw [hint_eval (fun ω ↦ stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 1 ω 0),
      hint_eval (fun ω ↦ stochAEGDSampledEnergy f (1 / 2) 2 θ₀ ξ 0 ω 0),
      hr1_0, hr1_1, hr0_0, hr0_1]
    norm_num
  · exact integral_congr_ae (ae_of_all μ hr2)

end RepairedRates

end DirectionConvergence

end Papers.arxiv_2010_05109
