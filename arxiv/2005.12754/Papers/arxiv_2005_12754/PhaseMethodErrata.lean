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

public import Papers.arxiv_2005_12754.SchwartzCutoffAndFourier
public import Papers.arxiv_2005_12754.QuadraticPhase
public import Papers.arxiv_2005_12754.StationaryPhase

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Morse.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Counterexamples for Section 2 Discrepancies and Matrix-Normalization Obstruction

This module formalizes genuine-carrier counterexamples in Section 2 of Nagano and Miyazaki
(`arXiv:2005.12754`) alongside the repairs in `QuadraticPhase` and `StationaryPhase` (the literal
`∀ N` quantifier-order counterexample `erratum_quadratic_phase_unif_N` for Proposition 2.5
is recorded in `PhaseMethodErrata1b`):

1. `erratum_quadratic_phase_unif_A`: establishes a structural obstruction showing why the source's
   remainder normalization `|det A|^{-(N + 1/2)}` cannot support a matrix-independent constant `C`
   (`n = 2`, `N = 1`, `A(c) = c • 1`, `a(x) = exp(-‖x‖²/2)`), motivating the sharp
   `‖A⁻¹‖^N / |det A|^{1/2}` factor in `prop_quadratic_phase_sharp` (`main.tex:301–305` itself
   quantifies `A` and `a` before `∃ C > 0`, failing literally on `∀ N ∈ ℕ` in
   `erratum_quadratic_phase_unif_N`).
2. `erratum_lax_nonstationary`: refutes Lax's non-stationary phase decay lemma (Lemma 2.7)
   when `a ∈ 𝓢(ℝⁿ, ℂ)` is not compactly supported (`n = 1`, `N = 1`), using a
   Schwartz series of translated bumps and a `C^∞` phase `φ` with `‖∇ φ x‖ ≥ 1 / 2` everywhere
   whose second derivative oscillates at super-exponential frequencies `ω_k = 2^{4^{k+2}}`.
3. `erratum_stationary_phase` and `erratum_stationary_phase_palais`: refute the stationary phase
   theorem (Theorem 2.8, both in literal chart form and normalized Palais-Morse chart form) when
   `a ∈ 𝓢(ℝⁿ, ℂ)` is not compactly supported (`n = 1`, `x̄ = 0`, `a 0 = 1 ≠ 0`), using a smooth
   phase with unique nondegenerate critical point `0` on `ℝ` agreeing with the non-stationary phase
   counterexample on `[2, ∞)`.

## Main declarations

* `Papers.arxiv_2005_12754.erratum_quadratic_phase_unif_A`
* `Papers.arxiv_2005_12754.erratum_lax_nonstationary`
* `Papers.arxiv_2005_12754.erratum_stationary_phase`
* `Papers.arxiv_2005_12754.erratum_stationary_phase_palais`

## Source correspondence

* Section 2, Proposition 2.5 (matrix-normalization obstruction):
  `erratum_quadratic_phase_unif_A` (see `PhaseMethodErrata1b` for the literal `∀ N` quantifier
  refutation `erratum_quadratic_phase_unif_N`).
* Section 2, Lemma 2.7: `erratum_lax_nonstationary`.
* Section 2, Theorem 2.8: `erratum_stationary_phase`, `erratum_stationary_phase_palais`.
-/

public section

open scoped ContDiff FourierTransform Gradient Laplacian LineDeriv Real RealInnerProductSpace
  SchwartzMap Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2005_12754

/-! ### Structural matrix-normalization obstruction for Proposition 2.5 -/
section Erratum1a
private noncomputable def stdGaussSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.gaussian (b := (1 / 2 : ℂ)) (by norm_num)
private lemma stdGaussSchwartz_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    stdGaussSchwartz n x = Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  simp [stdGaussSchwartz, SchwartzMap.gaussian_apply]
private lemma integral_quad_stdGauss_finTwo (c : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (Complex.I * (1 / 2 : ℂ) *
          (⟪Matrix.toEuclideanLin (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x, x⟫ : ℂ)) *
          stdGaussSchwartz 2 x) = (2 * Real.pi : ℂ) / (1 - Complex.I * (c : ℂ)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
  let b : ℂ := (1 / 2 : ℂ) - Complex.I * ((c / 2 : ℝ) : ℂ)
  have hb_re : 0 < b.re := by simp [b]
  have hprod : (fun v : Fin 2 → ℝ ↦ Complex.exp (Complex.I * (1 / 2 : ℂ) *
      (⟪Matrix.toEuclideanLin (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (WithLp.toLp 2 v), WithLp.toLp 2 v⟫ : ℂ)) * stdGaussSchwartz 2 (WithLp.toLp 2 v)) =
      fun v : Fin 2 → ℝ ↦ ∏ i : Fin 2, Complex.exp (-b * (v i : ℂ) ^ 2) := by
    ext v; rw [Fin.prod_univ_two, ← Complex.exp_add]
    simp only [stdGaussSchwartz_apply, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [show ⟪Matrix.toEuclideanLin (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (WithLp.toLp 2 v), WithLp.toLp 2 v⟫ = c * (v 0 ^ 2 + v 1 ^ 2) by
        simp [Matrix.toEuclideanLin, PiLp.inner_apply, Fin.sum_univ_two]; ring, ← Complex.exp_add]
    congr 1; push_cast [b]; ring
  rw [hprod, integral_fintype_prod_volume_eq_prod
    (f := fun (_ : Fin 2) (t : ℝ) ↦ Complex.exp (-b * (t : ℂ) ^ 2))]
  have h1d : (∫ t : ℝ, Complex.exp (-b * (t : ℂ) ^ 2)) = (Real.pi / b) ^ (1 / 2 : ℂ) := by
    simpa using integral_gaussian_complex hb_re
  simp_rw [h1d, Fin.prod_univ_two]
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [b] at this
  rw [← Complex.cpow_add _ _ (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hb_ne)]
  norm_num; rw [← (show 2 * b = 1 - Complex.I * (c : ℂ) by push_cast [b]; ring)]
  field_simp [hb_ne]

/-- Structural obstruction to matrix-uniformity for the `|det A|^{-(N + 1/2)}` normalization in
Proposition 2.5: even at fixed `n = 2`, `N = 1`, `a(x) = exp(-‖x‖²/2)`, no constant `C`
independent of the symmetric nonsingular matrix `A` holds with denominator `|det A|^{N + 1/2}`
(motivating `prop_quadratic_phase_sharp` with `‖A⁻¹‖^N / |det A|^{1/2}`, whereas `main.tex`
quantifies `A` and `a` before `∃ C > 0` and fails literally on `∀ N` in
`erratum_quadratic_phase_unif_N`). -/
theorem erratum_quadratic_phase_unif_A :
    ¬ (∀ (n : ℕ) (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (N : ℕ),
      1 ≤ n → 1 ≤ N →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        A.IsSymm → A.det ≠ 0 → ∀ lam : ℝ, 1 ≤ lam →
        ‖(∫ x : EuclideanSpace ℝ (Fin n),
            Complex.exp (Complex.I * (1 / 2 : ℂ) * (lam : ℂ) *
              (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) * a x) -
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
              ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
              ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2))‖ ≤
          (2 * Real.pi) ^ ((n : ℝ) / 2) * (C / |A.det| ^ ((N : ℝ) + 1 / 2 : ℝ)) *
            (Nat.factorial N : ℝ)⁻¹ *
            (∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α a x‖) *
            lam ^ (-(N : ℝ) - (n : ℝ) / 2)) := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 2 (stdGaussSchwartz 2) 1 (by norm_num) le_rfl
  let S : ℝ := ∑ α ∈ multiIndexLe 2 (2 * (1 + 2)), ∫ x, ‖partialDeriv α (stdGaussSchwartz 2) x‖
  let c : ℝ := max 1 (2 * C * S + 1)
  have hc_pos : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let A : Matrix (Fin 2) (Fin 2) ℝ := c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hAsymm : A.IsSymm := by ext i j; simp [A, Matrix.one_apply, eq_comm]
  have hdet_eq : A.det = c ^ 2 := by simp [A]
  have hsig : Matrix.signature A = 2 := by
    rw [Matrix.signature_smul_of_pos hc_pos, ← Matrix.diagonal_one, Matrix.signature_diagonal]
    simp
  have hinst := hbound A hAsymm (by rw [hdet_eq]; positivity) 1 le_rfl
  simp only [Complex.ofReal_one, mul_one, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, Function.iterate_zero, id_eq,
    Nat.cast_zero, neg_zero, zero_sub, Real.one_rpow, Nat.cast_ofNat] at hinst
  have hpow_half : |c ^ 2| ^ (1 / 2 : ℝ) = c := by
    rw [abs_of_pos (sq_pos_of_pos hc_pos), ← Real.rpow_natCast c 2, ← Real.rpow_mul hc_pos.le]
    norm_num
  have hpre : (((2 * Real.pi) ^ ((2 : ℝ) / 2) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (Real.pi / 4 * ((2 : ℤ) : ℂ))) /
        ((|c ^ 2| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) = (2 * Real.pi : ℂ) * Complex.I / (c : ℂ) := by
    have hexp : Complex.exp (Complex.I * (Real.pi / 4 * ((2 : ℤ) : ℂ))) = Complex.I := by
      rw [show Complex.I * (Real.pi / 4 * ((2 : ℤ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; simp
    rw [show (2 * Real.pi) ^ ((2 : ℝ) / 2) = 2 * Real.pi by norm_num, hpow_half, hexp]
    push_cast; ring
  rw [integral_quad_stdGauss_finTwo c, hdet_eq, hsig, hpre,
    show stdGaussSchwartz 2 0 = 1 by simp [stdGaussSchwartz_apply], Complex.one_cpow] at hinst
  have h1c : 1 - Complex.I * (c : ℂ) ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.re h0
  have hrem_eq : (2 * Real.pi : ℂ) / (1 - Complex.I * (c : ℂ)) -
      (2 * Real.pi : ℂ) * Complex.I / (c : ℂ) * (1 * 1 * 1) =
      (-2 * Real.pi * Complex.I : ℂ) / ((c : ℂ) * (1 - Complex.I * (c : ℂ))) := by
    field_simp [Complex.ofReal_ne_zero.mpr hc_pos.ne', h1c]; ring_nf; simp [Complex.I_sq]
  rw [hrem_eq] at hinst
  have hnorm_rem : Real.pi / c ^ 2 ≤
      ‖(-2 * Real.pi * Complex.I : ℂ) / ((c : ℂ) * (1 - Complex.I * (c : ℂ)))‖ := by
    rw [norm_div, show ‖(-2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi by
      simp [abs_of_pos Real.pi_pos], norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have h1c_le : ‖1 - Complex.I * (c : ℂ)‖ ≤ 2 * c := (norm_sub_le _ _).trans (by
      simp [abs_of_pos hc_pos]; linarith [le_max_left 1 (2 * C * S + 1)])
    rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) (mul_pos hc_pos (norm_pos_iff.mpr h1c))]
    exact (by gcongr : Real.pi * (c * ‖1 - Complex.I * (c : ℂ)‖) ≤
      Real.pi * (c * (2 * c))).trans_eq (by ring)
  have hpow3 : |c ^ 2| ^ ((1 : ℝ) + 1 / 2 : ℝ) = c ^ 3 := by
    rw [show (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul (abs_nonneg _),
      hpow_half, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show (2 * Real.pi) ^ ((2 : ℝ) / 2) = 2 * Real.pi by norm_num, hpow3] at hinst
  have hle : Real.pi / c ^ 2 ≤ Real.pi * (2 * C * S) / c ^ 3 :=
    hnorm_rem.trans (hinst.trans_eq (by dsimp only [S]; ring))
  rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) (pow_pos hc_pos 3)] at hle
  have hcontra : c ^ 3 ≤ c ^ 2 * (2 * C * S) :=
    le_of_mul_le_mul_left (hle.trans_eq (by ring)) Real.pi_pos
  nlinarith [sq_pos_of_pos hc_pos, le_max_right (1 : ℝ) (2 * C * S + 1)]
end Erratum1a

/-! ### Non-compact-support failure of Lemma 2.7 and Theorem 2.8 -/
section Erratum2
private noncomputable def erratumFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change |x 0| = ‖x‖; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private noncomputable def bumpAmp0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
private noncomputable def bumpPhase1 : ContDiffBump (0 : ℝ) :=
  ⟨Real.pi, 4, Real.pi_pos, Real.pi_lt_four⟩
private lemma bumpAmp0_smooth : ContDiff ℝ ∞ (bumpAmp0 : ℝ → ℝ) := bumpAmp0.contDiff
private lemma bumpPhase1_smooth : ContDiff ℝ ∞ (bumpPhase1 : ℝ → ℝ) := bumpPhase1.contDiff
private lemma bumpAmp0_zero_of_two_le {t : ℝ} (ht : 2 ≤ |t|) : bumpAmp0 t = 0 :=
  bumpAmp0.zero_of_le_dist (by simpa [bumpAmp0, dist_zero_right, Real.norm_eq_abs] using ht)
private lemma bumpPhase1_one_of_le_pi {t : ℝ} (ht : |t| ≤ Real.pi) : bumpPhase1 t = 1 :=
  bumpPhase1.one_of_mem_closedBall
    (by simpa [bumpPhase1, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht)
private lemma bumpPhase1_zero_of_four_le {t : ℝ} (ht : 4 ≤ |t|) : bumpPhase1 t = 0 :=
  bumpPhase1.zero_of_le_dist (by simpa [bumpPhase1, dist_zero_right, Real.norm_eq_abs] using ht)
private noncomputable def bumpAmp0Mass : ℝ := ∫ t : ℝ, bumpAmp0 t
private lemma bumpAmp0_integrable : Integrable (bumpAmp0 : ℝ → ℝ) :=
  bumpAmp0_smooth.continuous.integrable_of_hasCompactSupport bumpAmp0.hasCompactSupport
private lemma two_le_bumpAmp0Mass : 2 ≤ bumpAmp0Mass := by
  have h1 : (2 : ℝ) = ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have h2 : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) = ∫ t in (-1 : ℝ)..1, bumpAmp0 t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      exact (bumpAmp0.one_of_mem_closedBall
        (by rw [Real.closedBall_eq_Icc]; simpa [bumpAmp0] using ht)).symm
  have h3 : ∫ t in (-1 : ℝ)..1, bumpAmp0 t ≤ bumpAmp0Mass := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_le_integral bumpAmp0_integrable
      (Eventually.of_forall fun _ ↦ bumpAmp0.nonneg)
  linarith
private lemma bumpAmp0Mass_pos : 0 < bumpAmp0Mass := by linarith [two_le_bumpAmp0Mass]
private lemma intervalIntegral_bumpAmp0_pi :
    ∫ t in (-Real.pi)..Real.pi, (bumpAmp0 t : ℝ) = bumpAmp0Mass := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ bumpAmp0_zero_of_two_le ?_
  by_contra hlt; push Not at hlt; apply ht; rw [mem_Ioc]
  exact ⟨by linarith [(abs_lt.mp hlt).1, Real.pi_gt_three],
    by linarith [(abs_lt.mp hlt).2, Real.pi_gt_three]⟩
private noncomputable def derivBound0 : ℝ :=
  max 1 (sSup ((fun t : ℝ ↦ |deriv bumpAmp0 t|) '' Icc (-3 : ℝ) 3))
private lemma derivBound0_ge_one : 1 ≤ derivBound0 := le_max_left _ _
private lemma abs_deriv_bumpAmp0_le (t : ℝ) : |deriv bumpAmp0 t| ≤ derivBound0 := by
  by_cases ht : |t| ≤ 3
  · exact (le_csSup ((isCompact_Icc.image (continuous_abs.comp
      (bumpAmp0_smooth.continuous_deriv (by simp)))).bddAbove)
      (mem_image_of_mem _ (abs_le.mp ht))).trans (le_max_right _ _)
  · push Not at ht
    have hev : (bumpAmp0 : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show (2 : ℝ) < |t| by linarith)] with y hy using bumpAmp0_zero_of_two_le hy.le
    rw [hev.deriv_eq, deriv_zero, Pi.zero_apply, abs_zero]; linarith [derivBound0_ge_one]
private lemma abs_bumpAmp0_sub_le (x y : ℝ) :
    |bumpAmp0 x - bumpAmp0 y| ≤ derivBound0 * |x - y| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (s := univ) (fun z _ ↦ bumpAmp0_smooth.differentiable (by simp) z)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using abs_deriv_bumpAmp0_le z)
    convex_univ (mem_univ y) (mem_univ x)
private noncomputable def derivBound1 : ℝ :=
  max 1 (sSup ((fun t : ℝ ↦ |deriv bumpPhase1 t|) '' Icc (-5 : ℝ) 5))
private lemma derivBound1_pos : 0 < derivBound1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
private lemma abs_deriv_bumpPhase1_le (t : ℝ) : |deriv bumpPhase1 t| ≤ derivBound1 := by
  by_cases ht : |t| ≤ 5
  · exact (le_csSup ((isCompact_Icc.image (continuous_abs.comp
      (bumpPhase1_smooth.continuous_deriv (by simp)))).bddAbove)
      (mem_image_of_mem _ (abs_le.mp ht))).trans (le_max_right _ _)
  · push Not at ht
    have hev : (bumpPhase1 : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show (4 : ℝ) < |t| by linarith)] with y hy using bumpPhase1_zero_of_four_le hy.le
    rw [hev.deriv_eq, deriv_zero, Pi.zero_apply, abs_zero]; exact derivBound1_pos.le
private noncomputable def kappa2 : ℝ := min (1 / 4) (1 / (4 * derivBound1))
private lemma kappa2_pos : 0 < kappa2 :=
  lt_min (by norm_num) (one_div_pos.mpr (mul_pos (by norm_num) derivBound1_pos))
private lemma kappa2_le_quarter : kappa2 ≤ 1 / 4 := min_le_left _ _
private lemma kappa2_mul_derivBound1_le : kappa2 * derivBound1 ≤ 1 / 4 :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) derivBound1_pos.le).trans_eq
    (by field_simp [derivBound1_pos.ne'])
private def center2 (k : ℕ) : ℝ := 20 * ((k + 1 : ℕ) : ℝ)
private def freq2 (k : ℕ) : ℕ := 2 ^ (4 ^ (k + 2))
private noncomputable def weight2 (k : ℕ) : ℝ := ((2 : ℝ) ^ ((k + 1) ^ 2))⁻¹
private lemma freq2_ge_one (k : ℕ) : 1 ≤ freq2 k := Nat.one_le_pow _ _ (by norm_num)
private lemma freq2_pos_real (k : ℕ) : (0 : ℝ) < (freq2 k : ℝ) := by exact_mod_cast freq2_ge_one k
private lemma weight2_pos (k : ℕ) : 0 < weight2 k := by rw [weight2]; positivity
private lemma weight2_le_half_pow (k : ℕ) : weight2 k ≤ (1 / 2 : ℝ) ^ k := by
  rw [weight2, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
private lemma summable_weight2 : Summable weight2 :=
  Summable.of_nonneg_of_le (fun k ↦ (weight2_pos k).le) weight2_le_half_pow summable_geometric_two
/-! #### Locally finite high-frequency phase perturbation -/
private noncomputable def pertTerm (k : ℕ) (t : ℝ) : ℝ :=
  (kappa2 / (freq2 k : ℝ)) * bumpPhase1 (t - center2 k) *
    Real.sin ((freq2 k : ℝ) * (t - center2 k))
private lemma pertTerm_contDiff (k : ℕ) : ContDiff ℝ ∞ (pertTerm k) :=
  (contDiff_const.mul (bumpPhase1_smooth.comp (contDiff_id.sub contDiff_const))).mul
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
private lemma pertTerm_eq_zero_of_four_le {k : ℕ} {t : ℝ} (ht : 4 ≤ |t - center2 k|) :
    pertTerm k t = 0 := by simp [pertTerm, bumpPhase1_zero_of_four_le ht]
private lemma abs_deriv_pertTerm_le (k : ℕ) (t : ℝ) : |deriv (pertTerm k) t| ≤ 1 / 2 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ bumpPhase1 (y - center2 k))
      (deriv bumpPhase1 (t - center2 k)) t := by
    simpa [Function.comp_def] using
      (bumpPhase1_smooth.differentiable (by simp) (t - center2 k)).hasDerivAt.comp t
        ((hasDerivAt_id t).sub_const (center2 k))
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.sin ((freq2 k : ℝ) * (y - center2 k)))
      (Real.cos ((freq2 k : ℝ) * (t - center2 k)) * (freq2 k : ℝ)) t := by
    simpa [id] using (((hasDerivAt_id t).sub_const (center2 k)).const_mul (freq2 k : ℝ)).sin
  have hd : HasDerivAt (pertTerm k) ((kappa2 / (freq2 k : ℝ)) *
      (deriv bumpPhase1 (t - center2 k) * Real.sin ((freq2 k : ℝ) * (t - center2 k)) +
        bumpPhase1 (t - center2 k) *
          (Real.cos ((freq2 k : ℝ) * (t - center2 k)) * (freq2 k : ℝ)))) t :=
    ((h1.mul h2).const_mul (kappa2 / (freq2 k : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [pertTerm, mul_assoc])
  rw [hd.deriv, show (kappa2 / (freq2 k : ℝ)) *
      (deriv bumpPhase1 (t - center2 k) * Real.sin ((freq2 k : ℝ) * (t - center2 k)) +
        bumpPhase1 (t - center2 k) *
          (Real.cos ((freq2 k : ℝ) * (t - center2 k)) * (freq2 k : ℝ))) =
      (kappa2 / (freq2 k : ℝ)) * deriv bumpPhase1 (t - center2 k) *
          Real.sin ((freq2 k : ℝ) * (t - center2 k)) +
        kappa2 * bumpPhase1 (t - center2 k) * Real.cos ((freq2 k : ℝ) * (t - center2 k)) by
    field_simp [(freq2_pos_real k).ne']]
  have hκ0 := kappa2_pos.le
  have hf1 : (1 : ℝ) ≤ (freq2 k : ℝ) := by exact_mod_cast freq2_ge_one k
  have hterm1 : |(kappa2 / (freq2 k : ℝ)) * deriv bumpPhase1 (t - center2 k) *
      Real.sin ((freq2 k : ℝ) * (t - center2 k))| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hκ0 (freq2_pos_real k).le)]
    exact (mul_le_mul (mul_le_mul (div_le_self hκ0 hf1) (abs_deriv_bumpPhase1_le _)
      (abs_nonneg _) hκ0) (Real.abs_sin_le_one _) (abs_nonneg _)
      (mul_nonneg hκ0 derivBound1_pos.le)).trans (by linarith [kappa2_mul_derivBound1_le])
  have hterm2 : |kappa2 * bumpPhase1 (t - center2 k) *
      Real.cos ((freq2 k : ℝ) * (t - center2 k))| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hκ0, abs_of_nonneg bumpPhase1.nonneg]
    exact (mul_le_mul (mul_le_mul kappa2_le_quarter bumpPhase1.le_one bumpPhase1.nonneg
      (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact (abs_add_le _ _).trans (by linarith)
private noncomputable def laxPerturb1D (t : ℝ) : ℝ := ∑' k : ℕ, pertTerm k t
private lemma center2_sub_ge {j k : ℕ} (hjk : j ≠ k) : 20 ≤ |center2 j - center2 k| := by
  dsimp only [center2]; push_cast
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]; linarith
  · exact absurd rfl hjk
  · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonneg (by linarith)]; linarith
private lemma laxPerturb1D_contDiff : ContDiff ℝ ∞ laxPerturb1D := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  let K : ℕ := Nat.ceil (|x₀| + 6)
  refine TauCeti.contDiffAt_tsum_of_eventually_eq_zero (Finset.range K)
    (fun j _ ↦ (pertTerm_contDiff j).contDiffAt) ?_
  filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : x₀ ∈ Ioo (x₀ - 1) (x₀ + 1))]
    with y hy j hj
  have hK_ge : |x₀| + 6 ≤ (K : ℝ) := Nat.le_ceil _
  have hj_ge : (K : ℝ) ≤ (j : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hj))
  have hy_le : y ≤ |x₀| + 1 := by linarith [le_abs_self x₀, hy.2]
  have hcent : |x₀| + 6 ≤ center2 j := by dsimp only [center2]; push_cast; nlinarith
  refine pertTerm_eq_zero_of_four_le ?_; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
private lemma laxPerturb1D_eventuallyEq_zero_of_lt {x₀ : ℝ} (hx₀ : x₀ < 15) :
    laxPerturb1D =ᶠ[𝓝 x₀] 0 := by
  filter_upwards [isOpen_Iio.mem_nhds hx₀] with y hy
  have h0 (k : ℕ) : pertTerm k y = 0 := by
    have : 20 ≤ center2 k := by
      dsimp only [center2]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    refine pertTerm_eq_zero_of_four_le ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith [mem_Iio.mp hy])]; linarith [mem_Iio.mp hy]
  change ∑' k : ℕ, pertTerm k y = 0; simp only [h0, tsum_zero]
private lemma abs_deriv_laxPerturb1D_le (x₀ : ℝ) : |deriv laxPerturb1D x₀| ≤ 1 / 2 := by
  by_cases hex : ∃ k₀ : ℕ, |x₀ - center2 k₀| < 5
  · obtain ⟨k₀, hk₀⟩ := hex
    have hev : laxPerturb1D =ᶠ[𝓝 x₀] pertTerm k₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (⟨by linarith, by linarith⟩ : x₀ ∈ Ioo (x₀ - 1) (x₀ + 1))] with y hy
      change ∑' j : ℕ, pertTerm j y = pertTerm k₀ y
      refine tsum_eq_single k₀ fun j hj ↦ pertTerm_eq_zero_of_four_le ?_
      have hsep := center2_sub_ge hj
      have hyx : |y - x₀| < 1 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have htri : |center2 j - center2 k₀| ≤ |y - center2 j| + |y - x₀| + |x₀ - center2 k₀| :=
        calc |center2 j - center2 k₀|
            = |(center2 j - y) + (y - x₀) + (x₀ - center2 k₀)| := by ring_nf
          _ ≤ |y - center2 j| + |y - x₀| + |x₀ - center2 k₀| := by
              rw [abs_sub_comm y (center2 j)]
              exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    rw [hev.deriv_eq]; exact abs_deriv_pertTerm_le k₀ x₀
  · push Not at hex
    have hev : laxPerturb1D =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (⟨by linarith, by linarith⟩ : x₀ ∈ Ioo (x₀ - 1) (x₀ + 1))] with y hy
      have h0 (j : ℕ) : pertTerm j y = 0 := by
        have hj := hex j
        have hyx : |x₀ - y| < 1 := by
          rw [abs_sub_comm]; exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have htri : |x₀ - center2 j| ≤ |x₀ - y| + |y - center2 j| :=
          (by ring_nf : |x₀ - center2 j| = |(x₀ - y) + (y - center2 j)|).trans_le (abs_add_le _ _)
        exact pertTerm_eq_zero_of_four_le (by linarith)
      change ∑' j : ℕ, pertTerm j y = 0; simp only [h0, tsum_zero]
    rw [hev.deriv_eq, deriv_zero, Pi.zero_apply, abs_zero]; norm_num
private lemma laxPerturb1D_shift_eq {k : ℕ} {y : ℝ} (hy : |y| ≤ Real.pi) :
    laxPerturb1D (y + center2 k) = (kappa2 / (freq2 k : ℝ)) * Real.sin ((freq2 k : ℝ) * y) := by
  change ∑' j : ℕ, pertTerm j (y + center2 k) = _
  rw [tsum_eq_single k]; · simp [pertTerm, bumpPhase1_one_of_le_pi hy]
  intro j hj; refine pertTerm_eq_zero_of_four_le ?_
  have hsep := center2_sub_ge hj.symm
  have htri : |center2 k - center2 j| ≤ |y| + |(y + center2 k) - center2 j| :=
    calc |center2 k - center2 j| = |(-y) + ((y + center2 k) - center2 j)| := by ring_nf
      _ ≤ |y| + |(y + center2 k) - center2 j| := (abs_add_le _ _).trans_eq (by rw [abs_neg])
  linarith [Real.pi_lt_four]
private noncomputable def laxPhase1D (t : ℝ) : ℝ := t + laxPerturb1D t
private noncomputable def laxPhaseE1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  laxPhase1D (erratumFinOneEquiv x)
private lemma laxPhaseE1_contDiff : ContDiff ℝ ∞ laxPhaseE1 :=
  (contDiff_id.add laxPerturb1D_contDiff).comp erratumFinOneEquiv.contDiff
private lemma half_le_deriv_laxPhase1D (t : ℝ) : 1 / 2 ≤ deriv laxPhase1D t := by
  have hd : HasDerivAt laxPhase1D (1 + deriv laxPerturb1D t) t :=
    (hasDerivAt_id t).add (laxPerturb1D_contDiff.differentiable (by simp) t).hasDerivAt
  rw [hd.deriv]; linarith [(abs_le.mp (abs_deriv_laxPerturb1D_le t)).1]
private lemma norm_gradient_comp_finOneEquiv {φ₁ : ℝ → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁)
    (x : EuclideanSpace ℝ (Fin 1)) :
    |deriv φ₁ (erratumFinOneEquiv x)| ≤
      ‖∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ₁ (erratumFinOneEquiv z)) x‖ := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  have hd : HasFDerivAt (fun z : E₁ ↦ φ₁ (erratumFinOneEquiv z))
      ((fderiv ℝ φ₁ (erratumFinOneEquiv x)).comp erratumFinOneEquiv.toContinuousLinearMap) x :=
    (hφ₁.differentiable (by simp) _).hasFDerivAt.comp x
      erratumFinOneEquiv.toContinuousLinearMap.hasFDerivAt
  rw [gradient, (InnerProductSpace.toDual ℝ E₁).symm.norm_map, hd.fderiv]
  let u : E₁ := erratumFinOneEquiv.symm 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  calc |deriv φ₁ (erratumFinOneEquiv x)|
      = ‖((fderiv ℝ φ₁ (erratumFinOneEquiv x)).comp
          erratumFinOneEquiv.toContinuousLinearMap) u‖ := by
          rw [show ((fderiv ℝ φ₁ (erratumFinOneEquiv x)).comp
            erratumFinOneEquiv.toContinuousLinearMap) u = deriv φ₁ (erratumFinOneEquiv x) by
              simp [u, fderiv_eq_smul_deriv], Real.norm_eq_abs]
    _ ≤ ‖(fderiv ℝ φ₁ (erratumFinOneEquiv x)).comp
          erratumFinOneEquiv.toContinuousLinearMap‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
    _ = ‖(fderiv ℝ φ₁ (erratumFinOneEquiv x)).comp
          erratumFinOneEquiv.toContinuousLinearMap‖ := by rw [hu_norm, mul_one]
private lemma half_le_norm_gradient_laxPhaseE1 (x : EuclideanSpace ℝ (Fin 1)) :
    1 / 2 ≤ ‖∇ laxPhaseE1 x‖ :=
  (half_le_deriv_laxPhase1D _).trans ((le_abs_self _).trans
    (norm_gradient_comp_finOneEquiv (contDiff_id.add laxPerturb1D_contDiff) x))
/-! #### Schwartz series amplitude `laxAmpE1` -/
private lemma baseBump_hasCompactSupport :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (bumpAmp0 (erratumFinOneEquiv x) : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) fun x hx ↦ ?_
  rw [Function.mem_support, Complex.ofReal_ne_zero] at hx
  rw [Metric.mem_closedBall, dist_zero_right, ← erratumFinOneEquiv.norm_map, Real.norm_eq_abs]
  by_contra hgt; push Not at hgt; exact hx (bumpAmp0_zero_of_two_le hgt.le)
private noncomputable def baseBumpSchwartz : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  baseBump_hasCompactSupport.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bumpAmp0_smooth.comp erratumFinOneEquiv.contDiff))
private lemma baseBumpSchwartz_apply (x : EuclideanSpace ℝ (Fin 1)) :
    baseBumpSchwartz x = (bumpAmp0 (erratumFinOneEquiv x) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x
private noncomputable def centerVec (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  erratumFinOneEquiv.symm (center2 k)
private noncomputable def laxMode (k : ℕ) : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  baseBumpSchwartz.compSubConstCLM ℂ (centerVec k)
private lemma laxMode_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    laxMode k x = (bumpAmp0 (erratumFinOneEquiv x - center2 k) : ℂ) := by
  rw [laxMode, SchwartzMap.compSubConstCLM_apply, baseBumpSchwartz_apply, map_sub]
  simp [centerVec]
private lemma seminorm_laxMode_le (p n k : ℕ) :
    SchwartzMap.seminorm ℝ p n (laxMode k) ≤
      (22 * ((k + 1 : ℕ) : ℝ)) ^ p * SchwartzMap.seminorm ℝ 0 n baseBumpSchwartz := by
  refine SchwartzMap.seminorm_le_bound ℝ p n (laxMode k) (by positivity) fun x ↦ ?_
  rw [show iteratedFDeriv ℝ n (laxMode k : EuclideanSpace ℝ (Fin 1) → ℂ) x =
    iteratedFDeriv ℝ n (baseBumpSchwartz : EuclideanSpace ℝ (Fin 1) → ℂ) (x - centerVec k) by
      rw [show (laxMode k : EuclideanSpace ℝ (Fin 1) → ℂ) =
        fun y ↦ baseBumpSchwartz (y - centerVec k) by
          ext y; exact SchwartzMap.compSubConstCLM_apply _ _ _, iteratedFDeriv_comp_sub]]
  by_cases hdist : ‖x - centerVec k‖ ≤ 2
  · have hc_norm : ‖centerVec k‖ = 20 * ((k + 1 : ℕ) : ℝ) := by
      rw [centerVec, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, center2,
        abs_of_nonneg (by positivity)]
    have htri := norm_le_insert' x (centerVec k)
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hsem := SchwartzMap.le_seminorm ℝ 0 n baseBumpSchwartz (x - centerVec k)
    rw [pow_zero, one_mul] at hsem
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (by linarith) p) hsem (norm_nonneg _)
      (by positivity)
  · push Not at hdist
    have hev : (baseBumpSchwartz : EuclideanSpace ℝ (Fin 1) → ℂ) =ᶠ[𝓝 (x - centerVec k)] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hdist] with z hz
      rw [Pi.zero_apply, baseBumpSchwartz_apply, Complex.ofReal_eq_zero]
      have hzn : |erratumFinOneEquiv z| = ‖z‖ := erratumFinOneEquiv.norm_map z
      exact bumpAmp0_zero_of_two_le (by linarith [show 2 < ‖z‖ from hz])
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
      mul_zero]; positivity
private lemma weight2_mul_pow_le_half_pow (p j : ℕ) :
    weight2 (j + p) * ((j + p + 1 : ℕ) : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ j := by
  have hbase : ((j + p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + p + 1) := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hexp : p * (j + p + 1) + j ≤ (j + p + 1) ^ 2 := by nlinarith
  rw [weight2, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc ((j + p + 1 : ℕ) : ℝ) ^ p
      ≤ (2 : ℝ) ^ (p * (j + p + 1)) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase p).trans_eq (by rw [← pow_mul, mul_comm])
    _ = (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ (p * (j + p + 1) + j) := by
        rw [one_div, inv_pow, pow_add, mul_comm ((2 : ℝ) ^ (p * (j + p + 1))), ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]
    _ ≤ (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ ((j + p + 1) ^ 2) := by gcongr; norm_num
private lemma summable_laxMode_seminorm (p n : ℕ) :
    Summable (fun k : ℕ ↦ SchwartzMap.seminorm ℝ p n (weight2 k • laxMode k)) := by
  let B : ℝ := (22 : ℝ) ^ p * SchwartzMap.seminorm ℝ 0 n baseBumpSchwartz
  refine (summable_nat_add_iff p).mp <| Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _)
    (fun j ↦ ?_) (summable_geometric_two.mul_left B)
  have hsmul : SchwartzMap.seminorm ℝ p n (weight2 (j + p) • laxMode (j + p)) =
      weight2 (j + p) * SchwartzMap.seminorm ℝ p n (laxMode (j + p)) :=
    ((SchwartzMap.seminorm ℝ p n).smul' (weight2 (j + p)) (laxMode (j + p))).trans
      (by rw [Real.norm_of_nonneg (weight2_pos _).le]; rfl)
  rw [hsmul]
  calc weight2 (j + p) * SchwartzMap.seminorm ℝ p n (laxMode (j + p))
      ≤ weight2 (j + p) *
          ((22 * ((j + p + 1 : ℕ) : ℝ)) ^ p * SchwartzMap.seminorm ℝ 0 n baseBumpSchwartz) :=
        mul_le_mul_of_nonneg_left (seminorm_laxMode_le p n (j + p)) (weight2_pos _).le
    _ = B * (weight2 (j + p) * ((j + p + 1 : ℕ) : ℝ) ^ p) := by dsimp only [B]; rw [mul_pow]; ring
    _ ≤ B * (1 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left (weight2_mul_pow_le_half_pow p j) (by positivity)
private noncomputable def laxAmpE1 : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) where
  toFun x := ∑' k : ℕ, (weight2 k • laxMode k) x
  smooth' := contDiff_tsum (fun k ↦ (weight2 k • laxMode k).smooth ⊤)
    (fun j _ ↦ summable_laxMode_seminorm 0 j) fun j k x _ ↦ by
      simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (weight2 k • laxMode k) j x
  decay' p n := by
    refine ⟨∑' k : ℕ, SchwartzMap.seminorm ℝ p n (weight2 k • laxMode k), fun x ↦ ?_⟩
    rw [iteratedFDeriv_tsum_apply (fun k ↦ (weight2 k • laxMode k).smooth ⊤)
      (fun j _ ↦ summable_laxMode_seminorm 0 j) (fun j k y _ ↦ by
        simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (weight2 k • laxMode k) j y)
      (k := n) le_top x]
    have hsum_norm : Summable (fun k : ℕ ↦ ‖iteratedFDeriv ℝ n (weight2 k • laxMode k) x‖) :=
      (summable_laxMode_seminorm 0 n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (weight2 k • laxMode k) n x
    calc ‖x‖ ^ p * ‖∑' k : ℕ, iteratedFDeriv ℝ n (weight2 k • laxMode k) x‖
        ≤ ‖x‖ ^ p * ∑' k : ℕ, ‖iteratedFDeriv ℝ n (weight2 k • laxMode k) x‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm)
            (pow_nonneg (norm_nonneg x) p)
      _ = ∑' k : ℕ, ‖x‖ ^ p * ‖iteratedFDeriv ℝ n (weight2 k • laxMode k) x‖ :=
          (Summable.tsum_mul_left (‖x‖ ^ p) hsum_norm).symm
      _ ≤ ∑' k : ℕ, SchwartzMap.seminorm ℝ p n (weight2 k • laxMode k) :=
          Summable.tsum_le_tsum (fun k ↦ SchwartzMap.le_seminorm ℝ p n _ x)
            (hsum_norm.mul_left _) (summable_laxMode_seminorm p n)
private lemma laxAmpE1_apply (x : EuclideanSpace ℝ (Fin 1)) :
    laxAmpE1 x =
      ∑' k : ℕ, (weight2 k : ℂ) * (bumpAmp0 (erratumFinOneEquiv x - center2 k) : ℂ) :=
  tsum_congr fun k ↦ by rw [smul_apply, laxMode_apply, Complex.real_smul]
/-! #### Mode decomposition and `k > m`, `k < m`, `k = m` oscillatory integral estimates -/
private noncomputable def laxModeInt (k : ℕ) (lam : ℝ) : ℂ :=
  ∫ y in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (lam : ℂ) *
    ((y + (kappa2 / (freq2 k : ℝ)) * Real.sin ((freq2 k : ℝ) * y) : ℝ) : ℂ)) * (bumpAmp0 y : ℂ)
private lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (r : ℂ)).re = 0 by simp, Real.exp_zero]
private lemma integral_laxAmpE1_eq_tsum {φ₁ : ℝ → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁)
    (hφ_tail : ∀ t : ℝ, 15 ≤ t → φ₁ t = laxPhase1D t) (lam : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (Complex.I * (lam : ℂ) * (φ₁ (erratumFinOneEquiv x) : ℂ)) * laxAmpE1 x) =
      ∑' k : ℕ, (weight2 k : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (center2 k : ℂ)) * laxModeInt k lam := by
  rw [← erratumFinOneEquiv.symm.measurePreserving.integral_comp
    erratumFinOneEquiv.symm.toHomeomorph.measurableEmbedding]
  let F : ℕ → ℝ → ℂ := fun k t ↦ Complex.exp (Complex.I * (lam : ℂ) * (φ₁ t : ℂ)) *
    ((weight2 k : ℂ) * (bumpAmp0 (t - center2 k) : ℂ))
  have hF_norm (k : ℕ) (t : ℝ) : ‖F k t‖ = weight2 k * bumpAmp0 (t - center2 k) := by
    have hexp : ‖Complex.exp (Complex.I * (lam : ℂ) * (φ₁ t : ℂ))‖ = 1 := by
      simpa [mul_assoc, Complex.ofReal_mul] using norm_exp_I_mul_real (lam * φ₁ t)
    dsimp only [F]; rw [norm_mul, hexp, one_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (weight2_pos k).le, Real.norm_of_nonneg bumpAmp0.nonneg]
  have hF_int (k : ℕ) : Integrable (F k) :=
    (bumpAmp0_integrable.comp_sub_right (center2 k) |>.const_mul (weight2 k)).mono'
      (((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp hφ₁.continuous))).mul
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (bumpAmp0_smooth.continuous.comp (continuous_id.sub continuous_const)))))
        |>.aestronglyMeasurable) (Eventually.of_forall fun t ↦ le_of_eq (hF_norm k t))
  have hF_sum : Summable (fun k : ℕ ↦ ∫ t : ℝ, ‖F k t‖) := by
    have heq (k : ℕ) : ∫ t : ℝ, ‖F k t‖ = weight2 k * bumpAmp0Mass := by
      simp_rw [hF_norm k]
      rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ (bumpAmp0 y : ℝ))]; rfl
    simp_rw [heq]; exact summable_weight2.mul_right bumpAmp0Mass
  have hlhs : (∫ t : ℝ, Complex.exp (Complex.I * (lam : ℂ) *
      (φ₁ (erratumFinOneEquiv (erratumFinOneEquiv.symm t)) : ℂ)) *
        laxAmpE1 (erratumFinOneEquiv.symm t)) = ∫ t : ℝ, ∑' k : ℕ, F k t := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [LinearIsometryEquiv.apply_symm_apply, laxAmpE1_apply]
    have hsum_pt : Summable (fun k : ℕ ↦ (weight2 k : ℂ) * (bumpAmp0 (t - center2 k) : ℂ)) :=
      (summable_weight2.mul_right 1).of_norm_bounded fun k ↦ by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (weight2_pos k).le, Real.norm_of_nonneg bumpAmp0.nonneg]
        exact mul_le_mul_of_nonneg_left bumpAmp0.le_one (weight2_pos k).le
    rw [← Summable.tsum_mul_left _ hsum_pt]
  rw [hlhs, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun k ↦ ?_
  rw [← integral_add_right_eq_self (fun t : ℝ ↦ F k t) (center2 k)]
  have hsupp : (∫ y : ℝ, F k (y + center2 k)) =
      ∫ y in (-Real.pi)..Real.pi, F k (y + center2 k) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have h2 : 2 ≤ |y| := by
      by_contra hlt; push Not at hlt; apply hy; rw [mem_Ioc]
      exact ⟨by linarith [(abs_lt.mp hlt).1, Real.pi_gt_three],
        by linarith [(abs_lt.mp hlt).2, Real.pi_gt_three]⟩
    simp [F, bumpAmp0_zero_of_two_le h2]
  rw [hsupp, laxModeInt, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hy
  have hyc : 15 ≤ y + center2 k := by
    have : 20 ≤ center2 k := by dsimp only [center2]; push_cast; linarith
    linarith [hy.1, Real.pi_lt_four]
  dsimp only [F]
  rw [add_sub_cancel_right, hφ_tail (y + center2 k) hyc, laxPhase1D,
    laxPerturb1D_shift_eq (abs_le.mpr hy), show Complex.exp (Complex.I * (lam : ℂ) *
      (((y + center2 k + (kappa2 / (freq2 k : ℝ)) * Real.sin ((freq2 k : ℝ) * y)) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * (lam : ℂ) * (center2 k : ℂ)) * Complex.exp (Complex.I * (lam : ℂ) *
      ((y + (kappa2 / (freq2 k : ℝ)) * Real.sin ((freq2 k : ℝ) * y) : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring
private lemma norm_laxModeInt_le (k : ℕ) (lam : ℝ) : ‖laxModeInt k lam‖ ≤ bumpAmp0Mass := by
  rw [laxModeInt, ← intervalIntegral_bumpAmp0_pi]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
    (Eventually.of_forall fun y _ ↦ ?_) bumpAmp0_integrable.intervalIntegrable
  have hexp : ‖Complex.exp (Complex.I * (lam : ℂ) *
      ((y + (kappa2 / (freq2 k : ℝ)) * Real.sin ((freq2 k : ℝ) * y) : ℝ) : ℂ))‖ = 1 := by
    simpa [mul_assoc, Complex.ofReal_mul] using
      norm_exp_I_mul_real (lam * (y + (kappa2 / (freq2 k : ℝ)) * Real.sin ((freq2 k : ℝ) * y)))
  rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_of_nonneg bumpAmp0.nonneg]
private lemma norm_laxModeInt_ibp_le (k m : ℕ) :
    ‖laxModeInt k (freq2 m : ℝ)‖ ≤
      (2 * Real.pi * (8 * derivBound0 + 4)) * ((freq2 k : ℝ) / (freq2 m : ℝ)) := by
  let ψ : ℝ → ℝ := fun y ↦ y + (kappa2 / (freq2 k : ℝ)) * Real.sin ((freq2 k : ℝ) * y)
  let ψ' : ℝ → ℝ := fun y ↦ 1 + kappa2 * Real.cos ((freq2 k : ℝ) * y)
  let ψ'' : ℝ → ℝ := fun y ↦ -kappa2 * (freq2 k : ℝ) * Real.sin ((freq2 k : ℝ) * y)
  have hψ'_lb (y : ℝ) : 1 / 2 ≤ ψ' y := by
    dsimp only [ψ']
    nlinarith [Real.neg_one_le_cos ((freq2 k : ℝ) * y), kappa2_pos, kappa2_le_quarter]
  have hψ'_ub (y : ℝ) : |ψ' y| ≤ 2 := by
    rw [abs_of_nonneg (by linarith [hψ'_lb y])]; dsimp only [ψ']
    nlinarith [Real.cos_le_one ((freq2 k : ℝ) * y), kappa2_pos, kappa2_le_quarter]
  have hψ'_ne (y : ℝ) : ψ' y ≠ 0 := by linarith [hψ'_lb y]
  have hd_ψ (y : ℝ) : HasDerivAt ψ (ψ' y) y :=
    ((hasDerivAt_id y).add ((((hasDerivAt_id y).const_mul (freq2 k : ℝ)).sin).const_mul
      (kappa2 / (freq2 k : ℝ)))).congr_deriv
      (by dsimp only [ψ', id]; field_simp [(freq2_pos_real k).ne'])
  have hd_ψ' (y : ℝ) : HasDerivAt ψ' (ψ'' y) y :=
    ((hasDerivAt_const y (1 : ℝ)).add ((((hasDerivAt_id y).const_mul (freq2 k : ℝ)).cos).const_mul
      kappa2)).congr_deriv (by dsimp only [ψ'', id]; ring)
  let u : ℝ → ℂ := fun y ↦ ((bumpAmp0 y / ψ' y : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun y ↦ (((deriv bumpAmp0 y * ψ' y - bumpAmp0 y * ψ'' y) / ψ' y ^ 2 : ℝ) : ℂ)
  let v : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((freq2 m : ℝ) : ℂ) * (ψ y : ℂ))
  let v' : ℝ → ℂ := fun y ↦ Complex.I * ((freq2 m : ℝ) : ℂ) * (ψ' y : ℂ) * v y
  have hu_deriv : ∀ y ∈ uIcc (-Real.pi) Real.pi, HasDerivAt u (u' y) y := fun y _ ↦
    ((bumpAmp0_smooth.differentiable (by simp) y).hasDerivAt.div (hd_ψ' y) (hψ'_ne y)).ofReal_comp
  have hv_deriv : ∀ y ∈ uIcc (-Real.pi) Real.pi, HasDerivAt v (v' y) y := fun y _ ↦ by
    have hp : HasDerivAt (fun z : ℝ ↦ Complex.I * ((freq2 m : ℝ) : ℂ) * (ψ z : ℂ))
        (Complex.I * ((freq2 m : ℝ) : ℂ) * (ψ' y : ℂ)) y := by
      simpa [mul_assoc] using ((hd_ψ y).ofReal_comp).const_mul (Complex.I * ((freq2 m : ℝ) : ℂ))
    exact hp.cexp.congr_deriv (by dsimp only [v, v']; ring)
  have hcos_cont : Continuous (fun y : ℝ ↦ 1 + kappa2 * Real.cos ((freq2 k : ℝ) * y)) :=
    continuous_const.add (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))
  have hu'_cont : Continuous u' := Complex.continuous_ofReal.comp (Continuous.div
    (((bumpAmp0_smooth.continuous_deriv (by simp)).mul hcos_cont).sub
      (bumpAmp0_smooth.continuous.mul (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))
    (hcos_cont.pow 2) fun y ↦ pow_ne_zero 2 (hψ'_ne y))
  have hv'_cont : Continuous v' := (continuous_const.mul (Complex.continuous_ofReal.comp
    hcos_cont)).mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.add (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    (hu'_cont.intervalIntegrable _ _) (hv'_cont.intervalIntegrable _ _)
  have hpi2 : 2 ≤ |Real.pi| := by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three]
  rw [show u Real.pi = 0 by simp [u, bumpAmp0_zero_of_two_le hpi2],
    show u (-Real.pi) = 0 by simp [u, bumpAmp0_zero_of_two_le (by rwa [abs_neg])],
    zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hfm_ne : ((freq2 m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (freq2_pos_real m).ne'
  have hIfm_ne : Complex.I * ((freq2 m : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hfm_ne
  have hmode_eq : laxModeInt k (freq2 m : ℝ) =
      (Complex.I * ((freq2 m : ℝ) : ℂ))⁻¹ * ∫ y in (-Real.pi)..Real.pi, u y * v' y := by
    rw [laxModeInt, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [u, v', v, ψ]; rw [Complex.ofReal_div]
    field_simp [hIfm_ne, hfm_ne, Complex.ofReal_ne_zero.mpr (hψ'_ne y)]
  rw [hmode_eq, hibp, mul_neg, norm_neg, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (freq2_pos_real m).le]
  have hint_bd : ‖∫ y in (-Real.pi)..Real.pi, u' y * v y‖ ≤
      (8 * derivBound0 + 4) * (freq2 k : ℝ) * (2 * Real.pi) := by
    have hpi_len : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
      rw [abs_of_pos (by linarith [Real.pi_pos])]; ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (8 * derivBound0 + 4) *
        (freq2 k : ℝ)) fun y _ ↦ ?_).trans_eq (by rw [hpi_len])
    have hv_norm : ‖v y‖ = 1 := by
      dsimp only [v]
      simpa [mul_assoc, Complex.ofReal_mul] using norm_exp_I_mul_real ((freq2 m : ℝ) * ψ y)
    rw [norm_mul, hv_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, sq_abs]
    have hden : 1 / 4 ≤ ψ' y ^ 2 := by nlinarith [hψ'_lb y]
    have hψ''_bd : |ψ'' y| ≤ (freq2 k : ℝ) := by
      dsimp only [ψ'']
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg kappa2_pos.le,
        abs_of_nonneg (freq2_pos_real k).le]
      exact (mul_le_mul (by nlinarith [kappa2_le_quarter, freq2_pos_real k])
        (Real.abs_sin_le_one _) (abs_nonneg _) (freq2_pos_real k).le).trans_eq (mul_one _)
    have hfk1 : (1 : ℝ) ≤ (freq2 k : ℝ) := by exact_mod_cast freq2_ge_one k
    have hnum : |deriv bumpAmp0 y * ψ' y - bumpAmp0 y * ψ'' y| ≤
        (2 * derivBound0 + 1) * (freq2 k : ℝ) := by
      calc |deriv bumpAmp0 y * ψ' y - bumpAmp0 y * ψ'' y|
          ≤ |deriv bumpAmp0 y| * |ψ' y| + bumpAmp0 y * |ψ'' y| :=
            (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg bumpAmp0.nonneg])
        _ ≤ derivBound0 * 2 + 1 * (freq2 k : ℝ) := add_le_add
            (mul_le_mul (abs_deriv_bumpAmp0_le y) (hψ'_ub y) (abs_nonneg _)
              (by linarith [derivBound0_ge_one]))
            (mul_le_mul bumpAmp0.le_one hψ''_bd (abs_nonneg _) zero_le_one)
        _ ≤ (2 * derivBound0 + 1) * (freq2 k : ℝ) := by nlinarith [derivBound0_ge_one]
    rw [div_le_iff₀ (by positivity)]
    have hprod_den := mul_le_mul_of_nonneg_left hden
      (by nlinarith [derivBound0_ge_one, freq2_pos_real k] :
        0 ≤ (8 * derivBound0 + 4) * (freq2 k : ℝ))
    linarith [hnum, hprod_den]
  exact (mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr (freq2_pos_real m).le)).trans_eq
    (by ring)
private noncomputable def oscKer (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((θ + kappa2 * Real.sin θ : ℝ) : ℂ))
private lemma oscKer_periodic : Function.Periodic oscKer (2 * Real.pi) := by
  intro θ; dsimp only [oscKer]; rw [Real.sin_periodic θ]
  rw [show Complex.I * (((θ + 2 * Real.pi + kappa2 * Real.sin θ) : ℝ) : ℂ) =
    Complex.I * ((θ + kappa2 * Real.sin θ : ℝ) : ℂ) + (2 * Real.pi : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
private lemma oscKer_period_re_le :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), oscKer θ).re ≤ -(Real.pi / 2) * kappa2 := by
  let mainKer : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * (θ : ℂ)) * (1 + Complex.I * ((kappa2 * Real.sin θ : ℝ) : ℂ))
  let remKer : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ)) *
    (Complex.exp (Complex.I * ((kappa2 * Real.sin θ : ℝ) : ℂ)) - 1 -
      Complex.I * ((kappa2 * Real.sin θ : ℝ) : ℂ))
  have hsplit_fn : oscKer = fun θ ↦ mainKer θ + remKer θ := by
    ext θ; dsimp only [oscKer, mainKer, remKer]
    rw [show Complex.I * ((θ + kappa2 * Real.sin θ : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + Complex.I * ((kappa2 * Real.sin θ : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add]; ring
  have hsin_cont : Continuous (fun θ : ℝ ↦ Complex.I * ((kappa2 * Real.sin θ : ℝ) : ℂ)) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_sin))
  have hexp_cont : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmain_cont : Continuous mainKer := hexp_cont.mul (continuous_const.add hsin_cont)
  have hrem_cont : Continuous remKer :=
    hexp_cont.mul (((Complex.continuous_exp.comp hsin_cont).sub continuous_const).sub hsin_cont)
  rw [hsplit_fn, intervalIntegral.integral_add (hmain_cont.intervalIntegrable 0 (2 * Real.pi))
    (hrem_cont.intervalIntegrable 0 (2 * Real.pi)), Complex.add_re]
  have hmain_re : (∫ θ in (0 : ℝ)..(2 * Real.pi), mainKer θ).re = -Real.pi * kappa2 := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
      (hmain_cont.intervalIntegrable 0 (2 * Real.pi))
    change (Complex.reCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), mainKer θ)) = _; rw [← hcomm]
    let P : ℝ → ℝ := fun θ ↦ Real.sin θ - (kappa2 / 2) * θ + (kappa2 / 4) * Real.sin (2 * θ)
    let p : ℝ → ℝ := fun θ ↦ Real.cos θ - kappa2 / 2 + (kappa2 / 2) * Real.cos (2 * θ)
    have hre_pt (θ : ℝ) : Complex.reCLM (mainKer θ) = p θ := by
      change (mainKer θ).re = p θ; dsimp only [mainKer, p]
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
      linear_combination -kappa2 * Real.sin_sq_eq_half_sub θ
    have hdP : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt P (p θ) θ := fun θ _ ↦
      ((((Real.hasDerivAt_sin θ).sub ((hasDerivAt_id θ).const_mul (kappa2 / 2))).add
        ((((hasDerivAt_id θ).const_mul 2).sin).const_mul (kappa2 / 4)))).congr_deriv
        (by dsimp only [p, id]; ring)
    have hp_cont : Continuous p := (Real.continuous_cos.sub continuous_const).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    rw [funext hre_pt,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hdP (hp_cont.intervalIntegrable _ _)]
    dsimp only [P]
    rw [show Real.sin (2 * (2 * Real.pi)) = Real.sin (0 + (2 : ℕ) * (2 * Real.pi)) by
        push_cast; ring_nf, Real.sin_add_nat_mul_two_pi]
    simp only [mul_zero, Real.sin_two_pi, Real.sin_zero]; ring
  have hrem_re : (∫ θ in (0 : ℝ)..(2 * Real.pi), remKer θ).re ≤ (Real.pi / 2) * kappa2 := by
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := kappa2 / 4) fun θ _ ↦ ?_
      ).trans_eq (by rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; ring)
    dsimp only [remKer]; rw [norm_mul, norm_exp_I_mul_real, one_mul]
    let z : ℂ := Complex.I * ((kappa2 * Real.sin θ : ℝ) : ℂ)
    have hz_norm : ‖z‖ ≤ kappa2 := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg kappa2_pos.le]
      exact mul_le_of_le_one_right kappa2_pos.le (Real.abs_sin_le_one θ)
    calc ‖Complex.exp z - 1 - z‖
        ≤ ‖z‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le
            (hz_norm.trans (kappa2_le_quarter.trans (by norm_num)))
      _ ≤ kappa2 ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
      _ ≤ kappa2 / 4 := by nlinarith [kappa2_pos, kappa2_le_quarter]
  linarith
private lemma riemann_err_bumpAmp0_complex (W : ℕ) (hW : 0 < W) (K : ℝ → ℂ)
    (hK_cont : Continuous K) (hK_norm : ∀ y, ‖K y‖ = 1) :
    let h : ℝ := 2 * Real.pi / (W : ℝ)
    let t : ℕ → ℝ := fun j ↦ -Real.pi + (j : ℝ) * h
    ‖(∫ y in (-Real.pi)..Real.pi, K y * (bumpAmp0 y : ℂ)) -
      ∑ j ∈ Finset.range W, ∫ y in t j..t (j + 1), K y * (bumpAmp0 (t j) : ℂ)‖ ≤
      4 * Real.pi ^ 2 * derivBound0 / (W : ℝ) := by
  intro h t
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hW_ne : (W : ℝ) ≠ 0 := hW_pos.ne'
  have hh_pos : 0 < h := div_pos (by positivity) hW_pos
  have ht0 : t 0 = -Real.pi := by simp [t]
  have htW : t W = Real.pi := by dsimp only [t, h]; field_simp [hW_ne]; ring
  have ht_step (j : ℕ) : t (j + 1) = t j + h := by dsimp only [t]; push_cast; ring
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := W) (μ := volume)
    (f := fun y : ℝ ↦ K y * (bumpAmp0 y : ℂ)) fun j _ ↦ (hK_cont.mul
      (Complex.continuous_ofReal.comp bumpAmp0_smooth.continuous)).intervalIntegrable _ _
  rw [ht0, htW] at hadj; rw [← hadj, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm_le (j : ℕ) :
      ‖(∫ y in t j..t (j + 1), K y * (bumpAmp0 y : ℂ)) -
          ∫ y in t j..t (j + 1), K y * (bumpAmp0 (t j) : ℂ)‖ ≤ (derivBound0 * h) * h := by
    have hint1 :
        IntervalIntegrable (fun y : ℝ ↦ K y * (bumpAmp0 y : ℂ)) volume (t j) (t (j + 1)) :=
      (hK_cont.mul
        (Complex.continuous_ofReal.comp bumpAmp0_smooth.continuous)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ K y * (bumpAmp0 (t j) : ℂ))
        volume (t j) (t (j + 1)) := (hK_cont.mul continuous_const).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hlen : |t (j + 1) - t j| = h := by rw [ht_step, add_sub_cancel_left, abs_of_pos hh_pos]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := derivBound0 * h)
      fun y hy ↦ ?_).trans_eq (by rw [hlen])
    rw [uIoc_of_le (by linarith [ht_step j])] at hy
    rw [← mul_sub, norm_mul, hK_norm y, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hy_sub : |y - t j| ≤ h := by
      rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2, ht_step j]
    exact (abs_bumpAmp0_sub_le y (t j)).trans
      (mul_le_mul_of_nonneg_left hy_sub (by linarith [derivBound0_ge_one]))
  calc ∑ j ∈ Finset.range W, ‖(∫ y in t j..t (j + 1), K y * (bumpAmp0 y : ℂ)) -
        ∫ y in t j..t (j + 1), K y * (bumpAmp0 (t j) : ℂ)‖
      ≤ ∑ _ ∈ Finset.range W, (derivBound0 * h) * h := Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = 4 * Real.pi ^ 2 * derivBound0 / (W : ℝ) := by
        simp; dsimp only [h]; field_simp [hW_ne]; ring
private lemma norm_laxModeInt_diag_ge :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      (kappa2 / 16) * bumpAmp0Mass ≤ ‖laxModeInt m (freq2 m : ℝ)‖ := by
  let δ : ℝ := min (bumpAmp0Mass / 2) ((kappa2 / 16) * bumpAmp0Mass)
  have hδ_pos : 0 < δ :=
    lt_min (half_pos bumpAmp0Mass_pos) (mul_pos (by linarith [kappa2_pos]) bumpAmp0Mass_pos)
  let R : ℝ := 4 * Real.pi ^ 2 * derivBound0 / δ + 1
  obtain ⟨M₀, hM₀_ge⟩ := exists_nat_ge R
  refine ⟨M₀, fun m hm ↦ ?_⟩
  let W : ℕ := freq2 m
  have hW_pos : (0 : ℝ) < (W : ℝ) := freq2_pos_real m
  have hW_ne : (W : ℝ) ≠ 0 := hW_pos.ne'
  have hW_gt_m : m < W := (((by omega : m < m + 2).trans
    (Nat.lt_pow_self (by norm_num : 1 < 4))).trans (Nat.lt_pow_self (by norm_num : 1 < 2)))
  have hR_le_W : R ≤ (W : ℝ) := hM₀_ge.trans (Nat.cast_le.mpr (hm.trans hW_gt_m.le))
  have herr_le_δ : 4 * Real.pi ^ 2 * derivBound0 / (W : ℝ) ≤ δ := by
    rw [div_le_iff₀ hW_pos]
    have h1 : 4 * Real.pi ^ 2 * derivBound0 / δ < (W : ℝ) := by
      dsimp only [R] at hR_le_W; linarith
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  let h : ℝ := 2 * Real.pi / (W : ℝ)
  let t : ℕ → ℝ := fun j ↦ -Real.pi + (j : ℝ) * h
  have ht_step (j : ℕ) : t (j + 1) = t j + h := by dsimp only [t]; push_cast; ring
  let S_riem : ℝ := ∑ j ∈ Finset.range W, bumpAmp0 (t j)
  have hS_nn : 0 ≤ S_riem := Finset.sum_nonneg fun j _ ↦ bumpAmp0.nonneg
  have hriem_mass : |bumpAmp0Mass - h * S_riem| ≤ 4 * Real.pi ^ 2 * derivBound0 / (W : ℝ) := by
    have hK := riemann_err_bumpAmp0_complex W (freq2_ge_one m) (fun _ ↦ (1 : ℂ))
      continuous_const (fun _ ↦ norm_one)
    dsimp only at hK
    have hlhs :
        (∫ y in (-Real.pi)..Real.pi, (1 : ℂ) * (bumpAmp0 y : ℂ)) = (bumpAmp0Mass : ℂ) := by
      simp_rw [one_mul]; rw [intervalIntegral.integral_ofReal, intervalIntegral_bumpAmp0_pi]
    have hrhs : (∑ j ∈ Finset.range W, ∫ _ in t j..t (j + 1), (1 : ℂ) * (bumpAmp0 (t j) : ℂ)) =
        ((h * S_riem : ℝ) : ℂ) := by
      dsimp only [S_riem]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [one_mul]
      rw [intervalIntegral.integral_const, ht_step, add_sub_cancel_left, Complex.real_smul]
    change ‖(∫ y in (-Real.pi)..Real.pi, (1 : ℂ) * (bumpAmp0 y : ℂ)) -
      ∑ j ∈ Finset.range W, ∫ _ in t j..t (j + 1), (1 : ℂ) * (bumpAmp0 (t j) : ℂ)‖ ≤ _ at hK
    rwa [hlhs, hrhs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hK
  have hS_lb : bumpAmp0Mass / 2 ≤ h * S_riem := by
    linarith [(le_abs_self (bumpAmp0Mass - h * S_riem)).trans
      (hriem_mass.trans (herr_le_δ.trans (min_le_left _ _)))]
  let P_per : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), oscKer θ
  have hosc_cont : Continuous (fun y : ℝ ↦ oscKer ((W : ℝ) * y)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))))
  have hmode_rewrite : laxModeInt m (W : ℝ) =
      ∫ y in (-Real.pi)..Real.pi, oscKer ((W : ℝ) * y) * (bumpAmp0 y : ℂ) := by
    rw [laxModeInt]; refine intervalIntegral.integral_congr fun y _ ↦ ?_; dsimp only [oscKer]
    have harg : (W : ℝ) * (y + (kappa2 / (freq2 m : ℝ)) * Real.sin ((freq2 m : ℝ) * y)) =
        (W : ℝ) * y + kappa2 * Real.sin ((W : ℝ) * y) := by
      dsimp only [W]; field_simp [(freq2_pos_real m).ne']
    rw [mul_assoc, ← Complex.ofReal_mul, harg]
  have hsub_int (j : ℕ) :
      ∫ y in t j..t (j + 1), oscKer ((W : ℝ) * y) = ((W : ℝ) : ℂ)⁻¹ * P_per := by
    have hcomp :=
      intervalIntegral.integral_comp_mul_left (f := oscKer) (a := t j) (b := t (j + 1)) hW_ne
    rw [Complex.real_smul, Complex.ofReal_inv] at hcomp; rw [hcomp]; congr 1
    have hstepW : (W : ℝ) * t (j + 1) = (W : ℝ) * t j + 2 * Real.pi := by
      rw [ht_step, mul_add, show (W : ℝ) * h = 2 * Real.pi by dsimp only [h]; field_simp [hW_ne]]
    rw [hstepW]; simpa [zero_add] using oscKer_periodic.intervalIntegral_add_eq ((W : ℝ) * t j) 0
  have hriem_osc : ‖laxModeInt m (W : ℝ) - ((S_riem : ℂ) * (((W : ℝ) : ℂ)⁻¹ * P_per))‖ ≤
      4 * Real.pi ^ 2 * derivBound0 / (W : ℝ) := by
    have hK := riemann_err_bumpAmp0_complex W (freq2_ge_one m) (fun y ↦ oscKer ((W : ℝ) * y))
      hosc_cont (fun y ↦ norm_exp_I_mul_real ((W : ℝ) * y + kappa2 * Real.sin ((W : ℝ) * y)))
    dsimp only at hK
    have hconst_sum : (S_riem : ℂ) * (((W : ℝ) : ℂ)⁻¹ * P_per) = ∑ j ∈ Finset.range W,
        ∫ y in t j..t (j + 1), oscKer ((W : ℝ) * y) * (bumpAmp0 (t j) : ℂ) := by
      dsimp only [S_riem]; rw [Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [intervalIntegral.integral_mul_const, hsub_int j, mul_comm]
    change ‖(∫ y in (-Real.pi)..Real.pi, oscKer ((W : ℝ) * y) * (bumpAmp0 y : ℂ)) -
      ∑ j ∈ Finset.range W,
        ∫ y in t j..t (j + 1), oscKer ((W : ℝ) * y) * (bumpAmp0 (t j) : ℂ)‖ ≤ _ at hK
    rwa [← hmode_rewrite, ← hconst_sum] at hK
  have hre_main :
      ((S_riem : ℂ) * (((W : ℝ) : ℂ)⁻¹ * P_per)).re ≤ -(kappa2 / 8) * bumpAmp0Mass := by
    rw [← Complex.ofReal_inv, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← div_eq_mul_inv]
    calc (S_riem / (W : ℝ)) * P_per.re
        ≤ (S_riem / (W : ℝ)) * (-(Real.pi / 2) * kappa2) :=
          mul_le_mul_of_nonneg_left oscKer_period_re_le (div_nonneg hS_nn hW_pos.le)
      _ = -(kappa2 / 4) * (h * S_riem) := by dsimp only [h]; field_simp [hW_ne]; ring
      _ ≤ -(kappa2 / 4) * (bumpAmp0Mass / 2) := by nlinarith [kappa2_pos, hS_lb]
      _ = -(kappa2 / 8) * bumpAmp0Mass := by ring
  have hre_diff : (laxModeInt m (W : ℝ)).re - ((S_riem : ℂ) * (((W : ℝ) : ℂ)⁻¹ * P_per)).re ≤
      (kappa2 / 16) * bumpAmp0Mass := by
    rw [← Complex.sub_re]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (hriem_osc.trans (herr_le_δ.trans (min_le_right _ _))))
  exact (by linarith : (kappa2 / 16) * bumpAmp0Mass ≤ -(laxModeInt m (W : ℝ)).re).trans
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
private lemma quad_add_le_two_mul_four_pow : ∀ u : ℕ, u ^ 2 + u ≤ 2 * 4 ^ u
  | 0 => by norm_num
  | u + 1 => by
    have h1 := quad_add_le_two_mul_four_pow u
    have h2 : 1 ≤ 4 ^ u := Nat.one_le_pow u 4 (by norm_num)
    have h3 : 4 ^ (u + 1) = 4 * 4 ^ u := by ring
    nlinarith
private lemma exists_norm_integral_laxAmpE1_ge :
    ∃ M₁ : ℕ, ∀ m : ℕ, M₁ ≤ m →
      (kappa2 / 32) * bumpAmp0Mass * weight2 m ≤
        ‖∫ x : EuclideanSpace ℝ (Fin 1),
            Complex.exp (Complex.I * ((freq2 m : ℝ) : ℂ) * (laxPhaseE1 x : ℂ)) * laxAmpE1 x‖ := by
  obtain ⟨M₀, hdiag⟩ := norm_laxModeInt_diag_ge
  let C_ibp : ℝ := 2 * Real.pi * (8 * derivBound0 + 4)
  let K_tail : ℕ := Nat.ceil (128 / kappa2) + 1
  let K_ibp : ℕ := Nat.ceil (64 * C_ibp / (kappa2 * bumpAmp0Mass)) + 1
  refine ⟨max M₀ (max K_tail K_ibp), fun m hm ↦ ?_⟩
  have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm_tail : K_tail ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_ibp : K_ibp ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm1 : 1 ≤ m := by dsimp only [K_tail] at hm_tail; omega
  have hφ_sm : ContDiff ℝ ∞ laxPhase1D := contDiff_id.add laxPerturb1D_contDiff
  change _ ≤ ‖∫ x : EuclideanSpace ℝ (Fin 1),
    Complex.exp (Complex.I * ((freq2 m : ℝ) : ℂ) * (laxPhase1D (erratumFinOneEquiv x) : ℂ)) *
      laxAmpE1 x‖
  rw [integral_laxAmpE1_eq_tsum hφ_sm (fun _ _ ↦ rfl) (freq2 m : ℝ)]
  let term : ℕ → ℂ := fun k ↦ (weight2 k : ℂ) *
    Complex.exp (Complex.I * ((freq2 m : ℝ) : ℂ) * (center2 k : ℂ)) * laxModeInt k (freq2 m : ℝ)
  have hterm_norm (k : ℕ) : ‖term k‖ = weight2 k * ‖laxModeInt k (freq2 m : ℝ)‖ := by
    dsimp only [term]
    have hexp : ‖Complex.exp (Complex.I * ((freq2 m : ℝ) : ℂ) * (center2 k : ℂ))‖ = 1 := by
      simpa [mul_assoc, Complex.ofReal_mul] using norm_exp_I_mul_real ((freq2 m : ℝ) * center2 k)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight2_pos k).le,
      hexp, mul_one]
  have hsum_norm : Summable (fun k : ℕ ↦ ‖term k‖) :=
    (summable_weight2.mul_right bumpAmp0Mass).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [hterm_norm]; exact mul_le_mul_of_nonneg_left (norm_laxModeInt_le k _) (weight2_pos k).le
  have hsplit1 := Summable.sum_add_tsum_nat_add (m + 1) hsum_norm.of_norm
  rw [Finset.sum_range_succ] at hsplit1
  have htri_main : ‖term m‖ - ‖∑ k ∈ Finset.range m, term k‖ -
      ‖∑' j : ℕ, term (j + (m + 1))‖ ≤ ‖∑' k : ℕ, term k‖ := by
    let S₁ : ℂ := ∑ k ∈ Finset.range m, term k
    let S₂ : ℂ := ∑' j : ℕ, term (j + (m + 1))
    have hsum_eq : term m = (∑' k : ℕ, term k) - (S₁ + S₂) := by
      dsimp only [S₁, S₂]; rw [← hsplit1]; ring
    have h1 : ‖term m‖ ≤ ‖∑' k : ℕ, term k‖ + ‖S₁ + S₂‖ := by rw [hsum_eq]; exact norm_sub_le _ _
    linarith [norm_add_le S₁ S₂]
  have hdiag_m : (kappa2 / 16) * bumpAmp0Mass * weight2 m ≤ ‖term m‖ := by
    rw [hterm_norm, mul_comm (weight2 m)]
    exact mul_le_mul_of_nonneg_right (hdiag m hm0) (weight2_pos m).le
  have htail_le : ‖∑' j : ℕ, term (j + (m + 1))‖ ≤ (kappa2 / 64) * bumpAmp0Mass * weight2 m := by
    have hsum_shift : Summable (fun j : ℕ ↦ ‖term (j + (m + 1))‖) :=
      (summable_nat_add_iff (m + 1)).mpr hsum_norm
    have hle_pt (j : ℕ) : ‖term (j + (m + 1))‖ ≤
        (bumpAmp0Mass * weight2 m * ((2 : ℝ) ^ (m + 1))⁻¹) * (1 / 2 : ℝ) ^ j := by
      rw [hterm_norm]
      have hw : weight2 (j + (m + 1)) ≤ weight2 m * ((2 : ℝ) ^ (m + 1))⁻¹ * (1 / 2 : ℝ) ^ j := by
        rw [weight2, weight2, one_div, inv_pow, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
      have hw_nn : 0 ≤ weight2 m * ((2 : ℝ) ^ (m + 1))⁻¹ * (1 / 2 : ℝ) ^ j :=
        mul_nonneg (mul_nonneg (weight2_pos m).le (by positivity)) (by positivity)
      calc weight2 (j + (m + 1)) * ‖laxModeInt (j + (m + 1)) (freq2 m : ℝ)‖
          ≤ (weight2 m * ((2 : ℝ) ^ (m + 1))⁻¹ * (1 / 2 : ℝ) ^ j) * bumpAmp0Mass :=
            mul_le_mul hw (norm_laxModeInt_le _ _) (norm_nonneg _) hw_nn
        _ = (bumpAmp0Mass * weight2 m * ((2 : ℝ) ^ (m + 1))⁻¹) * (1 / 2 : ℝ) ^ j := by ring
    have htsum_le := (norm_tsum_le_tsum_norm hsum_shift).trans
      (Summable.tsum_le_tsum hle_pt hsum_shift (summable_geometric_two.mul_left _))
    rw [tsum_mul_left, tsum_geometric_two] at htsum_le
    have h2pow : 128 / kappa2 ≤ (2 : ℝ) ^ (m + 1) := by
      have h1 : 128 / kappa2 ≤ (K_tail : ℝ) := by
        dsimp only [K_tail]; push_cast; linarith [Nat.le_ceil (128 / kappa2)]
      have h2 : (K_tail : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K_tail ≤ m + 1)
      have h3 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      linarith
    have hinv_le : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ kappa2 / 128 := by
      rw [inv_le_comm₀ (by positivity) (by linarith [kappa2_pos])]
      simpa [one_div_div] using h2pow
    refine htsum_le.trans ?_
    calc bumpAmp0Mass * weight2 m * ((2 : ℝ) ^ (m + 1))⁻¹ * 2
        ≤ bumpAmp0Mass * weight2 m * (kappa2 / 128) * 2 := by
          gcongr; exact mul_nonneg bumpAmp0Mass_pos.le (weight2_pos m).le
      _ = (kappa2 / 64) * bumpAmp0Mass * weight2 m := by ring
  have hlow_le : ‖∑ k ∈ Finset.range m, term k‖ ≤ (kappa2 / 64) * bumpAmp0Mass * weight2 m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hC_pos : 0 < C_ibp := by dsimp only [C_ibp]; nlinarith [Real.pi_pos, derivBound0_ge_one]
    have hterm_k (k : ℕ) (hk : k ∈ Finset.range (r + 1)) :
        ‖term k‖ ≤ C_ibp * ((freq2 r : ℝ) / (freq2 (r + 1) : ℝ)) := by
      rw [hterm_norm]
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfk : (freq2 k : ℝ) ≤ (freq2 r : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hw1 : weight2 k ≤ 1 :=
        (weight2_le_half_pow k).trans (pow_le_one₀ (by norm_num) (by norm_num))
      calc weight2 k * ‖laxModeInt k (freq2 (r + 1) : ℝ)‖
          ≤ 1 * (C_ibp * ((freq2 k : ℝ) / (freq2 (r + 1) : ℝ))) :=
            mul_le_mul hw1 (norm_laxModeInt_ibp_le k (r + 1)) (norm_nonneg _) zero_le_one
        _ ≤ C_ibp * ((freq2 r : ℝ) / (freq2 (r + 1) : ℝ)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hfk (freq2_pos_real (r + 1)).le) hC_pos.le
    have hsum_bd : ‖∑ k ∈ Finset.range (r + 1), term k‖ ≤
        C_ibp * (((r + 1 : ℕ) : ℝ) * (freq2 r : ℝ) / (freq2 (r + 1) : ℝ)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_k).trans_eq (by simp; ring))
    have hratio : ((r + 1 : ℕ) : ℝ) * (freq2 r : ℝ) / (freq2 (r + 1) : ℝ) ≤
        ((2 : ℝ) ^ (r + 2))⁻¹ * weight2 (r + 1) := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
        exact_mod_cast ((by omega : r + 1 < r + 2).trans
          (Nat.lt_pow_self (by norm_num : 1 < 2))).le
      have hf_r : (freq2 r : ℝ) = (2 : ℝ) ^ (4 ^ (r + 2)) := by dsimp only [freq2]; push_cast; rfl
      have hf_r1 : (freq2 (r + 1) : ℝ) = (2 : ℝ) ^ (4 ^ (r + 3)) := by
        dsimp only [freq2]; push_cast; rfl
      rw [div_le_iff₀ (freq2_pos_real (r + 1)), hf_r, hf_r1, weight2, ← mul_inv, ← pow_add,
        mul_comm (((2 : ℝ) ^ ((r + 2) + (r + 1 + 1) ^ 2))⁻¹), ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      calc (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 ^ (r + 2))) * (2 : ℝ) ^ ((r + 2) + (r + 1 + 1) ^ 2)
          ≤ ((2 : ℝ) ^ (r + 2) * (2 : ℝ) ^ (4 ^ (r + 2))) *
              (2 : ℝ) ^ ((r + 2) + (r + 1 + 1) ^ 2) := by gcongr
        _ = (2 : ℝ) ^ (4 ^ (r + 2) + 2 * (r + 2) + (r + 2) ^ 2) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (4 ^ (r + 3)) := by
            refine pow_le_pow_right₀ (by norm_num) ?_
            have hq := quad_add_le_two_mul_four_pow (r + 2)
            have h4 : 4 ^ (r + 3) = 4 * 4 ^ (r + 2) := by ring
            have hge4 : 4 ≤ 4 ^ (r + 2) :=
              (by ring : 4 = 4 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
            nlinarith
    have h2pow : 64 * C_ibp / (kappa2 * bumpAmp0Mass) ≤ (2 : ℝ) ^ (r + 2) := by
      have h1 : 64 * C_ibp / (kappa2 * bumpAmp0Mass) ≤ (K_ibp : ℝ) := by
        dsimp only [K_ibp]; push_cast
        linarith [Nat.le_ceil (64 * C_ibp / (kappa2 * bumpAmp0Mass))]
      have h2 : (K_ibp : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : K_ibp ≤ r + 2)
      have h3 : ((r + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      linarith
    have hinv_le : ((2 : ℝ) ^ (r + 2))⁻¹ ≤ (kappa2 * bumpAmp0Mass) / (64 * C_ibp) := by
      have hkb_pos : 0 < kappa2 * bumpAmp0Mass := mul_pos kappa2_pos bumpAmp0Mass_pos
      rw [inv_le_comm₀ (by positivity) (div_pos hkb_pos (by positivity))]
      simpa [div_div_eq_mul_div] using h2pow
    refine hsum_bd.trans ?_
    calc C_ibp * (((r + 1 : ℕ) : ℝ) * (freq2 r : ℝ) / (freq2 (r + 1) : ℝ))
        ≤ C_ibp * (((2 : ℝ) ^ (r + 2))⁻¹ * weight2 (r + 1)) :=
          mul_le_mul_of_nonneg_left hratio hC_pos.le
      _ ≤ C_ibp * (((kappa2 * bumpAmp0Mass) / (64 * C_ibp)) * weight2 (r + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hinv_le (weight2_pos (r + 1)).le) hC_pos.le
      _ = (kappa2 / 64) * bumpAmp0Mass * weight2 (r + 1) := by field_simp [hC_pos.ne']
  change _ ≤ ‖∑' k : ℕ, term k‖; linarith [htri_main, hdiag_m, htail_le, hlow_le]
private lemma exists_freq2_rpow_half_mul_norm_integral_gt (B : ℝ) :
    ∃ m : ℕ, B < ((freq2 m : ℝ) ^ (1 / 2 : ℝ)) *
      ‖∫ x : EuclideanSpace ℝ (Fin 1),
          Complex.exp (Complex.I * ((freq2 m : ℝ) : ℂ) * (laxPhaseE1 x : ℂ)) * laxAmpE1 x‖ := by
  obtain ⟨M₁, hbd⟩ := exists_norm_integral_laxAmpE1_ge
  let c₀ : ℝ := (kappa2 / 32) * bumpAmp0Mass
  have hc₀_pos : 0 < c₀ := mul_pos (by linarith [kappa2_pos]) bumpAmp0Mass_pos
  let K : ℕ := max M₁ (Nat.ceil (max 0 B / c₀) + 1)
  refine ⟨K, ?_⟩
  have hK_gt : max 0 B / c₀ < (K : ℝ) := by
    have : max 0 B / c₀ ≤ (Nat.ceil (max 0 B / c₀) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (max 0 B / c₀) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast le_max_right M₁ _
    linarith
  have hfreq_half : ((freq2 K : ℝ) ^ (1 / 2 : ℝ)) = (2 : ℝ) ^ (2 * 4 ^ (K + 1)) := by
    have hf : (freq2 K : ℝ) = ((2 : ℝ) ^ (2 * 4 ^ (K + 1))) ^ (2 : ℝ) := by
      dsimp only [freq2]; rw [Real.rpow_two, ← pow_mul]; push_cast; congr 1; ring
    rw [hf, ← Real.rpow_mul (by positivity)]; norm_num
  have hprod_ge : (K : ℝ) ≤ ((freq2 K : ℝ) ^ (1 / 2 : ℝ)) * weight2 K := by
    rw [hfreq_half, weight2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hK2 : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    calc (K : ℝ) * (2 : ℝ) ^ ((K + 1) ^ 2)
        ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ ((K + 1) ^ 2) := by gcongr
      _ = (2 : ℝ) ^ (K + (K + 1) ^ 2) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (2 * 4 ^ (K + 1)) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          have := quad_add_le_two_mul_four_pow (K + 1); omega
  calc B < c₀ * (K : ℝ) := by have := le_max_right 0 B; linarith [(div_lt_iff₀ hc₀_pos).mp hK_gt]
    _ ≤ c₀ * (((freq2 K : ℝ) ^ (1 / 2 : ℝ)) * weight2 K) :=
        mul_le_mul_of_nonneg_left hprod_ge hc₀_pos.le
    _ = ((freq2 K : ℝ) ^ (1 / 2 : ℝ)) * ((kappa2 / 32) * bumpAmp0Mass * weight2 K) := by
        dsimp only [c₀]; ring
    _ ≤ ((freq2 K : ℝ) ^ (1 / 2 : ℝ)) *
          ‖∫ x : EuclideanSpace ℝ (Fin 1),
              Complex.exp (Complex.I * ((freq2 K : ℝ) : ℂ) * (laxPhaseE1 x : ℂ)) * laxAmpE1 x‖ :=
        mul_le_mul_of_nonneg_left (hbd K (le_max_left _ _)) (by positivity)

/-- Refutation of Lemma 2.7 without compact support on `a ∈ 𝓢(ℝⁿ, ℂ)`: for `n = 1`
and `N = 1`, there exist a Schwartz amplitude `a` and a smooth phase `φ` satisfying
`1 / 2 ≤ ‖∇ φ x‖` everywhere on `ℝ¹` for which `‖∫ exp(i λ φ) a‖` is not `O(λ^{-N})` as
`λ → ∞`. -/
theorem erratum_lax_nonstationary :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ φ →
      ∀ d : ℝ, 0 < d → (∀ x ∈ tsupport a, d ≤ ‖∇ φ x‖) →
      ∀ N : ℕ, 1 ≤ N →
        ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 1 ≤ lam →
          ‖∫ x : EuclideanSpace ℝ (Fin n),
              Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a x‖ ≤
            C * (lam * d ^ 2) ^ (-(N : ℝ))) := by
  intro h
  obtain ⟨C, hC, hbd⟩ := h 1 le_rfl laxAmpE1 laxPhaseE1 laxPhaseE1_contDiff (1 / 2) (by norm_num)
    (fun x _ ↦ half_le_norm_gradient_laxPhaseE1 x) 1 le_rfl
  obtain ⟨m, hm⟩ := exists_freq2_rpow_half_mul_norm_integral_gt (4 * C)
  have hfm1 : (1 : ℝ) ≤ (freq2 m : ℝ) := by exact_mod_cast freq2_ge_one m
  have hfm_pos : (0 : ℝ) < (freq2 m : ℝ) := freq2_pos_real m
  have hrhs : C * ((freq2 m : ℝ) * (1 / 2 : ℝ) ^ 2) ^ (-(1 : ℕ) : ℝ) ≤
      (4 * C) * ((freq2 m : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [Nat.cast_one, Real.mul_rpow hfm_pos.le (by norm_num)]
    have hpow := Real.rpow_le_rpow_of_exponent_le hfm1 (by norm_num : (-1 : ℝ) ≤ -(1 / 2 : ℝ))
    have hd : ((1 / 2 : ℝ) ^ 2) ^ (-1 : ℝ) = 4 := by norm_num
    rw [hd]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left ((hbd (freq2 m : ℝ) hfm1).trans hrhs)
    (Real.rpow_nonneg hfm_pos.le (1 / 2 : ℝ))
  rw [← mul_assoc, mul_comm ((freq2 m : ℝ) ^ (1 / 2 : ℝ)) (4 * C), mul_assoc,
    ← Real.rpow_add hfm_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
  linarith

/-! #### Stationary phase counterexample without compact support -/
private noncomputable def statBase1D (t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (t - 1)) * (t ^ 2 / 2) + Real.smoothTransition (t - 1) * t
private lemma statBase1D_contDiff : ContDiff ℝ ∞ statBase1D :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const))).mul ((contDiff_id.pow 2).div_const 2)).add
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_id)
private lemma statBase1D_eq_quad_of_lt_one {t : ℝ} (ht : t < 1) : statBase1D t = t ^ 2 / 2 := by
  dsimp only [statBase1D]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
private lemma statBase1D_eq_id_of_two_le {t : ℝ} (ht : 2 ≤ t) : statBase1D t = t := by
  dsimp only [statBase1D]; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
private lemma hasDerivAt_statBase1D (t : ℝ) :
    HasDerivAt statBase1D ((1 - Real.smoothTransition (t - 1)) * t +
      Real.smoothTransition (t - 1) +
        deriv Real.smoothTransition (t - 1) * (t - t ^ 2 / 2)) t := by
  have hS : HasDerivAt (fun y : ℝ ↦ Real.smoothTransition (y - 1))
      (deriv Real.smoothTransition (t - 1) * 1) t :=
    ((hasDerivAt_id t).sub_const 1).smoothTransition
  have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) t t := by
    simpa using (((hasDerivAt_id t).pow 2).div_const 2)
  refine ((((hasDerivAt_const t (1 : ℝ)).sub hS).mul hq).add
    (hS.mul (hasDerivAt_id t))).congr_deriv ?_
  change (0 - deriv Real.smoothTransition (t - 1) * 1) * (t ^ 2 / 2) +
    (1 - Real.smoothTransition (t - 1)) * t +
    (deriv Real.smoothTransition (t - 1) * 1 * t + Real.smoothTransition (t - 1) * 1) = _
  ring
private lemma one_le_deriv_statBase1D_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ deriv statBase1D t := by
  rw [(hasDerivAt_statBase1D t).deriv]
  rcases le_or_gt t 2 with ht2 | ht2
  · have hS0 := Real.smoothTransition.nonneg (t - 1)
    have hS1 := Real.smoothTransition.le_one (t - 1)
    have hprod : 0 ≤ deriv Real.smoothTransition (t - 1) * (t - t ^ 2 / 2) :=
      mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by nlinarith)
    nlinarith
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.deriv_of_one_lt (by linarith)]; norm_num
private noncomputable def statPhase1D (t : ℝ) : ℝ := statBase1D t + laxPerturb1D t
private noncomputable def statPhaseE1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  statPhase1D (erratumFinOneEquiv x)
private lemma statPhaseE1_contDiff : ContDiff ℝ ∞ statPhaseE1 :=
  (statBase1D_contDiff.add laxPerturb1D_contDiff).comp erratumFinOneEquiv.contDiff
private lemma statPhaseE1_eventuallyEq_quad :
    statPhaseE1 =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 1))]
      fun z : EuclideanSpace ℝ (Fin 1) ↦ ((1 / 2 : ℝ) • innerSL ℝ z) z := by
  filter_upwards [(isOpen_lt erratumFinOneEquiv.continuous continuous_const).mem_nhds
    (by simp : erratumFinOneEquiv 0 < 1)] with z hz
  change statBase1D (erratumFinOneEquiv z) + laxPerturb1D (erratumFinOneEquiv z) = _
  have hp0 : laxPerturb1D (erratumFinOneEquiv z) = 0 :=
    (laxPerturb1D_eventuallyEq_zero_of_lt (by linarith [hz])).eq_of_nhds
  rw [statBase1D_eq_quad_of_lt_one hz, hp0, add_zero]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
    ← erratumFinOneEquiv.norm_map, Real.norm_eq_abs, sq_abs]; ring
private lemma statPhaseE1_nondeg_zero : TauCeti.IsNondegenerateCriticalPoint statPhaseE1 0 := by
  let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • innerSL ℝ
  have hinv : B.IsInvertible := by
    rw [ContinuousLinearMap.isInvertible_iff_separatingLeft]; intro v hv
    have hv0 : (B.toBilinForm v) v = 0 := hv v
    simp only [B, ContinuousLinearMap.toBilinForm_apply, smul_apply, smul_eq_mul] at hv0
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hv0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  exact (B.isNondegenerateCriticalPoint_apply_self_of_flip_eq_self (by ext u v; simp [B]) hinv)
    |>.congr_of_eventuallyEq statPhaseE1_eventuallyEq_quad.symm
private lemma statPhaseE1_fderiv_eq_zero_imp (x : EuclideanSpace ℝ (Fin 1))
    (h0 : fderiv ℝ statPhaseE1 x = 0) : x = 0 := by
  have hgrad0 : ‖∇ statPhaseE1 x‖ = 0 := by
    rw [gradient, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.norm_map, h0,
      norm_zero]
  have hd0 : deriv statPhase1D (erratumFinOneEquiv x) = 0 := by
    have hle := norm_gradient_comp_finOneEquiv (statBase1D_contDiff.add laxPerturb1D_contDiff) x
    change |deriv statPhase1D (erratumFinOneEquiv x)| ≤ ‖∇ statPhaseE1 x‖ at hle
    rw [hgrad0] at hle; exact abs_nonpos_iff.mp hle
  let t : ℝ := erratumFinOneEquiv x
  have hdt : deriv statPhase1D t = deriv statBase1D t + deriv laxPerturb1D t :=
    ((statBase1D_contDiff.differentiable (by simp) t).hasDerivAt.add
      (laxPerturb1D_contDiff.differentiable (by simp) t).hasDerivAt).deriv
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hp0 : deriv laxPerturb1D t = 0 := by
      rw [(laxPerturb1D_eventuallyEq_zero_of_lt (by linarith)).deriv_eq,
        deriv_zero, Pi.zero_apply]
    have hb : deriv statBase1D t = t := by
      rw [(hasDerivAt_statBase1D t).deriv, Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.deriv_of_neg (by linarith)]; ring
    exact erratumFinOneEquiv.injective (by change t = 0; linarith [hd0, hdt, hp0, hb])
  · linarith [hd0, hdt, one_le_deriv_statBase1D_of_one_le ht1,
      (abs_le.mp (abs_deriv_laxPerturb1D_le t)).1]
private noncomputable def statAmpE1 : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  baseBumpSchwartz + laxAmpE1
private lemma norm_integral_le_of_stat_bound (c : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    {C : ℝ} (hC : 0 ≤ C) {lam : ℝ} (hlam1 : 1 ≤ lam)
    (hb : ‖(∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) * c x) -
      (((2 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (Real.pi / 4 *
            (Matrix.signature (hessianMatrix statPhaseE1 0) : ℂ))) /
          ((|(hessianMatrix statPhaseE1 0).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 0 : ℂ)) *
        ∑ k ∈ Finset.range 1, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
          ((quadDiffFun (hessianMatrix statPhaseE1 0)⁻¹)^[k]
            (fun y ↦ c (Φ y) * ((fderiv ℝ Φ y).det : ℂ)) 0) *
          ((lam : ℂ) ^ (-(k : ℂ) - ((1 : ℕ) : ℂ) / 2))‖ ≤
        C * lam ^ (-((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / 2)) :
    let P : ℂ := (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (Real.pi / 4 *
          (Matrix.signature (hessianMatrix statPhaseE1 0) : ℂ))) /
        ((|(hessianMatrix statPhaseE1 0).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ))
    ‖∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) * c x‖ ≤
      (‖P * (c (Φ 0) * ((fderiv ℝ Φ 0).det : ℂ))‖ + C) * lam ^ (-(1 / 2 : ℝ)) := by
  intro P
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  simp only [Nat.cast_one, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Function.iterate_zero, id_eq, Nat.cast_zero] at hb
  let D : ℂ := c (Φ 0) * ((fderiv ℝ Φ 0).det : ℂ)
  let M : ℂ := P * Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 0 : ℂ)) *
    ((1⁻¹ : ℂ) * D * ((lam : ℂ) ^ (-(0 : ℂ) - (1 : ℂ) / 2)))
  have hexp0_norm : ‖Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 0 : ℂ))‖ = 1 := by
    simpa [mul_assoc, Complex.ofReal_mul] using norm_exp_I_mul_real (lam * statPhaseE1 0)
  have hcpow_norm : ‖(lam : ℂ) ^ (-(0 : ℂ) - (1 : ℂ) / 2)‖ = lam ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam_pos]; congr 1; simp
  have hM_norm : ‖M‖ = ‖P * D‖ * lam ^ (-(1 / 2 : ℝ)) := by
    dsimp only [M]
    rw [show P * Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 0 : ℂ)) *
        ((1⁻¹ : ℂ) * D * ((lam : ℂ) ^ (-(0 : ℂ) - (1 : ℂ) / 2))) =
      (P * D) * Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 0 : ℂ)) *
        ((lam : ℂ) ^ (-(0 : ℂ) - (1 : ℂ) / 2)) by simp; ring,
      norm_mul, norm_mul, hexp0_norm, mul_one, hcpow_norm]
  have hsub := (norm_sub_norm_le _ M).trans hb
  have hC_le : C * lam ^ (-(1 : ℝ) - (1 : ℝ) / 2) ≤ C * lam ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num)) hC
  linarith [hsub, hM_norm, hC_le]

/-- Refutation of the stationary phase theorem (Theorem 2.8) without compact support on
`a ∈ 𝓢(ℝⁿ, ℂ)`: in dimension `n = 1` with `x̄ = 0`, there exist `a ∈ 𝓢(ℝ¹, ℂ)` with `a 0 = 1 ≠ 0`
and a smooth phase `φ` whose unique critical point on all of `ℝ¹` is the nondegenerate minimum `0`
for which no local chart `(U, V, Φ)` satisfies the stationary phase bound at `N = 1`. -/
theorem erratum_stationary_phase :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ φ →
      ∀ xbar : EuclideanSpace ℝ (Fin n),
        TauCeti.IsNondegenerateCriticalPoint φ xbar →
        (∀ x ∈ tsupport a, fderiv ℝ φ x = 0 → x = xbar) →
        ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
          (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
          IsOpen U ∧ IsOpen V ∧ xbar ∈ U ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ V ∧
            Φ.source = V ∧ Φ.target = U ∧
            ContDiffOn ℝ ∞ Φ V ∧ ContDiffOn ℝ ∞ Φ.symm U ∧
            ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 1 ≤ lam →
              ‖(∫ x : EuclideanSpace ℝ (Fin n),
                  Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a x) -
                (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * (Real.pi / 4 *
                      (Matrix.signature (hessianMatrix φ xbar) : ℂ))) /
                    ((|(hessianMatrix φ xbar).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * (lam : ℂ) * (φ xbar : ℂ)) *
                  ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
                    ((quadDiffFun (hessianMatrix φ xbar)⁻¹)^[k]
                      (fun y ↦ a (Φ y) * ((fderiv ℝ Φ y).det : ℂ)) 0) *
                    ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2))‖ ≤
                C * lam ^ (-(N : ℝ) - (n : ℝ) / 2)) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  intro h
  have hbase_cpt : HasCompactSupport (baseBumpSchwartz : E₁ → ℂ) :=
    baseBump_hasCompactSupport.mono fun x hx ↦ by
      change x ∈ Function.support fun z ↦ (bumpAmp0 (erratumFinOneEquiv z) : ℂ)
      rw [Function.mem_support]; exact fun h0 ↦ hx (by rwa [baseBumpSchwartz_apply])
  obtain ⟨U₀, V₀, Φ₀, _, _, _, _, _, _, _, _, _, _, _, hstat0⟩ :=
    thm_stationary_phase baseBumpSchwartz hbase_cpt statPhaseE1_contDiff 0 statPhaseE1_nondeg_zero
      (fun x _ hx ↦ statPhaseE1_fderiv_eq_zero_imp x hx)
  obtain ⟨C₀, hC₀, hbd0⟩ := hstat0 1
  obtain ⟨U, V, Φ, _, _, _, _, _, _, _, _, hstat⟩ :=
    h 1 le_rfl statAmpE1 statPhaseE1 statPhaseE1_contDiff 0 statPhaseE1_nondeg_zero
      (fun x _ hx ↦ statPhaseE1_fderiv_eq_zero_imp x hx)
  obtain ⟨C₁, hC₁, hbd1⟩ := hstat 1 le_rfl
  let P : ℂ := (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
    (Complex.exp (Complex.I * (Real.pi / 4 *
        (Matrix.signature (hessianMatrix statPhaseE1 0) : ℂ))) /
      ((|(hessianMatrix statPhaseE1 0).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ))
  let D₀ : ℂ := baseBumpSchwartz (Φ₀ 0) * ((fderiv ℝ Φ₀ 0).det : ℂ)
  let D₁ : ℂ := statAmpE1 (Φ 0) * ((fderiv ℝ Φ 0).det : ℂ)
  let B_tot : ℝ := ‖P * D₀‖ + C₀ + ‖P * D₁‖ + C₁
  obtain ⟨m, hm⟩ := exists_freq2_rpow_half_mul_norm_integral_gt B_tot
  let lam : ℝ := (freq2 m : ℝ)
  have hlam1 : 1 ≤ lam := by dsimp only [lam]; exact_mod_cast freq2_ge_one m
  have hlam_pos : 0 < lam := freq2_pos_real m
  have h0_bound :=
    norm_integral_le_of_stat_bound baseBumpSchwartz Φ₀ hC₀.le hlam1 (hbd0 lam hlam1)
  have h1_bound := norm_integral_le_of_stat_bound statAmpE1 Φ hC₁.le hlam1 (hbd1 lam hlam1)
  have hint_schwartz (c : 𝓢(E₁, ℂ)) : Integrable
      (fun x : E₁ ↦ Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) * c x) :=
    c.integrable.norm.mono ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp statPhaseE1_contDiff.continuous)))
      |>.mul c.continuous).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        have hexp : ‖Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ))‖ = 1 := by
          simpa [mul_assoc, Complex.ofReal_mul] using norm_exp_I_mul_real (lam * statPhaseE1 x)
        rw [norm_mul, hexp, one_mul, norm_norm])
  have hsplit_int :
      (∫ x : E₁, Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) * statAmpE1 x) =
        (∫ x : E₁,
            Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) * baseBumpSchwartz x) +
          ∫ x : E₁, Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) * laxAmpE1 x := by
    rw [← integral_add (hint_schwartz baseBumpSchwartz) (hint_schwartz laxAmpE1)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      change _ * (baseBumpSchwartz x + laxAmpE1 x) = _; ring)
  have htail_eq :
      (∫ x : E₁, Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) * laxAmpE1 x) =
        ∫ x : E₁, Complex.exp (Complex.I * (lam : ℂ) * (laxPhaseE1 x : ℂ)) * laxAmpE1 x :=
    (integral_laxAmpE1_eq_tsum (statBase1D_contDiff.add laxPerturb1D_contDiff)
      (fun t ht ↦ by
        dsimp only [statPhase1D, laxPhase1D]; rw [statBase1D_eq_id_of_two_le (by linarith)])
      lam).trans (integral_laxAmpE1_eq_tsum (contDiff_id.add laxPerturb1D_contDiff)
      (fun _ _ ↦ rfl) lam).symm
  have htail_bd :
      ‖∫ x : E₁, Complex.exp (Complex.I * (lam : ℂ) * (laxPhaseE1 x : ℂ)) * laxAmpE1 x‖ ≤
        B_tot * lam ^ (-(1 / 2 : ℝ)) := by
    rw [← htail_eq, show (∫ x : E₁, Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) *
        laxAmpE1 x) =
      (∫ x : E₁, Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) * statAmpE1 x) -
        ∫ x : E₁, Complex.exp (Complex.I * (lam : ℂ) * (statPhaseE1 x : ℂ)) * baseBumpSchwartz x
      by rw [hsplit_int]; ring]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (‖P * D₁‖ + C₁) * lam ^ (-(1 / 2 : ℝ)) + (‖P * D₀‖ + C₀) * lam ^ (-(1 / 2 : ℝ)) :=
          add_le_add h1_bound h0_bound
      _ = B_tot * lam ^ (-(1 / 2 : ℝ)) := by dsimp only [B_tot]; ring
  have hmul := mul_le_mul_of_nonneg_left htail_bd (Real.rpow_nonneg hlam_pos.le (1 / 2 : ℝ))
  rw [← mul_assoc, mul_comm (lam ^ (1 / 2 : ℝ)) B_tot, mul_assoc, ← Real.rpow_add hlam_pos,
    add_neg_cancel, Real.rpow_zero, mul_one] at hmul
  linarith [hm, hmul]

/-- Corollary of `erratum_stationary_phase`: the normalized Palais-Morse-chart stationary phase
statement (`thm_stationary_phase` without `HasCompactSupport a`) also fails. -/
theorem erratum_stationary_phase_palais :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      (φ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ φ →
      ∀ xbar : EuclideanSpace ℝ (Fin n),
        TauCeti.IsNondegenerateCriticalPoint φ xbar →
        (∀ x ∈ tsupport a, fderiv ℝ φ x = 0 → x = xbar) →
        ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
          (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
          IsOpen U ∧ IsOpen V ∧ xbar ∈ U ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ V ∧
            Φ.source = V ∧ Φ.target = U ∧ Φ 0 = xbar ∧
            ContDiffOn ℝ ∞ Φ V ∧ ContDiffOn ℝ ∞ Φ.symm U ∧
            HasFDerivAt Φ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 ∧
            (∀ y ∈ V, 0 < (fderiv ℝ Φ y).det) ∧
            ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 1 ≤ lam →
              ‖(∫ x : EuclideanSpace ℝ (Fin n),
                  Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a x) -
                (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * (Real.pi / 4 *
                      (Matrix.signature (hessianMatrix φ xbar) : ℂ))) /
                    ((|(hessianMatrix φ xbar).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * (lam : ℂ) * (φ xbar : ℂ)) *
                  ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
                    ((quadDiffFun (hessianMatrix φ xbar)⁻¹)^[k]
                      (fun y ↦ a (Φ y) * ((fderiv ℝ Φ y).det : ℂ)) 0) *
                    ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2))‖ ≤
                C * lam ^ (-(N : ℝ) - (n : ℝ) / 2)) := by
  intro h
  refine erratum_stationary_phase fun n hn a φ hφ xbar hcrit huniq ↦ ?_
  obtain ⟨U, V, Φ, hU, hV, hxU, h0V, hsrc, htgt, _, hΦsm, hΦsymm, _, _, hN⟩ :=
    h n hn a φ hφ xbar hcrit huniq
  exact ⟨U, V, Φ, hU, hV, hxU, h0V, hsrc, htgt, hΦsm, hΦsymm, hN⟩
end Erratum2
end Papers.arxiv_2005_12754
