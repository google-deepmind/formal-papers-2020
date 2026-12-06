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

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Counterexample to Order-Uniformity in Quadratic-Phase Asymptotics

This module formalizes `erratum_quadratic_phase_unif_N`, refuting the literal quantifier order
in Section 2 (Proposition 2.5) of Nagano and Miyazaki (`arXiv:2005.12754`) by showing that
even for fixed dimension `n = 3`, identity matrix `A = 1`, and a single Schwartz amplitude
`a ∈ 𝓢(ℝ³, ℂ)` built as an absolutely convergent series of modulated Gaussians, no single error
constant `C > 0` holds uniformly across all expansion orders `N ≥ 1`, proved in Lean with
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_12754.erratum_quadratic_phase_unif_N`: refutation of `N`-uniformity of
  the remainder constant `C` in Proposition 2.5.

## Source correspondence

* Section 2, Proposition 2.5 (order-uniformity discrepancy):
  `erratum_quadratic_phase_unif_N`.
-/

public section

open scoped ContDiff FourierTransform LineDeriv Real RealInnerProductSpace SchwartzMap Topology
open Filter MeasureTheory

namespace Papers.arxiv_2005_12754

section Erratum1b

private noncomputable def stdGauss3 : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  SchwartzMap.gaussian (b := (1 / 2 : ℂ)) (by norm_num)

private lemma stdGauss3_apply (x : EuclideanSpace ℝ (Fin 3)) :
    stdGauss3 x = Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  simp [stdGauss3, SchwartzMap.gaussian_apply]

private def erratum1bP (m : ℕ) : ℕ := 4 ^ (m + 2)
private def erratum1bN (m : ℕ) : ℕ := 100 * erratum1bP m
private noncomputable def erratum1bR (m : ℕ) : ℝ := (2 : ℝ) ^ erratum1bP m
private noncomputable def erratum1bC (m : ℕ) : ℝ := (erratum1bR m ^ erratum1bN m)⁻¹
private noncomputable def erratum1bV : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ 1)

private lemma erratum1bP_ge_sixteen (m : ℕ) : 16 ≤ erratum1bP m := by
  simpa [erratum1bP] using (Nat.pow_le_pow_right (by norm_num) (by omega) : 4 ^ 2 ≤ 4 ^ (m + 2))

private lemma erratum1bP_succ (m : ℕ) : erratum1bP (m + 1) = 4 * erratum1bP m := by
  simp [erratum1bP, pow_succ']

private lemma erratum1bR_pos (m : ℕ) : 0 < erratum1bR m := by unfold erratum1bR; positivity

private lemma erratum1bR_gt_one (m : ℕ) : 1 < erratum1bR m := by
  have hp := erratum1bP_ge_sixteen m
  exact one_lt_pow₀ (by norm_num) (by omega)

private lemma erratum1bR_mono {j k : ℕ} (hjk : j ≤ k) : erratum1bR j ≤ erratum1bR k := by
  unfold erratum1bR
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma erratum1bR_succ (m : ℕ) : erratum1bR (m + 1) = erratum1bR m ^ 4 := by
  simp [erratum1bR, erratum1bP_succ, pow_mul']

private lemma erratum1bC_pos (m : ℕ) : 0 < erratum1bC m := by
  have := erratum1bR_pos m; unfold erratum1bC; positivity

private lemma erratum1bC_le_one (m : ℕ) : erratum1bC m ≤ 1 := by
  unfold erratum1bC; exact inv_le_one_of_one_le₀ (one_le_pow₀ (erratum1bR_gt_one m).le)

private lemma linear_bound_two_pow : ∀ q : ℕ, 16 ≤ q → 800 * q + 8 < 2 ^ q
  | 0, h => by omega
  | q + 1, h => by
    rcases eq_or_lt_of_le h with h16 | hgt
    · have hq : q = 15 := by omega
      subst hq; norm_num
    · have ih := linear_bound_two_pow q (by omega)
      have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
      omega

private lemma erratum1b_poly_lt_rpow_quarter {m : ℕ} (hm : 1 ≤ m) :
    ((2 * erratum1bN m + 8 : ℕ) : ℝ) < erratum1bR m ^ (1 / 4 : ℝ) := by
  let q : ℕ := 4 ^ (m + 1)
  have hq16 : 16 ≤ q := by
    simpa [q] using (Nat.pow_le_pow_right (by norm_num) (by omega) : 4 ^ 2 ≤ 4 ^ (m + 1))
  have hpq : erratum1bP m = 4 * q := by simp [erratum1bP, q, pow_succ']
  have hlt : 2 * erratum1bN m + 8 < 2 ^ q := by
    have h1 := linear_bound_two_pow q hq16
    have h2 : 2 * erratum1bN m + 8 = 800 * q + 8 := by simp [erratum1bN, hpq]; ring
    omega
  have hrpow : erratum1bR m ^ (1 / 4 : ℝ) = (2 : ℝ) ^ q := by
    rw [erratum1bR, hpq, pow_mul', ← Real.rpow_natCast ((2 : ℝ) ^ q) 4,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hrpow]; exact_mod_cast hlt

private lemma exists_clm_iteratedFDeriv_cexp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) :
    ∀ j : ℕ, ∃ Φ : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℂ,
      ‖Φ‖ ≤ ‖L‖ ^ j ∧
      ∀ y : E, iteratedFDeriv ℝ j (fun z : E ↦ Complex.exp (L z)) y = Complex.exp (L y) • Φ
  | 0 => by
    refine ⟨ContinuousMultilinearMap.uncurry0 ℝ E (1 : ℂ), ?_, fun y ↦ by ext v; simp⟩
    rw [← ContinuousMultilinearMap.curry0_norm, ContinuousMultilinearMap.curry0_uncurry0]; simp
  | j + 1 => by
    obtain ⟨Φ, hΦnorm, hΦeq⟩ := exists_clm_iteratedFDeriv_cexp L j
    let Ψ : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) ℂ :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) ℂ).symm (L.smulRight Φ)
    refine ⟨Ψ, ?_, fun y ↦ ?_⟩
    · dsimp only [Ψ]; rw [LinearIsometryEquiv.norm_map]
      have hsm : ‖L.smulRight Φ‖ ≤ ‖L‖ * ‖Φ‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          calc ‖(L.smulRight Φ) v‖ = ‖L v‖ * ‖Φ‖ := by
                rw [ContinuousLinearMap.smulRight_apply, norm_smul]
            _ ≤ ‖L‖ * ‖v‖ * ‖Φ‖ := mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg Φ)
            _ = ‖L‖ * ‖Φ‖ * ‖v‖ := by ring
      exact hsm.trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hΦnorm (norm_nonneg _))
    · have hd : HasFDerivAt (fun z : E ↦ Complex.exp (L z) • Φ)
          (Complex.exp (L y) • (L.smulRight Φ)) y := by
        convert ((L.hasFDerivAt (x := y)).cexp).smul_const Φ using 1
        ext v w; simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_assoc]
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext hΦeq, hd.fderiv]
      ext m; simp [Ψ, ContinuousLinearMap.smulRight_apply]

private lemma norm_iteratedFDeriv_cexp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (hre : ∀ x, (L x).re = 0) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y : E ↦ Complex.exp (L y)) x‖ ≤ ‖L‖ ^ j := by
  obtain ⟨Φ, hΦnorm, hΦeq⟩ := exists_clm_iteratedFDeriv_cexp L j
  rw [hΦeq x, norm_smul, Complex.norm_exp, hre x, Real.exp_zero, one_mul]
  exact hΦnorm

private noncomputable def erratum1bPlaneWave (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ((R : ℂ) * (⟪erratum1bV, x⟫ : ℂ)))

private lemma erratum1bPlaneWave_hasTemperateGrowth (R : ℝ) :
    (erratum1bPlaneWave R).HasTemperateGrowth := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := R • innerSL ℝ erratum1bV
  have hcomp : erratum1bPlaneWave R = (fun t : ℝ ↦ Complex.exp (t * Complex.I)) ∘ L := by
    ext x; simp [erratum1bPlaneWave, L, mul_comm]
  rw [hcomp]; exact Complex.hasTemperateGrowth_exp_mul_I.comp L.hasTemperateGrowth

private noncomputable def erratum1bMode (m : ℕ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (erratum1bPlaneWave (erratum1bR m)) stdGauss3

private lemma erratum1bMode_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    erratum1bMode m x = erratum1bPlaneWave (erratum1bR m) x * stdGauss3 x := by
  rw [erratum1bMode, SchwartzMap.smulLeftCLM_apply_apply
    (erratum1bPlaneWave_hasTemperateGrowth (erratum1bR m)), smul_eq_mul]

private lemma norm_erratum1bV_le_two : ‖erratum1bV‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖erratum1bV i‖ ^ 2 = 3 := by simp [erratum1bV]
  rw [hsum]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma exists_erratum1bMode_seminorm_bound (k n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ,
      SchwartzMap.seminorm ℝ k n (erratum1bMode m) ≤ B * (2 * erratum1bR m) ^ n := by
  let B : ℝ := max 1 (∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * SchwartzMap.seminorm ℝ k (n - i) stdGauss3)
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m ↦ ?_⟩
  have hR_pos : 0 < erratum1bR m := erratum1bR_pos m
  refine SchwartzMap.seminorm_le_bound ℝ k n (erratum1bMode m) (by positivity) fun x ↦ ?_
  let R := erratum1bR m
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (Complex.I * (R : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ erratum1bV))
  have hofReal_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
  have hL_norm : ‖L‖ ≤ 2 * R := by
    have hR0 : 0 ≤ R := hR_pos.le
    calc ‖L‖ ≤ ‖Complex.I * (R : ℂ)‖ * (‖Complex.ofRealCLM‖ * ‖innerSL ℝ erratum1bV‖) :=
          (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = R * (‖Complex.ofRealCLM‖ * ‖erratum1bV‖) := by
          simp [Complex.norm_real, Real.norm_of_nonneg hR0]
      _ ≤ R * (1 * ‖erratum1bV‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hofReal_norm (norm_nonneg _)) hR0
      _ ≤ 2 * R := by nlinarith [norm_erratum1bV_le_two]
  have hpw_eq : erratum1bPlaneWave R = fun y ↦ Complex.exp (L y) := by
    ext y; simp [erratum1bPlaneWave, L, mul_assoc]
  have hmul : ‖iteratedFDeriv ℝ n (erratum1bMode m) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (erratum1bPlaneWave R) x‖ *
        ‖iteratedFDeriv ℝ (n - i) stdGauss3 x‖ := by
    rw [show (erratum1bMode m : EuclideanSpace ℝ (Fin 3) → ℂ) =
      fun y ↦ erratum1bPlaneWave R y * stdGauss3 y from funext (erratum1bMode_apply m)]
    exact norm_iteratedFDeriv_mul_le
      ((erratum1bPlaneWave_hasTemperateGrowth R).1.of_le (by exact_mod_cast le_top))
      ((stdGauss3.smooth ⊤).of_le (by exact_mod_cast le_top)) x le_rfl
  have h2R1 : 1 ≤ 2 * R := by linarith [erratum1bR_gt_one m]
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (erratum1bMode m) x‖
      ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (erratum1bPlaneWave R) x‖ *
          ‖iteratedFDeriv ℝ (n - i) stdGauss3 x‖ :=
        mul_le_mul_of_nonneg_left hmul (pow_nonneg (norm_nonneg x) k)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (erratum1bPlaneWave R) x‖ *
          (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) stdGauss3 x‖) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (2 * R) ^ n * SchwartzMap.seminorm ℝ k (n - i) stdGauss3 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hd_pw : ‖iteratedFDeriv ℝ i (erratum1bPlaneWave R) x‖ ≤ (2 * R) ^ n := by
          rw [hpw_eq]
          exact (norm_iteratedFDeriv_cexp_clm L (fun y ↦ by simp [L, Complex.mul_re]) i x).trans
            ((pow_le_pow_left₀ (norm_nonneg L) hL_norm i).trans (pow_le_pow_right₀ h2R1 hin))
        have hd_g := SchwartzMap.le_seminorm ℝ k (n - i) stdGauss3 x
        gcongr
    _ ≤ B * (2 * R) ^ n := by
        rw [show ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * (2 * R) ^ n * SchwartzMap.seminorm ℝ k (n - i) stdGauss3 =
            (∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * SchwartzMap.seminorm ℝ k (n - i) stdGauss3) * (2 * R) ^ n by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma seminorm_smul_erratum1bMode (k n m : ℕ) :
    SchwartzMap.seminorm ℝ k n (erratum1bC m • erratum1bMode m) =
      erratum1bC m * SchwartzMap.seminorm ℝ k n (erratum1bMode m) :=
  ((SchwartzMap.seminorm ℝ k n).smul' (erratum1bC m) (erratum1bMode m)).trans
    (by rw [Real.norm_of_nonneg (erratum1bC_pos m).le]; rfl)

private lemma erratum1bC_mul_rpow_le_half_pow {K d : ℕ} (hdK : d + 1 ≤ erratum1bN K) (j : ℕ) :
    erratum1bC (j + K) * erratum1bR (j + K) ^ d ≤ (1 / 2 : ℝ) ^ j := by
  have hNK : erratum1bN K ≤ erratum1bN (j + K) :=
    Nat.mul_le_mul_left 100 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hinv : erratum1bC (j + K) * erratum1bR (j + K) ^ (d + 1) ≤ 1 := by
    rw [erratum1bC, ← div_eq_inv_mul, div_le_one (pow_pos (erratum1bR_pos _) _)]
    exact pow_le_pow_right₀ (erratum1bR_gt_one _).le (hdK.trans hNK)
  have h2j : (2 : ℝ) ^ j ≤ erratum1bR (j + K) := by
    unfold erratum1bR; refine pow_le_pow_right₀ (by norm_num) ?_
    exact (by omega : j ≤ j + K + 2).trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  have hC0 := (erratum1bC_pos (j + K)).le; have hR0 := (erratum1bR_pos (j + K)).le
  calc erratum1bC (j + K) * erratum1bR (j + K) ^ d * (2 : ℝ) ^ j
      ≤ erratum1bC (j + K) * erratum1bR (j + K) ^ d * erratum1bR (j + K) := by gcongr
    _ = erratum1bC (j + K) * erratum1bR (j + K) ^ (d + 1) := by rw [pow_succ]; ring
    _ ≤ 1 := hinv

private lemma summable_erratum1b_seminorm (k n : ℕ) :
    Summable (fun m : ℕ ↦ SchwartzMap.seminorm ℝ k n (erratum1bC m • erratum1bMode m)) := by
  obtain ⟨B, _, hbd⟩ := exists_erratum1bMode_seminorm_bound k n
  refine (summable_nat_add_iff (n + 1)).mp <| Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _)
    (fun m ↦ ?_) (summable_geometric_two.mul_left (B * 2 ^ n))
  rw [seminorm_smul_erratum1bMode]
  have hnN : n + 1 ≤ erratum1bN (n + 1) := by
    have hp : n + 1 ≤ erratum1bP (n + 1) := (by omega : n + 1 ≤ n + 3).trans
      (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    simp only [erratum1bN]; omega
  have hCR := erratum1bC_mul_rpow_le_half_pow hnN m
  calc erratum1bC (m + (n + 1)) * SchwartzMap.seminorm ℝ k n (erratum1bMode (m + (n + 1)))
      ≤ erratum1bC (m + (n + 1)) * (B * (2 * erratum1bR (m + (n + 1))) ^ n) :=
        mul_le_mul_of_nonneg_left (hbd _) (erratum1bC_pos _).le
    _ = B * 2 ^ n * (erratum1bC (m + (n + 1)) * erratum1bR (m + (n + 1)) ^ n) := by
        rw [mul_pow]; ring
    _ ≤ B * 2 ^ n * (1 / 2 : ℝ) ^ m := by gcongr

private noncomputable def erratum1bAmplitude : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) where
  toFun x := ∑' m : ℕ, (erratum1bC m • erratum1bMode m) x
  smooth' :=
    contDiff_tsum (fun m ↦ (erratum1bC m • erratum1bMode m).smooth ⊤)
      (fun j _ ↦ summable_erratum1b_seminorm 0 j)
      (fun j m x _ ↦ by
        simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
          (erratum1bC m • erratum1bMode m) j x)
  decay' k n := by
    refine ⟨∑' m : ℕ, SchwartzMap.seminorm ℝ k n (erratum1bC m • erratum1bMode m), fun x ↦ ?_⟩
    have hiter := iteratedFDeriv_tsum_apply
      (fun m ↦ (erratum1bC m • erratum1bMode m).smooth ⊤)
      (fun j _ ↦ summable_erratum1b_seminorm 0 j)
      (fun j m y _ ↦ by
        simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
          (erratum1bC m • erratum1bMode m) j y)
      (k := n) le_top x
    rw [hiter]
    have hsum_norm : Summable (fun m : ℕ ↦
        ‖iteratedFDeriv ℝ n (erratum1bC m • erratum1bMode m) x‖) :=
      (summable_erratum1b_seminorm 0 n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
        simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
          (erratum1bC m • erratum1bMode m) n x
    calc ‖x‖ ^ k * ‖∑' m : ℕ, iteratedFDeriv ℝ n (erratum1bC m • erratum1bMode m) x‖
        ≤ ‖x‖ ^ k * ∑' m : ℕ, ‖iteratedFDeriv ℝ n (erratum1bC m • erratum1bMode m) x‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm)
            (pow_nonneg (norm_nonneg x) k)
      _ = ∑' m : ℕ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (erratum1bC m • erratum1bMode m) x‖ :=
          (Summable.tsum_mul_left (‖x‖ ^ k) hsum_norm).symm
      _ ≤ ∑' m : ℕ, SchwartzMap.seminorm ℝ k n (erratum1bC m • erratum1bMode m) :=
          Summable.tsum_le_tsum (fun m ↦ SchwartzMap.le_seminorm ℝ k n _ x)
            (hsum_norm.mul_left _) (summable_erratum1b_seminorm k n)

private lemma erratum1bAmplitude_apply (x : EuclideanSpace ℝ (Fin 3)) :
    erratum1bAmplitude x = ∑' m : ℕ, (erratum1bC m • erratum1bMode m) x := rfl

private lemma unitaryFourierInv_erratum1bMode (m : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    unitaryFourierInvCLM _ (erratum1bMode m) ξ =
      ((Real.exp (-(1 / 2 : ℝ) * ‖ξ + erratum1bR m • erratum1bV‖ ^ 2) : ℝ) : ℂ) := by
  rw [unitaryFourierInvCLM_apply, unitaryFourierInv_def, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, Complex.real_smul, ← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  let η : Fin 3 → ℝ := fun i ↦ ξ i + erratum1bR m
  have hprod :
      (fun v : Fin 3 → ℝ ↦
        Complex.exp (Complex.I * (⟪ξ, WithLp.toLp 2 v⟫ : ℂ)) *
          erratum1bMode m (WithLp.toLp 2 v)) =
      fun v : Fin 3 → ℝ ↦ ∏ i : Fin 3,
        Complex.exp (-(1 / 2 : ℂ) * (v i : ℂ) ^ 2 + (Complex.I * (η i : ℂ)) * (v i : ℂ)) := by
    ext v
    rw [Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add]
    simp only [erratum1bMode_apply, erratum1bPlaneWave, stdGauss3_apply,
      ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
      sq_abs, ← Complex.exp_add]
    have hin1 : ⟪ξ, WithLp.toLp 2 v⟫ = v 0 * ξ 0 + v 1 * ξ 1 + v 2 * ξ 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three]
    have hin2 : ⟪erratum1bV, WithLp.toLp 2 v⟫ = v 0 + v 1 + v 2 := by
      simp [erratum1bV, PiLp.inner_apply, Fin.sum_univ_three]
    rw [hin1, hin2]; congr 1; push_cast [η]; ring
  rw [hprod, integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin 3) (t : ℝ) ↦
      Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * (η i : ℂ)) * (t : ℂ)))]
  have h1d (i : Fin 3) :
      (∫ t : ℝ, Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * (η i : ℂ)) * (t : ℂ))) =
        ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((η i : ℂ) ^ 2 / 2)) := by
    have hq := integral_cexp_quadratic (b := -(1 / 2 : ℂ)) (by norm_num)
      (Complex.I * (η i : ℂ)) 0
    simp only [add_zero, neg_neg] at hq
    rw [hq]; congr 1
    · congr 1; ring
    · congr 1
      have hsq : (Complex.I * (η i : ℂ)) ^ 2 = -(η i : ℂ) ^ 2 := by
        calc (Complex.I * (η i : ℂ)) ^ 2 = Complex.I ^ 2 * (η i : ℂ) ^ 2 := by ring
          _ = -(η i : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      rw [hsq]; ring
  simp_rw [h1d, Fin.prod_univ_three]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hpow3 :
      ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
        (((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) * ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ))) =
      (2 * Real.pi : ℂ) ^ ((3 : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ h2pi_ne, ← Complex.cpow_add _ _ h2pi_ne]; congr 1; norm_num
  have hcancel :
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) ^ ((3 : ℂ) / 2)) = 1 := by
    have hr : (2 * Real.pi : ℂ) ^ ((3 : ℂ) / 2) =
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    rw [hr]; exact_mod_cast (by
      rw [← Real.rpow_add (by positivity), show -(3 : ℝ) / 2 + (3 : ℝ) / 2 = 0 by ring,
        Real.rpow_zero] : (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ ((3 : ℝ) / 2) = 1)
  have hnorm_eta : ‖ξ + erratum1bR m • erratum1bV‖ ^ 2 = η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [η, erratum1bV, Real.norm_eq_abs, sq_abs]
  calc (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((η 0 : ℂ) ^ 2 / 2)) *
          (((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((η 1 : ℂ) ^ 2 / 2)))) *
          (((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((η 2 : ℂ) ^ 2 / 2))))
      = ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
            (((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) * ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ))))) *
          (Complex.exp (-((η 0 : ℂ) ^ 2 / 2)) *
            (Complex.exp (-((η 1 : ℂ) ^ 2 / 2)) *
              Complex.exp (-((η 2 : ℂ) ^ 2 / 2)))) := by ring
    _ = 1 * Complex.exp
          (-((η 0 : ℂ) ^ 2 / 2) + (-((η 1 : ℂ) ^ 2 / 2) + -((η 2 : ℂ) ^ 2 / 2))) := by
          rw [hpow3, hcancel, ← Complex.exp_add, ← Complex.exp_add]
    _ = ((Real.exp (-(1 / 2 : ℝ) * ‖ξ + erratum1bR m • erratum1bV‖ ^ 2) : ℝ) : ℂ) := by
          rw [one_mul, hnorm_eta, Complex.ofReal_exp]; congr 1; push_cast; ring

private lemma integral_norm_erratum1bTerm_le (m : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ‖(erratum1bC m • erratum1bMode m) x‖ ≤
      2 * (SchwartzMap.seminorm ℝ 0 0 (erratum1bC m • erratum1bMode m) +
        SchwartzMap.seminorm ℝ 4 0 (erratum1bC m • erratum1bMode m)) *
        ∫ x : EuclideanSpace ℝ (Fin 3), (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ)) := by
  let f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := erratum1bC m • erratum1bMode m
  let K : ℝ := 2 * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 4 0 f)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ))) :=
    (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 3)) (μ := volume)
      (r := 4) (by rw [finrank_euclideanSpace_fin]; norm_num)).congr
      (Eventually.of_forall fun _ ↦ by norm_num)
  have hpt (x : EuclideanSpace ℝ (Fin 3)) : ‖f x‖ ≤ K * (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ)) := by
    have h1 : (1 + ‖x‖ ^ 2) ^ 2 * ‖f x‖ ≤ K := by
      have h0 : ‖f x‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := SchwartzMap.norm_le_seminorm ℝ f x
      have h4 : ‖x‖ ^ 4 * ‖f x‖ ≤ SchwartzMap.seminorm ℝ 4 0 f := by
        simpa using SchwartzMap.le_seminorm ℝ 4 0 f x
      have hsq : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 4) := by nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
      calc (1 + ‖x‖ ^ 2) ^ 2 * ‖f x‖
          ≤ 2 * (1 + ‖x‖ ^ 4) * ‖f x‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg (f x))
        _ = 2 * (‖f x‖ + ‖x‖ ^ 4 * ‖f x‖) := by ring
        _ ≤ K := by dsimp only [K]; linarith
    have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (2 : ℝ) := by positivity
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_ofNat]
    linarith
  exact (integral_mono f.integrable.norm (hint.const_mul K) hpt).trans_eq (integral_const_mul _ _)

private lemma summable_integral_norm_erratum1bTerm :
    Summable (fun m : ℕ ↦
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖(erratum1bC m • erratum1bMode m) x‖) := by
  let I : ℝ := ∫ x : EuclideanSpace ℝ (Fin 3), (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ))
  exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    integral_norm_erratum1bTerm_le
    ((((summable_erratum1b_seminorm 0 0).add
      (summable_erratum1b_seminorm 4 0)).mul_left 2).mul_right I)

private lemma unitaryFourierInv_erratum1bAmplitude (ξ : EuclideanSpace ℝ (Fin 3)) :
    unitaryFourierInvCLM _ erratum1bAmplitude ξ =
      ∑' m : ℕ, ((erratum1bC m *
        Real.exp (-(1 / 2 : ℝ) * ‖ξ + erratum1bR m • erratum1bV‖ ^ 2) : ℝ) : ℂ) := by
  rw [unitaryFourierInvCLM_apply, unitaryFourierInv_def, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, Complex.real_smul]
  have hF_int (m : ℕ) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (erratum1bC m • erratum1bMode m) x) := by
    refine (erratum1bC m • erratum1bMode m).integrable.norm.mono'
      ((Complex.continuous_exp.comp (by fun_prop)).mul
        (erratum1bC m • erratum1bMode m).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hexp1 : ‖Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [norm_mul, hexp1, one_mul]
  have hF_sum :
      Summable (fun m : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
        ‖Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (erratum1bC m • erratum1bMode m) x‖) := by
    refine summable_integral_norm_erratum1bTerm.congr fun m ↦ integral_congr_ae ?_
    filter_upwards with x
    have hexp1 : ‖Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [norm_mul, hexp1, one_mul]
  have hser (x : EuclideanSpace ℝ (Fin 3)) :
      Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * erratum1bAmplitude x =
        ∑' m : ℕ,
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (erratum1bC m • erratum1bMode m) x := by
    rw [erratum1bAmplitude_apply]
    have hs : Summable (fun m : ℕ ↦ (erratum1bC m • erratum1bMode m) x) :=
      (summable_erratum1b_seminorm 0 0).of_norm_bounded
        (fun m ↦ SchwartzMap.norm_le_seminorm ℝ _ x)
    exact (Summable.tsum_mul_left _ hs).symm
  have hsum_int :
      Summable (fun m : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (erratum1bC m • erratum1bMode m) x) :=
    hF_sum.of_norm_bounded fun m ↦ norm_integral_le_integral_norm _
  simp_rw [hser]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← hsum_int.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hsm : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (erratum1bC m • erratum1bMode m) x) =
      fun x ↦ (erratum1bC m : ℂ) *
        (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * erratum1bMode m x) := by
    ext x; simp [smul_apply]; ring
  rw [hsm, integral_const_mul]
  have hm := unitaryFourierInv_erratum1bMode m ξ
  rw [unitaryFourierInvCLM_apply, unitaryFourierInv_def, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, Complex.real_smul] at hm
  calc (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        ((erratum1bC m : ℂ) * ∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * erratum1bMode m x)
      = (erratum1bC m : ℂ) * ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ x : EuclideanSpace ℝ (Fin 3),
            Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * erratum1bMode m x) := by ring
    _ = _ := by rw [hm, Complex.ofReal_mul]

private lemma integral_quadPoly_mul_unitaryFourierInv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        (-Complex.I * (1 / 2 : ℂ) * (⟪Matrix.toEuclideanLin B ξ, ξ⟫ : ℂ)) ^ k *
          unitaryFourierInvCLM _ a ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (quadDiffOp B)^[k] a 0 := by
  have hinv := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ f 0)
    (unitaryFourierCLM_unitaryFourierInvCLM ((quadDiffOp B)^[k] a))
  rw [unitaryFourierCLM_apply, unitaryFourier_euclideanSpace_apply] at hinv
  have h0 : ∫ ξ : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (⟪ξ, 0⟫ : ℂ)) *
        unitaryFourierInvCLM (EuclideanSpace ℝ (Fin n)) ((quadDiffOp B)^[k] a) ξ =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (-Complex.I * (1 / 2 : ℂ) * (⟪Matrix.toEuclideanLin B ξ, ξ⟫ : ℂ)) ^ k *
          unitaryFourierInvCLM _ a ξ :=
    integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only
      rw [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        unitaryFourierInvCLM_iterate_quadDiffOp])
  rw [h0, Complex.real_smul] at hinv
  have hcancel : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by
      rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
        Real.rpow_zero] : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1)
  calc _ = (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * _) := by rw [← mul_assoc, hcancel, one_mul]
    _ = _ := by rw [hinv]

private noncomputable def erratum1bKappa : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-1 / 8) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))

private lemma erratum1bKappa_pos : 0 < erratum1bKappa := by
  have hball : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) :=
    Metric.measure_ball_pos volume _ (by norm_num)
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) ≠ ⊤ :=
    Metric.isBounded_ball.measure_lt_top.ne
  have hreal : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) :=
    ENNReal.toReal_pos hball.ne' hfin
  unfold erratum1bKappa; positivity

private lemma lower_bound_iterate_quadDiffOp_erratum1bAmplitude (m : ℕ) :
    erratum1bKappa * (146 / 100 : ℝ) ^ (erratum1bN m) * erratum1bR m ^ (erratum1bN m) ≤
      ‖(quadDiffOp (1 : Matrix (Fin 3) (Fin 3) ℝ))^[erratum1bN m] erratum1bAmplitude 0‖ := by
  let N := erratum1bN m; let R := erratum1bR m
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun ξ ↦ ‖ξ‖ ^ (2 * N) * ∑' k : ℕ,
    erratum1bC k * Real.exp (-(1 / 2 : ℝ) * ‖ξ + erratum1bR k • erratum1bV‖ ^ 2)
  have hf_nn (ξ : EuclideanSpace ℝ (Fin 3)) : 0 ≤ f ξ :=
    mul_nonneg (by positivity)
      (tsum_nonneg fun k ↦ mul_nonneg (erratum1bC_pos k).le (Real.exp_pos _).le)
  have hintegrand (ξ : EuclideanSpace ℝ (Fin 3)) :
      (-Complex.I * (1 / 2 : ℂ) *
        (⟪Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) ξ, ξ⟫ : ℂ)) ^ N *
        unitaryFourierInvCLM _ erratum1bAmplitude ξ =
      ((-Complex.I * (1 / 2 : ℂ)) ^ N) * ((f ξ : ℝ) : ℂ) := by
    have hin : ⟪Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) ξ, ξ⟫ = ‖ξ‖ ^ 2 := by
      simp [Matrix.toEuclideanLin]
    rw [hin, unitaryFourierInv_erratum1bAmplitude, ← Complex.ofReal_tsum]
    push_cast [f]; rw [mul_pow]; ring
  have hf_int : Integrable f := by
    have hintC : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ((-Complex.I * (1 / 2 : ℂ)) ^ N) * ((f ξ : ℝ) : ℂ)) :=
      (unitaryFourierInvCLM (EuclideanSpace ℝ (Fin 3))
        ((quadDiffOp (1 : Matrix (Fin 3) (Fin 3) ℝ))^[N] erratum1bAmplitude)).integrable.congr
        (Eventually.of_forall fun ξ ↦ by
          rw [unitaryFourierInvCLM_iterate_quadDiffOp, hintegrand])
    simpa [Complex.norm_real, Real.norm_of_nonneg (hf_nn _)] using
      (hintC.norm.const_mul ((2 : ℝ) ^ N)).congr (Eventually.of_forall fun ξ ↦ by
        simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hf_nn ξ)])
  have hfour := integral_quadPoly_mul_unitaryFourierInv (1 : Matrix (Fin 3) (Fin 3) ℝ) N
    erratum1bAmplitude
  simp_rw [hintegrand] at hfour
  rw [integral_const_mul, show (∫ a : EuclideanSpace ℝ (Fin 3), (f a : ℂ)) =
    Complex.ofRealCLM (∫ a, f a) from Complex.ofRealCLM.integral_comp_comm hf_int,
    Complex.ofRealCLM_apply] at hfour
  have hnorm_four := congrArg norm hfour
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg hf_nn),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    norm_pow, show ‖-Complex.I * (1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by simp] at hnorm_four
  let s : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball (-R • erratum1bV) (1 / 2)
  have hball_pt (ξ : EuclideanSpace ℝ (Fin 3)) (hξ : ξ ∈ s) :
      Real.exp (-1 / 8) * ((146 / 100 : ℝ) * 2) ^ N * R ^ (2 * N) * erratum1bC m ≤ f ξ := by
    have hdist : ‖ξ + R • erratum1bV‖ < 1 / 2 := by
      simpa [s, dist_eq_norm, sub_neg_eq_add] using hξ
    have hexp_ge : Real.exp (-1 / 8) ≤ Real.exp (-(1 / 2 : ℝ) * ‖ξ + R • erratum1bV‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (ξ + R • erratum1bV)])
    have hV_norm : ‖erratum1bV‖ = √3 := by
      rw [EuclideanSpace.norm_eq, show ∑ i : Fin 3, ‖erratum1bV i‖ ^ 2 = 3 by simp [erratum1bV]]
    have hsqrt3 : (172 / 100 : ℝ) ≤ √3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hR50 : (50 : ℝ) ≤ R := by
      have : (2 : ℝ) ^ 16 ≤ R := pow_le_pow_right₀ (by norm_num) (erratum1bP_ge_sixteen m)
      linarith [show (50 : ℝ) ≤ (2 : ℝ) ^ 16 by norm_num]
    have hξ_ge : (171 / 100 : ℝ) * R ≤ ‖ξ‖ := by
      have htri : ‖R • erratum1bV‖ ≤ ‖ξ‖ + ‖ξ + R • erratum1bV‖ := by
        calc ‖R • erratum1bV‖ = ‖(ξ + R • erratum1bV) - ξ‖ := by simp
          _ ≤ ‖ξ + R • erratum1bV‖ + ‖ξ‖ := norm_sub_le _ _
          _ = ‖ξ‖ + ‖ξ + R • erratum1bV‖ := add_comm _ _
      rw [norm_smul, Real.norm_of_nonneg (erratum1bR_pos m).le, hV_norm] at htri
      nlinarith [erratum1bR_pos m]
    have hpow_ge : ((146 / 100 : ℝ) * 2) ^ N * R ^ (2 * N) ≤ ‖ξ‖ ^ (2 * N) := by
      have hsq : (146 / 100 : ℝ) * 2 * R ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [erratum1bR_pos m]
      calc ((146 / 100 : ℝ) * 2) ^ N * R ^ (2 * N)
          = ((146 / 100 : ℝ) * 2 * R ^ 2) ^ N := by
            rw [mul_pow ((146 / 100 : ℝ) * 2) (R ^ 2) N, ← pow_mul R 2 N]
        _ ≤ (‖ξ‖ ^ 2) ^ N := pow_le_pow_left₀ (by positivity) hsq N
        _ = ‖ξ‖ ^ (2 * N) := by rw [← pow_mul, mul_comm 2 N]
    have hsum_ge : erratum1bC m * Real.exp (-(1 / 2 : ℝ) * ‖ξ + R • erratum1bV‖ ^ 2) ≤ ∑' k : ℕ,
        erratum1bC k * Real.exp (-(1 / 2 : ℝ) * ‖ξ + erratum1bR k • erratum1bV‖ ^ 2) := by
      have hsum_k : Summable (fun k : ℕ ↦
          erratum1bC k * Real.exp (-(1 / 2 : ℝ) * ‖ξ + erratum1bR k • erratum1bV‖ ^ 2)) :=
        (summable_erratum1b_seminorm 0 0).of_nonneg_of_le
          (fun k ↦ mul_nonneg (erratum1bC_pos k).le (Real.exp_pos _).le) fun k ↦ by
            have hexp1 : Real.exp (-(1 / 2 : ℝ) * ‖ξ + erratum1bR k • erratum1bV‖ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ + erratum1bR k • erratum1bV‖])
            have h0 : (1 : ℝ) ≤ SchwartzMap.seminorm ℝ 0 0 (erratum1bMode k) := by
              simpa [erratum1bMode_apply, erratum1bPlaneWave, stdGauss3_apply] using
                SchwartzMap.norm_le_seminorm ℝ (erratum1bMode k) 0
            rw [seminorm_smul_erratum1bMode]
            exact (mul_le_mul_of_nonneg_left hexp1 (erratum1bC_pos k).le).trans
              (mul_le_mul_of_nonneg_left h0 (erratum1bC_pos k).le)
      exact hsum_k.le_tsum m (fun k _ ↦ mul_nonneg (erratum1bC_pos k).le (Real.exp_pos _).le)
    have hCm_pos := erratum1bC_pos m; have hR_pos := erratum1bR_pos m
    calc Real.exp (-1 / 8) * ((146 / 100 : ℝ) * 2) ^ N * R ^ (2 * N) * erratum1bC m
        = (((146 / 100 : ℝ) * 2) ^ N * R ^ (2 * N)) *
            (erratum1bC m * Real.exp (-1 / 8)) := by ring
      _ ≤ ‖ξ‖ ^ (2 * N) * (∑' k : ℕ,
            erratum1bC k * Real.exp (-(1 / 2 : ℝ) * ‖ξ + erratum1bR k • erratum1bV‖ ^ 2)) :=
          mul_le_mul hpow_ge (hsum_ge.trans' (mul_le_mul_of_nonneg_left hexp_ge hCm_pos.le))
            (by positivity) (by positivity)
      _ = f ξ := rfl
  have hs_vol : volume.real s =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) := by
    simp [s, Measure.real]
  have hint_ge : Real.exp (-1 / 8) * ((146 / 100 : ℝ) * 2) ^ N * R ^ (2 * N) * erratum1bC m *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) ≤ ∫ ξ, f ξ := by
    calc _ = ∫ _ξ in s,
              Real.exp (-1 / 8) * ((146 / 100 : ℝ) * 2) ^ N * R ^ (2 * N) * erratum1bC m := by
            rw [setIntegral_const, smul_eq_mul, hs_vol]; ring
      _ ≤ ∫ ξ in s, f ξ := setIntegral_mono_on
            (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
            hf_int.integrableOn Metric.isOpen_ball.measurableSet hball_pt
      _ ≤ ∫ ξ, f ξ := setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
  have hCR_cancel : R ^ (2 * N) * erratum1bC m = R ^ N := by
    dsimp only [erratum1bC, R, N]
    rw [two_mul, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (erratum1bR_pos m).ne'),
      mul_one]
  rw [Nat.cast_ofNat] at hnorm_four
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ ((3 : ℝ) / 2))
  rw [← hnorm_four]
  have hprod_eq : (2 * Real.pi) ^ ((3 : ℝ) / 2) *
        (erratum1bKappa * (146 / 100 : ℝ) ^ N * R ^ N) =
      (1 / 2 : ℝ) ^ N * (Real.exp (-1 / 8) * ((146 / 100 : ℝ) * 2) ^ N * R ^ (2 * N) *
        erratum1bC m * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))) := by
    have hhalf_pow : (1 / 2 : ℝ) ^ N * ((146 / 100 : ℝ) * 2) ^ N = (146 / 100 : ℝ) ^ N := by
      rw [← mul_pow]; congr 1; ring
    have h2pi : (2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    rw [← hCR_cancel, erratum1bKappa, ← hhalf_pow]
    calc _ = ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
              Real.exp (-1 / 8) *
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) *
              (((1 / 2 : ℝ) ^ N * ((146 / 100 : ℝ) * 2) ^ N) *
                (R ^ (2 * N) * erratum1bC m)) := by ring
      _ = _ := by rw [h2pi]; ring
  rw [hprod_eq]; exact mul_le_mul_of_nonneg_left hint_ge (by positivity)

private lemma gauss1D_iteratedDeriv_pt_bound (s : ℕ) (t : ℝ) :
    ‖iteratedDeriv s (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t‖ ≤
      ((Polynomial.aeval t (Polynomial.hermite s)) ^ 2 + 1) * Real.exp (-(t ^ 2 / 2)) := by
  rw [iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.exp_pos _)]
  nlinarith [sq_abs (Polynomial.aeval t (Polynomial.hermite s)),
    sq_nonneg (|Polynomial.aeval t (Polynomial.hermite s)| - 1), Real.exp_pos (-(t ^ 2 / 2))]

private lemma integrable_norm_iteratedDeriv_gauss1D (s : ℕ) :
    Integrable (fun t : ℝ ↦ ‖iteratedDeriv s (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t‖) := by
  have hint1 : Integrable (fun t : ℝ ↦
      (Polynomial.aeval t (Polynomial.hermite s)) ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
    simpa [sq] using
      TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite s * Polynomial.hermite s)
  have hint2 : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Eventually.of_forall fun t ↦ congrArg Real.exp (by ring))
  have hsm_g : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) :=
    Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)
  refine (hint1.add hint2).mono'
    ((hsm_g.continuous_iteratedDeriv s (by exact_mod_cast le_top)).norm).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (gauss1D_iteratedDeriv_pt_bound s t).trans_eq (by dsimp only [Pi.add_apply]; ring)

private lemma integral_norm_iteratedDeriv_gauss1D (s : ℕ) :
    ∫ t : ℝ, ‖iteratedDeriv s (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t‖ ≤
      2 * √(2 * Real.pi) * (s.factorial : ℝ) := by
  have hint1 : Integrable (fun t : ℝ ↦
      (Polynomial.aeval t (Polynomial.hermite s)) ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
    simpa [sq] using
      TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite s * Polynomial.hermite s)
  have hint2 : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Eventually.of_forall fun t ↦ congrArg Real.exp (by ring))
  calc ∫ t : ℝ, ‖iteratedDeriv s (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t‖
      ≤ ∫ t : ℝ, ((Polynomial.aeval t (Polynomial.hermite s)) ^ 2 + 1) *
          Real.exp (-(t ^ 2 / 2)) :=
        integral_mono (integrable_norm_iteratedDeriv_gauss1D s)
          ((hint1.add hint2).congr
            (Eventually.of_forall fun t ↦ by dsimp only [Pi.add_apply]; ring))
          (gauss1D_iteratedDeriv_pt_bound s)
    _ = (∫ t : ℝ, (Polynomial.aeval t (Polynomial.hermite s)) ^ 2 * Real.exp (-(t ^ 2 / 2))) +
          ∫ t : ℝ, Real.exp (-(t ^ 2 / 2)) := by
        rw [← integral_add hint1 hint2]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    _ = (s.factorial : ℝ) * √(2 * Real.pi) + √(2 * Real.pi) := by
        have horth := TauCeti.integral_hermite_mul_hermite_mul_gaussian s s
        simp only [↓reduceIte, ← sq] at horth
        have hgauss : ∫ t : ℝ, Real.exp (-(t ^ 2 / 2)) = √(2 * Real.pi) := by
          have hg := integral_gaussian (1 / 2 : ℝ)
          rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at hg
          rw [← hg]
          exact integral_congr_ae (Eventually.of_forall fun t ↦ congrArg Real.exp (by ring))
        rw [horth, hgauss]
    _ ≤ 2 * √(2 * Real.pi) * (s.factorial : ℝ) := by
        have hfac : (1 : ℝ) ≤ (s.factorial : ℝ) := Nat.one_le_cast.mpr s.factorial_pos
        nlinarith [Real.sqrt_nonneg (2 * Real.pi)]

private noncomputable def erratum1bMode1D (R : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((R : ℂ) * (t : ℂ))) * ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)

private lemma iteratedDeriv_cexp_I_mul_real (R : ℝ) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ Complex.exp (Complex.I * ((R : ℂ) * (y : ℂ)))) t =
      (Complex.I * (R : ℂ)) ^ j * Complex.exp (Complex.I * ((R : ℂ) * (t : ℂ))) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    have hfun : deriv (fun y : ℝ ↦ Complex.exp (Complex.I * ((R : ℂ) * (y : ℂ)))) =
        fun y : ℝ ↦ (Complex.I * (R : ℂ)) * Complex.exp (Complex.I * ((R : ℂ) * (y : ℂ))) := by
      ext y
      have hd : HasDerivAt (fun u : ℝ ↦ Complex.I * ((R : ℂ) * (u : ℂ)))
          (Complex.I * (R : ℂ)) y := by
        simpa using
          ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (R : ℂ)).const_mul Complex.I
      simpa [mul_comm] using hd.cexp.deriv
    rw [hfun]
    have hsm : ContDiffAt ℝ j
        (fun y : ℝ ↦ Complex.exp (Complex.I * ((R : ℂ) * (y : ℂ)))) t :=
      ((Complex.contDiff_exp.comp
        (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff))).of_le
        (by exact_mod_cast le_top)).contDiffAt
    change iteratedDeriv j ((Complex.I * (R : ℂ)) •
      fun y : ℝ ↦ Complex.exp (Complex.I * ((R : ℂ) * (y : ℂ)))) t = _
    rw [iteratedDeriv_const_smul hsm, smul_eq_mul, ih t, pow_succ]; ring

private lemma integral_norm_iteratedDeriv_mode1D {m r : ℕ} (hm : 1 ≤ m)
    (hr : r ≤ 2 * erratum1bN m + 8) (k : ℕ) :
    ∫ t : ℝ, ‖iteratedDeriv r (erratum1bMode1D (erratum1bR k)) t‖ ≤
      2 * √(2 * Real.pi) * ((2 * erratum1bN m + 8 : ℕ) + 1 : ℝ) *
        (if k < m then erratum1bR m ^ (1 / 4 : ℝ) else erratum1bR k) ^ r := by
  let M : ℕ := 2 * erratum1bN m + 8
  let R := erratum1bR k
  let B : ℝ := if k < m then erratum1bR m ^ (1 / 4 : ℝ) else R
  have hB_pos : 0 < B := by
    dsimp only [B]; split_ifs
    · exact Real.rpow_pos_of_pos (erratum1bR_pos m) _
    · exact erratum1bR_pos k
  have hM_le_B : (M : ℝ) ≤ B := by
    have h1 := (erratum1b_poly_lt_rpow_quarter hm).le
    dsimp only [B, M]; split_ifs
    · exact h1
    · have hpow : erratum1bR m ^ (1 / 4 : ℝ) ≤ erratum1bR m ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (erratum1bR_gt_one m).le (by norm_num)
      rw [Real.rpow_one] at hpow
      exact h1.trans (hpow.trans (erratum1bR_mono (by omega)))
  have hR_le_B : R ≤ B := by
    dsimp only [B]; split_ifs with hkm
    · have hRk : R ≤ erratum1bR (m - 1) := erratum1bR_mono (by omega)
      have hstep : erratum1bR m = erratum1bR (m - 1) ^ 4 := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, erratum1bR_succ]
      have hrpow : erratum1bR m ^ (1 / 4 : ℝ) = erratum1bR (m - 1) := by
        rw [hstep, ← Real.rpow_natCast (erratum1bR (m - 1)) 4,
          ← Real.rpow_mul (erratum1bR_pos _).le]
        norm_num
      rw [hrpow]; exact hRk
    · exact le_rfl
  have hsm_pw : ContDiff ℝ ∞ (fun y : ℝ ↦ Complex.exp (Complex.I * ((R : ℂ) * (y : ℂ)))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hsm_g : ContDiff ℝ ∞ (fun y : ℝ ↦ ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg))
  have hleib (t : ℝ) : ‖iteratedDeriv r (erratum1bMode1D R) t‖ ≤ ∑ s ∈ Finset.range (r + 1),
      (r.choose s : ℝ) * R ^ (r - s) *
        ‖iteratedDeriv s (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t‖ := by
    rw [show erratum1bMode1D R = (fun y : ℝ ↦ ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ)) *
        (fun y : ℝ ↦ Complex.exp (Complex.I * ((R : ℂ) * (y : ℂ)))) by
      ext y; simp [erratum1bMode1D, mul_comm],
      iteratedDeriv_mul (hsm_g.of_le (by exact_mod_cast le_top)).contDiffAt
        (hsm_pw.of_le (by exact_mod_cast le_top)).contDiffAt]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    have hofReal : iteratedDeriv s (fun y : ℝ ↦ ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ)) t =
        Complex.ofRealCLM (iteratedDeriv s (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t) :=
      Complex.ofRealCLM.iteratedDeriv_comp_left
        ((Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)).of_le
          (by exact_mod_cast le_top)).contDiffAt le_rfl
    have hIR : ‖Complex.I * (R : ℂ)‖ = R := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (erratum1bR_pos k).le]
    rw [norm_mul, norm_mul, Complex.norm_natCast, hofReal, Complex.ofRealCLM_apply,
      Complex.norm_real, iteratedDeriv_cexp_I_mul_real, norm_mul, norm_pow, hIR,
      show ‖Complex.exp (Complex.I * ((R : ℂ) * (t : ℂ)))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
    exact le_of_eq (by ring)
  have hint_lhs : Integrable (fun t : ℝ ↦ ‖iteratedDeriv r (erratum1bMode1D R) t‖) :=
    (integrable_finsetSum _ fun s _ ↦
      (integrable_norm_iteratedDeriv_gauss1D s).const_mul _).mono'
      (((hsm_pw.mul hsm_g).continuous_iteratedDeriv r
        (by exact_mod_cast le_top)).norm).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hleib t)
  calc ∫ t : ℝ, ‖iteratedDeriv r (erratum1bMode1D R) t‖
      ≤ ∫ t : ℝ, ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * R ^ (r - s) *
          ‖iteratedDeriv s (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t‖ :=
        integral_mono hint_lhs (integrable_finsetSum _ fun s _ ↦
          (integrable_norm_iteratedDeriv_gauss1D s).const_mul _) hleib
    _ = ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) * R ^ (r - s) *
          ∫ t : ℝ, ‖iteratedDeriv s (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t‖ := by
        rw [integral_finsetSum _ fun s _ ↦ (integrable_norm_iteratedDeriv_gauss1D s).const_mul _]
        exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
    _ ≤ ∑ s ∈ Finset.range (r + 1), 2 * √(2 * Real.pi) * B ^ r := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hR0 : 0 ≤ R := (erratum1bR_pos k).le
        have hchoose : (r.choose s : ℝ) * (s.factorial : ℝ) ≤ B ^ s := by
          have hnat : r.choose s * s.factorial ≤ r ^ s := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow r s
          have hcast : ((r.choose s * s.factorial : ℕ) : ℝ) ≤ (r : ℝ) ^ s :=
            by exact_mod_cast hnat
          push_cast at hcast
          exact hcast.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
            ((Nat.cast_le.mpr hr).trans hM_le_B) s)
        have hpow_rs : B ^ s * R ^ (r - s) ≤ B ^ r := by
          calc B ^ s * R ^ (r - s) ≤ B ^ s * B ^ (r - s) := by gcongr
            _ = B ^ r := by rw [← pow_add, Nat.add_sub_of_le hsr]
        calc (r.choose s : ℝ) * R ^ (r - s) *
              ∫ t : ℝ, ‖iteratedDeriv s (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t‖
            ≤ (r.choose s : ℝ) * R ^ (r - s) * (2 * √(2 * Real.pi) * (s.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (integral_norm_iteratedDeriv_gauss1D s) (by positivity)
          _ = 2 * √(2 * Real.pi) *
              (((r.choose s : ℝ) * (s.factorial : ℝ)) * R ^ (r - s)) := by ring
          _ ≤ 2 * √(2 * Real.pi) * (B ^ s * R ^ (r - s)) := by gcongr
          _ ≤ 2 * √(2 * Real.pi) * B ^ r := by gcongr
    _ ≤ 2 * √(2 * Real.pi) * ((M : ℝ) + 1) * B ^ r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
        have hrM : (r : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hr
        linarith [mul_le_mul_of_nonneg_right hrM (by positivity : 0 ≤ 2 * √(2 * Real.pi) * B ^ r)]

private lemma coordinateDeriv_prod_finThree {f₀ f₁ f₂ : ℝ → ℂ}
    (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) :
    ∀ (w : List (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)),
      TauCeti.coordinateDeriv w
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) x =
        iteratedDeriv (w.count 0) f₀ (x 0) *
          iteratedDeriv (w.count 1) f₁ (x 1) * iteratedDeriv (w.count 2) f₂ (x 2)
  | [], x => by simp [TauCeti.coordinateDeriv_nil]
  | j :: ws, x => by
    rw [TauCeti.coordinateDeriv_cons, funext (coordinateDeriv_prod_finThree hf₀ hf₁ hf₂ ws)]
    let g₀ := iteratedDeriv (ws.count 0) f₀
    let g₁ := iteratedDeriv (ws.count 1) f₁
    let g₂ := iteratedDeriv (ws.count 2) f₂
    have hg₀ : DifferentiableAt ℝ g₀ (x 0) :=
      (hf₀.of_le (by exact_mod_cast le_top)).differentiable_iteratedDeriv' (ws.count 0) (x 0)
    have hg₁ : DifferentiableAt ℝ g₁ (x 1) :=
      (hf₁.of_le (by exact_mod_cast le_top)).differentiable_iteratedDeriv' (ws.count 1) (x 1)
    have hg₂ : DifferentiableAt ℝ g₂ (x 2) :=
      (hf₂.of_le (by exact_mod_cast le_top)).differentiable_iteratedDeriv' (ws.count 2) (x 2)
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g₀ (y 0) * g₁ (y 1) * g₂ (y 2))
        _ x :=
      (((hg₀.hasDerivAt.hasFDerivAt.comp x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).mul
        (hg₁.hasDerivAt.hasFDerivAt.comp x
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt)).mul
        (hg₂.hasDerivAt.hasFDerivAt.comp x
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt))
    rw [hd.fderiv]
    fin_cases j <;> simp [g₀, g₁, g₂, EuclideanSpace.proj, iteratedDeriv_succ] <;> ring

private lemma integral_norm_partialDeriv_erratum1bMode_eq (k : ℕ) (α : Fin 3 → ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin 3), ‖partialDeriv α (erratum1bMode k) x‖) =
      ∏ j : Fin 3, ∫ t : ℝ, ‖iteratedDeriv (α j) (erratum1bMode1D (erratum1bR k)) t‖ := by
  have hsm1D : ContDiff ℝ ∞ (erratum1bMode1D (erratum1bR k)) :=
    (Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul
      Complex.ofRealCLM.contDiff))).mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)))
  have hprod_fn : (erratum1bMode k : EuclideanSpace ℝ (Fin 3) → ℂ) = fun x ↦
      erratum1bMode1D (erratum1bR k) (x 0) * erratum1bMode1D (erratum1bR k) (x 1) *
        erratum1bMode1D (erratum1bR k) (x 2) := by
    ext x
    simp only [erratum1bMode_apply, erratum1bPlaneWave, stdGauss3_apply, erratum1bMode1D,
      erratum1bV, PiLp.inner_apply, Fin.sum_univ_three, ← Complex.ofReal_pow,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial,
      mul_one, Complex.ofReal_exp]
    repeat rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hcount (j : Fin 3) : (multiIndexWord α).count j = α j := by
    fin_cases j <;> simp [multiIndexWord_def, List.finRange_succ, List.finRange_zero,
      List.count_append, List.count_replicate]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have hpt (v : Fin 3 → ℝ) : ‖partialDeriv α (erratum1bMode k) (WithLp.toLp 2 v)‖ =
      ∏ j : Fin 3, ‖iteratedDeriv (α j) (erratum1bMode1D (erratum1bR k)) (v j)‖ := by
    rw [partialDeriv_def, hprod_fn, coordinateDeriv_prod_finThree hsm1D hsm1D hsm1D,
      hcount 0, hcount 1, hcount 2, Fin.prod_univ_three, norm_mul, norm_mul]
  simp_rw [hpt]
  exact integral_fintype_prod_volume_eq_prod
    (f := fun j t ↦ ‖iteratedDeriv (α j) (erratum1bMode1D (erratum1bR k)) t‖)

private lemma lintegral_enorm_partialDeriv_tsum_ne_top (α : Fin 3 → ℕ)
    (hsum : Summable (fun k : ℕ ↦
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖)) :
    (∑' k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin 3),
      ‖‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖‖ₑ) ≠ ⊤ := by
  have heq (k : ℕ) : (∫⁻ x : EuclideanSpace ℝ (Fin 3),
        ‖‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖‖ₑ) =
      ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 3),
        ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm
      (integrable_partialDeriv α (erratum1bC k • erratum1bMode k))]; simp
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum]
  exact ENNReal.ofReal_ne_top

private lemma ennreal_ofReal_tsum_le_of_nonneg {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ENNReal.ofReal (∑' k, g k) ≤ ∑' k, ENNReal.ofReal (g k) := by
  by_cases hs : Summable g
  · exact (ENNReal.ofReal_tsum_of_nonneg hg hs).le
  · simp [tsum_eq_zero_of_not_summable hs]

private lemma sum_integral_partialDeriv_erratum1bAmplitude_le {m : ℕ} (hm : 1 ≤ m) :
    (∑ α ∈ multiIndexLe 3 (2 * (erratum1bN m + 1 + 3)),
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖partialDeriv α erratum1bAmplitude x‖) ≤
      erratum1bR m ^ (erratum1bN m + 10) := by
  let M : ℕ := 2 * erratum1bN m + 8
  rw [show 2 * (erratum1bN m + 1 + 3) = M by dsimp [M]; omega]
  let P : ℝ := 2 * √(2 * Real.pi) * ((M : ℝ) + 1)
  have hP_pos : 0 < P := by positivity
  have hcard : (multiIndexLe 3 M).card ≤ (M + 1) ^ 3 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by simp : (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (M + 1)).card = (M + 1) ^ 3)
  have hP_le : P ≤ 6 * ((M : ℝ) + 1) := by
    have hsqrt : √(2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_le_four]⟩
    dsimp only [P]; nlinarith [show (0 : ℝ) ≤ (M : ℝ) + 1 by positivity]
  have hM1_le : (M : ℝ) + 1 ≤ erratum1bR m ^ (1 / 4 : ℝ) := by
    have h1 := erratum1b_poly_lt_rpow_quarter hm
    have hrpow : erratum1bR m ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (4 ^ (m + 1)) := by
      rw [erratum1bR, show erratum1bP m = 4 * 4 ^ (m + 1) by simp [erratum1bP, pow_succ'],
        pow_mul', ← Real.rpow_natCast ((2 : ℝ) ^ (4 ^ (m + 1))) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrpow] at h1 ⊢
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h1 : M < 2 ^ (4 ^ (m + 1)))
  have hpoly_le : 2 * P ^ 3 * ((M : ℝ) + 1) ^ 4 ≤ erratum1bR m ^ 2 := by
    have h2 : (432 : ℝ) ≤ erratum1bR m ^ (1 / 4 : ℝ) := by
      have := erratum1bP_ge_sixteen m
      have hM_ge : (3200 : ℝ) ≤ (M : ℝ) + 1 :=
        by exact_mod_cast (by simp [M, erratum1bN]; omega : 3200 ≤ M + 1)
      linarith
    calc 2 * P ^ 3 * ((M : ℝ) + 1) ^ 4
        ≤ 2 * (6 * ((M : ℝ) + 1)) ^ 3 * ((M : ℝ) + 1) ^ 4 := by gcongr
      _ = 432 * ((M : ℝ) + 1) ^ 7 := by ring
      _ ≤ (erratum1bR m ^ (1 / 4 : ℝ)) * (erratum1bR m ^ (1 / 4 : ℝ)) ^ 7 :=
          mul_le_mul h2 (pow_le_pow_left₀ (by positivity) hM1_le 7) (by positivity)
            (Real.rpow_nonneg (erratum1bR_pos m).le _)
      _ = (erratum1bR m ^ (1 / 4 : ℝ)) ^ 8 := by ring
      _ = erratum1bR m ^ 2 := by
          rw [← Real.rpow_natCast (erratum1bR m ^ (1 / 4 : ℝ)) 8,
            ← Real.rpow_mul (erratum1bR_pos m).le]; norm_num
  have hterm_int (α : Fin 3 → ℕ) (hα : α ∈ multiIndexLe 3 M) (k : ℕ) :
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖ ≤
        erratum1bC k * P ^ 3 *
          (if k < m then erratum1bR m ^ (1 / 4 : ℝ) else erratum1bR k) ^ multiIndexAbs α := by
    rw [mem_multiIndexLe] at hα
    have hsm : (fun x ↦ ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖) =
        fun x ↦ erratum1bC k * ‖partialDeriv α (erratum1bMode k) x‖ := by
      ext x
      rw [partialDeriv_eq_iteratedFDeriv α
          (((erratum1bC k • erratum1bMode k).smooth ⊤).of_le (by exact_mod_cast le_top)),
        partialDeriv_eq_iteratedFDeriv α
          (((erratum1bMode k).smooth ⊤).of_le (by exact_mod_cast le_top))]
      change ‖iteratedFDeriv ℝ _ ((erratum1bC k : ℂ) • (erratum1bMode k : _ → ℂ)) x _‖ = _
      rw [iteratedFDeriv_const_smul_apply
        (((erratum1bMode k).smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt,
        smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (erratum1bC_pos k).le]
    rw [hsm, integral_const_mul, integral_norm_partialDeriv_erratum1bMode_eq, Fin.prod_univ_three]
    let B := if k < m then erratum1bR m ^ (1 / 4 : ℝ) else erratum1bR k
    have hB_nn : 0 ≤ B := by
      dsimp only [B]; split_ifs
      exacts [Real.rpow_nonneg (erratum1bR_pos m).le _, (erratum1bR_pos k).le]
    have hj (j : Fin 3) :
        ∫ t : ℝ, ‖iteratedDeriv (α j) (erratum1bMode1D (erratum1bR k)) t‖ ≤ P * B ^ (α j) :=
      integral_norm_iteratedDeriv_mode1D hm
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hα) k
    have hprod :
        ((∫ t : ℝ, ‖iteratedDeriv (α 0) (erratum1bMode1D (erratum1bR k)) t‖) *
          ∫ t : ℝ, ‖iteratedDeriv (α 1) (erratum1bMode1D (erratum1bR k)) t‖) *
            ∫ t : ℝ, ‖iteratedDeriv (α 2) (erratum1bMode1D (erratum1bR k)) t‖ ≤
        P ^ 3 * B ^ multiIndexAbs α := by
      calc _ ≤ ((P * B ^ (α 0)) * (P * B ^ (α 1))) * (P * B ^ (α 2)) :=
            mul_le_mul (mul_le_mul (hj 0) (hj 1)
              (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)) (hj 2)
              (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
        _ = P ^ 3 * B ^ multiIndexAbs α := by
            rw [multiIndexAbs_def, Fin.sum_univ_three, pow_add, pow_add]; ring
    exact (mul_le_mul_of_nonneg_left hprod (erratum1bC_pos k).le).trans_eq (by ring)
  have hsum_k (α : Fin 3 → ℕ) (hα : α ∈ multiIndexLe 3 M) : Summable (fun k : ℕ ↦
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (hterm_int α hα) ((summable_nat_add_iff (M + 1)).mp ?_)
    have habs : multiIndexAbs α ≤ M := mem_multiIndexLe.mp hα
    have hmN : multiIndexAbs α + 1 ≤ erratum1bN (M + 1) := by
      have hp_ge : M + 1 ≤ erratum1bP (M + 1) := (by omega : M + 1 ≤ M + 3).trans
        (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      simp only [erratum1bN]; omega
    refine Summable.of_nonneg_of_le
      (fun j ↦ by
        have := (erratum1bC_pos (j + (M + 1))).le
        have hB0 : 0 ≤ (if j + (M + 1) < m then erratum1bR m ^ (1 / 4 : ℝ) else
            erratum1bR (j + (M + 1))) := by
          split_ifs
          exacts [Real.rpow_nonneg (erratum1bR_pos m).le _, (erratum1bR_pos _).le]
        positivity)
      (fun j ↦ ?_) (summable_geometric_two.mul_left (P ^ 3))
    have hnotlt : ¬ j + (M + 1) < m := by
      have hm_le_p : m ≤ erratum1bP m := (by omega : m ≤ m + 2).trans
        (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      simp only [M, erratum1bN]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt)]
    calc erratum1bC (j + (M + 1)) * P ^ 3 * erratum1bR (j + (M + 1)) ^ multiIndexAbs α
        = P ^ 3 * (erratum1bC (j + (M + 1)) *
            erratum1bR (j + (M + 1)) ^ multiIndexAbs α) := by ring
      _ ≤ P ^ 3 * (1 / 2 : ℝ) ^ j := by gcongr; exact erratum1bC_mul_rpow_le_half_pow hmN j
  have halpha_le (α : Fin 3 → ℕ) (hα : α ∈ multiIndexLe 3 M) :
      (∫ x : EuclideanSpace ℝ (Fin 3), ‖partialDeriv α erratum1bAmplitude x‖) ≤
        2 * ((M : ℝ) + 1) * P ^ 3 * erratum1bR m ^ (erratum1bN m + 8) := by
    have habs : multiIndexAbs α ≤ M := mem_multiIndexLe.mp hα
    have hpt (x : EuclideanSpace ℝ (Fin 3)) : ‖partialDeriv α erratum1bAmplitude x‖ ≤
        ∑' k : ℕ, ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖ := by
      rw [partialDeriv_eq_iteratedFDeriv α
        ((erratum1bAmplitude.smooth ⊤).of_le (by exact_mod_cast le_top))]
      let L := (multiIndexWord α).length
      have hiter := iteratedFDeriv_tsum_apply
        (fun k ↦ (erratum1bC k • erratum1bMode k).smooth ⊤)
        (fun j _ ↦ summable_erratum1b_seminorm 0 j)
        (fun j k y _ ↦ by
          simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
            (erratum1bC k • erratum1bMode k) j y) (k := L) le_top x
      have hsum_norm : Summable (fun k : ℕ ↦
          ‖iteratedFDeriv ℝ L (erratum1bC k • erratum1bMode k) x‖) :=
        (summable_erratum1b_seminorm 0 L).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
          simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
            (erratum1bC k • erratum1bMode k) L x
      let v : Fin L → EuclideanSpace ℝ (Fin 3) :=
        fun i ↦ EuclideanSpace.single ((multiIndexWord α).get i) 1
      change ‖iteratedFDeriv ℝ L (fun y ↦ ∑' k, (erratum1bC k • erratum1bMode k) y) x v‖ ≤ _
      rw [hiter, ContinuousMultilinearMap.tsum_eval hsum_norm.of_norm v]
      have hsum_eval : Summable (fun k : ℕ ↦
          ‖iteratedFDeriv ℝ L (erratum1bC k • erratum1bMode k) x v‖) :=
        hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
          (ContinuousMultilinearMap.le_opNorm _ _).trans (by simp [v])
      exact (norm_tsum_le_tsum_norm hsum_eval).trans_eq (tsum_congr fun k ↦ by
        rw [partialDeriv_eq_iteratedFDeriv α
          (((erratum1bC k • erratum1bMode k).smooth ⊤).of_le (by exact_mod_cast le_top))])
    have hmeas (k : ℕ) : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖) volume :=
      ((contDiff_partialDeriv
        ((erratum1bC k • erratum1bMode k).smooth ⊤) α).continuous.norm).aestronglyMeasurable
    have hlint := lintegral_enorm_partialDeriv_tsum_ne_top α (hsum_k α hα)
    have hint_tsum : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ∑' k : ℕ, ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖) := by
      refine ⟨AEStronglyMeasurable.tsum hmeas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      refine (le_of_le_of_eq ?_ (lintegral_tsum fun k ↦ (hmeas k).eNorm)).trans_lt hlint.lt_top
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
      exact (ennreal_ofReal_tsum_le_of_nonneg fun _ ↦ norm_nonneg _).trans_eq
        (tsum_congr fun k ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)])
    calc (∫ x : EuclideanSpace ℝ (Fin 3), ‖partialDeriv α erratum1bAmplitude x‖)
        ≤ ∫ x : EuclideanSpace ℝ (Fin 3),
            ∑' k : ℕ, ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖ :=
          integral_mono (integrable_partialDeriv α erratum1bAmplitude) hint_tsum hpt
      _ = ∑' k : ℕ, ∫ x : EuclideanSpace ℝ (Fin 3),
            ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖ := integral_tsum hmeas hlint
      _ = (∑ k ∈ Finset.range (m + 1), ∫ x : EuclideanSpace ℝ (Fin 3),
              ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖) +
          ∑' j : ℕ, ∫ x : EuclideanSpace ℝ (Fin 3),
            ‖partialDeriv α (erratum1bC (j + (m + 1)) • erratum1bMode (j + (m + 1))) x‖ :=
          ((hsum_k α hα).sum_add_tsum_nat_add (m + 1)).symm
      _ ≤ ((m + 1 : ℝ) * (P ^ 3 * erratum1bR m ^ (erratum1bN m + 8))) + (2 * P ^ 3) := by
          refine add_le_add ?_ ?_
          · have hfin (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
                (∫ x : EuclideanSpace ℝ (Fin 3),
                  ‖partialDeriv α (erratum1bC k • erratum1bMode k) x‖) ≤
                P ^ 3 * erratum1bR m ^ (erratum1bN m + 8) := by
              refine (hterm_int α hα k).trans ?_
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with hkm | hlt
              · subst k
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m))]
                have hpow : erratum1bR m ^ multiIndexAbs α ≤ erratum1bR m ^ M :=
                  pow_le_pow_right₀ (erratum1bR_gt_one m).le habs
                have hCR : erratum1bC m * erratum1bR m ^ M =
                    erratum1bR m ^ (erratum1bN m + 8) := by
                  have hRne : erratum1bR m ≠ 0 := (erratum1bR_pos m).ne'
                  dsimp only [erratum1bC, M]
                  rw [show 2 * erratum1bN m + 8 = erratum1bN m + (erratum1bN m + 8) by omega,
                    pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hRne), one_mul]
                have hCm0 := (erratum1bC_pos m).le
                calc erratum1bC m * P ^ 3 * erratum1bR m ^ multiIndexAbs α
                    = P ^ 3 * (erratum1bC m * erratum1bR m ^ multiIndexAbs α) := by ring
                  _ ≤ P ^ 3 * (erratum1bC m * erratum1bR m ^ M) := by gcongr
                  _ = P ^ 3 * erratum1bR m ^ (erratum1bN m + 8) := by rw [hCR]
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
                have hpow1 : (erratum1bR m ^ (1 / 4 : ℝ)) ^ multiIndexAbs α ≤
                    (erratum1bR m ^ (1 / 4 : ℝ)) ^ (4 * (erratum1bN m + 8)) :=
                  pow_le_pow_right₀ (Real.one_le_rpow (erratum1bR_gt_one m).le (by norm_num))
                    (by omega)
                have hpow2 : (erratum1bR m ^ (1 / 4 : ℝ)) ^ (4 * (erratum1bN m + 8)) =
                    erratum1bR m ^ (erratum1bN m + 8) := by
                  rw [pow_mul, ← Real.rpow_natCast (erratum1bR m ^ (1 / 4 : ℝ)) 4,
                    ← Real.rpow_mul (erratum1bR_pos m).le]; norm_num
                calc erratum1bC k * P ^ 3 * (erratum1bR m ^ (1 / 4 : ℝ)) ^ multiIndexAbs α
                    ≤ 1 * P ^ 3 * erratum1bR m ^ (erratum1bN m + 8) := mul_le_mul
                        (mul_le_mul_of_nonneg_right (erratum1bC_le_one k) (by positivity))
                        (hpow1.trans_eq hpow2)
                        (pow_nonneg (Real.rpow_nonneg (erratum1bR_pos m).le _) _) (by positivity)
                  _ = P ^ 3 * erratum1bR m ^ (erratum1bN m + 8) := by ring
            calc ∑ k ∈ Finset.range (m + 1), _
                ≤ ∑ _k ∈ Finset.range (m + 1), (P ^ 3 * erratum1bR m ^ (erratum1bN m + 8)) :=
                  Finset.sum_le_sum hfin
              _ = (m + 1 : ℝ) * (P ^ 3 * erratum1bR m ^ (erratum1bN m + 8)) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          · have hmN : multiIndexAbs α + 1 ≤ erratum1bN (m + 1) := by
              have hp16 := erratum1bP_ge_sixteen m
              have hsucc : erratum1bP (m + 1) = 4 * erratum1bP m := erratum1bP_succ m
              simp only [erratum1bN, M] at hsucc habs ⊢; omega
            refine (Summable.tsum_le_tsum (fun j ↦ ?_)
              ((summable_nat_add_iff (m + 1)).mpr (hsum_k α hα))
              (summable_geometric_two.mul_left (P ^ 3))).trans_eq ?_
            · refine (hterm_int α hα (j + (m + 1))).trans ?_
              rw [ite_eq_right_iff.mpr (by omega)]
              calc erratum1bC (j + (m + 1)) * P ^ 3 * erratum1bR (j + (m + 1)) ^ multiIndexAbs α
                  = P ^ 3 * (erratum1bC (j + (m + 1)) *
                      erratum1bR (j + (m + 1)) ^ multiIndexAbs α) := by ring
                _ ≤ P ^ 3 * (1 / 2 : ℝ) ^ j := by
                    gcongr; exact erratum1bC_mul_rpow_le_half_pow hmN j
            · rw [Summable.tsum_mul_left _ summable_geometric_two, tsum_geometric_two]; ring
      _ ≤ 2 * ((M : ℝ) + 1) * P ^ 3 * erratum1bR m ^ (erratum1bN m + 8) := by
          have hm_le : (m : ℝ) + 1 ≤ (M : ℝ) + 1 := by
            have hm_p : m ≤ 4 ^ (m + 2) :=
              (Nat.le_add_right m 2).trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le
            have hmM : m ≤ M := by simp only [M, erratum1bN, erratum1bP]; omega
            exact_mod_cast Nat.succ_le_succ hmM
          have hR_pos := erratum1bR_pos m
          have hR_ge1 : (1 : ℝ) ≤ erratum1bR m ^ (erratum1bN m + 8) :=
            one_le_pow₀ (erratum1bR_gt_one m).le
          have h2_le : (2 : ℝ) ≤ (M : ℝ) + 1 :=
            by exact_mod_cast Nat.succ_le_succ (by simp only [M]; omega : 1 ≤ M)
          have hterm1 : ((m : ℝ) + 1) * (P ^ 3 * erratum1bR m ^ (erratum1bN m + 8)) ≤
              ((M : ℝ) + 1) * (P ^ 3 * erratum1bR m ^ (erratum1bN m + 8)) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
          have hterm2 : 2 * P ^ 3 ≤ ((M : ℝ) + 1) * (P ^ 3 * erratum1bR m ^ (erratum1bN m + 8)) :=
            (by ring : 2 * P ^ 3 = 2 * (P ^ 3 * 1)).trans_le
              (mul_le_mul h2_le (mul_le_mul_of_nonneg_left hR_ge1 (by positivity))
                (by positivity) (by positivity))
          linarith
  have hR_pos := erratum1bR_pos m
  calc ∑ α ∈ multiIndexLe 3 M,
        ∫ x : EuclideanSpace ℝ (Fin 3), ‖partialDeriv α erratum1bAmplitude x‖
      ≤ ∑ _α ∈ multiIndexLe 3 M,
          2 * ((M : ℝ) + 1) * P ^ 3 * erratum1bR m ^ (erratum1bN m + 8) :=
        Finset.sum_le_sum halpha_le
    _ = ((multiIndexLe 3 M).card : ℝ) *
          (2 * ((M : ℝ) + 1) * P ^ 3 * erratum1bR m ^ (erratum1bN m + 8)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((M : ℝ) + 1) ^ 3) *
          (2 * ((M : ℝ) + 1) * P ^ 3 * erratum1bR m ^ (erratum1bN m + 8)) := by
        have hcardR : ((multiIndexLe 3 M).card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 3 := by
          exact_mod_cast hcard
        push_cast at hcardR; exact mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = (2 * P ^ 3 * ((M : ℝ) + 1) ^ 4) * erratum1bR m ^ (erratum1bN m + 8) := by ring
    _ ≤ erratum1bR m ^ 2 * erratum1bR m ^ (erratum1bN m + 8) :=
        mul_le_mul_of_nonneg_right hpoly_le (by positivity)
    _ = erratum1bR m ^ (erratum1bN m + 10) := by rw [← pow_add]; congr 1; omega

/-- Refutation of order-uniformity in quadratic-phase stationary expansions: even for fixed
dimension `n = 3`, identity matrix `A = 1`, and a fixed Schwartz amplitude `a ∈ 𝓢(ℝ³, ℂ)`,
no single constant `C > 0` works uniformly for all expansion orders `N ≥ 1`. -/
theorem erratum_quadratic_phase_unif_N :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      1 ≤ n ∧ A.IsSymm ∧ A.det ≠ 0 ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ lam : ℝ, 1 ≤ lam →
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
  refine ⟨3, (1 : Matrix (Fin 3) (Fin 3) ℝ), erratum1bAmplitude, by norm_num,
    Matrix.isSymm_one, by simp, ?_⟩
  rintro ⟨C, hC, hbound⟩
  let q : ℝ := (146 / 100 : ℝ) ^ 100 / 1024
  have hq_gt_one : 1 < q := by
    have h1 : (146 / 100 : ℝ) ^ 2 > 213 / 100 := by norm_num
    have h2 : (146 / 100 : ℝ) ^ 4 > 45 / 10 := by nlinarith
    have h3 : (146 / 100 : ℝ) ^ 8 > 20 := by nlinarith
    have h4 : (146 / 100 : ℝ) ^ 16 > 400 := by nlinarith
    have h5 : (146 / 100 : ℝ) ^ 20 > 1800 := by nlinarith
    have h6 : (146 / 100 : ℝ) ^ 100 ≥ (146 / 100 : ℝ) ^ 20 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    dsimp only [q]; linarith
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (2 * C / erratum1bKappa) hq_gt_one
  let m : ℕ := max 1 m₀
  have hm1 : 1 ≤ m := le_max_left _ _
  let N := erratum1bN m
  have hN1 : 1 ≤ N := by have := erratum1bP_ge_sixteen m; simp only [N, erratum1bN]; omega
  have h1 := hbound N hN1 1 le_rfl
  have h2 := hbound (N + 1) (by omega) 1 le_rfl
  simp only [Matrix.det_one, abs_one, Real.one_rpow, div_one, Complex.ofReal_one,
    Complex.one_cpow, mul_one, inv_one, Nat.cast_ofNat] at h1 h2
  let P0 : ℂ := (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp
      (Complex.I * (Real.pi / 4 * (Matrix.signature (1 : Matrix (Fin 3) (Fin 3) ℝ) : ℂ)))
  have hP0_norm : ‖P0‖ = (2 * Real.pi) ^ ((3 : ℝ) / 2) := by
    dsimp only [P0]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show ‖Complex.exp (Complex.I * (Real.pi / 4 *
        (Matrix.signature (1 : Matrix (Fin 3) (Fin 3) ℝ) : ℂ)))‖ = 1 by
        rw [Complex.norm_exp]; simp [Complex.mul_re], mul_one]
  let I0 : ℂ := ∫ x : EuclideanSpace ℝ (Fin 3),
    Complex.exp (Complex.I * (1 / 2 : ℂ) *
      (⟪Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) x, x⟫ : ℂ)) * erratum1bAmplitude x
  let S (K : ℕ) : ℂ := ∑ k ∈ Finset.range K,
    ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
      ((quadDiffOp (1 : Matrix (Fin 3) (Fin 3) ℝ))^[k] erratum1bAmplitude 0)
  have hdiff : P0 * (((Nat.factorial N : ℝ) : ℂ)⁻¹ *
      ((quadDiffOp (1 : Matrix (Fin 3) (Fin 3) ℝ))^[N] erratum1bAmplitude 0)) =
      (I0 - P0 * S N) - (I0 - P0 * S (N + 1)) := by
    dsimp only [S]; rw [Finset.sum_range_succ, mul_add]; ring
  have htri : ‖P0 * (((Nat.factorial N : ℝ) : ℂ)⁻¹ *
      ((quadDiffOp (1 : Matrix (Fin 3) (Fin 3) ℝ))^[N] erratum1bAmplitude 0))‖ ≤
      ‖I0 - P0 * S N‖ + ‖I0 - P0 * S (N + 1)‖ := by rw [hdiff]; exact norm_sub_le _ _
  have hS_mono :
      (∑ α ∈ multiIndexLe 3 (2 * (N + 3)), ∫ x, ‖partialDeriv α erratum1bAmplitude x‖) ≤
        ∑ α ∈ multiIndexLe 3 (2 * (N + 1 + 3)), ∫ x, ‖partialDeriv α erratum1bAmplitude x‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (multiIndexLe_mono (by omega))
      fun _ _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hfac_le : ((Nat.factorial (N + 1) : ℝ))⁻¹ ≤ (Nat.factorial N : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ N))
  have hrhs_le : ‖I0 - P0 * S N‖ + ‖I0 - P0 * S (N + 1)‖ ≤
      (2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 * C) * (Nat.factorial N : ℝ)⁻¹ *
        erratum1bR m ^ (erratum1bN m + 10) := by
    have hS_bd := sum_integral_partialDeriv_erratum1bAmplitude_le hm1
    have hnn : 0 ≤ ∑ α ∈ multiIndexLe 3 (2 * (N + 1 + 3)),
        ∫ x, ‖partialDeriv α erratum1bAmplitude x‖ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    have h1' : ‖I0 - P0 * S N‖ ≤ (2 * Real.pi) ^ ((3 : ℝ) / 2) * C * (Nat.factorial N : ℝ)⁻¹ *
        erratum1bR m ^ (erratum1bN m + 10) := by
      refine h1.trans ?_; have := hS_mono.trans hS_bd; gcongr
    have h2' : ‖I0 - P0 * S (N + 1)‖ ≤ (2 * Real.pi) ^ ((3 : ℝ) / 2) * C *
        (Nat.factorial N : ℝ)⁻¹ * erratum1bR m ^ (erratum1bN m + 10) := by
      refine h2.trans ?_; have := hS_bd; gcongr
    linarith
  have hlhs_ge : (2 * Real.pi) ^ ((3 : ℝ) / 2) * (Nat.factorial N : ℝ)⁻¹ *
        (erratum1bKappa * (146 / 100 : ℝ) ^ N * erratum1bR m ^ N) ≤
      ‖P0 * (((Nat.factorial N : ℝ) : ℂ)⁻¹ *
        ((quadDiffOp (1 : Matrix (Fin 3) (Fin 3) ℝ))^[N] erratum1bAmplitude 0))‖ := by
    rw [norm_mul (a := P0), hP0_norm, norm_mul,
      show ‖(((Nat.factorial N : ℝ) : ℂ))⁻¹‖ = (Nat.factorial N : ℝ)⁻¹ by simp,
      ← mul_assoc ((2 * Real.pi) ^ ((3 : ℝ) / 2))]
    exact mul_le_mul_of_nonneg_left
      (lower_bound_iterate_quadDiffOp_erratum1bAmplitude m) (by positivity)
  have hcomb :
      (2 * Real.pi) ^ ((3 : ℝ) / 2) * (Nat.factorial N : ℝ)⁻¹ *
        (erratum1bKappa * (146 / 100 : ℝ) ^ N * erratum1bR m ^ N) ≤
      (2 * Real.pi) ^ ((3 : ℝ) / 2) * (Nat.factorial N : ℝ)⁻¹ *
        (2 * C * erratum1bR m ^ (erratum1bN m + 10)) :=
    hlhs_ge.trans ((htri.trans hrhs_le).trans_eq (by ring))
  have hcancel_pre :
      erratum1bKappa * (146 / 100 : ℝ) ^ N * erratum1bR m ^ N ≤
        2 * C * erratum1bR m ^ (erratum1bN m + 10) :=
    le_of_mul_le_mul_left hcomb (by positivity)
  have hsplit_R : erratum1bR m ^ (erratum1bN m + 10) =
      erratum1bR m ^ N * (1024 : ℝ) ^ erratum1bP m := by
    dsimp only [N, erratum1bR]
    rw [pow_add, ← pow_mul (2 : ℝ) (erratum1bP m) 10, mul_comm (erratum1bP m) 10, pow_mul,
      show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have hsplit_146 : (146 / 100 : ℝ) ^ N = ((146 / 100 : ℝ) ^ 100) ^ erratum1bP m := by
    dsimp only [N, erratum1bN]; rw [pow_mul]
  rw [hsplit_R, hsplit_146] at hcancel_pre
  have hcancel_RN :
      erratum1bKappa * ((146 / 100 : ℝ) ^ 100) ^ erratum1bP m ≤
        2 * C * (1024 : ℝ) ^ erratum1bP m := by
    have hRN_pos : 0 < erratum1bR m ^ N := pow_pos (erratum1bR_pos m) N
    nlinarith
  have hq_pow : q ^ erratum1bP m ≤ 2 * C / erratum1bKappa := by
    dsimp only [q]
    rw [div_pow, div_le_iff₀ (pow_pos (by norm_num) _), div_mul_eq_mul_div,
      le_div_iff₀ erratum1bKappa_pos]
    linarith
  have hm_lt : 2 * C / erratum1bKappa < q ^ erratum1bP m := by
    refine hm₀.trans_le (pow_le_pow_right₀ hq_gt_one.le ?_)
    have hm0_le : m₀ ≤ m := le_max_right _ _
    have hm_le_P : m ≤ erratum1bP m := by
      unfold erratum1bP
      calc m ≤ m + 2 := by omega
        _ ≤ 4 ^ (m + 2) := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4))
    omega
  linarith

end Erratum1b

end Papers.arxiv_2005_12754
