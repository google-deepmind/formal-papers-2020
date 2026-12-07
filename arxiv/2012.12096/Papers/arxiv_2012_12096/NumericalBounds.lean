module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel Sasorov, "Persistent
   fluctuations of the swarm size of Brownian bees", arXiv:2012.12096 (v3),
   https://arxiv.org/abs/2012.12096v3, DOI: https://doi.org/10.1103/PhysRevE.103.032140. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12096.Defs
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Papers.arxiv_2012_12096.SteadyState
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rigorous Numerical Bounds for $d = 2$ and $d = 3$ Asymptotic Constants

Self-contained Taylor-remainder and power-series enclosure proofs for the $d = 2$ and $d = 3$
constants appearing in Sections III.A--III.B of Baruch Meerson and Pavel Sasorov, *Persistent
fluctuations of the swarm size of Brownian bees* (`arXiv:2012.12096v3`, Phys. Rev. E 103, 032140,
2021).

## Main declarations

* `three_mul_sineIntegral_pi_sub_bounds`: Enclosure for $3\,\mathrm{Si}(\pi) - \mathrm{Si}(3\pi)$
  used in the $d = 3$ evaluations (Eqs. (55), (58), (67)).
* `besselSteadyRadius_two_bounds`, `integral_rpow_mul_besselProfile_two_bounds`,
  `integral_rpow_mul_besselProfile_cube_two_bounds`, `besselJ_one_besselSteadyRadius_two_bounds`,
  `besselY_zero_besselSteadyRadius_two_bounds`: Enclosures for $\ell_0(2) = j_{0,1}$,
  $\int_0^{\ell_0(2)} r F(r)\,dr$, $\int_0^{\ell_0(2)} r F(r)^3\,dr$, $J_1(\ell_0(2))$, and
  $Y_0(\ell_0(2))$ used in the $d = 2$ evaluations (Eqs. (54), (57),
  (66)).
-/

public section

namespace Papers.arxiv_2012_12096

open Real MeasureTheory Filter Set

/-! ### Sine-Integral Bounds for $d = 3$ -/

section SineIntegralBounds

private noncomputable def cosTaylor (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)

private noncomputable def sinTaylor (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private noncomputable def siTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1 : ℝ)) * ((2 * k + 1).factorial : ℝ))

private lemma continuous_cosTaylor (n : ℕ) : Continuous (cosTaylor n) := by
  unfold cosTaylor; fun_prop

private lemma continuous_sinTaylor (n : ℕ) : Continuous (sinTaylor n) := by
  unfold sinTaylor; fun_prop

private lemma intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨continuous_zero.intervalIntegrable a b, by simp⟩
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    obtain ⟨hfs, hsum⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert hi]
      exact hfi.add hfs
    · simp_rw [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add hfi hfs, hsum]

private lemma hasDerivAt_sinTaylor (n : ℕ) (t : ℝ) :
    HasDerivAt (sinTaylor n) (cosTaylor n t) t := by
  have hterm : ∀ k ∈ Finset.range n,
      HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
        ((-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) t := by
    intro k _
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
      simpa using hasDerivAt_pow (2 * k + 1) t
    have hd := (hpow.const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1).factorial : ℝ)
    convert hd using 1
    have hfac : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * k)
    have hk0 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hfk0 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    field_simp [hk0, hfk0]
  change HasDerivAt
    (fun y : ℝ ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
    (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) t
  exact HasDerivAt.fun_sum hterm

private lemma hasDerivAt_cosTaylor_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-sinTaylor n t) t := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t _
  have hrest : HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
      (-∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) t := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (2 * (k + 1)))
        (((2 * (k + 1) : ℕ) : ℝ) * t ^ (2 * k + 1)) t := by
      simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hasDerivAt_pow (2 * (k + 1)) t
    have hd := (hpow.const_mul ((-1 : ℝ) ^ (k + 1))).div_const ((2 * (k + 1)).factorial : ℝ)
    convert hd using 1
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact_mod_cast Nat.factorial_succ (2 * k + 1)
    have hk0 : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfk0 : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, pow_succ]
    field_simp [hk0, hfk0]
    ring
  have hfun : cosTaylor (n + 1) = fun y : ℝ ↦
      (∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) + 1 := by
    funext y
    dsimp only [cosTaylor]
    rw [Finset.sum_range_succ', add_comm]
    have hterm0 : (-1 : ℝ) ^ 0 * y ^ (2 * 0) / ((2 * 0).factorial : ℝ) = 1 := by norm_num
    rw [hterm0, add_comm]
  rw [hfun]
  change HasDerivAt _ (-∑ k ∈ Finset.range n,
    (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) t
  exact (hrest.add h0).congr_deriv (add_zero _)

private lemma cos_sin_taylor_bound (n : ℕ) :
    (∀ t : ℝ, 0 ≤ t → |Real.cos t - cosTaylor n t| ≤ t ^ (2 * n) / ((2 * n).factorial : ℝ)) ∧
    (∀ t : ℝ, 0 ≤ t →
      |Real.sin t - sinTaylor n t| ≤ t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
  induction n with
  | zero =>
    refine ⟨fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [cosTaylor, Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one]
      exact Real.abs_cos_le_one t
    · simp only [sinTaylor, Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, zero_add,
        pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      exact (Real.abs_sin_le_abs (x := t)).trans_eq (abs_of_nonneg ht)
  | succ n ih =>
    have hcos : ∀ t : ℝ, 0 ≤ t →
        |Real.cos t - cosTaylor (n + 1) t| ≤
          t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
      intro t ht
      have hdiff : ∀ s ∈ uIcc 0 t,
          HasDerivAt (fun y ↦ Real.cos y - cosTaylor (n + 1) y)
            (-(Real.sin s - sinTaylor n s)) s := fun s _ ↦ by
        convert (Real.hasDerivAt_cos s).sub (hasDerivAt_cosTaylor_succ n s) using 1; ring
      have hcont : Continuous (fun s ↦ -(Real.sin s - sinTaylor n s)) :=
        (Real.continuous_sin.sub (continuous_sinTaylor n)).neg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hdiff s hs)
        (hcont.intervalIntegrable 0 t)
      have h0 : Real.cos 0 - cosTaylor (n + 1) 0 = 0 := by
        simp [cosTaylor, Finset.sum_range_succ']
      rw [h0, sub_zero] at hftc
      rw [← hftc]
      have hmono : |∫ s in (0 : ℝ)..t, -(Real.sin s - sinTaylor n s)| ≤
          ∫ s in (0 : ℝ)..t, s ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
        refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
        refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
        · exact hcont.abs.intervalIntegrable 0 t
        · exact (Continuous.intervalIntegrable (by fun_prop) 0 t)
        · rw [abs_neg]
          exact ih.2 s hs.1
      refine hmono.trans_eq ?_
      have hint_pow : ∫ s in (0 : ℝ)..t, s ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) =
          (∫ s in (0 : ℝ)..t, s ^ (2 * n + 1)) / ((2 * n + 1).factorial : ℝ) :=
        intervalIntegral.integral_div _ _
      rw [hint_pow, integral_pow, zero_pow (by omega), sub_zero,
        show (2 * n + 1) + 1 = 2 * (n + 1) by omega]
      have hfac : ((2 * (n + 1)).factorial : ℝ) =
          ((2 * (n + 1) : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
        exact_mod_cast Nat.factorial_succ (2 * n + 1)
      have hne1 : ((2 * (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : ((2 * n + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]
      field_simp [hne1, hne2]
      push_cast; ring
    refine ⟨hcos, fun t ht ↦ ?_⟩
    have hdiff : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun y ↦ Real.sin y - sinTaylor (n + 1) y)
          (Real.cos s - cosTaylor (n + 1) s) s := fun s _ ↦
      (Real.hasDerivAt_sin s).sub (hasDerivAt_sinTaylor (n + 1) s)
    have hcont : Continuous (fun s ↦ Real.cos s - cosTaylor (n + 1) s) :=
      Real.continuous_cos.sub (continuous_cosTaylor (n + 1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hdiff s hs)
      (hcont.intervalIntegrable 0 t)
    have h0 : Real.sin 0 - sinTaylor (n + 1) 0 = 0 := by
      simp [sinTaylor]
    rw [h0, sub_zero] at hftc
    rw [← hftc]
    have hmono : |∫ s in (0 : ℝ)..t, Real.cos s - cosTaylor (n + 1) s| ≤
        ∫ s in (0 : ℝ)..t, s ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
      refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
      · exact hcont.abs.intervalIntegrable 0 t
      · exact (Continuous.intervalIntegrable (by fun_prop) 0 t)
      · exact hcos s hs.1
    refine hmono.trans_eq ?_
    have hint_pow : ∫ s in (0 : ℝ)..t, s ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) =
        (∫ s in (0 : ℝ)..t, s ^ (2 * (n + 1))) / ((2 * (n + 1)).factorial : ℝ) :=
      intervalIntegral.integral_div _ _
    rw [hint_pow, integral_pow, zero_pow (by omega), sub_zero,
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
    have hfac : ((2 * n + 3).factorial : ℝ) =
        ((2 * (n + 1) + 1 : ℕ) : ℝ) * ((2 * (n + 1)).factorial : ℝ) := by
      rw [show 2 * n + 3 = (2 * (n + 1)) + 1 by omega]
      exact_mod_cast Nat.factorial_succ (2 * (n + 1))
    have hne1 : ((2 * (n + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((2 * (n + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    field_simp [hne1, hne2]
    push_cast; ring

private lemma abs_sineIntegral_sub_siTaylor_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.sineIntegral x - siTaylor n x| ≤
      x ^ (2 * n + 1) / (((2 * n + 1 : ℝ)) * ((2 * n + 1).factorial : ℝ)) := by
  let poly : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k + 1).factorial : ℝ)
  have hpoly_int : ∫ t in (0 : ℝ)..x, poly t = siTaylor n x := by
    simp only [poly, siTaylor]
    rw [(intervalIntegral_finset_sum_local (Finset.range n)
      (fun k t ↦ (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) 0 x
      fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 x).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k + 1).factorial : ℝ) =
        ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * ∫ t in (0 : ℝ)..x, t ^ (2 * k) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hconst, integral_pow, zero_pow (by omega), sub_zero]
    have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hne1, hne2]
  have hsinc : Real.sineIntegral x = ∫ t in (0 : ℝ)..x, Real.sinc t := by
    rw [Real.sineIntegral_def]
  have hcont_sinc : IntervalIntegrable Real.sinc volume 0 x :=
    Real.continuous_sinc.intervalIntegrable 0 x
  have hcont_poly : IntervalIntegrable poly volume 0 x :=
    Continuous.intervalIntegrable (by dsimp [poly]; fun_prop) 0 x
  rw [hsinc, ← hpoly_int, ← intervalIntegral.integral_sub hcont_sinc hcont_poly]
  have hpt : ∀ t ∈ Icc (0 : ℝ) x,
      |Real.sinc t - poly t| ≤ t ^ (2 * n) / ((2 * n + 1).factorial : ℝ) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rcases n with _ | m
      · simp [poly]
      · simp only [Real.sinc_zero, poly, Finset.sum_range_succ', mul_zero, pow_zero, one_mul]
        have hzero : ∑ k ∈ Finset.range m,
            (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ (2 * (k + 1)) /
              ((2 * (k + 1) + 1).factorial : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [zero_pow (by omega)]
          ring
        rw [hzero, zero_add]
        norm_num
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hsin_b := (cos_sin_taylor_bound n).2 t ht.1
      have hdiv : Real.sinc t - poly t = (Real.sin t - sinTaylor n t) / t := by
        rw [Real.sinc_of_ne_zero ht0]
        dsimp [poly, sinTaylor]
        rw [sub_div, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ]
        field_simp [ht0]
      rw [hdiv, abs_div, abs_of_pos htpos]
      have hle : |Real.sin t - sinTaylor n t| / t ≤
          (t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) / t :=
        div_le_div_of_nonneg_right hsin_b ht.1
      refine hle.trans_eq ?_
      rw [pow_succ]
      field_simp [ht0]
  have hmono : |∫ t in (0 : ℝ)..x, Real.sinc t - poly t| ≤
      ∫ t in (0 : ℝ)..x, t ^ (2 * n) / ((2 * n + 1).factorial : ℝ) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
    refine intervalIntegral.integral_mono_on hx ?_ ?_ hpt
    · exact (hcont_sinc.sub hcont_poly).abs
    · exact Continuous.intervalIntegrable (by fun_prop) 0 x
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero]
  push_cast
  rw [div_div]

private lemma abs_sineIntegral_sub_sineIntegral_le {x y : ℝ} (hxy : x ≤ y) :
    |Real.sineIntegral y - Real.sineIntegral x| ≤ y - x := by
  rw [Real.sineIntegral_def, Real.sineIntegral_def,
    intervalIntegral.integral_interval_sub_left (Real.continuous_sinc.intervalIntegrable 0 y)
      (Real.continuous_sinc.intervalIntegrable 0 x)]
  refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
  have hmono : ∫ t in x..y, |Real.sinc t| ≤ ∫ _ in x..y, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hxy
      (Real.continuous_sinc.abs.intervalIntegrable x y)
      (continuous_const.intervalIntegrable x y) fun t _ ↦ ?_
    exact Real.abs_sinc_le_one t
  refine hmono.trans_eq ?_
  simp

private lemma abs_sineIntegral_sub_le_abs {x y : ℝ} :
    |Real.sineIntegral x - Real.sineIntegral y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (Real.sineIntegral x), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_sineIntegral_sub_sineIntegral_le hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact abs_sineIntegral_sub_sineIntegral_le hyx

/-- Tight enclosure $3.8810493 < 3\,\mathrm{Si}(\pi) - \mathrm{Si}(3\pi) < 3.8810494$
(used for the $d = 3$ asymptotic constants in Eqs. (55), (58),
(67)). -/
theorem three_mul_sineIntegral_pi_sub_bounds :
    (38810493 / 10000000 : ℝ) < 3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi) ∧
      3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi) <
        (38810494 / 10000000 : ℝ) := by
  let p₀ : ℝ := 104348 / 33215
  have hp0_nn : 0 ≤ p₀ := by norm_num [p₀]
  have hpi_diff : |Real.pi - p₀| < 1 / 1000000000 := by
    have h1 : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
    have h2 : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
    rw [abs_lt]
    constructor <;> norm_num [p₀] at * <;> linarith
  have hsi1_lip : |Real.sineIntegral Real.pi - Real.sineIntegral p₀| ≤ 1 / 1000000000 :=
    abs_sineIntegral_sub_le_abs.trans hpi_diff.le
  have hsi3_lip :
      |Real.sineIntegral (3 * Real.pi) - Real.sineIntegral (3 * p₀)| ≤ 3 / 1000000000 := by
    refine abs_sineIntegral_sub_le_abs.trans ?_
    rw [show 3 * Real.pi - 3 * p₀ = 3 * (Real.pi - p₀) by ring, abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hsi1_tay : |Real.sineIntegral p₀ - siTaylor 9 p₀| ≤
      p₀ ^ 19 / (19 * ((19 : ℕ).factorial : ℝ)) := by
    convert abs_sineIntegral_sub_siTaylor_le 9 (x := p₀) hp0_nn using 2; norm_num
  have hsi3_tay : |Real.sineIntegral (3 * p₀) - siTaylor 20 (3 * p₀)| ≤
      (3 * p₀) ^ 41 / (41 * ((41 : ℕ).factorial : ℝ)) := by
    convert abs_sineIntegral_sub_siTaylor_le 20 (x := 3 * p₀) (by norm_num [p₀]) using 2; norm_num
  have hsi1_err : |Real.sineIntegral p₀ - siTaylor 9 p₀| ≤ 2 / 1000000000 := by
    refine hsi1_tay.trans ?_
    norm_num [p₀, Nat.factorial]
  have hsi3_err : |Real.sineIntegral (3 * p₀) - siTaylor 20 (3 * p₀)| ≤ 1 / 1000000000 := by
    refine hsi3_tay.trans ?_
    norm_num [p₀, Nat.factorial]
  have hcomb : |(3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) -
      (3 * siTaylor 9 p₀ - siTaylor 20 (3 * p₀))| ≤ 13 / 1000000000 := by
    have hsplit : (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) -
        (3 * siTaylor 9 p₀ - siTaylor 20 (3 * p₀)) =
        3 * (Real.sineIntegral Real.pi - Real.sineIntegral p₀) +
        3 * (Real.sineIntegral p₀ - siTaylor 9 p₀) -
        (Real.sineIntegral (3 * Real.pi) - Real.sineIntegral (3 * p₀)) -
        (Real.sineIntegral (3 * p₀) - siTaylor 20 (3 * p₀)) := by ring
    rw [hsplit]
    have hle1 : |3 * (Real.sineIntegral Real.pi - Real.sineIntegral p₀)| ≤ 3 / 1000000000 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hle2 : |3 * (Real.sineIntegral p₀ - siTaylor 9 p₀)| ≤ 6 / 1000000000 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have htri := (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hle1 hle2)) hsi3_lip))
      hsi3_err)
    linarith
  have hnum_lo : (388104935 / 100000000 : ℝ) < 3 * siTaylor 9 p₀ - siTaylor 20 (3 * p₀) := by
    norm_num [siTaylor, p₀, Finset.sum_range_succ, Nat.factorial]
  have hnum_hi : 3 * siTaylor 9 p₀ - siTaylor 20 (3 * p₀) < (388104937 / 100000000 : ℝ) := by
    norm_num [siTaylor, p₀, Finset.sum_range_succ, Nat.factorial]
  rcases abs_sub_le_iff.mp hcomb with ⟨hc1, hc2⟩
  constructor <;> linarith

end SineIntegralBounds

/-! ### Bessel $J_0$, $J_1$, $Y_0$ Series Enclosures for $d = 2$ -/

section BesselTwoBounds

private noncomputable def j0Taylor (n : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * (r / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)

private noncomputable def j1Taylor (n : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n,
    (-1 : ℝ) ^ j * (r / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))

private noncomputable def y0HarmonicTaylor (n : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n,
    (-1 : ℝ) ^ j * (harmonic j : ℝ) * (r / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)

private lemma harmonic_nonneg_real (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  rw [harmonic, Rat.cast_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma harmonic_ge_one_real {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ (harmonic n : ℝ) := by
  rw [harmonic, Rat.cast_sum]
  have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hle := Finset.single_le_sum (f := fun i : ℕ ↦ ((((i + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ))
    (fun _ _ ↦ by positivity) hmem
  simpa using hle

private lemma hasSum_besselJ_zero (r : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (r / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2))
      (Real.besselJ 0 r) := by
  have hC := Complex.hasSum_besselJ_natCast 0 (r : ℂ)
  have hre := Complex.reCLM.hasSum hC
  have hval : (Complex.besselJ (0 : ℕ) (r : ℂ)).re = Real.besselJ 0 r := by
    have h0 := Real.ofReal_besselJ_intCast 0 r
    simpa using congrArg Complex.re h0.symm
  simp only [Complex.reCLM_apply, hval] at hre
  refine hre.congr_fun fun j ↦ ?_
  have hterm : ((-1 : ℂ) ^ j * ((r : ℂ) / 2) ^ (2 * j + 0) /
      ((j.factorial : ℂ) * ((j + 0).factorial : ℂ))) =
      (((-1 : ℝ) ^ j * (r / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) : ℝ) : ℂ) := by
    simp only [add_zero]
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

private lemma hasSum_besselJ_one (r : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (r / 2) ^ (2 * j + 1) /
        ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))
      (Real.besselJ 1 r) := by
  have hC := Complex.hasSum_besselJ_natCast 1 (r : ℂ)
  have hre := Complex.reCLM.hasSum hC
  have hval : (Complex.besselJ (1 : ℕ) (r : ℂ)).re = Real.besselJ 1 r := by
    have h1 := Real.ofReal_besselJ_intCast 1 r
    simpa using congrArg Complex.re h1.symm
  simp only [Complex.reCLM_apply, hval] at hre
  refine hre.congr_fun fun j ↦ ?_
  have hterm : ((-1 : ℂ) ^ j * ((r : ℂ) / 2) ^ (2 * j + 1) /
      ((j.factorial : ℂ) * ((j + 1).factorial : ℂ))) =
      (((-1 : ℝ) ^ j * (r / 2) ^ (2 * j + 1) /
        ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

private lemma tsum_sub_sum_le_two_mul_of_ratio_half {f : ℕ → ℝ} {S : ℝ}
    (hf : HasSum f S) (N : ℕ)
    (hstep : ∀ k : ℕ, |f (N + k + 1)| ≤ (1 / 2 : ℝ) * |f (N + k)|) :
    |S - ∑ j ∈ Finset.range N, f j| ≤ 2 * |f N| := by
  have hrest : HasSum (fun k : ℕ ↦ f (N + k)) (S - ∑ j ∈ Finset.range N, f j) := by
    have hf' : HasSum f ((S - ∑ j ∈ Finset.range N, f j) + ∑ j ∈ Finset.range N, f j) := by
      simpa only [sub_add_cancel] using hf
    exact ((hasSum_nat_add_iff N).mpr hf').congr_fun fun k ↦ by rw [add_comm]
  have hbound : ∀ k : ℕ, |f (N + k)| ≤ |f N| * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc |f (N + (k + 1))|
          = |f (N + k + 1)| := by ring_nf
        _ ≤ (1 / 2 : ℝ) * |f (N + k)| := hstep k
        _ ≤ (1 / 2 : ℝ) * (|f N| * (1 / 2 : ℝ) ^ k) := by gcongr
        _ = |f N| * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hgeom : HasSum (fun k : ℕ ↦ |f N| * (1 / 2 : ℝ) ^ k) (2 * |f N|) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left |f N|
    convert hg using 1
    ring
  have hnorm : Summable fun k : ℕ ↦ ‖f (N + k)‖ := hrest.summable.norm
  rw [← hrest.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  have htsum_le := Summable.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hbound k)
    hnorm hgeom.summable
  exact htsum_le.trans_eq hgeom.tsum_eq

private lemma abs_besselJ_zero_sub_j0Taylor_le {r : ℝ} (hr : |r| ≤ 5 / 2) {N : ℕ} (hN : 1 ≤ N) :
    |Real.besselJ 0 r - j0Taylor N r| ≤ 2 * ((r / 2) ^ (2 * N) / ((N.factorial : ℝ) ^ 2)) := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (r / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)
  have hstep : ∀ k : ℕ, |f (N + k + 1)| ≤ (1 / 2 : ℝ) * |f (N + k)| := by
    intro k
    have hj : 1 ≤ N + k := Nat.le_trans hN (Nat.le_add_right N k)
    have hr2 : (r / 2) ^ 2 ≤ 2 := by
      have hsq : r ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] using hr)
      linarith
    have hfac1 : ((N + k + 1 : ℕ) : ℝ) ^ 2 ≥ 4 := by
      have : (2 : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N + k + 1)
      nlinarith
    have hpow_nn1 : 0 ≤ (r / 2) ^ (2 * (N + k + 1)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hpow_nn2 : 0 ≤ (r / 2) ^ (2 * (N + k)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hsq1 : 0 ≤ (((N + k + 1).factorial : ℝ) ^ 2) := sq_nonneg _
    have hsq2 : 0 ≤ (((N + k).factorial : ℝ) ^ 2) := sq_nonneg _
    dsimp only [f]
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_neg_one_pow, abs_neg_one_pow, one_mul, one_mul,
      abs_of_nonneg hpow_nn1, abs_of_nonneg hpow_nn2, abs_of_nonneg hsq1, abs_of_nonneg hsq2]
    have hpow : (r / 2) ^ (2 * (N + k + 1)) = (r / 2) ^ (2 * (N + k)) * (r / 2) ^ 2 := by
      rw [show 2 * (N + k + 1) = 2 * (N + k) + 2 by omega, pow_add]
    have hfac_eq : (((N + k + 1).factorial : ℝ) ^ 2) =
        (((N + k + 1 : ℕ) : ℝ) ^ 2) * (((N + k).factorial : ℝ) ^ 2) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
    rw [hpow, hfac_eq]
    have hratio : (r / 2) ^ 2 / ((N + k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hnn : 0 ≤ (r / 2) ^ (2 * (N + k)) / (((N + k).factorial : ℝ) ^ 2) := by positivity
    calc (r / 2) ^ (2 * (N + k)) * (r / 2) ^ 2 /
          ((((N + k + 1 : ℕ) : ℝ) ^ 2) * (((N + k).factorial : ℝ) ^ 2))
        = ((r / 2) ^ 2 / ((N + k + 1 : ℕ) : ℝ) ^ 2) *
            ((r / 2) ^ (2 * (N + k)) / (((N + k).factorial : ℝ) ^ 2)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((r / 2) ^ (2 * (N + k)) / (((N + k).factorial : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hratio hnn
  have htb := tsum_sub_sum_le_two_mul_of_ratio_half (hasSum_besselJ_zero r) N hstep
  refine htb.trans_eq ?_
  have hpow_nn : 0 ≤ (r / 2) ^ (2 * N) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hsq : 0 ≤ ((N.factorial : ℝ) ^ 2) := sq_nonneg _
  rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hpow_nn, abs_of_nonneg hsq]

private lemma abs_besselJ_one_sub_j1Taylor_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 5 / 2)
    {N : ℕ} (hN : 1 ≤ N) :
    |Real.besselJ 1 r - j1Taylor N r| ≤
      2 * ((r / 2) ^ (2 * N + 1) / ((N.factorial : ℝ) * ((N + 1).factorial : ℝ))) := by
  let f : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (r / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))
  have hstep : ∀ k : ℕ, |f (N + k + 1)| ≤ (1 / 2 : ℝ) * |f (N + k)| := by
    intro k
    have hj : 1 ≤ N + k := Nat.le_trans hN (Nat.le_add_right N k)
    have hr2 : (r / 2) ^ 2 ≤ 2 := by nlinarith
    have hden : ((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ) ≥ 6 := by
      have h1 : (2 : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N + k + 1)
      have h2 : (3 : ℝ) ≤ ((N + k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ N + k + 2)
      nlinarith
    have hnn1 : 0 ≤ (r / 2) ^ (2 * (N + k + 1) + 1) := pow_nonneg (by linarith) _
    have hnn2 : 0 ≤ (r / 2) ^ (2 * (N + k) + 1) := pow_nonneg (by linarith) _
    have hd1 : 0 ≤ ((N + k + 1).factorial : ℝ) * ((N + k + 1 + 1).factorial : ℝ) := by positivity
    have hd2 : 0 ≤ ((N + k).factorial : ℝ) * ((N + k + 1).factorial : ℝ) := by positivity
    dsimp only [f]
    simp only [abs_div, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_nonneg hnn1, abs_of_nonneg hnn2, abs_of_nonneg hd1, abs_of_nonneg hd2]
    have hpow : (r / 2) ^ (2 * (N + k + 1) + 1) = (r / 2) ^ (2 * (N + k) + 1) * (r / 2) ^ 2 := by
      rw [show 2 * (N + k + 1) + 1 = (2 * (N + k) + 1) + 2 by omega, pow_add]
    have hfac_eq : (((N + k + 1).factorial : ℝ) * ((N + k + 1 + 1).factorial : ℝ)) =
        (((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ)) *
          (((N + k).factorial : ℝ) * ((N + k + 1).factorial : ℝ)) := by
      rw [Nat.factorial_succ (N + k + 1)]
      nth_rw 1 [Nat.factorial_succ (N + k)]
      push_cast; ring
    rw [hpow, hfac_eq]
    have hratio : (r / 2) ^ 2 / (((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hnn : 0 ≤ (r / 2) ^ (2 * (N + k) + 1) /
        (((N + k).factorial : ℝ) * ((N + k + 1).factorial : ℝ)) := by positivity
    calc (r / 2) ^ (2 * (N + k) + 1) * (r / 2) ^ 2 /
          ((((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ)) *
            (((N + k).factorial : ℝ) * ((N + k + 1).factorial : ℝ)))
        = ((r / 2) ^ 2 / (((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ))) *
            ((r / 2) ^ (2 * (N + k) + 1) /
              (((N + k).factorial : ℝ) * ((N + k + 1).factorial : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * ((r / 2) ^ (2 * (N + k) + 1) /
            (((N + k).factorial : ℝ) * ((N + k + 1).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_right hratio hnn
  have htb := tsum_sub_sum_le_two_mul_of_ratio_half (hasSum_besselJ_one r) N hstep
  refine htb.trans_eq ?_
  have hdN : 0 ≤ ((N.factorial : ℝ) * ((N + 1).factorial : ℝ)) := by positivity
  rw [abs_div, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (pow_nonneg (by linarith) _), abs_of_nonneg hdN]

private lemma besselJ_one_pos_on_Ioc {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 5 / 2) :
    0 < Real.besselJ 1 r := by
  have hb := abs_besselJ_one_sub_j1Taylor_le hr0.le hr (N := 3) (by decide)
  rcases abs_sub_le_iff.mp hb with ⟨hb1, hb2⟩
  set u : ℝ := (r / 2) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu : u ≤ 25 / 16 := by dsimp [u]; nlinarith
  have hrew : j1Taylor 3 r - 2 * ((r / 2) ^ (2 * 3 + 1) /
      (((3 : ℕ).factorial : ℝ) * (((3 + 1 : ℕ).factorial : ℝ)))) =
      (r / 2) * (1 - u / 2 + u ^ 2 / 12 - u ^ 3 / 72) := by
    simp only [j1Taylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, u]
    ring
  have hlo : 0 < j1Taylor 3 r - 2 * ((r / 2) ^ (2 * 3 + 1) /
      (((3 : ℕ).factorial : ℝ) * (((3 + 1 : ℕ).factorial : ℝ)))) := by
    rw [hrew]
    refine mul_pos (half_pos hr0) ?_
    have hu2 : u ^ 2 ≥ 0 := sq_nonneg u
    have hu3 : u ^ 3 ≤ (25 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu 3
    nlinarith
  linarith

private lemma continuous_besselJ_zero_real : Continuous (Real.besselJ 0) := by
  simpa using (Real.contDiff_besselJ_int 0).continuous

private lemma strictAntiOn_besselJ_zero :
    StrictAntiOn (Real.besselJ 0) (Icc (0 : ℝ) (5 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (5 / 2))
    continuous_besselJ_zero_real.continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [Real.deriv_besselJ_zero_eq_neg_besselJ_one]
  exact neg_lt_zero.mpr (besselJ_one_pos_on_Ioc hr.1 hr.2.le)

/-- Enclosure `2.404825 < besselSteadyRadius 2 < 2.404826` for the first positive root
$\ell_0(2) = j_{0,1}$ of $J_0$. -/
theorem besselSteadyRadius_two_bounds :
    (2404825 / 1000000 : ℝ) < besselSteadyRadius 2 ∧
      besselSteadyRadius 2 < (2404826 / 1000000 : ℝ) := by
  let a : ℝ := 2404825 / 1000000
  let b : ℝ := 2404826 / 1000000
  have ha_mem : a ∈ Icc (0 : ℝ) (5 / 2) := ⟨by norm_num [a], by norm_num [a]⟩
  have hb_mem : b ∈ Icc (0 : ℝ) (5 / 2) := ⟨by norm_num [b], by norm_num [b]⟩
  have hja_err := abs_besselJ_zero_sub_j0Taylor_le (r := a) (by norm_num [a]) (N := 10) (by decide)
  have hjb_err := abs_besselJ_zero_sub_j0Taylor_le (r := b) (by norm_num [b]) (N := 10) (by decide)
  have hja_pos : 0 < Real.besselJ 0 a := by
    have h1 : (28 / 100000000 : ℝ) < j0Taylor 10 a := by
      norm_num [j0Taylor, a, Finset.sum_range_succ, Nat.factorial]
    have herr : |Real.besselJ 0 a - j0Taylor 10 a| < 1 / 10000000000 :=
      lt_of_le_of_lt hja_err (by norm_num [a, Nat.factorial])
    have hja2 : j0Taylor 10 a - Real.besselJ 0 a < 1 / 10000000000 := by
      have := (abs_lt.mp herr).1
      linarith
    have hlow : (0 : ℝ) < (28 / 100000000 : ℝ) - 1 / 10000000000 := by norm_num
    have hmid : (28 / 100000000 : ℝ) - 1 / 10000000000 < j0Taylor 10 a - 1 / 10000000000 :=
      sub_lt_sub_right h1 _
    have hup : j0Taylor 10 a - 1 / 10000000000 < Real.besselJ 0 a := sub_lt_comm.mp hja2
    exact hlow.trans (hmid.trans hup)
  have hjb_neg : Real.besselJ 0 b < 0 := by
    have h1 : j0Taylor 10 b < -(22 / 100000000 : ℝ) := by
      norm_num [j0Taylor, b, Finset.sum_range_succ, Nat.factorial]
    have herr : |Real.besselJ 0 b - j0Taylor 10 b| < 1 / 10000000000 :=
      lt_of_le_of_lt hjb_err (by norm_num [b, Nat.factorial])
    have hjb1 : Real.besselJ 0 b - j0Taylor 10 b < 1 / 10000000000 := (abs_lt.mp herr).2
    have hup : Real.besselJ 0 b < j0Taylor 10 b + 1 / 10000000000 :=
      sub_lt_iff_lt_add'.mp hjb1
    have hmid : j0Taylor 10 b + 1 / 10000000000 < -(22 / 100000000 : ℝ) + 1 / 10000000000 := by
      linarith [h1]
    exact (hup.trans hmid).trans (by norm_num)
  have hab : a ≤ b := by norm_num [a, b]
  have hcont : ContinuousOn (Real.besselJ 0) (Icc a b) :=
    continuous_besselJ_zero_real.continuousOn
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hab hcont ⟨hjb_neg.le, hja_pos.le⟩
  have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num [a]) hz_mem.1
  have h0_eq : Real.besselJ ((2 : ℝ) / 2 - 1) (besselSteadyRadius 2) = 0 :=
    besselJ_besselSteadyRadius (by decide)
  norm_num only at h0_eq
  have h_le : besselSteadyRadius 2 ≤ z := by
    obtain ⟨m, hm, hmz⟩ := (Real.besselJ_eq_zero_iff_exists_besselJOrderZero (ν := 0)
      (by norm_num) hz_pos).mp hz0
    rw [hmz, besselSteadyRadius_def]
    norm_num only
    exact (Real.strictMono_besselJOrderZero (ν := 0) (by norm_num)).monotone hm
  have h_lt : besselSteadyRadius 2 < 5 / 2 :=
    h_le.trans_lt (hz_mem.2.trans_lt (by norm_num [b]))
  have hrad_mem : besselSteadyRadius 2 ∈ Icc (0 : ℝ) (5 / 2) :=
    ⟨(besselSteadyRadius_pos (by decide)).le, h_lt.le⟩
  have hrad_eq : besselSteadyRadius 2 = z := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := strictAntiOn_besselJ_zero hrad_mem
        ⟨hz_pos.le, hz_mem.2.trans (by norm_num [b])⟩ hlt
      rw [h0_eq, hz0] at this
      exact lt_irrefl 0 this
    · have := strictAntiOn_besselJ_zero ⟨hz_pos.le, hz_mem.2.trans (by norm_num [b])⟩
        hrad_mem hgt
      rw [h0_eq, hz0] at this
      exact lt_irrefl 0 this
  rw [hrad_eq]
  refine ⟨lt_of_le_of_ne hz_mem.1 ?_, lt_of_le_of_ne hz_mem.2 ?_⟩
  · intro heq; change a = z at heq; rw [← heq] at hz0; linarith
  · intro heq; change z = b at heq; rw [heq] at hz0; linarith

/-- Enclosure `1.2484591 < ∫_0^{\ell_0(2)} r F(r)\,dr < 1.2484592`. -/
theorem integral_rpow_mul_besselProfile_two_bounds :
    (12484591 / 10000000 : ℝ) <
        ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * besselProfile 2 r ∧
      ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * besselProfile 2 r <
        (12484592 / 10000000 : ℝ) := by
  let a : ℝ := 2404825 / 1000000
  let b : ℝ := 2404826 / 1000000
  have hrad := besselSteadyRadius_two_bounds
  have hI1_eq : ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * besselProfile 2 r =
      besselSteadyRadius 2 * Real.besselJ 1 (besselSteadyRadius 2) := by
    rw [integral_rpow_mul_besselProfile (by decide) (besselSteadyRadius_pos (by decide)).le]
    norm_num
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun x : ℝ ↦ x * Real.besselJ 1 x) (r * Real.besselJ 0 r) r := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0
      have hd1 : DifferentiableAt ℝ (Real.besselJ 1) 0 := by
        simpa using (Real.contDiff_besselJ_int 1).differentiable (by simp) (0 : ℝ)
      exact ((hasDerivAt_id (0 : ℝ)).mul hd1.hasDerivAt).congr_deriv (by simp)
    · rcases lt_or_gt_of_ne hr0 with hrneg | hrpos
      · have hpos : 0 < -r := neg_pos.mpr hrneg
        have h1 := Real.hasDerivAt_rpow_add_one_mul_besselJ_add_one 0 hpos
        have hcomp : HasDerivAt (fun x : ℝ ↦ (-x) ^ (0 + 1 : ℝ) * Real.besselJ (0 + 1) (-x))
            ((-r) ^ (0 + 1 : ℝ) * Real.besselJ 0 (-r) * -1) r :=
          h1.comp r (hasDerivAt_neg r)
        have hfun : (fun x : ℝ ↦ (-x) ^ (0 + 1 : ℝ) * Real.besselJ (0 + 1) (-x)) =
            fun x : ℝ ↦ x * Real.besselJ 1 x := by
          funext x
          have hneg : Real.besselJ 1 (-x) = -Real.besselJ 1 x := by
            simpa using Real.besselJ_int_neg 1 x
          simp only [zero_add, Real.rpow_one, hneg]
          ring
        rw [hfun] at hcomp
        have h0neg : Real.besselJ 0 (-r) = Real.besselJ 0 r := by
          simpa using Real.besselJ_int_neg 0 r
        have hpow_r : (-r) ^ (0 + 1 : ℝ) = -r := by rw [zero_add, Real.rpow_one]
        convert hcomp using 1
        rw [hpow_r, h0neg]
        ring
      · simpa using Real.hasDerivAt_rpow_add_one_mul_besselJ_add_one 0 hrpos
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := besselSteadyRadius 2)
    (fun r _ ↦ hderiv r)
    ((continuous_id.mul continuous_besselJ_zero_real).intervalIntegrable _ _)
  have hJ0_bd : ∀ r ∈ Icc a (besselSteadyRadius 2), |r * Real.besselJ 0 r| ≤ 1 / 100000 := by
    intro r hr
    have hr_nonneg : 0 ≤ r := le_trans (by norm_num [a]) hr.1
    have hr_le : r ≤ 5 / 2 := hr.2.trans (hrad.2.le.trans (by norm_num [b]))
    have h0_le : 0 ≤ Real.besselJ 0 r := by
      have h0eq : Real.besselJ 0 (besselSteadyRadius 2) = 0 := by
        simpa using besselJ_besselSteadyRadius (d := 2) (by decide)
      nth_rw 1 [← h0eq]
      exact (strictAntiOn_besselJ_zero.antitoneOn) ⟨hr_nonneg, hr_le⟩
        ⟨(besselSteadyRadius_pos (by decide)).le, hrad.2.le.trans (by norm_num [b])⟩ hr.2
    have h_le_a : Real.besselJ 0 r ≤ Real.besselJ 0 a :=
      (strictAntiOn_besselJ_zero.antitoneOn) ⟨by norm_num [a], by norm_num [a]⟩
        ⟨hr_nonneg, hr_le⟩ hr.1
    have hja_err :=
      abs_besselJ_zero_sub_j0Taylor_le (r := a) (by norm_num [a]) (N := 10) (by decide)
    have hja_hi : Real.besselJ 0 a < 1 / 1000000 := by
      have h1 : j0Taylor 10 a < 3 / 10000000 := by
        norm_num [j0Taylor, a, Finset.sum_range_succ, Nat.factorial]
      have herr : |Real.besselJ 0 a - j0Taylor 10 a| < 1 / 10000000000 :=
        lt_of_le_of_lt hja_err (by norm_num [a, Nat.factorial])
      rcases abs_sub_le_iff.mp herr.le with ⟨hja1, hja2⟩
      linarith
    rw [abs_mul, abs_of_nonneg hr_nonneg, abs_of_nonneg h0_le]
    have hJ0_lt : Real.besselJ 0 r ≤ 1 / 1000000 := h_le_a.trans hja_hi.le
    have hmul : r * Real.besselJ 0 r ≤ (5 / 2 : ℝ) * (1 / 1000000) := by gcongr
    linarith
  have hint_bd : |besselSteadyRadius 2 * Real.besselJ 1 (besselSteadyRadius 2) -
      a * Real.besselJ 1 a| ≤ 1 / 10000000000 := by
    rw [← hftc]
    have hmono := (intervalIntegral.abs_integral_le_integral_abs hrad.1.le).trans
      (intervalIntegral.integral_mono_on hrad.1.le
        ((continuous_id.mul continuous_besselJ_zero_real).abs.intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _) fun r hr ↦ hJ0_bd r hr)
    refine hmono.trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : besselSteadyRadius 2 - a ≤ 1 / 1000000 := by linarith [hrad.2]
    nlinarith
  have hj1a_err := abs_besselJ_one_sub_j1Taylor_le (r := a) (by norm_num [a]) (by norm_num [a])
    (N := 10) (by decide)
  have hj1a_lo : (51914761 / 100000000 : ℝ) < Real.besselJ 1 a := by
    have h1 : (519147617 / 1000000000 : ℝ) < j1Taylor 10 a := by
      norm_num [j1Taylor, a, Finset.sum_range_succ, Nat.factorial]
    have h2 : 2 * ((a / 2) ^ (2 * 10 + 1) / (((10 : ℕ).factorial : ℝ) * ((11 : ℕ).factorial : ℝ))) <
        1 / 10000000000 := by
      norm_num [a, Nat.factorial]
    rcases abs_sub_le_iff.mp hj1a_err with ⟨hj1, hj2⟩
    linarith
  have hj1a_hi : Real.besselJ 1 a < (51914762 / 100000000 : ℝ) := by
    have h1 : j1Taylor 10 a < (519147618 / 1000000000 : ℝ) := by
      norm_num [j1Taylor, a, Finset.sum_range_succ, Nat.factorial]
    have h2 : 2 * ((a / 2) ^ (2 * 10 + 1) / (((10 : ℕ).factorial : ℝ) * ((11 : ℕ).factorial : ℝ))) <
        1 / 10000000000 := by
      norm_num [a, Nat.factorial]
    rcases abs_sub_le_iff.mp hj1a_err with ⟨hj1, hj2⟩
    linarith
  rw [hI1_eq]
  rcases abs_sub_le_iff.mp hint_bd with ⟨hint1, hint2⟩
  constructor
  · have hmul : (2404825 / 1000000 : ℝ) * (51914761 / 100000000 : ℝ) < a * Real.besselJ 1 a := by
      dsimp [a]; nlinarith
    linarith
  · have hmul : a * Real.besselJ 1 a < (2404825 / 1000000 : ℝ) * (51914762 / 100000000 : ℝ) := by
      dsimp [a]; nlinarith
    linarith

/-- Enclosure `0.5191470 < J_1(\ell_0(2)) < 0.5191480`. -/
theorem besselJ_one_besselSteadyRadius_two_bounds :
    (5191470 / 10000000 : ℝ) < Real.besselJ 1 (besselSteadyRadius 2) ∧
      Real.besselJ 1 (besselSteadyRadius 2) < (5191480 / 10000000 : ℝ) := by
  have hrad := besselSteadyRadius_two_bounds
  have hI1 := integral_rpow_mul_besselProfile_two_bounds
  rw [integral_rpow_mul_besselProfile (by decide) (besselSteadyRadius_pos (by decide)).le] at hI1
  norm_num at hI1
  have hpos : 0 < besselSteadyRadius 2 := besselSteadyRadius_pos (by decide)
  constructor <;> nlinarith

private lemma y0_at_besselSteadyRadius_two_hasSum :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (harmonic j : ℝ) *
        (besselSteadyRadius 2 / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2))
      (-(Real.pi / 2) * Real.besselY 0 (besselSteadyRadius 2)) := by
  let x := besselSteadyRadius 2
  have hx0 : 0 < x := besselSteadyRadius_pos (by decide)
  have hY_eq : Real.pi * Real.besselY 0 x = 2 * deriv (fun t : ℝ ↦ Real.besselJ t x) 0 := by
    apply Complex.ofReal_injective
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    have hC := Complex.besselY_intCast (0 : ℤ) (Complex.ofReal_ne_zero.mpr hx0.ne')
    rw [Complex.ofReal_mul, Real.ofReal_besselY_of_pos 0 hx0,
      show ((0 : ℝ) : ℂ) = ((0 : ℤ) : ℂ) by norm_num, hC]
    have hd := Real.deriv_besselJ_order_ofReal hx0 0
    have hneg0 : -(0 : ℂ) = 0 := neg_zero
    simp only [Int.cast_zero, zpow_zero, one_mul]
    rw [hneg0]
    simp only [Complex.ofReal_zero] at hd
    rw [← hd]
    push_cast
    field_simp [hpiC]
    ring
  have hs1 := Real.hasSum_deriv_order_besselJ_natCast hx0 0
  have hs0 := (hasSum_besselJ_zero x).mul_right (Real.log (x / 2) + Real.eulerMascheroniConstant)
  have hJ0 : Real.besselJ 0 x = 0 := by simpa using besselJ_besselSteadyRadius (d := 2) (by decide)
  rw [hJ0, zero_mul] at hs0
  have hsub := hs0.sub hs1
  have hfun : (fun j : ℕ ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) *
        (Real.log (x / 2) + Real.eulerMascheroniConstant) -
      (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 0) / ((j.factorial : ℝ) * ((j + 0).factorial : ℝ)) *
        (Real.log (x / 2) + Real.eulerMascheroniConstant - (harmonic (j + 0) : ℝ))) =
      fun j : ℕ ↦
        (-1 : ℝ) ^ j * (harmonic j : ℝ) * (x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) := by
    funext j
    simp only [add_zero]
    ring
  rw [hfun, zero_sub] at hsub
  convert hsub using 1
  linarith [hY_eq]

/-- Enclosure `0.509922 < Y_0(\ell_0(2)) < 0.509927`. -/
theorem besselY_zero_besselSteadyRadius_two_bounds :
    (509922 / 1000000 : ℝ) < Real.besselY 0 (besselSteadyRadius 2) ∧
      Real.besselY 0 (besselSteadyRadius 2) < (509927 / 1000000 : ℝ) := by
  let x := besselSteadyRadius 2
  let a : ℝ := 2404825 / 1000000
  let b : ℝ := 2404826 / 1000000
  have hrad := besselSteadyRadius_two_bounds
  let f : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (harmonic j : ℝ) * (x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)
  have hstep : ∀ k : ℕ, |f (10 + k + 1)| ≤ (1 / 2 : ℝ) * |f (10 + k)| := by
    intro k
    have hx_le : (x / 2) ^ 2 ≤ 2 := by
      have : x ≤ 5 / 2 := hrad.2.le.trans (by norm_num [b])
      have : 0 ≤ x := (besselSteadyRadius_pos (by decide)).le
      nlinarith
    have hH_nn : 0 ≤ (harmonic (10 + k) : ℝ) := harmonic_nonneg_real (10 + k)
    have hH_ge : (1 : ℝ) ≤ (harmonic (10 + k) : ℝ) := harmonic_ge_one_real (by omega)
    have hH_ratio : (harmonic (10 + k + 1) : ℝ) ≤ 2 * (harmonic (10 + k) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      have h1 : (((10 + k : ℝ) + 1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hfac_ge : (8 : ℝ) ≤ ((10 + k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (11 : ℝ) ≤ ((10 + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 11 ≤ 10 + k + 1)
      nlinarith
    have hpow_nn1 : 0 ≤ (x / 2) ^ (2 * (10 + k + 1)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hpow_nn2 : 0 ≤ (x / 2) ^ (2 * (10 + k)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hsq1 : 0 ≤ (((10 + k + 1).factorial : ℝ) ^ 2) := sq_nonneg _
    have hsq2 : 0 ≤ (((10 + k).factorial : ℝ) ^ 2) := sq_nonneg _
    dsimp only [f]
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, abs_neg_one_pow,
      one_mul, one_mul, abs_of_nonneg (harmonic_nonneg_real _), abs_of_nonneg hH_nn,
      abs_of_nonneg hpow_nn1, abs_of_nonneg hpow_nn2, abs_of_nonneg hsq1, abs_of_nonneg hsq2]
    have hpow : (x / 2) ^ (2 * (10 + k + 1)) = (x / 2) ^ (2 * (10 + k)) * (x / 2) ^ 2 := by
      rw [show 2 * (10 + k + 1) = 2 * (10 + k) + 2 by omega, pow_add]
    have hfac_eq : (((10 + k + 1).factorial : ℝ) ^ 2) =
        (((10 + k + 1 : ℕ) : ℝ) ^ 2) * (((10 + k).factorial : ℝ) ^ 2) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
    rw [hpow, hfac_eq]
    have hrest_nn : 0 ≤ (harmonic (10 + k) : ℝ) * (x / 2) ^ (2 * (10 + k)) /
        (((10 + k).factorial : ℝ) ^ 2) :=
      div_nonneg (mul_nonneg hH_nn hpow_nn2) hsq2
    calc (harmonic (10 + k + 1) : ℝ) * ((x / 2) ^ (2 * (10 + k)) * (x / 2) ^ 2) /
          ((((10 + k + 1 : ℕ) : ℝ) ^ 2) * (((10 + k).factorial : ℝ) ^ 2))
        ≤ (2 * (harmonic (10 + k) : ℝ)) * ((x / 2) ^ (2 * (10 + k)) * 2) /
            (8 * (((10 + k).factorial : ℝ) ^ 2)) := by
          gcongr
      _ = (1 / 2 : ℝ) * ((harmonic (10 + k) : ℝ) * (x / 2) ^ (2 * (10 + k)) /
            (((10 + k).factorial : ℝ) ^ 2)) := by ring
  have htail := tsum_sub_sum_le_two_mul_of_ratio_half y0_at_besselSteadyRadius_two_hasSum 10 hstep
  have htail_num : 2 * |f 10| ≤ 1 / 10000000000 := by
    have hx_le : x ≤ b := hrad.2.le
    have hx0 : 0 ≤ x := (besselSteadyRadius_pos (by decide)).le
    have hpow_le : (x / 2) ^ (2 * 10) ≤ (b / 2) ^ (2 * 10) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hpow_nn : 0 ≤ (x / 2) ^ (2 * 10) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hsq : 0 ≤ (((10 : ℕ).factorial : ℝ) ^ 2) := sq_nonneg _
    dsimp only [f]
    rw [abs_div, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_nonneg (harmonic_nonneg_real 10), abs_of_nonneg hpow_nn, abs_of_nonneg hsq]
    have hle : 2 * ((harmonic 10 : ℝ) * (x / 2) ^ (2 * 10) / (((10 : ℕ).factorial : ℝ) ^ 2)) ≤
        2 * ((harmonic 10 : ℝ) * (b / 2) ^ (2 * 10) / (((10 : ℕ).factorial : ℝ) ^ 2)) := by
      have hH10 : 0 ≤ (harmonic 10 : ℝ) := harmonic_nonneg_real 10
      gcongr
    refine hle.trans ?_
    norm_num [harmonic_succ, harmonic_zero, b, Nat.factorial]
  have hsum_diff : |∑ j ∈ Finset.range 10, f j - y0HarmonicTaylor 10 a| ≤ 3 / 1000000 := by
    have hrew : ∑ j ∈ Finset.range 10, f j - y0HarmonicTaylor 10 a =
        ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * (harmonic j : ℝ) / ((j.factorial : ℝ) ^ 2) *
          ((x / 2) ^ (2 * j) - (a / 2) ^ (2 * j)) := by
      dsimp only [f, y0HarmonicTaylor]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ j ∈ Finset.range 10,
        |(-1 : ℝ) ^ j * (harmonic j : ℝ) / ((j.factorial : ℝ) ^ 2) *
          ((x / 2) ^ (2 * j) - (a / 2) ^ (2 * j))| ≤
        (harmonic j : ℝ) / ((j.factorial : ℝ) ^ 2) *
          ((b / 2) ^ (2 * j) - (a / 2) ^ (2 * j)) := by
      intro j _
      have ha_le_x : a / 2 ≤ x / 2 := by linarith [hrad.1]
      have hx_le_b : x / 2 ≤ b / 2 := by linarith [hrad.2]
      have hpow1 : (a / 2) ^ (2 * j) ≤ (x / 2) ^ (2 * j) :=
        pow_le_pow_left₀ (by norm_num [a]) ha_le_x _
      have hpow2 : (x / 2) ^ (2 * j) ≤ (b / 2) ^ (2 * j) :=
        pow_le_pow_left₀ (by linarith [hrad.1, show (0 : ℝ) ≤ a by norm_num [a]]) hx_le_b _
      have hsq : 0 ≤ ((j.factorial : ℝ) ^ 2) := sq_nonneg _
      have hHj : 0 ≤ (harmonic j : ℝ) := harmonic_nonneg_real j
      rw [abs_mul, abs_div, abs_mul, abs_neg_one_pow, one_mul,
        abs_of_nonneg hHj, abs_of_nonneg hsq, abs_of_nonneg (sub_nonneg.mpr hpow1)]
      have hfac_nn : 0 ≤ (harmonic j : ℝ) / ((j.factorial : ℝ) ^ 2) := div_nonneg hHj hsq
      gcongr
    refine (Finset.sum_le_sum hterm_le).trans ?_
    norm_num [harmonic_succ, harmonic_zero, a, b, Finset.sum_range_succ, Nat.factorial]
  have hy0_sum_bd : |-(Real.pi / 2) * Real.besselY 0 x - y0HarmonicTaylor 10 a| ≤
      31 / 10000000 := by
    have htail' : |-(Real.pi / 2) * Real.besselY 0 x - ∑ j ∈ Finset.range 10, f j| ≤
        1 / 10000000000 := htail.trans htail_num
    have hsplit : -(Real.pi / 2) * Real.besselY 0 x - y0HarmonicTaylor 10 a =
        (-(Real.pi / 2) * Real.besselY 0 x - ∑ j ∈ Finset.range 10, f j) +
        (∑ j ∈ Finset.range 10, f j - y0HarmonicTaylor 10 a) := by ring
    rw [hsplit]
    have htri := (abs_add_le _ _).trans (add_le_add htail' hsum_diff)
    linarith
  have hy0_num_lo : -(8009873 / 10000000 : ℝ) < y0HarmonicTaylor 10 a := by
    norm_num [y0HarmonicTaylor, harmonic_succ, harmonic_zero, a, Finset.sum_range_succ,
      Nat.factorial]
  have hy0_num_hi : y0HarmonicTaylor 10 a < -(8009871 / 10000000 : ℝ) := by
    norm_num [y0HarmonicTaylor, harmonic_succ, harmonic_zero, a, Finset.sum_range_succ,
      Nat.factorial]
  rcases abs_sub_le_iff.mp hy0_sum_bd with ⟨hy0_1, hy0_2⟩
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hprod_lo : (1601967 / 1000000 : ℝ) < Real.pi * Real.besselY 0 x := by linarith
  have hprod_hi : Real.pi * Real.besselY 0 x < (1601982 / 1000000 : ℝ) := by linarith
  have hy0_pos : 0 < Real.besselY 0 x := by nlinarith
  constructor <;> nlinarith

/-- Enclosure `0.5636365 < ∫_0^{\ell_0(2)} r F(r)^3\,dr < 0.5636372`. -/
theorem integral_rpow_mul_besselProfile_cube_two_bounds :
    (5636365 / 10000000 : ℝ) <
        ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * (besselProfile 2 r) ^ 3 ∧
      ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * (besselProfile 2 r) ^ 3 <
        (5636372 / 10000000 : ℝ) := by
  let a : ℝ := 2404825 / 1000000
  let b : ℝ := 2404826 / 1000000
  have hrad := besselSteadyRadius_two_bounds
  have hrew : ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * (besselProfile 2 r) ^ 3 =
      ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r * (Real.besselJ 0 r) ^ 3 := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [besselProfile_two_eq_besselJ0]; norm_num
  have hcont : Continuous (fun r : ℝ ↦ r * (Real.besselJ 0 r) ^ 3) :=
    continuous_id.mul (continuous_besselJ_zero_real.pow 3)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a)
    (hcont.intervalIntegrable (μ := volume) a (besselSteadyRadius 2))
  have htail_bd :
      |∫ r in a..(besselSteadyRadius 2), r * (Real.besselJ 0 r) ^ 3| ≤ 1 / 10000000000 := by
    have hpt :
        ∀ r ∈ Icc a (besselSteadyRadius 2), |r * (Real.besselJ 0 r) ^ 3| ≤ 1 / 10000 := by
      intro r hr
      have hr0 : 0 ≤ r := le_trans (by norm_num [a]) hr.1
      have hr_le : r ≤ 5 / 2 := hr.2.trans (hrad.2.le.trans (by norm_num [b]))
      have h0_le : 0 ≤ Real.besselJ 0 r := by
        have h0eq : Real.besselJ 0 (besselSteadyRadius 2) = 0 := by
          simpa using besselJ_besselSteadyRadius (d := 2) (by decide)
        nth_rw 1 [← h0eq]
        exact (strictAntiOn_besselJ_zero.antitoneOn) ⟨hr0, hr_le⟩
          ⟨(besselSteadyRadius_pos (by decide)).le, hrad.2.le.trans (by norm_num [b])⟩ hr.2
      have h_le_a : Real.besselJ 0 r ≤ Real.besselJ 0 a :=
        (strictAntiOn_besselJ_zero.antitoneOn) ⟨by norm_num [a], by norm_num [a]⟩
          ⟨hr0, hr_le⟩ hr.1
      have hja_err := abs_besselJ_zero_sub_j0Taylor_le (r := a) (by norm_num [a])
        (N := 10) (by decide)
      have hja_hi : Real.besselJ 0 a < 1 / 100000 := by
        have h1 : j0Taylor 10 a < 3 / 10000000 := by
          norm_num [j0Taylor, a, Finset.sum_range_succ, Nat.factorial]
        have h2 : 2 * ((a / 2) ^ (2 * 10) / (((10 : ℕ).factorial : ℝ) ^ 2)) <
            1 / 10000000000 := by
          norm_num [a, Nat.factorial]
        rcases abs_sub_le_iff.mp hja_err with ⟨hja1, hja2⟩
        linarith
      rw [abs_mul, abs_of_nonneg hr0, abs_pow, abs_of_nonneg h0_le]
      have hcub : Real.besselJ 0 r ^ 3 ≤ (1 / 100000 : ℝ) ^ 3 :=
        pow_le_pow_left₀ h0_le (h_le_a.trans hja_hi.le) 3
      have hmul : r * Real.besselJ 0 r ^ 3 ≤ (5 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 3 := by
        gcongr
      linarith
    have hmono := (intervalIntegral.abs_integral_le_integral_abs hrad.1.le).trans
      (intervalIntegral.integral_mono_on hrad.1.le
        (hcont.abs.intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _) hpt)
    refine hmono.trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : besselSteadyRadius 2 - a ≤ 1 / 1000000 := by linarith [hrad.2]
    nlinarith
  let poly8 : ℝ → ℝ := fun r ↦ j0Taylor 8 r
  have hpoly8_int : IntervalIntegrable (fun r : ℝ ↦ r * (poly8 r) ^ 3) volume 0 a :=
    Continuous.intervalIntegrable (by dsimp [poly8, j0Taylor]; fun_prop) 0 a
  have happrox : |(∫ r in (0 : ℝ)..a, r * (Real.besselJ 0 r) ^ 3) -
      (∫ r in (0 : ℝ)..a, r * (poly8 r) ^ 3)| ≤ 3 / 100000000 := by
    rw [← intervalIntegral.integral_sub (hcont.intervalIntegrable (μ := volume) 0 a)
      hpoly8_int]
    let C : ℝ := (31 / 10 : ℝ) * (2 / ((2 : ℝ) ^ 16 * (((8 : ℕ).factorial : ℝ) ^ 2)))
    have hpt : ∀ r ∈ Icc (0 : ℝ) a,
        |r * (Real.besselJ 0 r) ^ 3 - r * (poly8 r) ^ 3| ≤ C * r ^ 17 := by
      intro r hr
      have hr0 : 0 ≤ r := hr.1
      have hr_le : r ≤ 5 / 2 := hr.2.trans (by norm_num [a])
      have herr := abs_besselJ_zero_sub_j0Taylor_le (r := r)
        (by rw [abs_of_nonneg hr0]; exact hr_le) (N := 8) (by decide)
      have herr_bd : |Real.besselJ 0 r - poly8 r| ≤ 3 / 100000000 := by
        refine herr.trans ?_
        have hpow : (r / 2) ^ (2 * 8) ≤ (a / 2) ^ (2 * 8) :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hr.2 (by norm_num)) _
        have hnum : 2 * ((a / 2) ^ (2 * 8) / (((8 : ℕ).factorial : ℝ) ^ 2)) ≤ 3 / 100000000 := by
          norm_num [a, Nat.factorial]
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity))
          (by norm_num)).trans hnum
      have herr_r16 : |Real.besselJ 0 r - poly8 r| ≤
          (2 / ((2 : ℝ) ^ 16 * (((8 : ℕ).factorial : ℝ) ^ 2))) * r ^ 16 := by
        refine herr.trans_eq ?_
        rw [div_pow, show 2 * 8 = 16 by norm_num]; ring
      have hJ_le : |Real.besselJ 0 r| ≤ 1 := by simpa using Real.abs_besselJ_int_le_one 0 r
      have hP_le : |poly8 r| ≤ 1 + 3 / 100000000 := by
        have := abs_sub_abs_le_abs_sub (poly8 r) (Real.besselJ 0 r)
        rw [abs_sub_comm] at this
        linarith
      have hfac : r * (Real.besselJ 0 r) ^ 3 - r * (poly8 r) ^ 3 =
          r * (Real.besselJ 0 r - poly8 r) *
            ((Real.besselJ 0 r) ^ 2 + Real.besselJ 0 r * poly8 r + (poly8 r) ^ 2) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg hr0]
      have hquad : |(Real.besselJ 0 r) ^ 2 + Real.besselJ 0 r * poly8 r + (poly8 r) ^ 2| ≤
          31 / 10 := by
        have h1 : |(Real.besselJ 0 r) ^ 2| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hJ_le
        have h2 : |Real.besselJ 0 r * poly8 r| ≤ 1 + 3 / 100000000 := by
          rw [abs_mul]; nlinarith [abs_nonneg (Real.besselJ 0 r), abs_nonneg (poly8 r)]
        have h3 : |(poly8 r) ^ 2| ≤ (1 + 3 / 100000000) ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hP_le 2
        have htri :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
        linarith
      have hnn1 : 0 ≤ |Real.besselJ 0 r - poly8 r| := abs_nonneg _
      have hnn2 : 0 ≤ |(Real.besselJ 0 r) ^ 2 + Real.besselJ 0 r * poly8 r + (poly8 r) ^ 2| :=
        abs_nonneg _
      have hmul1 : r * |Real.besselJ 0 r - poly8 r| ≤
          (2 / ((2 : ℝ) ^ 16 * (((8 : ℕ).factorial : ℝ) ^ 2))) * r ^ 17 := by
        have h := mul_le_mul_of_nonneg_left herr_r16 hr0
        refine h.trans_eq ?_
        rw [show r ^ 17 = r * r ^ 16 by rw [pow_succ]; ring]; ring
      have hmul2 : r * |Real.besselJ 0 r - poly8 r| *
            |(Real.besselJ 0 r) ^ 2 + Real.besselJ 0 r * poly8 r + (poly8 r) ^ 2| ≤
          ((2 / ((2 : ℝ) ^ 16 * (((8 : ℕ).factorial : ℝ) ^ 2))) * r ^ 17) * (31 / 10) :=
        mul_le_mul hmul1 hquad hnn2 (by positivity)
      refine hmul2.trans_eq ?_
      dsimp [C]; ring
    have hmono :=
      (intervalIntegral.abs_integral_le_integral_abs (by norm_num [a] : (0 : ℝ) ≤ a)).trans
        (intervalIntegral.integral_mono_on (by norm_num [a] : (0 : ℝ) ≤ a)
          ((hcont.intervalIntegrable (μ := volume) 0 a).sub hpoly8_int).abs
          (Continuous.intervalIntegrable (by fun_prop) 0 a) hpt)
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    norm_num [C, a, Nat.factorial]
  let c : Fin 22 → ℝ := ![
    1, -3 / 4, 15 / 64, -31 / 768, 71 / 16384, -517 / 1638400, 11723 / 707788800,
    -2021 / 3082813440, 179813 / 8878502707200, -481093 / 958878292377600,
    1302139 / 127850438983680000, -1399 / 8117488189440000, 829 / 336648470192455680,
    -1681 / 56108078365409280000, 3553 / 11404486447013560320000,
    -2300083 / 831387061987288547328000000, 30829 / 1478021443532957417472000000,
    -1403 / 10641754393437293405798400000, 3137 / 4597237897964910751304908800000,
    -17 / 6129650530619881001739878400000, 1 / 122593010612397620034797568000000,
    -1 / 72084690240089800580460969984000000]
  have hpoly_eq : ∀ r : ℝ, (poly8 r) ^ 3 = ∑ m : Fin 22, c m * r ^ (2 * (m : ℕ)) := by
    intro r
    simp only [poly8, j0Taylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, c,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.factorial]
    ring
  have hint_poly : ∫ r in (0 : ℝ)..a, r * (poly8 r) ^ 3 =
      ∑ m : Fin 22, c m * (a ^ (2 * (m : ℕ) + 2) / ((2 * (m : ℕ) + 2 : ℕ) : ℝ)) := by
    have hfun : (fun r : ℝ ↦ r * (poly8 r) ^ 3) =
        fun r : ℝ ↦ ∑ m : Fin 22, c m * r ^ (2 * (m : ℕ) + 1) := by
      funext r
      rw [hpoly_eq r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ]; ring
    rw [hfun, (intervalIntegral_finset_sum_local Finset.univ
      (fun m r ↦ c m * r ^ (2 * (m : ℕ) + 1)) 0 a
      fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 a).2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
      show (2 * (m : ℕ) + 1) + 1 = 2 * (m : ℕ) + 2 by omega]
    push_cast; ring
  have hpoly_lo : (56363682 / 100000000 : ℝ) < ∫ r in (0 : ℝ)..a, r * (poly8 r) ^ 3 := by
    rw [hint_poly]
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, c, a]
  have hpoly_hi : ∫ r in (0 : ℝ)..a, r * (poly8 r) ^ 3 < (56363683 / 100000000 : ℝ) := by
    rw [hint_poly]
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, c, a]
  rw [hrew, ← hsplit]
  rcases abs_le.mp htail_bd with ⟨ht1, ht2⟩
  rcases abs_sub_le_iff.mp happrox with ⟨ha1, ha2⟩
  constructor <;> linarith

end BesselTwoBounds

end Papers.arxiv_2012_12096

end
