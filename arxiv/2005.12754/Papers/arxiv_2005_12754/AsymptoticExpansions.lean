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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2005_12754.AdjointIBP
public import Papers.arxiv_2005_12754.FresnelImproperIntegral
public import Papers.arxiv_2005_12754.GeneralizedFresnel
public import Papers.arxiv_2005_12754.OscillatoryExistence
public import Papers.arxiv_2005_12754.SymbolClass

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Asymptotic Expansions of Power-Phase Oscillatory Integrals

This module formalizes Section 5 of Nagano and Miyazaki (`arXiv:2005.12754`): the parity-signed
generalized Fresnel integral `generalizedFresnelSignPow`, the integral Taylor remainder amplitude
`taylorAvgDeriv`, the half-line and full-line asymptotic expansions with uniform remainder bounds,
and the odd-degree, even-degree, Fourier, and stationary quadratic specializations in quantitative
`1 ≤ lam` and Landau `=O[atTop]` forms, proved in Lean with standard Lean axioms.

## Main declarations & source correspondence

- Definition 5.1: `generalizedFresnelSignPow`,
  `generalizedFresnelSignPow_def`, `tildeI_signPow_eq_generalizedFresnelSignPow`,
  `hasOscillatoryIntegralOn_generalizedFresnelSignPow`.
- Integral Taylor remainder & origin jet norm: `taylorAvgDeriv`,
  `eq_sum_taylor_add_taylorAvgDeriv`, `inClassA_taylorAvgDeriv`,
  `symbolSeminorm_taylorAvgDeriv_le`, `maxDerivZero`.
- Theorem 5.2 (i)–(ii): `remainderI`, `thm_th02_part1_eq`, `thm_th02_part1_bound`,
  `thm_th02_part1`, `tildec`, `tildec_eq_Gamma`, `tildeR`, `thm_th02_part2_eq`,
  `thm_th02_part2_bound`, `thm_th02_part2`.
- Corollary 5.3 (i)–(iv): `cor_cor01_part1_bound`, `cor_cor01_part1`, `cor_cor01_part2_bound`,
  `cor_cor01_part2`, `cor_cor01_part3_bound`, `cor_cor01_part3`, `cor_cor01_part4_bound`,
  `cor_cor01_part4`.

## Formalization notes

- Theorem 5.2 (i)–(ii): the source writes `(1 / N!) x^N a^{(N)}(θ x)` with a constant
  `0 < θ < 1`, which need not exist for complex-valued amplitudes. Replacing `a^{(N)}(θ x)` by
  `taylorAvgDeriv N a x = ∫ t in 0..1, N (1 - t)^{N - 1} a^{(N)}(t x) dt` preserves both the exact
  remainder identity and the exact seminorm order `N + l_0 + l_{p, N + 1}`.
-/

public section

namespace Papers.arxiv_2005_12754

open Asymptotics Filter MeasureTheory Real Set Topology
open scoped ContDiff SchwartzMap

noncomputable section

/-! ### Parity-signed generalized Fresnel integrals -/

private lemma hasOscillatoryIntegralOn_congr {s : Set ℝ} (hs : MeasurableSet s)
    {phi₁ phi₂ : ℝ → ℝ} {a₁ a₂ : ℝ → ℂ} {lam : ℝ} {val : ℂ}
    (hphi : ∀ x ∈ s, phi₁ x = phi₂ x) (ha : ∀ x ∈ s, a₁ x = a₂ x)
    (h : HasOscillatoryIntegralOn s phi₁ a₁ lam val) :
    HasOscillatoryIntegralOn s phi₂ a₂ lam val := by
  refine ⟨fun χ hχ ε hε ↦ (h.integrable_cutoff χ hχ ε hε).congr_fun
    (fun x hx ↦ by dsimp only; rw [hphi x hx, ha x hx]) hs,
    fun χ hχ ↦ (h.tendsto_cutoff χ hχ).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε _
  exact setIntegral_congr_fun hs fun x hx ↦ by rw [hphi x hx, ha x hx]

private lemma signPow_mul_or {s : ℝ} (hs : s = 1 ∨ s = -1) (m : ℕ) :
    s * (signPow m : ℝ) = 1 ∨ s * (signPow m : ℝ) = -1 := by
  have hsp : signPow m = 1 ∨ signPow m = -1 := sq_eq_one_iff.mp (signPow_sq m)
  rcases hsp with h1 | h1 <;> rcases hs with h2 | h2 <;> simp [h1, h2]

/-- Parity-signed generalized Fresnel integral value
$\tilde{I}_{m,k}^{s (-1)^m} := m^{-1} \exp(s (-1)^m i \frac{\pi}{2} \frac{k}{m}) \Gamma(k / m)$
associated with natural-power phases under reflection $x = -y$. -/
@[expose] def generalizedFresnelSignPow (s : ℝ) (m k : ℕ) : ℂ :=
  generalizedFresnel (s * (signPow m : ℝ)) (m : ℂ) (k : ℂ)

/-- Closed-form Gamma representation of `generalizedFresnelSignPow`. -/
theorem generalizedFresnelSignPow_def (s : ℝ) (m k : ℕ) :
    generalizedFresnelSignPow s m k = (m : ℂ)⁻¹ *
      Complex.exp ((s : ℂ) * (signPow m : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) *
        ((k : ℂ) / (m : ℂ))) * Complex.Gamma ((k : ℂ) / (m : ℂ)) := by
  rw [generalizedFresnelSignPow, generalizedFresnel_def]; congr 2; congr 1; push_cast; ring

/-- Unit-amplitude `tildeI` with sign `s * (-1)^m` equals `generalizedFresnelSignPow s m k`. -/
theorem tildeI_signPow_eq_generalizedFresnelSignPow {s : ℝ} (hs : s = 1 ∨ s = -1)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    tildeI (s * (signPow m : ℝ)) (m : ℝ) (k : ℝ) (fun _ ↦ (1 : ℂ)) 1 =
      generalizedFresnelSignPow s m k :=
  tildeI_const_one_eq_generalizedFresnel (signPow_mul_or hs m)
    (by exact_mod_cast hm) (by exact_mod_cast hk)

/-- For `1 ≤ m`, `1 ≤ k`, and `s = ±1`,
$\mathrm{Os}\text{-}\int_0^\infty e^{s (-1)^m i x^m} x^{k-1}\,dx$ converges to
`generalizedFresnelSignPow s m k`. -/
theorem hasOscillatoryIntegralOn_generalizedFresnelSignPow {s : ℝ} (hs : s = 1 ∨ s = -1)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ m)
      (fun x : ℝ ↦ ((x ^ (k - 1) : ℝ) : ℂ)) (s * (signPow m : ℝ))
      (generalizedFresnelSignPow s m k) := by
  refine hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun x _ ↦ Real.rpow_natCast x m)
    (fun x _ ↦ by rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one],
      Real.rpow_natCast])
    (hasOscillatoryIntegralOn_rpow_eq_generalizedFresnel (signPow_mul_or hs m)
      (by exact_mod_cast hm) (by exact_mod_cast hk))

/-! ### Integral Taylor remainder and origin jet norm -/

/-- Probability-weighted integral Taylor remainder derivative
$\int_0^1 N (1 - t)^{N - 1} a^{(N)}(t x)\,dt$ of order `N`. -/
@[expose] def taylorAvgDeriv (N : ℕ) (a : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (((N : ℝ) * (1 - t) ^ (N - 1) : ℝ) : ℂ) * iteratedDeriv N a (t * x)

/-- Unfolding identity for `taylorAvgDeriv`. -/
theorem taylorAvgDeriv_def (N : ℕ) (a : ℝ → ℂ) (x : ℝ) :
    taylorAvgDeriv N a x = ∫ t in (0 : ℝ)..1,
      (((N : ℝ) * (1 - t) ^ (N - 1) : ℝ) : ℂ) * iteratedDeriv N a (t * x) := rfl

private lemma taylorAvgDeriv_step {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (m : ℕ) (x : ℝ) :
    taylorAvgDeriv (m + 1) a x = iteratedDeriv (m + 1) a 0 +
      ((x : ℂ) / ((m + 2 : ℕ) : ℂ)) * taylorAvgDeriv (m + 2) a x := by
  let F : ℝ → ℂ := fun t ↦ -(((1 - t) ^ (m + 1) : ℝ) : ℂ) * iteratedDeriv (m + 1) a (t * x)
  let f₁ : ℝ → ℂ := fun t ↦
    ((((m + 1 : ℕ) : ℝ) * (1 - t) ^ m : ℝ) : ℂ) * iteratedDeriv (m + 1) a (t * x)
  let f₂ : ℝ → ℂ := fun t ↦
    ((((m + 2 : ℕ) : ℝ) * (1 - t) ^ (m + 1) : ℝ) : ℂ) * iteratedDeriv (m + 2) a (t * x)
  have hderiv (t : ℝ) : HasDerivAt F (f₁ t - ((x : ℂ) / ((m + 2 : ℕ) : ℂ)) * f₂ t) t := by
    have hu : HasDerivAt (fun s : ℝ ↦ -(((1 - s) ^ (m + 1) : ℝ) : ℂ))
        ((((m + 1 : ℕ) : ℝ) * (1 - t) ^ m : ℝ) : ℂ) t :=
      ((((hasDerivAt_id t).const_sub 1).pow (m + 1)).ofReal_comp.neg).congr_deriv
        (by simp only [id_eq]; push_cast; ring)
    have hv0 : HasDerivAt (iteratedDeriv (m + 1) a)
        (iteratedDeriv (m + 2) a (t * x)) (t * x) := by
      rw [congrFun (iteratedDeriv_succ (n := m + 1) (f := a)) (t * x)]
      exact ((ha.of_le (by simp)).differentiable_iteratedDeriv' (m + 1) (t * x)).hasDerivAt
    have hv : HasDerivAt (fun s : ℝ ↦ iteratedDeriv (m + 1) a (s * x))
        ((x : ℂ) * iteratedDeriv (m + 2) a (t * x)) t := by
      have hs := hv0.scomp t ((hasDerivAt_id t).mul_const x)
      rwa [one_mul, Complex.real_smul] at hs
    refine (hu.mul hv).congr_deriv ?_
    have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [f₁, f₂]
    rw [Complex.ofReal_mul (((m + 2 : ℕ) : ℝ)) ((1 - t) ^ (m + 1)), Complex.ofReal_natCast]
    linear_combination (((1 - t) ^ (m + 1) : ℝ) : ℂ) * iteratedDeriv (m + 2) a (t * x) *
      div_mul_cancel₀ (x : ℂ) hm2
  have hint (k p : ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ ((((k : ℕ) : ℝ) * (1 - t) ^ p : ℝ) : ℂ) * iteratedDeriv k a (t * x))
      volume 0 1 :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_const.sub continuous_id).pow p))).mul
      ((ha.continuous_iteratedDeriv k (by simp)).comp
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hf₁_int : IntervalIntegrable f₁ volume 0 1 := hint (m + 1) m
  have hf₂_int : IntervalIntegrable f₂ volume 0 1 := hint (m + 2) (m + 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hderiv t) (hf₁_int.sub (hf₂_int.const_mul _))
  rw [show F 1 = 0 by simp [F], show F 0 = -iteratedDeriv (m + 1) a 0 by simp [F], zero_sub,
    neg_neg, intervalIntegral.integral_sub hf₁_int (hf₂_int.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  change taylorAvgDeriv (m + 1) a x -
    ((x : ℂ) / ((m + 2 : ℕ) : ℂ)) * taylorAvgDeriv (m + 2) a x = iteratedDeriv (m + 1) a 0 at hftc
  linear_combination hftc

/-- Exact one-dimensional Taylor expansion with integral remainder `taylorAvgDeriv` (`1 ≤ N`). -/
theorem eq_sum_taylor_add_taylorAvgDeriv {N : ℕ} (hN : 1 ≤ N) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (x : ℝ) :
    a x = (∑ k ∈ Finset.range N, (iteratedDeriv k a 0 / (k.factorial : ℂ)) * (x : ℂ) ^ k) +
      ((x : ℂ) ^ N / (N.factorial : ℂ)) * taylorAvgDeriv N a x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN; clear hN; rw [Nat.add_comm 1 n]
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_zero, mul_one, pow_one, Nat.factorial_one, iteratedDeriv_zero]
    have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ a (s * x)) ((x : ℂ) * deriv a (t * x)) t := by
      have hs := (ha.differentiable (by simp) (t * x)).hasDerivAt.scomp t
        ((hasDerivAt_id t).mul_const x)
      rwa [one_mul, Complex.real_smul] at hs
    have hint : IntervalIntegrable (fun t : ℝ ↦ (x : ℂ) * deriv a (t * x)) volume 0 1 :=
      (continuous_const.mul ((ha.continuous_deriv (by simp)).comp
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ hderiv t) hint
    rw [one_mul, zero_mul, intervalIntegral.integral_const_mul] at hftc
    rw [show taylorAvgDeriv 1 a x = ∫ t in (0 : ℝ)..1, deriv a (t * x) by
      simp [taylorAvgDeriv_def, iteratedDeriv_one], hftc]; ring
  | succ m ih =>
    rw [ih, taylorAvgDeriv_step ha m x, show m + 1 + 1 = m + 2 from rfl,
      Finset.sum_range_succ _ (m + 1),
      show ((m + 2).factorial : ℂ) = ((m + 2 : ℕ) : ℂ) * ((m + 1).factorial : ℂ) by
        rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; rfl,
      pow_succ (x : ℂ) (m + 1)]
    have hm1 : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm1, hm2]; ring

private lemma integral_abs_taylor_weight {N : ℕ} (hN : 1 ≤ N) :
    ∫ t in (0 : ℝ)..1, |(N : ℝ) * (1 - t) ^ (N - 1)| = 1 := by
  have habs : EqOn (fun t : ℝ ↦ |(N : ℝ) * (1 - t) ^ (N - 1)|)
      (fun t : ℝ ↦ (N : ℝ) * (1 - t) ^ (N - 1)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg (sub_nonneg.mpr ht.2) _))
  rw [intervalIntegral.integral_congr habs]
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ N) ((N : ℝ) * (1 - t) ^ (N - 1)) t :=
    ((((hasDerivAt_id t).const_sub 1).pow N).neg).congr_deriv (by simp only [id_eq]; ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (N : ℝ) * (1 - t) ^ (N - 1)) volume 0 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow (N - 1))).intervalIntegrable
      0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hderiv t) hint
  rw [sub_self, zero_pow (by omega : N ≠ 0), neg_zero, zero_sub, sub_zero, one_pow,
    neg_neg] at hftc
  exact hftc

/-- For `-1 ≤ δ` and `a ∈ A^τ_δ(ℝ)`, `taylorAvgDeriv N a` belongs to `A^{(τ + δ N)⁺}_δ(ℝ)`. -/
theorem inClassA_taylorAvgDeriv (N : ℕ) {τ δ : ℝ} (hδ : -1 ≤ δ) {a : ℝ → ℂ}
    (ha : InClassA τ δ a) : InClassA (posPart (τ + δ * (N : ℝ))) δ (taylorAvgDeriv N a) :=
  inClassA_integral_comp_mul (ha.iteratedDeriv N) hδ
    ((continuous_const.mul ((continuous_const.sub continuous_id).pow (N - 1))).continuousOn)

/-- Seminorm bound `|taylorAvgDeriv N a|^{((τ + δ N)⁺)}_l ≤ |a|^{(τ)}_{N + l}` for `1 ≤ N`. -/
theorem symbolSeminorm_taylorAvgDeriv_le {N : ℕ} (hN : 1 ≤ N) {τ δ : ℝ} (hδ : -1 ≤ δ)
    (l : ℕ) {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    symbolSeminorm (posPart (τ + δ * (N : ℝ))) δ l (taylorAvgDeriv N a) ≤
      symbolSeminorm τ δ (N + l) a := by
  have h1 := symbolSeminorm_integral_comp_mul_le (w := fun t ↦ (N : ℝ) * (1 - t) ^ (N - 1)) l
    (ha.iteratedDeriv N) hδ
    ((continuous_const.mul ((continuous_const.sub continuous_id).pow (N - 1))).continuousOn)
  rw [integral_abs_taylor_weight hN, one_mul] at h1
  exact h1.trans (symbolSeminorm_iteratedDeriv_le τ δ N l a)

/-- Reflection identity for `taylorAvgDeriv` under `z ↦ -z`. -/
theorem taylorAvgDeriv_comp_neg (N : ℕ) (a : ℝ → ℂ) (y : ℝ) :
    taylorAvgDeriv N (fun z ↦ a (-z)) y = (-1 : ℂ) ^ N * taylorAvgDeriv N a (-y) := by
  rw [taylorAvgDeriv_def, taylorAvgDeriv_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [iteratedDeriv_comp_neg, Complex.real_smul]; push_cast; rw [mul_neg]; ring

/-- Maximum derivative norm at the origin $\max_{k < N} \|a^{(k)}(0)\|$ (`0` when `N = 0`). -/
@[expose] def maxDerivZero (N : ℕ) (a : ℝ → ℂ) : ℝ :=
  if h : 0 < N then
    (Finset.range N).sup' ⟨0, Finset.mem_range.2 h⟩ (fun k ↦ ‖iteratedDeriv k a 0‖)
  else 0

/-- Unfolding identity for `maxDerivZero`. -/
theorem maxDerivZero_def (N : ℕ) (a : ℝ → ℂ) :
    maxDerivZero N a = if h : 0 < N then
      (Finset.range N).sup' ⟨0, Finset.mem_range.2 h⟩ (fun k ↦ ‖iteratedDeriv k a 0‖)
    else 0 := rfl

/-- At order `0`, `maxDerivZero 0 a` is `0`. -/
@[simp] theorem maxDerivZero_zero (a : ℝ → ℂ) : maxDerivZero 0 a = 0 := by simp [maxDerivZero_def]

/-- For `0 < N`, `maxDerivZero N a` is the supremum of `‖iteratedDeriv k a 0‖` over `k < N`. -/
theorem maxDerivZero_eq_sup' {N : ℕ} (hN : 0 < N) (a : ℝ → ℂ) :
    maxDerivZero N a =
      (Finset.range N).sup' ⟨0, Finset.mem_range.2 hN⟩ (fun k ↦ ‖iteratedDeriv k a 0‖) := by
  simp [maxDerivZero_def, hN]

/-- `maxDerivZero N a` is always nonnegative. -/
theorem maxDerivZero_nonneg (N : ℕ) (a : ℝ → ℂ) : 0 ≤ maxDerivZero N a := by
  rw [maxDerivZero_def]; split_ifs with h
  · exact (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖iteratedDeriv k a 0‖)
      (Finset.mem_range.2 h))
  · exact le_rfl

/-- Every origin derivative of order `k < N` is bounded by `maxDerivZero N a`. -/
theorem norm_iteratedDeriv_zero_le_maxDerivZero {k N : ℕ} (hk : k < N) (a : ℝ → ℂ) :
    ‖iteratedDeriv k a 0‖ ≤ maxDerivZero N a := by
  rw [maxDerivZero_eq_sup' (Nat.zero_lt_of_lt hk)]
  exact Finset.le_sup' (fun j ↦ ‖iteratedDeriv j a 0‖) (Finset.mem_range.2 hk)

/-- `maxDerivZero N` is invariant under reflection `y ↦ a (-y)`. -/
@[simp] theorem maxDerivZero_comp_neg (N : ℕ) (a : ℝ → ℂ) :
    maxDerivZero N (fun y ↦ a (-y)) = maxDerivZero N a := by
  rw [maxDerivZero_def, maxDerivZero_def]; split_ifs with h
  · refine Finset.sup'_congr ⟨0, Finset.mem_range.2 h⟩ rfl fun k _ ↦ ?_
    rw [iteratedDeriv_comp_neg, neg_zero, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
  · rfl

/-! ### Half-line asymptotic expansion and remainder bound -/

/-- Remainder term $R_N^s(\lambda)$ in the half-line asymptotic expansion of
$\tilde{I}_{p,1}^s[a](\lambda)$ to order $N$. -/
@[expose] def remainderI (s p : ℝ) (N : ℕ) (a : ℝ → ℂ) (lam : ℝ) : ℂ :=
  (∑ k ∈ Finset.Ico (N - ⌊p⌋₊) N, generalizedFresnel s (p : ℂ) ((k + 1 : ℕ) : ℂ) *
      (iteratedDeriv k a 0 / (k.factorial : ℂ)) * ((lam ^ (-(((k + 1 : ℕ) : ℝ) / p)) : ℝ) : ℂ)) +
    (N.factorial : ℂ)⁻¹ * tildeI s p ((N : ℝ) + 1) (taylorAvgDeriv N a) lam

/-- Unfolding identity for `remainderI`. -/
theorem remainderI_def (s p : ℝ) (N : ℕ) (a : ℝ → ℂ) (lam : ℝ) :
    remainderI s p N a lam =
      (∑ k ∈ Finset.Ico (N - ⌊p⌋₊) N, generalizedFresnel s (p : ℂ) ((k + 1 : ℕ) : ℂ) *
          (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
          ((lam ^ (-(((k + 1 : ℕ) : ℝ) / p)) : ℝ) : ℂ)) +
        (N.factorial : ℂ)⁻¹ * tildeI s p ((N : ℝ) + 1) (taylorAvgDeriv N a) lam := rfl

private lemma hasOscillatoryIntegralOn_tildeI_sum_val {ι : Type*} (t : Finset ι)
    {s p q lam : ℝ} {f : ι → ℝ → ℂ} {v : ι → ℂ}
    (hf : ∀ k ∈ t, HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * f k x) (s * lam) (v k)) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * ∑ k ∈ t, f k x) (s * lam) (∑ k ∈ t, v k) ∧
    tildeI s p q (fun x ↦ ∑ k ∈ t, f k x) lam = ∑ k ∈ t, v k := by
  have hosc : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * ∑ k ∈ t, f k x) (s * lam) (∑ k ∈ t, v k) := by
    classical
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    | insert k u hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl)
        (fun _ _ ↦ by simp [mul_add])
        ((hf k (Finset.mem_insert_self k u)).add
          (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
  exact ⟨hosc, by rw [tildeI_def]; exact hosc.oscillatoryIntegralOn_eq⟩

private lemma hasOscillatoryIntegralOn_weight_shift {s p lam : ℝ} (k : ℕ) {b : ℝ → ℂ} {val : ℂ}
    (hb : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (((k + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * b x) (s * lam) val) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * ((x : ℂ) ^ k * b x)) (s * lam) val ∧
    tildeI s p 1 (fun x ↦ (x : ℂ) ^ k * b x) lam = val := by
  have h1 : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * ((x : ℂ) ^ k * b x)) (s * lam) val :=
    hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl) (fun x _ ↦ by
      rw [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul,
        show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring,
        Real.rpow_natCast, Complex.ofReal_pow]) hb
  exact ⟨h1, by rw [tildeI_def]; exact h1.oscillatoryIntegralOn_eq⟩

private lemma hasOscillatoryIntegralOn_monomial {s p lam : ℝ} (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) (hp : 0 < p) (k : ℕ) (c : ℂ) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * (c * (x : ℂ) ^ k)) (s * lam)
      (generalizedFresnel s (p : ℂ) ((k + 1 : ℕ) : ℂ) * c *
        ((lam ^ (-(((k + 1 : ℕ) : ℝ) / p)) : ℝ) : ℂ)) := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hbase := hasOscillatoryIntegralOn_tildeI (τ := 0) (δ := -1) hs hlam hp hk_pos le_rfl
    (by linarith) (inClassA_const c)
  have h1 := hasOscillatoryIntegralOn_tildeI (τ := 0) (δ := -1) hs hlam hp hk_pos le_rfl
    (by linarith) inClassA_one
  rw [show (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ c * (1 : ℂ) by ext; simp,
    tildeI_const_mul c h1, tildeI_const_one_lam_eq hs hlam hp hk_pos] at hbase
  obtain ⟨hosc, _⟩ := hasOscillatoryIntegralOn_weight_shift k hbase
  rw [show c * (generalizedFresnel s (p : ℂ) (((k + 1 : ℕ) : ℝ) : ℂ) *
      ((lam ^ (-(((k + 1 : ℕ) : ℝ) / p)) : ℝ) : ℂ)) =
      generalizedFresnel s (p : ℂ) ((k + 1 : ℕ) : ℂ) * c *
        ((lam ^ (-(((k + 1 : ℕ) : ℝ) / p)) : ℝ) : ℂ) by push_cast; ring] at hosc
  exact hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl) (fun _ _ ↦ by ring) hosc

/-- Exact half-line asymptotic decomposition of `tildeI s p 1 a lam` with remainder
`remainderI s p N a lam` for all `lam > 0` and `p + 1 ≤ N`. -/
theorem thm_th02_part1_eq {s p τ δ lam : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) (hp : 0 < p)
    (hδ : -1 ≤ δ) (hδp : δ < p - 1) {N : ℕ} (hN : p + 1 ≤ (N : ℝ)) {a : ℝ → ℂ}
    (ha : InClassA τ δ a) :
    tildeI s p 1 a lam =
      (∑ k ∈ Finset.range (N - ⌊p⌋₊), generalizedFresnel s (p : ℂ) ((k + 1 : ℕ) : ℂ) *
          (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
          ((lam ^ (-(((k + 1 : ℕ) : ℝ) / p)) : ℝ) : ℂ)) + remainderI s p N a lam := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt (by exact_mod_cast (show (1 : ℝ) < N by linarith))
  have hNp_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let f : ℕ → ℝ → ℂ := fun k x ↦ (iteratedDeriv k a 0 / (k.factorial : ℂ)) * (x : ℂ) ^ k
  let g : ℝ → ℂ := fun x ↦ ((x : ℂ) ^ N / (N.factorial : ℂ)) * taylorAvgDeriv N a x
  obtain ⟨hsum_osc, _⟩ := hasOscillatoryIntegralOn_tildeI_sum_val (Finset.range N) (f := f)
    fun k _ ↦ hasOscillatoryIntegralOn_monomial hs hlam hp k
      (iteratedDeriv k a 0 / (k.factorial : ℂ))
  have hrem_sc : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (((N + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) *
        ((N.factorial : ℂ)⁻¹ * taylorAvgDeriv N a x))
      (s * lam) ((N.factorial : ℂ)⁻¹ * tildeI s p ((N : ℝ) + 1) (taylorAvgDeriv N a) lam) :=
    hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl)
      (fun x _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring)
      ((hasOscillatoryIntegralOn_tildeI hs hlam hp hNp_pos hδ hδp
        (inClassA_taylorAvgDeriv N hδ ha)).const_smul (N.factorial : ℂ)⁻¹)
  have hg_osc : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * g x) (s * lam)
      ((N.factorial : ℂ)⁻¹ * tildeI s p ((N : ℝ) + 1) (taylorAvgDeriv N a) lam) :=
    hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl)
      (fun x _ ↦ by dsimp only [g]; rw [div_eq_mul_inv]; ring)
      (hasOscillatoryIntegralOn_weight_shift N hrem_sc).1
  have ha_osc : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * a x) (s * lam) _ :=
    hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl)
      (fun x _ ↦ by
        dsimp only [Pi.add_apply, f, g]
        exact (eq_sum_taylor_add_taylorAvgDeriv hN1 ha.contDiff x ▸ mul_add _ _ _).symm)
      (hsum_osc.add hg_osc)
  rw [tildeI_def, ha_osc.oscillatoryIntegralOn_eq,
    ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le N ⌊p⌋₊), add_assoc, remainderI_def]

private lemma tildeI_psiCutoff_osc_and_bound {p q τ δ r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hδ : -1 ≤ δ) (hδp : δ < p - 1) {φ : ℝ → ℂ} (hφ : HasUnitCutoff r φ) {l : ℕ}
    (hl : indexLpq p q τ δ ≤ l) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {lam : ℝ}, 0 < lam →
      HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
        (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * (a x * psiCutoff 1 φ x)) (s * lam)
        (tildeI s p q (fun x ↦ a x * psiCutoff 1 φ x) lam) ∧
      ‖tildeI s p q (fun x ↦ a x * psiCutoff 1 φ x) lam‖ ≤
        C * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a := by
  obtain ⟨C₀, _, hbd⟩ := norm_iterate_adjStep_rpow_mul_psi_le (q := q) (τ := τ) hp hδ hφ l
  let I_jp : ℝ := ∫ x in Ioi (0 : ℝ), jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l)
  have hI_nn : 0 ≤ I_jp :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (jpBracket1D_rpow_pos x _).le
  let C : ℝ := C₀ * I_jp + 1
  refine ⟨C, by positivity, fun {a} ha {s} hs {lam} hlam ↦ ?_⟩
  let V : ℂ := ∫ x in Ioi 0, Complex.exp ((s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ))) *
    (adjStep s lam p)^[l] (fun t : ℝ ↦ ((t ^ (q - 1) : ℝ) : ℂ) * (a t * psiCutoff 1 φ t)) x
  have hexp_eq (x : ℝ) : Complex.I * (((s * lam : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ)) =
      (s : ℂ) * Complex.I * ((lam : ℂ) * ((x ^ p : ℝ) : ℂ)) := by push_cast; ring
  have hosc : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * (a x * psiCutoff 1 φ x)) (s * lam) V := by
    refine ⟨fun χ _ ε hε ↦ (integrableOn_exp_iterate_adjStep_cutoff hs hlam hp hq hδ ha hφ 1 χ 0 0
      ε hε (Or.inr rfl)).congr_fun (fun x _ ↦ by
        simp only [Function.iterate_zero, id_eq, iteratedDeriv_zero, smul_eq_mul, hexp_eq]; ring)
      measurableSet_Ioi, fun χ hχ ↦ ?_⟩
    have ht := thm_Lax02_part2 hs hlam hp hq hδ hδp ha hφ χ hχ 0 hl
    simp only [↓reduceIte] at ht
    refine ht.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε _
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [iteratedDeriv_zero, smul_eq_mul, hexp_eq]; ring
  have heq : tildeI s p q (fun x ↦ a x * psiCutoff 1 φ x) lam = V := by
    rw [tildeI_def]; exact hosc.oscillatoryIntegralOn_eq
  refine ⟨heq.symm ▸ hosc, ?_⟩; rw [heq]
  have hint_jp : IntegrableOn
      (fun x : ℝ ↦ jpBracket1D x ^ (posPart (q + τ) - 1 - (p - 1 - δ) * l)) (Ioi 0) :=
    (integrable_jpBracket1D_rpow
      (posPart_sub_one_sub_mul_indexLpq_lt_neg_one hδp hl)).integrableOn
  have hle := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (integrableOn_exp_iterate_adjStep_psi hs hlam hp hδ hδp ha hφ hl).norm
    (hint_jp.const_mul (C₀ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a)) measurableSet_Ioi
    fun x hx ↦ by
      rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * Complex.I * ((lam : ℂ) *
        ((x ^ p : ℝ) : ℂ))).re = 0 by simp [Complex.mul_re], Real.exp_zero, one_mul]
      exact hbd ha hs hlam hx)
  rw [integral_const_mul] at hle
  refine hle.trans ((by ring : C₀ * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a * I_jp =
    (C₀ * I_jp) * lam ^ (-(l : ℝ)) * symbolSeminorm τ δ l a).le.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
    (Real.rpow_pos_of_pos hlam _).le) (symbolSeminorm_nonneg τ δ l a)

private lemma symbolSeminorm_mul_le {τ₁ τ₂ δ : ℝ} (m : ℕ) {f g : ℝ → ℂ}
    (hf : InClassA τ₁ δ f) (hg : InClassA τ₂ δ g) :
    symbolSeminorm (τ₁ + τ₂) δ m (f * g) ≤
      (2 : ℝ) ^ m * (symbolSeminorm τ₁ δ m f * symbolSeminorm τ₂ δ m g) := by
  rw [symbolSeminorm_le_iff (hf.mul hg)]; intro k hkm x
  exact (norm_iteratedDeriv_mul_le hf.1 hg.1 (symbolSeminorm_nonneg _ _ _ _)
    (symbolSeminorm_nonneg _ _ _ _) (le_refl δ)
    (fun i hi ↦ hf.norm_iteratedDeriv_le_symbolSeminorm (hi.trans hkm) x)
    (fun i hi ↦ hg.norm_iteratedDeriv_le_symbolSeminorm (hi.trans hkm) x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hkm)
      (mul_nonneg (symbolSeminorm_nonneg _ _ _ _) (symbolSeminorm_nonneg _ _ _ _)))
      (jpBracket1D_rpow_pos x _).le)

private lemma norm_tildeI_taylorAvgDeriv_le {p τ δ : ℝ} (hp : 0 < p) (hδ : -1 ≤ δ)
    (hδp : δ < p - 1) {N : ℕ} (hN : p + 1 ≤ (N : ℝ)) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {lam : ℝ}, 1 ≤ lam →
      ‖(N.factorial : ℂ)⁻¹ * tildeI s p ((N : ℝ) + 1) (taylorAvgDeriv N a) lam‖ ≤
        C * (maxDerivZero N a + symbolSeminorm τ δ
          (N + indexL0 p ((N : ℝ) + 1) + indexLpq p ((N : ℝ) + 1) τ δ) a) *
          lam ^ (-(((N : ℝ) - p + 1) / p)) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt (by exact_mod_cast (show (1 : ℝ) < N by linarith))
  have hpq : p < (N : ℝ) + 1 := by linarith
  have hNp_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set l₀ : ℕ := indexL0 p ((N : ℝ) + 1)
  set l₁ : ℕ := indexLpq p ((N : ℝ) + 1) τ δ
  obtain ⟨φ, hφ⟩ := exists_hasUnitCutoff
  let τ_rem : ℝ := posPart (τ + δ * (N : ℝ))
  let τ_φ : ℝ := -((N : ℝ) + 1) - τ_rem
  have hφ_class : InClassA τ_φ δ φ :=
    inClassA_of_hasCompactSupport hφ.contDiff hφ.hasCompactSupport τ_φ δ
  obtain ⟨C₁, hC₁_pos, hC₁_bd⟩ :=
    norm_tildeI_le_rpow_of_lt (p := p) (q := (N : ℝ) + 1) (τ := -((N : ℝ) + 1)) hp hpq hδ hδp
  rw [show indexLpq p ((N : ℝ) + 1) (-((N : ℝ) + 1)) δ = 1 by
    rw [indexLpq_def, add_neg_cancel, posPart_eq_zero le_rfl, zero_div, Nat.floor_zero]] at hC₁_bd
  have hl_far : indexLpq p 1 τ δ ≤ l₀ + l₁ := by
    refine (?_ : indexLpq p 1 τ δ ≤ l₁).trans (Nat.le_add_left l₁ l₀)
    dsimp only [l₁]; rw [indexLpq_def, indexLpq_def]
    refine Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right ?_ (by linarith))) 1
    rw [posPart_def, posPart_def]
    exact max_le_max (by linarith [Nat.cast_nonneg (α := ℝ) N]) le_rfl
  obtain ⟨C₂, hC₂_pos, hC₂_bd⟩ := tildeI_psiCutoff_osc_and_bound hp zero_lt_one hδ hδp hφ hl_far
  let lk : ℕ → ℕ := fun k ↦ l₀ + indexLpq p ((k + 1 : ℕ) : ℝ) 0 (-1)
  choose Ck hCk_pos hCk_bd using fun k : ℕ ↦
    tildeI_psiCutoff_osc_and_bound (q := ((k + 1 : ℕ) : ℝ)) (τ := 0) (δ := -1)
      hp (by positivity) le_rfl (by linarith) hφ (Nat.le_add_left _ l₀ : _ ≤ lk k)
  let K₁ : ℝ := C₁ * (2 : ℝ) ^ (l₀ + 1) * symbolSeminorm τ_φ δ (l₀ + 1) φ
  let K₃ : ℝ := ∑ k ∈ Finset.range N, Ck k * symbolSeminorm 0 (-1) (lk k) (fun _ : ℝ ↦ (1 : ℂ))
  let C : ℝ := K₁ + C₂ + K₃ + 1
  have hK₁_nn : 0 ≤ K₁ := mul_nonneg (mul_nonneg hC₁_pos.le (by positivity))
    (symbolSeminorm_nonneg _ _ _ _)
  have hK₃_nn : 0 ≤ K₃ := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hCk_pos k).le (symbolSeminorm_nonneg _ _ _ _)
  refine ⟨C, by positivity, fun {a} ha {s} hs {lam} hlam ↦ ?_⟩
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  let E : ℝ := lam ^ (-(((N : ℝ) - p + 1) / p))
  have hE_nn : 0 ≤ E := (Real.rpow_pos_of_pos hlam0 _).le
  have hpow_le {m : ℕ} (hm : l₀ ≤ m) : lam ^ (-(m : ℝ)) ≤ E := by
    refine Real.rpow_le_rpow_of_exponent_le hlam ?_
    have hdiv : ((N : ℝ) + 1) / p - 1 = ((N : ℝ) - p + 1) / p := by field_simp; ring
    linarith [(indexL0_spec hp hNp_pos).1, (Nat.cast_le.2 hm : (l₀ : ℝ) ≤ m)]
  have hrem_A : InClassA τ_rem δ (taylorAvgDeriv N a) := inClassA_taylorAvgDeriv N hδ ha
  let r_sc : ℝ → ℂ := fun x ↦ (N.factorial : ℂ)⁻¹ * taylorAvgDeriv N a x
  have hr_sc_A : InClassA τ_rem δ r_sc := hrem_A.const_mul _
  let b₁ : ℝ → ℂ := fun x ↦ r_sc x * φ x
  let b₂ : ℝ → ℂ := fun x ↦ r_sc x * psiCutoff 1 φ x
  have hsum_τ : τ_rem + τ_φ = -((N : ℝ) + 1) := by dsimp only [τ_φ]; ring
  have hb₁_A : InClassA (-((N : ℝ) + 1)) δ b₁ := hsum_τ ▸ hr_sc_A.mul hφ_class
  have hb₁_osc := hasOscillatoryIntegralOn_tildeI hs hlam0 hp hNp_pos hδ hδp hb₁_A
  obtain ⟨ha_psi_osc, ha_psi_bd⟩ := hC₂_bd ha hs hlam0
  let pk : ℕ → ℝ → ℂ := fun k x ↦
    (iteratedDeriv k a 0 / (k.factorial : ℂ)) * ((x : ℂ) ^ k * psiCutoff 1 φ x)
  let vk : ℕ → ℂ := fun k ↦ (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
    tildeI s p ((k + 1 : ℕ) : ℝ) (fun x ↦ (1 : ℂ) * psiCutoff 1 φ x) lam
  have hpk_osc (k : ℕ) : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * pk k x) (s * lam) (vk k) :=
    hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl)
      (fun x _ ↦ by dsimp only [pk]; simp only [Pi.smul_apply, smul_eq_mul, one_mul]; ring)
      ((hasOscillatoryIntegralOn_weight_shift k
        (hCk_bd k inClassA_one hs hlam0).1).1.const_smul _)
  obtain ⟨hsum_pk_osc, _⟩ :=
    hasOscillatoryIntegralOn_tildeI_sum_val (Finset.range N) (f := pk) (fun k _ ↦ hpk_osc k)
  have hdiff_osc : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
        (a x * psiCutoff 1 φ x - ∑ k ∈ Finset.range N, pk k x)) (s * lam) _ :=
    hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl)
      (fun x _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      (ha_psi_osc.add (hsum_pk_osc.const_smul (-1 : ℂ)))
  have hb₂_osc : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (((N : ℝ) + 1) - 1) : ℝ) : ℂ) * b₂ x) (s * lam)
      (tildeI s p 1 (fun x ↦ a x * psiCutoff 1 φ x) lam + -1 * ∑ k ∈ Finset.range N, vk k) := by
    refine hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl)
      (fun x _ ↦ ?_) hdiff_osc
    have hrem_x : ((x : ℂ) ^ N / (N.factorial : ℂ)) * taylorAvgDeriv N a x =
        a x - ∑ k ∈ Finset.range N, (iteratedDeriv k a 0 / (k.factorial : ℂ)) * (x : ℂ) ^ k := by
      linear_combination -(eq_sum_taylor_add_taylorAvgDeriv hN1 ha.contDiff x)
    rw [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, add_sub_cancel_right,
      Real.rpow_natCast, Complex.ofReal_pow]; dsimp only [b₂, r_sc, pk]
    rw [show ∑ k ∈ Finset.range N,
        (iteratedDeriv k a 0 / (k.factorial : ℂ)) * ((x : ℂ) ^ k * psiCutoff 1 φ x) =
        (∑ k ∈ Finset.range N, (iteratedDeriv k a 0 / (k.factorial : ℂ)) * (x : ℂ) ^ k) *
          psiCutoff 1 φ x by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← sub_mul, ← hrem_x, div_eq_mul_inv]; ring
  have hb₂_eq0 : tildeI s p ((N : ℝ) + 1) b₂ lam =
      tildeI s p 1 (fun x ↦ a x * psiCutoff 1 φ x) lam + -1 * ∑ k ∈ Finset.range N, vk k := by
    rw [tildeI_def, hb₂_osc.oscillatoryIntegralOn_eq]
  have hb₂_eq : tildeI s p ((N : ℝ) + 1) b₂ lam =
      tildeI s p 1 (fun x ↦ a x * psiCutoff 1 φ x) lam - ∑ k ∈ Finset.range N, vk k := by
    rw [hb₂_eq0]; ring
  rw [← tildeI_const_mul (N.factorial : ℂ)⁻¹
      (hasOscillatoryIntegralOn_tildeI hs hlam0 hp hNp_pos hδ hδp hrem_A),
    show (fun x ↦ (N.factorial : ℂ)⁻¹ * taylorAvgDeriv N a x) = fun x ↦ b₁ x + b₂ x by
      ext x; dsimp only [b₁, b₂, r_sc]; rw [psiCutoff_one]; ring,
    tildeI_add hb₁_osc (hb₂_eq0.symm ▸ hb₂_osc), hb₂_eq]
  set S_tot : ℝ := maxDerivZero N a + symbolSeminorm τ δ (N + l₀ + l₁) a
  have hStot_nn : 0 ≤ S_tot :=
    add_nonneg (maxDerivZero_nonneg N a) (symbolSeminorm_nonneg _ _ _ _)
  have h_bd1 : ‖tildeI s p ((N : ℝ) + 1) b₁ lam‖ ≤ K₁ * S_tot * E := by
    have hinv_le : ‖(N.factorial : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos N)
    have hr_le : symbolSeminorm τ_rem δ (l₀ + 1) r_sc ≤ S_tot := by
      rw [symbolSeminorm_const_mul _ _ hrem_A]
      have h1 := (symbolSeminorm_taylorAvgDeriv_le hN1 hδ (l₀ + 1) ha).trans
        (symbolSeminorm_mono (τ := τ) (δ := δ)
          (by have := indexLpq_pos p ((N : ℝ) + 1) τ δ; omega : N + (l₀ + 1) ≤ N + l₀ + l₁) a)
      exact (mul_le_mul_of_nonneg_right hinv_le (symbolSeminorm_nonneg _ _ _ _)).trans
        ((one_mul _).le.trans (h1.trans (le_add_of_nonneg_left (maxDerivZero_nonneg N a))))
    have hb₁_semi : symbolSeminorm (-((N : ℝ) + 1)) δ (l₀ + 1) b₁ ≤
        (2 : ℝ) ^ (l₀ + 1) * symbolSeminorm τ_φ δ (l₀ + 1) φ * S_tot :=
      (hsum_τ ▸ symbolSeminorm_mul_le (l₀ + 1) hr_sc_A hφ_class).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hr_le (symbolSeminorm_nonneg _ _ _ _))
        (by positivity)).trans_eq (by ring))
    have h1 := hC₁_bd hb₁_A hs hlam
    rw [show ((N : ℝ) + 1 - p) / p = ((N : ℝ) - p + 1) / p by ring] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb₁_semi hC₁_pos.le) hE_nn).trans_eq (by dsimp only [K₁]; ring))
  have h_bd2 : ‖tildeI s p 1 (fun x ↦ a x * psiCutoff 1 φ x) lam‖ ≤ C₂ * S_tot * E := by
    have hsemi_le : symbolSeminorm τ δ (l₀ + l₁) a ≤ S_tot :=
      (symbolSeminorm_mono (show l₀ + l₁ ≤ N + l₀ + l₁ by omega) a).trans
        (le_add_of_nonneg_left (maxDerivZero_nonneg N a))
    exact ha_psi_bd.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (hpow_le (Nat.le_add_right l₀ l₁)) hC₂_pos.le)
      hsemi_le (symbolSeminorm_nonneg _ _ _ _) (mul_nonneg hC₂_pos.le hE_nn)).trans_eq (by ring))
  have h_bd3 : ‖∑ k ∈ Finset.range N, vk k‖ ≤ K₃ * S_tot * E := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
      (by dsimp only [K₃]; rw [Finset.sum_mul, Finset.sum_mul]))
    dsimp only [vk]; rw [norm_mul]
    have hcoef : ‖iteratedDeriv k a 0 / (k.factorial : ℂ)‖ ≤ S_tot := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos k)).trans
        ((norm_iteratedDeriv_zero_le_maxDerivZero (Finset.mem_range.1 hk) a).trans
          (le_add_of_nonneg_right (symbolSeminorm_nonneg _ _ _ _)))
    have hpsi_k : ‖tildeI s p ((k + 1 : ℕ) : ℝ) (fun x ↦ (1 : ℂ) * psiCutoff 1 φ x) lam‖ ≤
        (Ck k * symbolSeminorm 0 (-1) (lk k) (fun _ : ℝ ↦ (1 : ℂ))) * E :=
      ((hCk_bd k inClassA_one hs hlam0).2).trans
        ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpow_le (m := lk k) (Nat.le_add_right l₀ _)) (hCk_pos k).le)
          (symbolSeminorm_nonneg _ _ _ _)).trans_eq (by ring))
    exact (mul_le_mul hcoef hpsi_k (norm_nonneg _) hStot_nn).trans_eq (by ring)
  have htri := (norm_add_le (tildeI s p ((N : ℝ) + 1) b₁ lam)
    (tildeI s p 1 (fun x ↦ a x * psiCutoff 1 φ x) lam - ∑ k ∈ Finset.range N, vk k)).trans
    (add_le_add_right (norm_sub_le _ _) _)
  have hC_ge : K₁ + C₂ + K₃ ≤ C := by dsimp only [C]; linarith
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hStot_nn) hE_nn]

/-- Uniform decay bound on the half-line asymptotic remainder `remainderI` for `1 ≤ lam`,
`0 < p`, `-1 ≤ δ < p - 1`, and `p + 1 ≤ N`. -/
theorem thm_th02_part1_bound {p τ δ : ℝ} (hp : 0 < p) (hδ : -1 ≤ δ) (hδp : δ < p - 1)
    {N : ℕ} (hN : p + 1 ≤ (N : ℝ)) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {lam : ℝ}, 1 ≤ lam →
      ‖remainderI s p N a lam‖ ≤
        C * (maxDerivZero N a + symbolSeminorm τ δ
          (N + indexL0 p ((N : ℝ) + 1) + indexLpq p ((N : ℝ) + 1) τ δ) a) *
          lam ^ (-(((N : ℝ) - p + 1) / p)) := by
  obtain ⟨C₂, hC₂_pos, hI₂⟩ := norm_tildeI_taylorAvgDeriv_le (τ := τ) hp hδ hδp hN
  let C₁ : ℝ := ∑ k ∈ Finset.Ico (N - ⌊p⌋₊) N, p⁻¹ * ‖Complex.Gamma (((k + 1 : ℕ) : ℂ) / (p : ℂ))‖
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _)
  refine ⟨C₁ + C₂, add_pos_of_nonneg_of_pos hC₁_nn hC₂_pos, fun {a} ha {s} hs {lam} hlam ↦ ?_⟩
  rw [remainderI_def]
  set S_tot : ℝ := maxDerivZero N a +
    symbolSeminorm τ δ (N + indexL0 p ((N : ℝ) + 1) + indexLpq p ((N : ℝ) + 1) τ δ) a
  let E : ℝ := lam ^ (-(((N : ℝ) - p + 1) / p))
  have hStot_nn : 0 ≤ S_tot :=
    add_nonneg (maxDerivZero_nonneg N a) (symbolSeminorm_nonneg _ _ _ _)
  have hfloor_le : ⌊p⌋₊ ≤ N :=
    by exact_mod_cast ((Nat.floor_le hp.le).trans (by linarith) : (⌊p⌋₊ : ℝ) ≤ (N : ℝ))
  have hsum_bd : ‖∑ k ∈ Finset.Ico (N - ⌊p⌋₊) N, generalizedFresnel s (p : ℂ) ((k + 1 : ℕ) : ℂ) *
      (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
      ((lam ^ (-(((k + 1 : ℕ) : ℝ) / p)) : ℝ) : ℂ)‖ ≤ C₁ * S_tot * E := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
      (by dsimp only [C₁]; rw [Finset.sum_mul, Finset.sum_mul]))
    obtain ⟨hk_ge, hk_lt⟩ := Finset.mem_Ico.1 hk
    rw [norm_mul, norm_mul, generalizedFresnel_def, norm_mul, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, Complex.norm_exp,
      show ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (((k + 1 : ℕ) : ℂ) / (p : ℂ))).re = 0 by
        rw [show (s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (((k + 1 : ℕ) : ℂ) / (p : ℂ)) =
          (((s * (Real.pi / 2) * (((k + 1 : ℕ) : ℝ) / p) : ℝ) : ℂ) * Complex.I) by
            push_cast; ring]
        simp,
      Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlam) _)]
    have hcoef : ‖iteratedDeriv k a 0 / (k.factorial : ℂ)‖ ≤ S_tot := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos k)).trans
        ((norm_iteratedDeriv_zero_le_maxDerivZero hk_lt a).trans
          (le_add_of_nonneg_right (symbolSeminorm_nonneg _ _ _ _)))
    have hexp_le : lam ^ (-(((k + 1 : ℕ) : ℝ) / p)) ≤ E := by
      refine Real.rpow_le_rpow_of_exponent_le hlam ?_
      have hk_sub : (N : ℝ) - (⌊p⌋₊ : ℝ) ≤ (k : ℝ) := by
        rw [← Nat.cast_sub hfloor_le]; exact_mod_cast hk_ge
      have hnum : (N : ℝ) - p + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.floor_le hp.le]
      linarith [div_le_div_of_nonneg_right hnum hp.le]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hcoef (mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _)))
      hexp_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlam) _).le
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _)) hStot_nn)
  exact (norm_add_le _ _).trans ((add_le_add hsum_bd (hI₂ ha hs hlam)).trans_eq (by ring))

/-- Combined half-line asymptotic expansion (`lam > 0`) and uniform remainder estimate (`lam ≥ 1`)
for `tildeI s p 1 a lam`. -/
theorem thm_th02_part1 {p τ δ : ℝ} (hp : 0 < p) (hδ : -1 ≤ δ) (hδp : δ < p - 1)
    {N : ℕ} (hN : p + 1 ≤ (N : ℝ)) :
    (∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {lam : ℝ}, 0 < lam →
      tildeI s p 1 a lam =
        (∑ k ∈ Finset.range (N - ⌊p⌋₊), generalizedFresnel s (p : ℂ) ((k + 1 : ℕ) : ℂ) *
            (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
            ((lam ^ (-(((k + 1 : ℕ) : ℝ) / p)) : ℝ) : ℂ)) + remainderI s p N a lam) ∧
    (∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {lam : ℝ}, 1 ≤ lam →
      ‖remainderI s p N a lam‖ ≤
        C * (maxDerivZero N a + symbolSeminorm τ δ
          (N + indexL0 p ((N : ℝ) + 1) + indexLpq p ((N : ℝ) + 1) τ δ) a) *
          lam ^ (-(((N : ℝ) - p + 1) / p))) :=
  ⟨fun {_} ha {_} hs {_} hlam ↦ thm_th02_part1_eq hs hlam hp hδ hδp hN ha,
    thm_th02_part1_bound hp hδ hδp hN⟩

/-! ### Full-line polynomial-phase asymptotic expansion -/

/-- Full-line asymptotic expansion coefficient
$\tilde{c}_k^s := \tilde{I}_{m, k+1}^s + (-1)^k \tilde{I}_{m, k+1}^{s (-1)^m}$. -/
@[expose] def tildec (s : ℝ) (m k : ℕ) : ℂ :=
  generalizedFresnel s (m : ℂ) ((k + 1 : ℕ) : ℂ) +
    (-1 : ℂ) ^ k * generalizedFresnelSignPow s m (k + 1)

/-- Unfolding identity for `tildec`. -/
theorem tildec_def (s : ℝ) (m k : ℕ) :
    tildec s m k = generalizedFresnel s (m : ℂ) ((k + 1 : ℕ) : ℂ) +
      (-1 : ℂ) ^ k * generalizedFresnelSignPow s m (k + 1) := rfl

/-- Closed-form Gamma representation of `tildec s m k`. -/
theorem tildec_eq_Gamma (s : ℝ) (m k : ℕ) :
    tildec s m k = (m : ℂ)⁻¹ *
      (Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (((k + 1 : ℕ) : ℂ) / (m : ℂ))) +
        (-1 : ℂ) ^ k * Complex.exp ((s : ℂ) * (signPow m : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) *
          (((k + 1 : ℕ) : ℂ) / (m : ℂ)))) * Complex.Gamma (((k + 1 : ℕ) : ℂ) / (m : ℂ)) := by
  rw [tildec_def, generalizedFresnel_def, generalizedFresnelSignPow_def]; ring

/-- Remainder term $\tilde{R}_N^s(\lambda)$ in the full-line asymptotic expansion of
$\tilde{J}_m^s[a](\lambda)$ to order $N$. -/
@[expose] def tildeR (s : ℝ) (m N : ℕ) (a : ℝ → ℂ) (lam : ℝ) : ℂ :=
  (∑ k ∈ Finset.Ico (N - m) N, tildec s m k * (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
      ((lam ^ (-(((k + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ)) +
    (N.factorial : ℂ)⁻¹ * tildeJ s m (fun x ↦ (x : ℂ) ^ N * taylorAvgDeriv N a x) lam

/-- Unfolding identity for `tildeR`. -/
theorem tildeR_def (s : ℝ) (m N : ℕ) (a : ℝ → ℂ) (lam : ℝ) :
    tildeR s m N a lam =
      (∑ k ∈ Finset.Ico (N - m) N, tildec s m k * (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
          ((lam ^ (-(((k + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ)) +
        (N.factorial : ℂ)⁻¹ * tildeJ s m (fun x ↦ (x : ℂ) ^ N * taylorAvgDeriv N a x) lam := rfl

private lemma inClassA_pow_nat : ∀ N : ℕ, InClassA (N : ℝ) (-1) (fun x : ℝ ↦ (x : ℂ) ^ N)
  | 0 => by simpa using inClassA_one
  | N + 1 => by
    have hd1 : deriv (fun y : ℝ ↦ (y : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext y; simpa using ((hasDerivAt_id y).ofReal_comp).deriv
    have hid : InClassA 1 (-1) (fun x : ℝ ↦ (x : ℂ)) := ⟨Complex.ofRealCLM.contDiff, fun k ↦ by
      rcases k with _ | _ | k
      · exact ⟨1, zero_lt_one, fun x ↦ by simpa using abs_le_jpBracket1D x⟩
      · exact ⟨1, zero_lt_one, fun x ↦ by
          rw [iteratedDeriv_one, congrFun hd1 x, norm_one, Nat.cast_one, mul_one, add_neg_cancel,
            Real.rpow_zero, mul_one]⟩
      · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, iteratedDeriv_succ', hd1, iteratedDeriv_const]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_zero, one_mul]
        exact (jpBracket1D_rpow_pos x _).le⟩
    have hmul := (inClassA_pow_nat N).mul hid
    rwa [show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by push_cast; ring,
      show ((fun x : ℝ ↦ (x : ℂ) ^ N) * fun x : ℝ ↦ (x : ℂ)) = fun x : ℝ ↦ (x : ℂ) ^ (N + 1) by
        ext x; simp [pow_succ]] at hmul

private lemma sum_tildec_eq_add (S : Finset ℕ) (s lam : ℝ) (m : ℕ) (a : ℝ → ℂ) :
    ∑ k ∈ S, tildec s m k * (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
        ((lam ^ (-(((k + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ) =
      (∑ k ∈ S, generalizedFresnel s ((m : ℝ) : ℂ) ((k + 1 : ℕ) : ℂ) *
          (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
          ((lam ^ (-(((k + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ)) +
      (∑ k ∈ S, generalizedFresnel (s * (signPow m : ℝ)) ((m : ℝ) : ℂ) ((k + 1 : ℕ) : ℂ) *
          (iteratedDeriv k (fun y ↦ a (-y)) 0 / (k.factorial : ℂ)) *
          ((lam ^ (-(((k + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ)) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_comp_neg, neg_zero, Complex.real_smul, tildec_def, generalizedFresnelSignPow,
    Complex.ofReal_natCast]; push_cast; ring

/-- Half-line splitting identity expressing `tildeR` as the sum of the positive and reflected
half-line remainders `remainderI`. -/
theorem tildeR_eq_remainderI_add {s τ δ lam : ℝ} {m N : ℕ} (hm : 1 ≤ m) (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1) {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    tildeR s m N a lam = remainderI s (m : ℝ) N a lam +
      remainderI (s * (signPow m : ℝ)) (m : ℝ) N (fun y ↦ a (-y)) lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hNp_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ N * taylorAvgDeriv N a x
  have hrem_A := inClassA_taylorAvgDeriv N hδ ha
  have hg_A : InClassA ((N : ℝ) + posPart (τ + δ * (N : ℝ))) δ g :=
    ((inClassA_pow_nat N).mono le_rfl hδ).mul hrem_A
  have hcast : (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
  have hpos_eq : tildeI s (m : ℝ) 1 g lam =
      tildeI s (m : ℝ) ((N : ℝ) + 1) (taylorAvgDeriv N a) lam := by
    have hosc' : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (m : ℝ))
        (fun x : ℝ ↦ ((x ^ (((N + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) * taylorAvgDeriv N a x)
        (s * lam) (tildeI s (m : ℝ) ((N : ℝ) + 1) (taylorAvgDeriv N a) lam) := by
      simpa only [← hcast] using
        hasOscillatoryIntegralOn_tildeI hs hlam hm_pos hNp_pos hδ hδm hrem_A
    exact (hasOscillatoryIntegralOn_weight_shift N hosc').2
  have hneg_eq : tildeI ((signPow m : ℝ) * s) (m : ℝ) 1 (fun y ↦ g (-y)) lam =
      tildeI (s * (signPow m : ℝ)) (m : ℝ) ((N : ℝ) + 1)
        (taylorAvgDeriv N (fun z ↦ a (-z))) lam := by
    have hosc' : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (m : ℝ))
        (fun x : ℝ ↦ ((x ^ (((N + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) *
          taylorAvgDeriv N (fun z ↦ a (-z)) x) ((s * (signPow m : ℝ)) * lam)
        (tildeI (s * (signPow m : ℝ)) (m : ℝ) ((N : ℝ) + 1)
          (taylorAvgDeriv N (fun z ↦ a (-z))) lam) := by
      simpa only [← hcast] using hasOscillatoryIntegralOn_tildeI (signPow_mul_or hs m) hlam hm_pos
        hNp_pos hδ hδm (inClassA_taylorAvgDeriv N hδ ha.comp_neg)
    have hws2 : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (m : ℝ))
        (fun y : ℝ ↦ ((y ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * g (-y))
        ((s * (signPow m : ℝ)) * lam) _ :=
      hasOscillatoryIntegralOn_congr measurableSet_Ioi (fun _ _ ↦ rfl) (fun y _ ↦ by
        dsimp only [g]; rw [taylorAvgDeriv_comp_neg N a y, Complex.ofReal_neg,
          neg_eq_neg_one_mul (y : ℂ), mul_pow]; ring)
        (hasOscillatoryIntegralOn_weight_shift N hosc').1
    rw [mul_comm (signPow m : ℝ) s, tildeI_def]; exact hws2.oscillatoryIntegralOn_eq
  rw [tildeR_def, tildeJ_eq_tildeI_add_tildeI_neg hm hs hlam hδ hδm hg_A, hpos_eq, hneg_eq,
    remainderI_def, remainderI_def, Nat.floor_natCast, sum_tildec_eq_add]; ring

/-- Exact full-line asymptotic decomposition of `tildeJ s m a lam` with remainder
`tildeR s m N a lam` for all `lam > 0`, `1 ≤ m`, and `m < N`. -/
theorem thm_th02_part2_eq {s τ δ lam : ℝ} {m N : ℕ} (hm : 1 ≤ m) (hmN : m < N)
    (hs : s = 1 ∨ s = -1) (hlam : 0 < lam) (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1)
    {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    tildeJ s m a lam =
      (∑ k ∈ Finset.range (N - m), tildec s m k * (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
          ((lam ^ (-(((k + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ)) + tildeR s m N a lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_le : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hmN)
  rw [tildeJ_eq_tildeI_add_tildeI_neg hm hs hlam hδ hδm ha, mul_comm (signPow m : ℝ) s,
    thm_th02_part1_eq hs hlam hm_pos hδ hδm hN_le ha,
    thm_th02_part1_eq (signPow_mul_or hs m) hlam hm_pos hδ hδm hN_le ha.comp_neg,
    Nat.floor_natCast, tildeR_eq_remainderI_add hm hs hlam hδ hδm ha, sum_tildec_eq_add]; ring

/-- Uniform decay bound on the full-line asymptotic remainder `tildeR` for `1 ≤ lam`,
`1 ≤ m < N`, and `-1 ≤ δ < m - 1`. -/
theorem thm_th02_part2_bound {τ δ : ℝ} {m N : ℕ} (hm : 1 ≤ m) (hmN : m < N)
    (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1) :
    ∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {lam : ℝ}, 1 ≤ lam →
      ‖tildeR s m N a lam‖ ≤
        C * (maxDerivZero N a + symbolSeminorm τ δ
          (N + indexL0 (m : ℝ) ((N : ℝ) + 1) + indexLpq (m : ℝ) ((N : ℝ) + 1) τ δ) a) *
          lam ^ (-(((N : ℝ) - (m : ℝ) + 1) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_le : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hmN)
  obtain ⟨C₀, _, hbd⟩ := thm_th02_part1_bound (p := (m : ℝ)) (τ := τ) hm_pos hδ hδm hN_le
  refine ⟨2 * C₀, by positivity, fun {a} ha {s} hs {lam} hlam ↦ ?_⟩
  rw [tildeR_eq_remainderI_add hm hs (zero_lt_one.trans_le hlam) hδ hδm ha]
  have h2 := hbd ha.comp_neg (signPow_mul_or hs m) hlam
  rw [maxDerivZero_comp_neg, symbolSeminorm_comp_neg] at h2
  exact (norm_add_le _ _).trans ((add_le_add (hbd ha hs hlam) h2).trans_eq (by ring))

/-- Combined full-line polynomial-phase asymptotic expansion (`lam > 0`) and uniform remainder
estimate (`lam ≥ 1`) for `tildeJ s m a lam`. -/
theorem thm_th02_part2 {τ δ : ℝ} {m N : ℕ} (hm : 1 ≤ m) (hmN : m < N)
    (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1) :
    (∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {lam : ℝ}, 0 < lam →
      tildeJ s m a lam =
        (∑ k ∈ Finset.range (N - m), tildec s m k * (iteratedDeriv k a 0 / (k.factorial : ℂ)) *
            ((lam ^ (-(((k + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ)) + tildeR s m N a lam) ∧
    (∃ C > 0, ∀ {a : ℝ → ℂ}, InClassA τ δ a → ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {lam : ℝ}, 1 ≤ lam →
      ‖tildeR s m N a lam‖ ≤
        C * (maxDerivZero N a + symbolSeminorm τ δ
          (N + indexL0 (m : ℝ) ((N : ℝ) + 1) + indexLpq (m : ℝ) ((N : ℝ) + 1) τ δ) a) *
          lam ^ (-(((N : ℝ) - (m : ℝ) + 1) / (m : ℝ)))) :=
  ⟨fun {_} ha {_} hs {_} hlam ↦ thm_th02_part2_eq hm hmN hs hlam hδ hδm ha,
    thm_th02_part2_bound hm hmN hδ hδm⟩

/-! ### Specializations: odd, even, Fourier, and quadratic phases -/

private lemma sum_range_two_mul {M : ℕ} (F : ℕ → ℂ) :
    ∑ j ∈ Finset.range (2 * M), F j = ∑ k ∈ Finset.range M, (F (2 * k) + F (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private lemma isBigO_atTop_of_one_le_bound {g : ℝ → ℂ} {α C : ℝ}
    (hbd : ∀ ⦃lam : ℝ⦄, 1 ≤ lam → ‖g lam‖ ≤ C * lam ^ α) :
    g =O[atTop] fun lam : ℝ ↦ lam ^ α := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlam) α)]
  exact hbd hlam

private lemma signPow_two_mul_sub_one {l : ℕ} (hl : 1 ≤ l) : signPow (2 * l - 1) = -1 := by
  rw [signPow_def, show 2 * l - 1 = 2 * (l - 1) + 1 by omega, pow_succ, pow_mul]; norm_num

private lemma tildec_odd_even {s : ℝ} (hs : s = 1 ∨ s = -1) {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    tildec s (2 * l - 1) (2 * k) = (2 / ((2 * l - 1 : ℕ) : ℂ)) *
      Complex.ofReal (Real.cos (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ)))) *
      Complex.Gamma (((2 * k + 1 : ℕ) : ℂ) / ((2 * l - 1 : ℕ) : ℂ)) := by
  let θ : ℝ := Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ))
  have hcos : Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((-(s * θ) : ℝ) : ℂ) * Complex.I) = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, show Real.cos (s * θ) = Real.cos θ by
        rcases hs with rfl | rfl <;> simp [Real.cos_neg]]; ring
  rw [tildec_eq_Gamma, signPow_two_mul_sub_one hl, pow_mul, neg_one_sq, one_pow, one_mul,
    show (s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (((2 * k + 1 : ℕ) : ℂ) /
      ((2 * l - 1 : ℕ) : ℂ)) = ((s * θ : ℝ) : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring,
    show (s : ℂ) * ((-1 : ℤ) : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (((2 * k + 1 : ℕ) : ℂ) /
      ((2 * l - 1 : ℕ) : ℂ)) = ((-(s * θ) : ℝ) : ℂ) * Complex.I by
      dsimp only [θ]; push_cast; ring, hcos]
  dsimp only [θ]; ring

private lemma tildec_odd_odd {s : ℝ} (hs : s = 1 ∨ s = -1) {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    tildec s (2 * l - 1) (2 * k + 1) = (2 / ((2 * l - 1 : ℕ) : ℂ)) * ((s : ℂ) * Complex.I *
      Complex.ofReal (Real.sin (Real.pi * ((2 * k + 2 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ))))) *
      Complex.Gamma (((2 * k + 2 : ℕ) : ℂ) / ((2 * l - 1 : ℕ) : ℂ)) := by
  let θ : ℝ := Real.pi * ((2 * k + 2 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ))
  have hsin : Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I) +
      (-1 : ℂ) * Complex.exp (((-(s * θ) : ℝ) : ℂ) * Complex.I) =
      2 * (s : ℂ) * Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_sin, show (Real.sin (s * θ) : ℂ) =
        (s : ℂ) * (Real.sin θ : ℂ) by rcases hs with rfl | rfl <;> simp [Real.sin_neg]]; ring
  rw [tildec_eq_Gamma, signPow_two_mul_sub_one hl,
    show (-1 : ℂ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul, neg_one_sq]; simp,
    show (s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (((2 * k + 1 + 1 : ℕ) : ℂ) /
      ((2 * l - 1 : ℕ) : ℂ)) = ((s * θ : ℝ) : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring,
    show (s : ℂ) * ((-1 : ℤ) : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (((2 * k + 1 + 1 : ℕ) : ℂ) /
      ((2 * l - 1 : ℕ) : ℂ)) = ((-(s * θ) : ℝ) : ℂ) * Complex.I by
      dsimp only [θ]; push_cast; ring, hsin]
  dsimp only [θ]; ring

/-- Quantitative odd-degree (`m = 2 l - 1`) asymptotic expansion for `tildeJ` on `1 ≤ lam`. -/
theorem cor_cor01_part1_bound {s τ δ : ℝ} (hs : s = 1 ∨ s = -1) {l N : ℕ} (hl : 1 ≤ l)
    (hlN : l ≤ N) (hδ : -1 ≤ δ) (hδl : δ < ((2 * l - 1 : ℕ) : ℝ) - 1) {a : ℝ → ℂ}
    (ha : InClassA τ δ a) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam →
      ‖tildeJ s (2 * l - 1) a lam - (2 / ((2 * l - 1 : ℕ) : ℂ)) *
        ∑ k ∈ Finset.range (N - l + 1),
          (Complex.ofReal
              (Real.cos (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ)))) *
            Complex.Gamma (((2 * k + 1 : ℕ) : ℂ) / ((2 * l - 1 : ℕ) : ℂ)) *
            (iteratedDeriv (2 * k) a 0 / ((2 * k).factorial : ℂ)) *
            ((lam ^ (-(((2 * k + 1 : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) : ℝ) : ℂ) +
          (s : ℂ) * Complex.I *
            Complex.ofReal
              (Real.sin (Real.pi * ((2 * k + 2 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ)))) *
            Complex.Gamma (((2 * k + 2 : ℕ) : ℂ) / ((2 * l - 1 : ℕ) : ℂ)) *
            (iteratedDeriv (2 * k + 1) a 0 / ((2 * k + 1).factorial : ℂ)) *
            ((lam ^ (-(((2 * k + 2 : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) : ℝ) : ℂ))‖ ≤
        C * lam ^ (-(2 * ((N : ℝ) - (l : ℝ) + 1) / ((2 * l - 1 : ℕ) : ℝ))) := by
  have hm : 1 ≤ 2 * l - 1 := by omega
  have hmN : 2 * l - 1 < 2 * N + 1 := by omega
  obtain ⟨C₀, hC₀_pos, hbd⟩ := thm_th02_part2_bound (τ := τ) hm hmN hδ hδl
  let K : ℝ := C₀ * (maxDerivZero (2 * N + 1) a + symbolSeminorm τ δ ((2 * N + 1) +
    indexL0 ((2 * l - 1 : ℕ) : ℝ) (((2 * N + 1 : ℕ) : ℝ) + 1) +
    indexLpq ((2 * l - 1 : ℕ) : ℝ) (((2 * N + 1 : ℕ) : ℝ) + 1) τ δ) a) + 1
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hC₀_pos.le
    (add_nonneg (maxDerivZero_nonneg _ a) (symbolSeminorm_nonneg _ _ _ _))) zero_lt_one
  refine ⟨K, hK_pos, fun lam hlam ↦ ?_⟩
  have hsum_eq : (∑ k ∈ Finset.range (N - l + 1),
      (tildec s (2 * l - 1) (2 * k) * (iteratedDeriv (2 * k) a 0 / ((2 * k).factorial : ℂ)) *
          ((lam ^ (-(((2 * k + 1 : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) : ℝ) : ℂ) +
        tildec s (2 * l - 1) (2 * k + 1) *
          (iteratedDeriv (2 * k + 1) a 0 / ((2 * k + 1).factorial : ℂ)) *
          ((lam ^ (-(((2 * k + 1 + 1 : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) : ℝ) : ℂ))) =
      (2 / ((2 * l - 1 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (N - l + 1),
        (Complex.ofReal
            (Real.cos (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ)))) *
          Complex.Gamma (((2 * k + 1 : ℕ) : ℂ) / ((2 * l - 1 : ℕ) : ℂ)) *
          (iteratedDeriv (2 * k) a 0 / ((2 * k).factorial : ℂ)) *
          ((lam ^ (-(((2 * k + 1 : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) : ℝ) : ℂ) +
        (s : ℂ) * Complex.I *
          Complex.ofReal
            (Real.sin (Real.pi * ((2 * k + 2 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ)))) *
          Complex.Gamma (((2 * k + 2 : ℕ) : ℂ) / ((2 * l - 1 : ℕ) : ℂ)) *
          (iteratedDeriv (2 * k + 1) a 0 / ((2 * k + 1).factorial : ℂ)) *
          ((lam ^ (-(((2 * k + 2 : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tildec_odd_even hs hl k, tildec_odd_odd hs hl k,
      show 2 * k + 1 + 1 = 2 * k + 2 from rfl]; ring
  rw [thm_th02_part2_eq (N := 2 * N + 1) hm hmN hs (zero_lt_one.trans_le hlam) hδ hδl ha,
    show 2 * N + 1 - (2 * l - 1) = 2 * (N - l + 1) by omega, sum_range_two_mul, hsum_eq,
    add_sub_cancel_left]
  have hexp_le : lam ^ (-((((2 * N + 1 : ℕ) : ℝ) - ((2 * l - 1 : ℕ) : ℝ) + 1) /
      ((2 * l - 1 : ℕ) : ℝ))) ≤
      lam ^ (-(2 * ((N : ℝ) - (l : ℝ) + 1) / ((2 * l - 1 : ℕ) : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_le hlam ?_
    have hm_pos : (0 : ℝ) < ((2 * l - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    have hnum : 2 * ((N : ℝ) - (l : ℝ) + 1) ≤
        ((2 * N + 1 : ℕ) : ℝ) - ((2 * l - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * l)]; push_cast; linarith
    linarith [div_le_div_of_nonneg_right hnum hm_pos.le]
  exact (hbd ha hs hlam).trans (mul_le_mul (by dsimp only [K]; linarith) hexp_le
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlam) _).le hK_pos.le)

/-- Landau `=O[atTop]` odd-degree (`m = 2 l - 1`) asymptotic expansion for `tildeJ`. -/
theorem cor_cor01_part1 {s τ δ : ℝ} (hs : s = 1 ∨ s = -1) {l N : ℕ} (hl : 1 ≤ l)
    (hlN : l ≤ N) (hδ : -1 ≤ δ) (hδl : δ < ((2 * l - 1 : ℕ) : ℝ) - 1) {a : ℝ → ℂ}
    (ha : InClassA τ δ a) :
    (fun lam : ℝ ↦ tildeJ s (2 * l - 1) a lam - (2 / ((2 * l - 1 : ℕ) : ℂ)) *
      ∑ k ∈ Finset.range (N - l + 1),
        (Complex.ofReal
            (Real.cos (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ)))) *
          Complex.Gamma (((2 * k + 1 : ℕ) : ℂ) / ((2 * l - 1 : ℕ) : ℂ)) *
          (iteratedDeriv (2 * k) a 0 / ((2 * k).factorial : ℂ)) *
          ((lam ^ (-(((2 * k + 1 : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) : ℝ) : ℂ) +
        (s : ℂ) * Complex.I *
          Complex.ofReal
            (Real.sin (Real.pi * ((2 * k + 2 : ℕ) : ℝ) / (2 * ((2 * l - 1 : ℕ) : ℝ)))) *
          Complex.Gamma (((2 * k + 2 : ℕ) : ℂ) / ((2 * l - 1 : ℕ) : ℂ)) *
          (iteratedDeriv (2 * k + 1) a 0 / ((2 * k + 1).factorial : ℂ)) *
          ((lam ^ (-(((2 * k + 2 : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) : ℝ) : ℂ))) =O[atTop]
      fun lam : ℝ ↦ lam ^ (-(2 * ((N : ℝ) - (l : ℝ) + 1) / ((2 * l - 1 : ℕ) : ℝ))) := by
  obtain ⟨C, _, hbd⟩ := cor_cor01_part1_bound hs hl hlN hδ hδl ha
  exact isBigO_atTop_of_one_le_bound hbd

private lemma tildec_even_even (s : ℝ) (l k : ℕ) :
    tildec s (2 * l) (2 * k) =
      2 * generalizedFresnel s ((2 * l : ℕ) : ℂ) ((2 * k + 1 : ℕ) : ℂ) := by
  have hsp : signPow (2 * l) = 1 := by rw [signPow_def, pow_mul]; norm_num
  rw [tildec_def, generalizedFresnelSignPow, hsp, Int.cast_one, mul_one, pow_mul, neg_one_sq,
    one_pow, one_mul]; ring

private lemma tildec_even_odd (s : ℝ) (l k : ℕ) : tildec s (2 * l) (2 * k + 1) = 0 := by
  have hsp : signPow (2 * l) = 1 := by rw [signPow_def, pow_mul]; norm_num
  have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul, neg_one_sq]; simp
  rw [tildec_def, generalizedFresnelSignPow, hsp, Int.cast_one, mul_one, hpow]; ring

/-- Quantitative even-degree (`m = 2 l`) asymptotic expansion for `tildeJ` on `1 ≤ lam`. -/
theorem cor_cor01_part2_bound {s τ δ : ℝ} (hs : s = 1 ∨ s = -1) {l N : ℕ} (hl : 1 ≤ l)
    (hlN : l ≤ N) (hδ : -1 ≤ δ) (hδl : δ < ((2 * l : ℕ) : ℝ) - 1) {a : ℝ → ℂ}
    (ha : InClassA τ δ a) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam →
      ‖tildeJ s (2 * l) a lam - 2 * ∑ k ∈ Finset.range (N - l + 1),
        generalizedFresnel s ((2 * l : ℕ) : ℂ) ((2 * k + 1 : ℕ) : ℂ) *
          (iteratedDeriv (2 * k) a 0 / ((2 * k).factorial : ℂ)) *
          ((lam ^ (-(((2 * k + 1 : ℕ) : ℝ) / ((2 * l : ℕ) : ℝ))) : ℝ) : ℂ)‖ ≤
        C * lam ^ (-(((N : ℝ) - (l : ℝ) + 1) / (l : ℝ))) := by
  have hm : 1 ≤ 2 * l := by omega
  have hmN : 2 * l < 2 * N + 1 := by omega
  obtain ⟨C₀, hC₀_pos, hbd⟩ := thm_th02_part2_bound (τ := τ) hm hmN hδ hδl
  let K : ℝ := C₀ * (maxDerivZero (2 * N + 1) a + symbolSeminorm τ δ ((2 * N + 1) +
    indexL0 ((2 * l : ℕ) : ℝ) (((2 * N + 1 : ℕ) : ℝ) + 1) +
    indexLpq ((2 * l : ℕ) : ℝ) (((2 * N + 1 : ℕ) : ℝ) + 1) τ δ) a) + 1
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hC₀_pos.le
    (add_nonneg (maxDerivZero_nonneg _ a) (symbolSeminorm_nonneg _ _ _ _))) zero_lt_one
  refine ⟨K, hK_pos, fun lam hlam ↦ ?_⟩
  have heq := thm_th02_part2_eq (N := 2 * N + 1) hm hmN hs (zero_lt_one.trans_le hlam) hδ hδl ha
  let T : ℕ → ℂ := fun j ↦ tildec s (2 * l) j * (iteratedDeriv j a 0 / (j.factorial : ℂ)) *
    ((lam ^ (-(((j + 1 : ℕ) : ℝ) / ((2 * l : ℕ) : ℝ))) : ℝ) : ℂ)
  have hlast : T (2 * (N - l) + 1) = 0 := by dsimp only [T]; rw [tildec_even_odd]; simp
  have hsum_eq : ∑ j ∈ Finset.range (2 * N + 1 - 2 * l), T j =
      2 * ∑ k ∈ Finset.range (N - l + 1),
        generalizedFresnel s ((2 * l : ℕ) : ℂ) ((2 * k + 1 : ℕ) : ℂ) *
          (iteratedDeriv (2 * k) a 0 / ((2 * k).factorial : ℂ)) *
          ((lam ^ (-(((2 * k + 1 : ℕ) : ℝ) / ((2 * l : ℕ) : ℝ))) : ℝ) : ℂ) := by
    rw [show 2 * N + 1 - 2 * l = 2 * (N - l) + 1 by omega,
      ← add_zero (∑ j ∈ Finset.range (2 * (N - l) + 1), T j), ← hlast, ← Finset.sum_range_succ,
      show 2 * (N - l) + 1 + 1 = 2 * (N - l + 1) by omega, sum_range_two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [T, tildec_even_even, tildec_even_odd, zero_mul, add_zero]; ring
  rw [heq]; change ‖(∑ j ∈ Finset.range (2 * N + 1 - 2 * l), T j + _) - _‖ ≤ _
  rw [hsum_eq, add_sub_cancel_left]
  have h1 := hbd ha hs hlam
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (((2 * N + 1 : ℕ) : ℝ) - ((2 * l : ℕ) : ℝ) + 1) / ((2 * l : ℕ) : ℝ) =
      ((N : ℝ) - (l : ℝ) + 1) / (l : ℝ) by push_cast; field_simp [hl0]; ring] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlam) _).le)

/-- Landau `=O[atTop]` even-degree (`m = 2 l`) asymptotic expansion for `tildeJ`. -/
theorem cor_cor01_part2 {s τ δ : ℝ} (hs : s = 1 ∨ s = -1) {l N : ℕ} (hl : 1 ≤ l)
    (hlN : l ≤ N) (hδ : -1 ≤ δ) (hδl : δ < ((2 * l : ℕ) : ℝ) - 1) {a : ℝ → ℂ}
    (ha : InClassA τ δ a) :
    (fun lam : ℝ ↦ tildeJ s (2 * l) a lam - 2 * ∑ k ∈ Finset.range (N - l + 1),
      generalizedFresnel s ((2 * l : ℕ) : ℂ) ((2 * k + 1 : ℕ) : ℂ) *
        (iteratedDeriv (2 * k) a 0 / ((2 * k).factorial : ℂ)) *
        ((lam ^ (-(((2 * k + 1 : ℕ) : ℝ) / ((2 * l : ℕ) : ℝ))) : ℝ) : ℂ)) =O[atTop]
      fun lam : ℝ ↦ lam ^ (-(((N : ℝ) - (l : ℝ) + 1) / (l : ℝ))) := by
  obtain ⟨C, _, hbd⟩ := cor_cor01_part2_bound hs hl hlN hδ hδl ha
  exact isBigO_atTop_of_one_le_bound hbd

private lemma norm_tildeJ_le_of_one_le {m : ℕ} (hm : 1 ≤ m) {s τ δ : ℝ} (hs : s = 1 ∨ s = -1)
    (hδ : -1 ≤ δ) (hδm : δ < (m : ℝ) - 1) {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam → ‖tildeJ s m a lam‖ ≤ C := by
  obtain ⟨C₀, _, hbd⟩ := norm_tildeI_le_of_one_le (by exact_mod_cast hm) zero_lt_one hδ hδm
    (le_refl (indexLpq (m : ℝ) 1 τ δ))
  let K : ℝ := 2 * C₀ * symbolSeminorm τ δ (indexLpq (m : ℝ) 1 τ δ) a + 1
  refine ⟨K, add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (symbolSeminorm_nonneg _ _ _ _))
    zero_lt_one, fun lam hlam ↦ ?_⟩
  rw [tildeJ_eq_tildeI_add_tildeI_neg hm hs (zero_lt_one.trans_le hlam) hδ hδm ha,
    mul_comm (signPow m : ℝ) s]
  have h2 := hbd ha.comp_neg (signPow_mul_or hs m) hlam; rw [symbolSeminorm_comp_neg] at h2
  exact (norm_add_le _ _).trans
    ((add_le_add (hbd ha hs hlam) h2).trans (by dsimp only [K]; linarith))

/-- Quantitative rapid-decay bound for the linear-phase oscillatory Fourier integral
`tildeJ s 1 a` on `1 ≤ lam`, for any `a ∈ A^τ_δ(ℝ)` with `-1 ≤ δ < 0` and `N : ℕ`. -/
theorem cor_cor01_part3_bound {s τ δ : ℝ} (hs : s = 1 ∨ s = -1) (N : ℕ) (hδ : -1 ≤ δ)
    (hδ0 : δ < 0) {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam → ‖tildeJ s 1 a lam‖ ≤ C * lam ^ (-(2 * (N : ℝ))) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · obtain ⟨C, hC_pos, hbd⟩ :=
      norm_tildeJ_le_of_one_le (m := 1) le_rfl hs hδ (by norm_num; exact hδ0) ha
    exact ⟨C, hC_pos, fun lam hlam ↦ by simpa using hbd hlam⟩
  · obtain ⟨C, hC_pos, hbd⟩ := cor_cor01_part1_bound hs (l := 1) le_rfl
      (Nat.pos_of_ne_zero hN0) hδ (by norm_num; exact hδ0) ha
    refine ⟨C, hC_pos, fun lam hlam ↦ ?_⟩
    have h1 := hbd hlam
    have hcos0 (k : ℕ) :
        Real.cos (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 * ((2 * 1 - 1 : ℕ) : ℝ))) = 0 := by
      rw [show Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 * ((2 * 1 - 1 : ℕ) : ℝ)) =
        (k : ℝ) * Real.pi + Real.pi / 2 by push_cast; ring, Real.cos_add_pi_div_two,
        Real.sin_nat_mul_pi, neg_zero]
    have hsin0 (k : ℕ) :
        Real.sin (Real.pi * ((2 * k + 2 : ℕ) : ℝ) / (2 * ((2 * 1 - 1 : ℕ) : ℝ))) = 0 := by
      rw [show Real.pi * ((2 * k + 2 : ℕ) : ℝ) / (2 * ((2 * 1 - 1 : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    rw [Finset.sum_eq_zero fun k _ ↦ by rw [hcos0 k, hsin0 k]; simp, mul_zero, sub_zero] at h1
    simpa using h1

/-- Landau `=O[atTop]` rapid decay for the linear-phase Fourier integral `tildeJ s 1 a`. -/
theorem cor_cor01_part3 {s τ δ : ℝ} (hs : s = 1 ∨ s = -1) (N : ℕ) (hδ : -1 ≤ δ)
    (hδ0 : δ < 0) {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    tildeJ s 1 a =O[atTop] fun lam : ℝ ↦ lam ^ (-(2 * (N : ℝ))) := by
  obtain ⟨C, _, hbd⟩ := cor_cor01_part3_bound hs N hδ hδ0 ha
  exact isBigO_atTop_of_one_le_bound hbd

private lemma gamma_add_half_div_two_mul_factorial (k : ℕ) :
    Complex.Gamma ((k : ℂ) + 1 / 2) / ((2 * k).factorial : ℂ) =
      (Real.sqrt Real.pi : ℂ) / ((4 : ℂ) ^ k * (k.factorial : ℂ)) := by
  have hf2k : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk : ((4 : ℂ) ^ k * (k.factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [show Complex.Gamma ((k : ℂ) + 1 / 2) = (Real.Gamma ((k : ℝ) + 1 / 2) : ℂ) by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl, Real.Gamma_nat_add_half_eq_factorial k]
  push_cast; field_simp [hf2k, hfk]

/-- Quantitative stationary-phase expansion for the quadratic-phase oscillatory integral
`tildeJ s 2 a lam` on `1 ≤ lam`, for any `a ∈ A^τ_δ(ℝ)` with `-1 ≤ δ < 1` and `N : ℕ`. -/
theorem cor_cor01_part4_bound {s τ δ : ℝ} (hs : s = 1 ∨ s = -1) (N : ℕ) (hδ : -1 ≤ δ)
    (hδ1 : δ < 1) {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam →
      ‖tildeJ s 2 a lam - (Real.sqrt Real.pi : ℂ) * ∑ k ∈ Finset.range N,
        Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * ((k : ℂ) + 1 / 2)) *
          (iteratedDeriv (2 * k) a 0 / ((4 : ℂ) ^ k * (k.factorial : ℂ))) *
          ((lam ^ (-(k : ℝ) - 1 / 2) : ℝ) : ℂ)‖ ≤ C * lam ^ (-(N : ℝ)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · obtain ⟨C, hC_pos, hbd⟩ :=
      norm_tildeJ_le_of_one_le (m := 2) (by omega) hs hδ (by norm_num; exact hδ1) ha
    exact ⟨C, hC_pos, fun lam hlam ↦ by simpa using hbd hlam⟩
  · have h1N : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hmN : 2 < 2 * N + 1 := by omega
    have hδ2 : δ < ((2 : ℕ) : ℝ) - 1 := by norm_num; exact hδ1
    obtain ⟨C₀, hC₀_pos, hbd⟩ :=
      thm_th02_part2_bound (m := 2) (N := 2 * N + 1) (τ := τ) (by omega) hmN hδ hδ2
    let K : ℝ := C₀ * (maxDerivZero (2 * N + 1) a + symbolSeminorm τ δ ((2 * N + 1) +
      indexL0 ((2 : ℕ) : ℝ) (((2 * N + 1 : ℕ) : ℝ) + 1) +
      indexLpq ((2 : ℕ) : ℝ) (((2 * N + 1 : ℕ) : ℝ) + 1) τ δ) a) + 1
    refine ⟨K, add_pos_of_nonneg_of_pos (mul_nonneg hC₀_pos.le
      (add_nonneg (maxDerivZero_nonneg _ a) (symbolSeminorm_nonneg _ _ _ _))) zero_lt_one,
      fun lam hlam ↦ ?_⟩
    have heq := thm_th02_part2_eq (m := 2) (N := 2 * N + 1) (by omega) hmN hs
      (zero_lt_one.trans_le hlam) hδ hδ2 ha
    let T : ℕ → ℂ := fun j ↦ tildec s 2 j * (iteratedDeriv j a 0 / (j.factorial : ℂ)) *
      ((lam ^ (-(((j + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) : ℝ) : ℂ)
    have hlast : T (2 * (N - 1) + 1) = 0 := by
      dsimp only [T]; rw [tildec_even_odd s 1 (N - 1)]; simp
    have hsum_eq : ∑ j ∈ Finset.range (2 * N + 1 - 2), T j =
        (Real.sqrt Real.pi : ℂ) * ∑ k ∈ Finset.range N,
          Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * ((k : ℂ) + 1 / 2)) *
            (iteratedDeriv (2 * k) a 0 / ((4 : ℂ) ^ k * (k.factorial : ℂ))) *
            ((lam ^ (-(k : ℝ) - 1 / 2) : ℝ) : ℂ) := by
      rw [show 2 * N + 1 - 2 = 2 * (N - 1) + 1 by omega,
        ← add_zero (∑ j ∈ Finset.range (2 * (N - 1) + 1), T j), ← hlast, ← Finset.sum_range_succ,
        show 2 * (N - 1) + 1 + 1 = 2 * N by omega, sum_range_two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hodd : T (2 * k + 1) = 0 := by dsimp only [T]; rw [tildec_even_odd s 1 k]; simp
      have heven : tildec s 2 (2 * k) =
          Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * ((k : ℂ) + 1 / 2)) *
            Complex.Gamma ((k : ℂ) + 1 / 2) := by
        have hc := tildec_even_even s 1 k; simp only [Nat.mul_one] at hc
        rw [hc, generalizedFresnel_def,
          show (((2 * k + 1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = (k : ℂ) + 1 / 2 by push_cast; ring]
        push_cast; ring
      rw [hodd, add_zero]; dsimp only [T]
      rw [heven,
        show -(((2 * k + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = -(k : ℝ) - 1 / 2 by push_cast; ring]
      set E_k : ℂ := Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * ((k : ℂ) + 1 / 2))
      rw [show E_k * Complex.Gamma ((k : ℂ) + 1 / 2) *
          (iteratedDeriv (2 * k) a 0 / ((2 * k).factorial : ℂ)) =
          E_k * (Complex.Gamma ((k : ℂ) + 1 / 2) / ((2 * k).factorial : ℂ)) *
            iteratedDeriv (2 * k) a 0 by ring, gamma_add_half_div_two_mul_factorial k]; ring
    rw [heq]; change ‖(∑ j ∈ Finset.range (2 * N + 1 - 2), T j + _) - _‖ ≤ _
    rw [hsum_eq, add_sub_cancel_left]
    have hrem := hbd ha hs hlam
    rw [show (((2 * N + 1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (N : ℝ) by
      push_cast; ring] at hrem
    exact hrem.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlam) _).le)

/-- Landau `=O[atTop]` stationary-phase expansion for the quadratic-phase oscillatory integral
`tildeJ s 2 a`. -/
theorem cor_cor01_part4 {s τ δ : ℝ} (hs : s = 1 ∨ s = -1) (N : ℕ) (hδ : -1 ≤ δ)
    (hδ1 : δ < 1) {a : ℝ → ℂ} (ha : InClassA τ δ a) :
    (fun lam : ℝ ↦ tildeJ s 2 a lam - (Real.sqrt Real.pi : ℂ) * ∑ k ∈ Finset.range N,
      Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * ((k : ℂ) + 1 / 2)) *
        (iteratedDeriv (2 * k) a 0 / ((4 : ℂ) ^ k * (k.factorial : ℂ))) *
        ((lam ^ (-(k : ℝ) - 1 / 2) : ℝ) : ℂ)) =O[atTop]
      fun lam : ℝ ↦ lam ^ (-(N : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := cor_cor01_part4_bound hs N hδ hδ1 ha
  exact isBigO_atTop_of_one_le_bound hbd

end

end Papers.arxiv_2005_12754
