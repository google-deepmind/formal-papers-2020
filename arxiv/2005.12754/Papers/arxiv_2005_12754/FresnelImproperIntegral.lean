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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Generalized Fresnel Improper Integrals

This module defines the generalized Fresnel integral value `generalizedFresnel` and formalizes
Lemma 4.1 (the improper integral evaluation of $\int_0^\infty e^{\pm i x^p} x^{q-1}\,dx$
for $0 < q < p$), together with the `[1, \infty)` integration-by-parts limit needed for
Theorem 4.2 (i), from Section 4 of Nagano and Miyazaki (`arXiv:2005.12754`), proved in Lean
with standard Lean axioms.

## Main declarations

- `generalizedFresnel`, `generalizedFresnel_def`, `generalizedFresnel_neg_ofReal`,
  `star_generalizedFresnel_one_ofReal`: closed-form value
  `p^{-1} \exp(s i (\pi / 2) (q / p)) \Gamma(q / p)` and conjugation symmetry.
- `intervalIntegrable_exp_rpow_mul_rpow`, `tendsto_integral_zero_exp_rpow_mul_rpow`:
  interval integrability and vanishing at `0⁺` for `0 < q`.
- `tendsto_integral_exp_rpow_mul_rpow`, `tendsto_integral_zero_atTop_exp_rpow_mul_rpow`:
  double-limit and one-sided improper integral evaluation for `0 < q < p` and `s = ±1`.
- `integrableOn_exp_rpow_mul_rpow_sub_Ioi_one`,
  `tendsto_integral_one_exp_rpow_mul_rpow_eq_ibp`: `[1, ∞)` integration-by-parts convergence
  for `0 < q < p`.

## Source correspondence

- Lemma 4.1: `tendsto_integral_exp_rpow_mul_rpow`,
  `tendsto_integral_zero_atTop_exp_rpow_mul_rpow`,
  `integrableOn_exp_rpow_mul_rpow_sub_Ioi_one`,
  `tendsto_integral_one_exp_rpow_mul_rpow_eq_ibp`.
-/

public section

namespace Papers.arxiv_2005_12754

open Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate

noncomputable section

/-! ### Generalized Fresnel value and conjugation symmetry -/

/-- Closed-form value `p^{-1} \exp(s i (\pi / 2) (q / p)) \Gamma(q / p)` of the generalized
Fresnel integral `I_{p,q}^{\pm}` with sign parameter `s : ℝ` (`1` for `+`, `-1` for `-`). -/
@[expose] def generalizedFresnel (s : ℝ) (p q : ℂ) : ℂ :=
  p⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q / p)) *
    Complex.Gamma (q / p)

/-- Unfolding identity for `generalizedFresnel`. -/
theorem generalizedFresnel_def (s : ℝ) (p q : ℂ) :
    generalizedFresnel s p q =
      p⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q / p)) *
        Complex.Gamma (q / p) := rfl

/-- Complex conjugation negates the sign parameter `s` of `generalizedFresnel` for real
`p` and `q`. -/
theorem generalizedFresnel_neg_ofReal (s p q : ℝ) :
    generalizedFresnel (-s) (p : ℂ) (q : ℂ) =
      star (generalizedFresnel s (p : ℂ) (q : ℂ)) := by
  simp only [generalizedFresnel_def, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, ← Complex.Gamma_conj, Complex.ofReal_neg]
  simp only [map_div₀, map_ofNat, Complex.conj_ofReal]
  ring_nf

/-- Specialization of `generalizedFresnel_neg_ofReal` to `s = 1`. -/
theorem star_generalizedFresnel_one_ofReal (p q : ℝ) :
    star (generalizedFresnel 1 (p : ℂ) (q : ℂ)) =
      generalizedFresnel (-1) (p : ℂ) (q : ℂ) := by
  simpa using (generalizedFresnel_neg_ofReal 1 p q).symm

/-! ### Interval integrability and `ε → 0⁺` behavior -/

private lemma norm_exp_rpow (s p x : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)).re = 0 by
    simp [Complex.mul_re], Real.exp_zero]

/-- For `0 < q` and any `s, p, a, b : ℝ`, the generalized Fresnel integrand
`x ↦ exp(s i x^p) x^{q-1}` is interval integrable on `[a, b]` (generalizing `0 ≤ a, 0 ≤ b`). -/
theorem intervalIntegrable_exp_rpow_mul_rpow {s p q a b : ℝ} (hq : 0 < q) :
    IntervalIntegrable (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ))
      volume a b := by
  have hrpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (q - 1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff] at hrpow ⊢
  refine hrpow.norm.mono' ?_ ?_
  · exact ((Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const p)))).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_id.pow_const (q - 1)))).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, norm_exp_rpow, one_mul, Complex.norm_real]

/-- For `0 < q`, the integral of `exp(s i x^p) x^{q-1}` over `[0, ε]` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_integral_zero_exp_rpow_mul_rpow {s p q : ℝ} (hq : 0 < q) :
    Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..ε,
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  have hcont := intervalIntegral.continuous_primitive
    (fun a b ↦ intervalIntegrable_exp_rpow_mul_rpow (s := s) (p := p) hq) 0
  have h0 : ∫ x in (0 : ℝ)..(0 : ℝ),
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ) = 0 :=
    intervalIntegral.integral_same
  exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-! ### Log-polar Cauchy rectangle proof of Lemma 4.1 -/

private def rectIntegrand (p q : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.I * Complex.exp ((p : ℂ) * w) + (q : ℂ) * w)

private lemma differentiable_rectIntegrand (p q : ℝ) : Differentiable ℂ (rectIntegrand p q) :=
  (((differentiable_id.const_mul (p : ℂ)).cexp.const_mul Complex.I).add
    (differentiable_id.const_mul (q : ℂ))).cexp

private lemma bottom_edge_eq {p q ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∫ x : ℝ in Real.log ε..Real.log R, rectIntegrand p q ((x : ℂ) + (0 : ℂ) * Complex.I) =
      ∫ u in ε..R, Complex.exp ((1 : ℂ) * Complex.I * ((u ^ p : ℝ) : ℂ)) *
        ((u ^ (q - 1) : ℝ) : ℂ) := by
  have hderiv : ∀ x ∈ uIcc (Real.log ε) (Real.log R), HasDerivAt Real.exp (Real.exp x) x :=
    fun x _ ↦ Real.hasDerivAt_exp x
  have hg_Ioi : ContinuousOn (fun u : ℝ ↦
      Complex.exp ((1 : ℂ) * Complex.I * ((u ^ p : ℝ) : ℂ)) * ((u ^ (q - 1) : ℝ) : ℂ))
      (Ioi 0) := by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.cexp (ContinuousOn.mul continuousOn_const ?_)
      exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))
    · exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))
  have hg : ContinuousOn (fun u : ℝ ↦
      Complex.exp ((1 : ℂ) * Complex.I * ((u ^ p : ℝ) : ℂ)) * ((u ^ (q - 1) : ℝ) : ℂ))
      (Real.exp '' uIcc (Real.log ε) (Real.log R)) :=
    hg_Ioi.mono (by rintro _ ⟨x, _, rfl⟩; exact Real.exp_pos x)
  have hsub := intervalIntegral.integral_deriv_smul_comp' hderiv
    Real.continuous_exp.continuousOn hg
  rw [Real.exp_log hε, Real.exp_log hR] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  simp only [rectIntegrand, zero_mul, add_zero, Function.comp_apply, Complex.real_smul,
    Complex.exp_add, one_mul]
  rw [show (p : ℂ) * (x : ℂ) = ((Real.log (Real.exp x) * p : ℝ) : ℂ) by
      rw [Real.log_exp]; push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hexp_pos p,
    show (q : ℂ) * (x : ℂ) = ((Real.log (Real.exp x) * q : ℝ) : ℂ) by
      rw [Real.log_exp]; push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hexp_pos q,
    show Real.exp x ^ q = Real.exp x * Real.exp x ^ (q - 1) by
      rw [Real.rpow_sub_one hexp_pos.ne', mul_div_cancel₀ _ hexp_pos.ne']]
  push_cast
  ring

private lemma top_edge_eq {p q ε R : ℝ} (hp : 0 < p) (hε : 0 < ε) (hR : 0 < R) :
    ∫ x : ℝ in Real.log ε..Real.log R,
        rectIntegrand p q ((x : ℂ) + ((Real.pi / (2 * p) : ℝ) : ℂ) * Complex.I) =
      (p : ℂ)⁻¹ * Complex.exp ((1 : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * ((q : ℂ) / (p : ℂ))) *
        ∫ t in (ε ^ p)..(R ^ p), ((Real.exp (-t) : ℝ) : ℂ) * ((t ^ (q / p - 1) : ℝ) : ℂ) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (p * x)
  let f' : ℝ → ℝ := fun x ↦ p * Real.exp (p * x)
  have hderiv : ∀ x ∈ uIcc (Real.log ε) (Real.log R), HasDerivAt f (f' x) x := fun x _ ↦ by
    simpa [f, f', mul_comm] using ((hasDerivAt_id x).const_mul p).exp
  have hf'_cont : ContinuousOn f' (uIcc (Real.log ε) (Real.log R)) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hg_Ioi : ContinuousOn
      (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ) * ((t ^ (q / p - 1) : ℝ) : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp continuous_neg.rexp).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)))
  have hg : ContinuousOn (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ) * ((t ^ (q / p - 1) : ℝ) : ℂ))
      (f '' uIcc (Real.log ε) (Real.log R)) :=
    hg_Ioi.mono (by rintro _ ⟨x, _, rfl⟩; exact Real.exp_pos (p * x))
  have hsub := intervalIntegral.integral_deriv_smul_comp' hderiv hf'_cont hg
  have hfε : f (Real.log ε) = ε ^ p := by
    simp only [f]; rw [mul_comm, ← Real.rpow_def_of_pos hε p]
  have hfR : f (Real.log R) = R ^ p := by
    simp only [f]; rw [mul_comm, ← Real.rpow_def_of_pos hR p]
  rw [hfε, hfR] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hexp_pos : 0 < Real.exp (p * x) := Real.exp_pos (p * x)
  simp only [rectIntegrand, Function.comp_apply, f, f', Complex.real_smul, Complex.exp_add]
  have hphase : Complex.exp ((p : ℂ) * ((x : ℂ) + (Real.pi / (2 * p) : ℝ) * Complex.I)) =
      (Real.exp (p * x) : ℂ) * Complex.I := by
    rw [mul_add, Complex.exp_add, show (p : ℂ) * (x : ℂ) = ((p * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp,
      show (p : ℂ) * ((Real.pi / (2 * p) : ℝ) * Complex.I) = ((Real.pi : ℂ) / 2) * Complex.I by
        push_cast; field_simp [hp.ne'],
      Complex.exp_pi_div_two_mul_I]
  have hqphase : Complex.exp ((q : ℂ) * ((x : ℂ) + (Real.pi / (2 * p) : ℝ) * Complex.I)) =
      Complex.exp ((1 : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * ((q : ℂ) / (p : ℂ))) *
        ((Real.exp (p * x) ^ (q / p) : ℝ) : ℂ) := by
    rw [mul_add, Complex.exp_add, mul_comm]
    congr 1
    · congr 1; push_cast; field_simp [hp.ne']
    · rw [show (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        Real.rpow_def_of_pos hexp_pos, Real.log_exp,
        show (p * x) * (q / p) = q * x by field_simp [hp.ne']]
  rw [hphase, hqphase,
    show Complex.I * ((Real.exp (p * x) : ℂ) * Complex.I) = ((-Real.exp (p * x) : ℝ) : ℂ) by
      rw [mul_left_comm, Complex.I_mul_I]; push_cast; ring,
    ← Complex.ofReal_exp,
    show Real.exp (p * x) ^ (q / p) = Real.exp (p * x) * Real.exp (p * x) ^ (q / p - 1) by
      rw [Real.rpow_sub_one hexp_pos.ne', mul_div_cancel₀ _ hexp_pos.ne']]
  push_cast
  have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp [hpc]

private lemma tendsto_top_edge {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    Tendsto (fun uv : ℝ × ℝ ↦ ∫ x : ℝ in Real.log uv.1..Real.log uv.2,
        rectIntegrand p q ((x : ℂ) + ((Real.pi / (2 * p) : ℝ) : ℂ) * Complex.I))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (generalizedFresnel 1 p q)) := by
  have hp : 0 < p := hq.trans hqp
  let h : ℝ → ℂ := fun t ↦ ((Real.exp (-t) : ℝ) : ℂ) * ((t ^ (q / p - 1) : ℝ) : ℂ)
  have hgamma_int : IntegrableOn h (Ioi 0) := by
    have hqpc : 0 < ((q : ℂ) / (p : ℂ)).re := by
      rw [← Complex.ofReal_div, Complex.ofReal_re]
      exact div_pos hq hp
    refine (Complex.GammaIntegral_convergent hqpc).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only [h]
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (le_of_lt ht), Complex.ofReal_sub,
      Complex.ofReal_one]
  have hgamma_eq : ∫ t in Ioi (0 : ℝ), h t = Complex.Gamma ((q : ℂ) / (p : ℂ)) := by
    have hqpc : 0 < ((q : ℂ) / (p : ℂ)).re := by
      rw [← Complex.ofReal_div, Complex.ofReal_re]
      exact div_pos hq hp
    rw [Complex.Gamma_eq_integral hqpc, Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [h]
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (le_of_lt ht), Complex.ofReal_sub,
      Complex.ofReal_one]
  have h_eps : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..(ε ^ p), h t) (𝓝[>] 0) (𝓝 0) := by
    have h_uIcc : IntegrableOn h (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (zero_le_one' ℝ), integrableOn_Icc_iff_integrableOn_Ioc]
      exact hgamma_int.mono_set Ioc_subset_Ioi_self
    have hcont : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, h t) (uIcc (0 : ℝ) 1) :=
      intervalIntegral.continuousOn_primitive_interval h_uIcc
    have hu0 : Tendsto (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, h t) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
      have h0 : ∫ t in (0 : ℝ)..(0 : ℝ), h t = 0 := intervalIntegral.integral_same
      rw [← h0]
      exact (hcont (0 : ℝ) (left_mem_uIcc (a := (0 : ℝ)) (b := 1))).mono_left
        (nhdsWithin_mono 0 (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact Ioo_subset_Icc_self))
    have hepsp : Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝[Ioo (0 : ℝ) 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hp, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact ⟨Real.rpow_pos_of_pos hε.1 p, Real.rpow_lt_one hε.1.le hε.2 hp⟩
    exact hu0.comp hepsp
  have h_R : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(R ^ p), h t) atTop
      (𝓝 (Complex.Gamma ((q : ℂ) / (p : ℂ)))) := by
    rw [← hgamma_eq]
    exact intervalIntegral_tendsto_integral_Ioi 0 hgamma_int (tendsto_rpow_atTop hp)
  have h_diff : Tendsto (fun uv : ℝ × ℝ ↦ ∫ t in (uv.1 ^ p)..(uv.2 ^ p), h t)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Complex.Gamma ((q : ℂ) / (p : ℂ)))) := by
    have hlim : Tendsto (fun uv : ℝ × ℝ ↦
        (∫ t in (0 : ℝ)..(uv.2 ^ p), h t) - (∫ t in (0 : ℝ)..(uv.1 ^ p), h t))
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (Complex.Gamma ((q : ℂ) / (p : ℂ)) - 0)) :=
      (h_R.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := (atTop : Filter ℝ)))).sub
        (h_eps.comp (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := (atTop : Filter ℝ))))
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
    have hev2 : ∀ᶠ R : ℝ in atTop, 0 < R := eventually_gt_atTop 0
    filter_upwards [hev1.prod_mk hev2] with uv huv
    have h0ε : IntervalIntegrable h volume 0 (uv.1 ^ p) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.rpow_pos_of_pos huv.1 p).le]
      exact hgamma_int.mono_set Ioc_subset_Ioi_self
    have h0R : IntervalIntegrable h volume 0 (uv.2 ^ p) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.rpow_pos_of_pos huv.2 p).le]
      exact hgamma_int.mono_set Ioc_subset_Ioi_self
    exact intervalIntegral.integral_interval_sub_left h0R h0ε
  have hpref : generalizedFresnel 1 p q =
      (p : ℂ)⁻¹ * Complex.exp ((1 : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * ((q : ℂ) / (p : ℂ))) *
        Complex.Gamma ((q : ℂ) / (p : ℂ)) := by
    rw [generalizedFresnel_def, Complex.ofReal_one]
  rw [hpref]
  refine (h_diff.const_mul _).congr' ?_
  have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  have hev2 : ∀ᶠ R : ℝ in atTop, 0 < R := eventually_gt_atTop 0
  filter_upwards [hev1.prod_mk hev2] with uv huv
  exact (top_edge_eq hp huv.1 huv.2).symm

private lemma norm_rectIntegrand_vert {p q r y : ℝ} (hr : 0 < r) :
    ‖rectIntegrand p q ((Real.log r : ℂ) + (y : ℂ) * Complex.I)‖ =
      r ^ q * Real.exp (-(r ^ p * Real.sin (p * y))) := by
  rw [rectIntegrand, Complex.norm_exp, Complex.add_re]
  have h1 : (Complex.I * Complex.exp ((p : ℂ) * ((Real.log r : ℂ) + (y : ℂ) * Complex.I))).re =
      -(r ^ p * Real.sin (p * y)) := by
    rw [mul_add, Complex.exp_add,
      show (p : ℂ) * (Real.log r : ℂ) = ((Real.log r * p : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr p, mul_comm (y : ℂ) Complex.I,
      show (p : ℂ) * (Complex.I * (y : ℂ)) = ((p * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos (p * y), ← Complex.ofReal_sin (p * y)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add, zero_sub]
  have h2 : ((q : ℂ) * ((Real.log r : ℂ) + (y : ℂ) * Complex.I)).re = q * Real.log r := by
    simp [Complex.mul_re]
  rw [h1, h2, Real.exp_add, mul_comm, Real.rpow_def_of_pos hr q, mul_comm (Real.log r) q]

private lemma norm_vertical_edge_le {p q r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    ‖Complex.I • ∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)),
        rectIntegrand p q ((Real.log r : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (Real.pi / (2 * p)) * ((1 - Real.exp (-(r ^ p))) / r ^ (p - q)) := by
  have htop_nn : 0 ≤ Real.pi / (2 * p) := div_nonneg Real.pi_pos.le (by positivity)
  have hI_norm : ‖Complex.I • ∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)),
      rectIntegrand p q ((Real.log r : ℂ) + (y : ℂ) * Complex.I)‖ =
      ‖∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)),
        rectIntegrand p q ((Real.log r : ℂ) + (y : ℂ) * Complex.I)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  let a : ℝ := r ^ p * (2 / Real.pi * p)
  have ha_pos : 0 < a := by positivity
  have hint_exp : IntervalIntegrable (fun y : ℝ ↦ r ^ q * Real.exp (-a * y)) volume 0
      (Real.pi / (2 * p)) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hle : ‖∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)),
        rectIntegrand p q ((Real.log r : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)), r ^ q * Real.exp (-a * y) := by
    refine intervalIntegral.norm_integral_le_of_norm_le htop_nn ?_ hint_exp
    filter_upwards with y hy
    rw [norm_rectIntegrand_vert hr]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos hr q).le
    have hpy0 : 0 ≤ p * y := mul_nonneg hp.le hy.1.le
    have hpy1 : p * y ≤ Real.pi / 2 := by
      calc p * y ≤ p * (Real.pi / (2 * p)) := mul_le_mul_of_nonneg_left hy.2 hp.le
        _ = Real.pi / 2 := by field_simp [hp.ne']
    have hjordan : 2 / Real.pi * (p * y) ≤ Real.sin (p * y) := Real.mul_le_sin hpy0 hpy1
    have hmul := mul_le_mul_of_nonneg_left hjordan (Real.rpow_pos_of_pos hr p).le
    linarith [show a * y = r ^ p * (2 / Real.pi * (p * y)) by simp only [a]; ring]
  have hcalc : ∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)), r ^ q * Real.exp (-a * y) =
      (Real.pi / (2 * p)) * ((1 - Real.exp (-(r ^ p))) / r ^ (p - q)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t ↦ Real.exp t) (neg_ne_zero.mpr ha_pos.ne')]
    simp only [mul_zero, _root_.integral_exp, Real.exp_zero, smul_eq_mul]
    have ha_top : -a * (Real.pi / (2 * p)) = -(r ^ p) := by
      simp only [a]; field_simp [hp.ne', Real.pi_ne_zero]
    rw [ha_top, show (-a)⁻¹ * (Real.exp (-(r ^ p)) - 1) = (1 - Real.exp (-(r ^ p))) / a by ring]
    have hrpow_div : r ^ q / r ^ p = (r ^ (p - q))⁻¹ := by
      rw [← Real.rpow_sub hr, ← Real.rpow_neg hr.le, neg_sub]
    calc r ^ q * ((1 - Real.exp (-(r ^ p))) / a)
        = (Real.pi / (2 * p)) * ((1 - Real.exp (-(r ^ p))) * (r ^ q / r ^ p)) := by
          simp only [a]; field_simp [hp.ne', Real.pi_ne_zero]
      _ = (Real.pi / (2 * p)) * ((1 - Real.exp (-(r ^ p))) / r ^ (p - q)) := by
          rw [hrpow_div]; ring
  exact hI_norm.symm ▸ hle.trans_eq hcalc

private lemma tendsto_vertical_edge_atTop {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    Tendsto (fun R : ℝ ↦ Complex.I • ∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)),
        rectIntegrand p q ((Real.log R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hp : 0 < p := hq.trans hqp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrpow_lim : Tendsto (fun R : ℝ ↦ (Real.pi / (2 * p)) * R ^ (-(p - q))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hqp)).const_mul (Real.pi / (2 * p))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  refine (norm_vertical_edge_le hp hR).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg Real.pi_pos.le (by positivity))
  have h1 : 1 - Real.exp (-(R ^ p)) ≤ 1 := by linarith [Real.exp_pos (-(R ^ p))]
  calc (1 - Real.exp (-(R ^ p))) / R ^ (p - q)
      ≤ 1 / R ^ (p - q) := div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos hR _).le
    _ = R ^ (-(p - q)) := by rw [one_div, Real.rpow_neg hR.le]

private lemma tendsto_vertical_edge_nhdsGT_zero {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    Tendsto (fun ε : ℝ ↦ Complex.I • ∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)),
        rectIntegrand p q ((Real.log ε : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < p := hq.trans hqp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrpow_lim : Tendsto (fun ε : ℝ ↦ (Real.pi / (2 * p)) * ε ^ q) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0)).rpow_const_nhds_zero hq).const_mul
      (Real.pi / (2 * p))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  refine (norm_vertical_edge_le hp hε).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg Real.pi_pos.le (by positivity))
  have hexp : 1 - Real.exp (-(ε ^ p)) ≤ ε ^ p := by linarith [Real.add_one_le_exp (-(ε ^ p))]
  calc (1 - Real.exp (-(ε ^ p))) / ε ^ (p - q)
      ≤ ε ^ p / ε ^ (p - q) :=
        div_le_div_of_nonneg_right hexp (Real.rpow_pos_of_pos hε _).le
    _ = ε ^ q := by rw [← Real.rpow_sub hε, sub_sub_cancel]

private lemma tendsto_integral_exp_rpow_mul_rpow_one {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    Tendsto (fun uv : ℝ × ℝ ↦ ∫ x in uv.1..uv.2,
        Complex.exp ((1 : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (generalizedFresnel 1 p q)) := by
  have hp : 0 < p := hq.trans hqp
  have htop := tendsto_top_edge hq hqp
  have hV_R := (tendsto_vertical_edge_atTop hq hqp).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := (atTop : Filter ℝ)))
  have hV_eps := (tendsto_vertical_edge_nhdsGT_zero hq hqp).comp
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := (atTop : Filter ℝ)))
  have hsum : Tendsto (fun uv : ℝ × ℝ ↦
      (∫ x : ℝ in Real.log uv.1..Real.log uv.2,
          rectIntegrand p q ((x : ℂ) + ((Real.pi / (2 * p) : ℝ) : ℂ) * Complex.I)) +
        (Complex.I • ∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)),
          rectIntegrand p q ((Real.log uv.1 : ℂ) + (y : ℂ) * Complex.I)) -
        (Complex.I • ∫ y : ℝ in (0 : ℝ)..(Real.pi / (2 * p)),
          rectIntegrand p q ((Real.log uv.2 : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (generalizedFresnel 1 p q + 0 - 0)) :=
    (htop.add hV_eps).sub hV_R
  rw [add_zero, sub_zero] at hsum
  refine hsum.congr' ?_
  have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  have hev2 : ∀ᶠ R : ℝ in atTop, 0 < R := eventually_gt_atTop 0
  filter_upwards [hev1.prod_mk hev2] with uv huv
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (rectIntegrand p q) ⟨Real.log uv.1, 0⟩ ⟨Real.log uv.2, Real.pi / (2 * p)⟩
    (differentiable_rectIntegrand p q).differentiableOn
  simp only [Complex.ofReal_zero] at hcauchy ⊢
  rw [← bottom_edge_eq (p := p) (q := q) huv.1 huv.2]
  linear_combination -hcauchy

/-- Lemma 4.1 (double-limit form): for `s = ±1` and `0 < q < p`, the interval integral
`∫ x in ε..R, exp(s i x^p) x^{q-1}` converges to `generalizedFresnel s p q` as
`(ε, R) → (0⁺, ∞)`. -/
theorem tendsto_integral_exp_rpow_mul_rpow {s p q : ℝ} (hs : s = 1 ∨ s = -1)
    (hq : 0 < q) (hqp : q < p) :
    Tendsto (fun uv : ℝ × ℝ ↦ ∫ x in uv.1..uv.2,
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (generalizedFresnel s p q)) := by
  rcases hs with rfl | rfl
  · exact tendsto_integral_exp_rpow_mul_rpow_one hq hqp
  · have hconj : Tendsto (fun uv : ℝ × ℝ ↦ star (∫ x in uv.1..uv.2,
        Complex.exp ((1 : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ)))
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (star (generalizedFresnel 1 (p : ℂ) (q : ℂ)))) :=
      continuous_star.continuousAt.tendsto.comp (tendsto_integral_exp_rpow_mul_rpow_one hq hqp)
    rw [star_generalizedFresnel_one_ofReal] at hconj
    refine hconj.congr fun uv ↦ ?_
    simp_rw [Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]

/-- Lemma 4.1 (one-sided improper integral form): for `s = ±1` and `0 < q < p`,
`∫ x in 0..R, exp(s i x^p) x^{q-1}` converges to `generalizedFresnel s p q` as `R → ∞`. -/
theorem tendsto_integral_zero_atTop_exp_rpow_mul_rpow {s p q : ℝ} (hs : s = 1 ∨ s = -1)
    (hq : 0 < q) (hqp : q < p) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R,
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ))
      atTop (𝓝 (generalizedFresnel s p q)) := by
  let f : ℝ → ℂ := fun x ↦
    Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h1 : ∀ᶠ uv : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop,
      dist (∫ x in uv.1..uv.2, f x) (generalizedFresnel s p q) < δ / 2 :=
    Metric.tendsto_nhds.1 (tendsto_integral_exp_rpow_mul_rpow hs hq hqp) (δ / 2) (half_pos hδ)
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖∫ x in (0 : ℝ)..ε, f x‖ < δ / 2 := by
    simpa [dist_zero_right] using
      Metric.tendsto_nhds.1 (tendsto_integral_zero_exp_rpow_mul_rpow (s := s) (p := p) hq)
        (δ / 2) (half_pos hδ)
  obtain ⟨pa, hpa, pb, hpb, hprod⟩ := eventually_prod_iff.1 h1
  obtain ⟨ε, hεa, hε2⟩ := (hpa.and h2).exists
  filter_upwards [hpb] with R hR
  have hsplit : ∫ x in (0 : ℝ)..R, f x = (∫ x in (0 : ℝ)..ε, f x) + ∫ x in ε..R, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_rpow_mul_rpow hq)
      (intervalIntegrable_exp_rpow_mul_rpow hq)).symm
  rw [hsplit, dist_eq_norm, add_sub_assoc]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hε2
    (by simpa [dist_eq_norm] using hprod hεa hR)).trans_eq (add_halves δ))

/-! ### `[1, ∞)` integration-by-parts limit for `0 < q < p` -/

/-- Absolute integrability of `exp(s i x^p) x^{q - p - 1}` on `(1, ∞)` for `q < p`. -/
theorem integrableOn_exp_rpow_mul_rpow_sub_Ioi_one {s p q : ℝ} (hqp : q < p) :
    IntegrableOn (fun x : ℝ ↦
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - p - 1) : ℝ) : ℂ))
      (Ioi 1) := by
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (q - p - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hrpow.norm.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.cexp (ContinuousOn.mul continuousOn_const ?_)
      exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (zero_lt_one.trans hx).ne')
    · exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (zero_lt_one.trans hx).ne')
  · filter_upwards with x
    rw [norm_mul, norm_exp_rpow, one_mul, Complex.norm_real]

/-- Integration-by-parts limit on `[1, ∞)` for `exp(s i x^p) x^{q-1}` when `0 < q < p` and
`s = ±1`, used to bridge `[1, ∞)` oscillatory and improper integrals in Theorem 4.2 (i). -/
theorem tendsto_integral_one_exp_rpow_mul_rpow_eq_ibp {s p q : ℝ} (hs : s = 1 ∨ s = -1)
    (hq : 0 < q) (hqp : q < p) :
    Tendsto (fun R : ℝ ↦ ∫ x in (1 : ℝ)..R,
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ))
      atTop (𝓝 (((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
        (-Complex.exp ((s : ℂ) * Complex.I) -
          ((q - p : ℝ) : ℂ) * ∫ x in Ioi (1 : ℝ),
            Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
              ((x ^ (q - p - 1) : ℝ) : ℂ)))) := by
  have hp : 0 < p := hq.trans hqp
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hden0 : (s : ℂ) * Complex.I * (p : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hp.ne')
  have h_bd : Tendsto (fun R : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((R ^ p : ℝ) : ℂ)) * ((R ^ (q - p) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Tendsto (fun R : ℝ ↦ R ^ (-(p - q))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hqp)
    refine hnorm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [norm_mul, norm_exp_rpow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _), neg_sub]
  have h_int : Tendsto (fun R : ℝ ↦ ∫ x in (1 : ℝ)..R,
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - p - 1) : ℝ) : ℂ))
      atTop (𝓝 (∫ x in Ioi (1 : ℝ),
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
          ((x ^ (q - p - 1) : ℝ) : ℂ))) :=
    intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_exp_rpow_mul_rpow_sub_Ioi_one hqp)
      tendsto_id
  have hlim : Tendsto (fun R : ℝ ↦ ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
      (Complex.exp ((s : ℂ) * Complex.I * ((R ^ p : ℝ) : ℂ)) * ((R ^ (q - p) : ℝ) : ℂ) -
        Complex.exp ((s : ℂ) * Complex.I) -
        ((q - p : ℝ) : ℂ) * ∫ x in (1 : ℝ)..R,
          Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
            ((x ^ (q - p - 1) : ℝ) : ℂ)))
      atTop (𝓝 (((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
        (-Complex.exp ((s : ℂ) * Complex.I) -
          ((q - p : ℝ) : ℂ) * ∫ x in Ioi (1 : ℝ),
            Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
              ((x ^ (q - p - 1) : ℝ) : ℂ)))) := by
    have h0 := (((h_bd.sub_const (Complex.exp ((s : ℂ) * Complex.I))).sub
      (h_int.const_mul ((q - p : ℝ) : ℂ))).const_mul ((s : ℂ) * Complex.I * (p : ℂ))⁻¹)
    simpa only [zero_sub] using h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  let u : ℝ → ℂ := fun x ↦ ((x ^ (q - p) : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun x ↦ ((q - p : ℝ) : ℂ) * ((x ^ (q - p - 1) : ℝ) : ℂ)
  let v : ℝ → ℂ := fun x ↦ ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
    Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ))
  let v' : ℝ → ℂ := fun x ↦ Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
    ((x ^ (p - 1) : ℝ) : ℂ)
  have hu : ∀ x ∈ uIcc (1 : ℝ) R, HasDerivAt u (u' x) x := fun x hx ↦ by
    rw [uIcc_of_le hR] at hx
    have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx.1).ne'
    simpa [u, u'] using (Real.hasDerivAt_rpow_const (p := q - p) (Or.inl hx0)).ofReal_comp
  have hv : ∀ x ∈ uIcc (1 : ℝ) R, HasDerivAt v (v' x) x := fun x hx ↦ by
    rw [uIcc_of_le hR] at hx
    have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx.1).ne'
    have h1 := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx0)).ofReal_comp.const_mul
      ((s : ℂ) * Complex.I)).cexp.const_mul ((s : ℂ) * Complex.I * (p : ℂ))⁻¹
    refine h1.congr_deriv ?_
    simp only [v', Complex.ofReal_mul]
    rw [show ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
        (Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
          ((s : ℂ) * Complex.I * ((p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ)))) =
        (((s : ℂ) * Complex.I * (p : ℂ))⁻¹ * ((s : ℂ) * Complex.I * (p : ℂ))) *
          (Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
            ((x ^ (p - 1) : ℝ) : ℂ)) by ring,
      inv_mul_cancel₀ hden0, one_mul]
  have hu' : IntervalIntegrable u' volume 1 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR]
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne'))
  have hv' : IntervalIntegrable v' volume 1 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR]
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.cexp (ContinuousOn.mul continuousOn_const ?_)
      exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne')
    · exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne')
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : ∫ x in (1 : ℝ)..R, u x * v' x = ∫ x in (1 : ℝ)..R,
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hR] at hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx.1
    simp only [u, v']
    rw [mul_left_comm, ← Complex.ofReal_mul, ← Real.rpow_add hxpos,
      show q - p + (p - 1) = q - 1 by ring]
  rw [hlhs] at hibp
  rw [hibp]
  have h1 : (1 : ℝ) ^ (q - p) = 1 := Real.one_rpow _
  have h2 : (1 : ℝ) ^ p = 1 := Real.one_rpow _
  simp only [u, v, u', h1, h2, Complex.ofReal_one, mul_one]
  rw [show ∫ x in (1 : ℝ)..R, ((q - p : ℝ) : ℂ) * ((x ^ (q - p - 1) : ℝ) : ℂ) *
      (((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ))) =
      (((s : ℂ) * Complex.I * (p : ℂ))⁻¹ * ((q - p : ℝ) : ℂ)) * ∫ x in (1 : ℝ)..R,
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
          ((x ^ (q - p - 1) : ℝ) : ℂ) by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring]
  ring

end

end Papers.arxiv_2005_12754
