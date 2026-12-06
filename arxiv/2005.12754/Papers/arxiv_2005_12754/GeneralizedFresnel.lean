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

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2005_12754.AdjointIBP
public import Papers.arxiv_2005_12754.FresnelImproperIntegral
public import Papers.arxiv_2005_12754.OscillatoryExistence
public import Papers.arxiv_2005_12754.SymbolClass

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Generalized Fresnel Integrals and Extension of the Euler Beta Function

This module formalizes the half-line oscillatory integral evaluation of the generalized Fresnel
integrals `generalizedFresnel`, their meromorphic continuation and exact pole orders in both
complex variables `q` and `p`, and the six-parameter generalized Beta function `generalizedBeta`
extending the Euler Beta function, from Section 4 of Nagano and Miyazaki (`arXiv:2005.12754`),
proved in Lean with standard Lean axioms.

## Main declarations

- Oscillatory integral evaluation (Theorem 4.2 (i)):
  `tildeI_const_one_eq_generalizedFresnel`, `hasOscillatoryIntegralOn_rpow_eq_generalizedFresnel`,
  `thm_th01_part1`, `tildeI_const_one_lam_eq`.
- Meromorphic continuation and pole orders in `q` and `p` (Theorem 4.2 (ii)):
  `meromorphic_generalizedFresnel_right`, `meromorphicOrderAt_generalizedFresnel_right`,
  `meromorphicOrderAt_generalizedFresnel_right_eq_neg_one_iff`,
  `analyticAt_generalizedFresnel_right`, `generalizedFresnel_ne_zero`, `thm_th01_part2_q`,
  `meromorphicOn_generalizedFresnel_left`, `meromorphicOrderAt_generalizedFresnel_left`,
  `meromorphicOrderAt_generalizedFresnel_left_eq_neg_one_iff`,
  `analyticAt_generalizedFresnel_left`, `thm_th01_part2_p`.
- Generalized Beta function (`generalizedBeta`):
  `generalizedBeta_def`, `generalizedBeta_eq_Gamma_mul_div`,
  `generalizedBeta_one_eq_Gamma_mul_div`, `generalizedBeta_one_eq_betaIntegral`,
  `generalizedBeta_one_ofReal_eq_beta`.

## Source correspondence

- Theorem 4.2 (i): `tildeI_const_one_eq_generalizedFresnel`,
  `hasOscillatoryIntegralOn_rpow_eq_generalizedFresnel`, `thm_th01_part1`,
  `tildeI_const_one_lam_eq`.
- Theorem 4.2 (ii): `thm_th01_part2_q`, `thm_th01_part2_p`,
  `meromorphicOrderAt_generalizedFresnel_right`, `meromorphicOrderAt_generalizedFresnel_left`.
- Proposition 4.3: `generalizedBeta`, `generalizedBeta_eq_Gamma_mul_div`,
  `generalizedBeta_one_eq_Gamma_mul_div`, `generalizedBeta_one_eq_betaIntegral`,
  `generalizedBeta_one_ofReal_eq_beta`.

## Formalization notes

- Theorem 4.2 (ii) and Proposition 4.3: in the source's convention
  $\mathbb{N} = \{1, 2, \dots\}$, the $q$-pole family $q = -p j$ ($j \in \mathbb{N}$) omits the
  $j = 0$ pole of $\Gamma(q / p)$ at $q = 0$, the $p$-meromorphy statement omits the hypothesis
  $q \neq 0$ when asserting simple poles at $p = -q / j$, and the Beta proposition's domain
  condition $q_j \in \mathbb{C} \setminus (-p_j \mathbb{N})$ omits $0$. Here Lean's zero-inclusive
  `ℕ` includes `j = 0` in `∃ j : ℕ, q = -p * (j : ℂ)` and `∀ j : ℕ, q₃ ≠ -p₃ * (j : ℂ)`, while
  `thm_th01_part2_p` assumes `hq : q ≠ 0` and indexes the `p`-poles by `j : ℕ` with `j ≠ 0`.
-/

public section

namespace Papers.arxiv_2005_12754

open Filter MeasureTheory Real Set Topology
open scoped ContDiff SchwartzMap

noncomputable section

/-! ### Oscillatory integral evaluation of generalized Fresnel integrals -/

private lemma exp_sign_pi_div_two {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2)) = (s : ℂ) * Complex.I := by
  rcases hs with rfl | rfl
  · rw [Complex.ofReal_one, one_mul, mul_comm, Complex.exp_pi_div_two_mul_I]
  · rw [Complex.ofReal_neg, Complex.ofReal_one,
      show (-1 : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) = -(((Real.pi : ℂ) / 2) * Complex.I) by
        ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    ring

private lemma hasDerivAt_exp_phase_inv {s p x : ℝ} (hs : s = 1 ∨ s = -1) (hp : 0 < p)
    (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦ ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
        Complex.exp ((s : ℂ) * Complex.I * ((t ^ p : ℝ) : ℂ)))
      (Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (p - 1) : ℝ) : ℂ)) x := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hden0 : (s : ℂ) * Complex.I * (p : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hp.ne')
  have h1 := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).ofReal_comp.const_mul
    ((s : ℂ) * Complex.I)).cexp.const_mul ((s : ℂ) * Complex.I * (p : ℂ))⁻¹
  refine h1.congr_deriv ?_
  rw [Complex.ofReal_mul,
    show ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
        (Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
          ((s : ℂ) * Complex.I * ((p : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ)))) =
      (((s : ℂ) * Complex.I * (p : ℂ))⁻¹ * ((s : ℂ) * Complex.I * (p : ℂ))) *
        (Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
          ((x ^ (p - 1) : ℝ) : ℂ)) by ring,
    inv_mul_cancel₀ hden0, one_mul]

private lemma norm_exp_sign_rpow (s p x : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)).re = 0 by
    simp [Complex.mul_re], Real.exp_zero]

private lemma nhdsWithin_Ioo_neBot : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
  rw [← Set.Ioi_inter_Iio, nhdsWithin_inter_of_mem']
  · infer_instance
  · exact nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (zero_lt_one : (0 : ℝ) < 1))

private lemma integrableOn_ofReal_rpow_Ioi_one (α : ℝ) (hα : α < -1) :
    IntegrableOn (fun x : ℝ ↦ ((x ^ α : ℝ) : ℂ)) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := α) (c := 1) hα zero_lt_one).norm.mono'
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const fun _ hx ↦
      Or.inl (zero_lt_one.trans hx).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards with x; rw [Complex.norm_real]

private lemma tendsto_Ioi_one_deriv_cutoff {s p q : ℝ} (hqp : q < p) (χ : 𝓢(ℝ, ℂ)) :
    (∀ ε ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        ((x ^ (q - p) : ℝ) : ℂ) * deriv (fun y ↦ χ (ε * y)) x) (Ioi 1)) ∧
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioi (1 : ℝ),
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        ((x ^ (q - p) : ℝ) : ℂ) * deriv (fun y ↦ χ (ε * y)) x)
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
  obtain ⟨C₁, hC₁, hbd⟩ := schwartz_dilated_iteratedDeriv_bound χ 1
  have hdom : IntegrableOn (fun x : ℝ ↦ C₁ * x ^ (q - p - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := q - p - 1) (c := 1) (by linarith) zero_lt_one).const_mul C₁
  have hcont_deriv (ε : ℝ) : Continuous (fun x : ℝ ↦ deriv (fun y ↦ (χ : ℝ → ℂ) (ε * y)) x) :=
    (((χ.smooth ⊤).comp (contDiff_const.mul contDiff_id)).continuous_deriv (by simp))
  have haes (ε : ℝ) : AEStronglyMeasurable (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        ((x ^ (q - p) : ℝ) : ℂ) * deriv (fun y ↦ χ (ε * y)) x)
      (volume.restrict (Ioi 1)) :=
    (((ContinuousOn.cexp (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (zero_lt_one.trans hx).ne')))).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (zero_lt_one.trans hx).ne'))).mul
      (hcont_deriv ε).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hbd_ae (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) : ∀ᵐ x ∂(volume.restrict (Ioi 1)),
      ‖Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        ((x ^ (q - p) : ℝ) : ℂ) * deriv (fun y ↦ χ (ε * y)) x‖ ≤
        C₁ * x ^ (q - p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, norm_mul, norm_exp_sign_rpow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have h1 := hbd ε hε x
    rw [iteratedDeriv_one, Nat.cast_one] at h1
    have hjp : jpBracket1D x ^ (-1 : ℝ) ≤ x ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hx0 ((le_abs_self x).trans (abs_le_jpBracket1D x)) (by norm_num)
    have hd : ‖deriv (fun y ↦ (χ : ℝ → ℂ) (ε * y)) x‖ ≤ C₁ * x ^ (-1 : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left hjp hC₁.le)
    calc x ^ (q - p) * ‖deriv (fun y ↦ (χ : ℝ → ℂ) (ε * y)) x‖
        ≤ x ^ (q - p) * (C₁ * x ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos hx0 _).le
      _ = C₁ * (x ^ (q - p) * x ^ (-1 : ℝ)) := by ring
      _ = C₁ * x ^ (q - p - 1) := by
          rw [← Real.rpow_add hx0, show q - p + (-1 : ℝ) = q - p - 1 by ring]
  refine ⟨fun ε hε ↦ hdom.mono' (haes ε) (hbd_ae ε hε), ?_⟩
  have hpt : ∀ᵐ x ∂(volume.restrict (Ioi 1)),
      Tendsto (fun ε : ℝ ↦
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
          ((x ^ (q - p) : ℝ) : ℂ) * deriv (fun y ↦ χ (ε * y)) x)
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    filter_upwards with x
    have hd0 : Tendsto (fun ε : ℝ ↦ deriv (fun y ↦ (χ : ℝ → ℂ) (ε * y)) x)
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
      have heq (ε : ℝ) : deriv (fun y ↦ (χ : ℝ → ℂ) (ε * y)) x =
          iteratedDeriv 1 (fun y ↦ (χ : ℝ → ℂ) (ε * y)) x := by rw [iteratedDeriv_one]
      simp_rw [heq]
      have hu := Metric.tendstoUniformly_iff.mp
        (tendstoUniformly_iteratedFDeriv_comp_smul χ one_ne_zero)
      rw [Metric.tendsto_nhds]; intro δ hδ
      filter_upwards [hu δ hδ] with ε hε
      rw [dist_zero_right, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      simpa [Pi.zero_apply, dist_zero_left, smul_eq_mul] using hε x
    simpa using tendsto_const_nhds.mul hd0
  simpa using tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ C₁ * x ^ (q - p - 1))
    (eventually_of_mem self_mem_nhdsWithin fun ε _ ↦ haes ε)
    (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hbd_ae ε hε) hdom hpt

private lemma ibp_Ioi_one_cutoff {s p q ε : ℝ} (hs : s = 1 ∨ s = -1) (hq : 0 < q)
    (hqp : q < p) (χ : 𝓢(ℝ, ℂ)) (hχ : χ 0 = 1) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫ x in Ioi (1 : ℝ),
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
          ((x ^ (q - 1) : ℝ) : ℂ) * χ (ε * x) =
      ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
        (-Complex.exp ((s : ℂ) * Complex.I) * χ ε -
          ((q - p : ℝ) : ℂ) * (∫ x in Ioi (1 : ℝ),
            Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
              ((x ^ (q - p - 1) : ℝ) : ℂ) * χ (ε * x)) -
          ∫ x in Ioi (1 : ℝ),
            Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
              ((x ^ (q - p) : ℝ) : ℂ) * deriv (fun y ↦ χ (ε * y)) x) := by
  have hp : 0 < p := hq.trans hqp
  let u : ℝ → ℂ := fun x ↦ ((x ^ (q - p) : ℝ) : ℂ) * χ (ε * x)
  let u' : ℝ → ℂ := fun x ↦
    ((q - p : ℝ) : ℂ) * ((x ^ (q - p - 1) : ℝ) : ℂ) * χ (ε * x) +
      ((x ^ (q - p) : ℝ) : ℂ) * deriv (fun y ↦ (χ : ℝ → ℂ) (ε * y)) x
  let v : ℝ → ℂ := fun x ↦
    ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ))
  let v' : ℝ → ℂ := fun x ↦
    Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (p - 1) : ℝ) : ℂ)
  have hχ_diff : Differentiable ℝ (fun y : ℝ ↦ (χ : ℝ → ℂ) (ε * y)) :=
    ((χ.smooth ⊤).comp (contDiff_const.mul contDiff_id)).differentiable (by simp)
  have hu : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt u (u' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((t ^ (q - p) : ℝ) : ℂ))
        (((q - p : ℝ) : ℂ) * ((x ^ (q - p - 1) : ℝ) : ℂ)) x := by
      simpa using (Real.hasDerivAt_rpow_const (p := q - p)
        (Or.inl (zero_lt_one.trans hx).ne')).ofReal_comp
    exact (h1.mul (hχ_diff x).hasDerivAt).congr_deriv rfl
  have hv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt v (v' x) x :=
    fun x hx ↦ hasDerivAt_exp_phase_inv hs hp (zero_lt_one.trans hx)
  have huv'_eq : ∀ x ∈ Ioi (1 : ℝ), u x * v' x =
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        ((x ^ (q - 1) : ℝ) : ℂ) * χ (ε * x) := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    simp only [u, v']
    rw [show ((x ^ (q - p) : ℝ) : ℂ) * χ (ε * x) *
        (Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (p - 1) : ℝ) : ℂ)) =
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        (((x ^ (q - p) : ℝ) : ℂ) * ((x ^ (p - 1) : ℝ) : ℂ)) * χ (ε * x) by ring,
      ← Complex.ofReal_mul, ← Real.rpow_add hx0, show q - p + (p - 1) = q - 1 by ring]
  have huv' : IntegrableOn (u * v') (Ioi 1) := by
    have hosc := (hasOscillatoryIntegralOn_tildeI (τ := 0) (δ := -1) hs zero_lt_one hp hq le_rfl
      (by linarith) inClassA_one).integrable_cutoff χ hχ ε hε
    refine (hosc.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    dsimp only [Pi.mul_apply]; rw [huv'_eq x hx, smul_eq_mul]; congr 2
    · congr 1; push_cast; ring
    · ring
  have hint_g0 : IntegrableOn (fun x : ℝ ↦
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        ((x ^ (q - p - 1) : ℝ) : ℂ) * χ (ε * x)) (Ioi 1) := by
    have hosc := (hasOscillatoryIntegralOn_of_integrableOn (s := Ioi (1 : ℝ))
      (continuous_id.rpow_const fun _ ↦ Or.inr hp.le)
      (integrableOn_ofReal_rpow_Ioi_one (q - p - 1) (by linarith)) s).integrable_cutoff χ hχ ε hε
    refine hosc.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [id_eq]; rw [smul_eq_mul]; congr 2; congr 1; ring
  have hint_g1 := (tendsto_Ioi_one_deriv_cutoff (s := s) (p := p) hqp χ).1 ε hε
  have hu'v_eq (x : ℝ) : u' x * v x =
      ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
        (((q - p : ℝ) : ℂ) * (Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
            ((x ^ (q - p - 1) : ℝ) : ℂ) * χ (ε * x)) +
          Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
            ((x ^ (q - p) : ℝ) : ℂ) * deriv (fun y ↦ χ (ε * y)) x) := by
    simp only [u', v]; ring
  have hu'v : IntegrableOn (u' * v) (Ioi 1) :=
    (((hint_g0.const_mul ((q - p : ℝ) : ℂ)).add hint_g1).const_mul _).congr
      (Filter.Eventually.of_forall fun x ↦ (hu'v_eq x).symm)
  have h_one : Tendsto (u * v) (𝓝[>] 1)
      (𝓝 (((s : ℂ) * Complex.I * (p : ℂ))⁻¹ * Complex.exp ((s : ℂ) * Complex.I) * χ ε)) := by
    have hcu : ContinuousAt u 1 :=
      ((Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const 1 (q - p) (Or.inl one_ne_zero))).mul
        (χ.continuous.comp (continuous_const.mul continuous_id)).continuousAt)
    have hcv : ContinuousAt v 1 :=
      continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)))))
    have hval : (u * v) 1 =
        ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ * Complex.exp ((s : ℂ) * Complex.I) * χ ε := by
      simp only [Pi.mul_apply, u, v, Real.one_rpow, Complex.ofReal_one, one_mul, mul_one]; ring
    exact (hval ▸ (hcu.mul hcv).tendsto).mono_left nhdsWithin_le_nhds
  have h_top : Tendsto (u * v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M : ℝ := ‖((s : ℂ) * Complex.I * (p : ℂ))⁻¹‖ * SchwartzMap.seminorm ℝ 0 0 χ
    have hlim : Tendsto (fun x : ℝ ↦ M * x ^ (-(p - q))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hqp)).const_mul M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    simp only [Pi.mul_apply, u, v, norm_mul, norm_exp_sign_rpow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc x ^ (q - p) * ‖χ (ε * x)‖ * ‖((s : ℂ) * Complex.I * (p : ℂ))⁻¹‖
        ≤ x ^ (q - p) * SchwartzMap.seminorm ℝ 0 0 χ * ‖((s : ℂ) * Complex.I * (p : ℂ))⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ χ (ε * x))
              (Real.rpow_pos_of_pos hx0 _).le) (norm_nonneg _)
      _ = M * x ^ (-(p - q)) := by simp only [M, neg_sub]; ring
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_one h_top
  rw [setIntegral_congr_fun measurableSet_Ioi huv'_eq] at hibp
  rw [hibp, setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hu'v_eq x, integral_const_mul,
    integral_add (hint_g0.const_mul _) hint_g1, integral_const_mul]
  ring

private lemma tildeI_const_one_eq_of_lt {s p q : ℝ} (hs : s = 1 ∨ s = -1) (hq : 0 < q)
    (hqp : q < p) :
    tildeI s p q (fun _ ↦ (1 : ℂ)) 1 = generalizedFresnel s (p : ℂ) (q : ℂ) := by
  have hp : 0 < p := hq.trans hqp
  obtain ⟨χ, hχ⟩ := exists_cutoff_schwartz ℝ
  have hosc := hasOscillatoryIntegralOn_tildeI (τ := 0) (δ := -1) hs zero_lt_one hp hq le_rfl
    (by linarith) inClassA_one
  have hLHS := hosc.tendsto_cutoff χ hχ
  have hphi_cont : Continuous (fun x : ℝ ↦ x ^ p) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hp.le
  have ha_Ioc : IntegrableOn (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ)) (Ioc 0 1) := by
    have hr : IntegrableOn (fun x : ℝ ↦ x ^ (q - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := q - 1) (by linarith))
    refine hr.norm.mono' ?_ ?_
    · exact (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ (hx : _ ∈ Ioc (0 : ℝ) 1) ↦
          Or.inl hx.1.ne')).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards with x; rw [Complex.norm_real]
  have h_Ioc_lim : Tendsto (fun ε : ℝ ↦ ∫ x in Ioc (0 : ℝ) 1,
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        ((x ^ (q - 1) : ℝ) : ℂ) * χ (ε * x))
      (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (∫ x in (0 : ℝ)..1,
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ))) := by
    have ht := (hasOscillatoryIntegralOn_of_integrableOn (s := Ioc (0 : ℝ) 1) hphi_cont ha_Ioc
      s).tendsto_cutoff χ hχ
    rw [← intervalIntegral.integral_of_le zero_le_one] at ht
    have hgoal : ∫ x in (0 : ℝ)..1,
        Complex.exp (Complex.I * ((s : ℂ) * ((x ^ p : ℝ) : ℂ))) * ((x ^ (q - 1) : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..1,
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun x _ ↦ by congr 2; ring
    rw [hgoal] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
      rw [smul_eq_mul]; congr 2; congr 1; ring
  have h_g0_lim : Tendsto (fun ε : ℝ ↦ ∫ x in Ioi (1 : ℝ),
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        ((x ^ (q - p - 1) : ℝ) : ℂ) * χ (ε * x))
      (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (∫ x in Ioi (1 : ℝ),
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
          ((x ^ (q - p - 1) : ℝ) : ℂ))) := by
    have ht := (hasOscillatoryIntegralOn_of_integrableOn (s := Ioi (1 : ℝ)) hphi_cont
      (integrableOn_ofReal_rpow_Ioi_one (q - p - 1) (by linarith)) s).tendsto_cutoff χ hχ
    have hgoal : ∫ x in Ioi (1 : ℝ),
        Complex.exp (Complex.I * ((s : ℂ) * ((x ^ p : ℝ) : ℂ))) * ((x ^ (q - p - 1) : ℝ) : ℂ) =
      ∫ x in Ioi (1 : ℝ),
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - p - 1) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by congr 2; ring
    rw [hgoal] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [smul_eq_mul]; congr 2; congr 1; ring
  have h_g1_lim := (tendsto_Ioi_one_deriv_cutoff (s := s) (p := p) hqp χ).2
  have hχ_lim : Tendsto (fun ε : ℝ ↦ (χ : ℝ → ℂ) ε) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 1) :=
    hχ ▸ (χ.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  let L_ibp : ℂ := ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
    (-Complex.exp ((s : ℂ) * Complex.I) -
      ((q - p : ℝ) : ℂ) * ∫ x in Ioi (1 : ℝ),
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - p - 1) : ℝ) : ℂ))
  have h_Ioi1_lim : Tendsto (fun ε : ℝ ↦ ∫ x in Ioi (1 : ℝ),
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
        ((x ^ (q - 1) : ℝ) : ℂ) * χ (ε * x)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 L_ibp) := by
    have hcomb := (((hχ_lim.const_mul (-Complex.exp ((s : ℂ) * Complex.I))).sub
      (h_g0_lim.const_mul ((q - p : ℝ) : ℂ))).sub h_g1_lim).const_mul
      (((s : ℂ) * Complex.I * (p : ℂ))⁻¹)
    rw [mul_one, sub_zero] at hcomb
    exact hcomb.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
      (ibp_Ioi_one_cutoff hs hq hqp χ hχ hε).symm)
  have h_sum_lim : Tendsto (fun ε : ℝ ↦ ∫ x in Ioi (0 : ℝ),
      Complex.exp (Complex.I * (((s * 1 : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (q - 1) : ℝ) : ℂ) * (1 : ℂ)) * χ (ε • x)) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 ((∫ x in (0 : ℝ)..1,
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ)) +
          L_ibp)) := by
    refine (h_Ioc_lim.add h_Ioi1_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint_all : IntegrableOn (fun x : ℝ ↦
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
          ((x ^ (q - 1) : ℝ) : ℂ) * χ (ε * x)) (Ioi 0) := by
      refine (hosc.integrable_cutoff χ hχ ε hε).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only; rw [smul_eq_mul]; congr 2
      · congr 1; push_cast; ring
      · ring
    have hsplit : (∫ x in Ioc (0 : ℝ) 1,
          Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
            ((x ^ (q - 1) : ℝ) : ℂ) * χ (ε * x)) +
        (∫ x in Ioi (1 : ℝ),
          Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
            ((x ^ (q - 1) : ℝ) : ℂ) * χ (ε * x)) =
        ∫ x in Ioi (0 : ℝ),
          Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) *
            ((x ^ (q - 1) : ℝ) : ℂ) * χ (ε * x) := by
      rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
      exact (setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self)
        (hint_all.mono_set (Ioi_subset_Ioi zero_le_one))).symm
    rw [hsplit]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [smul_eq_mul, mul_one]; congr 2; congr 1; ring
  have h_eq1 : tildeI s p q (fun _ ↦ (1 : ℂ)) 1 =
      (∫ x in (0 : ℝ)..1,
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ)) +
        L_ibp :=
    @tendsto_nhds_unique _ _ _ _ _ _ _ _ nhdsWithin_Ioo_neBot hLHS h_sum_lim
  have hR_all := tendsto_integral_zero_atTop_exp_rpow_mul_rpow hs hq hqp
  have hR_split : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R,
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ))
      atTop
      (𝓝 ((∫ x in (0 : ℝ)..1,
        Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (q - 1) : ℝ) : ℂ)) +
          L_ibp)) := by
    refine ((tendsto_integral_one_exp_rpow_mul_rpow_eq_ibp hs hq hqp).const_add _).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R _
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_rpow_mul_rpow hq) (intervalIntegrable_exp_rpow_mul_rpow hq)
  exact h_eq1.trans (tendsto_nhds_unique hR_split hR_all)

private lemma tildeI_const_one_eq_self {s p : ℝ} (hs : s = 1 ∨ s = -1) (hp : 0 < p) :
    tildeI s p p (fun _ ↦ (1 : ℂ)) 1 = generalizedFresnel s (p : ℂ) (p : ℂ) := by
  obtain ⟨χ, hχ⟩ := exists_cutoff_schwartz ℝ
  have hosc := hasOscillatoryIntegralOn_tildeI (τ := 0) (δ := -1) hs zero_lt_one hp hp le_rfl
    (by linarith) inClassA_one
  have hLHS := hosc.tendsto_cutoff χ hχ
  obtain ⟨hint_d, hlim_d⟩ := thm_Lax02_part3 (q := 1) (τ := 0) (δ := -1) hs zero_lt_one hp
    zero_lt_one le_rfl (by linarith) inClassA_one one_ne_zero χ hχ
  have hibp_ε (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      ∫ x in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (((s * 1 : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (p - 1) : ℝ) : ℂ) * (1 : ℂ)) * χ (ε • x) =
      -((s : ℂ) * Complex.I * (p : ℂ))⁻¹ -
        ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ * ∫ x in Ioi (0 : ℝ),
          Complex.exp ((s : ℂ) * Complex.I * ((1 : ℂ) * ((x ^ p : ℝ) : ℂ))) *
            (((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
              ((1 : ℂ) * iteratedDeriv 1 (fun y ↦ χ (ε * y)) x)) := by
    let u : ℝ → ℂ := fun x ↦ χ (ε * x)
    let u' : ℝ → ℂ := fun x ↦ deriv (fun y ↦ (χ : ℝ → ℂ) (ε * y)) x
    let v : ℝ → ℂ := fun x ↦
      ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ))
    let v' : ℝ → ℂ := fun x ↦
      Complex.exp ((s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ)) * ((x ^ (p - 1) : ℝ) : ℂ)
    have hχ_diff : Differentiable ℝ (fun y : ℝ ↦ (χ : ℝ → ℂ) (ε * y)) :=
      ((χ.smooth ⊤).comp (contDiff_const.mul contDiff_id)).differentiable (by simp)
    have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x _ ↦ (hχ_diff x).hasDerivAt
    have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x :=
      fun x hx ↦ hasDerivAt_exp_phase_inv hs hp hx
    have huv' : IntegrableOn (u * v') (Ioi 0) := by
      refine (hosc.integrable_cutoff χ hχ ε hε).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.mul_apply, u, v']
      rw [smul_eq_mul, show Complex.I * (((s * 1 : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ)) =
          (s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ) by push_cast; ring]
      ring
    have hu'v_eq (x : ℝ) : u' x * v x =
        ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ *
          (Complex.exp ((s : ℂ) * Complex.I * ((1 : ℂ) * ((x ^ p : ℝ) : ℂ))) *
            (((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
              ((1 : ℂ) * iteratedDeriv 1 (fun y ↦ χ (ε * y)) x))) := by
      simp only [u', v, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, iteratedDeriv_one]
      ring
    have hu'v : IntegrableOn (u' * v) (Ioi 0) :=
      ((hint_d ε hε).const_mul _).congr (Filter.Eventually.of_forall fun x ↦ (hu'v_eq x).symm)
    have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 (((s : ℂ) * Complex.I * (p : ℂ))⁻¹)) := by
      have hcont : Continuous (u * v) :=
        (χ.continuous.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr hp.le)))))
      have hval : (u * v) 0 = ((s : ℂ) * Complex.I * (p : ℂ))⁻¹ := by
        simp [Pi.mul_apply, u, v, Real.zero_rpow hp.ne', hχ]
      exact (hval ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h_top : Tendsto (u * v) atTop (𝓝 0) := by
      obtain ⟨C₀, hC₀, hbd0⟩ := schwartz_dilated_iteratedDeriv_rpow_bound χ 0 1
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let K : ℝ := ‖((s : ℂ) * Complex.I * (p : ℂ))⁻¹‖ * (C₀ * ε ^ (-(1 : ℝ)))
      have hlim : Tendsto (fun x : ℝ ↦ K * x ^ (-1 : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul K
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Pi.mul_apply, u, v, norm_mul, norm_exp_sign_rpow, mul_one]
      have h1 := hbd0 ε hε x
      rw [iteratedDeriv_zero, Nat.cast_one] at h1
      have hjp : jpBracket1D x ^ (-1 : ℝ) ≤ x ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hx ((le_abs_self x).trans (abs_le_jpBracket1D x))
          (by norm_num)
      have hux : ‖χ (ε * x)‖ ≤ (C₀ * ε ^ (-1 : ℝ)) * x ^ (-1 : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_left hjp
          (mul_nonneg hC₀.le (Real.rpow_pos_of_pos hε.1 _).le))
      calc ‖χ (ε * x)‖ * ‖((s : ℂ) * Complex.I * (p : ℂ))⁻¹‖
          ≤ ((C₀ * ε ^ (-1 : ℝ)) * x ^ (-1 : ℝ)) * ‖((s : ℂ) * Complex.I * (p : ℂ))⁻¹‖ :=
            mul_le_mul_of_nonneg_right hux (norm_nonneg _)
        _ = K * x ^ (-1 : ℝ) := by simp only [K]; ring
    have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_top
    have hlhs : ∫ x in Ioi (0 : ℝ), u x * v' x = ∫ x in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (((s * 1 : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ))) *
          (((x ^ (p - 1) : ℝ) : ℂ) * (1 : ℂ)) * χ (ε • x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [u, v', smul_eq_mul]
      rw [show Complex.I * (((s * 1 : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ)) =
          (s : ℂ) * Complex.I * ((x ^ p : ℝ) : ℂ) by push_cast; ring]
      ring
    rw [← hlhs, hibp, zero_sub, setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hu'v_eq x,
      integral_const_mul]
  have hRHS : Tendsto (fun ε : ℝ ↦ ∫ x in Ioi (0 : ℝ),
      Complex.exp (Complex.I * (((s * 1 : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ))) *
        (((x ^ (p - 1) : ℝ) : ℂ) * (1 : ℂ)) * χ (ε • x))
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (-((s : ℂ) * Complex.I * (p : ℂ))⁻¹)) := by
    have h0 := (tendsto_const_nhds (x := -((s : ℂ) * Complex.I * (p : ℂ))⁻¹)).sub
      (hlim_d.const_mul (((s : ℂ) * Complex.I * (p : ℂ))⁻¹))
    rw [mul_zero, sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hibp_ε ε hε).symm
  have hval := @tendsto_nhds_unique _ _ _ _ _ _ _ _ nhdsWithin_Ioo_neBot hLHS hRHS
  rw [hval, generalizedFresnel_def]
  have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [div_self hpc, mul_one, Complex.Gamma_one, mul_one, exp_sign_pi_div_two hs]
  rcases hs with rfl | rfl <;> field_simp [hpc, Complex.I_ne_zero] <;> simp [Complex.I_sq]

private lemma adjCoeff_mul_generalizedFresnel_sub {s p q : ℝ} (hs : s = 1 ∨ s = -1) (hp : 0 < p) :
    ∀ l : ℕ, 0 < q - p * (l : ℝ) →
      ((s : ℂ) * Complex.I / (p : ℂ)) ^ l * (adjCoeff p q l 0 : ℂ) *
          generalizedFresnel s (p : ℂ) ((q - p * (l : ℝ) : ℝ) : ℂ) =
        generalizedFresnel s (p : ℂ) (q : ℂ)
  | 0, _ => by simp
  | l + 1, hq_sub => by
    have hq_prev : 0 < q - p * (l : ℝ) := by
      have : ((l : ℝ) : ℝ) < ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self l
      nlinarith
    have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    let w : ℂ := ((q - p * ((l + 1 : ℕ) : ℝ) : ℝ) : ℂ) / (p : ℂ)
    have hw0 : w ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hq_sub.ne') hpc
    have hw1 : ((q - p * (l : ℝ) : ℝ) : ℂ) / (p : ℂ) = w + 1 := by
      dsimp only [w]; push_cast; field_simp [hpc]; ring
    have hadj : (adjCoeff p q (l + 1) 0 : ℂ) = (adjCoeff p q l 0 : ℂ) * ((p : ℂ) * w) := by
      rw [adjCoeff_zero_right, adjCoeff_zero_right, Finset.prod_Icc_succ_top (Nat.succ_pos l),
        Complex.ofReal_mul]
      congr 1; dsimp only [w]; rw [mul_div_cancel₀ _ hpc]
    have hexp : (s : ℂ) * Complex.I *
        Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * w) =
        Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (w + 1)) := by
      rw [mul_add, mul_one, Complex.exp_add, exp_sign_pi_div_two hs, mul_comm]
    have hfg : ((s : ℂ) * Complex.I / (p : ℂ)) * ((p : ℂ) * w) *
        generalizedFresnel s (p : ℂ) ((q - p * ((l + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
        generalizedFresnel s (p : ℂ) ((q - p * (l : ℝ) : ℝ) : ℂ) := by
      rw [generalizedFresnel_def, generalizedFresnel_def, hw1]
      change ((s : ℂ) * Complex.I / (p : ℂ)) * ((p : ℂ) * w) *
          ((p : ℂ)⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * w) *
            Complex.Gamma w) =
        (p : ℂ)⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (w + 1)) *
          Complex.Gamma (w + 1)
      rw [Complex.Gamma_add_one w hw0, ← hexp]
      field_simp [hpc]
    calc ((s : ℂ) * Complex.I / (p : ℂ)) ^ (l + 1) * (adjCoeff p q (l + 1) 0 : ℂ) *
          generalizedFresnel s (p : ℂ) ((q - p * ((l + 1 : ℕ) : ℝ) : ℝ) : ℂ)
        = ((s : ℂ) * Complex.I / (p : ℂ)) ^ l * (adjCoeff p q l 0 : ℂ) *
            (((s : ℂ) * Complex.I / (p : ℂ)) * ((p : ℂ) * w) *
              generalizedFresnel s (p : ℂ) ((q - p * ((l + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
          rw [pow_succ, hadj]; ring
      _ = ((s : ℂ) * Complex.I / (p : ℂ)) ^ l * (adjCoeff p q l 0 : ℂ) *
            generalizedFresnel s (p : ℂ) ((q - p * (l : ℝ) : ℝ) : ℂ) := by rw [hfg]
      _ = generalizedFresnel s (p : ℂ) (q : ℂ) :=
          adjCoeff_mul_generalizedFresnel_sub hs hp l hq_prev

/-- For `p > 0`, `q > 0`, and `s = ±1`, the half-line oscillatory integral `tildeI` with unit
amplitude and unit frequency equals the closed-form value `generalizedFresnel s p q`. -/
theorem tildeI_const_one_eq_generalizedFresnel {s p q : ℝ} (hs : s = 1 ∨ s = -1)
    (hp : 0 < p) (hq : 0 < q) :
    tildeI s p q (fun _ ↦ (1 : ℂ)) 1 = generalizedFresnel s (p : ℂ) (q : ℂ) := by
  rcases lt_trichotomy q p with hqp | rfl | hpq
  · exact tildeI_const_one_eq_of_lt hs hq hqp
  · exact tildeI_const_one_eq_self hs hp
  · have hred := tildeI_eq_sum_iteratedDeriv_of_lt (τ := 0) (δ := -1) hs zero_lt_one hp hpq
      le_rfl (by linarith) inClassA_one
    set l₀ : ℕ := indexL0 p q
    have hsum : ∑ j ∈ Finset.range (l₀ + 1), (adjCoeff p q l₀ j : ℂ) *
          tildeI s p (q - p * (l₀ : ℝ) + j) (iteratedDeriv j (fun _ : ℝ ↦ (1 : ℂ))) 1 =
        (adjCoeff p q l₀ 0 : ℂ) * tildeI s p (q - p * (l₀ : ℝ)) (fun _ ↦ (1 : ℂ)) 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have hzero_fn : iteratedDeriv j (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
          ext x; simp [iteratedDeriv_const, hj0]
        have ht0 : tildeI s p (q - p * (l₀ : ℝ) + j) (fun _ ↦ 0) 1 = 0 := by
          rw [tildeI_def]
          exact (⟨fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩ :
            HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
              (fun x : ℝ ↦ ((x ^ (q - p * (l₀ : ℝ) + j - 1) : ℝ) : ℂ) * (0 : ℂ))
              (s * 1) 0).oscillatoryIntegralOn_eq
        rw [hzero_fn, ht0, mul_zero]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ l₀))
    rw [hred, Complex.ofReal_one, one_mul, hsum, ← mul_assoc]
    have hq_sub_pos : 0 < q - p * (l₀ : ℝ) := q_sub_p_mul_indexL0_pos hp hq
    have hbase : tildeI s p (q - p * (l₀ : ℝ)) (fun _ ↦ (1 : ℂ)) 1 =
        generalizedFresnel s (p : ℂ) ((q - p * (l₀ : ℝ) : ℝ) : ℂ) := by
      rcases lt_or_eq_of_le (q_sub_p_mul_indexL0_le hp hq) with hlt | heq
      · exact tildeI_const_one_eq_of_lt hs hq_sub_pos hlt
      · rw [heq]; exact tildeI_const_one_eq_self hs hp
    rw [hbase]
    exact adjCoeff_mul_generalizedFresnel_sub hs hp l₀ hq_sub_pos

/-- For `p > 0`, `q > 0`, and `s = ±1`, the power-phase oscillatory integral
$\mathrm{Os}\text{-}\int_0^\infty e^{s i x^p} x^{q-1}\,dx$ converges to
`generalizedFresnel s p q`. -/
theorem hasOscillatoryIntegralOn_rpow_eq_generalizedFresnel {s p q : ℝ} (hs : s = 1 ∨ s = -1)
    (hp : 0 < p) (hq : 0 < q) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ)) s (generalizedFresnel s (p : ℂ) (q : ℂ)) := by
  have h1 := hasOscillatoryIntegralOn_tildeI (τ := 0) (δ := -1) hs zero_lt_one hp hq le_rfl
    (by linarith) inClassA_one
  rw [tildeI_const_one_eq_generalizedFresnel hs hp hq, mul_one] at h1
  simpa only [mul_one] using h1

/-- Combined existence and closed-form evaluation of the generalized Fresnel oscillatory integral
for `p > 0`, `q > 0`, and `s = ±1`. -/
theorem thm_th01_part1 {s p q : ℝ} (hs : s = 1 ∨ s = -1) (hp : 0 < p) (hq : 0 < q) :
    HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ)) s (generalizedFresnel s (p : ℂ) (q : ℂ)) ∧
    tildeI s p q (fun _ ↦ (1 : ℂ)) 1 = generalizedFresnel s (p : ℂ) (q : ℂ) :=
  ⟨hasOscillatoryIntegralOn_rpow_eq_generalizedFresnel hs hp hq,
    tildeI_const_one_eq_generalizedFresnel hs hp hq⟩

/-- Scaled generalized Fresnel oscillatory integral for `lam > 0`, `p > 0`, `q > 0`, and
`s = ±1`: `tildeI s p q 1 lam = generalizedFresnel s p q * lam ^ (-(q / p))`. -/
theorem tildeI_const_one_lam_eq {s p q lam : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hp : 0 < p) (hq : 0 < q) :
    tildeI s p q (fun _ ↦ (1 : ℂ)) lam =
      generalizedFresnel s (p : ℂ) (q : ℂ) * ((lam ^ (-(q / p)) : ℝ) : ℂ) := by
  rw [tildeI_const_one_scaling hs hlam hp hq, tildeI_const_one_eq_generalizedFresnel hs hp hq,
    mul_comm]

/-! ### Meromorphic continuation and pole orders in `q` and `p` -/

private lemma generalizedFresnel_right_eq_mul_comp (s : ℝ) (p : ℂ) :
    (fun w : ℂ ↦ generalizedFresnel s p w) =
      (fun w : ℂ ↦ p⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (w / p))) *
        (Complex.Gamma ∘ fun w : ℂ ↦ w / p) := by
  ext w; exact generalizedFresnel_def s p w

private lemma generalizedFresnel_left_eq_mul_comp (s : ℝ) (q : ℂ) :
    (fun z : ℂ ↦ generalizedFresnel s z q) =
      (fun z : ℂ ↦ z⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q / z))) *
        (Complex.Gamma ∘ fun z : ℂ ↦ q / z) := by
  ext z; exact generalizedFresnel_def s z q

private lemma analyticAt_prefactor_right (s : ℝ) (p q : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦
      p⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (w / p))) q := by
  fun_prop

private lemma analyticAt_prefactor_left (s : ℝ) {p : ℂ} (hp : p ≠ 0) (q : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦
      z⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q / z))) p := by
  fun_prop (disch := exact hp)

/-- For any `s : ℝ` and `p : ℂ`, `q ↦ generalizedFresnel s p q` is meromorphic on `ℂ`. -/
theorem meromorphic_generalizedFresnel_right (s : ℝ) (p : ℂ) :
    Meromorphic (fun q : ℂ ↦ generalizedFresnel s p q) := fun q ↦ by
  rw [generalizedFresnel_right_eq_mul_comp]
  exact (analyticAt_prefactor_right s p q).meromorphicAt.mul
    (MeromorphicAt.comp_analyticAt (g := fun w : ℂ ↦ w / p) (Meromorphic.Gamma (q / p))
      (by fun_prop))

/-- For `p ≠ 0`, the meromorphic order of `w ↦ generalizedFresnel s p w` at `q` equals the
meromorphic order of `Complex.Gamma` at `q / p`. -/
theorem meromorphicOrderAt_generalizedFresnel_right (s : ℝ) {p : ℂ} (hp : p ≠ 0) (q : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ generalizedFresnel s p w) q =
      meromorphicOrderAt Complex.Gamma (q / p) := by
  rw [generalizedFresnel_right_eq_mul_comp]
  have hg0 : p⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q / p)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hp) (Complex.exp_ne_zero _)
  have hhd : deriv (fun w : ℂ ↦ w / p) q ≠ 0 := by
    have hd : HasDerivAt (fun w : ℂ ↦ w / p) p⁻¹ q := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id q).div_const p
    rw [hd.deriv]; exact inv_ne_zero hp
  rw [meromorphicOrderAt_mul_of_ne_zero (analyticAt_prefactor_right s p q) hg0]
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) hhd

/-- Characterization of the simple poles of `w ↦ generalizedFresnel s p w` for `p ≠ 0`:
it has a pole of order `1` at `q` if and only if `q = -p * j` for some `j : ℕ` (including
`j = 0`). -/
theorem meromorphicOrderAt_generalizedFresnel_right_eq_neg_one_iff (s : ℝ) {p : ℂ} (hp : p ≠ 0)
    (q : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ generalizedFresnel s p w) q = -1 ↔
      ∃ j : ℕ, q = -p * (j : ℂ) := by
  rw [meromorphicOrderAt_generalizedFresnel_right s hp q,
    Complex.meromorphicOrderAt_Gamma_eq_neg_one_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩⟩
  · rw [div_eq_iff hp] at hj; linear_combination hj
  · rw [hj, div_eq_iff hp]; ring

/-- Away from the poles `{ -p * j | j : ℕ }`, `w ↦ generalizedFresnel s p w` is analytic at `q`
for `p ≠ 0`. -/
theorem analyticAt_generalizedFresnel_right (s : ℝ) {p q : ℂ} (hp : p ≠ 0)
    (hq : ∀ j : ℕ, q ≠ -p * (j : ℂ)) :
    AnalyticAt ℂ (fun w : ℂ ↦ generalizedFresnel s p w) q := by
  rw [generalizedFresnel_right_eq_mul_comp]
  have hΓ : AnalyticAt ℂ Complex.Gamma (q / p) :=
    Complex.analyticAt_Gamma fun j hj ↦ hq j (by rw [div_eq_iff hp] at hj; linear_combination hj)
  exact (analyticAt_prefactor_right s p q).mul
    (AnalyticAt.comp (f := fun w : ℂ ↦ w / p) hΓ (by fun_prop))

/-- Away from `{ -p * j | j : ℕ }` with `p ≠ 0`, `generalizedFresnel s p q` is nonzero. -/
theorem generalizedFresnel_ne_zero (s : ℝ) {p q : ℂ} (hp : p ≠ 0)
    (hq : ∀ j : ℕ, q ≠ -p * (j : ℂ)) :
    generalizedFresnel s p q ≠ 0 := by
  rw [generalizedFresnel_def]
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero hp) (Complex.exp_ne_zero _))
    (Complex.Gamma_ne_zero fun j hj ↦ hq j ?_)
  rw [div_eq_iff hp] at hj; linear_combination hj

/-- Meromorphic continuation in `q` for `p ≠ 0`: `q ↦ generalizedFresnel s p q` is meromorphic on
`ℂ`, has simple poles at `q = -p * j` (`j : ℕ`, including `j = 0`), and is analytic and nonzero
at every other `q ∈ ℂ`. -/
theorem thm_th01_part2_q (s : ℝ) {p : ℂ} (hp : p ≠ 0) :
    Meromorphic (fun q : ℂ ↦ generalizedFresnel s p q) ∧
    (∀ q : ℂ, (∃ j : ℕ, q = -p * (j : ℂ)) →
      meromorphicOrderAt (fun w : ℂ ↦ generalizedFresnel s p w) q = -1) ∧
    (∀ q : ℂ, (∀ j : ℕ, q ≠ -p * (j : ℂ)) →
      AnalyticAt ℂ (fun w : ℂ ↦ generalizedFresnel s p w) q ∧
        generalizedFresnel s p q ≠ 0) :=
  ⟨meromorphic_generalizedFresnel_right s p,
    fun q h ↦ (meromorphicOrderAt_generalizedFresnel_right_eq_neg_one_iff s hp q).mpr h,
    fun _ h ↦ ⟨analyticAt_generalizedFresnel_right s hp h, generalizedFresnel_ne_zero s hp h⟩⟩

/-- For any `s : ℝ` and `q : ℂ`, `p ↦ generalizedFresnel s p q` is meromorphic on `ℂ \ {0}`. -/
theorem meromorphicOn_generalizedFresnel_left (s : ℝ) (q : ℂ) :
    MeromorphicOn (fun p : ℂ ↦ generalizedFresnel s p q) ({0}ᶜ) := fun p hp ↦ by
  have hp0 : p ≠ 0 := Set.mem_compl_singleton_iff.mp hp
  rw [generalizedFresnel_left_eq_mul_comp]
  exact (analyticAt_prefactor_left s hp0 q).meromorphicAt.mul
    (MeromorphicAt.comp_analyticAt (g := fun z : ℂ ↦ q / z) (Meromorphic.Gamma (q / p))
      (analyticAt_const.div analyticAt_id hp0))

/-- For `q ≠ 0` and `p ≠ 0`, the meromorphic order of `z ↦ generalizedFresnel s z q` at `p`
equals the meromorphic order of `Complex.Gamma` at `q / p`. -/
theorem meromorphicOrderAt_generalizedFresnel_left (s : ℝ) {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    meromorphicOrderAt (fun z : ℂ ↦ generalizedFresnel s z q) p =
      meromorphicOrderAt Complex.Gamma (q / p) := by
  rw [generalizedFresnel_left_eq_mul_comp]
  have hg0 : p⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q / p)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hp) (Complex.exp_ne_zero _)
  have hhd : deriv (fun z : ℂ ↦ q / z) p ≠ 0 := by
    have hd : HasDerivAt (fun z : ℂ ↦ q / z) (q * (-(p ^ 2)⁻¹)) p := by
      simpa only [div_eq_mul_inv] using (hasDerivAt_inv hp).const_mul q
    rw [hd.deriv]
    exact mul_ne_zero hq (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hp)))
  rw [meromorphicOrderAt_mul_of_ne_zero (analyticAt_prefactor_left s hp q) hg0]
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_const.div analyticAt_id hp) hhd

/-- Characterization of the simple poles of `z ↦ generalizedFresnel s z q` on `ℂ \ {0}` when
`q ≠ 0`: it has a pole of order `1` at `p ≠ 0` if and only if `p = -q / j` for some nonzero
`j : ℕ`. -/
theorem meromorphicOrderAt_generalizedFresnel_left_eq_neg_one_iff (s : ℝ) {p q : ℂ} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    meromorphicOrderAt (fun z : ℂ ↦ generalizedFresnel s z q) p = -1 ↔
      ∃ j : ℕ, j ≠ 0 ∧ p = -q / (j : ℂ) := by
  rw [meromorphicOrderAt_generalizedFresnel_left s hp hq,
    Complex.meromorphicOrderAt_Gamma_eq_neg_one_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj0, hjp⟩ ↦ ⟨j, ?_⟩⟩
  · have hj0 : j ≠ 0 := by rintro rfl; simp [div_eq_zero_iff, hq, hp] at hj
    have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
    exact ⟨j, hj0, by rw [div_eq_iff hp] at hj; rw [eq_div_iff hjc]; linear_combination hj⟩
  · have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
    rw [hjp]; field_simp [hq, hjc]

/-- Away from `{ -q / j | j : ℕ, j ≠ 0 }` on `ℂ \ {0}` with `q ≠ 0`,
`z ↦ generalizedFresnel s z q` is analytic at `p`. -/
theorem analyticAt_generalizedFresnel_left (s : ℝ) {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hp_pole : ∀ j : ℕ, j ≠ 0 → p ≠ -q / (j : ℂ)) :
    AnalyticAt ℂ (fun z : ℂ ↦ generalizedFresnel s z q) p := by
  rw [generalizedFresnel_left_eq_mul_comp]
  have hΓ : AnalyticAt ℂ Complex.Gamma (q / p) := by
    refine Complex.analyticAt_Gamma fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by rintro rfl; exact div_ne_zero hq hp (by simpa using hj)
    have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
    exact hp_pole j hj0 (by rw [div_eq_iff hp] at hj; rw [eq_div_iff hjc]; linear_combination hj)
  exact (analyticAt_prefactor_left s hp q).mul
    (AnalyticAt.comp (f := fun z : ℂ ↦ q / z) hΓ (analyticAt_const.div analyticAt_id hp))

/-- Meromorphic continuation in `p` on `ℂ \ {0}` for `q ≠ 0`: `p ↦ generalizedFresnel s p q` is
meromorphic on `ℂ \ {0}`, has simple poles at `p = -q / j` (`j : ℕ`, `j ≠ 0`), and is analytic
and nonzero at every other `p ∈ ℂ \ {0}`. -/
theorem thm_th01_part2_p (s : ℝ) {q : ℂ} (hq : q ≠ 0) :
    MeromorphicOn (fun p : ℂ ↦ generalizedFresnel s p q) ({0}ᶜ) ∧
    (∀ p : ℂ, p ≠ 0 → (∃ j : ℕ, j ≠ 0 ∧ p = -q / (j : ℂ)) →
      meromorphicOrderAt (fun z : ℂ ↦ generalizedFresnel s z q) p = -1) ∧
    (∀ p : ℂ, p ≠ 0 → (∀ j : ℕ, j ≠ 0 → p ≠ -q / (j : ℂ)) →
      AnalyticAt ℂ (fun z : ℂ ↦ generalizedFresnel s z q) p ∧
        generalizedFresnel s p q ≠ 0) := by
  refine ⟨meromorphicOn_generalizedFresnel_left s q,
    fun p hp h ↦ (meromorphicOrderAt_generalizedFresnel_left_eq_neg_one_iff s hp hq).mpr h,
    fun p hp h ↦ ⟨analyticAt_generalizedFresnel_left s hp hq h, ?_⟩⟩
  refine generalizedFresnel_ne_zero s hp fun j hqp ↦ ?_
  have hj0 : j ≠ 0 := by rintro rfl; exact hq (by simpa using hqp)
  have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
  exact h j hj0 (by rw [eq_div_iff hjc]; linear_combination hqp)

/-! ### Generalized Beta function and connection to Euler's Beta function -/

/-- Six-parameter generalized Beta function $\tilde{B}^s(p_1, p_2, p_3; q_1, q_2, q_3)$ built from
ratios of generalized Fresnel integrals. -/
@[expose] def generalizedBeta (s : ℝ) (p₁ p₂ p₃ q₁ q₂ q₃ : ℂ) : ℂ :=
  Complex.exp (-(s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q₁ / p₁ + q₂ / p₂ - q₃ / p₃)) *
    (p₁ * p₂ / p₃) *
    (generalizedFresnel s p₁ q₁ * generalizedFresnel s p₂ q₂ / generalizedFresnel s p₃ q₃)

/-- Unfolding identity for `generalizedBeta`. -/
theorem generalizedBeta_def (s : ℝ) (p₁ p₂ p₃ q₁ q₂ q₃ : ℂ) :
    generalizedBeta s p₁ p₂ p₃ q₁ q₂ q₃ =
      Complex.exp (-(s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q₁ / p₁ + q₂ / p₂ - q₃ / p₃)) *
        (p₁ * p₂ / p₃) *
        (generalizedFresnel s p₁ q₁ * generalizedFresnel s p₂ q₂ / generalizedFresnel s p₃ q₃) :=
  rfl

/-- Closed-form Gamma ratio identity for `generalizedBeta`: for nonzero `p₁, p₂, p₃` and `q_k`
avoiding the poles `-p_k * j` (`k = 1, 2, 3`, `j : ℕ`), `generalizedBeta s p₁ p₂ p₃ q₁ q₂ q₃`
equals `Γ(q₁ / p₁) * Γ(q₂ / p₂) / Γ(q₃ / p₃)`. -/
theorem generalizedBeta_eq_Gamma_mul_div (s : ℝ) {p₁ p₂ p₃ q₁ q₂ q₃ : ℂ}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (hq₁ : ∀ j : ℕ, q₁ ≠ -p₁ * (j : ℂ)) (hq₂ : ∀ j : ℕ, q₂ ≠ -p₂ * (j : ℂ))
    (hq₃ : ∀ j : ℕ, q₃ ≠ -p₃ * (j : ℂ)) :
    generalizedBeta s p₁ p₂ p₃ q₁ q₂ q₃ =
      Complex.Gamma (q₁ / p₁) * Complex.Gamma (q₂ / p₂) / Complex.Gamma (q₃ / p₃) := by
  have hΓ₁ : Complex.Gamma (q₁ / p₁) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun j hj ↦ hq₁ j ?_
    rw [div_eq_iff hp₁] at hj; linear_combination hj
  have hΓ₂ : Complex.Gamma (q₂ / p₂) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun j hj ↦ hq₂ j ?_
    rw [div_eq_iff hp₂] at hj; linear_combination hj
  have hΓ₃ : Complex.Gamma (q₃ / p₃) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun j hj ↦ hq₃ j ?_
    rw [div_eq_iff hp₃] at hj; linear_combination hj
  rw [generalizedBeta_def, generalizedFresnel_def, generalizedFresnel_def, generalizedFresnel_def]
  set E₀ := Complex.exp (-(s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) *
    (q₁ / p₁ + q₂ / p₂ - q₃ / p₃))
  set E₁ := Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q₁ / p₁))
  set E₂ := Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q₂ / p₂))
  set E₃ := Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q₃ / p₃))
  have hE₃ : E₃ ≠ 0 := Complex.exp_ne_zero _
  have hexp : E₀ * E₁ * E₂ = E₃ := by
    dsimp only [E₀, E₁, E₂, E₃]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  field_simp [hp₁, hp₂, hp₃, hE₃, hΓ₁, hΓ₂, hΓ₃]
  exact hexp

/-- Specialization of `generalizedBeta` at `p₁ = p₂ = p₃ = 1` and `q₃ = q₁ + q₂` away from the
nonpositive integer poles of `Γ(q₁)`, `Γ(q₂)`, and `Γ(q₁ + q₂)`. -/
theorem generalizedBeta_one_eq_Gamma_mul_div (s : ℝ) {q₁ q₂ : ℂ}
    (hq₁ : ∀ j : ℕ, q₁ ≠ -(j : ℂ)) (hq₂ : ∀ j : ℕ, q₂ ≠ -(j : ℂ))
    (hq : ∀ j : ℕ, q₁ + q₂ ≠ -(j : ℂ)) :
    generalizedBeta s 1 1 1 q₁ q₂ (q₁ + q₂) =
      Complex.Gamma q₁ * Complex.Gamma q₂ / Complex.Gamma (q₁ + q₂) := by
  have h := generalizedBeta_eq_Gamma_mul_div s (q₁ := q₁) (q₂ := q₂) (q₃ := q₁ + q₂)
    one_ne_zero one_ne_zero one_ne_zero
    (fun j hj ↦ hq₁ j (by linear_combination hj))
    (fun j hj ↦ hq₂ j (by linear_combination hj))
    (fun j hj ↦ hq j (by linear_combination hj))
  simpa using h

/-- For `0 < q₁.re` and `0 < q₂.re`, `generalizedBeta s 1 1 1 q₁ q₂ (q₁ + q₂)` agrees with
Euler's complex Beta integral `Complex.betaIntegral q₁ q₂`. -/
theorem generalizedBeta_one_eq_betaIntegral (s : ℝ) {q₁ q₂ : ℂ} (hq₁ : 0 < q₁.re)
    (hq₂ : 0 < q₂.re) :
    generalizedBeta s 1 1 1 q₁ q₂ (q₁ + q₂) = Complex.betaIntegral q₁ q₂ := by
  have hq₁' : ∀ j : ℕ, q₁ ≠ -(j : ℂ) := fun j hj ↦ by
    have hre := congrArg Complex.re hj
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq₂' : ∀ j : ℕ, q₂ ≠ -(j : ℂ) := fun j hj ↦ by
    have hre := congrArg Complex.re hj
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq : ∀ j : ℕ, q₁ + q₂ ≠ -(j : ℂ) := fun j hj ↦ by
    have hre := congrArg Complex.re hj
    simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [generalizedBeta_one_eq_Gamma_mul_div s hq₁' hq₂' hq,
    Complex.betaIntegral_eq_Gamma_mul_div q₁ q₂ hq₁ hq₂]

/-- For positive real `q₁, q₂`, `generalizedBeta s 1 1 1 q₁ q₂ (q₁ + q₂)` agrees with the real
Euler Beta function `(ProbabilityTheory.beta q₁ q₂ : ℂ)`. -/
theorem generalizedBeta_one_ofReal_eq_beta (s : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    generalizedBeta s 1 1 1 (q₁ : ℂ) (q₂ : ℂ) ((q₁ + q₂ : ℝ) : ℂ) =
      (ProbabilityTheory.beta q₁ q₂ : ℂ) := by
  rw [Complex.ofReal_add, generalizedBeta_one_eq_betaIntegral s (by simpa) (by simpa),
    ProbabilityTheory.beta_eq_betaIntegralReal q₁ q₂ hq₁ hq₂,
    Complex.betaIntegral_eq_Gamma_mul_div (q₁ : ℂ) (q₂ : ℂ) (by simpa) (by simpa)]
  simp_rw [← Complex.ofReal_add q₁ q₂, Complex.Gamma_ofReal]
  norm_cast

end

end Papers.arxiv_2005_12754
