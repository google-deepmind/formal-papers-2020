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
import Papers.arxiv_2012_12096.NumericalBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Near-Steady Asymptotics and Radial Helmholtz Green's Function in $d$ Dimensions

Formalization of Section III.A (Eqs. (9),
(41)--(58)) of Baruch Meerson and Pavel Sasorov, *Persistent fluctuations of
the swarm size of Brownian bees* (`arXiv:2012.12096v3`, Phys. Rev. E 103, 032140, 2021).

## Main declarations

* `radialLaplacian_nearSteady_expansion_P`, `radialLaplacian_nearSteady_expansion_Q`,
  `nearSteady_momentum_hierarchy_of_expansion`, `nearSteady_density_hierarchy_of_expansion`:
  Perturbative $\sqrt{\lambda}$-expansion of Eqs. (27)--(28) via
  (41)--(42) deriving Eqs. (43)--(46).
* `besselProfile_wronskian`, `besselSecondProfile_besselSteadyRadius_pos`: Wronskian
  $F(r)G'(r) - F'(r)G(r) = 2/(\pi r^{d-1})$ and positivity $G(\ell_0(d)) > 0$.
* `radialHelmholtzGreenIntegral`, `radialLaplacian_radialHelmholtzGreenIntegral_add_self`,
  `radialLaplacian_nearSteadyP1_add_self`, `radialLaplacian_nearSteadyQ1_add_self`: Green's
  function operator solving $\nabla_r^2 u + u = h$ (Eqs. (45)--(51)).
* `nearSteady_zero_coincidence_iff`, `nearSteadyAmplitudeSq_pos`, `nearSteadyCurvature_pos`,
  `nearSteady_rate_quadratic`: Subleading zero-coincidence equivalence and quadratic rate
  $\lambda = \alpha_d(\ell - \ell_0)^2$ (Eqs. (9), (52), (57)).
* `nearSteadyAmplitudeSq_one`, `nearSteadyCurvature_one`, `three_mul_sineIntegral_pi_sub_pos`,
  `nearSteadyAmplitudeSq_three`, `nearSteadyCurvature_three`, `nearSteadyAmplitudeSq_two_bounds`,
  `nearSteadyCurvature_two_bounds`, `nearSteadyAmplitudeSq_three_bounds`,
  `nearSteadyCurvature_three_bounds`: Explicit $d = 1, 3$ formulas and rigorous $d = 2, 3$
  decimal bounds (Eqs. (53)--(58)).

## Source correspondence

* `BrownianBees_revision_3.tex`, Sec. I, Eq. (9).
* `BrownianBees_revision_3.tex`, Sec. III.A,
  Eqs. (41)--(58).
-/

public section

namespace Papers.arxiv_2012_12096

open Real MeasureTheory Filter Set Topology

/-! ### Wronskian and Green's function ODE verification
(Eqs. (45), (46), (49), (50), (51)) -/

private lemma hasDerivAt_besselSecondProfile_explicit {d : ℕ} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (besselSecondProfile d)
      (deriv (Real.besselY ((d : ℝ) / 2 - 1)) r * r ^ (-((d : ℝ) / 2 - 1)) +
        Real.besselY ((d : ℝ) / 2 - 1) r *
          (-((d : ℝ) / 2 - 1) * r ^ (-((d : ℝ) / 2 - 1) - 1))) r := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hY : HasDerivAt (Real.besselY ν) (deriv (Real.besselY ν) r) r :=
    (hasDerivAt_besselY ν hr).congr_deriv (deriv_besselY ν hr).symm
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (-ν)) (-ν * r ^ (-ν - 1)) r :=
    ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
  have hfn_eq : besselSecondProfile d =ᶠ[𝓝 r] (fun x : ℝ ↦ Real.besselY ν x * x ^ (-ν)) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    rw [besselSecondProfile_def, rpow_neg hx.le, div_eq_mul_inv]
  exact (hY.mul hrpow).congr_of_eventuallyEq hfn_eq

/-- On $r > 0$, the second radial mode $G(r) = Y_{d/2-1}(r)/r^{d/2-1}$ has derivative
$G'(r) = -Y_{d/2}(r)/r^{d/2-1}$. -/
theorem hasDerivAt_besselSecondProfile {d : ℕ} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (besselSecondProfile d)
      (-Real.besselY ((d : ℝ) / 2) r / r ^ ((d : ℝ) / 2 - 1)) r := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hν1 : (d : ℝ) / 2 = ν + 1 := by simp [ν]
  have hrpow : r ^ (-ν - 1) = r ^ (-ν) * r⁻¹ := by
    rw [sub_eq_add_neg, rpow_add hr, rpow_neg_one]
  have hr1 : r ^ ν * r ^ (-ν) = 1 := by rw [← rpow_add hr, add_neg_cancel, rpow_zero]
  refine (hasDerivAt_besselSecondProfile_explicit hr).congr_deriv ?_
  change deriv (Real.besselY ν) r * r ^ (-ν) +
    Real.besselY ν r * (-ν * r ^ (-ν - 1)) = -Real.besselY ((d : ℝ) / 2) r / r ^ ν
  rw [deriv_besselY ν hr, hν1, rpow_neg hr.le, hrpow]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]
  linear_combination -(ν * Real.besselY ν r) * hr1

/-- Pointwise derivative $G'(r) = -Y_{d/2}(r)/r^{d/2-1}$ for $r > 0$. -/
theorem deriv_besselSecondProfile {d : ℕ} {r : ℝ} (hr : 0 < r) :
    deriv (besselSecondProfile d) r = -Real.besselY ((d : ℝ) / 2) r / r ^ ((d : ℝ) / 2 - 1) :=
  (hasDerivAt_besselSecondProfile hr).deriv

private lemma differentiableAt_deriv_besselY {ν r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (Real.besselY ν)) r := by
  have hd : DifferentiableAt ℝ
      (fun x : ℝ ↦ (Real.besselY (ν - 1) x - Real.besselY (ν + 1) x) / 2) r :=
    (((hasDerivAt_besselY_div (ν - 1) hr).sub
      (hasDerivAt_besselY_div (ν + 1) hr)).div_const 2).differentiableAt
  have heq : deriv (Real.besselY ν) =ᶠ[𝓝 r]
      (fun x : ℝ ↦ (Real.besselY (ν - 1) x - Real.besselY (ν + 1) x) / 2) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    exact deriv_besselY_eq_sub_div ν hx
  exact hd.congr_of_eventuallyEq heq

private lemma differentiableAt_deriv_besselProfile {d : ℕ} {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (besselProfile d)) r := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hfn : deriv (besselProfile d) =ᶠ[𝓝 r]
      fun x : ℝ ↦ -Real.besselJ ((d : ℝ) / 2) x * x ^ (-ν) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    rw [deriv_besselProfile hx, rpow_neg hx.le, div_eq_mul_inv]
  have hd : DifferentiableAt ℝ (fun x : ℝ ↦ -Real.besselJ ((d : ℝ) / 2) x * x ^ (-ν)) r :=
    ((hasDerivAt_besselJ ((d : ℝ) / 2) hr).differentiableAt.neg).mul
      (((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).differentiableAt)
  exact hd.congr_of_eventuallyEq hfn

private lemma differentiableAt_deriv_besselSecondProfile {d : ℕ} {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (besselSecondProfile d)) r := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hfn : deriv (besselSecondProfile d) =ᶠ[𝓝 r]
      fun x : ℝ ↦ -Real.besselY ((d : ℝ) / 2) x * x ^ (-ν) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    rw [deriv_besselSecondProfile hx, rpow_neg hx.le, div_eq_mul_inv]
  have hd : DifferentiableAt ℝ (fun x : ℝ ↦ -Real.besselY ((d : ℝ) / 2) x * x ^ (-ν)) r :=
    ((hasDerivAt_besselY ((d : ℝ) / 2) hr).differentiableAt.neg).mul
      (((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).differentiableAt)
  exact hd.congr_of_eventuallyEq hfn

/-- The singular radial Bessel mode $G(r) = Y_{d/2-1}(r)/r^{d/2-1}$ satisfies the radial
Helmholtz equation $\nabla_r^2 G(r) + G(r) = 0$ on $r > 0$. -/
theorem radialLaplacian_besselSecondProfile_add_self {d : ℕ} (_hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    radialLaplacian d (besselSecondProfile d) r + besselSecondProfile d r = 0 := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hderiv1 : deriv (besselSecondProfile d) r =
      deriv (Real.besselY ν) r * r ^ (-ν) +
        Real.besselY ν r * (-ν * r ^ (-ν - 1)) :=
    (hasDerivAt_besselSecondProfile_explicit hr).deriv
  have hY' : HasDerivAt (deriv (Real.besselY ν)) (deriv (deriv (Real.besselY ν)) r) r :=
    (differentiableAt_deriv_besselY hr).hasDerivAt
  have hY : HasDerivAt (Real.besselY ν) (deriv (Real.besselY ν) r) r :=
    (hasDerivAt_besselY ν hr).congr_deriv (deriv_besselY ν hr).symm
  have hrpow1 : HasDerivAt (fun x : ℝ ↦ x ^ (-ν)) (-ν * r ^ (-ν - 1)) r :=
    ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
  have hrpow2 : HasDerivAt (fun x : ℝ ↦ x ^ (-ν - 1)) ((-ν - 1) * r ^ (-ν - 1 - 1)) r :=
    ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
  have hfn_eq :
      deriv (besselSecondProfile d) =ᶠ[𝓝 r]
        (fun x : ℝ ↦ deriv (Real.besselY ν) x * x ^ (-ν) +
          -ν * (Real.besselY ν x * x ^ (-ν - 1))) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    rw [(hasDerivAt_besselSecondProfile_explicit hx).deriv]
    ring
  have hderiv2 :=
    (((hY'.mul hrpow1).add ((hY.mul hrpow2).const_mul (-ν))).congr_of_eventuallyEq hfn_eq).deriv
  have hG_r : besselSecondProfile d r = Real.besselY ν r * r ^ (-ν) := by
    rw [besselSecondProfile_def, rpow_neg hr.le, div_eq_mul_inv]
  have hd_sub : (d : ℝ) - 1 = 2 * ν + 1 := by simp [ν]; ring
  have hrpow_m1 : r ^ (-ν - 1) = r ^ (-ν) * r⁻¹ := by
    rw [sub_eq_add_neg, rpow_add hr, rpow_neg_one]
  have hrpow_m2 : r ^ (-ν - 1 - 1) = r ^ (-ν) * (r ^ 2)⁻¹ := by
    have : -ν - 1 - 1 = -ν + (-2 : ℝ) := by ring
    rw [this, rpow_add hr, rpow_neg hr.le]; norm_cast
  have hbessel := sq_mul_deriv_deriv_besselY_add ν hr
  rw [radialLaplacian_def, hderiv2, hderiv1, hG_r, hd_sub, hrpow_m1, hrpow_m2]
  have hr_ne : r ≠ 0 := hr.ne'
  calc
    deriv (deriv (Real.besselY ν)) r * r ^ (-ν) +
        deriv (Real.besselY ν) r * (-ν * (r ^ (-ν) * r⁻¹)) +
        -ν * (deriv (Real.besselY ν) r * (r ^ (-ν) * r⁻¹) +
          Real.besselY ν r * ((-ν - 1) * (r ^ (-ν) * (r ^ 2)⁻¹))) +
        (2 * ν + 1) / r *
          (deriv (Real.besselY ν) r * r ^ (-ν) +
            Real.besselY ν r * (-ν * (r ^ (-ν) * r⁻¹))) +
        Real.besselY ν r * r ^ (-ν)
      = (r ^ (-ν) * (r ^ 2)⁻¹) *
          (r ^ 2 * deriv (deriv (Real.besselY ν)) r + r * deriv (Real.besselY ν) r +
            (r ^ 2 - ν ^ 2) * Real.besselY ν r) := by field_simp [hr_ne]; ring
    _ = 0 := by rw [hbessel, mul_zero]

/-- Wronskian of the radial Helmholtz modes $F(r)$ and $G(r)$ on $r > 0$:
$F(r) G'(r) - F'(r) G(r) = \frac{2}{\pi r^{d-1}}$. -/
theorem besselProfile_wronskian {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    besselProfile d r * deriv (besselSecondProfile d) r -
      deriv (besselProfile d) r * besselSecondProfile d r = 2 / (Real.pi * r ^ (d - 1)) := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hν1 : ν + 1 = (d : ℝ) / 2 := by simp [ν]
  have hF : besselProfile d r = Real.besselJ ν r / r ^ ν := by
    rw [besselProfile_def]; simp [hr.ne', ν]
  have hG : besselSecondProfile d r = Real.besselY ν r / r ^ ν := besselSecondProfile_def d r
  have hF' : deriv (besselProfile d) r = -Real.besselJ (ν + 1) r / r ^ ν := by
    rw [deriv_besselProfile hr, hν1]
  have hG' : deriv (besselSecondProfile d) r = -Real.besselY (ν + 1) r / r ^ ν := by
    rw [deriv_besselSecondProfile hr, hν1]
  have hlommel := Real.besselJ_mul_besselY_sub ν hr
  have hrν_ne : r ^ ν ≠ 0 := (rpow_pos_of_pos hr ν).ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hpi_ne : Real.pi ≠ 0 := pi_ne_zero
  have hrpow_nat : r ^ (d - 1) = r ^ (2 * ν + 1) := by
    rw [← rpow_natCast, Nat.cast_sub hd, Nat.cast_one]; congr 1; simp [ν]; ring
  rw [hF, hG, hF', hG', hrpow_nat, show 2 * ν + 1 = ν + ν + 1 by ring,
    rpow_add hr, rpow_add hr, rpow_one]
  calc
    Real.besselJ ν r / r ^ ν * (-Real.besselY (ν + 1) r / r ^ ν) -
        -Real.besselJ (ν + 1) r / r ^ ν * (Real.besselY ν r / r ^ ν)
      = -(Real.besselJ ν r * Real.besselY (ν + 1) r -
          Real.besselJ (ν + 1) r * Real.besselY ν r) / (r ^ ν * r ^ ν) := by
        field_simp [hrν_ne]; ring
    _ = -(-2 / (Real.pi * r)) / (r ^ ν * r ^ ν) := by rw [hlommel]
    _ = 2 / (Real.pi * (r ^ ν * r ^ ν * r)) := by field_simp [hpi_ne, hr_ne, hrν_ne]

/-- At the steady-state radius $\ell_0(d)$, the second radial mode satisfies $G(\ell_0(d)) > 0$. -/
theorem besselSecondProfile_besselSteadyRadius_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < besselSecondProfile d (besselSteadyRadius d) := by
  set ℓ₀ := besselSteadyRadius d
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hwr := besselProfile_wronskian hd hℓ₀
  rw [besselProfile_besselSteadyRadius hd, zero_mul, zero_sub,
    deriv_besselProfile hℓ₀] at hwr
  have hq : 0 < Real.besselJ ((d : ℝ) / 2) ℓ₀ / ℓ₀ ^ ((d : ℝ) / 2 - 1) :=
    div_pos (besselJ_half_dim_besselSteadyRadius_pos hd) (rpow_pos_of_pos hℓ₀ _)
  have hrhs : 0 < 2 / (Real.pi * ℓ₀ ^ (d - 1)) :=
    div_pos two_pos (mul_pos pi_pos (pow_pos hℓ₀ _))
  have hprod : (Real.besselJ ((d : ℝ) / 2) ℓ₀ / ℓ₀ ^ ((d : ℝ) / 2 - 1)) *
      besselSecondProfile d ℓ₀ = 2 / (Real.pi * ℓ₀ ^ (d - 1)) := by
    linear_combination hwr
  exact pos_of_mul_pos_right (hprod.symm ▸ hrhs) hq.le

/-- At the steady-state radius $\ell_0(d)$, $G(\ell_0(d)) \ne 0$. -/
theorem besselSecondProfile_besselSteadyRadius_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    besselSecondProfile d (besselSteadyRadius d) ≠ 0 :=
  (besselSecondProfile_besselSteadyRadius_pos hd).ne'

/-- Green's function integral operator solving $\nabla_r^2 u + u = h$ with $u(0) = u'(0) = 0$
(Eqs. (49), (50), (51)). -/
@[expose] noncomputable def radialHelmholtzGreenIntegral (d : ℕ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(Real.pi / 2) * ∫ y in (0 : ℝ)..r,
    y ^ (d - 1) * (besselProfile d r * besselSecondProfile d y -
      besselProfile d y * besselSecondProfile d r) * h y

lemma radialHelmholtzGreenIntegral_def (d : ℕ) (h : ℝ → ℝ) (r : ℝ) :
    radialHelmholtzGreenIntegral d h r =
      -(Real.pi / 2) * ∫ y in (0 : ℝ)..r,
        y ^ (d - 1) * (besselProfile d r * besselSecondProfile d y -
          besselProfile d y * besselSecondProfile d r) * h y := rfl

private lemma continuousOn_besselProfile_Ici_local (d : ℕ) :
    ContinuousOn (besselProfile d) (Ici 0) := by
  have heq : EqOn (besselProfile d)
      (fun r : ℝ ↦ (2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) *
        besselJOrderReduced ((d : ℝ) / 2 - 1) (r ^ 2)) (Ici 0) := by
    intro r hr
    rw [besselProfile_def]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        besselJOrderReduced_zero, rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_inv_rev, mul_comm]
      rw [show ((d : ℝ) / 2 - 1) + 1 = (d : ℝ) / 2 by ring]
    · simp only [hr0, ↓reduceIte]
      rw [besselJ_eq_rpow_mul_besselJOrderReduced]
      have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      rw [div_rpow hr (by norm_num : (0 : ℝ) ≤ 2), rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hrν : r ^ ((d : ℝ) / 2 - 1) ≠ 0 := (rpow_pos_of_pos hr_pos _).ne'
      field_simp [hrν]
  exact ((continuous_const.mul ((contDiff_besselJOrderReduced _).continuous.comp
    (continuous_pow 2))).continuousOn).congr heq

private lemma intervalIntegrable_rpow_mul_besselProfile {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun y : ℝ ↦ y ^ (d - 1) * besselProfile d y) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  exact ((continuous_pow (d - 1)).continuousOn.mul
    ((continuousOn_besselProfile_Ici_local d).mono
      (fun _ (hx : _ ∈ Icc 0 R) ↦ hx.1))).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma abs_mul_log_le_of_mem_Ioc {t B : ℝ} (ht0 : 0 < t) (htB : t ≤ B) :
    |t * Real.log t| ≤ 1 + B ^ 2 := by
  rcases le_or_gt 1 t with ht1 | ht1
  · have hlog_le : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
    rw [abs_of_nonneg (mul_nonneg ht0.le (Real.log_nonneg ht1))]
    nlinarith [sq_nonneg t]
  · rw [abs_mul, abs_of_pos ht0, abs_of_nonpos (Real.log_nonpos ht0.le ht1.le), ← Real.log_inv]
    have hinv_le : Real.log t⁻¹ ≤ t⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)]
    have h1 : t * Real.log t⁻¹ ≤ 1 := by
      calc
        t * Real.log t⁻¹ ≤ t * t⁻¹ := mul_le_mul_of_nonneg_left hinv_le ht0.le
        _ = 1 := mul_inv_cancel₀ ht0.ne'
    nlinarith [sq_nonneg B]

private lemma summable_nat_mul_pow_div_factorial (x : ℝ) :
    Summable (fun j : ℕ ↦ (j : ℝ) * (x ^ j / (j.factorial : ℝ))) := by
  have hshift : Summable (fun j : ℕ ↦
      if j = 0 then (0 : ℝ) else x * (x ^ (j - 1) / ((j - 1).factorial : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    simpa using (Real.summable_pow_div_factorial x).mul_left x
  refine hshift.congr fun j ↦ ?_
  rcases j with _ | k
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ']
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]

private lemma abs_harmonic_le_natCast (k : ℕ) : |(harmonic k : ℝ)| ≤ (k : ℝ) := by
  have hnn : 0 ≤ (harmonic k : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_nonneg fun i _ ↦ by positivity
  rw [abs_of_nonneg hnn]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one]
      have hnn' : 0 ≤ (harmonic k : ℝ) := by
        rw [harmonic, Rat.cast_sum]; exact Finset.sum_nonneg fun i _ ↦ by positivity
      have h1 : (((k : ℝ) + 1)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith [ih hnn']

private lemma besselY_nat_bound_near_zero (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ y ∈ Ioc (0 : ℝ) R, |y ^ (m + 1) * Real.besselY (m : ℝ) y| ≤ C := by
  let M₁ : ℝ := 1 + (R / 2) ^ 2
  let c : ℝ := 2 ^ (m + 1) * (R / 2) ^ (2 * m)
  let a : ℕ → ℝ := fun j ↦
    c * ((R / 2) ^ (2 * j) / (j.factorial : ℝ)) *
      (M₁ + (R / 2) * (|Real.eulerMascheroniConstant| + (m : ℝ)) + (R / 2) * (j : ℝ))
  let b : ℕ → ℝ := fun j ↦
    c * ((R / 2) ^ (2 * j) / (j.factorial : ℝ)) *
      (M₁ + (R / 2) * |Real.eulerMascheroniConstant| + (R / 2) * (j : ℝ))
  have ha_sum : Summable a := by
    have h1 : Summable (fun j : ℕ ↦ (R / 2) ^ (2 * j) / (j.factorial : ℝ)) := by
      simpa [pow_mul, mul_div_assoc] using Real.summable_pow_div_factorial ((R / 2) ^ 2)
    have h2 : Summable (fun j : ℕ ↦ (j : ℝ) * ((R / 2) ^ (2 * j) / (j.factorial : ℝ))) := by
      simpa [pow_mul] using summable_nat_mul_pow_div_factorial ((R / 2) ^ 2)
    have hlin := (h1.mul_left (M₁ + (R / 2) * (|Real.eulerMascheroniConstant| + (m : ℝ)))).add
      (h2.mul_left (R / 2))
    exact (hlin.mul_left c).congr fun j ↦ by dsimp [a]; ring
  have hb_sum : Summable b :=
    Summable.of_nonneg_of_le (fun j ↦ by dsimp [b, c, M₁]; positivity) (fun j ↦ by
      dsimp only [a, b]
      have hc_nn : 0 ≤ c * ((R / 2) ^ (2 * j) / (j.factorial : ℝ)) := by dsimp [c]; positivity
      have hR2 : 0 ≤ R / 2 := div_nonneg hR two_pos.le
      exact mul_le_mul_of_nonneg_left
        (by linarith [mul_nonneg hR2 (Nat.cast_nonneg (α := ℝ) m)]) hc_nn) ha_sum
  let S_fin : ℝ := ∑ j ∈ Finset.range m,
    (((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ)) * 2 ^ (m - 2 * j) * R ^ (2 * j + 1)
  refine ⟨Real.pi⁻¹ * ((∑' j : ℕ, a j) + (∑' j : ℕ, b j) + S_fin), fun y hy ↦ ?_⟩
  rw [mem_Ioc] at hy
  have hy0 : 0 < y := hy.1
  have hy2_log : |y / 2 * Real.log (y / 2)| ≤ M₁ :=
    abs_mul_log_le_of_mem_Ioc (half_pos hy0) (by linarith [hy.2])
  have hY_eq : Real.pi * Real.besselY (m : ℝ) y =
      deriv (fun t : ℝ ↦ Real.besselJ t y) (m : ℝ) +
        (-1 : ℝ) ^ m * deriv (fun t : ℝ ↦ Real.besselJ t y) (-(m : ℝ)) := by
    apply Complex.ofReal_injective
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    rw [Complex.ofReal_mul, Real.ofReal_besselY_of_pos (m : ℝ) hy0,
      show ((m : ℝ) : ℂ) = ((m : ℤ) : ℂ) by push_cast; rfl,
      Complex.besselY_intCast (m : ℤ) (Complex.ofReal_ne_zero.mpr hy0.ne'),
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Real.deriv_besselJ_order_ofReal hy0 (m : ℝ),
      Real.deriv_besselJ_order_ofReal hy0 (-(m : ℝ)), zpow_natCast]
    push_cast
    field_simp [hpiC]
  have hterm_bound : ∀ (k : ℕ) (j : ℕ),
      ‖y ^ (m + 1) * ((-1 : ℝ) ^ j * (y / 2) ^ (2 * j + m) /
        ((j.factorial : ℝ) * (j + m).factorial) *
        (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic k))‖ ≤
      c * ((R / 2) ^ (2 * j) / (j.factorial : ℝ)) *
        (M₁ + (R / 2) * (|Real.eulerMascheroniConstant| + (k : ℝ))) := by
    intro k j
    rw [Real.norm_eq_abs]
    have hy_eq : y ^ (m + 1) * (y / 2) ^ (2 * j + m) =
        2 ^ (m + 1) * (y / 2) ^ (2 * j + 2 * m) * (y / 2) := by
      calc
        y ^ (m + 1) * (y / 2) ^ (2 * j + m)
          = (2 * (y / 2)) ^ (m + 1) * (y / 2) ^ (2 * j + m) := by ring_nf
        _ = 2 ^ (m + 1) * ((y / 2) ^ (m + 1) * (y / 2) ^ (2 * j + m)) := by rw [mul_pow]; ring
        _ = 2 ^ (m + 1) * (y / 2) ^ ((2 * j + 2 * m) + 1) := by
          rw [← pow_add, show (m + 1) + (2 * j + m) = (2 * j + 2 * m) + 1 by omega]
        _ = 2 ^ (m + 1) * (y / 2) ^ (2 * j + 2 * m) * (y / 2) := by rw [pow_succ]; ring
    have hinner : |(y / 2) * (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic k)| ≤
        M₁ + (R / 2) * (|Real.eulerMascheroniConstant| + (k : ℝ)) := by
      calc
        |(y / 2) * (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic k)|
          = |(y / 2 * Real.log (y / 2)) +
              (y / 2) * (Real.eulerMascheroniConstant - harmonic k)| := by ring_nf
        _ ≤ |y / 2 * Real.log (y / 2)| + |(y / 2) * (Real.eulerMascheroniConstant - harmonic k)| :=
            abs_add_le _ _
        _ = |y / 2 * Real.log (y / 2)| + (y / 2) * |Real.eulerMascheroniConstant - harmonic k| := by
            nth_rw 2 [abs_mul]; rw [abs_of_pos (half_pos hy0)]
        _ ≤ M₁ + (R / 2) * (|Real.eulerMascheroniConstant| + (k : ℝ)) := by
            have hsub : |Real.eulerMascheroniConstant - harmonic k| ≤
                |Real.eulerMascheroniConstant| + (k : ℝ) :=
              (abs_sub _ _).trans (by linarith [abs_harmonic_le_natCast k])
            gcongr; linarith [hy.2]
    have hfac : (1 : ℝ) ≤ ((j + m).factorial : ℝ) := by exact_mod_cast (j + m).factorial_pos
    have hrew : y ^ (m + 1) * ((-1 : ℝ) ^ j * (y / 2) ^ (2 * j + m) /
        ((j.factorial : ℝ) * (j + m).factorial) *
        (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic k)) =
        (-1 : ℝ) ^ j * 2 ^ (m + 1) *
          ((y / 2) ^ (2 * j + 2 * m) / ((j.factorial : ℝ) * (j + m).factorial)) *
          ((y / 2) * (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic k)) := by
      calc
        y ^ (m + 1) * ((-1 : ℝ) ^ j * (y / 2) ^ (2 * j + m) /
            ((j.factorial : ℝ) * (j + m).factorial) *
            (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic k))
          = (-1 : ℝ) ^ j * ((y ^ (m + 1) * (y / 2) ^ (2 * j + m)) /
              ((j.factorial : ℝ) * (j + m).factorial)) *
              (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic k) := by ring
        _ = _ := by rw [hy_eq]; ring
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_pos (pow_pos two_pos _),
      abs_of_nonneg (div_nonneg (pow_nonneg (half_pos hy0).le _) (by positivity))]
    have hpow_le : (y / 2) ^ (2 * j + 2 * m) / ((j.factorial : ℝ) * (j + m).factorial) ≤
        (R / 2) ^ (2 * m) * ((R / 2) ^ (2 * j) / (j.factorial : ℝ)) := by
      rw [pow_add (y / 2)]
      have hnum : (y / 2) ^ (2 * j) * (y / 2) ^ (2 * m) ≤
          (R / 2) ^ (2 * j) * (R / 2) ^ (2 * m) := by gcongr <;> linarith [hy.2]
      calc
        (y / 2) ^ (2 * j) * (y / 2) ^ (2 * m) / ((j.factorial : ℝ) * (j + m).factorial)
          ≤ (R / 2) ^ (2 * j) * (R / 2) ^ (2 * m) / ((j.factorial : ℝ) * 1) := by gcongr
        _ = (R / 2) ^ (2 * m) * ((R / 2) ^ (2 * j) / (j.factorial : ℝ)) := by ring
    calc
      2 ^ (m + 1) * ((y / 2) ^ (2 * j + 2 * m) / ((j.factorial : ℝ) * (j + m).factorial)) *
          |(y / 2) * (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic k)|
        ≤ 2 ^ (m + 1) * ((R / 2) ^ (2 * m) * ((R / 2) ^ (2 * j) / (j.factorial : ℝ))) *
            (M₁ + (R / 2) * (|Real.eulerMascheroniConstant| + (k : ℝ))) := by gcongr
      _ = c * ((R / 2) ^ (2 * j) / (j.factorial : ℝ)) *
            (M₁ + (R / 2) * (|Real.eulerMascheroniConstant| + (k : ℝ))) := by dsimp [c]; ring
  have hs1 := (Real.hasSum_deriv_order_besselJ_natCast hy0 m).mul_left (y ^ (m + 1))
  have hs2 := (Real.hasSum_deriv_order_besselJ_neg_natCast hy0 m).mul_left (y ^ (m + 1))
  have ha_step : ∀ j : ℕ, c * ((R / 2) ^ (2 * j) / (j.factorial : ℝ)) *
      (M₁ + (R / 2) * (|Real.eulerMascheroniConstant| + ((j + m : ℕ) : ℝ))) = a j := by
    intro j; dsimp only [a]; push_cast; ring
  have hb_step : ∀ j : ℕ, c * ((R / 2) ^ (2 * j) / (j.factorial : ℝ)) *
      (M₁ + (R / 2) * (|Real.eulerMascheroniConstant| + (j : ℝ))) = b j := by
    intro j; dsimp only [b]; ring
  have hbound1 : |y ^ (m + 1) * deriv (fun t : ℝ ↦ Real.besselJ t y) (m : ℝ)| ≤ ∑' j : ℕ, a j := by
    rw [← hs1.tsum_eq, ← Real.norm_eq_abs]
    have hle : ∀ j : ℕ, ‖y ^ (m + 1) * ((-1 : ℝ) ^ j * (y / 2) ^ (2 * j + m) /
        ((j.factorial : ℝ) * (j + m).factorial) *
        (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic (j + m)))‖ ≤ a j :=
      fun j ↦ (hterm_bound (j + m) j).trans_eq (ha_step j)
    have hsum_n : Summable fun j : ℕ ↦ ‖y ^ (m + 1) * ((-1 : ℝ) ^ j * (y / 2) ^ (2 * j + m) /
        ((j.factorial : ℝ) * (j + m).factorial) *
        (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic (j + m)))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle ha_sum
    exact (norm_tsum_le_tsum_norm hsum_n).trans (Summable.tsum_le_tsum hle hsum_n ha_sum)
  have hbound2_sum :
      |y ^ (m + 1) * ((-1 : ℝ) ^ m * deriv (fun t : ℝ ↦ Real.besselJ t y) (-(m : ℝ)) +
        ∑ j ∈ Finset.range m,
          ((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (y / 2) ^ (2 * (j : ℤ) - m))| ≤
      ∑' j : ℕ, b j := by
    rw [← hs2.tsum_eq, ← Real.norm_eq_abs]
    have hle : ∀ j : ℕ, ‖y ^ (m + 1) * ((-1 : ℝ) ^ j * (y / 2) ^ (2 * j + m) /
        ((j.factorial : ℝ) * (j + m).factorial) *
        (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic j))‖ ≤ b j :=
      fun j ↦ (hterm_bound j j).trans_eq (hb_step j)
    have hsum_n : Summable fun j : ℕ ↦ ‖y ^ (m + 1) * ((-1 : ℝ) ^ j * (y / 2) ^ (2 * j + m) /
        ((j.factorial : ℝ) * (j + m).factorial) *
        (Real.log (y / 2) + Real.eulerMascheroniConstant - harmonic j))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hb_sum
    exact (norm_tsum_le_tsum_norm hsum_n).trans (Summable.tsum_le_tsum hle hsum_n hb_sum)
  have hbound_fin :
      |y ^ (m + 1) * ∑ j ∈ Finset.range m,
        ((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (y / 2) ^ (2 * (j : ℤ) - m)| ≤ S_fin := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [Finset.mem_range] at hj
    have hterm_eq : y ^ (m + 1) * (((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ) *
        (y / 2) ^ (2 * (j : ℤ) - m)) =
        (((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ)) *
          (2 : ℝ) ^ (-(2 * (j : ℤ) - m)) * y ^ (2 * j + 1) := by
      rw [div_zpow, ← zpow_natCast y (m + 1), ← zpow_natCast y (2 * j + 1)]
      calc
        (y : ℝ) ^ ((m + 1 : ℕ) : ℤ) * (((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ) *
            ((y : ℝ) ^ (2 * (j : ℤ) - m) / (2 : ℝ) ^ (2 * (j : ℤ) - m)))
          = (((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ)) *
              ((2 : ℝ) ^ (2 * (j : ℤ) - m))⁻¹ *
              ((y : ℝ) ^ ((m + 1 : ℕ) : ℤ) * (y : ℝ) ^ (2 * (j : ℤ) - m)) := by ring
        _ = (((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ)) *
              (2 : ℝ) ^ (-(2 * (j : ℤ) - m)) *
              (y : ℝ) ^ ((m + 1 : ℕ) + (2 * (j : ℤ) - m)) := by
          rw [zpow_neg (2 : ℝ), zpow_add₀ hy0.ne']
        _ = _ := by congr 2; push_cast; ring
    have h2_le : (2 : ℝ) ^ (-(2 * (j : ℤ) - m)) ≤ (2 : ℝ) ^ (m - 2 * j) := by
      rw [← zpow_natCast (2 : ℝ) (m - 2 * j)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [hterm_eq, abs_of_nonneg (by positivity)]
    have hyR : y ≤ R := hy.2
    gcongr
  have hY_mul : y ^ (m + 1) * Real.besselY (m : ℝ) y =
      Real.pi⁻¹ * (y ^ (m + 1) * deriv (fun t : ℝ ↦ Real.besselJ t y) (m : ℝ) +
        y ^ (m + 1) * ((-1 : ℝ) ^ m * deriv (fun t : ℝ ↦ Real.besselJ t y) (-(m : ℝ)) +
          ∑ j ∈ Finset.range m,
            ((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (y / 2) ^ (2 * (j : ℤ) - m)) -
        y ^ (m + 1) * ∑ j ∈ Finset.range m,
          ((m - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (y / 2) ^ (2 * (j : ℤ) - m)) := by
    have hpi : Real.pi ≠ 0 := pi_ne_zero
    calc
      y ^ (m + 1) * Real.besselY (m : ℝ) y
        = Real.pi⁻¹ * (y ^ (m + 1) * (Real.pi * Real.besselY (m : ℝ) y)) := by field_simp [hpi]
      _ = _ := by rw [hY_eq]; ring
  rw [hY_mul, abs_mul, abs_of_pos (inv_pos.mpr pi_pos)]
  gcongr
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hbound1 hbound2_sum))
    hbound_fin)

private lemma intervalIntegrable_rpow_mul_besselSecondProfile {d : ℕ} (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun y : ℝ ↦ y ^ (d - 1) * besselSecondProfile d y) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (d - 1) * besselSecondProfile d y) (Ioc 0 R) := by
    refine (continuous_pow (d - 1)).continuousOn.mul ?_
    have hG : EqOn (besselSecondProfile d)
        (fun y : ℝ ↦ Real.besselY ((d : ℝ) / 2 - 1) y / y ^ ((d : ℝ) / 2 - 1)) (Ioc 0 R) :=
      fun y _ ↦ besselSecondProfile_def d y
    refine (((contDiffOn_besselY_Ioi _).continuousOn.mono fun _ hy ↦
      (mem_Ioc.mp hy).1).div
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioc.mp hy).1.ne')
      (fun y hy ↦ (rpow_pos_of_pos (mem_Ioc.mp hy).1 _).ne')).congr hG
  have hbound : ∃ C : ℝ, ∀ y ∈ Ioc (0 : ℝ) R, |y ^ (d - 1) * besselSecondProfile d y| ≤ C := by
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · set m : ℕ := k - 1
      have hd_m : d = 2 * (m + 1) := by omega
      obtain ⟨C, hC⟩ := besselY_nat_bound_near_zero m hR
      refine ⟨C, fun y hy ↦ ?_⟩
      have hy0 : 0 < y := (mem_Ioc.mp hy).1
      have hν : (d : ℝ) / 2 - 1 = (m : ℝ) := by rw [hd_m]; push_cast; ring
      have hpow_eq : y ^ (d - 1) * besselSecondProfile d y =
          y ^ (m + 1) * Real.besselY (m : ℝ) y := by
        rw [besselSecondProfile_def, hν, rpow_natCast]
        have hd1 : d - 1 = (m + 1) + m := by omega
        rw [hd1, pow_add]
        have hym : y ^ m ≠ 0 := pow_ne_zero m hy0.ne'
        field_simp [hym]
      rw [hpow_eq]; exact hC y hy
    · set ν : ℝ := (d : ℝ) / 2 - 1
      have hν_half : ν = (k : ℝ) - 1 / 2 := by dsimp only [ν]; rw [hk]; push_cast; ring
      have hsin : Real.sin (Real.pi * ν) ≠ 0 := by
        rw [hν_half, show Real.pi * ((k : ℝ) - 1 / 2) = (k : ℝ) * Real.pi - Real.pi / 2 by ring,
          Real.sin_sub_pi_div_two]
        have hcos : Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ k := by
          rw [show (k : ℝ) * Real.pi = ((k : ℤ) : ℝ) * Real.pi by norm_cast, Real.cos_int_mul_pi]
          norm_cast
        rw [hcos]; exact neg_ne_zero.mpr (pow_ne_zero k (by norm_num))
      have hcont1 : ContinuousOn (fun y : ℝ ↦ y ^ (d - 1) * besselProfile d y) (Icc 0 R) :=
        (continuous_pow (d - 1)).continuousOn.mul
          ((continuousOn_besselProfile_Ici_local d).mono (fun _ hy ↦ hy.1))
      have hcont2 : ContinuousOn
          (fun y : ℝ ↦ y * ((2 : ℝ) ^ ν * besselJOrderReduced (-ν) (y ^ 2))) (Icc 0 R) :=
        (continuous_id.mul (continuous_const.mul
          ((contDiff_besselJOrderReduced (-ν)).continuous.comp (continuous_pow 2)))).continuousOn
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1
      obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
      refine ⟨(|Real.cos (Real.pi * ν)| * C₁ + C₂) / |Real.sin (Real.pi * ν)|, fun y hy ↦ ?_⟩
      rw [mem_Ioc] at hy
      have hy0 : 0 < y := hy.1
      have hY := Real.besselY_of_sin_ne_zero hsin hy0.ne'
      have hterm1 : y ^ (d - 1) * (Real.besselJ ν y / y ^ ν) = y ^ (d - 1) * besselProfile d y := by
        rw [besselProfile_def]; simp [hy0.ne', ν]
      have hterm2 : y ^ (d - 1) * (Real.besselJ (-ν) y / y ^ ν) =
          y * ((2 : ℝ) ^ ν * besselJOrderReduced (-ν) (y ^ 2)) := by
        have hy2_eq : (y / 2) ^ (-ν) = (2 : ℝ) ^ ν * y ^ (-ν) := by
          rw [div_eq_mul_inv, mul_rpow hy0.le (inv_nonneg.mpr two_pos.le),
            inv_rpow two_pos.le, rpow_neg two_pos.le, inv_inv, mul_comm]
        rw [besselJ_eq_rpow_mul_besselJOrderReduced, hy2_eq, ← rpow_natCast,
          Nat.cast_sub hd, Nat.cast_one]
        have hd_sub : (d : ℝ) - 1 = 1 + ν + ν := by simp [ν]; ring
        rw [hd_sub, rpow_add hy0, rpow_add hy0, rpow_one]
        have hyν : y ^ ν ≠ 0 := (rpow_pos_of_pos hy0 _).ne'
        calc
          y * y ^ ν * y ^ ν *
              ((2 : ℝ) ^ ν * y ^ (-ν) * besselJOrderReduced (-ν) (y ^ 2) / y ^ ν)
            = y * (2 : ℝ) ^ ν * (y ^ ν * y ^ (-ν)) *
                (y ^ ν / y ^ ν) * besselJOrderReduced (-ν) (y ^ 2) := by ring
          _ = y * (2 : ℝ) ^ ν * 1 * 1 * besselJOrderReduced (-ν) (y ^ 2) := by
              rw [← rpow_add hy0, add_neg_cancel, rpow_zero, div_self hyν]
          _ = y * ((2 : ℝ) ^ ν * besselJOrderReduced (-ν) (y ^ 2)) := by ring
      have hsplit : y ^ (d - 1) * besselSecondProfile d y =
          (Real.cos (Real.pi * ν) * (y ^ (d - 1) * besselProfile d y) -
            y * ((2 : ℝ) ^ ν * besselJOrderReduced (-ν) (y ^ 2))) / Real.sin (Real.pi * ν) := by
        rw [← hterm1, ← hterm2, besselSecondProfile_def, hY]; ring
      rw [hsplit, abs_div]
      gcongr
      calc
        |Real.cos (Real.pi * ν) * (y ^ (d - 1) * besselProfile d y) -
            y * ((2 : ℝ) ^ ν * besselJOrderReduced (-ν) (y ^ 2))|
          ≤ |Real.cos (Real.pi * ν)| * |y ^ (d - 1) * besselProfile d y| +
            |y * ((2 : ℝ) ^ ν * besselJOrderReduced (-ν) (y ^ 2))| := by
          rw [← abs_mul]; exact abs_sub _ _
        _ ≤ |Real.cos (Real.pi * ν)| * C₁ + C₂ := by
          have h1 := hC₁ y ⟨hy.1.le, hy.2⟩
          have h2 := hC₂ y ⟨hy.1.le, hy.2⟩
          rw [Real.norm_eq_abs] at h1 h2; gcongr
  obtain ⟨C, hC⟩ := hbound
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs]; exact hC y hy

/-- For any continuous forcing $h$ on $[0, R]$ and $r \in (0, R)$, the Green's function integral
solves $\nabla_r^2 u(r) + u(r) = h(r)$ (Eqs. (45), (46), (49),
(50)). -/
theorem radialLaplacian_radialHelmholtzGreenIntegral_add_self {d : ℕ} (hd : 1 ≤ d)
    {h : ℝ → ℝ} {R r : ℝ} (hh : ContinuousOn h (Icc 0 R)) (hr : r ∈ Ioo 0 R) :
    radialLaplacian d (radialHelmholtzGreenIntegral d h) r +
      radialHelmholtzGreenIntegral d h r = h r := by
  set F := besselProfile d
  set G := besselSecondProfile d
  set A : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, y ^ (d - 1) * G y * h y
  set B : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, y ^ (d - 1) * F y * h y
  have hh_ext : ∀ x ∈ Icc 0 R,
      IntervalIntegrable (fun y : ℝ ↦ y ^ (d - 1) * G y * h y) volume 0 x ∧
      IntervalIntegrable (fun y : ℝ ↦ y ^ (d - 1) * F y * h y) volume 0 x := by
    intro x hx
    have hhx : ContinuousOn h (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]; exact hh.mono (Icc_subset_Icc_right hx.2)
    exact ⟨(intervalIntegrable_rpow_mul_besselSecondProfile hd hx.1).mul_continuousOn hhx,
      (intervalIntegrable_rpow_mul_besselProfile hx.1).mul_continuousOn hhx⟩
  have hsplit : ∀ x ∈ Ioo 0 R,
      radialHelmholtzGreenIntegral d h x = -(Real.pi / 2) * (F x * A x - G x * B x) := by
    intro x hx
    obtain ⟨hA_int, hB_int⟩ := hh_ext x ⟨hx.1.le, hx.2.le⟩
    rw [radialHelmholtzGreenIntegral_def]
    congr 1
    have hfun : (fun y : ℝ ↦ y ^ (d - 1) * (F x * G y - F y * G x) * h y) =
        fun y : ℝ ↦ F x * (y ^ (d - 1) * G y * h y) - G x * (y ^ (d - 1) * F y * h y) := by
      funext y; ring
    rw [hfun, intervalIntegral.integral_sub (hA_int.const_mul _) (hB_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hG_cont_Ioo : ContinuousOn (fun y : ℝ ↦ y ^ (d - 1) * G y * h y) (Ioo 0 R) := by
    refine ((continuous_pow (d - 1)).continuousOn.mul ?_).mul (hh.mono Ioo_subset_Icc_self)
    have hG : EqOn G (fun y : ℝ ↦ Real.besselY ((d : ℝ) / 2 - 1) y / y ^ ((d : ℝ) / 2 - 1))
        (Ioo 0 R) := fun y _ ↦ besselSecondProfile_def d y
    exact (((contDiffOn_besselY_Ioi _).continuousOn.mono fun _ hy ↦
      (mem_Ioo.mp hy).1).div
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioo.mp hy).1.ne')
      (fun y hy ↦ (rpow_pos_of_pos (mem_Ioo.mp hy).1 _).ne')).congr hG
  have hF_cont_Ioo : ContinuousOn (fun y : ℝ ↦ y ^ (d - 1) * F y * h y) (Ioo 0 R) :=
    ((continuous_pow (d - 1)).continuousOn.mul
      ((continuousOn_besselProfile_Ici_local d).mono fun _ hy ↦
        (mem_Ioo.mp hy).1.le)).mul (hh.mono Ioo_subset_Icc_self)
  have hA_deriv : ∀ x ∈ Ioo 0 R, HasDerivAt A (x ^ (d - 1) * G x * h x) x := by
    intro x hx
    obtain ⟨hA_int, _⟩ := hh_ext x ⟨hx.1.le, hx.2.le⟩
    exact intervalIntegral.integral_hasDerivAt_right hA_int
      (hG_cont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hG_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hB_deriv : ∀ x ∈ Ioo 0 R, HasDerivAt B (x ^ (d - 1) * F x * h x) x := by
    intro x hx
    obtain ⟨_, hB_int⟩ := hh_ext x ⟨hx.1.le, hx.2.le⟩
    exact intervalIntegral.integral_hasDerivAt_right hB_int
      (hF_cont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hF_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hF_deriv : ∀ x ∈ Ioo 0 R, HasDerivAt F (deriv F x) x := fun x hx ↦
    (hasDerivAt_besselProfile hx.1).congr_deriv (deriv_besselProfile hx.1).symm
  have hG_deriv : ∀ x ∈ Ioo 0 R, HasDerivAt G (deriv G x) x := fun x hx ↦
    (hasDerivAt_besselSecondProfile hx.1).congr_deriv (deriv_besselSecondProfile hx.1).symm
  have hI_deriv1 : ∀ x ∈ Ioo 0 R,
      HasDerivAt (radialHelmholtzGreenIntegral d h)
        (-(Real.pi / 2) * (deriv F x * A x - deriv G x * B x)) x := by
    intro x hx
    have hcomb := (((hF_deriv x hx).mul (hA_deriv x hx)).sub
      ((hG_deriv x hx).mul (hB_deriv x hx))).const_mul (-(Real.pi / 2))
    have hev : radialHelmholtzGreenIntegral d h =ᶠ[𝓝 x]
        fun z : ℝ ↦ -(Real.pi / 2) * (F z * A z - G z * B z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using hsplit z hz
    exact (hcomb.congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hF'' : HasDerivAt (deriv F) (deriv (deriv F) r) r :=
    (differentiableAt_deriv_besselProfile hr.1).hasDerivAt
  have hG'' : HasDerivAt (deriv G) (deriv (deriv G) r) r :=
    (differentiableAt_deriv_besselSecondProfile hr.1).hasDerivAt
  have hI_deriv2 : HasDerivAt (deriv (radialHelmholtzGreenIntegral d h))
      (-(Real.pi / 2) * (deriv (deriv F) r * A r + deriv F r * (r ^ (d - 1) * G r * h r) -
        (deriv (deriv G) r * B r + deriv G r * (r ^ (d - 1) * F r * h r)))) r := by
    have hcomb := (((hF''.mul (hA_deriv r hr)).sub
      (hG''.mul (hB_deriv r hr)))).const_mul (-(Real.pi / 2))
    have hev : deriv (radialHelmholtzGreenIntegral d h) =ᶠ[𝓝 r]
        fun z : ℝ ↦ -(Real.pi / 2) * (deriv F z * A z - deriv G z * B z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz using (hI_deriv1 z hz).deriv
    exact hcomb.congr_of_eventuallyEq hev
  have hwr := besselProfile_wronskian hd hr.1
  have hodeF := radialLaplacian_besselProfile_add_self hd hr.1
  have hodeG := radialLaplacian_besselSecondProfile_add_self hd hr.1
  rw [radialLaplacian_def, hI_deriv2.deriv, (hI_deriv1 r hr).deriv, hsplit r hr]
  rw [radialLaplacian_def] at hodeF hodeG
  have hr_pow_ne : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr.1.ne'
  have hpi_ne : Real.pi ≠ 0 := pi_ne_zero
  calc
    -(Real.pi / 2) * (deriv (deriv F) r * A r + deriv F r * (r ^ (d - 1) * G r * h r) -
        (deriv (deriv G) r * B r + deriv G r * (r ^ (d - 1) * F r * h r))) +
      ((d : ℝ) - 1) / r * (-(Real.pi / 2) * (deriv F r * A r - deriv G r * B r)) +
      -(Real.pi / 2) * (F r * A r - G r * B r)
      = -(Real.pi / 2) * ((deriv (deriv F) r + ((d : ℝ) - 1) / r * deriv F r + F r) * A r -
          (deriv (deriv G) r + ((d : ℝ) - 1) / r * deriv G r + G r) * B r) +
        (Real.pi / 2) * r ^ (d - 1) * h r * (F r * deriv G r - deriv F r * G r) := by ring
    _ = (Real.pi / 2) * r ^ (d - 1) * h r * (2 / (Real.pi * r ^ (d - 1))) := by
        rw [hodeF, hodeG, hwr]; ring
    _ = h r := by field_simp [hpi_ne, hr_pow_ne]

/-- Subleading momentum perturbation $P_1$ solves $\nabla_r^2 P_1 + P_1 = -(1 + P_0^2)$
(Eqs. (45), (49)). -/
theorem radialLaplacian_nearSteadyP1_add_self {d : ℕ} (hd : 1 ≤ d) {P₀ : ℝ → ℝ} {R r : ℝ}
    (hP₀ : ContinuousOn P₀ (Icc 0 R)) (hr : r ∈ Ioo 0 R) :
    let P₁ := radialHelmholtzGreenIntegral d (fun y ↦ -(1 + P₀ y ^ 2))
    radialLaplacian d P₁ r + P₁ r = -(1 + P₀ r ^ 2) :=
  radialLaplacian_radialHelmholtzGreenIntegral_add_self hd
    (continuousOn_const.add (hP₀.pow 2)).neg hr

/-- Subleading density perturbation $Q_1$ solves $\nabla_r^2 Q_1 + Q_1 = -2 P_0 Q_0$
(Eqs. (46), (50)). -/
theorem radialLaplacian_nearSteadyQ1_add_self {d : ℕ} (hd : 1 ≤ d) {P₀ Q₀ : ℝ → ℝ} {R r : ℝ}
    (hP₀ : ContinuousOn P₀ (Icc 0 R)) (hQ₀ : ContinuousOn Q₀ (Icc 0 R)) (hr : r ∈ Ioo 0 R) :
    let Q₁ := radialHelmholtzGreenIntegral d (fun y ↦ -2 * P₀ y * Q₀ y)
    radialLaplacian d Q₁ r + Q₁ r = -2 * P₀ r * Q₀ r :=
  radialLaplacian_radialHelmholtzGreenIntegral_add_self hd
    ((continuousOn_const.mul hP₀).mul hQ₀) hr

/-! ### Zero-coincidence condition and near-steady curvature
(Eqs. (9), (52), (57)) -/

/-- Boundary value of `radialHelmholtzGreenIntegral` at $r = \ell_0(d)$ where $F(\ell_0(d)) = 0$. -/
theorem radialHelmholtzGreenIntegral_besselSteadyRadius {d : ℕ} (hd : 1 ≤ d) (h : ℝ → ℝ) :
    radialHelmholtzGreenIntegral d h (besselSteadyRadius d) =
      (Real.pi / 2) * besselSecondProfile d (besselSteadyRadius d) *
        ∫ y in (0 : ℝ)..(besselSteadyRadius d), y ^ (d - 1) * besselProfile d y * h y := by
  set ℓ₀ := besselSteadyRadius d
  rw [radialHelmholtzGreenIntegral_def]
  have hcongr : ∫ y in (0 : ℝ)..ℓ₀,
      y ^ (d - 1) * (besselProfile d ℓ₀ * besselSecondProfile d y -
        besselProfile d y * besselSecondProfile d ℓ₀) * h y =
      ∫ y in (0 : ℝ)..ℓ₀, (-besselSecondProfile d ℓ₀) *
        (y ^ (d - 1) * besselProfile d y * h y) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [besselProfile_besselSteadyRadius hd]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

/-- Boundary value $P_1(\ell_0)$ at the steady-state radius (Eq. (49)). -/
theorem nearSteadyP1_besselSteadyRadius {d : ℕ} (hd : 1 ≤ d) (P₀ : ℝ → ℝ) :
    radialHelmholtzGreenIntegral d (fun y ↦ -(1 + P₀ y ^ 2)) (besselSteadyRadius d) =
      -(Real.pi / 2) * besselSecondProfile d (besselSteadyRadius d) *
        ∫ y in (0 : ℝ)..(besselSteadyRadius d),
          y ^ (d - 1) * besselProfile d y * (1 + P₀ y ^ 2) := by
  rw [radialHelmholtzGreenIntegral_besselSteadyRadius hd]
  have hcongr : ∫ y in (0 : ℝ)..(besselSteadyRadius d),
      y ^ (d - 1) * besselProfile d y * -(1 + P₀ y ^ 2) =
      ∫ y in (0 : ℝ)..(besselSteadyRadius d),
        -(y ^ (d - 1) * besselProfile d y * (1 + P₀ y ^ 2)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_neg]; ring

/-- Boundary value $Q_1(\ell_0)$ at the steady-state radius (Eq. (50)). -/
theorem nearSteadyQ1_besselSteadyRadius {d : ℕ} (hd : 1 ≤ d) (P₀ Q₀ : ℝ → ℝ) :
    radialHelmholtzGreenIntegral d (fun y ↦ -2 * P₀ y * Q₀ y) (besselSteadyRadius d) =
      -Real.pi * besselSecondProfile d (besselSteadyRadius d) *
        ∫ y in (0 : ℝ)..(besselSteadyRadius d),
          y ^ (d - 1) * besselProfile d y * P₀ y * Q₀ y := by
  rw [radialHelmholtzGreenIntegral_besselSteadyRadius hd]
  have hcongr : ∫ y in (0 : ℝ)..(besselSteadyRadius d),
      y ^ (d - 1) * besselProfile d y * (-2 * P₀ y * Q₀ y) =
      ∫ y in (0 : ℝ)..(besselSteadyRadius d),
        (-2) * (y ^ (d - 1) * besselProfile d y * P₀ y * Q₀ y) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

private lemma integral_rpow_mul_besselProfile_cube_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < ∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * (besselProfile d r) ^ 3 := by
  set ℓ₀ := besselSteadyRadius d
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (d - 1) * (besselProfile d r) ^ 3) (Icc 0 ℓ₀) :=
    (continuous_pow (d - 1)).continuousOn.mul
      (((continuousOn_besselProfile_Ici_local d).mono (fun _ hr ↦ (mem_Icc.mp hr).1)).pow 3)
  refine intervalIntegral.integral_pos hℓ₀ hcont (fun r hr ↦ ?_)
    ⟨ℓ₀ / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · rw [mem_Ioc] at hr
    have hF_nn : 0 ≤ besselProfile d r := by
      rcases lt_or_eq_of_le hr.2 with hlt | rfl
      · exact (besselProfile_pos_of_lt hd hr.1.le hlt).le
      · exact (besselProfile_besselSteadyRadius hd).ge
    exact mul_nonneg (pow_nonneg hr.1.le _) (pow_nonneg hF_nn 3)
  · exact mul_pos (pow_pos (half_pos hℓ₀) _)
      (pow_pos (besselProfile_pos_of_lt hd (half_pos hℓ₀).le (half_lt_self hℓ₀)) 3)

private lemma integral_rpow_mul_besselProfile_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < ∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * besselProfile d r := by
  rw [integral_rpow_mul_besselProfile hd (besselSteadyRadius_pos hd).le]
  exact mul_pos (rpow_pos_of_pos (besselSteadyRadius_pos hd) _)
    (besselJ_half_dim_besselSteadyRadius_pos hd)

/-- Strict positivity $p_0^2 > 0$ of the near-steady squared amplitude for every $d \ge 1$
(Eq. (52)). -/
theorem nearSteadyAmplitudeSq_pos {d : ℕ} (hd : 1 ≤ d) : 0 < nearSteadyAmplitudeSq d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [nearSteadyAmplitudeSq_def]
  exact div_pos (integral_rpow_mul_besselProfile_pos hd)
    (mul_pos (mul_pos (rpow_pos_of_pos two_pos _) (pow_pos (Gamma_pos_of_pos hd_pos) 2))
      (integral_rpow_mul_besselProfile_cube_pos hd))

/-- Strict positivity $\alpha_d > 0$ of the near-steady rate curvature for every $d \ge 1$
(Eq. (57)). -/
theorem nearSteadyCurvature_pos {d : ℕ} (hd : 1 ≤ d) : 0 < nearSteadyCurvature d := by
  set ℓ₀ := besselSteadyRadius d
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hF' : deriv (besselProfile d) ℓ₀ ≠ 0 := by
    rw [deriv_besselProfile hℓ₀, neg_div]
    exact neg_ne_zero.mpr (div_ne_zero (besselJ_half_dim_besselSteadyRadius_ne_zero hd)
      (rpow_pos_of_pos hℓ₀ _).ne')
  rw [nearSteadyCurvature_def]
  exact div_pos (sq_pos_of_ne_zero hF')
    (mul_pos (mul_pos (sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero
      (besselSecondProfile_besselSteadyRadius_ne_zero hd)))
      (integral_rpow_mul_besselProfile_pos hd))
      (integral_rpow_mul_besselProfile_cube_pos hd))

/-- Subleading zero-coincidence condition: the first zeros of $P(r)$ and $Q(r)$ coincide to
subleading order if and only if $p_0^2$ equals `nearSteadyAmplitudeSq d` (Eq. (52)). -/
theorem nearSteady_zero_coincidence_iff {d : ℕ} (hd : 1 ≤ d) {p₀ q₀ : ℝ}
    (hp₀ : p₀ ≠ 0) (hq₀ : q₀ ≠ 0) :
    let ℓ₀ := besselSteadyRadius d
    let κ := 2 ^ ((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2)
    let P₀ : ℝ → ℝ := fun y ↦ p₀ * κ * besselProfile d y
    let Q₀ : ℝ → ℝ := fun y ↦ q₀ * κ * besselProfile d y
    let P₁ := radialHelmholtzGreenIntegral d (fun y ↦ -(1 + P₀ y ^ 2))
    let Q₁ := radialHelmholtzGreenIntegral d (fun y ↦ -2 * P₀ y * Q₀ y)
    P₁ ℓ₀ / deriv P₀ ℓ₀ = Q₁ ℓ₀ / deriv Q₀ ℓ₀ ↔ p₀ ^ 2 = nearSteadyAmplitudeSq d := by
  intro ℓ₀ κ P₀ Q₀ P₁ Q₁
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hκ_ne : κ ≠ 0 := mul_ne_zero (rpow_pos_of_pos two_pos _).ne' (Gamma_pos_of_pos hd_pos).ne'
  have hF'_ne : deriv (besselProfile d) ℓ₀ ≠ 0 := by
    rw [deriv_besselProfile hℓ₀, neg_div]
    exact neg_ne_zero.mpr (div_ne_zero (besselJ_half_dim_besselSteadyRadius_ne_zero hd)
      (rpow_pos_of_pos hℓ₀ _).ne')
  have hG_ne : besselSecondProfile d ℓ₀ ≠ 0 := besselSecondProfile_besselSteadyRadius_ne_zero hd
  have hdP₀ : deriv P₀ ℓ₀ = p₀ * κ * deriv (besselProfile d) ℓ₀ :=
    (((hasDerivAt_besselProfile hℓ₀).congr_deriv (deriv_besselProfile hℓ₀).symm).const_mul
      (p₀ * κ)).deriv
  have hdQ₀ : deriv Q₀ ℓ₀ = q₀ * κ * deriv (besselProfile d) ℓ₀ :=
    (((hasDerivAt_besselProfile hℓ₀).congr_deriv (deriv_besselProfile hℓ₀).symm).const_mul
      (q₀ * κ)).deriv
  set I₁ : ℝ := ∫ y in (0 : ℝ)..ℓ₀, y ^ (d - 1) * besselProfile d y
  set I₃ : ℝ := ∫ y in (0 : ℝ)..ℓ₀, y ^ (d - 1) * (besselProfile d y) ^ 3
  have hI₃_ne : I₃ ≠ 0 := (integral_rpow_mul_besselProfile_cube_pos hd).ne'
  have hP₁ : P₁ ℓ₀ = -(Real.pi / 2) * besselSecondProfile d ℓ₀ * (I₁ + p₀ ^ 2 * κ ^ 2 * I₃) := by
    dsimp only [P₁, ℓ₀]; rw [nearSteadyP1_besselSteadyRadius hd]; congr 1
    have h1 := intervalIntegrable_rpow_mul_besselProfile (d := d) hℓ₀.le
    have h3 : IntervalIntegrable (fun y : ℝ ↦ y ^ (d - 1) * (besselProfile d y) ^ 3)
        volume 0 ℓ₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ₀.le]
      exact ((continuous_pow (d - 1)).continuousOn.mul
        (((continuousOn_besselProfile_Ici_local d).mono
          (fun _ hy ↦ (mem_Icc.mp hy).1)).pow 3)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hfun : (fun y : ℝ ↦ y ^ (d - 1) * besselProfile d y * (1 + P₀ y ^ 2)) =
        fun y : ℝ ↦ y ^ (d - 1) * besselProfile d y +
          (p₀ ^ 2 * κ ^ 2) * (y ^ (d - 1) * (besselProfile d y) ^ 3) := by
      funext y; dsimp only [P₀]; ring
    rw [hfun, intervalIntegral.integral_add h1 (h3.const_mul _),
      intervalIntegral.integral_const_mul]
  have hQ₁ : Q₁ ℓ₀ = -Real.pi * besselSecondProfile d ℓ₀ * (p₀ * q₀ * κ ^ 2 * I₃) := by
    dsimp only [Q₁, ℓ₀]; rw [nearSteadyQ1_besselSteadyRadius hd]; congr 1
    have hfun : (fun y : ℝ ↦ y ^ (d - 1) * besselProfile d y * P₀ y * Q₀ y) =
        fun y : ℝ ↦ (p₀ * q₀ * κ ^ 2) * (y ^ (d - 1) * (besselProfile d y) ^ 3) := by
      funext y; dsimp only [P₀, Q₀]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hκ_sq : κ ^ 2 = 2 ^ ((d : ℝ) - 2) * (Real.Gamma ((d : ℝ) / 2)) ^ 2 := by
    dsimp only [κ]
    rw [mul_pow, ← rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2 - 1)) 2, ← rpow_mul two_pos.le]
    congr 2; push_cast; ring
  rw [hP₁, hQ₁, hdP₀, hdQ₀, nearSteadyAmplitudeSq_def, ← hκ_sq]
  have hpi_ne : Real.pi ≠ 0 := pi_ne_zero
  constructor
  · intro heq
    have hcross : -(Real.pi / 2) * besselSecondProfile d ℓ₀ * (I₁ + p₀ ^ 2 * κ ^ 2 * I₃) *
        (q₀ * κ * deriv (besselProfile d) ℓ₀) =
        -Real.pi * besselSecondProfile d ℓ₀ * (p₀ * q₀ * κ ^ 2 * I₃) *
          (p₀ * κ * deriv (besselProfile d) ℓ₀) :=
      (div_eq_div_iff (mul_ne_zero (mul_ne_zero hp₀ hκ_ne) hF'_ne)
        (mul_ne_zero (mul_ne_zero hq₀ hκ_ne) hF'_ne)).mp heq
    have hlin : (I₁ - p₀ ^ 2 * (κ ^ 2 * I₃)) *
        (Real.pi * besselSecondProfile d ℓ₀ * q₀ * κ * deriv (besselProfile d) ℓ₀) = 0 := by
      linear_combination -2 * hcross
    have hfac_ne :
        Real.pi * besselSecondProfile d ℓ₀ * q₀ * κ * deriv (besselProfile d) ℓ₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpi_ne hG_ne) hq₀) hκ_ne) hF'_ne
    have hsub0 : I₁ - p₀ ^ 2 * (κ ^ 2 * I₃) = 0 := (mul_eq_zero.mp hlin).resolve_right hfac_ne
    exact eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hκ_ne) hI₃_ne) (by linarith)
  · intro hp_eq
    have hsub0 : p₀ ^ 2 * (κ ^ 2 * I₃) = I₁ :=
      (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hκ_ne) hI₃_ne)).mp hp_eq
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hp₀ hκ_ne) hF'_ne)
      (mul_ne_zero (mul_ne_zero hq₀ hκ_ne) hF'_ne), ← hsub0]; ring

/-- Quadratic relation $\lambda = \alpha_d (\ell - \ell_0)^2$ for the near-steady rate function
(Eqs. (9), (57)). -/
theorem nearSteady_rate_quadratic {d : ℕ} (hd : 1 ≤ d) {p₀ lam ell : ℝ} (hlam : 0 ≤ lam)
    (hp₀ : p₀ ^ 2 = nearSteadyAmplitudeSq d) :
    let ℓ₀ := besselSteadyRadius d
    let κ := 2 ^ ((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2)
    let P₀ : ℝ → ℝ := fun y ↦ p₀ * κ * besselProfile d y
    let P₁ := radialHelmholtzGreenIntegral d (fun y ↦ -(1 + P₀ y ^ 2))
    deriv P₀ ℓ₀ * (ell - ℓ₀) + Real.sqrt lam * P₁ ℓ₀ = 0 →
      lam = nearSteadyCurvature d * (ell - ℓ₀) ^ 2 := by
  intro ℓ₀ κ P₀ P₁ hzero
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hκ_ne : κ ≠ 0 := mul_ne_zero (rpow_pos_of_pos two_pos _).ne' (Gamma_pos_of_pos hd_pos).ne'
  have hG_ne : besselSecondProfile d ℓ₀ ≠ 0 := besselSecondProfile_besselSteadyRadius_ne_zero hd
  set I₁ : ℝ := ∫ y in (0 : ℝ)..ℓ₀, y ^ (d - 1) * besselProfile d y
  set I₃ : ℝ := ∫ y in (0 : ℝ)..ℓ₀, y ^ (d - 1) * (besselProfile d y) ^ 3
  have hI₁_ne : I₁ ≠ 0 := (integral_rpow_mul_besselProfile_pos hd).ne'
  have hI₃_ne : I₃ ≠ 0 := (integral_rpow_mul_besselProfile_cube_pos hd).ne'
  have hκ_sq : κ ^ 2 = 2 ^ ((d : ℝ) - 2) * (Real.Gamma ((d : ℝ) / 2)) ^ 2 := by
    dsimp only [κ]
    rw [mul_pow, ← rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2 - 1)) 2, ← rpow_mul two_pos.le]
    congr 2; push_cast; ring
  have hp_mul : p₀ ^ 2 * (κ ^ 2 * I₃) = I₁ := by
    rw [hp₀, nearSteadyAmplitudeSq_def, ← hκ_sq]
    exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hκ_ne) hI₃_ne)
  have hdP₀ : deriv P₀ ℓ₀ = p₀ * κ * deriv (besselProfile d) ℓ₀ :=
    (((hasDerivAt_besselProfile hℓ₀).congr_deriv (deriv_besselProfile hℓ₀).symm).const_mul
      (p₀ * κ)).deriv
  have hP₁ : P₁ ℓ₀ = -Real.pi * besselSecondProfile d ℓ₀ * I₁ := by
    dsimp only [P₁, ℓ₀]; rw [nearSteadyP1_besselSteadyRadius hd]
    have h1 := intervalIntegrable_rpow_mul_besselProfile (d := d) hℓ₀.le
    have h3 : IntervalIntegrable (fun y : ℝ ↦ y ^ (d - 1) * (besselProfile d y) ^ 3)
        volume 0 ℓ₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ₀.le]
      exact ((continuous_pow (d - 1)).continuousOn.mul
        (((continuousOn_besselProfile_Ici_local d).mono
          (fun _ hy ↦ (mem_Icc.mp hy).1)).pow 3)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hfun : (fun y : ℝ ↦ y ^ (d - 1) * besselProfile d y * (1 + P₀ y ^ 2)) =
        fun y : ℝ ↦ y ^ (d - 1) * besselProfile d y +
          (p₀ ^ 2 * κ ^ 2) * (y ^ (d - 1) * (besselProfile d y) ^ 3) := by
      funext y; dsimp only [P₀]; ring
    rw [hfun, intervalIntegral.integral_add h1 (h3.const_mul _),
      intervalIntegral.integral_const_mul]
    calc
      -(Real.pi / 2) * besselSecondProfile d ℓ₀ * (I₁ + p₀ ^ 2 * κ ^ 2 * I₃)
        = -(Real.pi / 2) * besselSecondProfile d ℓ₀ * (I₁ + p₀ ^ 2 * (κ ^ 2 * I₃)) := by ring
      _ = -Real.pi * besselSecondProfile d ℓ₀ * I₁ := by rw [hp_mul]; ring
  have hsq : lam * (P₁ ℓ₀) ^ 2 = (deriv P₀ ℓ₀) ^ 2 * (ell - ℓ₀) ^ 2 := by
    have h1 : Real.sqrt lam * P₁ ℓ₀ = -(deriv P₀ ℓ₀ * (ell - ℓ₀)) := by linarith
    have h2 := congrArg (fun x : ℝ ↦ x ^ 2) h1
    rw [mul_pow, Real.sq_sqrt hlam, neg_sq, mul_pow] at h2
    exact h2
  rw [hP₁, hdP₀] at hsq
  rw [nearSteadyCurvature_def]
  have hden_ne : ((Real.pi * besselSecondProfile d ℓ₀) ^ 2 * I₁ * I₃) ≠ 0 := by
    positivity [pi_ne_zero, hG_ne, hI₁_ne, hI₃_ne]
  have hP1_ne : (-Real.pi * besselSecondProfile d ℓ₀ * I₁) ^ 2 ≠ 0 :=
    (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr pi_ne_zero) hG_ne) hI₁_ne)).ne'
  apply eq_of_sub_eq_zero
  apply (mul_eq_zero.mp _).resolve_right (mul_ne_zero hP1_ne hden_ne)
  have hsub : lam * (-Real.pi * besselSecondProfile d ℓ₀ * I₁) ^ 2 *
      ((Real.pi * besselSecondProfile d ℓ₀) ^ 2 * I₁ * I₃) =
      (p₀ * κ * deriv (besselProfile d) ℓ₀) ^ 2 * (ell - ℓ₀) ^ 2 *
        ((Real.pi * besselSecondProfile d ℓ₀) ^ 2 * I₁ * I₃) := by rw [hsq]
  calc
    (lam - (deriv (besselProfile d) ℓ₀) ^ 2 /
        ((Real.pi * besselSecondProfile d ℓ₀) ^ 2 * I₁ * I₃) * (ell - ℓ₀) ^ 2) *
      ((-Real.pi * besselSecondProfile d ℓ₀ * I₁) ^ 2 *
        ((Real.pi * besselSecondProfile d ℓ₀) ^ 2 * I₁ * I₃))
      = lam * (-Real.pi * besselSecondProfile d ℓ₀ * I₁) ^ 2 *
          ((Real.pi * besselSecondProfile d ℓ₀) ^ 2 * I₁ * I₃) -
        (deriv (besselProfile d) ℓ₀) ^ 2 * (ell - ℓ₀) ^ 2 *
          (-Real.pi * besselSecondProfile d ℓ₀ * I₁) ^ 2 := by field_simp [hden_ne]
    _ = (p₀ * κ * deriv (besselProfile d) ℓ₀) ^ 2 * (ell - ℓ₀) ^ 2 *
          ((Real.pi * besselSecondProfile d ℓ₀) ^ 2 * I₁ * I₃) -
        (deriv (besselProfile d) ℓ₀) ^ 2 * (ell - ℓ₀) ^ 2 *
          (-Real.pi * besselSecondProfile d ℓ₀ * I₁) ^ 2 := by rw [hsub]
    _ = (p₀ ^ 2 * (κ ^ 2 * I₃) - I₁) *
          ((deriv (besselProfile d) ℓ₀) ^ 2 * (ell - ℓ₀) ^ 2 *
            (Real.pi * besselSecondProfile d ℓ₀) ^ 2 * I₁) := by ring
    _ = 0 := by rw [hp_mul, sub_self, zero_mul]

/-! ### Explicit evaluations for $d = 1$ and $d = 3$
(Eqs. (53), (55), (58)) -/

private lemma integral_rpow_mul_besselProfile_one :
    ∫ r in (0 : ℝ)..(besselSteadyRadius 1), r ^ (1 - 1) * besselProfile 1 r =
      Real.sqrt (2 / Real.pi) := by
  rw [integral_rpow_mul_besselProfile le_rfl (besselSteadyRadius_pos le_rfl).le,
    besselSteadyRadius_one]
  norm_num only [Nat.cast_one]
  rw [besselJ_one_half pi_div_two_pos, sin_pi_div_two, mul_one, ← sqrt_eq_rpow,
    ← sqrt_mul (div_nonneg pi_pos.le (by norm_num))]
  congr 1; field_simp [pi_ne_zero]

private lemma integral_rpow_mul_besselProfile_cube_one :
    ∫ r in (0 : ℝ)..(besselSteadyRadius 1), r ^ (1 - 1) * (besselProfile 1 r) ^ 3 =
      (2 / 3 : ℝ) * (Real.sqrt (2 / Real.pi)) ^ 3 := by
  rw [besselSteadyRadius_one]
  have hcongr : ∫ r in (0 : ℝ)..(Real.pi / 2), r ^ (1 - 1) * (besselProfile 1 r) ^ 3 =
      ∫ r in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (2 / Real.pi)) ^ 3 * (Real.cos r) ^ 3 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le pi_div_two_pos.le] at hr
    rw [Nat.sub_self, pow_zero, one_mul, besselProfile_one_eq_cos hr.1, mul_pow]
  have hftc : ∫ r in (0 : ℝ)..(Real.pi / 2), (Real.cos r) ^ 3 = 2 / 3 := by
    have hd : ∀ r ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t : ℝ ↦ Real.sin t - (Real.sin t) ^ 3 / 3) ((Real.cos r) ^ 3) r := by
      intro r _
      refine ((hasDerivAt_sin r).sub (((hasDerivAt_sin r).pow 3).div_const 3)).congr_deriv ?_
      have hcs : Real.cos r ^ 2 = 1 - Real.sin r ^ 2 := Real.cos_sq' r
      calc
        Real.cos r - 3 * Real.sin r ^ 2 * Real.cos r / 3
          = Real.cos r * (1 - Real.sin r ^ 2) := by ring
        _ = (Real.cos r) ^ 3 := by rw [← hcs]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_cos.pow 3).intervalIntegrable 0 (Real.pi / 2)),
      sin_pi_div_two, sin_zero]
    norm_num
  rw [hcongr, intervalIntegral.integral_const_mul, hftc]; ring

/-- In $d = 1$, $p_0^2 = 3/2$ (Eq. (53)). -/
theorem nearSteadyAmplitudeSq_one : nearSteadyAmplitudeSq 1 = 3 / 2 := by
  rw [nearSteadyAmplitudeSq_def, integral_rpow_mul_besselProfile_one,
    integral_rpow_mul_besselProfile_cube_one]
  norm_num only [Nat.cast_one]
  rw [Gamma_one_half_eq, sq_sqrt pi_pos.le]
  have hsq : Real.sqrt (2 / Real.pi) ≠ 0 := (sqrt_pos.mpr (div_pos two_pos pi_pos)).ne'
  have hsq3 : (Real.sqrt (2 / Real.pi)) ^ 3 = (2 / Real.pi) * Real.sqrt (2 / Real.pi) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq_sqrt (div_nonneg two_pos.le pi_pos.le)]
  rw [hsq3]; field_simp [pi_ne_zero, hsq]

/-- In $d = 1$, $\alpha_1 = 3/8$ (Sec. III.A). -/
theorem nearSteadyCurvature_one : nearSteadyCurvature 1 = 3 / 8 := by
  rw [nearSteadyCurvature_def, integral_rpow_mul_besselProfile_one,
    integral_rpow_mul_besselProfile_cube_one,
    deriv_besselProfile (besselSteadyRadius_pos le_rfl), besselSteadyRadius_one,
    besselSecondProfile_one_eq_sin pi_div_two_pos, sin_pi_div_two, mul_one]
  have hsq3 : (Real.sqrt (2 / Real.pi)) ^ 3 = (2 / Real.pi) * Real.sqrt (2 / Real.pi) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq_sqrt (div_nonneg two_pos.le pi_pos.le)]
  rw [hsq3]
  norm_num only [Nat.cast_one]
  rw [besselJ_one_half pi_div_two_pos, sin_pi_div_two, mul_one,
    rpow_neg pi_div_two_pos.le, ← sqrt_eq_rpow, div_inv_eq_mul,
    sqrt_div (by norm_num : (0 : ℝ) ≤ 2), sqrt_mul pi_pos.le,
    sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have hpi_sq : Real.sqrt Real.pi ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h2_sq : Real.sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  field_simp [pi_ne_zero, hpi_sq, h2_sq]
  rw [sq_sqrt pi_pos.le, sq_sqrt two_pos.le]; ring

private lemma integral_sin_cube_div_eq_sineIntegral :
    ∫ r in (0 : ℝ)..Real.pi, (Real.sin r) ^ 3 / r =
      (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) / 4 := by
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ Real.sin r / r) volume 0 Real.pi := by
    refine (continuous_sinc.intervalIntegrable 0 Real.pi).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with r hr
    exact sinc_of_ne_zero (by simpa using hr)
  have hint3 : IntervalIntegrable (fun r : ℝ ↦ Real.sin (3 * r) / r) volume 0 Real.pi := by
    have hcont3 : Continuous (fun r : ℝ ↦ 3 * sinc (3 * r)) :=
      continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id))
    refine (hcont3.intervalIntegrable 0 Real.pi).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with r hr
    have hr0 : r ≠ 0 := by simpa using hr
    rw [sinc_of_ne_zero (mul_ne_zero (by norm_num) hr0)]
    field_simp [hr0]
  have hfun : (fun r : ℝ ↦ (Real.sin r) ^ 3 / r) =
      fun r : ℝ ↦ (3 / 4 : ℝ) * (Real.sin r / r) - (1 / 4 : ℝ) * (Real.sin (3 * r) / r) := by
    funext r
    have hsin3 : Real.sin (3 * r) = 3 * Real.sin r - 4 * (Real.sin r) ^ 3 := Real.sin_three_mul r
    calc
      (Real.sin r) ^ 3 / r
        = (3 * Real.sin r - (3 * Real.sin r - 4 * (Real.sin r) ^ 3)) / 4 / r := by ring
      _ = (3 / 4 : ℝ) * (Real.sin r / r) - (1 / 4 : ℝ) * (Real.sin (3 * r) / r) := by
          rw [← hsin3]; ring
  have h3pi : ∫ r in (0 : ℝ)..Real.pi, Real.sin (3 * r) / r = Real.sineIntegral (3 * Real.pi) := by
    rw [Real.sineIntegral_eq_integral_sin_div]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi)
      (fun t : ℝ ↦ Real.sin t / t) (by norm_num : (3 : ℝ) ≠ 0)
    simp only [mul_zero, smul_eq_mul] at hcomp
    have h1 : ∫ t in (0 : ℝ)..(3 * Real.pi), Real.sin t / t =
        3 * ∫ r in (0 : ℝ)..Real.pi, Real.sin (3 * r) / (3 * r) := by
      rw [hcomp, ← mul_assoc]; norm_num
    rw [h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le pi_pos.le] at hr
    field_simp [hr.1.ne']
  rw [hfun, intervalIntegral.integral_sub (hint1.const_mul _) (hint3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← Real.sineIntegral_eq_integral_sin_div, h3pi]
  ring

/-- Positivity $3\,\mathrm{Si}(\pi) - \mathrm{Si}(3\pi) > 0$ ensuring non-vanishing denominators in
$d = 3$ (Eqs. (55), (58)). -/
theorem three_mul_sineIntegral_pi_sub_pos :
    0 < 3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi) := by
  have hint : 0 < ∫ r in (0 : ℝ)..Real.pi, (Real.sin r) ^ 3 / r := by
    have hcongr : ∫ r in (0 : ℝ)..Real.pi, (Real.sin r) ^ 3 / r =
        ∫ r in (0 : ℝ)..Real.pi, sinc r * (Real.sin r) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le pi_pos.le] at hr
      rw [sinc_of_ne_zero hr.1.ne']; ring
    rw [hcongr]
    refine intervalIntegral.integral_pos pi_pos
      (continuous_sinc.mul (continuous_sin.pow 2)).continuousOn (fun r hr ↦ ?_)
      ⟨Real.pi / 2, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
    · rw [sinc_of_ne_zero hr.1.ne']
      have hsin_nn : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le hr.2
      positivity [hr.1]
    · rw [sinc_of_ne_zero pi_div_two_pos.ne', sin_pi_div_two]
      positivity [pi_pos]
  rw [integral_sin_cube_div_eq_sineIntegral] at hint
  linarith

private lemma integral_rpow_mul_besselProfile_three :
    ∫ r in (0 : ℝ)..(besselSteadyRadius 3), r ^ (3 - 1) * besselProfile 3 r =
      Real.sqrt (2 / Real.pi) * Real.pi := by
  rw [besselSteadyRadius_three]
  have hcongr : ∫ r in (0 : ℝ)..Real.pi, r ^ (3 - 1) * besselProfile 3 r =
      ∫ r in (0 : ℝ)..Real.pi, Real.sqrt (2 / Real.pi) * (r * Real.sin r) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le pi_pos.le] at hr
    rw [besselProfile_three_eq_sin_div hr.1]
    have hr0 : r ≠ 0 := hr.1.ne'
    calc
      r ^ (3 - 1) * (Real.sqrt (2 / Real.pi) * (Real.sin r / r))
        = Real.sqrt (2 / Real.pi) * (r ^ 2 * (Real.sin r / r)) := by ring
      _ = Real.sqrt (2 / Real.pi) * (r * Real.sin r) := by field_simp [hr0]
  have hftc : ∫ r in (0 : ℝ)..Real.pi, r * Real.sin r = Real.pi := by
    have hd : ∀ r ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (r * Real.sin r) r := by
      intro r _
      refine ((hasDerivAt_sin r).sub ((hasDerivAt_id r).mul (hasDerivAt_cos r))).congr_deriv ?_
      simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul continuous_sin).intervalIntegrable 0 Real.pi),
      sin_pi, cos_pi, sin_zero]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, hftc]

private lemma integral_rpow_mul_besselProfile_cube_three :
    ∫ r in (0 : ℝ)..(besselSteadyRadius 3), r ^ (3 - 1) * (besselProfile 3 r) ^ 3 =
      (Real.sqrt (2 / Real.pi)) ^ 3 *
        ((3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) / 4) := by
  rw [besselSteadyRadius_three]
  have hcongr : ∫ r in (0 : ℝ)..Real.pi, r ^ (3 - 1) * (besselProfile 3 r) ^ 3 =
      ∫ r in (0 : ℝ)..Real.pi, (Real.sqrt (2 / Real.pi)) ^ 3 * ((Real.sin r) ^ 3 / r) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le pi_pos.le] at hr
    rw [besselProfile_three_eq_sin_div hr.1, mul_pow]
    have hr0 : r ≠ 0 := hr.1.ne'
    calc
      r ^ (3 - 1) * ((Real.sqrt (2 / Real.pi)) ^ 3 * (Real.sin r / r) ^ 3)
        = (Real.sqrt (2 / Real.pi)) ^ 3 * (r ^ 2 * (Real.sin r / r) ^ 3) := by ring
      _ = (Real.sqrt (2 / Real.pi)) ^ 3 * ((Real.sin r) ^ 3 / r) := by field_simp [hr0]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_cube_div_eq_sineIntegral]

/-- In $d = 3$, $p_0^2 = \frac{4\pi}{3\,\mathrm{Si}(\pi) - \mathrm{Si}(3\pi)}$ (Eq. (55)). -/
theorem nearSteadyAmplitudeSq_three :
    nearSteadyAmplitudeSq 3 =
      4 * Real.pi / (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) := by
  rw [nearSteadyAmplitudeSq_def, integral_rpow_mul_besselProfile_three,
    integral_rpow_mul_besselProfile_cube_three]
  norm_num only [Nat.cast_ofNat]
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by ring,
    Gamma_add_one (by norm_num), Gamma_one_half_eq]
  have hsq : Real.sqrt (2 / Real.pi) ≠ 0 := (sqrt_pos.mpr (div_pos two_pos pi_pos)).ne'
  have hsi : 3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi) ≠ 0 :=
    three_mul_sineIntegral_pi_sub_pos.ne'
  have hsq3 : (Real.sqrt (2 / Real.pi)) ^ 3 = (2 / Real.pi) * Real.sqrt (2 / Real.pi) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq_sqrt (div_nonneg two_pos.le pi_pos.le)]
  rw [hsq3, mul_pow, sq_sqrt pi_pos.le]
  field_simp [pi_ne_zero, hsq, hsi]

/-- In $d = 3$, $\alpha_3 = \frac{1}{\pi [3\,\mathrm{Si}(\pi) - \mathrm{Si}(3\pi)]}$
(Eq. (58)). -/
theorem nearSteadyCurvature_three :
    nearSteadyCurvature 3 =
      1 / (Real.pi * (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi))) := by
  rw [nearSteadyCurvature_def, integral_rpow_mul_besselProfile_three,
    integral_rpow_mul_besselProfile_cube_three,
    deriv_besselProfile (besselSteadyRadius_pos (by decide)), besselSteadyRadius_three,
    besselSecondProfile_three_eq_neg_cos_div pi_pos, cos_pi]
  have hJ32 : Real.besselJ (3 / 2) Real.pi = Real.sqrt (2 / Real.pi) / Real.sqrt Real.pi := by
    have hrec := Real.two_mul_self_mul_besselJ (1 / 2) Real.pi
    norm_num only at hrec
    rw [neg_div', besselJ_neg_one_half pi_pos, besselJ_one_half pi_pos, sin_pi, cos_pi] at hrec
    rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 2)] at hrec ⊢
    rw [sqrt_mul pi_pos.le] at hrec
    have hpi_sq : Real.sqrt Real.pi ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp [pi_ne_zero, hpi_sq] at hrec ⊢
    rw [sq_sqrt pi_pos.le] at hrec ⊢
    have h0 : Real.pi * (-Real.sqrt 2 + Real.pi * Real.besselJ (3 / 2) Real.pi) = 0 := by linarith
    have h1 : -Real.sqrt 2 + Real.pi * Real.besselJ (3 / 2) Real.pi = 0 :=
      (mul_eq_zero.mp h0).resolve_left pi_ne_zero
    linarith
  have hsq3 : (Real.sqrt (2 / Real.pi)) ^ 3 = (2 / Real.pi) * Real.sqrt (2 / Real.pi) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq_sqrt (div_nonneg two_pos.le pi_pos.le)]
  rw [hsq3]
  norm_num only [Nat.cast_ofNat]
  rw [hJ32, ← sqrt_eq_rpow, sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have hpi_sq : Real.sqrt Real.pi ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h2_sq : Real.sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have hsi : 3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi) ≠ 0 :=
    three_mul_sineIntegral_pi_sub_pos.ne'
  field_simp [pi_ne_zero, hpi_sq, h2_sq, hsi]
  rw [sq_sqrt two_pos.le, sq_sqrt pi_pos.le]; ring

/-! ### Perturbative $\sqrt{\lambda}$-Expansion of Eqs. (27)--(28)
(Eqs. (41), (42), (43)--(46)) -/

private lemma radialLaplacian_eq_of_eventuallyEq {d : ℕ} {f g : ℝ → ℝ} {r : ℝ}
    (h : f =ᶠ[𝓝 r] g) : radialLaplacian d f r = radialLaplacian d g r := by
  rw [radialLaplacian_def, radialLaplacian_def, h.deriv_eq, h.deriv.deriv_eq]

private lemma radialLaplacian_linearComb3 {d : ℕ} (a b c : ℝ) {f g h : ℝ → ℝ} {r : ℝ}
    (hf1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ f y) (hf2 : DifferentiableAt ℝ (deriv f) r)
    (hg1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ g y) (hg2 : DifferentiableAt ℝ (deriv g) r)
    (hh1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ h y) (hh2 : DifferentiableAt ℝ (deriv h) r) :
    radialLaplacian d (fun y ↦ a * f y + b * g y + c * h y) r =
      a * radialLaplacian d f r + b * radialLaplacian d g r + c * radialLaplacian d h r := by
  have hev : deriv (fun y ↦ a * f y + b * g y + c * h y) =ᶠ[𝓝 r]
      fun y ↦ a * deriv f y + b * deriv g y + c * deriv h y := by
    filter_upwards [hf1, hg1, hh1] with y hfy hgy hhy
    exact (((hfy.hasDerivAt.const_mul a).add (hgy.hasDerivAt.const_mul b)).add
      (hhy.hasDerivAt.const_mul c)).deriv
  have hd2 : deriv (deriv (fun y ↦ a * f y + b * g y + c * h y)) r =
      a * deriv (deriv f) r + b * deriv (deriv g) r + c * deriv (deriv h) r := by
    rw [hev.deriv_eq]
    exact (((hf2.hasDerivAt.const_mul a).add (hg2.hasDerivAt.const_mul b)).add
      (hh2.hasDerivAt.const_mul c)).deriv
  simp only [radialLaplacian_def, hev.self_of_nhds, hd2]; ring

/-- Exact $\sqrt{\lambda}$-polynomial decomposition of the Cole--Hopf $P$-operator
(Eq. (28)) under the near-steady ansatz
$P(x) = \sqrt{\lambda}\,[P_0(x) + \sqrt{\lambda}\,P_1(x) + \lambda R_P(x)]$ (Eq. (41)). -/
theorem radialLaplacian_nearSteady_expansion_P {d : ℕ}
    {P₀ P₁ R_P : ℝ → ℝ} {lam r : ℝ} (hlam : 0 ≤ lam)
    (hP₀1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ P₀ y) (hP₀2 : DifferentiableAt ℝ (deriv P₀) r)
    (hP₁1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ P₁ y) (hP₁2 : DifferentiableAt ℝ (deriv P₁) r)
    (hR1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ R_P y) (hR2 : DifferentiableAt ℝ (deriv R_P) r) :
    let s := Real.sqrt lam
    let P : ℝ → ℝ := fun x ↦ s * (P₀ x + s * P₁ x + lam * R_P x)
    radialLaplacian d P r + (P r + 1) * (P r + lam) =
      s * (radialLaplacian d P₀ r + P₀ r) +
      lam * (radialLaplacian d P₁ r + P₁ r + (1 + P₀ r ^ 2)) +
      (s * lam) * (radialLaplacian d R_P r + R_P r + 2 * P₀ r * P₁ r + P₀ r +
        s * (P₁ r ^ 2 + 2 * P₀ r * R_P r + P₁ r) +
        lam * (2 * P₁ r * R_P r + R_P r) + (s * lam) * R_P r ^ 2) := by
  intro s P
  have hs_sq : s ^ 2 = lam := Real.sq_sqrt hlam
  rw [show P = fun x ↦ s * P₀ x + lam * P₁ x + (s * lam) * R_P x by
      funext x; dsimp only [P]; rw [← hs_sq]; ring,
    radialLaplacian_linearComb3 s lam (s * lam) hP₀1 hP₀2 hP₁1 hP₁2 hR1 hR2, ← hs_sq]
  ring

/-- Exact $\sqrt{\lambda}$-polynomial decomposition of the Cole--Hopf $Q$-operator
(Eq. (27)) under the near-steady ansatz (Eqs. (41), (42)). -/
theorem radialLaplacian_nearSteady_expansion_Q {d : ℕ}
    {P₀ P₁ R_P Q₀ Q₁ R_Q : ℝ → ℝ} {lam r : ℝ} (hlam : 0 ≤ lam)
    (hQ₀1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ Q₀ y) (hQ₀2 : DifferentiableAt ℝ (deriv Q₀) r)
    (hQ₁1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ Q₁ y) (hQ₁2 : DifferentiableAt ℝ (deriv Q₁) r)
    (hR1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ R_Q y) (hR2 : DifferentiableAt ℝ (deriv R_Q) r) :
    let s := Real.sqrt lam
    let P : ℝ → ℝ := fun x ↦ s * (P₀ x + s * P₁ x + lam * R_P x)
    let Q : ℝ → ℝ := fun x ↦ Q₀ x + s * Q₁ x + lam * R_Q x
    radialLaplacian d Q r + (2 * P r + 1 + lam) * Q r =
      (radialLaplacian d Q₀ r + Q₀ r) +
      s * (radialLaplacian d Q₁ r + Q₁ r + 2 * P₀ r * Q₀ r) +
      lam * (radialLaplacian d R_Q r + R_Q r + 2 * P₀ r * Q₁ r + 2 * P₁ r * Q₀ r + Q₀ r +
        s * (2 * P₀ r * R_Q r + 2 * P₁ r * Q₁ r + 2 * R_P r * Q₀ r + Q₁ r) +
        lam * (2 * P₁ r * R_Q r + 2 * R_P r * Q₁ r + R_Q r) +
        (s * lam) * (2 * R_P r * R_Q r)) := by
  intro s P Q
  have hs_sq : s ^ 2 = lam := Real.sq_sqrt hlam
  rw [show Q = fun x ↦ 1 * Q₀ x + s * Q₁ x + lam * R_Q x by funext x; dsimp only [Q]; ring,
    radialLaplacian_linearComb3 1 s lam hQ₀1 hQ₀2 hQ₁1 hQ₁2 hR1 hR2]
  dsimp only [P]; rw [← hs_sq]; ring

private abbrev BddGT (f : ℝ → ℝ) : Prop := ∃ C, ∀ᶠ x in 𝓝[>] (0 : ℝ), |f x| ≤ C
private lemma bddGT_c (c : ℝ) : BddGT (fun _ ↦ c) := ⟨|c|, Eventually.of_forall fun _ ↦ le_rfl⟩
private lemma bddGT_add {f g : ℝ → ℝ} (hf : BddGT f) (hg : BddGT g) :
    BddGT (fun x ↦ f x + g x) :=
  ⟨hf.choose + hg.choose, (hf.choose_spec.and hg.choose_spec).mono fun _ ⟨h1, h2⟩ ↦
    (abs_add_le _ _).trans (add_le_add h1 h2)⟩
private lemma bddGT_mul {f g : ℝ → ℝ} (hf : BddGT f) (hg : BddGT g) :
    BddGT (fun x ↦ f x * g x) :=
  ⟨|hf.choose| * |hg.choose|, (hf.choose_spec.and hg.choose_spec).mono fun _ ⟨h1, h2⟩ ↦ by
    rw [abs_mul]; exact mul_le_mul (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)⟩
private lemma bddGT_id : BddGT id :=
  ⟨1, eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun _ ⟨_, h1⟩ ↦
    abs_le.mpr ⟨by dsimp; linarith, h1.le⟩⟩
private lemma bddGT_sqrt : BddGT Real.sqrt :=
  ⟨1, eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun x ⟨_, h1⟩ ↦
    abs_le.mpr ⟨by linarith [sqrt_nonneg x], Real.sqrt_le_one.mpr h1.le⟩⟩

private lemma nhdsGT_extract_two_coeffs {A B : ℝ} {rem : ℝ → ℝ} (hrem : BddGT rem)
    (heq : ∀ᶠ lam in 𝓝[>] (0 : ℝ), A + Real.sqrt lam * B + lam * rem lam = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨K, hK⟩ := hrem
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
    continuous_sqrt.continuousWithinAt.tendsto.trans (by rw [sqrt_zero])
  have hl : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmul : ∀ {g : ℝ → ℝ}, Tendsto g (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun x ↦ g x * rem x) (𝓝[>] 0) (𝓝 0) := fun hg ↦
    squeeze_zero_norm' (hK.mono fun _ h ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (abs_nonneg _))
      ((hg.norm.mul_const |K|).trans (by rw [norm_zero, zero_mul]))
  have h01 := ((tendsto_const_nhds (x := A)).add ((hs.mul_const B).trans (by rw [zero_mul]))).add
    (hmul hl)
  rw [add_zero, add_zero] at h01
  have hA : A = 0 := (tendsto_const_nhds_iff (c := (0 : ℝ)).mp (h01.congr' heq)).symm
  have hdiv : ∀ᶠ x in 𝓝[>] (0 : ℝ), B + Real.sqrt x * rem x = 0 := by
    filter_upwards [eventually_mem_nhdsWithin, heq] with x hx he
    rw [hA, zero_add] at he
    exact (mul_eq_zero.mp (by
      rw [mul_add, ← mul_assoc, Real.mul_self_sqrt hx.le]; exact he)).resolve_left
      (sqrt_pos.mpr hx).ne'
  have h02 := (tendsto_const_nhds (x := B)).add (hmul hs)
  rw [add_zero] at h02
  exact ⟨hA, (tendsto_const_nhds_iff (c := (0 : ℝ)).mp (h02.congr' hdiv)).symm⟩

section
local infixl:65 " +ᵇ " => bddGT_add
local infixl:70 " *ᵇ " => bddGT_mul

/-- Coefficient extraction ($\lambda \to 0^+$) deriving Eqs. (43), (45) from
Eq. (28) under the $\sqrt{\lambda}$-expansion (41). -/
theorem nearSteady_momentum_hierarchy_of_expansion {d : ℕ}
    {P_lam R_P : ℝ → ℝ → ℝ} {P₀ P₁ : ℝ → ℝ} {r : ℝ}
    (hP₀1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ P₀ y) (hP₀2 : DifferentiableAt ℝ (deriv P₀) r)
    (hP₁1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ P₁ y) (hP₁2 : DifferentiableAt ℝ (deriv P₁) r)
    (hloc : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      P_lam lam =ᶠ[𝓝 r] fun x ↦
        Real.sqrt lam * (P₀ x + Real.sqrt lam * P₁ x + lam * R_P lam x))
    (hR1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ (R_P lam) y)
    (hR2 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (deriv (R_P lam)) r)
    (hsol : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      radialLaplacian d (P_lam lam) r + (P_lam lam r + 1) * (P_lam lam r + lam) = 0)
    (hbdd : ∃ C : ℝ, ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      |R_P lam r| ≤ C ∧ |radialLaplacian d (R_P lam) r| ≤ C) :
    radialLaplacian d P₀ r + P₀ r = 0 ∧
      radialLaplacian d P₁ r + P₁ r = -(1 + P₀ r ^ 2) := by
  obtain ⟨C, hC⟩ := hbdd
  have hR : BddGT (fun lam ↦ R_P lam r) := ⟨C, hC.mono fun _ h ↦ h.1⟩
  have hL : BddGT (fun lam ↦ radialLaplacian d (R_P lam) r) := ⟨C, hC.mono fun _ h ↦ h.2⟩
  let rem : ℝ → ℝ := fun lam ↦
    radialLaplacian d (R_P lam) r + R_P lam r + 2 * P₀ r * P₁ r + P₀ r +
      Real.sqrt lam * (P₁ r ^ 2 + 2 * P₀ r * R_P lam r + P₁ r) +
      lam * (2 * P₁ r * R_P lam r + R_P lam r) + (Real.sqrt lam * lam) * (R_P lam r * R_P lam r)
  have hrem : BddGT rem := hL +ᵇ hR +ᵇ bddGT_c _ +ᵇ bddGT_c _ +ᵇ
    bddGT_sqrt *ᵇ (bddGT_c _ +ᵇ bddGT_c _ *ᵇ hR +ᵇ bddGT_c _) +ᵇ
    bddGT_id *ᵇ (bddGT_c _ *ᵇ hR +ᵇ hR) +ᵇ (bddGT_sqrt *ᵇ bddGT_id) *ᵇ (hR *ᵇ hR)
  have hdiv : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (radialLaplacian d P₀ r + P₀ r) +
      Real.sqrt lam * (radialLaplacian d P₁ r + P₁ r + (1 + P₀ r ^ 2)) + lam * rem lam = 0 := by
    filter_upwards [eventually_mem_nhdsWithin, hloc, hR1, hR2, hsol]
      with lam hlam_pos hPloc hR1l hR2l hsoll
    rw [radialLaplacian_eq_of_eventuallyEq hPloc, hPloc.self_of_nhds] at hsoll
    have he := radialLaplacian_nearSteady_expansion_P (d := d) hlam_pos.le
      hP₀1 hP₀2 hP₁1 hP₁2 hR1l hR2l
    dsimp only at he
    have he' : Real.sqrt lam * ((radialLaplacian d P₀ r + P₀ r) +
        Real.sqrt lam * (radialLaplacian d P₁ r + P₁ r + (1 + P₀ r ^ 2)) + lam * rem lam) = 0 := by
      have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam_pos.le
      rw [← hsoll, he]; dsimp only [rem]
      linear_combination (radialLaplacian d P₁ r + P₁ r + (1 + P₀ r ^ 2)) * hsq
    exact (mul_eq_zero.mp he').resolve_left (sqrt_pos.mpr hlam_pos).ne'
  rcases nhdsGT_extract_two_coeffs hrem hdiv with ⟨h0, h1⟩; exact ⟨h0, by linarith⟩

/-- Coefficient extraction ($\lambda \to 0^+$) deriving Eqs. (44), (46) from
Eq. (27) under the $\sqrt{\lambda}$-expansion (41)--(42). -/
theorem nearSteady_density_hierarchy_of_expansion {d : ℕ}
    {P_lam R_P Q_lam R_Q : ℝ → ℝ → ℝ} {P₀ P₁ Q₀ Q₁ : ℝ → ℝ} {r : ℝ}
    (hQ₀1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ Q₀ y) (hQ₀2 : DifferentiableAt ℝ (deriv Q₀) r)
    (hQ₁1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ Q₁ y) (hQ₁2 : DifferentiableAt ℝ (deriv Q₁) r)
    (hPloc : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      P_lam lam =ᶠ[𝓝 r] fun x ↦
        Real.sqrt lam * (P₀ x + Real.sqrt lam * P₁ x + lam * R_P lam x))
    (hQloc : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      Q_lam lam =ᶠ[𝓝 r] fun x ↦ Q₀ x + Real.sqrt lam * Q₁ x + lam * R_Q lam x)
    (hRQ1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ (R_Q lam) y)
    (hRQ2 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (deriv (R_Q lam)) r)
    (hsol : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      radialLaplacian d (Q_lam lam) r + (2 * P_lam lam r + 1 + lam) * Q_lam lam r = 0)
    (hbdd : ∃ C : ℝ, ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      |R_P lam r| ≤ C ∧ |R_Q lam r| ≤ C ∧ |radialLaplacian d (R_Q lam) r| ≤ C) :
    radialLaplacian d Q₀ r + Q₀ r = 0 ∧
      radialLaplacian d Q₁ r + Q₁ r = -2 * P₀ r * Q₀ r := by
  obtain ⟨C, hC⟩ := hbdd
  have hRP : BddGT (fun lam ↦ R_P lam r) := ⟨C, hC.mono fun _ h ↦ h.1⟩
  have hRQ : BddGT (fun lam ↦ R_Q lam r) := ⟨C, hC.mono fun _ h ↦ h.2.1⟩
  have hL : BddGT (fun lam ↦ radialLaplacian d (R_Q lam) r) := ⟨C, hC.mono fun _ h ↦ h.2.2⟩
  let rem : ℝ → ℝ := fun lam ↦
    radialLaplacian d (R_Q lam) r + R_Q lam r + 2 * P₀ r * Q₁ r + 2 * P₁ r * Q₀ r + Q₀ r +
      Real.sqrt lam * (2 * P₀ r * R_Q lam r + 2 * P₁ r * Q₁ r + 2 * R_P lam r * Q₀ r + Q₁ r) +
      lam * (2 * P₁ r * R_Q lam r + 2 * R_P lam r * Q₁ r + R_Q lam r) +
      (Real.sqrt lam * lam) * (2 * R_P lam r * R_Q lam r)
  have hrem : BddGT rem := hL +ᵇ hRQ +ᵇ bddGT_c _ +ᵇ bddGT_c _ +ᵇ bddGT_c _ +ᵇ
    bddGT_sqrt *ᵇ (bddGT_c _ *ᵇ hRQ +ᵇ bddGT_c _ +ᵇ bddGT_c _ *ᵇ hRP *ᵇ bddGT_c _ +ᵇ
      bddGT_c _) +ᵇ bddGT_id *ᵇ (bddGT_c _ *ᵇ hRQ +ᵇ bddGT_c _ *ᵇ hRP *ᵇ bddGT_c _ +ᵇ hRQ) +ᵇ
    (bddGT_sqrt *ᵇ bddGT_id) *ᵇ (bddGT_c _ *ᵇ hRP *ᵇ hRQ)
  have hexp : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (radialLaplacian d Q₀ r + Q₀ r) +
      Real.sqrt lam * (radialLaplacian d Q₁ r + Q₁ r + 2 * P₀ r * Q₀ r) + lam * rem lam = 0 := by
    filter_upwards [eventually_mem_nhdsWithin, hPloc, hQloc, hRQ1, hRQ2, hsol]
      with lam hlam_pos hPl hQl hRQ1l hRQ2l hsoll
    rw [radialLaplacian_eq_of_eventuallyEq hQl, hQl.self_of_nhds, hPl.self_of_nhds] at hsoll
    have he := radialLaplacian_nearSteady_expansion_Q (d := d) (P₀ := P₀) (P₁ := P₁)
      (R_P := R_P lam) hlam_pos.le hQ₀1 hQ₀2 hQ₁1 hQ₁2 hRQ1l hRQ2l
    dsimp only at he; rw [← he]; exact hsoll
  rcases nhdsGT_extract_two_coeffs hrem hexp with ⟨h0, h1⟩; exact ⟨h0, by linarith⟩
end

/-! ### Rigorous Decimal Enclosures for $d = 2$ and $d = 3$ (`p02`, `p03`, `alpha3`) -/

/-- Rigorous decimal enclosure $3.23787 < p_0^2 < 3.23788$ in $d = 3$ (Eq. (55)). -/
theorem nearSteadyAmplitudeSq_three_bounds :
    (323787 / 100000 : ℝ) < nearSteadyAmplitudeSq 3 ∧
      nearSteadyAmplitudeSq 3 < (323788 / 100000 : ℝ) := by
  rw [nearSteadyAmplitudeSq_three]
  have hsi_pos := three_mul_sineIntegral_pi_sub_pos
  rw [lt_div_iff₀ hsi_pos, div_lt_iff₀ hsi_pos]
  exact ⟨by nlinarith [three_mul_sineIntegral_pi_sub_bounds, Real.pi_gt_d20],
    by nlinarith [three_mul_sineIntegral_pi_sub_bounds, Real.pi_lt_d20]⟩

/-- Rigorous decimal enclosure $0.08201 < \alpha_3 < 0.08202$ in $d = 3$ (Eq. (58)). -/
theorem nearSteadyCurvature_three_bounds :
    (8201 / 100000 : ℝ) < nearSteadyCurvature 3 ∧
      nearSteadyCurvature 3 < (8202 / 100000 : ℝ) := by
  rw [nearSteadyCurvature_three]
  have hden_pos := mul_pos pi_pos three_mul_sineIntegral_pi_sub_pos
  have hden : (12192675 / 1000000 : ℝ) <
      Real.pi * (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) ∧
      Real.pi * (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) <
      (12192677 / 1000000 : ℝ) :=
    ⟨by nlinarith [three_mul_sineIntegral_pi_sub_bounds, Real.pi_gt_d20],
     by nlinarith [three_mul_sineIntegral_pi_sub_bounds, Real.pi_lt_d20]⟩
  rw [lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos]; constructor <;> nlinarith

/-- Rigorous decimal enclosure $2.21500 < p_0^2 < 2.21501$ in $d = 2$ with rounding check
$|p_0^2 - 2.21501| < 10^{-5}$ (Eq. (54)). -/
theorem nearSteadyAmplitudeSq_two_bounds :
    (221500 / 100000 : ℝ) < nearSteadyAmplitudeSq 2 ∧
      nearSteadyAmplitudeSq 2 < (221501 / 100000 : ℝ) ∧
      |nearSteadyAmplitudeSq 2 - (221501 / 100000 : ℝ)| < (1 / 100000 : ℝ) := by
  rw [nearSteadyAmplitudeSq_def]
  have h3 := integral_rpow_mul_besselProfile_cube_two_bounds
  have h3_pos : 0 < ∫ r in (0 : ℝ)..(besselSteadyRadius 2),
      r ^ (2 - 1) * (besselProfile 2 r) ^ 3 := by linarith
  rw [show (2 : ℝ) ^ (((2 : ℕ) : ℝ) - 2) * (Real.Gamma (((2 : ℕ) : ℝ) / 2)) ^ 2 = 1 by
    norm_num [Gamma_one], one_mul]
  refine ⟨(lt_div_iff₀ h3_pos).mpr (by nlinarith [integral_rpow_mul_besselProfile_two_bounds]),
    (div_lt_iff₀ h3_pos).mpr (by nlinarith [integral_rpow_mul_besselProfile_two_bounds]), ?_⟩
  rw [abs_lt]; constructor <;> [rw [lt_sub_iff_add_lt, lt_div_iff₀ h3_pos];
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h3_pos]] <;>
    nlinarith [integral_rpow_mul_besselProfile_two_bounds]

/-- Rigorous decimal enclosure $0.14924 < \alpha_2 < 0.14925$ in $d = 2$ (Sec. III.A). -/
theorem nearSteadyCurvature_two_bounds :
    (14924 / 100000 : ℝ) < nearSteadyCurvature 2 ∧
      nearSteadyCurvature 2 < (14925 / 100000 : ℝ) := by
  rw [nearSteadyCurvature_def, deriv_besselProfile (besselSteadyRadius_pos (by decide)),
    besselSecondProfile_two_eq_besselY0]
  norm_num only [Nat.cast_ofNat, rpow_zero, div_one, neg_sq]
  have hnum : (2695136 / 10000000 : ℝ) < (Real.besselJ 1 (besselSteadyRadius 2)) ^ 2 ∧
      (Real.besselJ 1 (besselSteadyRadius 2)) ^ 2 < (2695147 / 10000000 : ℝ) := by
    constructor <;> nlinarith [besselJ_one_besselSteadyRadius_two_bounds]
  have hpiY : (1601967 / 1000000 : ℝ) < Real.pi * Real.besselY 0 (besselSteadyRadius 2) ∧
      Real.pi * Real.besselY 0 (besselSteadyRadius 2) < (1601983 / 1000000 : ℝ) :=
    ⟨by nlinarith [Real.pi_gt_d20, besselY_zero_besselSteadyRadius_two_bounds],
     by nlinarith [Real.pi_lt_d20, besselY_zero_besselSteadyRadius_two_bounds]⟩
  have hpiY2 : (2566298 / 1000000 : ℝ) < (Real.pi * Real.besselY 0 (besselSteadyRadius 2)) ^ 2 ∧
      (Real.pi * Real.besselY 0 (besselSteadyRadius 2)) ^ 2 < (2566350 / 1000000 : ℝ) := by
    constructor <;> nlinarith
  set I1 := ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * besselProfile 2 r
  set I3 := ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * (besselProfile 2 r) ^ 3
  set D := (Real.pi * Real.besselY 0 (besselSteadyRadius 2)) ^ 2 * I1 * I3
  have h1 := integral_rpow_mul_besselProfile_two_bounds
  have h3 := integral_rpow_mul_besselProfile_cube_two_bounds
  have hI13 : (703677 / 1000000 : ℝ) < I1 * I3 ∧ I1 * I3 < (703679 / 1000000 : ℝ) := by
    constructor <;> nlinarith
  have hD : (1805845 / 1000000 : ℝ) < D ∧ D < (1805887 / 1000000 : ℝ) := by
    dsimp [D]; rw [mul_assoc]; constructor <;> nlinarith
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith),
    (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩
end Papers.arxiv_2012_12096
end
