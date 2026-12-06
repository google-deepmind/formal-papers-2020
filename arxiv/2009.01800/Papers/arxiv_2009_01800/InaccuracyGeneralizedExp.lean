module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Daneshi, A. Nezakati, S. Tahmasebi, M.
   Longobardi, "Inaccuracy measures for concomitants of GOS in Morgenstern family",
   arXiv:2009.01800 (v1), https://arxiv.org/abs/2009.01800. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_01800.Inaccuracy
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Kerridge Inaccuracy for the Morgenstern Type Bivariate Generalized Exponential Distribution

This module formalizes Example 4 of Section 2 of S. Daneshi, A. Nezakati, S. Tahmasebi, and
M. Longobardi, *Inaccuracy measures for concomitants of generalized order statistics in
Morgenstern family* (`arXiv:2009.01800v1`):

- Generalized exponential CDF `geCdf`, density `gePDF`, derivative relation `hasDerivAt_geCdf`,
  density normalization `integral_gePDF_eq_one`, and joint MTBGED CDF identity `fgmJointCdf_geCdf`.
- Digamma combinations `geB` ($B(\lambda) = \psi(\lambda + 1) - \psi(1)$) and `geD`
  ($D(\lambda) = B(2\lambda) - B(\lambda)$), with strict positivity
  `two_mul_geD_sub_pos` ($2 D(\lambda) - (\lambda - 1)/\lambda > 0$ for all $\lambda > 0$).
- Exact Shannon entropy `ge_shannonEntropy`, order-statistic concomitant inaccuracy
  `ge_orderStat_inaccuracy` (Eq. (12)), extreme difference $Q_{\alpha,\lambda}(n)$, and its
  sign trichotomy.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_01800

open Filter MeasureTheory Set Topology

/-! ### Private helpers -/

private lemma mul_const_ratio_pos {c α : ℝ} {n : ℕ} (hc : 0 < c) (hα : 0 < α) (hn : 1 < n) :
    0 < c * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact mul_pos (mul_pos hc hα) (div_pos (by linarith) (by linarith))

private lemma mul_const_ratio_neg {c α : ℝ} {n : ℕ} (hc : 0 < c) (hα : α < 0) (hn : 1 < n) :
    c * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) < 0 := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : 0 < ((n : ℝ) - 1) / ((n : ℝ) + 1) := div_pos (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hα) hdiv

private lemma mul_const_ratio_zero {c α : ℝ} {n : ℕ} (h : n = 1 ∨ α = 0) :
    c * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) = 0 := by
  rcases h with rfl | rfl <;> simp

private lemma integral_Ioi_exp_weighted {r a b : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ (r * Real.exp (-(r * y))) * (a + b * y)) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), (r * Real.exp (-(r * y))) * (a + b * y) = a + b * r⁻¹ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hint_id : Integrable (fun y : ℝ ↦ y) (ProbabilityTheory.expMeasure r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hr 1
  have hint_lin : Integrable (fun y : ℝ ↦ a + b * y) (ProbabilityTheory.expMeasure r) :=
    (integrable_const a).add (hint_id.const_mul b)
  constructor
  · have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun y : ℝ ↦ a + b * y)).mp hint_lin
    simpa only [smul_eq_mul] using h
  · have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun y : ℝ ↦ a + b * y)
    simp only [smul_eq_mul] at h
    rw [← h, integral_add (integrable_const a) (hint_id.const_mul b),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      TauCeti.Probability.integral_id_expMeasure hr]

private lemma integral_Ioo_log_eq_neg_one :
    ∫ u in Set.Ioo (0 : ℝ) 1, Real.log u = -1 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_log]
  norm_num

/-! ### Generalized Exponential CDF, Density, and Digamma Functions -/

/-- CDF $F_Y(y) = (1 - e^{-\theta_2 y})^\lambda$ on $y > 0$ (and $0$ for $y \le 0$) of the
generalized exponential distribution $\mathrm{GE}(\lambda, \theta_2)$. -/
noncomputable def geCdf (lam θ₂ y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else (1 - Real.exp (-(θ₂ * y))) ^ lam

/-- Function-level unfolding of `geCdf`. -/
theorem geCdf_def (lam θ₂ : ℝ) :
    geCdf lam θ₂ = fun y ↦ if y ≤ 0 then 0 else (1 - Real.exp (-(θ₂ * y))) ^ lam :=
  (rfl)

/-- `geCdf` vanishes on $(-\infty, 0]$. -/
@[simp]
theorem geCdf_of_nonpos {lam θ₂ y : ℝ} (hy : y ≤ 0) : geCdf lam θ₂ y = 0 := by
  simp [geCdf, hy]

/-- Evaluation of `geCdf` on $(0, \infty)$. -/
@[simp]
theorem geCdf_of_pos {lam θ₂ y : ℝ} (hy : 0 < y) :
    geCdf lam θ₂ y = (1 - Real.exp (-(θ₂ * y))) ^ lam := by
  simp [geCdf, not_le.mpr hy]

/-- PDF $f_Y(y) = \lambda \theta_2 e^{-\theta_2 y} (1 - e^{-\theta_2 y})^{\lambda - 1}$ on
$y > 0$ (and $0$ for $y \le 0$) of the generalized exponential distribution
$\mathrm{GE}(\lambda, \theta_2)$. -/
noncomputable def gePDF (lam θ₂ y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else
    lam * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (lam - 1)

/-- Function-level unfolding of `gePDF`. -/
theorem gePDF_def (lam θ₂ : ℝ) :
    gePDF lam θ₂ = fun y ↦ if y ≤ 0 then 0 else
      lam * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (lam - 1) :=
  (rfl)

/-- `gePDF` vanishes on $(-\infty, 0]$. -/
@[simp]
theorem gePDF_of_nonpos {lam θ₂ y : ℝ} (hy : y ≤ 0) : gePDF lam θ₂ y = 0 := by
  simp [gePDF, hy]

/-- Evaluation of `gePDF` on $(0, \infty)$. -/
@[simp]
theorem gePDF_of_pos {lam θ₂ y : ℝ} (hy : 0 < y) :
    gePDF lam θ₂ y = lam * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (lam - 1) := by
  simp [gePDF, not_le.mpr hy]

/-- Digamma difference $B(\lambda) = \psi(\lambda + 1) - \psi(1)$. -/
noncomputable def geB (lam : ℝ) : ℝ :=
  Real.digamma (lam + 1) - Real.digamma 1

/-- Definitional unfolding of `geB`. -/
theorem geB_def (lam : ℝ) : geB lam = Real.digamma (lam + 1) - Real.digamma 1 :=
  (rfl)

/-- Second-level digamma difference $D(\lambda) = B(2\lambda) - B(\lambda)$. -/
noncomputable def geD (lam : ℝ) : ℝ :=
  geB (2 * lam) - geB lam

/-- Definitional unfolding of `geD`. -/
theorem geD_def (lam : ℝ) : geD lam = geB (2 * lam) - geB lam :=
  (rfl)

/-- Joint CDF of the Morgenstern type bivariate generalized exponential distribution (MTBGED)
on $(0, \infty)^2$:
$F_{X,Y}(x,y) = ((1 - e^{-\theta_1 x})(1 - e^{-\theta_2 y}))^\lambda
[1 + \alpha (1 - (1 - e^{-\theta_1 x})^\lambda)(1 - (1 - e^{-\theta_2 y})^\lambda)]$. -/
theorem fgmJointCdf_geCdf {lam θ₁ θ₂ x y : ℝ} (α : ℝ)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hx : 0 < x) (hy : 0 < y) :
    fgmJointCdf (geCdf lam θ₁) (geCdf lam θ₂) α x y =
      ((1 - Real.exp (-(θ₁ * x))) * (1 - Real.exp (-(θ₂ * y)))) ^ lam *
        (1 + α * (1 - (1 - Real.exp (-(θ₁ * x))) ^ lam) *
          (1 - (1 - Real.exp (-(θ₂ * y))) ^ lam)) := by
  have hx1 : 0 ≤ 1 - Real.exp (-(θ₁ * x)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hθ₁ hx).le))
  have hy1 : 0 ≤ 1 - Real.exp (-(θ₂ * y)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hθ₂ hy).le))
  rw [fgmJointCdf_apply, geCdf_of_pos hx, geCdf_of_pos hy, Real.mul_rpow hx1 hy1]

private lemma hasDerivAt_one_sub_exp_rpow {a t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ a)
      (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) t := by
  have h1 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-t)) t := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    convert (hasDerivAt_const t (1 : ℝ)).sub hexp using 1
    ring
  convert hbase.rpow_const (Or.inl h1.ne') using 1
  ring

/-- Derivative relation `HasDerivAt (geCdf lam θ₂) (gePDF lam θ₂ y) y` on $(0, \infty)$. -/
theorem hasDerivAt_geCdf {lam θ₂ y : ℝ} (hθ₂ : 0 < θ₂) (hy : 0 < y) :
    HasDerivAt (geCdf lam θ₂) (gePDF lam θ₂ y) y := by
  have hscale : HasDerivAt (fun x : ℝ ↦ θ₂ * x) θ₂ y := by
    simpa using (hasDerivAt_id y).const_mul θ₂
  have hcomp := (hasDerivAt_one_sub_exp_rpow (a := lam) (mul_pos hθ₂ hy)).comp y hscale
  have hev : geCdf lam θ₂ =ᶠ[𝓝 y] fun x : ℝ ↦ (1 - Real.exp (-(θ₂ * x))) ^ lam := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
    exact geCdf_of_pos hx
  rw [gePDF_of_pos hy]
  convert hcomp.congr_of_eventuallyEq hev using 1
  ring

private lemma ge_std_image_Ioi {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ a) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have h1 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
    have h2 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    exact ⟨Real.rpow_pos_of_pos h1 a, Real.rpow_lt_one h1.le h2 ha⟩
  · intro hu
    have hu1 : 0 < u ^ a⁻¹ := Real.rpow_pos_of_pos hu.1 a⁻¹
    have hu2 : u ^ a⁻¹ < 1 := Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr ha)
    have hsub : 0 < 1 - u ^ a⁻¹ := sub_pos.mpr hu2
    refine ⟨-Real.log (1 - u ^ a⁻¹), neg_pos.mpr (Real.log_neg hsub (by linarith)), ?_⟩
    dsimp only
    rw [neg_neg, Real.exp_log hsub, sub_sub_cancel, ← Real.rpow_mul hu.1.le,
      inv_mul_cancel₀ ha.ne', Real.rpow_one]

private lemma ge_std_monotoneOn {a : ℝ} (ha : 0 < a) :
    MonotoneOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ a) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h1 : 0 ≤ 1 - Real.exp (-x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ioi.mp hx).le))
  have hle : 1 - Real.exp (-x) ≤ 1 - Real.exp (-y) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  exact Real.rpow_le_rpow h1 hle ha.le

private lemma ge_std_J0 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1) = 1 := by
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi
    (fun t ht ↦ (hasDerivAt_one_sub_exp_rpow (a := a) (Set.mem_Ioi.mp ht)).hasDerivWithinAt)
    (ge_std_monotoneOn ha) (fun _ : ℝ ↦ (1 : ℝ))
  rw [ge_std_image_Ioi ha] at hiff
  constructor
  · have h := hiff.mp (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    simpa only [smul_eq_mul, mul_one] using h
  · have hcov := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi
      (fun t ht ↦ (hasDerivAt_one_sub_exp_rpow (a := a) (Set.mem_Ioi.mp ht)).hasDerivWithinAt)
      (ge_std_monotoneOn ha) (fun _ : ℝ ↦ (1 : ℝ))
    rw [ge_std_image_Ioi ha] at hcov
    simp only [smul_eq_mul, mul_one] at hcov
    rw [← hcov, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le zero_le_one,
      sub_zero]

/-- Density normalization $\int_0^\infty f_Y(y)\,dy = 1$ for `gePDF`. -/
theorem integral_gePDF_eq_one {lam θ₂ : ℝ} (hlam : 0 < lam) (hθ₂ : 0 < θ₂) :
    ∫ y in Set.Ioi (0 : ℝ), gePDF lam θ₂ y = 1 := by
  let g : ℝ → ℝ := fun t ↦ lam * Real.exp (-t) * (1 - Real.exp (-t)) ^ (lam - 1)
  have hcongr : Set.EqOn (gePDF lam θ₂) (fun y : ℝ ↦ θ₂ * g (θ₂ * y)) (Set.Ioi 0) := by
    intro y hy
    dsimp only [g]
    rw [gePDF_of_pos (Set.mem_Ioi.mp hy)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hcov := MeasureTheory.integral_comp_mul_left_Ioi g 0 hθ₂
  simp only [mul_zero, smul_eq_mul] at hcov
  rw [hcov, (ge_std_J0 hlam).2]
  field_simp [hθ₂.ne']

private lemma ge_std_J2 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦
      a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1) * Real.log (1 - Real.exp (-t)))
      (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ),
        a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1) * Real.log (1 - Real.exp (-t)) =
        -a⁻¹ := by
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi
    (fun t ht ↦ (hasDerivAt_one_sub_exp_rpow (a := a) (Set.mem_Ioi.mp ht)).hasDerivWithinAt)
    (ge_std_monotoneOn ha) (fun u : ℝ ↦ a⁻¹ * Real.log u)
  rw [ge_std_image_Ioi ha] at hiff
  have hint_u : IntegrableOn (fun u : ℝ ↦ a⁻¹ * Real.log u) (Set.Ioo 0 1) := by
    have hlog : IntegrableOn Real.log (Set.Ioo 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log').mono_set Set.Ioo_subset_Ioc_self
    exact hlog.const_mul a⁻¹
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) •
        (a⁻¹ * Real.log ((1 - Real.exp (-t)) ^ a)))
      (fun t : ℝ ↦
        a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1) * Real.log (1 - Real.exp (-t)))
      (Set.Ioi 0) := by
    intro t ht
    have h1 : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp ht)))
    simp only [smul_eq_mul, Real.log_rpow h1]
    field_simp [ha.ne']
  constructor
  · exact (hiff.mp hint_u).congr_fun hcongr measurableSet_Ioi
  · have hcov := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi
      (fun t ht ↦ (hasDerivAt_one_sub_exp_rpow (a := a) (Set.mem_Ioi.mp ht)).hasDerivWithinAt)
      (ge_std_monotoneOn ha) (fun u : ℝ ↦ a⁻¹ * Real.log u)
    rw [ge_std_image_Ioi ha] at hcov
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, ← hcov,
      integral_const_mul, integral_Ioo_log_eq_neg_one]
    ring

private lemma ge_std_tail_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ 1 - (1 - Real.exp (-t)) ^ a) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (1 - (1 - Real.exp (-t)) ^ a) = geB a := by
  let τ : ℝ → ℝ := fun s ↦ -Real.log (1 - Real.exp (-s))
  have hτ_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < τ s := by
    intro s hs
    have h1 : 0 < 1 - Real.exp (-s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hs)))
    have h2 : 1 - Real.exp (-s) < 1 := by linarith [Real.exp_pos (-s)]
    exact neg_pos.mpr (Real.log_neg h1 h2)
  have hτ_inv : ∀ s ∈ Set.Ioi (0 : ℝ), τ (τ s) = s := by
    intro s hs
    have h1 : 0 < 1 - Real.exp (-s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hs)))
    simp only [τ, neg_neg, Real.exp_log h1, sub_sub_cancel, Real.log_exp]
  have hτ_img : τ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hτ_pos s hs
    · intro ht
      exact ⟨τ t, hτ_pos t ht, hτ_inv t ht⟩
  have hτ_anti : AntitoneOn τ (Set.Ioi 0) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have h1 : 0 < 1 - Real.exp (-s₁) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hs₁)))
    have hle : 1 - Real.exp (-s₁) ≤ 1 - Real.exp (-s₂) := by
      linarith [Real.exp_le_exp.mpr (neg_le_neg h12)]
    exact neg_le_neg (Real.log_le_log h1 hle)
  have hτ_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt τ (-(Real.exp (-s) / (1 - Real.exp (-s)))) (Set.Ioi 0) s := by
    intro s hs
    have h1 : 0 < 1 - Real.exp (-s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hs)))
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-s)) s := by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      convert (hasDerivAt_const s (1 : ℝ)).sub hexp using 1
      ring
    exact (hbase.log h1.ne').neg.hasDerivWithinAt
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ (-( -(Real.exp (-s) / (1 - Real.exp (-s))))) •
        (1 - (1 - Real.exp (-τ s)) ^ a))
      (fun s : ℝ ↦ (Real.exp (-1 * s) - Real.exp (-(a + 1) * s)) / (1 - Real.exp (-s)))
      (Set.Ioi 0) := by
    intro s hs
    have h1 : 0 < 1 - Real.exp (-s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hs)))
    simp only [τ, neg_neg, smul_eq_mul, Real.exp_log h1, sub_sub_cancel,
      ← Real.exp_mul]
    have hmul : Real.exp (-s) * Real.exp (-s * a) = Real.exp (-(a + 1) * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_mul_eq_mul_div, mul_sub, mul_one, hmul, neg_one_mul]
  have hint_dig : IntegrableOn
      (fun s : ℝ ↦ (Real.exp (-1 * s) - Real.exp (-(a + 1) * s)) / (1 - Real.exp (-s)))
      (Set.Ioi 0) :=
    Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi zero_lt_one (by linarith)
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Ioi hτ_deriv hτ_anti (fun t : ℝ ↦ 1 - (1 - Real.exp (-t)) ^ a)
  rw [hτ_img] at hiff
  constructor
  · exact hiff.mpr (hint_dig.congr_fun hcongr.symm measurableSet_Ioi)
  · have hcov := MeasureTheory.integral_image_eq_integral_deriv_smul_of_antitoneOn
      measurableSet_Ioi hτ_deriv hτ_anti (fun t : ℝ ↦ 1 - (1 - Real.exp (-t)) ^ a)
    rw [hτ_img] at hcov
    rw [hcov, setIntegral_congr_fun measurableSet_Ioi hcongr,
      ← Real.digamma_sub_digamma_eq_integral zero_lt_one (by linarith), geB_def]

private lemma ge_std_J1 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦
      t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) = geB a := by
  set M : ℝ := max (1 : ℝ) ((1 / 2 : ℝ) ^ (a - 1))
  have hpow_le : ∀ z : ℝ, 1 / 2 ≤ z → z ≤ 1 → z ^ (a - 1) ≤ M := by
    intro z hz1 hz2
    by_cases h1 : 0 ≤ a - 1
    · exact (Real.rpow_le_one (by linarith) hz2 h1).trans (le_max_left _ _)
    · push Not at h1
      exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hz1 h1.le).trans (le_max_right _ _)
  have hmeas_uv' : AEStronglyMeasurable
      (fun t : ℝ ↦ t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_id.mul (((continuousOn_const.mul (Real.continuous_exp.comp
      continuous_neg).continuousOn)).mul ?_)
    refine ContinuousOn.rpow_const ?_ (fun t ht ↦ Or.inl ?_)
    · exact continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn
    · exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp ht)))).ne'
  have hint_uv' : IntegrableOn
      (fun t : ℝ ↦ t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1))) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    constructor
    · refine ((ge_std_J0 ha).1.mono_set Set.Ioc_subset_Ioi_self).mono'
        (hmeas_uv'.mono_set Set.Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 : 0 < 1 - Real.exp (-t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1))
      have hv_nn : 0 ≤ a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1) := by
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1.le hv_nn)]
      exact mul_le_of_le_one_left hv_nn ht.2
    · have hexp_id : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Ioi 0) := by
        have h := (integral_Ioi_exp_weighted (r := 1) (a := 0) (b := 1) zero_lt_one).1
        refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
        simp [mul_comm]
      have hexp_mul0 : IntegrableOn (fun t : ℝ ↦ (a * M) * (t * Real.exp (-t))) (Set.Ioi 0) :=
        hexp_id.const_mul (a * M)
      have hexp_mul : IntegrableOn (fun t : ℝ ↦ (a * M) * (t * Real.exp (-t))) (Set.Ioi 1) :=
        hexp_mul0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
      refine hexp_mul.mono' (hmeas_uv'.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      have hexp_lt : Real.exp (-t) < 1 / 2 :=
        lt_trans (Real.exp_lt_exp.mpr (by linarith)) Real.exp_neg_one_lt_half
      have h1 : 1 / 2 ≤ 1 - Real.exp (-t) := by linarith
      have h2 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
      have hbd : (1 - Real.exp (-t)) ^ (a - 1) ≤ M := hpow_le _ h1 h2
      have hnn : 0 ≤ t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) := by
        have hpos : 0 < 1 - Real.exp (-t) := by linarith
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hte : 0 ≤ a * (t * Real.exp (-t)) := by positivity
      calc
        t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1))
            = (a * (t * Real.exp (-t))) * (1 - Real.exp (-t)) ^ (a - 1) := by ring
        _ ≤ (a * (t * Real.exp (-t))) * M := mul_le_mul_of_nonneg_left hbd hte
        _ = (a * M) * (t * Real.exp (-t)) := by ring
  refine ⟨hint_uv', ?_⟩
  have hzero : Tendsto (fun t : ℝ ↦ t * ((1 - Real.exp (-t)) ^ a - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ a - 1) (𝓝[>] 0) (𝓝 (-1)) := by
      have hbase : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ 1 - Real.exp (-t)) :=
          continuous_const.sub (Real.continuous_exp.comp continuous_neg)
        have htend : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) (𝓝 (0 : ℝ))
            (𝓝 (1 - Real.exp (-(0 : ℝ)))) :=
          hcont.continuousAt.tendsto
        have htend0 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using htend
        exact htend0.mono_left nhdsWithin_le_nhds
      have hrp : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ a) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow ha.ne'] using hbase.rpow_const (Or.inr ha.le)
      simpa using hrp.sub_const 1
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hid.mul h1
  have htop : Tendsto (fun t : ℝ ↦ t * ((1 - Real.exp (-t)) ^ a - 1)) atTop (𝓝 0) := by
    have ht_exp : Tendsto (fun t : ℝ ↦ (a * M) * (t * Real.exp (-t))) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa [pow_one] using h.const_mul (a * M)
    refine squeeze_zero_norm' ?_ ht_exp
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    set x : ℝ := Real.exp (-t)
    have hx_pos : 0 < x := Real.exp_pos (-t)
    have hx_lt : x < 1 / 2 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) Real.exp_neg_one_lt_half
    let g : ℝ → ℝ := fun s ↦ (1 - s) ^ a
    have hg_cont : ContinuousOn g (Set.Icc 0 x) := by
      refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_
      exact Or.inl (by linarith [hs.2])
    have hg_deriv : ∀ s ∈ Set.Ioo 0 x, HasDerivAt g (-a * (1 - s) ^ (a - 1)) s := by
      intro s hs
      have h1 : 0 < 1 - s := by linarith [hs.2]
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
      convert hsub.rpow_const (Or.inl h1.ne') using 1
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hx_pos hg_cont hg_deriv
    have hdiff : (1 - x) ^ a - 1 = (-a * (1 - c) ^ (a - 1)) * x := by
      have hdiv : (g x - g 0) / x = -a * (1 - c) ^ (a - 1) := by
        simpa only [sub_zero] using hslope.symm
      calc
        (1 - x) ^ a - 1 = g x - g 0 := by simp [g]
        _ = (-a * (1 - c) ^ (a - 1)) * x := (div_eq_iff hx_pos.ne').mp hdiv
    have hc_bd : (1 - c) ^ (a - 1) ≤ M := hpow_le (1 - c) (by linarith [hc.2]) (by linarith [hc.1])
    have hc_nn : 0 ≤ (1 - c) ^ (a - 1) := Real.rpow_nonneg (by linarith [hc.2]) _
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos ht_pos, abs_mul, abs_mul, abs_neg,
      abs_of_pos ha, abs_of_nonneg hc_nn, abs_of_pos hx_pos]
    calc
      t * (a * (1 - c) ^ (a - 1) * x) = a * (t * x) * (1 - c) ^ (a - 1) := by ring
      _ ≤ a * (t * x) * M := mul_le_mul_of_nonneg_left hc_bd (by positivity)
      _ = a * M * (t * Real.exp (-t)) := by ring
  have htail := ge_std_tail_integral ha
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (a := 0)
    (u := fun t : ℝ ↦ t) (u' := fun _ : ℝ ↦ (1 : ℝ))
    (v := fun t : ℝ ↦ (1 - Real.exp (-t)) ^ a - 1)
    (v' := fun t : ℝ ↦ a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1))
    (fun t _ ↦ hasDerivAt_id t)
    (fun t ht ↦ (hasDerivAt_one_sub_exp_rpow (Set.mem_Ioi.mp ht)).sub_const 1)
    hint_uv'
    (by
      have h := htail.1.neg
      refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp)
    hzero htop
  rw [hibp]
  have hrew : (∫ t in Set.Ioi (0 : ℝ), (1 : ℝ) * ((1 - Real.exp (-t)) ^ a - 1)) =
      -(∫ t in Set.Ioi (0 : ℝ), (1 - (1 - Real.exp (-t)) ^ a)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  rw [hrew, htail.2]
  ring

private lemma ge_log_integral_aux {a lam θ₂ : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hθ₂ : 0 < θ₂) :
    IntegrableOn (fun y : ℝ ↦
      a * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (a - 1) *
        Real.log (gePDF lam θ₂ y)) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ),
        a * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (a - 1) *
          Real.log (gePDF lam θ₂ y) =
        Real.log (lam * θ₂) - geB a - (lam - 1) / a := by
  have hJ0 := ge_std_J0 ha
  have hJ1 := ge_std_J1 ha
  have hJ2 := ge_std_J2 ha
  set g : ℝ → ℝ := fun t ↦
    a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1) *
      (Real.log (lam * θ₂) - t + (lam - 1) * Real.log (1 - Real.exp (-t)))
  have hg_split : g = fun t ↦
      Real.log (lam * θ₂) * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) -
        t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) +
        (lam - 1) * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1) *
          Real.log (1 - Real.exp (-t))) := by
    ext t
    simp only [g]
    ring
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [hg_split]
    exact ((hJ0.1.const_mul _).sub hJ1.1).add (hJ2.1.const_mul _)
  have hg_val : ∫ t in Set.Ioi (0 : ℝ), g t = Real.log (lam * θ₂) - geB a - (lam - 1) / a := by
    rw [hg_split]
    have hsum :
        ∫ t in Set.Ioi (0 : ℝ),
            (Real.log (lam * θ₂) * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) -
                t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) +
              (lam - 1) * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1) *
                Real.log (1 - Real.exp (-t)))) =
          (∫ t in Set.Ioi (0 : ℝ),
              Real.log (lam * θ₂) * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) -
                t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1))) +
            ∫ t in Set.Ioi (0 : ℝ),
              (lam - 1) * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1) *
                Real.log (1 - Real.exp (-t))) :=
      integral_add ((hJ0.1.const_mul _).sub hJ1.1) (hJ2.1.const_mul _)
    have hdiff :
        ∫ t in Set.Ioi (0 : ℝ),
            Real.log (lam * θ₂) * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) -
              t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) =
          (∫ t in Set.Ioi (0 : ℝ),
              Real.log (lam * θ₂) * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1))) -
            ∫ t in Set.Ioi (0 : ℝ),
              t * (a * Real.exp (-t) * (1 - Real.exp (-t)) ^ (a - 1)) :=
      integral_sub (hJ0.1.const_mul _) hJ1.1
    rw [hsum, hdiff, integral_const_mul, integral_const_mul, hJ0.2, hJ1.2, hJ2.2]
    ring
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ θ₂ * g (θ₂ * y))
      (fun y : ℝ ↦ a * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (a - 1) *
        Real.log (gePDF lam θ₂ y))
      (Set.Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have h1 : 0 < 1 - Real.exp (-(θ₂ * y)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hθ₂ hy0)))
    have hlog : Real.log (gePDF lam θ₂ y) =
        Real.log (lam * θ₂) - θ₂ * y + (lam - 1) * Real.log (1 - Real.exp (-(θ₂ * y))) := by
      rw [gePDF_of_pos hy0,
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos h1 _).ne',
        Real.log_mul (mul_pos hlam hθ₂).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_rpow h1]
      ring
    dsimp only [g]
    rw [hlog]
    ring
  constructor
  · have hscale : IntegrableOn (fun y : ℝ ↦ g (θ₂ * y)) (Set.Ioi 0) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 0 hθ₂).mpr (by
        simpa only [mul_zero] using hg_int)
    have hscale_mul : IntegrableOn (fun y : ℝ ↦ θ₂ * g (θ₂ * y)) (Set.Ioi 0) :=
      hscale.const_mul θ₂
    exact hscale_mul.congr_fun hcongr measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hcov := MeasureTheory.integral_comp_mul_left_Ioi g 0 hθ₂
    simp only [mul_zero, smul_eq_mul] at hcov
    rw [hcov, hg_val]
    field_simp [hθ₂.ne']

/-! ### Example 4: Entropy, Inaccuracy, and Extreme Difference for MTBGED -/

/-- Shannon entropy of the generalized exponential distribution $\mathrm{GE}(\lambda, \theta_2)$:
$H(Y) = -\log(\lambda \theta_2) + B(\lambda) + (\lambda - 1)/\lambda$. -/
theorem ge_shannonEntropy {lam θ₂ : ℝ} (hlam : 0 < lam) (hθ₂ : 0 < θ₂) :
    InformationTheory.kerridgeInaccuracy (gePDF lam θ₂) (gePDF lam θ₂) =
      -Real.log (lam * θ₂) + geB lam + (lam - 1) / lam := by
  rw [InformationTheory.kerridgeInaccuracy_def]
  have haux := ge_log_integral_aux hlam hlam hθ₂
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ gePDF lam θ₂ y * Real.log (gePDF lam θ₂ y))
      (fun y : ℝ ↦ lam * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (lam - 1) *
        Real.log (gePDF lam θ₂ y))
      (Set.Ioi 0) := by
    intro y hy
    dsimp only
    rw [gePDF_of_pos (Set.mem_Ioi.mp hy)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, haux.2]
  ring

private lemma ge_phiFunctional {lam θ₂ : ℝ} (hlam : 0 < lam) (hθ₂ : 0 < θ₂) :
    phiFunctional (gePDF lam θ₂) (geCdf lam θ₂) =
      (1 / 2 : ℝ) * (Real.log (lam * θ₂) - geB (2 * lam) - (lam - 1) / (2 * lam)) := by
  rw [phiFunctional_def]
  have haux := ge_log_integral_aux (mul_pos zero_lt_two hlam) hlam hθ₂
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ gePDF lam θ₂ y * geCdf lam θ₂ y * Real.log (gePDF lam θ₂ y))
      (fun y : ℝ ↦ (1 / 2 : ℝ) *
        ((2 * lam) * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (2 * lam - 1) *
          Real.log (gePDF lam θ₂ y)))
      (Set.Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have h1 : 0 < 1 - Real.exp (-(θ₂ * y)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hθ₂ hy0)))
    have hrpow : (1 - Real.exp (-(θ₂ * y))) ^ (lam - 1) * (1 - Real.exp (-(θ₂ * y))) ^ lam =
        (1 - Real.exp (-(θ₂ * y))) ^ (2 * lam - 1) := by
      rw [← Real.rpow_add h1]
      congr 1
      ring
    have hL : gePDF lam θ₂ y * geCdf lam θ₂ y =
        (1 / 2 : ℝ) * ((2 * lam) * θ₂ * Real.exp (-(θ₂ * y)) *
          (1 - Real.exp (-(θ₂ * y))) ^ (2 * lam - 1)) := by
      rw [gePDF_of_pos hy0, geCdf_of_pos hy0]
      calc
        lam * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (lam - 1) *
            (1 - Real.exp (-(θ₂ * y))) ^ lam
            = lam * θ₂ * Real.exp (-(θ₂ * y)) *
                ((1 - Real.exp (-(θ₂ * y))) ^ (lam - 1) * (1 - Real.exp (-(θ₂ * y))) ^ lam) := by
                ring
        _ = lam * θ₂ * Real.exp (-(θ₂ * y)) * (1 - Real.exp (-(θ₂ * y))) ^ (2 * lam - 1) := by
              rw [hrpow]
        _ = (1 / 2 : ℝ) * ((2 * lam) * θ₂ * Real.exp (-(θ₂ * y)) *
              (1 - Real.exp (-(θ₂ * y))) ^ (2 * lam - 1)) := by ring
    dsimp only
    rw [hL]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, haux.2]

/-- Order-statistic concomitant inaccuracy for the Morgenstern type bivariate generalized
exponential distribution (MTBGED). -/
theorem ge_orderStat_inaccuracy {lam θ₂ : ℝ} (hlam : 0 < lam) (hθ₂ : 0 < θ₂) (α : ℝ)
    {r n : ℕ} (hrn : r ≤ n) :
    InformationTheory.kerridgeInaccuracy
        (concomitantOrderStatPDF (gePDF lam θ₂) (geCdf lam θ₂) α r n) (gePDF lam θ₂) =
      -Real.log (lam * θ₂) + geB lam -
        (α * ((n : ℝ) - 2 * (r : ℝ) + 1) / ((n : ℝ) + 1)) * geD lam +
        ((lam - 1) / lam) * (1 + α * ((n : ℝ) - 2 * (r : ℝ) + 1) / (2 * ((n : ℝ) + 1))) := by
  have hFm : AEMeasurable (geCdf lam θ₂) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (geCdf lam θ₂) (Set.Ioi 0) := by
      refine ContinuousOn.congr (f := fun y : ℝ ↦ (1 - Real.exp (-(θ₂ * y))) ^ lam) ?_ ?_
      · refine ContinuousOn.rpow_const ?_ (fun y hy ↦ Or.inl ?_)
        · exact continuousOn_const.sub
            (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
              continuous_id))).continuousOn
        · exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr
            (neg_lt_zero.mpr (mul_pos hθ₂ (Set.mem_Ioi.mp hy))))).ne'
      · intro y hy
        exact geCdf_of_pos (Set.mem_Ioi.mp hy)
    exact hcont.aemeasurable measurableSet_Ioi
  have hFY : ∀ y ∈ Set.Ioi (0 : ℝ), geCdf lam θ₂ y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have h1 : 0 ≤ 1 - Real.exp (-(θ₂ * y)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hθ₂ hy0).le))
    have h2 : 1 - Real.exp (-(θ₂ * y)) ≤ 1 := by linarith [Real.exp_pos (-(θ₂ * y))]
    rw [geCdf_of_pos hy0]
    exact ⟨Real.rpow_nonneg h1 lam, Real.rpow_le_one h1 h2 hlam.le⟩
  have hint : IntegrableOn (fun y : ℝ ↦ gePDF lam θ₂ y * Real.log (gePDF lam θ₂ y)) (Set.Ioi 0) :=
    (ge_log_integral_aux hlam hlam hθ₂).1.congr_fun
      (fun y hy ↦ by dsimp only; rw [gePDF_of_pos (Set.mem_Ioi.mp hy)]) measurableSet_Ioi
  rw [kerridgeInaccuracy_concomitantOrderStatPDF_integral α hrn hFm hFY hint,
    ge_shannonEntropy hlam hθ₂, ge_phiFunctional hlam hθ₂, geD_def]
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hlam0, hn1]
  ring

/-- Extreme difference $Q_{\alpha,\lambda}(n) = I(f_{Y_{[n:n]}}, f_Y) - I(f_{Y_{[1:n]}}, f_Y)$ for
MTBGED. -/
theorem ge_orderStat_diff {lam θ₂ : ℝ} (hlam : 0 < lam) (hθ₂ : 0 < θ₂) (α : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (gePDF lam θ₂) (geCdf lam θ₂) α n n) (gePDF lam θ₂) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (gePDF lam θ₂) (geCdf lam θ₂) α 1 n) (gePDF lam θ₂) =
      (α * ((n : ℝ) - 1) / ((n : ℝ) + 1)) * (2 * geD lam - (lam - 1) / lam) := by
  rw [ge_orderStat_inaccuracy hlam hθ₂ α le_rfl, ge_orderStat_inaccuracy hlam hθ₂ α hn]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hlam0 : lam ≠ 0 := hlam.ne'
  field_simp [hn1, hlam0]
  ring

private lemma digamma_two_mul_sub_gt_half {lam : ℝ} (hlam : 0 < lam) :
    (1 / 2 : ℝ) < Real.digamma (2 * lam) - Real.digamma lam := by
  have hne : ∀ x : ℝ, 0 < x → ∀ m : ℕ, x ≠ -(m : ℝ) := fun x hx m ↦
    by linarith [Nat.cast_nonneg (α := ℝ) m]
  by_cases hle1 : lam ≤ 1
  · have h1 := Real.digamma_apply_add_one (hne lam hlam)
    have h2 := Real.digamma_apply_add_one (hne (2 * lam) (by linarith))
    have hmono : Real.digamma (lam + 1) < Real.digamma (2 * lam + 1) :=
      Real.strictMonoOn_digamma_Ioi
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
    have hinv : (1 / 2 : ℝ) ≤ 1 / (2 * lam) := by
      rw [div_le_div_iff₀ zero_lt_two (by linarith)]
      linarith
    have hrec : Real.digamma (2 * lam) - Real.digamma lam =
        (Real.digamma (2 * lam + 1) - Real.digamma (lam + 1)) +
          (1 / lam - 1 / (2 * lam)) := by linarith
    have hhalf : 1 / lam - 1 / (2 * lam) = 1 / (2 * lam) := by
      field_simp [hlam.ne']
      ring
    linarith
  · push Not at hle1
    by_cases hge2 : 2 ≤ lam
    · have h1 := Real.digamma_apply_add_one (hne lam hlam)
      have h2a := Real.digamma_apply_add_one (hne (2 * lam) (by linarith))
      have h2b := Real.digamma_apply_add_one (hne (2 * lam + 1) (by linarith))
      have hlb : Real.log (2 * lam + 1) ≤ Real.digamma (2 * lam + 1 + 1) :=
        (Real.digamma_le_log_le (by linarith : 0 < 2 * lam + 1)).2
      have hub : Real.digamma (lam + 1) ≤ Real.log (lam + 1) :=
        (Real.digamma_le_log_le (by linarith : 0 < lam + 1)).1
      have hfrac : 0 < 1 / lam - 1 / (2 * lam) - 1 / (2 * lam + 1) := by
        have heq : 1 / lam - 1 / (2 * lam) - 1 / (2 * lam + 1) =
            1 / (2 * lam * (2 * lam + 1)) := by
          field_simp [hlam.ne', (by linarith : 2 * lam + 1 ≠ 0)]
          ring
        rw [heq]
        positivity
      have hlog53 : (1 / 2 : ℝ) < Real.log (5 / 3) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]
          norm_num
        have hlt_sq : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
          rw [hexp_sq]
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hratio : (5 / 3 : ℝ) ≤ (2 * lam + 1) / (lam + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      have hlog_ge : Real.log (5 / 3) ≤ Real.log (2 * lam + 1) - Real.log (lam + 1) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        exact Real.log_le_log (by norm_num) hratio
      linarith
    · push Not at hge2
      have hadd1 := Real.digamma_apply_add_nat (hne lam hlam) 6
      have hadd2 := Real.digamma_apply_add_nat (hne (2 * lam) (by linarith)) 6
      have hmono : Real.digamma (lam + (6 : ℕ)) < Real.digamma (2 * lam + (6 : ℕ)) :=
        Real.strictMonoOn_digamma_Ioi
          (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) (by linarith)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, zero_add, add_zero] at hadd1 hadd2
      have hterm : ∀ k : ℝ, 0 ≤ k →
          (lam + k)⁻¹ - (2 * lam + k)⁻¹ = lam / ((lam + k) * (2 * lam + k)) := by
        intro k hk
        field_simp [(by linarith : lam + k ≠ 0), (by linarith : 2 * lam + k ≠ 0)]
        ring
      have h0 : lam⁻¹ - (2 * lam)⁻¹ = 1 / (2 * lam) := by
        field_simp [hlam.ne']
        ring
      have h1 := hterm 1 (by norm_num)
      have h2 := hterm 2 (by norm_num)
      have h3 := hterm 3 (by norm_num)
      have h4 := hterm 4 (by norm_num)
      have h5 := hterm 5 (by norm_num)
      have hsum_gt : (1 / 2 : ℝ) <
          1 / (2 * lam) + lam / ((lam + 1) * (2 * lam + 1)) +
            lam / ((lam + 2) * (2 * lam + 2)) + lam / ((lam + 3) * (2 * lam + 3)) +
            lam / ((lam + 4) * (2 * lam + 4)) + lam / ((lam + 5) * (2 * lam + 5)) := by
        by_cases hmid : lam ≤ 3 / 2
        · have b0 : (1 / 3 : ℝ) ≤ 1 / (2 * lam) := by
            rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
          have b1 : (1 / 10 : ℝ) ≤ lam / ((lam + 1) * (2 * lam + 1)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
          have b2 : (2 / 35 : ℝ) ≤ lam / ((lam + 2) * (2 * lam + 2)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
          have b3 : (1 / 27 : ℝ) ≤ lam / ((lam + 3) * (2 * lam + 3)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
          have b4 : 0 ≤ lam / ((lam + 4) * (2 * lam + 4)) := by positivity
          have b5 : 0 ≤ lam / ((lam + 5) * (2 * lam + 5)) := by positivity
          linarith
        · push Not at hmid
          have b0 : (1 / 4 : ℝ) ≤ 1 / (2 * lam) := by
            rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
          have b1 : (1 / 10 : ℝ) ≤ lam / ((lam + 1) * (2 * lam + 1)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
          have b2 : (1 / 16 : ℝ) ≤ lam / ((lam + 2) * (2 * lam + 2)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
          have b3 : (3 / 70 : ℝ) ≤ lam / ((lam + 3) * (2 * lam + 3)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
          have b4 : (1 / 32 : ℝ) ≤ lam / ((lam + 4) * (2 * lam + 4)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
          have b5 : (1 / 42 : ℝ) ≤ lam / ((lam + 5) * (2 * lam + 5)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
          linarith
      have hcast6 : (lam + ((6 : ℕ) : ℝ)) = lam + 6 := by norm_num
      have hcast26 : (2 * lam + ((6 : ℕ) : ℝ)) = 2 * lam + 6 := by norm_num
      rw [hcast6, hcast26] at hmono
      have hdiff_eq : Real.digamma (2 * lam) - Real.digamma lam =
          (Real.digamma (2 * lam + 6) - Real.digamma (lam + 6)) +
            ((lam⁻¹ - (2 * lam)⁻¹) + ((lam + 1)⁻¹ - (2 * lam + 1)⁻¹) +
              ((lam + 2)⁻¹ - (2 * lam + 2)⁻¹) + ((lam + 3)⁻¹ - (2 * lam + 3)⁻¹) +
              ((lam + 4)⁻¹ - (2 * lam + 4)⁻¹) + ((lam + 5)⁻¹ - (2 * lam + 5)⁻¹)) := by
        linarith
      rw [hdiff_eq, h0, h1, h2, h3, h4, h5]
      linarith

/-- Strict positivity of $2 D(\lambda) - (\lambda - 1)/\lambda$ for all $\lambda > 0$. -/
theorem two_mul_geD_sub_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < 2 * geD lam - (lam - 1) / lam := by
  have hne : ∀ x : ℝ, 0 < x → ∀ m : ℕ, x ≠ -(m : ℝ) := fun x hx m ↦
    by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [geD_def, geB_def, geB_def,
    Real.digamma_apply_add_one (hne (2 * lam) (by linarith)),
    Real.digamma_apply_add_one (hne lam hlam)]
  have hid :
      2 * (Real.digamma (2 * lam) + 1 / (2 * lam) - Real.digamma 1 -
          (Real.digamma lam + 1 / lam - Real.digamma 1)) - (lam - 1) / lam =
        2 * (Real.digamma (2 * lam) - Real.digamma lam) - 1 := by
    field_simp [hlam.ne']
    ring
  rw [hid]
  linarith [digamma_two_mul_sub_gt_half hlam]

/-- Positivity of $Q_{\alpha,\lambda}(n)$ for MTBGED when $\alpha > 0$ and $n > 1$. -/
theorem ge_orderStat_diff_pos {lam θ₂ : ℝ} (hlam : 0 < lam) (hθ₂ : 0 < θ₂)
    {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 < n) :
    0 < InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (gePDF lam θ₂) (geCdf lam θ₂) α n n) (gePDF lam θ₂) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (gePDF lam θ₂) (geCdf lam θ₂) α 1 n) (gePDF lam θ₂) := by
  rw [ge_orderStat_diff hlam hθ₂ α (by omega)]
  have heq : (α * ((n : ℝ) - 1) / ((n : ℝ) + 1)) * (2 * geD lam - (lam - 1) / lam) =
      (2 * geD lam - (lam - 1) / lam) * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by ring
  rw [heq]
  exact mul_const_ratio_pos (two_mul_geD_sub_pos hlam) hα hn

/-- Negativity of $Q_{\alpha,\lambda}(n)$ for MTBGED when $\alpha < 0$ and $n > 1$. -/
theorem ge_orderStat_diff_neg {lam θ₂ : ℝ} (hlam : 0 < lam) (hθ₂ : 0 < θ₂)
    {α : ℝ} (hα : α < 0) {n : ℕ} (hn : 1 < n) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (gePDF lam θ₂) (geCdf lam θ₂) α n n) (gePDF lam θ₂) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (gePDF lam θ₂) (geCdf lam θ₂) α 1 n) (gePDF lam θ₂) < 0 := by
  rw [ge_orderStat_diff hlam hθ₂ α (by omega)]
  have heq : (α * ((n : ℝ) - 1) / ((n : ℝ) + 1)) * (2 * geD lam - (lam - 1) / lam) =
      (2 * geD lam - (lam - 1) / lam) * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by ring
  rw [heq]
  exact mul_const_ratio_neg (two_mul_geD_sub_pos hlam) hα hn

/-- Vanishing of $Q_{\alpha,\lambda}(n)$ for MTBGED when $n = 1$ or $\alpha = 0$. -/
theorem ge_orderStat_diff_zero {lam θ₂ : ℝ} (hlam : 0 < lam) (hθ₂ : 0 < θ₂)
    {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : n = 1 ∨ α = 0) :
    InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (gePDF lam θ₂) (geCdf lam θ₂) α n n) (gePDF lam θ₂) -
        InformationTheory.kerridgeInaccuracy
          (concomitantOrderStatPDF (gePDF lam θ₂) (geCdf lam θ₂) α 1 n) (gePDF lam θ₂) = 0 := by
  rw [ge_orderStat_diff hlam hθ₂ α hn]
  have heq : (α * ((n : ℝ) - 1) / ((n : ℝ) + 1)) * (2 * geD lam - (lam - 1) / lam) =
      (2 * geD lam - (lam - 1) / lam) * α * (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by ring
  rw [heq]
  exact mul_const_ratio_zero (c := 2 * geD lam - (lam - 1) / lam) h

end Papers.arxiv_2009_01800
