module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicola Cufaro Petroni and Piergiacomo Sabino, "Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes", arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.LevyProcess.SubordinatorCumulants

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# One-Sided Classical Tempered Stable Laws and Cumulants (`arXiv:2011.09147v1`, Sections 2 & 7.1)

Formalization of one-sided finite-variation Classical Tempered Stable (CTS) laws
$\mathcal{CTS}(\alpha, \beta, c)$ ($0 \le \alpha < 1$, $\beta > 0$, $c \ge 0$) from Sections 2
and 7.1 of Nicola Cufaro Petroni and Piergiacomo Sabino, *Tempered stable distributions and finite
variation Ornstein-Uhlenbeck processes* (`arXiv:2011.09147v1`):

1. CTS Lévy density `ctsLevyDensity`, Lévy measure `ctsLevyMeasure`, subordinator and finite
   variation properties, Sato $k$-function `ctsSatoK`, and self-decomposability of `ctsLaw`.
2. Characteristic exponent `ctsCharExp` and characteristic function `charFun_ctsLaw` for
   $0 \le \alpha < 1$ together with the $\alpha = 0$ Gamma specialization (`ctsLaw_alpha_zero`).
3. Exponential integrability on $(-\infty, \beta)$, power-moment identity, and exact cumulants
   `cumulant_id_ctsLaw` ($\kappa_k = c \beta^{\alpha - k} \Gamma(k - \alpha)$, `eq:cts:cumulants`).

## Main declarations

* `Papers.arxiv_2011_09147.ctsLevyDensity`, `Papers.arxiv_2011_09147.ctsLevyMeasure`,
  `Papers.arxiv_2011_09147.isSubordinatorLevyMeasure_ctsLevyMeasure`,
  `Papers.arxiv_2011_09147.isFiniteVariationLevyMeasure_ctsLevyMeasure`.
* `Papers.arxiv_2011_09147.ctsSatoK`, `Papers.arxiv_2011_09147.satoLevyMeasure_ctsSatoK`,
  `Papers.arxiv_2011_09147.isSatoKFunction_ctsSatoK`.
* `Papers.arxiv_2011_09147.ctsLaw`, `Papers.arxiv_2011_09147.instIsProbabilityMeasureCtsLaw`,
  `Papers.arxiv_2011_09147.isSelfDecomposable_ctsLaw`,
  `Papers.arxiv_2011_09147.ctsLaw_alpha_zero`, `Papers.arxiv_2011_09147.ctsLaw_add`,
  `Papers.arxiv_2011_09147.ctsLaw_map_const_mul`.
* `Papers.arxiv_2011_09147.ctsCharExp`,
  `Papers.arxiv_2011_09147.pureJumpCharExp_ctsLevyMeasure`,
  `Papers.arxiv_2011_09147.charFun_ctsLaw`.
* `Papers.arxiv_2011_09147.integrable_exp_mul_sub_one_ctsLevyMeasure`,
  `Papers.arxiv_2011_09147.zero_mem_interior_integrableExpSet_ctsLaw`,
  `Papers.arxiv_2011_09147.integral_Ioi_pow_mul_ctsLevyDensity`,
  `Papers.arxiv_2011_09147.cumulant_id_ctsLaw`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 2 (`\label{eq:ts:levy}`),
  Section 3 (`\label{eq:hom}`), Section 7.1 (`\label{eq:cts:cumulants}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section CTSLevyMeasure

/-- One-sided Classical Tempered Stable (CTS) Lévy density $\nu(x) = c\,e^{-\beta x}/x^{1+\alpha}$
for $x > 0$, and $0$ for $x \le 0$. -/
def ctsLevyDensity (α β c x : ℝ) : ℝ :=
  if 0 < x then c * Real.exp (-(β * x)) / x ^ (1 + α) else 0

/-- Definitional unfolding of `ctsLevyDensity`. -/
theorem ctsLevyDensity_def (α β c x : ℝ) :
    ctsLevyDensity α β c x = if 0 < x then c * Real.exp (-(β * x)) / x ^ (1 + α) else 0 := rfl

/-- Evaluation of `ctsLevyDensity` on $(0, \infty)$. -/
@[simp, grind =]
theorem ctsLevyDensity_of_pos (α β c : ℝ) {x : ℝ} (hx : 0 < x) :
    ctsLevyDensity α β c x = c * Real.exp (-(β * x)) / x ^ (1 + α) :=
  ite_eq_left hx

/-- Vanishing of `ctsLevyDensity` on $(-\infty, 0]$. -/
@[simp, grind =]
theorem ctsLevyDensity_of_nonpos (α β c : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ctsLevyDensity α β c x = 0 :=
  ite_eq_right (not_lt.mpr hx)

/-- Vanishing of `ctsLevyDensity` when $c = 0$. -/
@[simp, grind =]
theorem ctsLevyDensity_zero_right (α β x : ℝ) : ctsLevyDensity α β 0 x = 0 := by
  simp [ctsLevyDensity_def]

/-- At $\alpha = 0$, `ctsLevyDensity` matches `gammaLevyDensity c β⁻¹` for $c > 0$, $\beta > 0$. -/
theorem ctsLevyDensity_alpha_zero {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (x : ℝ) :
    ctsLevyDensity 0 β c x = gammaLevyDensity c β⁻¹ x := by
  by_cases hx : 0 < x
  · rw [ctsLevyDensity_of_pos _ _ _ hx, gammaLevyDensity_of_pos hc (inv_pos.mpr hβ) hx,
      add_zero, Real.rpow_one, div_inv_eq_mul, mul_comm x β]
    ring
  · rw [ctsLevyDensity_of_nonpos _ _ _ (not_lt.mp hx), gammaLevyDensity_of_nonpos (not_lt.mp hx)]

/-- Nonnegativity of `ctsLevyDensity` when $c \ge 0$. -/
theorem ctsLevyDensity_nonneg (α β : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ ctsLevyDensity α β c x := by
  rw [ctsLevyDensity_def]; split_ifs <;> positivity

/-- Measurability of `ctsLevyDensity α β c`. -/
@[fun_prop]
theorem measurable_ctsLevyDensity (α β c : ℝ) : Measurable (ctsLevyDensity α β c) := by
  rw [show ctsLevyDensity α β c = fun x ↦
      if 0 < x then c * Real.exp (-(β * x)) / x ^ (1 + α) else 0 from
    funext (ctsLevyDensity_def α β c)]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- One-sided CTS Lévy measure on $\mathbb{R}$. -/
def ctsLevyMeasure (α β c : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ctsLevyDensity α β c x)

/-- Definitional unfolding of `ctsLevyMeasure`. -/
theorem ctsLevyMeasure_def (α β c : ℝ) :
    ctsLevyMeasure α β c = volume.withDensity fun x ↦ ENNReal.ofReal (ctsLevyDensity α β c x) :=
  rfl

/-- Every `ctsLevyMeasure α β c` is $\sigma$-finite. -/
instance instSigmaFiniteCtsLevyMeasure (α β c : ℝ) : SigmaFinite (ctsLevyMeasure α β c) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Zero scale yields the zero Lévy measure. -/
@[simp, grind =]
theorem ctsLevyMeasure_zero_right (α β : ℝ) : ctsLevyMeasure α β 0 = 0 := by
  simp [ctsLevyMeasure_def]

/-- Additivity of `ctsLevyMeasure` in the scale parameter $c \ge 0$. -/
theorem ctsLevyMeasure_add (α β : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ctsLevyMeasure α β (c₁ + c₂) = ctsLevyMeasure α β c₁ + ctsLevyMeasure α β c₂ := by
  rw [ctsLevyMeasure_def, ctsLevyMeasure_def, ctsLevyMeasure_def,
    ← withDensity_add_left (measurable_ctsLevyDensity α β c₁).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply,
    ← ENNReal.ofReal_add (ctsLevyDensity_nonneg α β hc₁ x) (ctsLevyDensity_nonneg α β hc₂ x)]
  congr 1; by_cases hx : 0 < x
  · simp only [ctsLevyDensity_of_pos _ _ _ hx]; ring
  · simp [ctsLevyDensity_of_nonpos _ _ _ (not_lt.mp hx)]

private lemma integrableOn_mul_ctsLevyDensity_Ioo {α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) : IntegrableOn (fun x : ℝ ↦ x * ctsLevyDensity α β c x) (Ioo 0 1) := by
  have hpow : IntegrableOn (fun x : ℝ ↦ c * x ^ (-α)) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul c
  refine hpow.mono' ((measurable_id.mul (measurable_ctsLevyDensity α β c)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  rw [ctsLevyDensity_of_pos _ _ _ hx0, Real.norm_of_nonneg (by positivity)]
  have hpow_eq : x / x ^ (1 + α) = x ^ (-α) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le, mul_comm, ← Real.rpow_add_one hx0.ne']
    congr 1; ring
  have hmul : x * (c * Real.exp (-(β * x)) / x ^ (1 + α)) =
      (c * x ^ (-α)) * Real.exp (-(β * x)) := by
    calc x * (c * Real.exp (-(β * x)) / x ^ (1 + α))
        = (c * (x / x ^ (1 + α))) * Real.exp (-(β * x)) := by ring
      _ = (c * x ^ (-α)) * Real.exp (-(β * x)) := by rw [hpow_eq]
  rw [hmul]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [hx0.le, hβ.le]))

private lemma integrableOn_ctsLevyDensity_Ici {α β c : ℝ} (hβ : 0 < β) :
    IntegrableOn (ctsLevyDensity α β c) (Ici 1) := by
  have htail : IntegrableOn (fun x : ℝ ↦ |c| * (x ^ ((-α) - 1) * Real.exp (-(β * x)))) (Ici 1) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := -α) hβ zero_lt_one)).const_mul |c|
  refine htail.mono' (measurable_ctsLevyDensity α β c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [ctsLevyDensity_of_pos _ _ _ hx0, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hx0 _), div_eq_mul_inv,
    ← Real.rpow_neg hx0.le, show -(1 + α) = -α - 1 by ring]
  exact le_of_eq (by ring)

/-- For $\alpha < 1$, $\beta > 0$, and $c \ge 0$, `ctsLevyMeasure α β c` is a subordinator Lévy
measure. -/
theorem isSubordinatorLevyMeasure_ctsLevyMeasure {α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) : IsSubordinatorLevyMeasure (ctsLevyMeasure α β c) :=
  isSubordinatorLevyMeasure_withDensity (measurable_ctsLevyDensity α β c)
    (ctsLevyDensity_nonneg α β hc) (fun _ ↦ ctsLevyDensity_of_nonpos α β c)
    (integrableOn_mul_ctsLevyDensity_Ioo hα1 hβ hc) (integrableOn_ctsLevyDensity_Ici hβ)

/-- For $\alpha < 1$, $\beta > 0$, and $c \ge 0$, `ctsLevyMeasure α β c` has finite variation. -/
theorem isFiniteVariationLevyMeasure_ctsLevyMeasure {α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) : IsFiniteVariationLevyMeasure (ctsLevyMeasure α β c) :=
  (isSubordinatorLevyMeasure_iff_finiteVariation.mp
    (isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ hc)).2

end CTSLevyMeasure

section CTSSatoAndLaw

/-- Sato $k$-function of a one-sided CTS law: $k(x) = c\,e^{-\beta x}/x^\alpha$ for $x > 0$ and
$0$ for $x \le 0$. -/
def ctsSatoK (α β c x : ℝ) : ℝ :=
  if 0 < x then c * Real.exp (-(β * x)) / x ^ α else 0

/-- Definitional unfolding of `ctsSatoK`. -/
theorem ctsSatoK_def (α β c x : ℝ) :
    ctsSatoK α β c x = if 0 < x then c * Real.exp (-(β * x)) / x ^ α else 0 := rfl

/-- Evaluation of `ctsSatoK` on $(0, \infty)$. -/
@[simp, grind =]
theorem ctsSatoK_of_pos (α β c : ℝ) {x : ℝ} (hx : 0 < x) :
    ctsSatoK α β c x = c * Real.exp (-(β * x)) / x ^ α :=
  ite_eq_left hx

/-- Vanishing of `ctsSatoK` on $(-\infty, 0]$. -/
@[simp, grind =]
theorem ctsSatoK_of_nonpos (α β c : ℝ) {x : ℝ} (hx : x ≤ 0) : ctsSatoK α β c x = 0 :=
  ite_eq_right (not_lt.mpr hx)

/-- Pointwise identity `satoLevyDensity (ctsSatoK α β c) = ctsLevyDensity α β c`. -/
theorem satoLevyDensity_ctsSatoK (α β c x : ℝ) :
    satoLevyDensity (ctsSatoK α β c) x = ctsLevyDensity α β c x := by
  by_cases hx : 0 < x
  · rw [satoLevyDensity_def, ctsSatoK_of_pos _ _ _ hx, abs_of_pos hx,
      ctsLevyDensity_of_pos _ _ _ hx, div_div]
    congr 1; rw [add_comm 1 α, Real.rpow_add_one hx.ne']
  · rw [satoLevyDensity_def, ctsSatoK_of_nonpos _ _ _ (not_lt.mp hx), zero_div,
      ctsLevyDensity_of_nonpos _ _ _ (not_lt.mp hx)]

/-- Measure identity `satoLevyMeasure (ctsSatoK α β c) = ctsLevyMeasure α β c`. -/
theorem satoLevyMeasure_ctsSatoK (α β c : ℝ) :
    satoLevyMeasure (ctsSatoK α β c) = ctsLevyMeasure α β c := by
  rw [satoLevyMeasure_def, ctsLevyMeasure_def]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ by simp [satoLevyDensity_ctsSatoK])

/-- For $0 \le \alpha < 1$, $\beta > 0$, and $c \ge 0$, `ctsSatoK α β c` is a Sato
$k$-function. -/
theorem isSatoKFunction_ctsSatoK {α β c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) : IsSatoKFunction (ctsSatoK α β c) := by
  have hmeas : Measurable (ctsSatoK α β c) := by
    rw [show ctsSatoK α β c = fun x ↦ if 0 < x then c * Real.exp (-(β * x)) / x ^ α else 0 from
      funext (ctsSatoK_def α β c)]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  refine ⟨hmeas, fun x ↦ by rw [ctsSatoK_def]; split_ifs <;> positivity,
    ctsSatoK_of_nonpos _ _ _ le_rfl, fun x hx y hy _ ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
  · rw [ctsSatoK_of_nonpos _ _ _ (Set.mem_Iio.mp hx).le,
      ctsSatoK_of_nonpos _ _ _ (Set.mem_Iio.mp hy).le]
  · rw [ctsSatoK_of_pos _ _ _ hx, ctsSatoK_of_pos _ _ _ hy]
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hexp : Real.exp (-(β * y)) ≤ Real.exp (-(β * x)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpow : x ^ α ≤ y ^ α := Real.rpow_le_rpow hx_pos.le hxy hα0
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp hc)
      (Real.rpow_pos_of_pos hx_pos α) hpow
  · rw [satoLevyMeasure_ctsSatoK]
    exact (isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ hc).1.1

/-- Canonical one-sided Classical Tempered Stable law $\mathcal{CTS}(\alpha, \beta, c)$ on
$\mathbb{R}$ for $\alpha < 1$, $\beta > 0$, $c \ge 0$ (defaulting to $\delta_0$ outside the
parameter domain). -/
def ctsLaw (α β c : ℝ) : Measure ℝ :=
  if h : α < 1 ∧ 0 < β ∧ 0 ≤ c then
    pureJumpLevyMeasure 0 (ctsLevyMeasure α β c)
      (isFiniteVariationLevyMeasure_ctsLevyMeasure h.1 h.2.1 h.2.2)
  else Measure.dirac 0

/-- Every `ctsLaw α β c` is a probability measure. -/
instance instIsProbabilityMeasureCtsLaw (α β c : ℝ) : IsProbabilityMeasure (ctsLaw α β c) := by
  by_cases h : α < 1 ∧ 0 < β ∧ 0 ≤ c
  · rw [ctsLaw, dite_eq_left h]; infer_instance
  · rw [ctsLaw, dite_eq_right h]; infer_instance

/-- Unfolding `ctsLaw α β c` as `pureJumpLevyMeasure 0 (ctsLevyMeasure α β c) _` inside the
valid parameter domain. -/
theorem ctsLaw_eq_pureJumpLevyMeasure {α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c) :
    ctsLaw α β c = pureJumpLevyMeasure 0 (ctsLevyMeasure α β c)
      (isFiniteVariationLevyMeasure_ctsLevyMeasure hα1 hβ hc) := by
  rw [ctsLaw, dite_eq_left ⟨hα1, hβ, hc⟩]

/-- Zero scale gives the Dirac mass at $0$: `ctsLaw α β 0 = Measure.dirac 0`. -/
@[simp, grind =]
theorem ctsLaw_zero_right (α β : ℝ) : ctsLaw α β 0 = Measure.dirac 0 := by
  by_cases h : α < 1 ∧ 0 < β ∧ (0 : ℝ) ≤ 0
  · rw [ctsLaw, dite_eq_left h]
    simpa [ctsLevyMeasure_zero_right] using pureJumpLevyMeasure_dirac 0
  · rw [ctsLaw, dite_eq_right h]

/-- Specialization $\mathcal{CTS}(0, \beta, c) = \mathrm{gammaMeasure}\,c\,\beta$ for
$c > 0$, $\beta > 0$. -/
theorem ctsLaw_alpha_zero {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ctsLaw 0 β c = gammaMeasure c β := by
  rw [ctsLaw_eq_pureJumpLevyMeasure zero_lt_one hβ hc.le]
  have hsato : satoLevyMeasure (gammaSatoK c β) = ctsLevyMeasure 0 β c := by
    rw [satoLevyMeasure_def, ctsLevyMeasure_def]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; congr 1; by_cases hx : 0 < x
    · rw [satoLevyDensity_def, gammaSatoK_of_pos hx, abs_of_pos hx,
        ctsLevyDensity_of_pos _ _ _ hx, add_zero, Real.rpow_one]
    · rw [satoLevyDensity_def, gammaSatoK_of_nonpos (not_lt.mp hx), zero_div,
        ctsLevyDensity_of_nonpos _ _ _ (not_lt.mp hx)]
  have heq : pureJumpLevyMeasure 0 (ctsLevyMeasure 0 β c)
      (isFiniteVariationLevyMeasure_ctsLevyMeasure zero_lt_one hβ hc.le) =
      pureJumpLevyMeasure 0 (satoLevyMeasure (gammaSatoK c β))
        (isFiniteVariationLevyMeasure_sato_gammaSatoK hc hβ) := by
    simp only [pureJumpLevyMeasure_def, hsato]
  rw [heq, pureJumpLevyMeasure_gammaSatoK_eq_gammaMeasure hc hβ]

/-- Convolution semigroup property of `ctsLaw` in $c \ge 0$:
$\mathcal{CTS}(\alpha, \beta, c_1 + c_2) = \mathcal{CTS}(\alpha, \beta, c_1) \ast
\mathcal{CTS}(\alpha, \beta, c_2)$. -/
theorem ctsLaw_add {α β c₁ c₂ : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ctsLaw α β (c₁ + c₂) = ctsLaw α β c₁ ∗ ctsLaw α β c₂ := by
  rw [ctsLaw_eq_pureJumpLevyMeasure hα1 hβ (add_nonneg hc₁ hc₂),
    ctsLaw_eq_pureJumpLevyMeasure hα1 hβ hc₁, ctsLaw_eq_pureJumpLevyMeasure hα1 hβ hc₂]
  have hfv₁ := isFiniteVariationLevyMeasure_ctsLevyMeasure (α := α) hα1 hβ hc₁
  have hfv₂ := isFiniteVariationLevyMeasure_ctsLevyMeasure (α := α) hα1 hβ hc₂
  have heq : pureJumpLevyMeasure 0 (ctsLevyMeasure α β (c₁ + c₂))
      (isFiniteVariationLevyMeasure_ctsLevyMeasure hα1 hβ (add_nonneg hc₁ hc₂)) =
      pureJumpLevyMeasure (0 + 0) (ctsLevyMeasure α β c₁ + ctsLevyMeasure α β c₂)
        (isFiniteVariationLevyMeasure_add hfv₁ hfv₂) := by
    simp only [pureJumpLevyMeasure_def, add_zero, ctsLevyMeasure_add α β hc₁ hc₂]
  rw [heq, pureJumpLevyMeasure_add hfv₁ hfv₂]

/-- Every `ctsLaw α β c` is infinitely divisible. -/
theorem isInfinitelyDivisible_ctsLaw (α β c : ℝ) : IsInfinitelyDivisible (ctsLaw α β c) := by
  by_cases h : α < 1 ∧ 0 < β ∧ 0 ≤ c
  · rw [ctsLaw, dite_eq_left h]
    exact isInfinitelyDivisible_pureJumpLevyMeasure _ _ _
  · rw [ctsLaw, dite_eq_right h, ← pureJumpLevyMeasure_dirac 0]
    exact isInfinitelyDivisible_pureJumpLevyMeasure _ _ _

/-- Every $\mathcal{CTS}(\alpha, \beta, c)$ law with $0 \le \alpha < 1$, $\beta > 0$, $c \ge 0$
is self-decomposable. -/
theorem isSelfDecomposable_ctsLaw {α β c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) : IsSelfDecomposable (ctsLaw α β c) := by
  rw [ctsLaw_eq_pureJumpLevyMeasure hα1 hβ hc]
  have heq : pureJumpLevyMeasure 0 (ctsLevyMeasure α β c)
      (isFiniteVariationLevyMeasure_ctsLevyMeasure hα1 hβ hc) =
      pureJumpLevyMeasure 0 (satoLevyMeasure (ctsSatoK α β c))
        (satoLevyMeasure_ctsSatoK α β c ▸
          isFiniteVariationLevyMeasure_ctsLevyMeasure hα1 hβ hc) := by
    simp only [pureJumpLevyMeasure_def, satoLevyMeasure_ctsSatoK]
  rw [heq]
  exact isSelfDecomposable_pureJumpLevyMeasure_sato (isSatoKFunction_ctsSatoK hα0 hα1 hβ hc) _

end CTSSatoAndLaw

section CTSCharExp

/-- Closed-form CTS characteristic exponent $\psi_{\mathcal{CTS}}(\alpha, \beta, c)(u)$ for
$0 \le \alpha < 1$, $\beta > 0$, $c \ge 0$. -/
def ctsCharExp (α β c u : ℝ) : ℂ :=
  if α = 0 then -(c : ℂ) * Complex.log (1 - Complex.I * u / β)
  else (c : ℂ) * Complex.Gamma (-α) *
    (((β : ℂ) - Complex.I * u) ^ (α : ℂ) - (β : ℂ) ^ (α : ℂ))

/-- Definitional unfolding of `ctsCharExp`. -/
theorem ctsCharExp_def (α β c u : ℝ) :
    ctsCharExp α β c u =
      if α = 0 then -(c : ℂ) * Complex.log (1 - Complex.I * u / β)
      else (c : ℂ) * Complex.Gamma (-α) *
        (((β : ℂ) - Complex.I * u) ^ (α : ℂ) - (β : ℂ) ^ (α : ℂ)) := rfl

@[simp, grind =]
theorem ctsCharExp_zero_freq (α β c : ℝ) : ctsCharExp α β c 0 = 0 := by
  simp [ctsCharExp_def]

@[simp, grind =]
theorem ctsCharExp_zero_scale (α β u : ℝ) : ctsCharExp α β 0 u = 0 := by
  simp [ctsCharExp_def]

/-- Equivalent $\Gamma(1 - \alpha) / \alpha$ form of `ctsCharExp` for $\alpha \ne 0$. -/
theorem ctsCharExp_eq_gamma_one_sub {α : ℝ} (hα : α ≠ 0) (β c u : ℝ) :
    ctsCharExp α β c u =
      -(c : ℂ) * (Real.Gamma (1 - α) : ℂ) / α *
        (((β : ℂ) - Complex.I * u) ^ (α : ℂ) - (β : ℂ) ^ (α : ℂ)) := by
  rw [ctsCharExp_def, ite_eq_right hα]
  have hΓ_rel : Complex.Gamma (-(α : ℂ)) * (α : ℂ) = -(Real.Gamma (1 - α) : ℂ) := by
    have h1 := Complex.Gamma_add_one (-(α : ℂ)) (by exact_mod_cast neg_ne_zero.mpr hα)
    rw [show -(α : ℂ) + 1 = ((1 - α : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal] at h1
    linear_combination h1
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [show (c : ℂ) * Complex.Gamma (-(α : ℂ)) =
      -(c : ℂ) * (Real.Gamma (1 - α) : ℂ) / α by
    calc (c : ℂ) * Complex.Gamma (-(α : ℂ))
        = (c : ℂ) * (Complex.Gamma (-(α : ℂ)) * (α : ℂ)) / α := by field_simp [hαC]
      _ = -(c : ℂ) * (Real.Gamma (1 - α) : ℂ) / α := by rw [hΓ_rel]; ring]

private lemma ne_zero_of_re_pos_cts {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h ↦ by simp [h] at hz

private lemma intervalIntegral_cexp_mul_cts (u x : ℝ) :
    ∫ v in (0 : ℝ)..u, Complex.I * (x : ℂ) * Complex.exp (Complex.I * v * x) =
      Complex.exp (Complex.I * u * x) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w : ℝ ↦ Complex.exp (Complex.I * w * x))
    (fun v _ ↦ by simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).mul_const (x : ℂ)).cexp)
    ((by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable _ _)]; simp

private lemma integral_Ioi_rpow_mul_exp_neg_mul_cexp_cts {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (v : ℝ) :
    ∫ x in Ioi (0 : ℝ),
      ((x ^ (a - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x) =
      (Real.Gamma a : ℂ) * ((r : ℂ) - Complex.I * v) ^ (-(a : ℂ)) := by
  have hcf := TauCeti.Probability.charFun_gammaMeasure ha hr v
  rw [charFun_apply_real, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr,
    show ∫ x in Ioi (0 : ℝ), (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) •
        Complex.exp ((v : ℂ) * x * Complex.I) = ((r ^ a / Real.Gamma a : ℝ) : ℂ) *
        ∫ x in Ioi (0 : ℝ), ((x ^ (a - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * v * x) by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.real_smul, show (v : ℂ) * x * Complex.I = Complex.I * v * x by ring]
      push_cast; ring] at hcf
  have hΓ : (Real.Gamma a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'
  have hra : ((r ^ a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr a).ne'
  have h1 := congrArg (((Real.Gamma a : ℂ) * ((r ^ a : ℝ) : ℂ)⁻¹) * ·) hcf
  rw [← mul_assoc, show (Real.Gamma a : ℂ) * ((r ^ a : ℝ) : ℂ)⁻¹ *
      ((r ^ a / Real.Gamma a : ℝ) : ℂ) = 1 by push_cast; field_simp [hΓ, hra], one_mul] at h1
  rw [h1, mul_assoc]; congr 1
  have hz_ne : (1 - Complex.I * (v : ℂ) / r) ≠ 0 :=
    ne_zero_of_re_pos_cts (by simp [Complex.div_ofReal_re])
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hprod : (r : ℂ) * (1 - Complex.I * v / r) = (r : ℂ) - Complex.I * v := by field_simp [hr_ne]
  rw [show ((r ^ a : ℝ) : ℂ)⁻¹ = Complex.exp (Complex.log (r : ℂ) * (-(a : ℂ))) by
        rw [← Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_neg, Complex.ofReal_cpow hr.le],
    Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (hprod ▸ mul_ne_zero hr_ne hz_ne), ← hprod,
    Complex.log_ofReal_mul hr hz_ne, Complex.ofReal_log hr.le]; congr 1; ring

private lemma integrable_cts_prod {α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c)
    (a b : ℝ) :
    Integrable (uncurry fun x v : ℝ ↦ (Complex.I * (c : ℂ)) *
        (((x ^ (-α) * Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc a b))) := by
  have hx_int : IntegrableOn (fun x : ℝ ↦ c * (x ^ (-α) * Real.exp (-(β * x)))) (Ioi 0) :=
    ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1 - α) (by linarith) hβ
      le_rfl).congr_fun (fun _ _ ↦ by rw [show (1 - α : ℝ) - 1 = -α by ring])
        measurableSet_Ioi).const_mul c
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (Complex.I * (c : ℂ)) *
      (((p.1 ^ (-α) * Real.exp (-(β * p.1)) : ℝ) : ℂ) * Complex.exp (Complex.I * p.2 * p.1))) := by
    fun_prop
  refine (hx_int.mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc a b))).mono' hmeas.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with ⟨x, v⟩ ⟨hx, _⟩
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, abs_of_nonneg (Real.rpow_nonneg hx.le _), abs_of_pos (Real.exp_pos _)]
  rw [show Complex.I * (v : ℂ) * (x : ℂ) = ((v * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]

private lemma integral_cexp_sub_one_cts_eq_intervalIntegral {α β c : ℝ} (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 < c) (u : ℝ) :
    ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(ctsLevyMeasure α β c) =
      ∫ v in (0 : ℝ)..u, (Complex.I * (c : ℂ) * (Real.Gamma (1 - α) : ℂ)) *
        ((β : ℂ) - Complex.I * v) ^ (((α - 1 : ℝ) : ℂ)) := by
  have hiter : ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(ctsLevyMeasure α β c) =
      ∫ x in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..u, (Complex.I * (c : ℂ)) *
        (((x ^ (-α) * Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) := by
    rw [ctsLevyMeasure_def, integral_withDensity_eq_integral_toReal_smul
        (measurable_ctsLevyDensity α β c).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
        rw [ctsLevyDensity_of_nonpos _ _ _ (not_lt.mp hx), ENNReal.ofReal_zero,
          ENNReal.toReal_zero, zero_smul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (ctsLevyDensity_nonneg α β hc.le x), ctsLevyDensity_of_pos _ _ _ hx,
      Complex.real_smul, ← intervalIntegral_cexp_mul_cts u x, ← intervalIntegral.integral_const_mul]
    have hpowC : (x : ℂ) / ((x ^ (1 + α) : ℝ) : ℂ) = ((x ^ (-α) : ℝ) : ℂ) := by
      exact_mod_cast (show x / x ^ (1 + α) = x ^ (-α) by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm, ← Real.rpow_add_one hx.ne']; congr 1
        ring)
    refine intervalIntegral.integral_congr fun v _ ↦ ?_; push_cast; rw [← hpowC]; ring
  rw [hiter, show ∫ x in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..u, (Complex.I * (c : ℂ)) *
        (((x ^ (-α) * Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) =
      ∫ v in (0 : ℝ)..u, ∫ x in Ioi (0 : ℝ), (Complex.I * (c : ℂ)) *
        (((x ^ (-α) * Real.exp (-(β * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) by
      rcases le_total 0 u with hu | hu
      · rw [intervalIntegral.integral_of_le hu,
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_le hu]
        exact integral_integral_swap (integrable_cts_prod hα1 hβ hc 0 u)
      · rw [intervalIntegral.integral_of_ge hu,
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_ge hu,
          integral_neg]
        exact congrArg Neg.neg (integral_integral_swap (integrable_cts_prod hα1 hβ hc u 0))]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hinner := integral_Ioi_rpow_mul_exp_neg_mul_cexp_cts (a := 1 - α) (r := β)
    (by linarith) hβ v
  rw [show (1 - α : ℝ) - 1 = -α by ring] at hinner
  rw [integral_const_mul, hinner,
    show -((1 - α : ℝ) : ℂ) = ((α - 1 : ℝ) : ℂ) by push_cast; ring]; ring

/-- Closed-form CTS pure-jump characteristic exponent identity for $0 \le \alpha < 1$,
$\beta > 0$, $c \ge 0$: `pureJumpCharExp (ctsLevyMeasure α β c) 0 u = ctsCharExp α β c u`. -/
theorem pureJumpCharExp_ctsLevyMeasure {α β c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) (u : ℝ) :
    pureJumpCharExp (ctsLevyMeasure α β c) 0 u = ctsCharExp α β c u := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  rw [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
  rcases hα0.eq_or_lt with rfl | hα_pos
  · rw [integral_cexp_sub_one_cts_eq_intervalIntegral zero_lt_one hβ hc_pos u, ctsCharExp_def,
      ite_eq_left rfl]
    simp only [sub_zero, Real.Gamma_one, Complex.ofReal_one, mul_one, zero_sub, Complex.ofReal_neg,
      Complex.cpow_neg_one]
    have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hne : ∀ v : ℝ, (β : ℂ) - Complex.I * v ≠ 0 := fun v ↦
      ne_zero_of_re_pos_cts (by simp [hβ])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ ↦ -(c : ℂ) * Complex.log (1 - Complex.I * w / β))
      (f' := fun v : ℝ ↦ Complex.I * (c : ℂ) * ((β : ℂ) - Complex.I * v)⁻¹)
      (a := (0 : ℝ)) (b := u)
      (fun v _ ↦ by
        have hlin :
            HasDerivAt (fun w : ℝ ↦ (1 : ℂ) - Complex.I * (w : ℂ) / β) (-Complex.I / β) v := by
          simpa [neg_div] using (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
            Complex.I).div_const (β : ℂ)).const_sub (1 : ℂ)
        have hcomp := ((Complex.hasDerivAt_log
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [Complex.div_ofReal_re])))).scomp v
            hlin).const_mul (-(c : ℂ))
        simp only [Function.comp_def, smul_eq_mul] at hcomp; convert hcomp using 1
        rw [show (1 : ℂ) - Complex.I * v / β = ((β : ℂ) - Complex.I * v) / β by
          field_simp [hβ_ne]]
        field_simp [hβ_ne, hne v])
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)).intervalIntegrable _ _)
    rw [hftc]; simp
  · rw [integral_cexp_sub_one_cts_eq_intervalIntegral hα1 hβ hc_pos u, ctsCharExp_def,
      ite_eq_right hα_pos.ne']
    have hΓ_rel : Complex.Gamma (-(α : ℂ)) * (α : ℂ) = -(Real.Gamma (1 - α) : ℂ) := by
      have h1 := Complex.Gamma_add_one (-(α : ℂ)) (by exact_mod_cast (neg_ne_zero.mpr hα_pos.ne'))
      rw [show -(α : ℂ) + 1 = ((1 - α : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal] at h1
      linear_combination h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ ↦ (c : ℂ) * Complex.Gamma (-α) * ((β : ℂ) - Complex.I * w) ^ (α : ℂ))
      (f' := fun v : ℝ ↦
        (Complex.I * (c : ℂ) * (Real.Gamma (1 - α) : ℂ)) *
          ((β : ℂ) - Complex.I * v) ^ ((α - 1 : ℝ) : ℂ))
      (a := (0 : ℝ)) (b := u)
      (fun v _ ↦ by
        have hlin : HasDerivAt (fun w : ℝ ↦ (β : ℂ) - Complex.I * (w : ℂ)) (-Complex.I) v := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).const_sub
            (β : ℂ)
        have hcomp := (((hasDerivAt_id ((β : ℂ) - Complex.I * v)).cpow_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hβ]))) (c := (α : ℂ))).scomp v
            hlin).const_mul ((c : ℂ) * Complex.Gamma (-α))
        simp only [Function.comp_def, smul_eq_mul, id_eq, mul_one] at hcomp; convert hcomp using 1
        rw [show ((α - 1 : ℝ) : ℂ) = (α : ℂ) - 1 by push_cast; ring]
        linear_combination
          Complex.I * (c : ℂ) * ((β : ℂ) - Complex.I * v) ^ ((α : ℂ) - 1) * hΓ_rel)
      ((continuous_const.mul (Continuous.cpow (by fun_prop) continuous_const fun _ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hβ])))).intervalIntegrable _ _)
    rw [hftc]; simp only [Complex.ofReal_zero, mul_zero, sub_zero, mul_sub]

/-- Characteristic function of `ctsLaw α β c`: `charFun (ctsLaw α β c) u = exp (ctsCharExp α β c u)`
for $0 \le \alpha < 1$, $\beta > 0$, $c \ge 0$. -/
theorem charFun_ctsLaw {α β c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c)
    (u : ℝ) : charFun (ctsLaw α β c) u = Complex.exp (ctsCharExp α β c u) := by
  rw [ctsLaw_eq_pureJumpLevyMeasure hα1 hβ hc, charFun_pureJumpLevyMeasure, pureJumpCharFun_def,
    Complex.ofReal_one, one_mul, pureJumpCharExp_ctsLevyMeasure hα0 hα1 hβ hc]

/-- Rescaling identity: for $0 \le \alpha < 1$, $\beta > 0$, $c \ge 0$, and $a > 0$,
`(ctsLaw α β c).map (a * ·) = ctsLaw α (β / a) (c * a ^ α)`. -/
theorem ctsLaw_map_const_mul {α β c a : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) (ha : 0 < a) :
    (ctsLaw α β c).map (a * ·) = ctsLaw α (β / a) (c * a ^ α) := by
  have : IsProbabilityMeasure ((ctsLaw α β c).map (a * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul a).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_map_mul, charFun_ctsLaw hα0 hα1 hβ hc (a * u),
    charFun_ctsLaw hα0 hα1 (div_pos hβ ha) (mul_nonneg hc (Real.rpow_nonneg ha.le α)) u]
  congr 1; rcases hα0.eq_or_lt with rfl | hα_pos
  · rw [ctsCharExp_def, ctsCharExp_def, ite_eq_left rfl, ite_eq_left rfl, Real.rpow_zero,
      mul_one]
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    congr 2; push_cast; field_simp [ha_ne, hβ_ne]
  · rw [ctsCharExp_def, ctsCharExp_def, ite_eq_right hα_pos.ne', ite_eq_right hα_pos.ne']
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hz1 : ((β / a : ℝ) : ℂ) - Complex.I * (u : ℂ) ≠ 0 :=
      ne_zero_of_re_pos_cts (by simp [div_pos hβ ha])
    have hz2 : ((β / a : ℝ) : ℂ) ≠ 0 := ne_zero_of_re_pos_cts (by simp [div_pos hβ ha])
    have h1 : (β : ℂ) - Complex.I * ((a * u : ℝ) : ℂ) =
        (a : ℂ) * (((β / a : ℝ) : ℂ) - Complex.I * u) := by
      push_cast; field_simp [ha_ne]
    have h2 : (β : ℂ) = (a : ℂ) * ((β / a : ℝ) : ℂ) := by push_cast; field_simp [ha_ne]
    have hc1 : ((β : ℂ) - Complex.I * ((a * u : ℝ) : ℂ)) ^ (α : ℂ) =
        ((a ^ α : ℝ) : ℂ) * (((β / a : ℝ) : ℂ) - Complex.I * u) ^ (α : ℂ) := by
      rw [h1, Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hz1),
        Complex.log_ofReal_mul ha hz1, Complex.cpow_def_of_ne_zero hz1,
        Complex.ofReal_cpow ha.le, Complex.cpow_def_of_ne_zero ha_ne,
        Complex.ofReal_log ha.le, ← Complex.exp_add]
      congr 1; ring
    have hc2 : (β : ℂ) ^ (α : ℂ) = ((a ^ α : ℝ) : ℂ) * ((β / a : ℝ) : ℂ) ^ (α : ℂ) := by
      rw [h2, Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hz2),
        Complex.log_ofReal_mul ha hz2, Complex.cpow_def_of_ne_zero hz2,
        Complex.ofReal_cpow ha.le, Complex.cpow_def_of_ne_zero ha_ne,
        Complex.ofReal_log ha.le, ← Complex.exp_add]
      congr 1; ring
    rw [hc1, hc2, Complex.ofReal_mul]; ring

end CTSCharExp

section CTSCumulants

private lemma abs_exp_sub_one_le_cts (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
    have h1 := Real.add_one_le_exp (-u)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
    rw [add_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)), abs_of_nonpos hu, neg_sub]
    have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
    exact h1.trans
      (le_mul_of_one_le_right (neg_nonneg.mpr hu) (Real.one_le_exp (neg_nonneg.mpr hu)))

/-- Exponential integrability for a CTS Lévy measure: for $\alpha < 1$, $\beta > 0$, $c \ge 0$,
and every $r < \beta$, $x \mapsto e^{r x} - 1$ is integrable with respect to
`ctsLevyMeasure α β c`. -/
theorem integrable_exp_mul_sub_one_ctsLevyMeasure {α β c r : ℝ} (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) (hr : r < β) :
    Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) (ctsLevyMeasure α β c) := by
  rw [ctsLevyMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    (measurable_ctsLevyDensity α β c).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfn : (fun x : ℝ ↦ (ENNReal.ofReal (ctsLevyDensity α β c x)).toReal •
      (Real.exp (r * x) - 1)) =
      fun x : ℝ ↦ (Real.exp (r * x) - 1) * ctsLevyDensity α β c x := by
    ext x; rw [ENNReal.toReal_ofReal (ctsLevyDensity_nonneg α β hc x), smul_eq_mul, mul_comm]
  rw [hfn]
  have hIic : IntegrableOn (fun x : ℝ ↦ (Real.exp (r * x) - 1) * ctsLevyDensity α β c x)
      (Iic 0) volume :=
    (integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
      (fun x hx ↦ by simp [ctsLevyDensity_of_nonpos _ _ _ hx]) measurableSet_Iic
  have hIoo : IntegrableOn (fun x : ℝ ↦ (Real.exp (r * x) - 1) * ctsLevyDensity α β c x)
      (Ioo 0 1) volume := by
    refine ((integrableOn_mul_ctsLevyDensity_Ioo hα1 hβ hc).const_mul (|r| * Real.exp |r|)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ctsLevyDensity_nonneg α β hc x)]
    calc |Real.exp (r * x) - 1| * ctsLevyDensity α β c x
        ≤ (|r * x| * Real.exp |r * x|) * ctsLevyDensity α β c x :=
          mul_le_mul_of_nonneg_right (abs_exp_sub_one_le_cts (r * x))
            (ctsLevyDensity_nonneg α β hc x)
      _ ≤ (|r| * x * Real.exp |r|) * ctsLevyDensity α β c x := by
          refine mul_le_mul_of_nonneg_right ?_ (ctsLevyDensity_nonneg α β hc x)
          rw [abs_mul, abs_of_pos hx.1]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith [abs_nonneg r, hx.2])) (mul_nonneg (abs_nonneg r) hx.1.le)
      _ = (|r| * Real.exp |r|) * (x * ctsLevyDensity α β c x) := by ring
  have hIci : IntegrableOn (fun x : ℝ ↦ (Real.exp (r * x) - 1) * ctsLevyDensity α β c x)
      (Ici 1) volume := by
    have hsub : IntegrableOn (fun x : ℝ ↦ c * (x ^ ((-α) - 1) * Real.exp (-((β - r) * x))))
        (Ici 1) volume :=
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := -α) (sub_pos.mpr hr)
          zero_lt_one)).const_mul c
    refine (hsub.add (integrableOn_ctsLevyDensity_Ici (α := α) (c := c) hβ)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ctsLevyDensity_nonneg α β hc x)]
    have htri : |Real.exp (r * x) - 1| ≤ Real.exp (r * x) + 1 :=
      (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one])
    have hexp_eq : Real.exp (r * x) * ctsLevyDensity α β c x =
        c * (x ^ ((-α) - 1) * Real.exp (-((β - r) * x))) := by
      rw [ctsLevyDensity_of_pos _ _ _ hx0, div_eq_mul_inv, ← Real.rpow_neg hx0.le,
        show -(1 + α) = (-α) - 1 by ring,
        show Real.exp (-((β - r) * x)) = Real.exp (r * x) * Real.exp (-(β * x)) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
    calc |Real.exp (r * x) - 1| * ctsLevyDensity α β c x
        ≤ (Real.exp (r * x) + 1) * ctsLevyDensity α β c x :=
          mul_le_mul_of_nonneg_right htri (ctsLevyDensity_nonneg α β hc x)
      _ = c * (x ^ ((-α) - 1) * Real.exp (-((β - r) * x))) + ctsLevyDensity α β c x := by
          rw [add_mul, one_mul, hexp_eq]
  have hunion : (univ : Set ℝ) = Iic 0 ∪ (Ioo 0 1 ∪ Ici 1) := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ici, true_iff]
    by_cases h0 : x ≤ 0
    · exact Or.inl h0
    · exact if h1 : x < 1 then Or.inr (Or.inl ⟨not_le.mp h0, h1⟩)
        else Or.inr (Or.inr (not_lt.mp h1))
  rw [← integrableOn_univ, hunion]
  exact hIic.union (hIoo.union hIci)

/-- Interior exponential-integrability domain at $0$ for `ctsLaw α β c`. -/
theorem zero_mem_interior_integrableExpSet_ctsLaw {α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β)
    (hc : 0 ≤ c) : (0 : ℝ) ∈ interior (integrableExpSet id (ctsLaw α β c)) := by
  rw [ctsLaw_eq_pureJumpLevyMeasure hα1 hβ hc]
  exact zero_mem_interior_integrableExpSet_pureJumpLevyMeasure 0
    (isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ hc) (half_pos hβ)
    (integrable_exp_mul_sub_one_ctsLevyMeasure hα1 hβ hc (by linarith))

/-- Power-moment identity for the CTS Lévy density (`eq:cts:cumulants`): for $\alpha < 1$,
$\beta > 0$, and $k \ge 1$,
$\int_0^\infty x^k \nu(x)\,\mathrm{d}x = c\,\beta^{\alpha - k}\,\Gamma(k - \alpha)$. -/
theorem integral_Ioi_pow_mul_ctsLevyDensity {α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β)
    {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * ctsLevyDensity α β c x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ k * ctsLevyDensity α β c x =
        c * β ^ (α - k) * Real.Gamma (k - α) := by
  have hkα : 0 < (k : ℝ) - α := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have heq : EqOn (fun x : ℝ ↦ x ^ k * ctsLevyDensity α β c x)
      (fun x : ℝ ↦ c * (x ^ ((k : ℝ) - α - 1) * Real.exp (-(β * x)))) (Ioi 0) := by
    intro x hx; dsimp only
    rw [ctsLevyDensity_of_pos _ _ _ hx, div_eq_mul_inv, ← Real.rpow_neg hx.le,
      ← Real.rpow_natCast x k]
    calc x ^ (k : ℝ) * (c * Real.exp (-(β * x)) * x ^ (-(1 + α)))
        = c * ((x ^ (k : ℝ) * x ^ (-(1 + α))) * Real.exp (-(β * x))) := by ring
      _ = c * (x ^ ((k : ℝ) - α - 1) * Real.exp (-(β * x))) := by
          rw [← Real.rpow_add hx]; ring_nf
  have hint : IntegrableOn (fun x : ℝ ↦ c * (x ^ ((k : ℝ) - α - 1) * Real.exp (-(β * x))))
      (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hkα hβ le_rfl).const_mul c
  refine ⟨hint.congr_fun (fun x hx ↦ (heq hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hkα hβ,
    show -((k : ℝ) - α) = α - k by ring]
  ring

/-- **CTS cumulant formula** (`eq:cts:cumulants`, Section 7.1): for $\alpha < 1$, $\beta > 0$,
$c \ge 0$, and every order $k \ge 1$,
$\kappa_k(\mathcal{CTS}(\alpha, \beta, c)) = c\,\beta^{\alpha - k}\,\Gamma(k - \alpha)$. -/
theorem cumulant_id_ctsLaw {α β c : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hc : 0 ≤ c)
    {k : ℕ} (hk : 1 ≤ k) :
    cumulant id k (ctsLaw α β c) = c * β ^ (α - k) * Real.Gamma (k - α) := by
  have hsub := isSubordinatorLevyMeasure_ctsLevyMeasure hα1 hβ hc
  have hint := integrable_exp_mul_sub_one_ctsLevyMeasure hα1 hβ hc (r := β / 2) (by linarith)
  rw [ctsLaw_eq_pureJumpLevyMeasure hα1 hβ hc,
    cumulant_id_pureJumpLevyMeasure_zero_drift hsub (half_pos hβ) hint hk,
    ctsLevyMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_ctsLevyDensity α β c).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
      rw [ctsLevyDensity_of_nonpos _ _ _ (not_lt.mp hx), ENNReal.ofReal_zero,
        ENNReal.toReal_zero, zero_smul]]
  have heq : EqOn (fun x : ℝ ↦ (ENNReal.ofReal (ctsLevyDensity α β c x)).toReal • x ^ k)
      (fun x : ℝ ↦ x ^ k * ctsLevyDensity α β c x) (Ioi 0) := fun x _ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (ctsLevyDensity_nonneg α β hc x), smul_eq_mul, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  exact (integral_Ioi_pow_mul_ctsLevyDensity hα1 hβ hk).2

/-- Concrete non-vacuous witness (`arXiv:2011.09147v1` Section 7.1 benchmark parameters
$\alpha = 1/2$, $\beta = 7/5$, $c = 4/5$). -/
theorem witness_ctsLaw_ig_benchmark :
    IsSelfDecomposable (ctsLaw (1 / 2) (7 / 5) (4 / 5)) ∧
      cumulant id 1 (ctsLaw (1 / 2) (7 / 5) (4 / 5)) =
        (4 / 5 : ℝ) * (7 / 5 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.Gamma (1 / 2) :=
  ⟨isSelfDecomposable_ctsLaw (by norm_num) (by norm_num) (by norm_num) (by norm_num), by
    convert cumulant_id_ctsLaw (α := 1 / 2) (β := 7 / 5) (c := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) le_rfl using 2 <;> norm_num⟩

end CTSCumulants

end Papers.arxiv_2011_09147

end
