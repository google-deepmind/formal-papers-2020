module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Cufaro Petroni, Piergiacomo Sabino,
   "Tempered stable distributions and finite variation Ornstein-Uhlenbeck processes",
   arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.OUTransition

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Ornstein–Uhlenbeck Preliminaries, AR(1) Recursion, and Cumulants
(`arXiv:2011.09147v1`, Section 2)

Formalization of the Ornstein–Uhlenbeck (OU) framework from Section 2 of Nicola Cufaro Petroni and
Piergiacomo Sabino, *Tempered stable distributions and finite variation Ornstein-Uhlenbeck
processes* (`arXiv:2011.09147v1`):

1. **OU transition law and $a$-remainders** (`eq:sol:OU`, `arem`, `eq:ou:cumulants`, `transchf`):
   transition law `ouTransitionMeasure`, characteristic-function quotient identity, logarithmic
   characteristic relation, and closure of `IsARemainder` under semigroup composition.
2. **Discrete-time OU recursion** (`eq:ou:recursion`): arbitrary time-grid recursion `ouRecursion`
   preserving the stationary law and matching the time-$t_m$ transition law from any deterministic
   start $x_0$.
3. **BDLP-to-stationary stationary integral and ODE** (`statlch`, `U`, `eq:levy:measures:ou`,
   `eq:cumulant:function`): subordinator Lévy property of `ouStationaryLevyDensity` under Sato's
   log-moment condition, infinite-horizon integral `statlch`, $a$-remainder identification with
   `ouTransitionLevyDensity`, and transition characteristic exponent `eq:cumulant:function`.
4. **OU transition cumulants** (`eq:cumulants:ou1`–`eq:cumulants:ou4`): expressions in terms of
   BDLP cumulants and stationary cumulants under exponential moments.

## Main declarations

* `Papers.arxiv_2011_09147.ouTransitionMeasure`,
  `Papers.arxiv_2011_09147.charFun_ouTransitionMeasure`,
  `Papers.arxiv_2011_09147.charFun_aRemainder_div`,
  `Papers.arxiv_2011_09147.cexp_aRemainder_eq_sub`,
  `Papers.arxiv_2011_09147.isARemainder_mul`,
  `Papers.arxiv_2011_09147.ouRecursion`,
  `Papers.arxiv_2011_09147.ouRecursion_isARemainder`.
* `Papers.arxiv_2011_09147.isSubordinatorLevyMeasure_ouStationaryLevyDensity`,
  `Papers.arxiv_2011_09147.pureJumpCharExp_ouStationary`,
  `Papers.arxiv_2011_09147.isARemainder_ouStationary_ouTransition`,
  `Papers.arxiv_2011_09147.pureJumpCharExp_ouTransition_drift`,
  `Papers.arxiv_2011_09147.ouStationaryLevyDensity_ode_subordinator`.
* `Papers.arxiv_2011_09147.cumulant_id_ouTransitionMeasure_bdlp_one`,
  `Papers.arxiv_2011_09147.cumulant_id_ouTransitionMeasure_bdlp_of_two_le`,
  `Papers.arxiv_2011_09147.cumulant_id_ouStationary_eq_div`,
  `Papers.arxiv_2011_09147.cumulant_id_ouTransitionMeasure_stat_one`,
  `Papers.arxiv_2011_09147.cumulant_id_ouTransitionMeasure_stat_of_two_le`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 2 (`\label{eq:sol:OU}`,
  `\label{arem}`, `\label{eq:ou:cumulants}`, `\label{transchf}`, `\label{statlch}`, `\label{U}`,
  `\label{eq:levy:measures:ou}`, `\label{eq:cumulant:function}`,
  `\label{eq:cumulants:ou1}`–`\label{eq:cumulants:ou4}`, `\label{eq:ou:recursion}`).

## Formalization notes

None in the results of Section 2 formalized here. (Equation `eq:cumulant:function` sets the time
scale $T = 1$ as stated in line 420, whereas `statlch` and `eq:cumulants:ou1`–`eq:cumulants:ou2`
retain explicit $T > 0$; we keep explicit $T > 0$ throughout.)
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section TransitionAndRecursion

/-- Time-homogeneous OU transition law with deterministic initial value $x_0$, mean-reversion rate
$b$, elapsed time $t$, and $a$-remainder innovation law $\mu_Z$:
$\delta_{x_0 e^{-bt}} \ast \mu_Z$ (`eq:sol:OU`, `transchf`). -/
def ouTransitionMeasure (μZ : Measure ℝ) (b t x₀ : ℝ) : Measure ℝ :=
  Measure.dirac (x₀ * Real.exp (-b * t)) ∗ μZ

/-- Definitional unfolding of `ouTransitionMeasure`. -/
theorem ouTransitionMeasure_def (μZ : Measure ℝ) (b t x₀ : ℝ) :
    ouTransitionMeasure μZ b t x₀ = Measure.dirac (x₀ * Real.exp (-b * t)) ∗ μZ := rfl

instance instIsProbabilityMeasureOuTransitionMeasure (μZ : Measure ℝ) [IsProbabilityMeasure μZ]
    (b t x₀ : ℝ) : IsProbabilityMeasure (ouTransitionMeasure μZ b t x₀) := by
  rw [ouTransitionMeasure_def]; infer_instance

/-- Characteristic function of the OU transition law (`transchf`):
$\varphi_X(u, t \mid x_0) = e^{i x_0 u e^{-bt}} \varphi_Z(u, t)$. -/
theorem charFun_ouTransitionMeasure (μZ : Measure ℝ) [IsProbabilityMeasure μZ]
    (b t x₀ u : ℝ) :
    charFun (ouTransitionMeasure μZ b t x₀) u =
      Complex.exp (Complex.I * x₀ * u * Real.exp (-b * t)) * charFun μZ u := by
  rw [ouTransitionMeasure_def, charFun_conv, charFun_dirac]
  congr 1; simp only [RCLike.inner_apply, conj_trivial]; congr 1; push_cast; ring

/-- Characteristic-function quotient formula (`arem`): if $\mu_Z$ is an $a$-remainder of $\mu_X$
with $\varphi_X(a u) \ne 0$, then $\varphi_Z(u) = \varphi_X(u) / \varphi_X(a u)$. -/
theorem charFun_aRemainder_div {μX μZ : Measure ℝ} {a : ℝ} (hrem : IsARemainder μX μZ a)
    {u : ℝ} (hne : charFun μX (a * u) ≠ 0) :
    charFun μZ u = charFun μX u / charFun μX (a * u) := by
  have h := hrem.charFun_eq u
  exact (eq_div_iff_mul_eq hne).mpr (by rw [mul_comm, ← h])

/-- Logarithmic-characteristic identity for an $a$-remainder (`eq:ou:cumulants`): if $\mu_Z$ is an
$a$-remainder of $\mu_X$ and both characteristic functions are given by `exp ∘ ψX` and `exp ∘ ψZ`,
then `exp (ψZ u) = exp (ψX u - ψX (a * u))`. -/
theorem cexp_aRemainder_eq_sub {μX μZ : Measure ℝ} {a : ℝ} (hrem : IsARemainder μX μZ a)
    {ψX ψZ : ℝ → ℂ} (hX : ∀ u, charFun μX u = Complex.exp (ψX u))
    (hZ : ∀ u, charFun μZ u = Complex.exp (ψZ u)) (u : ℝ) :
    Complex.exp (ψZ u) = Complex.exp (ψX u - ψX (a * u)) := by
  rw [← hZ u, charFun_aRemainder_div hrem (by rw [hX]; exact Complex.exp_ne_zero _),
    hX u, hX (a * u), ← Complex.exp_sub]

/-- Composition of $a$-remainders: if $\mu_1$ is an $a_1$-remainder of $\mu_X$ and $\mu_2$ is an
$a_2$-remainder of $\mu_X$, then $(\mu_1.\mathrm{map}\,(a_2 \cdot ·)) \ast \mu_2$ is an
$(a_1 a_2)$-remainder of $\mu_X$ (the semigroup composition underlying `eq:ou:recursion`). -/
theorem isARemainder_mul {μX μ₁ μ₂ : Measure ℝ} {a₁ a₂ : ℝ}
    (h₁ : IsARemainder μX μ₁ a₁) (h₂ : IsARemainder μX μ₂ a₂) :
    IsARemainder μX ((μ₁.map (a₂ * ·)) ∗ μ₂) (a₁ * a₂) := by
  let := h₁.isProbabilityMeasure
  let := h₁.isProbabilityMeasure_remainder
  let := h₂.isProbabilityMeasure_remainder
  let : IsProbabilityMeasure (μ₁.map (a₂ * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul a₂).aemeasurable).mpr inferInstance
  rw [isARemainder_iff_charFun]
  intro u
  rw [charFun_conv, charFun_map_mul, show (a₁ * a₂) * u = a₁ * (a₂ * u) by ring,
    ← mul_assoc, ← h₁.charFun_eq (a₂ * u), ← h₂.charFun_eq u]

/-- Discrete-time AR(1) OU skeleton measure recursion (`eq:ou:recursion`) along a time grid
$t_0, t_1, \dots$ from initial distribution $\mu_0$ with innovations $Z_k$ at step $k+1$. -/
def ouRecursion (μ₀ : Measure ℝ) (b : ℝ) (t : ℕ → ℝ) (Z : ℕ → Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ₀
  | m + 1 => ((ouRecursion μ₀ b t Z m).map (Real.exp (-b * (t (m + 1) - t m)) * ·)) ∗ Z m

/-- Definitional base case of `ouRecursion`. -/
@[simp, grind =]
theorem ouRecursion_zero (μ₀ : Measure ℝ) (b : ℝ) (t : ℕ → ℝ) (Z : ℕ → Measure ℝ) :
    ouRecursion μ₀ b t Z 0 = μ₀ := rfl

/-- Definitional step of `ouRecursion`. -/
@[simp, grind =]
theorem ouRecursion_succ (μ₀ : Measure ℝ) (b : ℝ) (t : ℕ → ℝ) (Z : ℕ → Measure ℝ) (m : ℕ) :
    ouRecursion μ₀ b t Z (m + 1) =
      ((ouRecursion μ₀ b t Z m).map (Real.exp (-b * (t (m + 1) - t m)) * ·)) ∗ Z m := rfl

/-- Discrete-time OU recursion (`eq:ou:recursion`): on any time grid $t_0, t_1, \dots$,
if $Z_m$ is the $e^{-b(t_{m+1} - t_m)}$-remainder of $\mu_X$, then starting from $\mu_X$ preserves
$\mu_X$ at every step, and starting from $\delta_{x_0}$ equals
$\delta_{x_0 e^{-b(t_m - t_0)}} \ast \mu_{Z, m}$ for an $e^{-b(t_m - t_0)}$-remainder $\mu_{Z, m}$
of $\mu_X$. -/
theorem ouRecursion_isARemainder {μX : Measure ℝ} (hμX : IsProbabilityMeasure μX)
    {b : ℝ} {t : ℕ → ℝ} {Z : ℕ → Measure ℝ}
    (hZ : ∀ m : ℕ, IsARemainder μX (Z m) (Real.exp (-b * (t (m + 1) - t m)))) :
    ∀ m : ℕ, ∃ μZm : Measure ℝ,
      IsARemainder μX μZm (Real.exp (-b * (t m - t 0))) ∧
      ouRecursion μX b t Z m = μX ∧
      ∀ x₀ : ℝ, ouRecursion (Measure.dirac x₀) b t Z m =
        ouTransitionMeasure μZm b (t m - t 0) x₀ := by
  intro m
  induction m with
  | zero =>
    refine ⟨Measure.dirac 0, ?_, rfl, fun x₀ ↦ by simp [ouTransitionMeasure_def]⟩
    have := hμX
    rw [sub_self, mul_zero, Real.exp_zero, isARemainder_iff_charFun]
    intro u; simp
  | succ m ih =>
    obtain ⟨μZm, hμZm, hstat, hrec⟩ := ih
    let am := Real.exp (-b * (t (m + 1) - t m))
    have hprod : Real.exp (-b * (t m - t 0)) * am = Real.exp (-b * (t (m + 1) - t 0)) := by
      dsimp only [am]; rw [← Real.exp_add]; congr 1; ring
    have hrem' : IsARemainder μX ((μZm.map (am * ·)) ∗ Z m)
        (Real.exp (-b * (t (m + 1) - t 0))) := by
      rw [← hprod]; exact isARemainder_mul hμZm (hZ m)
    refine ⟨(μZm.map (am * ·)) ∗ Z m, hrem', ?_, fun x₀ ↦ ?_⟩
    · rw [ouRecursion_succ, hstat]; exact (hZ m).eq_conv.symm
    · let := hμZm.isProbabilityMeasure_remainder
      let := (hZ m).isProbabilityMeasure_remainder
      let : IsProbabilityMeasure (μZm.map (am * ·)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_const_mul am).aemeasurable).mpr
          inferInstance
      rw [ouRecursion_succ, hrec x₀, ouTransitionMeasure_def, ouTransitionMeasure_def]
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      rw [charFun_conv, charFun_map_mul, charFun_conv, charFun_conv, charFun_conv,
        charFun_map_mul, charFun_dirac, charFun_dirac]
      simp only [RCLike.inner_apply, conj_trivial]
      have hexp_eq : am * u * (x₀ * Real.exp (-b * (t m - t 0))) =
          u * (x₀ * Real.exp (-b * (t (m + 1) - t 0))) := by
        calc am * u * (x₀ * Real.exp (-b * (t m - t 0)))
            = u * (x₀ * (Real.exp (-b * (t m - t 0)) * am)) := by ring
          _ = u * (x₀ * Real.exp (-b * (t (m + 1) - t 0))) := by rw [hprod]
      change Complex.exp (↑(am * u * (x₀ * Real.exp (-b * (t m - t 0)))) * Complex.I) *
          charFun μZm (am * u) * charFun (Z m) u =
        Complex.exp (↑(u * (x₀ * Real.exp (-b * (t (m + 1) - t 0)))) * Complex.I) *
          (charFun μZm (am * u) * charFun (Z m) u)
      rw [hexp_eq, mul_assoc]

end TransitionAndRecursion

section StationaryAndBDLP

private lemma subordinator_integrableOn_Ioc_mul {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y))) :
    IntegrableOn (fun y : ℝ ↦ y * νL y) (Ioc 0 1) := by
  have h1 := hsub.2
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas.ennreal_ofReal ENNReal.measurable_ofReal
    measurableSet_Ioo] at h1
  refine ⟨(measurable_id.mul hmeas).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  refine (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_).trans_lt h1
  simp only [Pi.mul_apply, Real.eNorm_eq_ofReal (mul_nonneg hy.1.le (hnn y)),
    ENNReal.ofReal_mul hy.1.le, mul_comm]

private lemma subordinator_integrableOn_Ioi_one {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y))) :
    IntegrableOn νL (Ioi 1) := by
  have hfin := hsub.1.1.measure_norm_ge_lt_top one_pos
  have hle : (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)) (Ioi 1) < ∞ :=
    (measure_mono (show Ioi (1 : ℝ) ⊆ {x : ℝ | (1 : ℝ) ≤ ‖x‖} from fun x hx ↦ by
      simpa [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hx)] using hx.le)).trans_lt hfin
  rw [withDensity_apply _ measurableSet_Ioi] at hle
  exact ⟨hmeas.aestronglyMeasurable,
    (setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ Real.eNorm_eq_ofReal (hnn y)).trans_lt hle⟩

private lemma subordinator_integrableOn_Ici {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {x : ℝ} (hx : 0 < x) : IntegrableOn νL (Ici x) := by
  have hfin := hsub.1.1.measure_norm_ge_lt_top hx
  have hle : (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)) (Ici x) < ∞ :=
    (measure_mono (show Ici x ⊆ {y : ℝ | x ≤ ‖y‖} from fun y hy ↦ by
      simpa [Real.norm_eq_abs, abs_of_pos (hx.trans_le hy)] using hy)).trans_lt hfin
  rw [withDensity_apply _ measurableSet_Ici] at hle
  exact ⟨hmeas.aestronglyMeasurable,
    (setLIntegral_congr_fun measurableSet_Ici fun y _ ↦ Real.eNorm_eq_ofReal (hnn y)).trans_lt hle⟩

private lemma ouStationary_tonelli_ennreal {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {T b : ℝ} (hT : 0 < T) (hb : 0 < b)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x * ouStationaryLevyDensity νL T b x) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (νL y / (T * b)) *
        ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal (f x / x) := by
  have hTb : 0 < T * b := mul_pos hT hb
  have hinner (x : ℝ) (hx : 0 < x) :
      ENNReal.ofReal (f x * ouStationaryLevyDensity νL T b x) =
        ∫⁻ y in Ioi (0 : ℝ), Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
          (fun p ↦ ENNReal.ofReal (f p.1 / (T * b * p.1) * νL p.2)) (x, y) := by
    have hint_y := subordinator_integrableOn_Ici hmeas hnn hsub hx
    have h_ofR : ENNReal.ofReal (∫ y in Ici x, νL y) = ∫⁻ y in Ici x, ENNReal.ofReal (νL y) :=
      ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ hnn)
    have hfx := hf_nn x hx
    rw [ouStationaryLevyDensity_def, ouStationaryTailU_of_pos _ hx, abs_of_pos hx,
      show f x * ((∫ y in Ici x, νL y) / (T * b * x)) =
        (f x / (T * b * x)) * ∫ y in Ici x, νL y by ring,
      ENNReal.ofReal_mul (div_nonneg hfx (mul_nonneg hTb.le hx.le)), h_ofR,
      ← lintegral_const_mul _ hmeas.ennreal_ofReal,
      ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Ici x
    · have hy0 : y ∈ Ioi (0 : ℝ) := hx.trans_le hy
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy0,
        Set.indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} from hy),
        ENNReal.ofReal_mul (div_nonneg hfx (mul_nonneg hTb.le hx.le))]
    · have hy' : (x, y) ∉ {p : ℝ × ℝ | p.1 ≤ p.2} := hy
      by_cases hy0 : y ∈ Ioi (0 : ℝ)
      · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem hy0, Set.indicator_of_notMem hy']
      · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy0]
  have hprod_meas : Measurable fun p : ℝ × ℝ ↦
      Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
        (fun p ↦ ENNReal.ofReal (f p.1 / (T * b * p.1) * νL p.2)) p :=
    (ENNReal.measurable_ofReal.comp
      (((hf_meas.comp measurable_fst).div (measurable_const.mul measurable_fst)).mul
        (hmeas.comp measurable_snd))).indicator (measurableSet_le measurable_fst measurable_snd)
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_lintegral_swap hprod_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  have hmul_c : ENNReal.ofReal (νL y / (T * b)) *
      ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal (f x / x) =
      ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal (νL y / (T * b)) * ENNReal.ofReal (f x / x) :=
    (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hf_meas.div measurable_id))).symm
  rw [hmul_c, ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Ioc (0 : ℝ) y
  · have hx0 : x ∈ Ioi (0 : ℝ) := hx.1
    have hxy : (x, y) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} := hx.2
    simp only [Set.indicator_of_mem hx0, Set.indicator_of_mem hxy, Set.indicator_of_mem hx,
      ← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le)]
    congr 1; ring
  · by_cases hx0 : x ∈ Ioi (0 : ℝ)
    · have hxy' : ¬ (x ≤ y) := fun h ↦ hx ⟨hx0, h⟩
      simp [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | p.1 ≤ p.2} from hxy')]
    · simp [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hx]

private lemma lintegral_Ioc_one_inv_eq_log {y : ℝ} (hy : 1 < y) :
    ∫⁻ x in Ioc (1 : ℝ) y, ENNReal.ofReal x⁻¹ = ENNReal.ofReal (Real.log y) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc (1 : ℝ) y) :=
    continuousOn_inv₀.mono fun _ hx ↦ (zero_lt_one.trans_le hx.1).ne'
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) y, HasDerivAt Real.log x⁻¹ x := fun x hx ↦ by
    rw [uIcc_of_le hy.le] at hx
    exact Real.hasDerivAt_log (zero_lt_one.trans_le hx.1).ne'
  have hint : ∫ x in (1 : ℝ)..y, x⁻¹ = Real.log y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc hy.le), Real.log_one, sub_zero]
  rw [← hint, intervalIntegral.integral_of_le hy.le,
    ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr <| ae_of_all _ fun x hx ↦
        inv_nonneg.mpr (zero_le_one.trans hx.1.le))]

private lemma measurable_ouStationaryLevyDensity_sub {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    (T b : ℝ) : Measurable (ouStationaryLevyDensity νL T b) :=
  ((measurable_ouStationaryTailU hnn
    (fun _ hr ↦ integrableOn_zero.congr_fun (fun y hy ↦ (hzero y (hy.trans hr.le)).symm)
      measurableSet_Iic)
    (fun _ hr ↦ subordinator_integrableOn_Ici hmeas hnn hsub hr)).div
    (measurable_const.mul continuous_abs.measurable))

/-- Under Sato's logarithmic-moment condition
$\int_1^\infty \log y\,\nu_L(y)\,\mathrm{d}y < \infty$, the OU stationary Lévy density
`ouStationaryLevyDensity νL T b` defines a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_ouStationaryLevyDensity {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    (hlog : IntegrableOn (fun y : ℝ ↦ Real.log y * νL y) (Ioi 1))
    {T b : ℝ} (hT : 0 < T) (hb : 0 < b) :
    IsSubordinatorLevyMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (ouStationaryLevyDensity νL T b x)) := by
  have hTb : 0 < T * b := mul_pos hT hb
  have hmeas_stat : Measurable (ouStationaryLevyDensity νL T b) :=
    measurable_ouStationaryLevyDensity_sub hmeas hnn hzero hsub T b
  have hzero_stat : ∀ x ≤ 0, ouStationaryLevyDensity νL T b x = 0 := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hxn
    · simp
    · rw [ouStationaryLevyDensity_def, ouStationaryTailU_of_neg _ hxn,
        setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ∈ Iic x) ↦
          hzero y (hy.trans hxn.le),
        zero_div]
  have hlt : ∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (min x 1 * ouStationaryLevyDensity νL T b x) < ⊤ := by
    rw [ouStationary_tonelli_ennreal hmeas hnn hsub hT hb
      (f := fun x : ℝ ↦ min x 1) (measurable_id.min measurable_const)
      fun _ hx ↦ le_min hx.le zero_le_one]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ by by_cases h1 : y ≤ 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (not_le.mp h1)],
        fun h ↦ h.elim (·.1) zero_lt_one.trans⟩
    rw [hsplit]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · have hbd1 : ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (νL y / (T * b)) *
          ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal (min x 1 / x) ≤
          ENNReal.ofReal (T * b)⁻¹ * ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (y * νL y) := by
        rw [← lintegral_const_mul (f := fun y : ℝ ↦ ENNReal.ofReal (y * νL y))
          _ ((measurable_id.mul hmeas).ennreal_ofReal)]
        refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun y hy ↦ ?_)
        have hin : ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal (min x 1 / x) ≤ ENNReal.ofReal y := by
          calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) y, (1 : ℝ≥0∞) :=
                setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x hx ↦ by
                  rw [min_eq_left (hx.2.trans hy.2), div_self hx.1.ne', ENNReal.ofReal_one])
            _ = ENNReal.ofReal y := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
        refine (mul_le_mul_right hin _).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hTb.le)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      exact hbd1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦
          (Real.eNorm_eq_ofReal (mul_nonneg hy.1.le (hnn y))).symm).trans_lt
          (subordinator_integrableOn_Ioc_mul hmeas hnn hsub).2))
    · have hbd2 : ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (νL y / (T * b)) *
          ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal (min x 1 / x) ≤
          ENNReal.ofReal (T * b)⁻¹ *
            ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal ((1 + Real.log y) * νL y) := by
        rw [← lintegral_const_mul (f := fun y : ℝ ↦ ENNReal.ofReal ((1 + Real.log y) * νL y)) _
          (((measurable_const.add Real.measurable_log).mul hmeas).ennreal_ofReal)]
        refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun y hy ↦ ?_)
        have hsp : Ioc (0 : ℝ) y = Ioc 0 1 ∪ Ioc 1 y :=
          (Ioc_union_Ioc_eq_Ioc zero_le_one hy.le).symm
        have hin : ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal (min x 1 / x) ≤
            ENNReal.ofReal (1 + Real.log y) := by
          rw [hsp]
          refine (lintegral_union_le _ _ _).trans ?_
          have h1 : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (min x 1 / x) = 1 := by
            rw [setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
                rw [min_eq_left hx.2, div_self hx.1.ne', ENNReal.ofReal_one],
              setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul]
          have h2 : ∫⁻ x in Ioc (1 : ℝ) y, ENNReal.ofReal (min x 1 / x) =
              ENNReal.ofReal (Real.log y) := by
            rw [← lintegral_Ioc_one_inv_eq_log hy]
            refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
            rw [min_eq_right hx.1.le, one_div]
          rw [h1, h2, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (Real.log_nonneg hy.le)]
        refine (mul_le_mul_right hin _).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hTb.le)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      have hint_comb : IntegrableOn (fun y : ℝ ↦ (1 + Real.log y) * νL y) (Ioi 1) := by
        have := (subordinator_integrableOn_Ioi_one hmeas hnn hsub).add hlog
        exact this.congr_fun (fun y _ ↦ by dsimp; ring) measurableSet_Ioi
      refine hbd2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      exact (setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
        (Real.eNorm_eq_ofReal (mul_nonneg (by linarith [Real.log_nonneg hy.le])
          (hnn y))).symm).trans_lt hint_comb.2
  have hsmall : IntegrableOn (fun x : ℝ ↦ x * ouStationaryLevyDensity νL T b x) (Ioo 0 1) := by
    refine ⟨(measurable_id.mul hmeas_stat).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x in Ioo (0 : ℝ) 1, ‖x * ouStationaryLevyDensity νL T b x‖ₑ
        = ∫⁻ x in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (min x 1 * ouStationaryLevyDensity νL T b x) :=
          setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            rw [Real.eNorm_eq_ofReal (mul_nonneg hx.1.le
              (ouStationaryLevyDensity_nonneg hnn hT.le hb.le x)), min_eq_left hx.2.le]
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
      _ < ⊤ := hlt
  have hlarge : IntegrableOn (ouStationaryLevyDensity νL T b) (Ici 1) := by
    refine ⟨hmeas_stat.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x in Ici (1 : ℝ), ‖ouStationaryLevyDensity νL T b x‖ₑ
        = ∫⁻ x in Ici (1 : ℝ),
            ENNReal.ofReal (min x 1 * ouStationaryLevyDensity νL T b x) :=
          setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ by
            rw [Real.eNorm_eq_ofReal (ouStationaryLevyDensity_nonneg hnn hT.le hb.le x),
              min_eq_right hx, one_mul]
      _ ≤ _ := lintegral_mono_set (Ici_subset_Ioi.mpr zero_lt_one)
      _ < ⊤ := hlt
  exact isSubordinatorLevyMeasure_withDensity hmeas_stat
    (ouStationaryLevyDensity_nonneg hnn hT.le hb.le) hzero_stat hsmall hlarge

private lemma norm_cexp_I_mul_sub_one_le_ou (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - 1‖ ≤ min |θ| 2 := by
  refine le_min ?_ ((norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp]; simp; norm_num))
  have hftc : ∫ v in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * v) =
      Complex.exp (Complex.I * θ) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ ↦ Complex.exp (Complex.I * w))
      (fun w _ ↦ by simpa [mul_comm] using
        ((Complex.ofRealCLM.hasDerivAt (x := w)).const_mul Complex.I).cexp)
      ((by fun_prop : Continuous fun w : ℝ ↦ _).intervalIntegrable _ _)]; simp
  rw [← hftc]
  simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun v : ℝ ↦ Complex.I * Complex.exp (Complex.I * v)) (a := 0) (b := θ)
    fun v _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; simp

private lemma continuous_pureJumpCharExp {ν : Measure ℝ} (hν : IsFiniteVariationLevyMeasure ν)
    (γ₀ : ℝ) : Continuous (pureJumpCharExp ν γ₀) := by
  have hmin : Integrable (fun x : ℝ ↦ min |x| 1) ν :=
    ⟨by fun_prop, (lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal (le_min (abs_nonneg x) zero_le_one),
        Real.norm_eq_abs]).trans_lt hν.2⟩
  refine Continuous.add (by fun_prop) (continuous_iff_continuousAt.mpr fun v₀ ↦ ?_)
  have hcont_int : ContinuousAt
      (fun v : ℝ ↦ ∫ x, (Complex.exp (Complex.I * v * x) - 1) ∂ν) v₀ := by
    refine continuousAt_of_dominated (bound := fun x ↦ max (|v₀| + 1) 2 * min |x| 1)
      (.of_forall fun _ ↦ (by fun_prop)) ?_ ((hmin.const_mul _))
      (ae_of_all _ fun x ↦ (Continuous.sub (Complex.continuous_exp.comp (by fun_prop))
        continuous_const).continuousAt)
    filter_upwards [Metric.ball_mem_nhds v₀ zero_lt_one] with v hv
    filter_upwards with x
    have hv_bd : |v| ≤ |v₀| + 1 := by
      have hsub := abs_sub_abs_le_abs_sub v v₀
      rw [Metric.mem_ball, Real.dist_eq] at hv; linarith
    rw [show Complex.I * (v : ℂ) * (x : ℂ) = Complex.I * ((v * x : ℝ) : ℂ) by push_cast; ring]
    refine (norm_cexp_I_mul_sub_one_le_ou (v * x)).trans ?_
    rw [abs_mul]
    rcases le_total |x| 1 with hx | hx
    · rw [min_eq_left hx]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
        (hv_bd.trans (le_max_left _ _)) (abs_nonneg x))
    · rw [min_eq_right hx, mul_one]
      exact (min_le_right _ _).trans (le_max_right _ _)
  exact hcont_int

/-- Stationary–BDLP logarithmic-characteristic identity (`statlch`): for a pure-jump subordinator
BDLP with density $\nu_L$ satisfying Sato's log-moment condition,
$\overline{\psi}_X(u) = \frac{1}{T} \int_0^{+\infty} \psi_L(u e^{-b s})\,\mathrm{d}s$. -/
theorem pureJumpCharExp_ouStationary {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    (hlog : IntegrableOn (fun y : ℝ ↦ Real.log y * νL y) (Ioi 1))
    {T b : ℝ} (hT : 0 < T) (hb : 0 < b) (u : ℝ) :
    IntegrableOn (fun s : ℝ ↦
        pureJumpCharExp (volume.withDensity fun x ↦ ENNReal.ofReal (νL x)) 0
          (u * Real.exp (-b * s))) (Ioi 0) ∧
      (1 / (T : ℂ)) * ∫ s in Ioi (0 : ℝ),
          pureJumpCharExp (volume.withDensity fun x ↦ ENNReal.ofReal (νL x)) 0
            (u * Real.exp (-b * s)) =
        pureJumpCharExp
          (volume.withDensity fun x ↦ ENNReal.ofReal (ouStationaryLevyDensity νL T b x)) 0 u := by
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (νL x)
  let νStat : Measure ℝ :=
    volume.withDensity fun x ↦ ENNReal.ofReal (ouStationaryLevyDensity νL T b x)
  have hfv : IsFiniteVariationLevyMeasure ν :=
    (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsub).2
  have hstat := isSubordinatorLevyMeasure_ouStationaryLevyDensity hmeas hnn hzero hsub hlog hT hb
  have hfv_stat := (isSubordinatorLevyMeasure_iff_finiteVariation.mp hstat).2
  have hmeas_lhs : Measurable fun s : ℝ ↦ pureJumpCharExp ν 0 (u * Real.exp (-b * s)) :=
    ((continuous_pureJumpCharExp hfv 0).comp (by fun_prop)).measurable
  have hfin_prod :
      ∫⁻ s in Ioi (0 : ℝ), ‖pureJumpCharExp ν 0 (u * Real.exp (-b * s))‖ₑ < ⊤ := by
    have hnorm_s (s : ℝ) :
        ‖pureJumpCharExp ν 0 (u * Real.exp (-b * s))‖ₑ ≤
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (min (|u| * Real.exp (-b * s) * y) 2 * νL y) := by
      have heq_s : pureJumpCharExp ν 0 (u * Real.exp (-b * s)) =
          ∫ y in Ioi (0 : ℝ),
            (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1) * ((νL y : ℝ) : ℂ) := by
        rw [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
          integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun y hy ↦ by
            rw [hzero y (not_lt.mp hy), ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [ENNReal.toReal_ofReal (hnn y), Complex.real_smul, mul_comm, Complex.ofReal_mul]
      rw [heq_s]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun y hy ↦ ?_)
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (hnn y), ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hnn y))
      rw [show Complex.I * ((u : ℂ) * ((Real.exp (-b * s) : ℝ) : ℂ)) * (y : ℂ) =
          Complex.I * (((u * Real.exp (-b * s) * y : ℝ) : ℂ)) by push_cast; ring]
      refine (norm_cexp_I_mul_sub_one_le_ou _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hy]
    have hton :
        (∫⁻ s in Ioi (0 : ℝ),
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (min (|u| * Real.exp (-b * s) * y) 2 * νL y)) =
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (νL y) *
            ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (min (|u| * Real.exp (-b * s) * y) 2) := by
      have hm : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (min (|u| * Real.exp (-b * p.1) * p.2) 2 * νL p.2) := by fun_prop
      rw [lintegral_lintegral_swap hm.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [← ENNReal.ofReal_mul (hnn y), mul_comm (νL y)]
    have hinner_s (y : ℝ) (hy : 0 < y) :
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (min (|u| * Real.exp (-b * s) * y) 2) ≤
          ENNReal.ofReal ((|u| / b) * min y 1 + (2 / b) * max (Real.log y) 0) := by
      have hexp_int (c : ℝ) :
          ∫⁻ s in Ioi c, ENNReal.ofReal (Real.exp (-b * s)) =
            ENNReal.ofReal (Real.exp (-b * c) / b) := by
        have hderiv : ∀ s : ℝ, HasDerivAt (fun w : ℝ ↦ -(Real.exp (-b * w) / b))
            (Real.exp (-b * s)) s := fun s ↦ by
          convert (((hasDerivAt_id s).const_mul (-b)).exp.div_const (-b)) using 1
          · ext w; dsimp only [id_eq]; ring
          · simp [hb.ne']
        have htend : Tendsto (fun w : ℝ ↦ -(Real.exp (-b * w) / b)) atTop (𝓝 0) := by
          have hb_neg : Tendsto (fun w : ℝ ↦ -b * w) atTop atBot :=
            tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb)
          simpa using ((Real.tendsto_exp_atBot.comp hb_neg).div_const b).neg
        have hint_ev : IntegrableOn (fun s : ℝ ↦ Real.exp (-b * s)) (Ioi c) :=
          integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) c
        have hval := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun w ↦ -(Real.exp (-b * w) / b))
          (by fun_prop) (fun s _ ↦ hderiv s) hint_ev htend
        rw [zero_sub, neg_neg] at hval
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_ev
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      rcases le_total y 1 with hy1 | hy1
      · calc _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((|u| * y) * Real.exp (-b * s)) :=
              setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s _ ↦
                ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans_eq (by ring)))
          _ = ENNReal.ofReal (|u| * y) *
                ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * s)) := by
              rw [← lintegral_const_mul _ (by fun_prop)]
              exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
                ENNReal.ofReal_mul (mul_nonneg (abs_nonneg u) hy.le)
          _ = ENNReal.ofReal ((|u| / b) * min y 1 + (2 / b) * max (Real.log y) 0) := by
              rw [hexp_int 0, mul_zero, Real.exp_zero,
                ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg u) hy.le),
                min_eq_left hy1, max_eq_right (Real.log_nonpos hy.le hy1)]
              congr 1; ring
      · let s₀ : ℝ := Real.log y / b
        have hs₀ : 0 ≤ s₀ := div_nonneg (Real.log_nonneg hy1) hb.le
        have hsp : Ioi (0 : ℝ) = Ioc 0 s₀ ∪ Ioi s₀ := by
          ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
          exact ⟨fun h ↦ by
              by_cases hs : s ≤ s₀ <;> [exact Or.inl ⟨h, hs⟩; exact Or.inr (not_le.mp hs)],
            fun h ↦ h.elim (·.1) (hs₀.trans_lt)⟩
        rw [hsp]
        refine (lintegral_union_le _ _ _).trans ?_
        have hA : ∫⁻ s in Ioc 0 s₀, ENNReal.ofReal (min (|u| * Real.exp (-b * s) * y) 2) ≤
            ENNReal.ofReal ((2 / b) * Real.log y) := by
          calc _ ≤ ∫⁻ _ in Ioc 0 s₀, ENNReal.ofReal 2 :=
                setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun _ _ ↦
                  ENNReal.ofReal_le_ofReal (min_le_right _ _))
            _ = ENNReal.ofReal ((2 / b) * Real.log y) := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
                  ← ENNReal.ofReal_mul zero_le_two]
                congr 1; dsimp [s₀]; ring
        have hB : ∫⁻ s in Ioi s₀, ENNReal.ofReal (min (|u| * Real.exp (-b * s) * y) 2) ≤
            ENNReal.ofReal (|u| / b) := by
          calc _ ≤ ∫⁻ s in Ioi s₀, ENNReal.ofReal ((|u| * y) * Real.exp (-b * s)) :=
                setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s _ ↦
                  ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans_eq (by ring)))
            _ = ENNReal.ofReal (|u| * y) * ∫⁻ s in Ioi s₀, ENNReal.ofReal (Real.exp (-b * s)) := by
                rw [← lintegral_const_mul _ (by fun_prop)]
                exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
                  ENNReal.ofReal_mul (mul_nonneg (abs_nonneg u) hy.le)
            _ = ENNReal.ofReal (|u| / b) := by
                rw [hexp_int s₀, ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg u) hy.le)]
                congr 1
                have hexp_s₀ : Real.exp (-b * s₀) = y⁻¹ := by
                  rw [show -b * s₀ = -Real.log y by dsimp [s₀]; field_simp [hb.ne'],
                    Real.exp_neg, Real.exp_log hy]
                rw [hexp_s₀]; field_simp [hy.ne']
        refine (add_le_add hA hB).trans ?_
        have hlog_nn := Real.log_nonneg hy1
        rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hlog_nn) (by positivity),
          min_eq_right hy1, max_eq_left hlog_nn]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have hbd_y :
        (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (νL y) *
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (min (|u| * Real.exp (-b * s) * y) 2)) ≤
          ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (((|u| / b) * min y 1 + (2 / b) * max (Real.log y) 0) * νL y) := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun y hy ↦ ?_)
      refine (mul_le_mul' le_rfl (hinner_s y hy)).trans ?_
      rw [← ENNReal.ofReal_mul (hnn y), mul_comm (νL y)]
    have hsplit_y : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ by by_cases h1 : y ≤ 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (not_le.mp h1)],
        fun h ↦ h.elim (·.1) zero_lt_one.trans⟩
    have htop_y :
        ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (((|u| / b) * min y 1 + (2 / b) * max (Real.log y) 0) * νL y) < ⊤ := by
      rw [hsplit_y]
      refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · have h1 := (subordinator_integrableOn_Ioc_mul hmeas hnn hsub).const_mul (|u| / b)
        refine (setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_).trans_lt h1.2
        have hynn := hnn y
        have hy0 := hy.1.le
        rw [min_eq_left hy.2, max_eq_right (Real.log_nonpos hy0 hy.2), mul_zero, add_zero,
          Real.eNorm_eq_ofReal (by positivity), mul_assoc]
      · have hint2 : IntegrableOn (fun y : ℝ ↦ (|u| / b) * νL y + (2 / b) * (Real.log y * νL y))
            (Ioi 1) :=
          ((subordinator_integrableOn_Ioi_one hmeas hnn hsub).const_mul (|u| / b)).add
            (hlog.const_mul (2 / b))
        refine (setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_).trans_lt hint2.2
        rw [min_eq_right hy.le, max_eq_left (Real.log_nonneg hy.le), mul_one,
          Real.eNorm_eq_ofReal (by
            have h1 := Real.log_nonneg hy.le; have := hnn y; positivity),
          add_mul, mul_assoc]
    exact (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s _ ↦ hnorm_s s)).trans_lt
      (hton.trans_lt (hbd_y.trans_lt htop_y))
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ pureJumpCharExp ν 0 (u * Real.exp (-b * s)))
      (Ioi 0) := ⟨hmeas_lhs.aestronglyMeasurable, hfin_prod⟩
  refine ⟨hint_lhs, ?_⟩
  have htend_lhs : Tendsto (fun t : ℝ ↦ (1 / (T : ℂ)) * ∫ s in (0 : ℝ)..t,
      pureJumpCharExp ν 0 (u * Real.exp (-b * s))) atTop
      (𝓝 ((1 / (T : ℂ)) * ∫ s in Ioi (0 : ℝ),
        pureJumpCharExp ν 0 (u * Real.exp (-b * s)))) :=
    ((intervalIntegral_tendsto_integral_Ioi (a := 0) hint_lhs tendsto_id).const_mul
      (1 / (T : ℂ))).congr (fun _ ↦ rfl)
  have htend_rhs : Tendsto (fun t : ℝ ↦
      pureJumpCharExp (volume.withDensity fun x ↦
        ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)) 0 u) atTop
      (𝓝 (pureJumpCharExp νStat 0 u)) := by
    have heq_t (t : ℝ) :
        pureJumpCharExp (volume.withDensity fun x ↦
            ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)) 0 u =
          ∫ x in Ioi (0 : ℝ), (Complex.exp (Complex.I * u * x) - 1) *
            ((ouTransitionLevyDensity νL T b t x : ℝ) : ℂ) := by
      rw [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_ouTransitionLevyDensity hmeas hnn T b t).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
          have hxz : ouTransitionLevyDensity νL T b t x = 0 := by
            rcases (not_lt.mp hx).eq_or_lt with rfl | hxn
            · simp
            · rw [ouTransitionLevyDensity_of_neg _ _ _ _ hxn,
                setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ∈ Icc _ x) ↦
                  hzero y (hy.2.trans hxn.le),
                zero_div]
          rw [hxz, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [ENNReal.toReal_ofReal (ouTransitionLevyDensity_nonneg hnn hT.le hb.le t x),
        Complex.real_smul, mul_comm]
    have hmeas_stat := measurable_ouStationaryLevyDensity_sub hmeas hnn hzero hsub T b
    have heq_stat :
        pureJumpCharExp νStat 0 u =
          ∫ x in Ioi (0 : ℝ), (Complex.exp (Complex.I * u * x) - 1) *
            ((ouStationaryLevyDensity νL T b x : ℝ) : ℂ) := by
      rw [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
        integral_withDensity_eq_integral_toReal_smul hmeas_stat.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
          have hxz : ouStationaryLevyDensity νL T b x = 0 := by
            rcases (not_lt.mp hx).eq_or_lt with rfl | hxn
            · simp
            · rw [ouStationaryLevyDensity_def, ouStationaryTailU_of_neg _ hxn,
                setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ∈ Iic x) ↦
                  hzero y (hy.trans hxn.le),
                zero_div]
          rw [hxz, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [ENNReal.toReal_ofReal (ouStationaryLevyDensity_nonneg hnn hT.le hb.le x),
        Complex.real_smul, mul_comm]
    simp_rw [heq_t]
    rw [heq_stat]
    have hbound_int : IntegrableOn (fun x : ℝ ↦
        ‖Complex.exp (Complex.I * u * x) - 1‖ * ouStationaryLevyDensity νL T b x) (Ioi 0) := by
      have hint_stat := integrable_cexp_sub_one_of_isFiniteVariation hfv_stat u
      have hsmul := (integrable_withDensity_iff_integrable_smul₀'
        hmeas_stat.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hint_stat.norm
      refine hsmul.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [ENNReal.toReal_ofReal (ouStationaryLevyDensity_nonneg hnn hT.le hb.le x),
        smul_eq_mul, mul_comm]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ ‖Complex.exp (Complex.I * u * x) - 1‖ * ouStationaryLevyDensity νL T b x)
      (Filter.Eventually.of_forall fun t ↦ (((Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable)).sub
        measurable_const).mul (Complex.continuous_ofReal.measurable.comp
          (measurable_ouTransitionLevyDensity hmeas hnn T b t))).aestronglyMeasurable)
      (Filter.eventually_atTop.mpr ⟨0, fun t _ ↦ ?_⟩) hbound_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (ouTransitionLevyDensity_nonneg hnn hT.le hb.le t x)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [ouTransitionLevyDensity_of_pos _ _ _ _ hx, ouStationaryLevyDensity_def,
        ouStationaryTailU_of_pos _ hx]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hT.le hb.le) (abs_nonneg x))
      exact setIntegral_mono_set (subordinator_integrableOn_Ici hmeas hnn hsub hx)
        (ae_of_all _ hnn) Icc_subset_Ici_self.eventuallySubset
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      refine tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
      rw [ouStationaryLevyDensity_def, ouStationaryTailU_of_pos _ hx]
      have hdiv : Tendsto (fun t : ℝ ↦ x / Real.exp (-b * t)) atTop atTop := by
        have hb_at : Tendsto (fun t : ℝ ↦ b * t) atTop atTop :=
          tendsto_id.const_mul_atTop hb
        have heq : (fun t : ℝ ↦ x / Real.exp (-b * t)) = fun t ↦ x * Real.exp (b * t) := by
          ext t; rw [neg_mul, Real.exp_neg, div_inv_eq_mul]
        rw [heq]; exact (Real.tendsto_exp_atTop.comp hb_at).const_mul_atTop hx
      have htend_I : Tendsto (fun M : ℝ ↦ ∫ y in Icc x M, νL y) atTop
          (𝓝 (∫ y in Ici x, νL y)) := by
        have hI := intervalIntegral_tendsto_integral_Ioi (a := x)
          ((subordinator_integrableOn_Ici hmeas hnn hsub hx).mono_set Ioi_subset_Ici_self)
          tendsto_id
        rw [integral_Ici_eq_integral_Ioi]
        refine hI.congr' (eventually_atTop.mpr ⟨x, fun M hM ↦ ?_⟩)
        dsimp only [id_eq]
        rw [intervalIntegral.integral_of_le hM, integral_Icc_eq_integral_Ioc]
      have h_num := htend_I.comp hdiv
      have h_ou := h_num.div_const (T * b * |x|)
      refine h_ou.congr' (eventually_atTop.mpr ⟨0, fun t _ ↦ ?_⟩)
      dsimp only [Function.comp_apply]
      rw [ouTransitionLevyDensity_of_pos _ _ _ _ hx]
  have hev : (fun t : ℝ ↦ (1 / (T : ℂ)) * ∫ s in (0 : ℝ)..t,
        pureJumpCharExp ν 0 (u * Real.exp (-b * s))) =ᶠ[atTop]
      fun t : ℝ ↦ pureJumpCharExp (volume.withDensity fun x ↦
        ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)) 0 u := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact pureJumpCharExp_ouTransition hmeas hnn hzero hsub hT hb ht u
  exact tendsto_nhds_unique (htend_lhs.congr' hev) htend_rhs

/-- Remainder relationship between the OU stationary distribution and the OU transition innovation
law (`eq:ou:cumulants` & `statlch`): for any $t \ge 0$, `pureJumpLevyMeasure` of
`ouTransitionLevyDensity νL T b t` is an `exp (-b * t)`-remainder of `pureJumpLevyMeasure` of
`ouStationaryLevyDensity νL T b`. -/
theorem isARemainder_ouStationary_ouTransition {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    (hlog : IntegrableOn (fun y : ℝ ↦ Real.log y * νL y) (Ioi 1))
    {T b t : ℝ} (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) :
    let νStat := volume.withDensity fun x ↦ ENNReal.ofReal (ouStationaryLevyDensity νL T b x)
    let νZ := volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)
    let hfvStat := (isSubordinatorLevyMeasure_iff_finiteVariation.mp
      (isSubordinatorLevyMeasure_ouStationaryLevyDensity hmeas hnn hzero hsub hlog hT hb)).2
    let hfvZ := (isSubordinatorLevyMeasure_iff_finiteVariation.mp
      (isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht)).2
    IsARemainder (pureJumpLevyMeasure 0 νStat hfvStat) (pureJumpLevyMeasure 0 νZ hfvZ)
      (Real.exp (-b * t)) := by
  intro νStat νZ hfvStat hfvZ
  let ν := volume.withDensity fun y ↦ ENNReal.ofReal (νL y)
  rw [isARemainder_iff_charFun]
  intro u
  rw [charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure,
    pureJumpCharFun_def, pureJumpCharFun_def, pureJumpCharFun_def,
    Complex.ofReal_one, one_mul, one_mul, one_mul, ← Complex.exp_add]
  congr 1
  have h0 := (pureJumpCharExp_ouStationary hmeas hnn hzero hsub hlog hT hb u)
  have h1 := (pureJumpCharExp_ouStationary hmeas hnn hzero hsub hlog hT hb (Real.exp (-b * t) * u))
  have ht_eq := pureJumpCharExp_ouTransition hmeas hnn hzero hsub hT hb ht u
  rw [← h0.2, ← h1.2, ← ht_eq]
  let f : ℝ → ℂ := fun s ↦ pureJumpCharExp ν 0 (u * Real.exp (-b * s))
  have hf_shift : (fun s : ℝ ↦ pureJumpCharExp ν 0 (Real.exp (-b * t) * u * Real.exp (-b * s))) =
      fun s ↦ f (s + t) := by
    ext s; dsimp [f]; congr 1
    rw [show -b * (s + t) = -b * t + -b * s by ring, Real.exp_add]; ring
  have hIoi_t : ∫ s in Ioi (0 : ℝ), f (s + t) = ∫ w in Ioi t, f w := by
    have hcomp := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun w : ℝ ↦
      if 0 < w - t then f w else 0) t
    have hl : (∫ s : ℝ, if 0 < s + t - t then f (s + t) else 0) =
        ∫ s in Ioi (0 : ℝ), f (s + t) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp [Set.indicator_apply, Set.mem_Ioi]
    have hr : (∫ w : ℝ, if 0 < w - t then f w else 0) = ∫ w in Ioi t, f w := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      simp [Set.indicator_apply, Set.mem_Ioi, sub_pos]
    rw [← hl, ← hr]; exact hcomp
  have hsplit : (∫ s in Ioi (0 : ℝ), f s) =
      (∫ s in Ioc (0 : ℝ) t, f s) + ∫ w in Ioi t, f w := by
    rw [← setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc (0 : ℝ) t) (h2 : _ ∈ Ioi t) ↦ not_le.mpr h2 h1.2)
      measurableSet_Ioi (h0.1.mono_set Ioc_subset_Ioi_self)
      (h0.1.mono_set (Ioi_subset_Ioi ht)), Ioc_union_Ioi_eq_Ioi ht]
  rw [hf_shift, hIoi_t, hsplit, intervalIntegral.integral_of_le ht]
  change (1 / (T : ℂ)) * ((∫ s in Ioc 0 t, f s) + ∫ w in Ioi t, f w) =
    (1 / (T : ℂ)) * (∫ w in Ioi t, f w) + (1 / (T : ℂ)) * (∫ s in Ioc 0 t, f s)
  ring

/-- Transition characteristic exponent with deterministic initial value $x_0$
(`eq:cumulant:function`):
$i u x_0 e^{-b t} + \frac{1}{T} \int_0^t \psi_L(u e^{-b s})\,\mathrm{d}s$. -/
theorem pureJumpCharExp_ouTransition_drift {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {T b t : ℝ} (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) (x₀ u : ℝ) :
    let ν := volume.withDensity fun y ↦ ENNReal.ofReal (νL y)
    let νZ := volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)
    let hfvZ := (isSubordinatorLevyMeasure_iff_finiteVariation.mp
      (isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht)).2
    charFun (ouTransitionMeasure (pureJumpLevyMeasure 0 νZ hfvZ) b t x₀) u =
      Complex.exp (Complex.I * u * x₀ * Real.exp (-b * t) +
        (1 / (T : ℂ)) * ∫ s in (0 : ℝ)..t, pureJumpCharExp ν 0 (u * Real.exp (-b * s))) := by
  intro ν νZ hfvZ
  rw [charFun_ouTransitionMeasure, charFun_pureJumpLevyMeasure, pureJumpCharFun_def,
    Complex.ofReal_one, one_mul, ← Complex.exp_add,
    ← pureJumpCharExp_ouTransition hmeas hnn hzero hsub hT hb ht u]
  congr 1; ring

/-- First-order ODE relating the stationary and BDLP Lévy densities (`eq:levy:measures:ou`) for a
subordinator BDLP at every continuity point $x > 0$ of $\nu_L$. -/
theorem ouStationaryLevyDensity_ode_subordinator {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {T b x : ℝ} (hT : 0 < T) (hb : 0 < b) (hx : 0 < x) (hcont : ContinuousAt νL x) :
    HasDerivAt (ouStationaryLevyDensity νL T b)
        (-(νL x) / (T * b * x) - ouStationaryLevyDensity νL T b x / x) x ∧
      ouStationaryLevyDensity νL T b x + x * deriv (ouStationaryLevyDensity νL T b) x =
        -(νL x) / (T * b) :=
  ouStationaryLevyDensity_ode hx.ne' hT hb hcont (fun hxn ↦ absurd hx hxn.asymm)
    fun _ ↦ subordinator_integrableOn_Ici hmeas hnn hsub (half_pos hx)

end StationaryAndBDLP

section OUCumulants

/-- Exponential moment for a BDLP density implies Sato's logarithmic-moment condition on
$(1, \infty)$. -/
theorem integrableOn_log_mul_of_exp_sub_one {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y))) :
    IntegrableOn (fun y : ℝ ↦ Real.log y * νL y) (Ioi 1) := by
  have h1 : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      ((volume.restrict (Ioi 1)).withDensity fun y ↦ ENNReal.ofReal (νL y)) := by
    rw [← restrict_withDensity measurableSet_Ioi]; exact hint.integrableOn
  have h2 := (integrable_withDensity_iff_integrable_smul₀' hmeas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
  have h3 : Integrable (fun y : ℝ ↦ (Real.exp (r * y) - 1) * νL y) (volume.restrict (Ioi 1)) :=
    h2.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (hnn y), smul_eq_mul, mul_comm])
  refine (h3.const_mul (1 / r)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy.le
  rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (hnn y))]
  have hlog_le : Real.log y ≤ y :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans hy)).trans (by linarith)
  have hexp_le : r * Real.log y ≤ Real.exp (r * y) - 1 := by
    calc r * Real.log y ≤ r * y := mul_le_mul_of_nonneg_left hlog_le hr.le
      _ ≤ Real.exp (r * y) - 1 := by linarith [Real.add_one_le_exp (r * y)]
  calc Real.log y * νL y = (1 / r) * (r * Real.log y) * νL y := by field_simp [hr.ne']
    _ ≤ (1 / r) * (Real.exp (r * y) - 1) * νL y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (hnn y)
    _ = (1 / r) * ((Real.exp (r * y) - 1) * νL y) := by ring

private lemma integrable_exp_mul_sub_one_ouStationary {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {r T b : ℝ} (hr : 0 < r) (hT : 0 < T) (hb : 0 < b)
    (hint : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y))) :
    Integrable (fun x : ℝ ↦ Real.exp ((r / 2) * x) - 1)
      (volume.withDensity fun x ↦ ENNReal.ofReal (ouStationaryLevyDensity νL T b x)) := by
  have hlog := integrableOn_log_mul_of_exp_sub_one hmeas hnn hr hint
  have hstat := isSubordinatorLevyMeasure_ouStationaryLevyDensity hmeas hnn hzero hsub hlog hT hb
  have hTb : 0 < T * b := mul_pos hT hb
  have hr2 : 0 < r / 2 := half_pos hr
  have h_enn :
      ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.exp ((r / 2) * x) - 1) * ouStationaryLevyDensity νL T b x) < ⊤ := by
    rw [ouStationary_tonelli_ennreal hmeas hnn hsub hT hb (by fun_prop)
      (fun x hx ↦ sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr2.le hx.le)))]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ by by_cases h1 : y ≤ 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (not_le.mp h1)],
        fun h ↦ h.elim (·.1) zero_lt_one.trans⟩
    rw [hsplit]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · have hbd1 : ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (νL y / (T * b)) *
          ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal ((Real.exp ((r / 2) * x) - 1) / x) ≤
          ENNReal.ofReal ((r / 2) * Real.exp (r / 2) / (T * b)) *
            ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (y * νL y) := by
        rw [show ENNReal.ofReal ((r / 2) * Real.exp (r / 2) / (T * b)) *
              ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (y * νL y) =
            ∫⁻ y in Ioc (0 : ℝ) 1,
              ENNReal.ofReal ((r / 2) * Real.exp (r / 2) / (T * b)) * ENNReal.ofReal (y * νL y)
            from (lintegral_const_mul _ ((measurable_id.mul hmeas).ennreal_ofReal)).symm]
        refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun y hy ↦ ?_)
        have hin : ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal ((Real.exp ((r / 2) * x) - 1) / x) ≤
            ENNReal.ofReal ((r / 2) * Real.exp (r / 2) * y) := by
          calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) y, ENNReal.ofReal ((r / 2) * Real.exp (r / 2)) :=
                setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x hx ↦ by
                  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hx.1).mpr ?_)
                  have h1 : 1 - (r / 2) * x ≤ Real.exp (-((r / 2) * x)) := by
                    linarith [Real.add_one_le_exp (-((r / 2) * x))]
                  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg ((r / 2) * x))
                  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
                  have hmvt :
                      Real.exp ((r / 2) * x) - 1 ≤ (r / 2) * x * Real.exp ((r / 2) * x) := by
                    linarith
                  calc Real.exp ((r / 2) * x) - 1
                      ≤ (r / 2) * x * Real.exp ((r / 2) * x) := hmvt
                    _ ≤ (r / 2) * x * Real.exp (r / 2) := mul_le_mul_of_nonneg_left
                        (Real.exp_le_exp.mpr (by nlinarith [hx.2.trans hy.2]))
                        (mul_nonneg hr2.le hx.1.le)
                    _ = (r / 2) * Real.exp (r / 2) * x := by ring)
            _ = ENNReal.ofReal ((r / 2) * Real.exp (r / 2) * y) := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
                  ← ENNReal.ofReal_mul (by positivity)]
        refine (mul_le_mul_right hin _).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
      exact hbd1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦
          (Real.eNorm_eq_ofReal (mul_nonneg hy.1.le (hnn y))).symm).trans_lt
          (subordinator_integrableOn_Ioc_mul hmeas hnn hsub).2))
    · have hbd2 : ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (νL y / (T * b)) *
          ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal ((Real.exp ((r / 2) * x) - 1) / x) ≤
          ENNReal.ofReal (((r / 2) * Real.exp (r / 2) + 2 / r) / (T * b)) *
            ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal ((1 + (Real.exp (r * y) - 1)) * νL y) := by
        rw [← lintegral_const_mul
          (f := fun y : ℝ ↦ ENNReal.ofReal ((1 + (Real.exp (r * y) - 1)) * νL y))
          _ (((measurable_const.add ((Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id)).sub measurable_const)).mul
              hmeas).ennreal_ofReal)]
        refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun y (hy : 1 < y) ↦ ?_)
        have hsp : Ioc (0 : ℝ) y = Ioc 0 1 ∪ Ioc 1 y :=
          (Ioc_union_Ioc_eq_Ioc zero_le_one hy.le).symm
        have hin : ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal ((Real.exp ((r / 2) * x) - 1) / x) ≤
            ENNReal.ofReal ((r / 2) * Real.exp (r / 2) +
              (2 / r) * (Real.exp (r * y) - 1)) := by
          rw [hsp]
          refine (lintegral_union_le _ _ _).trans ?_
          have h1 : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal ((Real.exp ((r / 2) * x) - 1) / x) ≤
              ENNReal.ofReal ((r / 2) * Real.exp (r / 2)) := by
            calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal ((r / 2) * Real.exp (r / 2)) :=
                  setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x hx ↦ by
                    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hx.1).mpr ?_)
                    have h1' : 1 - (r / 2) * x ≤ Real.exp (-((r / 2) * x)) := by
                      linarith [Real.add_one_le_exp (-((r / 2) * x))]
                    have h2' := mul_le_mul_of_nonneg_right h1' (Real.exp_nonneg ((r / 2) * x))
                    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2'
                    have hmvt :
                        Real.exp ((r / 2) * x) - 1 ≤ (r / 2) * x * Real.exp ((r / 2) * x) := by
                      linarith
                    calc Real.exp ((r / 2) * x) - 1
                        ≤ (r / 2) * x * Real.exp ((r / 2) * x) := hmvt
                      _ ≤ (r / 2) * x * Real.exp (r / 2) := mul_le_mul_of_nonneg_left
                          (Real.exp_le_exp.mpr (by nlinarith [hx.2]))
                          (mul_nonneg hr2.le hx.1.le)
                      _ = (r / 2) * Real.exp (r / 2) * x := by ring)
              _ = ENNReal.ofReal ((r / 2) * Real.exp (r / 2)) := by
                  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
          have h2 : ∫⁻ x in Ioc (1 : ℝ) y, ENNReal.ofReal ((Real.exp ((r / 2) * x) - 1) / x) ≤
              ENNReal.ofReal ((2 / r) * (Real.exp (r * y) - 1)) := by
            have hlog_bd : Real.log y ≤ (2 / r) * Real.exp ((r / 2) * y) := by
              have hlog_y : Real.log y ≤ y :=
                (Real.log_le_sub_one_of_pos (zero_lt_one.trans hy)).trans (by linarith)
              have hexp_y : (r / 2) * y ≤ Real.exp ((r / 2) * y) := by
                linarith [Real.add_one_le_exp ((r / 2) * y)]
              calc Real.log y ≤ y := hlog_y
                _ = (2 / r) * ((r / 2) * y) := by field_simp [hr.ne']
                _ ≤ (2 / r) * Real.exp ((r / 2) * y) :=
                    mul_le_mul_of_nonneg_left hexp_y (by positivity)
            have hprod_bd : (Real.exp ((r / 2) * y) - 1) * Real.log y ≤
                (2 / r) * (Real.exp (r * y) - 1) := by
              have hsub_nn : 0 ≤ Real.exp ((r / 2) * y) - 1 :=
                sub_nonneg.mpr (Real.one_le_exp (by positivity))
              have hmul : (Real.exp ((r / 2) * y) - 1) * Real.exp ((r / 2) * y) ≤
                  Real.exp (r * y) - 1 := by
                have hexp1 : 1 ≤ Real.exp ((r / 2) * y) := Real.one_le_exp (by positivity)
                rw [sub_mul, ← Real.exp_add, show (r / 2) * y + (r / 2) * y = r * y by ring,
                  one_mul]
                linarith
              calc (Real.exp ((r / 2) * y) - 1) * Real.log y
                  ≤ (Real.exp ((r / 2) * y) - 1) * ((2 / r) * Real.exp ((r / 2) * y)) :=
                    mul_le_mul_of_nonneg_left hlog_bd hsub_nn
                _ = (2 / r) * ((Real.exp ((r / 2) * y) - 1) * Real.exp ((r / 2) * y)) := by ring
                _ ≤ (2 / r) * (Real.exp (r * y) - 1) :=
                    mul_le_mul_of_nonneg_left hmul (by positivity)
            calc _ ≤ ∫⁻ x in Ioc (1 : ℝ) y,
                  ENNReal.ofReal (Real.exp ((r / 2) * y) - 1) * ENNReal.ofReal x⁻¹ :=
                setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x hx ↦ by
                  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.one_le_exp (by positivity))),
                    div_eq_mul_inv]
                  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                    (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [hx.2])) 1)
                    (inv_nonneg.mpr (zero_le_one.trans hx.1.le))))
              _ = ENNReal.ofReal (Real.exp ((r / 2) * y) - 1) *
                    ∫⁻ x in Ioc (1 : ℝ) y, ENNReal.ofReal x⁻¹ := lintegral_const_mul _ (by fun_prop)
              _ = ENNReal.ofReal ((Real.exp ((r / 2) * y) - 1) * Real.log y) := by
                  rw [lintegral_Ioc_one_inv_eq_log hy,
                    ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
              _ ≤ ENNReal.ofReal ((2 / r) * (Real.exp (r * y) - 1)) :=
                  ENNReal.ofReal_le_ofReal hprod_bd
          refine (add_le_add h1 h2).trans ?_
          rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
            (sub_nonneg.mpr (Real.one_le_exp (by positivity))))]
        refine (mul_le_mul_right hin _).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ (r / 2) * Real.exp (r / 2) := by positivity
        have h2 : 0 ≤ 2 / r := by positivity
        have h3 : 0 ≤ Real.exp (r * y) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
        have h4 : 0 ≤ νL y / (T * b) := div_nonneg (hnn y) hTb.le
        calc (νL y / (T * b)) * ((r / 2) * Real.exp (r / 2) + (2 / r) * (Real.exp (r * y) - 1))
            ≤ (νL y / (T * b)) * (((r / 2) * Real.exp (r / 2) + 2 / r) * 1 +
                ((r / 2) * Real.exp (r / 2) + 2 / r) * (Real.exp (r * y) - 1)) :=
              mul_le_mul_of_nonneg_left (by nlinarith) h4
          _ = ((r / 2) * Real.exp (r / 2) + 2 / r) / (T * b) *
                ((1 + (Real.exp (r * y) - 1)) * νL y) := by ring
      have hint_w : IntegrableOn (fun y : ℝ ↦ (1 + (Real.exp (r * y) - 1)) * νL y) (Ioi 1) := by
        have h1 : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
            ((volume.restrict (Ioi 1)).withDensity fun y ↦ ENNReal.ofReal (νL y)) := by
          rw [← restrict_withDensity measurableSet_Ioi]; exact hint.integrableOn
        have h2 := (integrable_withDensity_iff_integrable_smul₀' hmeas.ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
        have h2' : IntegrableOn (fun y : ℝ ↦ (Real.exp (r * y) - 1) * νL y) (Ioi 1) :=
          h2.congr (ae_of_all _ fun y ↦ by
            dsimp only
            rw [ENNReal.toReal_ofReal (hnn y), smul_eq_mul, mul_comm])
        have h3 := (subordinator_integrableOn_Ioi_one hmeas hnn hsub).add h2'
        exact h3.congr_fun (fun y _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
      refine hbd2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      exact (setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦
        (Real.eNorm_eq_ofReal (mul_nonneg (by
          linarith [Real.one_le_exp (mul_nonneg hr.le (zero_le_one.trans hy.le))])
          (hnn y))).symm).trans_lt hint_w.2
  refine ⟨(by fun_prop :
      Measurable fun x : ℝ ↦ Real.exp ((r / 2) * x) - 1).aestronglyMeasurable, ?_⟩
  let νStat : Measure ℝ :=
    volume.withDensity fun x ↦ ENNReal.ofReal (ouStationaryLevyDensity νL T b x)
  have hνStat_res : νStat.restrict (Ioi (0 : ℝ)) = νStat := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff, show {a : ℝ | a ∉ Ioi (0 : ℝ)} = Iic 0 by ext x; simp]
    exact hstat.1.2
  change HasFiniteIntegral (fun x : ℝ ↦ Real.exp ((r / 2) * x) - 1) νStat
  rw [HasFiniteIntegral, ← hνStat_res]
  dsimp only [νStat]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_ouStationaryLevyDensity_sub hmeas hnn hzero hsub T b).ennreal_ofReal
      (by fun_prop) measurableSet_Ioi]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_).trans_lt h_enn
  dsimp only [Pi.mul_apply]
  rw [Real.eNorm_eq_ofReal (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr2.le hx.le))),
    ← ENNReal.ofReal_mul (ouStationaryLevyDensity_nonneg hnn hT.le hb.le x), mul_comm]

/-- **OU transition first cumulant via BDLP cumulant** (`eq:cumulants:ou1`):
$c_{X, 1}(x_0, t) = x_0 e^{-b t} + \frac{c_{L, 1}}{b T} (1 - e^{-b t})$. -/
theorem cumulant_id_ouTransitionMeasure_bdlp_one {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {r T b t x₀ : ℝ} (hr : 0 < r)
    (hint : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) :
    let ν := volume.withDensity fun y ↦ ENNReal.ofReal (νL y)
    let νZ := volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)
    let μL := pureJumpLevyMeasure 0 ν (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsub).2
    let μZ := pureJumpLevyMeasure 0 νZ
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht)).2
    cumulant id 1 (ouTransitionMeasure μZ b t x₀) =
      x₀ * Real.exp (-b * t) + cumulant id 1 μL * ((1 - Real.exp (-b * t)) / (b * T)) :=
  cumulant_id_ou_bdlp_one hmeas hnn hzero hsub hr hint hT hb ht

/-- **OU transition higher cumulants via BDLP cumulants** (`eq:cumulants:ou2`, $k \ge 2$):
$c_{X, k}(x_0, t) = \frac{c_{L, k}}{k b T} (1 - e^{-k b t})$. -/
theorem cumulant_id_ouTransitionMeasure_bdlp_of_two_le {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {r T b t x₀ : ℝ} (hr : 0 < r)
    (hint : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) {k : ℕ} (hk : 2 ≤ k) :
    let ν := volume.withDensity fun y ↦ ENNReal.ofReal (νL y)
    let νZ := volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)
    let μL := pureJumpLevyMeasure 0 ν (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsub).2
    let μZ := pureJumpLevyMeasure 0 νZ
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht)).2
    cumulant id k (ouTransitionMeasure μZ b t x₀) =
      cumulant id k μL * ((1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b * T)) :=
  cumulant_id_ou_bdlp_of_two_le hmeas hnn hzero hsub hr hint hT hb ht hk

/-- **Stationary vs BDLP cumulant ratio**: $c_{\overline{X}, k} = \frac{c_{L, k}}{k b T}$ for
every $k \ge 1$. -/
theorem cumulant_id_ouStationary_eq_div {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {r T b : ℝ} (hr : 0 < r)
    (hint : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    (hT : 0 < T) (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    let ν := volume.withDensity fun y ↦ ENNReal.ofReal (νL y)
    let νStat := volume.withDensity fun x ↦ ENNReal.ofReal (ouStationaryLevyDensity νL T b x)
    let μL := pureJumpLevyMeasure 0 ν (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsub).2
    let μStat := pureJumpLevyMeasure 0 νStat
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_ouStationaryLevyDensity hmeas hnn hzero hsub
          (integrableOn_log_mul_of_exp_sub_one hmeas hnn hr hint) hT hb)).2
    cumulant id k μStat = cumulant id k μL / ((k : ℝ) * b * T) := by
  intro ν νStat μL μStat
  have hlog := integrableOn_log_mul_of_exp_sub_one hmeas hnn hr hint
  have hstat := isSubordinatorLevyMeasure_ouStationaryLevyDensity hmeas hnn hzero hsub hlog hT hb
  have hint_stat := integrable_exp_mul_sub_one_ouStationary hmeas hnn hzero hsub hr hT hb hint
  have hL_c := cumulant_id_pureJumpLevyMeasure_zero_drift hsub hr hint hk
  have hStat_c := cumulant_id_pureJumpLevyMeasure_zero_drift hstat (half_pos hr) hint_stat hk
  rw [hL_c, hStat_c]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hTb : 0 < T * b := mul_pos hT hb
  have hmom_stat :
      ∫ x, x ^ k ∂νStat = ∫ x in Ioi (0 : ℝ), x ^ k * ouStationaryLevyDensity νL T b x := by
    dsimp only [νStat]
    rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_ouStationaryLevyDensity_sub hmeas hnn hzero hsub T b).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
        have hxz : ouStationaryLevyDensity νL T b x = 0 := by
          rcases (not_lt.mp hx).eq_or_lt with rfl | hxn
          · simp
          · rw [ouStationaryLevyDensity_def, ouStationaryTailU_of_neg _ hxn,
              setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ∈ Iic x) ↦
                hzero y (hy.trans hxn.le),
              zero_div]
        rw [hxz, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [ENNReal.toReal_ofReal (ouStationaryLevyDensity_nonneg hnn hT.le hb.le x),
      smul_eq_mul, mul_comm]
  have hmom_L : ∫ y, y ^ k ∂ν = ∫ y in Ioi (0 : ℝ), y ^ k * νL y := by
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun y hy ↦ by
        rw [hzero y (not_lt.mp hy), ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hnn y), smul_eq_mul, mul_comm]
  rw [hmom_stat, hmom_L]
  have hint_L_k : IntegrableOn (fun y : ℝ ↦ y ^ k * νL y) (Ioi 0) := by
    have hpow :=
      integrable_pow_mul_exp_of_subordinator hsub hr hint (by linarith : (0 : ℝ) ≤ r / 2) hk
    have h1 : Integrable (fun y : ℝ ↦ y ^ k * Real.exp (0 * y))
        ((volume.restrict (Ioi 0)).withDensity fun y ↦ ENNReal.ofReal (νL y)) := by
      rw [← restrict_withDensity measurableSet_Ioi]; exact hpow.integrableOn
    have h2 := (integrable_withDensity_iff_integrable_smul₀' hmeas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
    exact h2.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (hnn y), smul_eq_mul, zero_mul, Real.exp_zero, mul_one, mul_comm])
  have hint_stat_k :
      IntegrableOn (fun x : ℝ ↦ x ^ k * ouStationaryLevyDensity νL T b x) (Ioi 0) := by
    have hpow := integrable_pow_mul_exp_of_subordinator hstat (half_pos hr) hint_stat
      (by linarith : (0 : ℝ) ≤ (r / 2) / 2) hk
    have h1 : Integrable (fun x : ℝ ↦ x ^ k * Real.exp (0 * x))
        ((volume.restrict (Ioi 0)).withDensity fun x ↦
          ENNReal.ofReal (ouStationaryLevyDensity νL T b x)) := by
      rw [← restrict_withDensity measurableSet_Ioi]; exact hpow.integrableOn
    have h2 := (integrable_withDensity_iff_integrable_smul₀'
      (measurable_ouStationaryLevyDensity_sub hmeas hnn hzero hsub T b).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
    exact h2.congr (ae_of_all _ fun x ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (ouStationaryLevyDensity_nonneg hnn hT.le hb.le x),
        smul_eq_mul, zero_mul, Real.exp_zero, mul_one, mul_comm])
  have h_enn :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ k * ouStationaryLevyDensity νL T b x) =
        ENNReal.ofReal (1 / ((k : ℝ) * b * T)) *
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ k * νL y) := by
    rw [ouStationary_tonelli_ennreal hmeas hnn hsub hT hb (by fun_prop)
        (fun x hx ↦ pow_nonneg hx.le k)]
    have hinner (y : ℝ) (hy : 0 < y) :
        ∫⁻ x in Ioc (0 : ℝ) y, ENNReal.ofReal (x ^ k / x) = ENNReal.ofReal (y ^ k / k) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ m) (Icc 0 y) := by fun_prop
      have hderiv : ∀ x ∈ uIcc 0 y,
          HasDerivAt (fun x : ℝ ↦ x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (x ^ m) x := fun x _ ↦ by
        have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
        convert (hasDerivAt_pow (m + 1) x).div_const ((m + 1 : ℕ) : ℝ) using 1
        simp [hm0]
      have hint_x : ∫ x in (0 : ℝ)..y, x ^ m = y ^ (m + 1) / (m + 1 : ℕ) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont.intervalIntegrable_of_Icc hy.le), zero_pow (Nat.succ_ne_zero m), zero_div,
          sub_zero]
      rw [← hint_x, intervalIntegral.integral_of_le hy.le,
        ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((ae_restrict_iff' measurableSet_Ioc).mpr <| ae_of_all _ fun x hx ↦
            pow_nonneg hx.1.le _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      congr 1; rw [pow_succ, mul_div_cancel_right₀ _ hx.1.ne']
    rw [← lintegral_const_mul (f := fun y : ℝ ↦ ENNReal.ofReal (y ^ k * νL y))
      _ (((by fun_prop : Measurable fun y : ℝ ↦ y ^ k).mul hmeas).ennreal_ofReal)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [hinner y hy, ← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hk_pos.ne', hT.ne', hb.ne']
  have hrhs_nn : 0 ≤ (∫ y in Ioi (0 : ℝ), y ^ k * νL y) / ((k : ℝ) * b * T) :=
    div_nonneg
      (setIntegral_nonneg measurableSet_Ioi fun y hy ↦ mul_nonneg (pow_nonneg hy.le k) (hnn y))
      (by positivity)
  refine (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (pow_nonneg hx.le k) (ouStationaryLevyDensity_nonneg hnn hT.le hb.le x))
    hrhs_nn).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint_stat_k
      ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun x hx ↦
        mul_nonneg (pow_nonneg hx.le k) (ouStationaryLevyDensity_nonneg hnn hT.le hb.le x)),
    h_enn, ← ofReal_integral_eq_lintegral_ofReal hint_L_k
      ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun y hy ↦
        mul_nonneg (pow_nonneg hy.le k) (hnn y)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- **OU transition first cumulant via stationary cumulant** (`eq:cumulants:ou3`):
$c_{X, 1}(x_0, t) = x_0 e^{-b t} + c_{\overline{X}, 1} (1 - e^{-b t})$. -/
theorem cumulant_id_ouTransitionMeasure_stat_one {μX μZ : Measure ℝ} {b t x₀ : ℝ}
    (hrem : IsARemainder μX μZ (Real.exp (-b * t)))
    (hX : (0 : ℝ) ∈ interior (integrableExpSet id μX))
    (hZ : (0 : ℝ) ∈ interior (integrableExpSet id μZ)) :
    cumulant id 1 (ouTransitionMeasure μZ b t x₀) =
      x₀ * Real.exp (-b * t) + cumulant id 1 μX * (1 - Real.exp (-b * t)) :=
  cumulant_id_ou_transition_one hrem hX hZ

/-- **OU transition higher cumulants via stationary cumulants** (`eq:cumulants:ou4`, $k \ge 2$):
$c_{X, k}(x_0, t) = c_{\overline{X}, k} (1 - e^{-k b t})$. -/
theorem cumulant_id_ouTransitionMeasure_stat_of_two_le {μX μZ : Measure ℝ} {b t x₀ : ℝ}
    (hrem : IsARemainder μX μZ (Real.exp (-b * t)))
    (hX : (0 : ℝ) ∈ interior (integrableExpSet id μX))
    (hZ : (0 : ℝ) ∈ interior (integrableExpSet id μZ)) {k : ℕ} (hk : 2 ≤ k) :
    cumulant id k (ouTransitionMeasure μZ b t x₀) =
      cumulant id k μX * (1 - Real.exp (-(k : ℝ) * b * t)) :=
  cumulant_id_ou_transition_of_two_le hrem hX hZ hk

end OUCumulants

end Papers.arxiv_2011_09147

end
