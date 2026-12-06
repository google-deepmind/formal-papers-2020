module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicola Cufaro Petroni and Piergiacomo Sabino, "Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes", arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.LevyProcess.OUTransition
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# One-Sided Finite-Variation Tempered Stable Remainders (`arXiv:2011.09147v1`, Section 3)

Formalization of one-sided finite-variation tempered stable distributions (`eq:hom`) and
Proposition `prop:sub_hom` (`eq:levy:hom_arem`) of Nicola Cufaro Petroni and Piergiacomo Sabino,
*Tempered stable distributions and finite variation Ornstein-Uhlenbeck processes*
(`arXiv:2011.09147v1`):

1. **One-sided tempering functions and subordinator laws** (`eq:hom`):
   `IsOneSidedTemperingFunction`, `tsSubLevyDensity`, `tsSubSatoK`, `tsSubLevyMeasure`,
   `tsSubLaw`, and self-decomposability (`isSelfDecomposable_tsSubLaw`).
2. **Compound Poisson decomposition of $a$-remainders** (`prop:sub_hom`, `eq:levy:hom_arem`):
   algebraic splitting $\nu_a(x) = \nu_1(x) + \nu_2(x)$, remainder intensity $\Lambda_a$ and
   jump law `tsSubRemJumpLaw`, automatic Frullani integrability at $\alpha = 0$
   (`frullani_lintegral_alpha_zero`, `integrableOn_tsSubRemDensity₂_alpha_zero`,
   `tsSubRemIntensity_alpha_zero`), integrability under
   $q(x) - q(x/a) = O(x^{\alpha+\varepsilon})$ (`integrableOn_tsSubRemDensity₂_of_isBigO`), and the
   factorization $Z_a \stackrel{d}{=} Y_a + C_a$ (`tsSubARemainder_eq_conv_compoundPoisson`).
3. **Counterexample to the printed $o(x^\alpha)$ hypothesis**:
   `erratumTemperingFn` satisfies `IsOneSidedTemperingFunction`, $q(x) - q(\gamma x) = o(x^\alpha)$
   as $x \to 0^+$ for all $\gamma > 0$ (`erratumTemperingFn_littleO`), yet has $\Lambda_a = \infty$
   for $0 < \alpha < 1$ (`not_integrableOn_erratumRemDensity₂`).

## Main declarations

* `Papers.arxiv_2011_09147.IsOneSidedTemperingFunction`,
  `Papers.arxiv_2011_09147.tsSubLevyDensity`, `Papers.arxiv_2011_09147.tsSubSatoK`,
  `Papers.arxiv_2011_09147.tsSubLevyMeasure`, `Papers.arxiv_2011_09147.tsSubLaw`,
  `Papers.arxiv_2011_09147.isSelfDecomposable_tsSubLaw`.
* `Papers.arxiv_2011_09147.tsSubRemDensity₁`, `Papers.arxiv_2011_09147.tsSubRemDensity₁_def`,
  `Papers.arxiv_2011_09147.tsSubRemDensity₂`, `Papers.arxiv_2011_09147.tsSubRemDensity₂_def`,
  `Papers.arxiv_2011_09147.aRemainderLevyDensity_tsSubSatoK_eq_add`,
  `Papers.arxiv_2011_09147.tsSubRemIntensity`,
  `Papers.arxiv_2011_09147.tsSubRemJumpLaw`,
  `Papers.arxiv_2011_09147.tsSubRemJumpLaw_isProbabilityMeasure`,
  `Papers.arxiv_2011_09147.frullani_lintegral_alpha_zero`,
  `Papers.arxiv_2011_09147.integrableOn_tsSubRemDensity₂_alpha_zero`,
  `Papers.arxiv_2011_09147.tsSubRemIntensity_alpha_zero`,
  `Papers.arxiv_2011_09147.integrableOn_tsSubRemDensity₂_of_isBigO`,
  `Papers.arxiv_2011_09147.tsSubARemainder_eq_conv_compoundPoisson`.
* `Papers.arxiv_2011_09147.erratumTemperingFn`,
  `Papers.arxiv_2011_09147.isOneSidedTemperingFunction_erratumTemperingFn`,
  `Papers.arxiv_2011_09147.erratumTemperingFn_littleO`,
  `Papers.arxiv_2011_09147.not_integrableOn_erratumRemDensity₂`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 3 (`\label{prop:sub_hom}`,
  `\label{eq:hom}`, `\label{eq:levy:hom_arem}`).

## Formalization notes

* In Proposition `prop:sub_hom` (`Cufaro_Sabino_CTSOUCTS.tex` lines 751–763), the hypothesis
  $q(x) - q(\gamma x) = o(x^\alpha)$ as $x \to 0^+$ is insufficient for $\Lambda_a < \infty$ when
  $0 < \alpha < 1$, because $o(x^{-1})$ need not be integrable near $0^+$. `erratumTemperingFn`
  gives an explicit tempering function satisfying $q(x) - q(\gamma x) = o(x^\alpha)$ whose
  remainder intensity diverges (`not_integrableOn_erratumRemDensity₂`). Replacing $o(x^\alpha)$
  by small-$x$ integrability of $\nu_2$ (automatic at $\alpha = 0$ via
  `frullani_lintegral_alpha_zero` when $q(0^+) = 1$, and implied by
  $q(x) - q(x/a) = O(x^{\alpha+\varepsilon})$ via `integrableOn_tsSubRemDensity₂_of_isBigO`) yields
  the repaired factorization `tsSubARemainder_eq_conv_compoundPoisson`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section OneSidedTSLaws

/-- One-sided tempering function $q : \mathbb{R} \to \mathbb{R}$ (`eq:ts:levy`, `eq:hom`):
measurable, nonnegative, $q(0) = 1$, decreasing on $[0, \infty)$, and $q(x) \to 0$ as
$x \to \infty$. -/
def IsOneSidedTemperingFunction (q : ℝ → ℝ) : Prop :=
  Measurable q ∧ (∀ x, 0 ≤ q x) ∧ q 0 = 1 ∧ AntitoneOn q (Ici 0) ∧ Tendsto q atTop (𝓝 0)

/-- Definitional unfolding of `IsOneSidedTemperingFunction`. -/
theorem isOneSidedTemperingFunction_def (q : ℝ → ℝ) :
    IsOneSidedTemperingFunction q ↔
      Measurable q ∧ (∀ x, 0 ≤ q x) ∧ q 0 = 1 ∧ AntitoneOn q (Ici 0) ∧
        Tendsto q atTop (𝓝 0) := Iff.rfl

/-- On $[0, \infty)$, a one-sided tempering function satisfies $0 \le q(x) \le 1$. -/
theorem IsOneSidedTemperingFunction.le_one {q : ℝ → ℝ} (hq : IsOneSidedTemperingFunction q)
    {x : ℝ} (hx : 0 ≤ x) : q x ≤ 1 := by
  have := hq.2.2.2.1 (Set.mem_Ici.mpr le_rfl) hx hx
  rwa [hq.2.2.1] at this

/-- One-sided tempered stable Lévy density (`eq:hom`):
$\nu(x) = c\,q(x)/x^{1+\alpha}$ for $x > 0$ and $0$ for $x \le 0$. -/
def tsSubLevyDensity (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then c * q x / x ^ (1 + α) else 0

/-- Definitional unfolding of `tsSubLevyDensity`. -/
theorem tsSubLevyDensity_def (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    tsSubLevyDensity c α q x = if 0 < x then c * q x / x ^ (1 + α) else 0 := rfl

@[simp, grind =]
theorem tsSubLevyDensity_of_pos (c α : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    tsSubLevyDensity c α q x = c * q x / x ^ (1 + α) := ite_eq_left hx

@[simp, grind =]
theorem tsSubLevyDensity_of_nonpos (c α : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    tsSubLevyDensity c α q x = 0 := ite_eq_right (not_lt.mpr hx)

/-- Sato $k$-function of a one-sided tempered stable law: $k(x) = c\,q(x)/x^\alpha$ for $x > 0$
and $0$ for $x \le 0$. -/
def tsSubSatoK (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then c * q x / x ^ α else 0

/-- Definitional unfolding of `tsSubSatoK`. -/
theorem tsSubSatoK_def (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    tsSubSatoK c α q x = if 0 < x then c * q x / x ^ α else 0 := rfl

@[simp, grind =]
theorem tsSubSatoK_of_pos (c α : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    tsSubSatoK c α q x = c * q x / x ^ α := ite_eq_left hx

@[simp, grind =]
theorem tsSubSatoK_of_nonpos (c α : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    tsSubSatoK c α q x = 0 := ite_eq_right (not_lt.mpr hx)

/-- One-sided tempered stable Lévy measure on $\mathbb{R}$. -/
def tsSubLevyMeasure (c α : ℝ) (q : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (tsSubLevyDensity c α q x)

/-- Definitional unfolding of `tsSubLevyMeasure`. -/
theorem tsSubLevyMeasure_def (c α : ℝ) (q : ℝ → ℝ) :
    tsSubLevyMeasure c α q = volume.withDensity fun x ↦ ENNReal.ofReal (tsSubLevyDensity c α q x) :=
  rfl

/-- Pointwise identity `satoLevyDensity (tsSubSatoK c α q) = tsSubLevyDensity c α q`. -/
theorem satoLevyDensity_tsSubSatoK (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    satoLevyDensity (tsSubSatoK c α q) x = tsSubLevyDensity c α q x := by
  by_cases hx : 0 < x
  · rw [satoLevyDensity_def, tsSubSatoK_of_pos _ _ _ hx, abs_of_pos hx,
      tsSubLevyDensity_of_pos _ _ _ hx, div_div, ← Real.rpow_add_one hx.ne', add_comm α 1]
  · rw [satoLevyDensity_def, tsSubSatoK_of_nonpos _ _ _ (not_lt.mp hx), zero_div,
      tsSubLevyDensity_of_nonpos _ _ _ (not_lt.mp hx)]

/-- Measure identity `satoLevyMeasure (tsSubSatoK c α q) = tsSubLevyMeasure c α q`. -/
theorem satoLevyMeasure_tsSubSatoK (c α : ℝ) (q : ℝ → ℝ) :
    satoLevyMeasure (tsSubSatoK c α q) = tsSubLevyMeasure c α q := by
  rw [satoLevyMeasure_def, tsSubLevyMeasure_def]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ by simp [satoLevyDensity_tsSubSatoK])

private lemma measurable_tsSubLevyDensity {c α : ℝ} {q : ℝ → ℝ} (hq : Measurable q) :
    Measurable (tsSubLevyDensity c α q) := by
  rw [show tsSubLevyDensity c α q = fun x ↦ if 0 < x then c * q x / x ^ (1 + α) else 0 from
    funext (tsSubLevyDensity_def c α q)]
  exact Measurable.ite measurableSet_Ioi ((measurable_const.mul hq).div (by fun_prop))
    measurable_const

private lemma measurable_tsSubSatoK {c α : ℝ} {q : ℝ → ℝ} (hq : Measurable q) :
    Measurable (tsSubSatoK c α q) := by
  rw [show tsSubSatoK c α q = fun x ↦ if 0 < x then c * q x / x ^ α else 0 from
    funext (tsSubSatoK_def c α q)]
  exact Measurable.ite measurableSet_Ioi ((measurable_const.mul hq).div (by fun_prop))
    measurable_const

/-- For $\alpha < 1$, $c \ge 0$, and a one-sided tempering function $q$ satisfying tail
integrability (automatic when $0 < \alpha$), `tsSubLevyMeasure c α q` is a subordinator Lévy
measure. -/
theorem isSubordinatorLevyMeasure_tsSubLevyMeasure {c α : ℝ} {q : ℝ → ℝ}
    (hc : 0 ≤ c) (hα1 : α < 1) (hq : IsOneSidedTemperingFunction q)
    (htail : 0 < α ∨ IntegrableOn (fun x : ℝ ↦ q x / x ^ (1 + α)) (Ici 1)) :
    IsSubordinatorLevyMeasure (tsSubLevyMeasure c α q) := by
  have hsmall : IntegrableOn (fun x : ℝ ↦ x * tsSubLevyDensity c α q x) (Ioo 0 1) := by
    have hpow : IntegrableOn (fun x : ℝ ↦ c * x ^ (-α)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul c
    refine hpow.mono' ((measurable_id.mul (measurable_tsSubLevyDensity hq.1)).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [tsSubLevyDensity_of_pos _ _ _ hx.1, Real.norm_of_nonneg (mul_nonneg hx.1.le
      (div_nonneg (mul_nonneg hc (hq.2.1 x)) (Real.rpow_nonneg hx.1.le _)))]
    have hpow_eq : x / x ^ (1 + α) = x ^ (-α) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx.1.le, mul_comm, ← Real.rpow_add_one hx.1.ne']
      congr 1; ring
    calc x * (c * q x / x ^ (1 + α)) = (c * x ^ (-α)) * q x := by rw [← hpow_eq]; ring
      _ ≤ (c * x ^ (-α)) * 1 :=
          mul_le_mul_of_nonneg_left (hq.le_one hx.1.le)
            (mul_nonneg hc (Real.rpow_nonneg hx.1.le _))
      _ = c * x ^ (-α) := mul_one _
  have hlarge : IntegrableOn (tsSubLevyDensity c α q) (Ici 1) := by
    rcases htail with hα0 | hint
    · have hpow : IntegrableOn (fun x : ℝ ↦ c * x ^ (-(1 + α))) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          ((integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith))).const_mul c
      refine hpow.mono' (measurable_tsSubLevyDensity hq.1).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [tsSubLevyDensity_of_pos _ _ _ hx0, Real.norm_of_nonneg (by
          have := hq.2.1 x; exact div_nonneg (mul_nonneg hc this) (Real.rpow_nonneg hx0.le _)),
        div_eq_mul_inv, ← Real.rpow_neg hx0.le]
      calc c * q x * x ^ (-(1 + α)) ≤ c * 1 * x ^ (-(1 + α)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq.le_one hx0.le) hc)
              (Real.rpow_nonneg hx0.le _)
        _ = c * x ^ (-(1 + α)) := by ring
    · refine IntegrableOn.congr_fun (hint.const_mul c) (fun x hx ↦ ?_) measurableSet_Ici
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [tsSubLevyDensity_of_pos _ _ _ hx0]; ring
  exact isSubordinatorLevyMeasure_withDensity (measurable_tsSubLevyDensity hq.1)
    (fun x ↦ by
      rw [tsSubLevyDensity_def]; split_ifs with hx
      · exact div_nonneg (mul_nonneg hc (hq.2.1 x)) (Real.rpow_nonneg hx.le _)
      · exact le_rfl)
    (fun _ ↦ tsSubLevyDensity_of_nonpos _ _ _) hsmall hlarge

/-- Canonical one-sided finite-variation tempered stable law (`eq:hom`). -/
def tsSubLaw (c α : ℝ) (q : ℝ → ℝ) : Measure ℝ :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : 0 ≤ c ∧ α < 1 ∧ IsOneSidedTemperingFunction q ∧
        (0 < α ∨ IntegrableOn (fun x : ℝ ↦ q x / x ^ (1 + α)) (Ici 1)) ↦
      pureJumpLevyMeasure 0 (tsSubLevyMeasure c α q)
        (isSubordinatorLevyMeasure_iff_finiteVariation.mp
          (isSubordinatorLevyMeasure_tsSubLevyMeasure h.1 h.2.1 h.2.2.1 h.2.2.2)).2)
    (fun _ ↦ Measure.dirac 0)

instance instIsProbabilityMeasureTsSubLaw (c α : ℝ) (q : ℝ → ℝ) :
    IsProbabilityMeasure (tsSubLaw c α q) := by
  classical
  by_cases h : 0 ≤ c ∧ α < 1 ∧ IsOneSidedTemperingFunction q ∧
      (0 < α ∨ IntegrableOn (fun x : ℝ ↦ q x / x ^ (1 + α)) (Ici 1))
  · rw [tsSubLaw, dite_eq_left h]; infer_instance
  · rw [tsSubLaw, dite_eq_right h]; infer_instance

/-- Unfolding `tsSubLaw` as `pureJumpLevyMeasure 0 (tsSubLevyMeasure c α q) _` in the valid
parameter domain. -/
theorem tsSubLaw_eq_pureJumpLevyMeasure {c α : ℝ} {q : ℝ → ℝ} (hc : 0 ≤ c) (hα1 : α < 1)
    (hq : IsOneSidedTemperingFunction q)
    (htail : 0 < α ∨ IntegrableOn (fun x : ℝ ↦ q x / x ^ (1 + α)) (Ici 1)) :
    tsSubLaw c α q = pureJumpLevyMeasure 0 (tsSubLevyMeasure c α q)
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_tsSubLevyMeasure hc hα1 hq htail)).2 := by
  rw [tsSubLaw, dite_eq_left ⟨hc, hα1, hq, htail⟩]

/-- Every finite-variation one-sided tempered stable distribution is self-decomposable. -/
theorem isSelfDecomposable_tsSubLaw {c α : ℝ} {q : ℝ → ℝ} (hc : 0 ≤ c) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hq : IsOneSidedTemperingFunction q)
    (htail : 0 < α ∨ IntegrableOn (fun x : ℝ ↦ q x / x ^ (1 + α)) (Ici 1)) :
    IsSelfDecomposable (tsSubLaw c α q) := by
  rw [tsSubLaw_eq_pureJumpLevyMeasure hc hα1 hq htail]
  have hsato : IsSatoKFunction (tsSubSatoK c α q) := by
    refine ⟨measurable_tsSubSatoK hq.1, fun x ↦ by
        rw [tsSubSatoK_def]; split_ifs with hx
        · exact div_nonneg (mul_nonneg hc (hq.2.1 x)) (Real.rpow_nonneg hx.le _)
        · exact le_rfl,
      tsSubSatoK_of_nonpos _ _ _ le_rfl, fun x hx y hy _ ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
    · rw [tsSubSatoK_of_nonpos _ _ _ (mem_Iio.mp hx).le,
        tsSubSatoK_of_nonpos _ _ _ (mem_Iio.mp hy).le]
    · rw [tsSubSatoK_of_pos _ _ _ hx, tsSubSatoK_of_pos _ _ _ hy]
      exact div_le_div₀ (mul_nonneg hc (hq.2.1 x))
        (mul_le_mul_of_nonneg_left (hq.2.2.2.1 (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le hxy) hc)
        (Real.rpow_pos_of_pos hx α) (Real.rpow_le_rpow (mem_Ioi.mp hx).le hxy hα0)
    · rw [satoLevyMeasure_tsSubSatoK]
      exact (isSubordinatorLevyMeasure_tsSubLevyMeasure hc hα1 hq htail).1.1
  have heq : pureJumpLevyMeasure 0 (tsSubLevyMeasure c α q)
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_tsSubLevyMeasure hc hα1 hq htail)).2 =
      pureJumpLevyMeasure 0 (satoLevyMeasure (tsSubSatoK c α q))
        (satoLevyMeasure_tsSubSatoK c α q ▸
          (isSubordinatorLevyMeasure_iff_finiteVariation.mp
            (isSubordinatorLevyMeasure_tsSubLevyMeasure hc hα1 hq htail)).2) := by
    simp only [pureJumpLevyMeasure_def, satoLevyMeasure_tsSubSatoK]
  rw [heq]
  exact isSelfDecomposable_pureJumpLevyMeasure_sato hsato _

end OneSidedTSLaws

section PropSubHom

/-- First summand density $\nu_1(x) = c (1 - a^\alpha) q(x) / x^{1+\alpha}$ of Proposition
`prop:sub_hom` (`eq:levy:hom_arem`). -/
def tsSubRemDensity₁ (c α a : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then c * (1 - a ^ α) * q x / x ^ (1 + α) else 0

/-- Second summand density $\nu_2(x) = c a^\alpha (q(x) - q(x / a)) / x^{1+\alpha}$ of
Proposition `prop:sub_hom` (`eq:levy:hom_arem`). -/
def tsSubRemDensity₂ (c α a : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then c * a ^ α * (q x - q (x / a)) / x ^ (1 + α) else 0

/-- Definitional unfolding of `tsSubRemDensity₁`. -/
theorem tsSubRemDensity₁_def (c α a : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    tsSubRemDensity₁ c α a q x = if 0 < x then c * (1 - a ^ α) * q x / x ^ (1 + α) else 0 := rfl

/-- Definitional unfolding of `tsSubRemDensity₂`. -/
theorem tsSubRemDensity₂_def (c α a : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    tsSubRemDensity₂ c α a q x =
      if 0 < x then c * a ^ α * (q x - q (x / a)) / x ^ (1 + α) else 0 := rfl

@[simp, grind =]
theorem tsSubRemDensity₂_of_pos (c α a : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    tsSubRemDensity₂ c α a q x = c * a ^ α * (q x - q (x / a)) / x ^ (1 + α) := ite_eq_left hx

@[simp, grind =]
theorem tsSubRemDensity₂_of_nonpos (c α a : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    tsSubRemDensity₂ c α a q x = 0 := ite_eq_right (not_lt.mpr hx)

/-- Nonnegativity of `tsSubRemDensity₂` for $c \ge 0$ and $0 < a \le 1$. -/
theorem tsSubRemDensity₂_nonneg {c α a : ℝ} (hc : 0 ≤ c) (ha0 : 0 < a) (ha1 : a ≤ 1)
    {q : ℝ → ℝ} (hq : IsOneSidedTemperingFunction q) (x : ℝ) :
    0 ≤ tsSubRemDensity₂ c α a q x := by
  rw [tsSubRemDensity₂_def]; split_ifs with hx
  · exact div_nonneg (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg ha0.le _))
      (sub_nonneg.mpr (hq.2.2.2.1 hx.le (div_nonneg hx.le ha0.le)
        ((le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hx.le ha1)))))
      (Real.rpow_nonneg hx.le _)
  · exact le_rfl

private lemma measurable_tsSubRemDensity₂ {c α a : ℝ} {q : ℝ → ℝ} (hq : Measurable q) :
    Measurable (tsSubRemDensity₂ c α a q) := by
  rw [show tsSubRemDensity₂ c α a q =
      fun x ↦ if 0 < x then c * a ^ α * (q x - q (x / a)) / x ^ (1 + α) else 0 from
    funext (tsSubRemDensity₂_def c α a q)]
  exact Measurable.ite measurableSet_Ioi
    ((measurable_const.mul (hq.sub (hq.comp (measurable_id.div_const a)))).div (by fun_prop))
    measurable_const

/-- Exact algebraic decomposition `eq:levy:hom_arem`:
$\nu_a(x) = \nu_1(x) + \nu_2(x)$ for every $a > 0$ and $x \in \mathbb{R}$. -/
theorem aRemainderLevyDensity_tsSubSatoK_eq_add (c α : ℝ) {a : ℝ} (ha0 : 0 < a) (q : ℝ → ℝ)
    (x : ℝ) :
    aRemainderLevyDensity (tsSubSatoK c α q) a x =
      tsSubRemDensity₁ c α a q x + tsSubRemDensity₂ c α a q x := by
  by_cases hx : 0 < x
  · have hxa : 0 < x / a := div_pos hx ha0
    rw [aRemainderLevyDensity_def, tsSubSatoK_of_pos _ _ _ hx, tsSubSatoK_of_pos _ _ _ hxa,
      abs_of_pos hx, tsSubRemDensity₁_def, ite_eq_left hx, tsSubRemDensity₂_def, ite_eq_left hx]
    have ha_ne : a ^ α ≠ 0 := (Real.rpow_pos_of_pos ha0 α).ne'
    have hpow : x ^ α * x = x ^ (1 + α) := by
      rw [← Real.rpow_add_one hx.ne', add_comm α 1]
    rw [Real.div_rpow hx.le ha0.le, ← hpow]
    field_simp [ha_ne, hx.ne', (Real.rpow_pos_of_pos hx α).ne']
    ring
  · have hle : x ≤ 0 := not_lt.mp hx
    have hxa : x / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle ha0.le
    rw [aRemainderLevyDensity_def, tsSubSatoK_of_nonpos _ _ _ hle, tsSubSatoK_of_nonpos _ _ _ hxa,
      sub_zero, zero_div, tsSubRemDensity₁_def, ite_eq_right hx, tsSubRemDensity₂_def,
      ite_eq_right hx, add_zero]

/-- Compound Poisson jump intensity $\Lambda_a = \int_0^\infty \nu_2(x)\,\mathrm{d}x$
(`eq:levy:hom_arem`). -/
def tsSubRemIntensity (c α a : ℝ) (q : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), tsSubRemDensity₂ c α a q x

/-- Normalized jump distribution for the compound Poisson part of the $a$-remainder
(`prop:sub_hom`). -/
def tsSubRemJumpLaw (c α a : ℝ) (q : ℝ → ℝ) : Measure ℝ :=
  @ite _ (0 < tsSubRemIntensity c α a q) (Classical.propDecidable _)
    (volume.withDensity fun x ↦
      ENNReal.ofReal (tsSubRemDensity₂ c α a q x / tsSubRemIntensity c α a q))
    (Measure.dirac 1)

theorem tsSubRemJumpLaw_isProbabilityMeasure {c α a : ℝ} {q : ℝ → ℝ} (hc : 0 ≤ c) (ha0 : 0 < a)
    (ha1 : a ≤ 1) (hq : IsOneSidedTemperingFunction q)
    (hint : IntegrableOn (tsSubRemDensity₂ c α a q) (Ioi 0)) :
    IsProbabilityMeasure (tsSubRemJumpLaw c α a q) := by
  classical
  by_cases hpos : 0 < tsSubRemIntensity c α a q
  · rw [tsSubRemJumpLaw, ite_eq_left hpos]
    refine ⟨?_⟩
    have hsub : IntegrableOn (tsSubRemDensity₂ c α a q) (Iic 0) :=
      integrableOn_zero.congr_fun (fun x hx ↦ (tsSubRemDensity₂_of_nonpos _ _ _ _ hx).symm)
        measurableSet_Iic
    have huniv : Integrable (tsSubRemDensity₂ c α a q) := by
      rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
      exact hsub.union hint
    have hdiv_int : Integrable (fun x ↦ tsSubRemDensity₂ c α a q x / tsSubRemIntensity c α a q) :=
      huniv.div_const _
    have hint_eq : ∫ x, tsSubRemDensity₂ c α a q x = tsSubRemIntensity c α a q := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hsub hint,
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ tsSubRemDensity₂_of_nonpos _ _ _ _ hx,
        zero_add, tsSubRemIntensity]
    have hnn : ∀ x, 0 ≤ tsSubRemDensity₂ c α a q x / tsSubRemIntensity c α a q := fun x ↦
      div_nonneg (tsSubRemDensity₂_nonneg hc ha0 ha1 hq x) hpos.le
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdiv_int (ae_of_all _ hnn),
      integral_div, hint_eq, div_self hpos.ne', ENNReal.ofReal_one]
  · rw [tsSubRemJumpLaw, ite_eq_right hpos]; infer_instance

theorem tsSubRemJumpLaw_singleton_zero (c α a : ℝ) (q : ℝ → ℝ) :
    tsSubRemJumpLaw c α a q {0} = 0 := by
  classical
  by_cases hpos : 0 < tsSubRemIntensity c α a q
  · rw [tsSubRemJumpLaw, ite_eq_left hpos, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  · rw [tsSubRemJumpLaw, ite_eq_right hpos, Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp

/-- Frullani integral identity for antitone tempering functions with right limit $L_0$ at $0^+$ and
$0$ at $+\infty$: $\int_0^\infty (q(x) - q(x/a))/x\,\mathrm{d}x = -L_0 \log a$ and the integrand is
`IntegrableOn` `(0, ∞)`. -/
theorem frullani_lintegral_alpha_zero {q : ℝ → ℝ} {a L₀ : ℝ} (hq_meas : Measurable q)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_ant : AntitoneOn q (Ici 0))
    (hq0 : Tendsto q (𝓝[>] 0) (𝓝 L₀)) (hqtop : Tendsto q atTop (𝓝 0))
    (ha0 : 0 < a) (ha1 : a < 1) :
    IntegrableOn (fun x : ℝ ↦ (q x - q (x / a)) / x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (q x - q (x / a)) / x = -L₀ * Real.log a := by
  let g : ℝ → ℝ := fun x ↦ (q x - q (x / a)) / x
  have hg_meas : Measurable g :=
    (hq_meas.sub (hq_meas.comp (measurable_id.div_const a))).div measurable_id
  have hg_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦ by
    have hx0 : 0 < x := hx
    have hax : x ≤ x / a := (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hx0.le ha1.le)
    exact div_nonneg (sub_nonneg.mpr (hq_ant hx0.le (div_nonneg hx0.le ha0.le) hax)) hx0.le
  have hq_inv_int : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      IntervalIntegrable (fun x : ℝ ↦ q x / x) volume u v := by
    intro u v hu huv
    have hq_ii : IntervalIntegrable q volume u v :=
      (hq_ant.mono (by
        intro x hx; rw [uIcc_of_le huv] at hx; exact hu.le.trans hx.1)).intervalIntegrable
    have hinv_cont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (uIcc u v) :=
      continuousOn_inv₀.mono fun x hx ↦ by
        rw [uIcc_of_le huv] at hx; exact (hu.trans_le hx.1).ne'
    simpa only [div_eq_mul_inv] using hq_ii.mul_continuousOn hinv_cont
  have hq_div_inv_int : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      IntervalIntegrable (fun x : ℝ ↦ q (x / a) / x) volume u v := by
    intro u v hu huv
    have hq_ii : IntervalIntegrable (fun x : ℝ ↦ q (x / a)) volume u v := by
      refine AntitoneOn.intervalIntegrable fun x hx y hy hxy ↦ ?_
      rw [uIcc_of_le huv] at hx hy
      exact hq_ant (div_nonneg (hu.le.trans hx.1) ha0.le)
        (div_nonneg (hu.le.trans hy.1) ha0.le) (div_le_div_of_nonneg_right hxy ha0.le)
    have hinv_cont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (uIcc u v) :=
      continuousOn_inv₀.mono fun x hx ↦ by
        rw [uIcc_of_le huv] at hx; exact (hu.trans_le hx.1).ne'
    simpa only [div_eq_mul_inv] using hq_ii.mul_continuousOn hinv_cont
  have h_eval (n : ℕ) :
      let ε : ℝ := 1 / ((n : ℝ) + 2)
      let R : ℝ := ((n : ℝ) + 2) / a
      ∫ x in ε..R, g x = (∫ x in ε..(ε / a), q x / x) - ∫ x in R..(R / a), q x / x := by
    intro ε R
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε0 : 0 < ε := by positivity
    have hR0 : 0 < R := by positivity
    have hεa : ε ≤ ε / a := (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hε0.le ha1.le)
    have hRa : R ≤ R / a := (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hR0.le ha1.le)
    have hεaR : ε / a ≤ R := by
      dsimp only [ε, R]
      rw [div_div, div_le_div_iff₀ (by positivity) ha0]
      have hsq : (1 : ℝ) ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2) := by nlinarith
      nlinarith [ha0, hsq]
    have hεR : ε ≤ R := hεa.trans hεaR
    have h1 : IntervalIntegrable (fun x : ℝ ↦ q x / x) volume ε R := hq_inv_int hε0 hεR
    have h2 : IntervalIntegrable (fun x : ℝ ↦ q (x / a) / x) volume ε R :=
      hq_div_inv_int hε0 hεR
    have hcomp : ∫ x in ε..R, q (x / a) / x = ∫ u in (ε / a)..(R / a), q u / u := by
      have heq1 : (fun x : ℝ ↦ q (x / a) / x) = fun x ↦ (fun u ↦ q u / (a * u)) (x / a) := by
        ext x; field_simp [ha0.ne']
      rw [heq1, intervalIntegral.integral_comp_div (f := fun u ↦ q u / (a * u)) ha0.ne',
        smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      field_simp [ha0.ne']
    rw [show g = fun x ↦ q x / x - q (x / a) / x from funext fun x ↦ sub_div _ _ _,
      intervalIntegral.integral_sub h1 h2, hcomp]
    have ha_add : ∫ x in ε..R, q x / x =
        (∫ x in ε..(ε / a), q x / x) + ∫ x in (ε / a)..R, q x / x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hq_inv_int hε0 hεa) (hq_inv_int (div_pos hε0 ha0) hεaR)).symm
    have hb_add : ∫ u in (ε / a)..(R / a), q u / u =
        (∫ u in (ε / a)..R, q u / u) + ∫ u in R..(R / a), q u / u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hq_inv_int (div_pos hε0 ha0) hεaR) (hq_inv_int hR0 hRa)).symm
    rw [ha_add, hb_add]
    ring
  have hlog : ∀ {u : ℝ}, 0 < u → ∫ x in u..(u / a), x⁻¹ = -Real.log a := fun {u} hu ↦ by
    rw [integral_inv_of_pos hu (div_pos hu ha0), Real.log_div (div_pos hu ha0).ne' hu.ne',
      Real.log_div hu.ne' ha0.ne']
    ring
  have hlog_pos : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha0.le ha1.le)
  have htend_left : Tendsto (fun n : ℕ ↦ ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 2) / a),
      q x / x) atTop (𝓝 (-L₀ * Real.log a)) := by
    have hε_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2))
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity)
    have hεa_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) / a) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 2) / a by positivity)
      simpa using (tendsto_nhdsWithin_iff.mp hε_tend).1.div_const a
    have hlow : ∀ n : ℕ, q (1 / ((n : ℝ) + 2) / a) * (-Real.log a) ≤
        ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 2) / a), q x / x := fun n ↦ by
      have hε0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hεa : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) / a :=
        (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hε0.le ha1.le)
      calc q (1 / ((n : ℝ) + 2) / a) * (-Real.log a)
          = q (1 / ((n : ℝ) + 2) / a) * ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 2) / a),
              x⁻¹ := by rw [hlog hε0]
        _ = ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 2) / a),
              q (1 / ((n : ℝ) + 2) / a) * x⁻¹ := by
            rw [intervalIntegral.integral_const_mul]
        _ ≤ ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 2) / a), q x / x := by
            have hinv_ii : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume
                (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2) / a) :=
              ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx ↦ by
                rw [uIcc_of_le hεa] at hx; exact (hε0.trans_le hx.1).ne')
            refine intervalIntegral.integral_mono_on hεa (hinv_ii.const_mul _)
              (hq_inv_int hε0 hεa) ?_
            intro x hx
            have hx0 : 0 < x := hε0.trans_le hx.1
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right
              (hq_ant hx0.le (div_nonneg hε0.le ha0.le) hx.2) (inv_nonneg.mpr hx0.le)
    have hupp : ∀ n : ℕ, ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 2) / a), q x / x ≤
        q (1 / ((n : ℝ) + 2)) * (-Real.log a) := fun n ↦ by
      have hε0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hεa : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) / a :=
        (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hε0.le ha1.le)
      calc ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 2) / a), q x / x
          ≤ ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 2) / a),
              q (1 / ((n : ℝ) + 2)) * x⁻¹ := by
            have hinv_ii : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume
                (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2) / a) :=
              ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx ↦ by
                rw [uIcc_of_le hεa] at hx; exact (hε0.trans_le hx.1).ne')
            refine intervalIntegral.integral_mono_on hεa (hq_inv_int hε0 hεa)
              (hinv_ii.const_mul _) ?_
            intro x hx
            have hx0 : 0 < x := hε0.trans_le hx.1
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hq_ant hε0.le hx0.le hx.1) (inv_nonneg.mpr hx0.le)
        _ = q (1 / ((n : ℝ) + 2)) * (-Real.log a) := by
            rw [intervalIntegral.integral_const_mul, hlog hε0]
    have hl : Tendsto (fun n : ℕ ↦ q (1 / ((n : ℝ) + 2) / a) * (-Real.log a)) atTop
        (𝓝 (-L₀ * Real.log a)) := by
      simpa only [Function.comp_apply, mul_neg, neg_mul] using
        (hq0.comp hεa_tend).mul_const (-Real.log a)
    have hu : Tendsto (fun n : ℕ ↦ q (1 / ((n : ℝ) + 2)) * (-Real.log a)) atTop
        (𝓝 (-L₀ * Real.log a)) := by
      simpa only [Function.comp_apply, mul_neg, neg_mul] using
        (hq0.comp hε_tend).mul_const (-Real.log a)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu hlow hupp
  have htend_right : Tendsto (fun n : ℕ ↦ ∫ x in (((n : ℝ) + 2) / a)..(((n : ℝ) + 2) / a / a),
      q x / x) atTop (𝓝 0) := by
    have hR_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / a) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const ha0
    have hlow : ∀ n : ℕ, 0 ≤ ∫ x in (((n : ℝ) + 2) / a)..(((n : ℝ) + 2) / a / a), q x / x :=
      fun n ↦ by
        have hR0 : (0 : ℝ) < ((n : ℝ) + 2) / a := by positivity
        have hRa : ((n : ℝ) + 2) / a ≤ ((n : ℝ) + 2) / a / a :=
          (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hR0.le ha1.le)
        exact intervalIntegral.integral_nonneg hRa fun x hx ↦
          div_nonneg (hq_nn x) (hR0.le.trans hx.1)
    have hupp : ∀ n : ℕ, ∫ x in (((n : ℝ) + 2) / a)..(((n : ℝ) + 2) / a / a), q x / x ≤
        q (((n : ℝ) + 2) / a) * (-Real.log a) := fun n ↦ by
      have hR0 : (0 : ℝ) < ((n : ℝ) + 2) / a := by positivity
      have hRa : ((n : ℝ) + 2) / a ≤ ((n : ℝ) + 2) / a / a :=
        (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hR0.le ha1.le)
      calc ∫ x in (((n : ℝ) + 2) / a)..(((n : ℝ) + 2) / a / a), q x / x
          ≤ ∫ x in (((n : ℝ) + 2) / a)..(((n : ℝ) + 2) / a / a),
              q (((n : ℝ) + 2) / a) * x⁻¹ := by
            have hinv_ii : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume
                (((n : ℝ) + 2) / a) (((n : ℝ) + 2) / a / a) :=
              ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx ↦ by
                rw [uIcc_of_le hRa] at hx; exact (hR0.trans_le hx.1).ne')
            refine intervalIntegral.integral_mono_on hRa (hq_inv_int hR0 hRa)
              (hinv_ii.const_mul _) ?_
            intro x hx
            have hx0 : 0 < x := hR0.trans_le hx.1
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hq_ant hR0.le hx0.le hx.1) (inv_nonneg.mpr hx0.le)
        _ = q (((n : ℝ) + 2) / a) * (-Real.log a) := by
            rw [intervalIntegral.integral_const_mul, hlog hR0]
    have hu : Tendsto (fun n : ℕ ↦ q (((n : ℝ) + 2) / a) * (-Real.log a)) atTop (𝓝 0) := by
      simpa using (hqtop.comp hR_tend).mul_const (-Real.log a)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu hlow hupp
  have htend_I : Tendsto (fun n : ℕ ↦ ∫ x in (1 / ((n : ℝ) + 2))..(((n : ℝ) + 2) / a), g x)
      atTop (𝓝 (-L₀ * Real.log a)) := by
    have hsub := htend_left.sub htend_right
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ (h_eval n).symm
  have hL₀_nn : 0 ≤ L₀ :=
    ge_of_tendsto hq0 (eventually_nhdsWithin_of_forall fun x _ ↦ hq_nn x)
  have hres_nn : 0 ≤ -L₀ * Real.log a := by
    rw [neg_mul, ← mul_neg]; exact mul_nonneg hL₀_nn hlog_pos
  let s : ℕ → Set ℝ := fun n ↦ Ioc (1 / ((n : ℝ) + 2)) (((n : ℝ) + 2) / a)
  have hs_mono : Monotone s := by
    intro n m hnm x hx
    have hnm' : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by gcongr
    exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hnm') hx.1,
      hx.2.trans (div_le_div_of_nonneg_right hnm' ha0.le)⟩
  have hs_union : ⋃ n : ℕ, s n = Ioi 0 := by
    ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioi, s]
    constructor
    · rintro ⟨n, h1, _⟩; exact lt_trans (by positivity) h1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / x) (x * a))
      refine ⟨n, ?_, ?_⟩
      · rw [one_div_lt (by positivity) hx]
        exact (le_max_left _ _).trans_lt (hn.trans (by linarith))
      · rw [le_div_iff₀ ha0]
        exact ((le_max_right _ _).trans hn.le).trans (by linarith)
  let φ : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ (s n).indicator (fun y ↦ ENNReal.ofReal (g y)) x
  have hφ_mono : Monotone φ := fun n m hnm x ↦
    Set.indicator_le_indicator_of_subset (hs_mono hnm) (fun _ ↦ zero_le) x
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦
    hg_meas.ennreal_ofReal.indicator measurableSet_Ioc
  have hφ_sup : (⨆ n : ℕ, φ n) = (Ioi (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (g y)) := by
    ext x
    rw [iSup_apply]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [← hs_union] at hx
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx
      rw [indicator_of_mem (hs_union ▸ mem_iUnion.mpr ⟨n₀, hn₀⟩)]
      refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ _) ?_
      exact le_iSup_of_le n₀ (by dsimp only [φ]; rw [indicator_of_mem hn₀])
    · have hnot : ∀ n, x ∉ s n := fun n hn ↦ hx (hs_union ▸ mem_iUnion.mpr ⟨n, hn⟩)
      simp [φ, hx, hnot]
  have hlint_sup : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x) =
      ⨆ n : ℕ, ∫⁻ x in s n, ENNReal.ofReal (g x) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hφ_sup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hφ_meas hφ_mono]
    refine iSup_congr fun n ↦ ?_
    rw [lintegral_indicator measurableSet_Ioc]
  have hlint_eq : ∀ n : ℕ, ∫⁻ x in s n, ENNReal.ofReal (g x) =
      ENNReal.ofReal (∫ x in (1 / ((n : ℝ) + 2))..(((n : ℝ) + 2) / a), g x) := fun n ↦ by
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hεR : 1 / ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) / a := by
      have hεa : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) / a :=
        (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hε0.le ha1.le)
      refine hεa.trans ?_
      rw [div_div, div_le_div_iff₀ (by positivity) ha0]
      have hsq : (1 : ℝ) ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2) := by nlinarith
      nlinarith [ha0, hsq]
    have hint_n : IntegrableOn g (s n) := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hεR).mp (hq_inv_int hε0 hεR)
      have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hεR).mp
        (hq_div_inv_int hε0 hεR)
      exact (h1.sub h2).congr_fun (fun x _ ↦ (sub_div _ _ _).symm) measurableSet_Ioc
    rw [intervalIntegral.integral_of_le hεR]
    refine (ofReal_integral_eq_lintegral_ofReal hint_n ?_).symm
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hg_nn x (lt_trans hε0 hx.1)
  have hmono_lint : Monotone (fun n : ℕ ↦ ∫⁻ x in s n, ENNReal.ofReal (g x)) := fun n m hnm ↦
    lintegral_mono_set (hs_mono hnm)
  have hlim_ofReal : Tendsto (fun n : ℕ ↦ ∫⁻ x in s n, ENNReal.ofReal (g x)) atTop
      (𝓝 (ENNReal.ofReal (-L₀ * Real.log a))) := by
    simp_rw [hlint_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_I
  have hlint_val : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x) =
      ENNReal.ofReal (-L₀ * Real.log a) := by
    rw [hlint_sup]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_lint) hlim_ofReal
  have hint_g : IntegrableOn g (Ioi 0) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ x in Ioi (0 : ℝ), ‖g x‖ₑ < ∞
    have heq : ∫⁻ x in Ioi (0 : ℝ), ‖g x‖ₑ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ Real.eNorm_eq_ofReal (hg_nn x hx)
    rw [heq, hlint_val]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_g, ?_⟩
  have hofReal : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), g x) = ENNReal.ofReal (-L₀ * Real.log a) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g
      (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn), hlint_val]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi hg_nn) hres_nn).mp hofReal

/-- For $\alpha = 0$ and a one-sided tempering function with $\lim_{x \to 0^+} q(x) = 1$,
$\nu_2$ is automatically integrable on $(0, \infty)$ (`prop:sub_hom`). -/
theorem integrableOn_tsSubRemDensity₂_alpha_zero {c a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {q : ℝ → ℝ} (hq : IsOneSidedTemperingFunction q) (hq0 : Tendsto q (𝓝[>] 0) (𝓝 1)) :
    IntegrableOn (tsSubRemDensity₂ c 0 a q) (Ioi 0) := by
  have hfr := (frullani_lintegral_alpha_zero hq.1 hq.2.1 hq.2.2.2.1 hq0 hq.2.2.2.2 ha0 ha1).1
  refine IntegrableOn.congr_fun (hfr.const_mul c) (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [tsSubRemDensity₂_of_pos _ _ _ _ hx, Real.rpow_zero, mul_one, add_zero, Real.rpow_one]
  ring

/-- For $\alpha = 0$ and $\lim_{x \to 0^+} q(x) = 1$, the compound Poisson intensity equals
$-c \log a$ (`prop:sub_hom`). -/
theorem tsSubRemIntensity_alpha_zero {c a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {q : ℝ → ℝ} (hq : IsOneSidedTemperingFunction q) (hq0 : Tendsto q (𝓝[>] 0) (𝓝 1)) :
    tsSubRemIntensity c 0 a q = -(c * Real.log a) := by
  have hfr := (frullani_lintegral_alpha_zero hq.1 hq.2.1 hq.2.2.2.1 hq0 hq.2.2.2.2 ha0 ha1).2
  rw [tsSubRemIntensity]
  calc ∫ x in Ioi (0 : ℝ), tsSubRemDensity₂ c 0 a q x
      = ∫ x in Ioi (0 : ℝ), c * ((q x - q (x / a)) / x) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
          rw [tsSubRemDensity₂_of_pos _ _ _ _ hx, Real.rpow_zero, mul_one, add_zero, Real.rpow_one]
          ring
    _ = c * ∫ x in Ioi (0 : ℝ), (q x - q (x / a)) / x := integral_const_mul c _
    _ = -(c * Real.log a) := by rw [hfr]; ring

/-- Under the repaired small-$x$ hypothesis $q(x) - q(x/a) = O(x^{\alpha+\varepsilon})$
($\varepsilon > 0$) and tail integrability when $\alpha = 0$, $\nu_2$ is integrable on $(0, \infty)$
(`prop:sub_hom`). -/
theorem integrableOn_tsSubRemDensity₂_of_isBigO {c α a ε : ℝ} (hc : 0 ≤ c) (hα0 : 0 ≤ α)
    (_hα1 : α < 1) (ha0 : 0 < a) (ha1 : a < 1) (hε : 0 < ε) {q : ℝ → ℝ}
    (hq : IsOneSidedTemperingFunction q)
    (hsmall : (fun x : ℝ ↦ q x - q (x / a)) =O[𝓝[>] 0] fun x ↦ x ^ (α + ε))
    (htail : 0 < α ∨ IntegrableOn (fun x : ℝ ↦ q x / x ^ (1 + α)) (Ici 1)) :
    IntegrableOn (tsSubRemDensity₂ c α a q) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hsmall.bound
  rw [eventually_nhdsWithin_iff] at hC
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hC
  let δ : ℝ := min (r / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hr0) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsmall_int : IntegrableOn (tsSubRemDensity₂ c α a q) (Ioo 0 δ) := by
    have hpow : IntegrableOn (fun x : ℝ ↦ (c * a ^ α * C) * x ^ (ε - 1)) (Ioo 0 δ) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ0).mpr (by linarith)).const_mul _
    refine hpow.mono' (measurable_tsSubRemDensity₂ hq.1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hxr : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
      exact hx.2.trans_le ((min_le_left _ _).trans (half_lt_self hr0).le)
    have hbd := hr hxr hx0
    have hq_nn : 0 ≤ q x - q (x / a) :=
      sub_nonneg.mpr (hq.2.2.2.1 hx0.le (div_nonneg hx0.le ha0.le)
        ((le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hx0.le ha1.le)))
    rw [Real.norm_of_nonneg hq_nn, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hbd
    rw [tsSubRemDensity₂_of_pos _ _ _ _ hx0,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg ha0.le _)) hq_nn)
        (Real.rpow_nonneg hx0.le _))]
    have hx_pow : x ^ (α + ε) / x ^ (1 + α) = x ^ (ε - 1) := by
      rw [← Real.rpow_sub hx0]; congr 1; ring
    calc c * a ^ α * (q x - q (x / a)) / x ^ (1 + α)
        ≤ c * a ^ α * (C * x ^ (α + ε)) / x ^ (1 + α) := by gcongr
      _ = (c * a ^ α * C) * (x ^ (α + ε) / x ^ (1 + α)) := by ring
      _ = (c * a ^ α * C) * x ^ (ε - 1) := by rw [hx_pow]
  have hmid_int : IntegrableOn (tsSubRemDensity₂ c α a q) (Icc δ 1) := by
    have hbd : IntegrableOn (fun _ : ℝ ↦ c * a ^ α / δ ^ (1 + α)) (Icc δ 1) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hbd.mono' (measurable_tsSubRemDensity₂ hq.1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hx0 : 0 < x := hδ0.trans_le hx.1
    rw [tsSubRemDensity₂_of_pos _ _ _ _ hx0,
      Real.norm_of_nonneg (tsSubRemDensity₂_of_pos c α a q hx0 ▸
        tsSubRemDensity₂_nonneg hc ha0 ha1.le hq x)]
    have hq_le1 : q x - q (x / a) ≤ 1 := by
      linarith [hq.le_one hx0.le, hq.2.1 (x / a)]
    have hpow_le : δ ^ (1 + α) ≤ x ^ (1 + α) := Real.rpow_le_rpow hδ0.le hx.1 (by linarith)
    calc c * a ^ α * (q x - q (x / a)) / x ^ (1 + α)
        ≤ c * a ^ α * 1 / δ ^ (1 + α) := by gcongr
      _ = c * a ^ α / δ ^ (1 + α) := by ring
  have htail_int : IntegrableOn (tsSubRemDensity₂ c α a q) (Ici 1) := by
    rcases htail with hα_pos | hq_tail
    · have hpow : IntegrableOn (fun x : ℝ ↦ (c * a ^ α) * x ^ (-(1 + α))) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          ((integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith))).const_mul _
      refine hpow.mono' (measurable_tsSubRemDensity₂ hq.1).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [tsSubRemDensity₂_of_pos _ _ _ _ hx0,
        Real.norm_of_nonneg (tsSubRemDensity₂_of_pos c α a q hx0 ▸
          tsSubRemDensity₂_nonneg hc ha0 ha1.le hq x),
        div_eq_mul_inv, ← Real.rpow_neg hx0.le]
      have hq_le1 : q x - q (x / a) ≤ 1 := by linarith [hq.le_one hx0.le, hq.2.1 (x / a)]
      calc c * a ^ α * (q x - q (x / a)) * x ^ (-(1 + α))
          ≤ c * a ^ α * 1 * x ^ (-(1 + α)) := by gcongr
        _ = c * a ^ α * x ^ (-(1 + α)) := by ring
    · refine (hq_tail.const_mul (c * a ^ α)).mono'
        (measurable_tsSubRemDensity₂ hq.1).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [tsSubRemDensity₂_of_pos _ _ _ _ hx0,
        Real.norm_of_nonneg (tsSubRemDensity₂_of_pos c α a q hx0 ▸
          tsSubRemDensity₂_nonneg hc ha0 ha1.le hq x)]
      have hq_le : q x - q (x / a) ≤ q x := sub_le_self _ (hq.2.1 _)
      calc c * a ^ α * (q x - q (x / a)) / x ^ (1 + α)
          ≤ c * a ^ α * q x / x ^ (1 + α) := by gcongr
        _ = (c * a ^ α) * (q x / x ^ (1 + α)) := by ring
  have hunion : Ioi (0 : ℝ) = Ioo 0 δ ∪ Icc δ 1 ∪ Ici 1 := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Icc, mem_Ici]
    constructor
    · intro hx0
      rcases lt_or_ge x δ with h1 | h1
      · exact Or.inl (Or.inl ⟨hx0, h1⟩)
      · rcases le_or_gt x 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2.le
    · rintro ((⟨hx0, _⟩ | ⟨hx1, _⟩) | hx1)
      · exact hx0
      · exact hδ0.trans_le hx1
      · exact zero_lt_one.trans_le hx1
  rw [hunion]
  exact (hsmall_int.union hmid_int).union htail_int

/-- **Repaired Proposition `prop:sub_hom`** (`eq:levy:hom_arem`): for $0 \le \alpha < 1$, $c \ge 0$,
$0 < a < 1$, and a one-sided tempering function $q$ satisfying tail integrability and
$\int_0^\infty \nu_2(x)\,\mathrm{d}x < \infty$ (implied for $\alpha = 0$ by
`integrableOn_tsSubRemDensity₂_alpha_zero` and for $\alpha \in (0, 1)$ by
`integrableOn_tsSubRemDensity₂_of_isBigO`), the $a$-remainder of `tsSubLaw c α q` factors as the
convolution of `tsSubLaw (c * (1 - a ^ α)) α q` and `compoundPoissonMeasure` with intensity
$\Lambda_a$ and jump law `tsSubRemJumpLaw c α a q`. -/
theorem tsSubARemainder_eq_conv_compoundPoisson {c α a : ℝ} (hc : 0 ≤ c) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (ha0 : 0 < a) (ha1 : a < 1) {q : ℝ → ℝ} (hq : IsOneSidedTemperingFunction q)
    (htail : 0 < α ∨ IntegrableOn (fun x : ℝ ↦ q x / x ^ (1 + α)) (Ici 1))
    (hint2 : IntegrableOn (tsSubRemDensity₂ c α a q) (Ioi 0)) :
    IsARemainder (tsSubLaw c α q)
      (tsSubLaw (c * (1 - a ^ α)) α q ∗
        compoundPoissonMeasure (Real.toNNReal (tsSubRemIntensity c α a q))
          (tsSubRemJumpLaw c α a q)) a := by
  have ha_le1 : a ^ α ≤ 1 := Real.rpow_le_one ha0.le ha1.le hα0
  have hc1 : 0 ≤ c * (1 - a ^ α) := mul_nonneg hc (sub_nonneg.mpr ha_le1)
  have hsato : IsSatoKFunction (tsSubSatoK c α q) := by
    refine ⟨measurable_tsSubSatoK hq.1, fun x ↦ by
        rw [tsSubSatoK_def]; split_ifs with hx
        · exact div_nonneg (mul_nonneg hc (hq.2.1 x)) (Real.rpow_nonneg hx.le _)
        · exact le_rfl,
      tsSubSatoK_of_nonpos _ _ _ le_rfl, fun x hx y hy _ ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
    · rw [tsSubSatoK_of_nonpos _ _ _ (mem_Iio.mp hx).le,
        tsSubSatoK_of_nonpos _ _ _ (mem_Iio.mp hy).le]
    · rw [tsSubSatoK_of_pos _ _ _ hx, tsSubSatoK_of_pos _ _ _ hy]
      exact div_le_div₀ (mul_nonneg hc (hq.2.1 x))
        (mul_le_mul_of_nonneg_left (hq.2.2.2.1 (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le hxy) hc)
        (Real.rpow_pos_of_pos hx α) (Real.rpow_le_rpow (mem_Ioi.mp hx).le hxy hα0)
    · rw [satoLevyMeasure_tsSubSatoK]
      exact (isSubordinatorLevyMeasure_tsSubLevyMeasure hc hα1 hq htail).1.1
  have hfv_orig : IsFiniteVariationLevyMeasure (satoLevyMeasure (tsSubSatoK c α q)) := by
    rw [satoLevyMeasure_tsSubSatoK]
    exact (isSubordinatorLevyMeasure_iff_finiteVariation.mp
      (isSubordinatorLevyMeasure_tsSubLevyMeasure hc hα1 hq htail)).2
  have hrem := isARemainder_pureJumpLevyMeasure_sato hsato hfv_orig ha0 ha1
  have hlaw_orig : tsSubLaw c α q = pureJumpLevyMeasure 0 (satoLevyMeasure (tsSubSatoK c α q))
      hfv_orig := by
    rw [tsSubLaw_eq_pureJumpLevyMeasure hc hα1 hq htail]
    simp only [pureJumpLevyMeasure_def, satoLevyMeasure_tsSubSatoK]
  rw [← hlaw_orig] at hrem
  let ν₁ := tsSubLevyMeasure (c * (1 - a ^ α)) α q
  let ν₂ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (tsSubRemDensity₂ c α a q x)
  have hfv₁ : IsFiniteVariationLevyMeasure ν₁ :=
    (isSubordinatorLevyMeasure_iff_finiteVariation.mp
      (isSubordinatorLevyMeasure_tsSubLevyMeasure hc1 hα1 hq htail)).2
  have hν₂_fin : IsFiniteMeasure ν₂ := by
    have hsub : IntegrableOn (tsSubRemDensity₂ c α a q) (Iic 0) :=
      integrableOn_zero.congr_fun (fun x hx ↦ (tsSubRemDensity₂_of_nonpos _ _ _ _ hx).symm)
        measurableSet_Iic
    have huniv : Integrable (tsSubRemDensity₂ c α a q) := by
      rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
      exact hsub.union hint2
    refine ⟨?_⟩
    dsimp only [ν₂]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal huniv
        (ae_of_all _ (tsSubRemDensity₂_nonneg hc ha0 ha1.le hq))]
    exact ENNReal.ofReal_lt_top
  have hν₂_zero : ν₂ {0} = 0 := by simp [ν₂]
  have hfv₂ : IsFiniteVariationLevyMeasure ν₂ :=
    isFiniteVariationLevyMeasure_of_isFiniteMeasure hν₂_zero
  have hsplit : aRemainderLevyMeasure (tsSubSatoK c α q) a = ν₁ + ν₂ := by
    dsimp only [ν₁, ν₂]
    rw [aRemainderLevyMeasure_def, tsSubLevyMeasure_def,
      ← withDensity_add_left (measurable_tsSubLevyDensity hq.1).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    have hnn₁ : 0 ≤ tsSubLevyDensity (c * (1 - a ^ α)) α q x := by
      rw [tsSubLevyDensity_def]; split_ifs with hx
      · exact div_nonneg (mul_nonneg hc1 (hq.2.1 x)) (Real.rpow_nonneg hx.le _)
      · exact le_rfl
    have hnn₂ : 0 ≤ tsSubRemDensity₂ c α a q x := tsSubRemDensity₂_nonneg hc ha0 ha1.le hq x
    rw [← ENNReal.ofReal_add hnn₁ hnn₂, aRemainderLevyDensity_tsSubSatoK_eq_add c α ha0 q x]
    congr 1
  have hcp : pureJumpLevyMeasure 0 ν₂ hfv₂ =
      compoundPoissonMeasure (Real.toNNReal (tsSubRemIntensity c α a q))
        (tsSubRemJumpLaw c α a q) := by
    classical
    by_cases hpos : 0 < tsSubRemIntensity c α a q
    · have hprob := tsSubRemJumpLaw_isProbabilityMeasure hc ha0 ha1.le hq hint2
      have hsmul : ν₂ = ENNReal.ofReal (tsSubRemIntensity c α a q) • tsSubRemJumpLaw c α a q := by
        ext s hs
        dsimp only [ν₂]
        rw [smul_apply, smul_eq_mul, tsSubRemJumpLaw, ite_eq_left hpos,
          withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_const_mul _
          ((measurable_tsSubRemDensity₂ hq.1).div_const _).ennreal_ofReal]
        refine setLIntegral_congr_fun hs fun x _ ↦ ?_
        rw [← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
      have heq_m : pureJumpLevyMeasure 0 ν₂ hfv₂ =
          pureJumpLevyMeasure 0
            (ENNReal.ofReal (tsSubRemIntensity c α a q) • tsSubRemJumpLaw c α a q)
            (isFiniteVariationLevyMeasure_smul (tsSubRemJumpLaw_singleton_zero c α a q)) := by
        simp only [pureJumpLevyMeasure_def, hsmul]
      rw [heq_m]
      exact pureJumpLevyMeasure_smul_eq_compoundPoisson hpos.le _
        (tsSubRemJumpLaw_singleton_zero c α a q)
    · have hΛ_nonneg : 0 ≤ tsSubRemIntensity c α a q :=
        setIntegral_nonneg measurableSet_Ioi fun x _ ↦ tsSubRemDensity₂_nonneg hc ha0 ha1.le hq x
      have hΛ_zero : tsSubRemIntensity c α a q = 0 := le_antisymm (not_lt.mp hpos) hΛ_nonneg
      have hae_pos : ∀ᵐ x ∂(volume.restrict (Ioi 0)), tsSubRemDensity₂ c α a q x = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
            tsSubRemDensity₂_nonneg hc ha0 ha1.le hq x) hint2).mp hΛ_zero
      have hae_univ : tsSubRemDensity₂ c α a q =ᵐ[volume] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        have hm : MeasurableSet {x : ℝ | tsSubRemDensity₂ c α a q x ≠ 0} :=
          (measurable_tsSubRemDensity₂ hq.1) (measurableSet_singleton 0).compl
        have hsub : {x : ℝ | tsSubRemDensity₂ c α a q x ≠ 0} ⊆
            {x : ℝ | tsSubRemDensity₂ c α a q x ≠ 0} ∩ Ioi 0 := fun x hx ↦
          ⟨hx, lt_of_not_ge fun hle ↦ hx (tsSubRemDensity₂_of_nonpos _ _ _ _ hle)⟩
        refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
        rw [← Measure.restrict_apply hm]
        exact le_of_eq (ae_iff.mp hae_pos)
      have hν₂_zero_m : ν₂ = 0 := by
        dsimp only [ν₂]
        have hz : (fun x ↦ ENNReal.ofReal (tsSubRemDensity₂ c α a q x)) =ᵐ[volume] 0 :=
          hae_univ.mono fun x hx ↦ by
            dsimp only [Pi.zero_apply] at hx ⊢
            rw [hx, ENNReal.ofReal_zero]
        exact (withDensity_congr_ae hz).trans withDensity_zero
      have heq_m : pureJumpLevyMeasure 0 ν₂ hfv₂ =
          pureJumpLevyMeasure 0 0 isFiniteVariationLevyMeasure_zero := by
        simp only [pureJumpLevyMeasure_def, hν₂_zero_m]
      rw [heq_m, pureJumpLevyMeasure_dirac, hΛ_zero, Real.toNNReal_zero,
        compoundPoissonMeasure_zero]
  have hconcl_m : pureJumpLevyMeasure 0 (aRemainderLevyMeasure (tsSubSatoK c α q) a)
      (isFiniteVariationLevyMeasure_aRemainderLevyMeasure hsato hfv_orig a) =
      tsSubLaw (c * (1 - a ^ α)) α q ∗
        compoundPoissonMeasure (Real.toNNReal (tsSubRemIntensity c α a q))
          (tsSubRemJumpLaw c α a q) := by
    have heq_s : pureJumpLevyMeasure 0 (aRemainderLevyMeasure (tsSubSatoK c α q) a)
        (isFiniteVariationLevyMeasure_aRemainderLevyMeasure hsato hfv_orig a) =
        pureJumpLevyMeasure (0 + 0) (ν₁ + ν₂) (isFiniteVariationLevyMeasure_add hfv₁ hfv₂) := by
      simp only [pureJumpLevyMeasure_def, add_zero, hsplit]
    rw [heq_s, pureJumpLevyMeasure_add hfv₁ hfv₂, hcp,
      tsSubLaw_eq_pureJumpLevyMeasure hc1 hα1 hq htail]
  rwa [hconcl_m] at hrem

end PropSubHom

section PropSubHomErratum

/-- Explicit counterexample tempering function showing that $q(x) - q(\gamma x) = o(x^\alpha)$ is
insufficient for $\Lambda_a < \infty$ in `prop:sub_hom` when $0 < \alpha < 1$:
$q(x) = 1 - x^\alpha / (-\log x)$ on $(0, e^{-2}]$ with continuous exponential tail on
$(e^{-2}, \infty)$. -/
def erratumTemperingFn (α x : ℝ) : ℝ :=
  if x ≤ 0 then 1
  else if x ≤ Real.exp (-2) then 1 - x ^ α / (-Real.log x)
  else (1 - (Real.exp (-2)) ^ α / 2) * Real.exp (-(x - Real.exp (-2)))

private lemma erratum_cut_lt_one : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

private lemma erratum_cut_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)

private lemma erratum_small_le_half {α x : ℝ} (hα0 : 0 ≤ α) (hx0 : 0 < x)
    (hx1 : x ≤ Real.exp (-2)) : x ^ α / (-Real.log x) ≤ 1 / 2 := by
  have hlog : 2 ≤ -Real.log x := by
    have := Real.log_le_log hx0 hx1
    rw [Real.log_exp] at this
    linarith
  have hpow : x ^ α ≤ 1 := Real.rpow_le_one hx0.le (hx1.trans erratum_cut_lt_one.le) hα0
  have hdiv : x ^ α / (-Real.log x) ≤ 1 / 2 :=
    div_le_div₀ (zero_le_one) hpow (by norm_num) hlog
  exact hdiv

private lemma erratum_at_cut (α : ℝ) :
    1 - (Real.exp (-2)) ^ α / (-Real.log (Real.exp (-2))) =
      (1 - (Real.exp (-2)) ^ α / 2) * Real.exp (-(Real.exp (-2) - Real.exp (-2))) := by
  rw [Real.log_exp, sub_self, neg_zero, Real.exp_zero, mul_one]; norm_num

/-- `erratumTemperingFn α` is a valid one-sided tempering function for all $0 < \alpha$. -/
theorem isOneSidedTemperingFunction_erratumTemperingFn {α : ℝ} (hα0 : 0 < α) :
    IsOneSidedTemperingFunction (erratumTemperingFn α) := by
  have hmeas : Measurable (erratumTemperingFn α) := by
    rw [show erratumTemperingFn α = fun x ↦
        if x ≤ 0 then 1
        else if x ≤ Real.exp (-2) then 1 - x ^ α / (-Real.log x)
        else (1 - (Real.exp (-2)) ^ α / 2) * Real.exp (-(x - Real.exp (-2))) from
      funext fun _ ↦ rfl]
    refine Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic ?_ ?_)
    · exact measurable_const.sub ((measurable_id.pow_const α).div (Real.measurable_log.neg))
    · exact measurable_const.mul ((Real.continuous_exp.measurable).comp (by fun_prop))
  have hnn : ∀ x, 0 ≤ erratumTemperingFn α x := fun x ↦ by
    rw [erratumTemperingFn]
    split_ifs with h1 h2
    · exact zero_le_one
    · linarith [erratum_small_le_half hα0.le (not_le.mp h1) h2]
    · have hhalf : (Real.exp (-2)) ^ α / 2 ≤ 1 / 2 := by
        have := erratum_small_le_half hα0.le erratum_cut_pos le_rfl
        rwa [Real.log_exp, neg_neg] at this
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have h0 : erratumTemperingFn α 0 = 1 := by simp [erratumTemperingFn]
  have hant_pos : ∀ {x y : ℝ}, 0 < x → x ≤ y →
      erratumTemperingFn α y ≤ erratumTemperingFn α x := by
    intro x y hx hxy
    have hy : 0 < y := hx.trans_le hxy
    have hlog_neg : ∀ {z : ℝ}, 0 < z → z ≤ Real.exp (-2) → 0 < -Real.log z := fun hz hz1 ↦ by
      have := Real.log_le_log hz hz1
      rw [Real.log_exp] at this; linarith
    by_cases hxc : x ≤ Real.exp (-2) <;> by_cases hyc : y ≤ Real.exp (-2)
    · rw [erratumTemperingFn, ite_eq_right (not_le.mpr hy), ite_eq_left hyc,
        erratumTemperingFn, ite_eq_right (not_le.mpr hx), ite_eq_left hxc]
      have h1 : x ^ α ≤ y ^ α := Real.rpow_le_rpow hx.le hxy hα0.le
      have h2 : -Real.log y ≤ -Real.log x := neg_le_neg (Real.log_le_log hx hxy)
      have hfrac : x ^ α / (-Real.log x) ≤ y ^ α / (-Real.log y) :=
        div_le_div₀ (Real.rpow_nonneg hy.le α) h1 (hlog_neg hy hyc) h2
      linarith
    · have hcut : erratumTemperingFn α (Real.exp (-2)) ≤ erratumTemperingFn α x := by
        rw [erratumTemperingFn, ite_eq_right (not_le.mpr erratum_cut_pos), ite_eq_left le_rfl,
          erratumTemperingFn, ite_eq_right (not_le.mpr hx), ite_eq_left hxc]
        have h1 : x ^ α ≤ (Real.exp (-2)) ^ α := Real.rpow_le_rpow hx.le hxc hα0.le
        have h2 : -Real.log (Real.exp (-2)) ≤ -Real.log x := neg_le_neg (Real.log_le_log hx hxc)
        have hfrac : x ^ α / (-Real.log x) ≤ (Real.exp (-2)) ^ α / (-Real.log (Real.exp (-2))) :=
          div_le_div₀ (Real.rpow_nonneg erratum_cut_pos.le α) h1
            (hlog_neg erratum_cut_pos le_rfl) h2
        linarith
      have htail : erratumTemperingFn α y ≤ erratumTemperingFn α (Real.exp (-2)) := by
        rw [erratumTemperingFn, ite_eq_right (not_le.mpr hy), ite_eq_right hyc,
          erratumTemperingFn, ite_eq_right (not_le.mpr erratum_cut_pos), ite_eq_left le_rfl,
          erratum_at_cut α]
        have hpre_nn : 0 ≤ 1 - (Real.exp (-2)) ^ α / 2 := by
          have := erratum_small_le_half hα0.le erratum_cut_pos le_rfl
          rw [Real.log_exp, neg_neg] at this; linarith
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [not_le.mp hyc])) hpre_nn
      exact htail.trans hcut
    · exact False.elim (hxc ((hxy.trans hyc)))
    · rw [erratumTemperingFn, ite_eq_right (not_le.mpr hy), ite_eq_right hyc,
        erratumTemperingFn, ite_eq_right (not_le.mpr hx), ite_eq_right hxc]
      have hpre_nn : 0 ≤ 1 - (Real.exp (-2)) ^ α / 2 := by
        have := erratum_small_le_half hα0.le erratum_cut_pos le_rfl
        rw [Real.log_exp, neg_neg] at this; linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hpre_nn
  have hant : AntitoneOn (erratumTemperingFn α) (Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx0
    · rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy0
      · exact le_rfl
      · rw [h0, erratumTemperingFn, ite_eq_right (not_le.mpr hy0)]
        split_ifs with hyc
        · have hlog_nn : 0 ≤ -Real.log y := by
            have := Real.log_le_log hy0 hyc; rw [Real.log_exp] at this; linarith
          have := div_nonneg (Real.rpow_nonneg hy0.le α) hlog_nn
          linarith
        · have hpre_le : 1 - (Real.exp (-2)) ^ α / 2 ≤ 1 := by
            have := div_nonneg (Real.rpow_nonneg erratum_cut_pos.le α) (by norm_num : (0 : ℝ) ≤ 2)
            linarith
          have hexp_le : Real.exp (-(y - Real.exp (-2))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [not_le.mp hyc])
          nlinarith [Real.exp_pos (-(y - Real.exp (-2)))]
    · exact hant_pos hx0 hxy
  have htop : Tendsto (erratumTemperingFn α) atTop (𝓝 0) := by
    have hev : erratumTemperingFn α =ᶠ[atTop]
        fun x ↦ (1 - (Real.exp (-2)) ^ α / 2) * Real.exp (-(x - Real.exp (-2))) := by
      filter_upwards [eventually_gt_atTop (Real.exp (-2))] with x hx
      rw [erratumTemperingFn, ite_eq_right (not_le.mpr (erratum_cut_pos.trans hx)),
        ite_eq_right (not_le.mpr hx)]
    refine (Tendsto.congr' hev.symm ?_)
    have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-(x - Real.exp (-2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_add tendsto_const_nhds))
    simpa only [mul_zero] using hlim.const_mul (1 - (Real.exp (-2)) ^ α / 2)
  exact ⟨hmeas, hnn, h0, hant, htop⟩

/-- `erratumTemperingFn α` satisfies $q(x) - q(\gamma x) = o(x^\alpha)$ as $x \to 0^+$ for all
$\gamma > 0$, matching the printed hypothesis of Proposition `prop:sub_hom`. -/
theorem erratumTemperingFn_littleO {α γ : ℝ} (hγ : 0 < γ) :
    (fun x : ℝ ↦ erratumTemperingFn α x - erratumTemperingFn α (γ * x)) =o[𝓝[>] 0]
      fun x ↦ x ^ α := by
  let δ : ℝ := min (Real.exp (-2)) (Real.exp (-2) / γ)
  have hδ0 : 0 < δ := lt_min erratum_cut_pos (div_pos erratum_cut_pos hγ)
  have hev : (fun x : ℝ ↦ erratumTemperingFn α x - erratumTemperingFn α (γ * x)) =ᶠ[𝓝[>] 0]
      fun x ↦ (γ ^ α / (-Real.log (γ * x)) - 1 / (-Real.log x)) * x ^ α := by
    filter_upwards [Ioo_mem_nhdsGT hδ0] with x hx
    have hx0 : 0 < x := hx.1
    have hx_cut : x ≤ Real.exp (-2) := hx.2.le.trans (min_le_left _ _)
    have hγx0 : 0 < γ * x := mul_pos hγ hx0
    have hγx_cut : γ * x ≤ Real.exp (-2) :=
      (le_div_iff₀' hγ).mp (hx.2.le.trans (min_le_right _ _))
    rw [erratumTemperingFn, ite_eq_right (not_le.mpr hx0), ite_eq_left hx_cut,
      erratumTemperingFn, ite_eq_right (not_le.mpr hγx0), ite_eq_left hγx_cut,
      Real.mul_rpow hγ.le hx0.le]
    ring
  have hlog_inv : Tendsto (fun x : ℝ ↦ (-Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact tendsto_inv_atTop_zero.comp hneg
  have hlogγ_inv : Tendsto (fun x : ℝ ↦ (-Real.log (γ * x))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ γ * x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ mul_pos hγ hx)
      simpa only [id_eq, mul_zero] using ((continuous_id.const_mul γ).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact hlog_inv.comp hmul
  have hcoeff : Tendsto (fun x : ℝ ↦ γ ^ α / (-Real.log (γ * x)) - 1 / (-Real.log x))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hlogγ_inv.const_mul (γ ^ α)).sub (hlog_inv.const_mul 1)
  have hlo : (fun x : ℝ ↦ (γ ^ α / (-Real.log (γ * x)) - 1 / (-Real.log x)) * x ^ α)
      =o[𝓝[>] 0] fun x ↦ x ^ α := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hcoeff.eventually (Metric.ball_mem_nhds 0 hε)] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hx).le (norm_nonneg _)
  exact hlo.congr' hev.symm EventuallyEq.rfl

/-- Despite satisfying `IsOneSidedTemperingFunction` and `erratumTemperingFn_littleO`,
`erratumTemperingFn α` has divergent remainder intensity $\Lambda_a = \infty$ for every
$0 < \alpha < 1$, $0 < a < 1$, $c > 0$. -/
theorem not_integrableOn_erratumRemDensity₂ {c α a : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (_hα1 : α < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ IntegrableOn (tsSubRemDensity₂ c α a (erratumTemperingFn α)) (Ioi 0) := by
  intro hint
  let r : ℝ := a * Real.exp (-2)
  have hr0 : 0 < r := mul_pos ha0 erratum_cut_pos
  have hr_cut : r < Real.exp (-2) := mul_lt_of_lt_one_left erratum_cut_pos ha1
  have hr_lt1 : r < 1 := hr_cut.trans erratum_cut_lt_one
  have hlogr : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr_lt1)
  let M : ℝ := ∫ x in Ioi (0 : ℝ), tsSubRemDensity₂ c α a (erratumTemperingFn α) x
  have hK : 0 < c * (1 - a ^ α) := mul_pos hc (sub_pos.mpr (Real.rpow_lt_one ha0.le ha1 hα0))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-Real.log r)
  have hbound : ∀ n : ℕ, N₀ ≤ n →
      c * (1 - a ^ α) * ((n : ℝ) - Real.log (-Real.log r)) ≤ M := by
    intro n hn
    let L : ℝ := Real.exp (-Real.exp (n : ℝ))
    have hL_exp : -Real.log L = Real.exp (n : ℝ) := by simp [L]
    have hLr : L < r := by
      rw [← Real.log_lt_log_iff (Real.exp_pos _) hr0, Real.log_exp]
      have h1 : -Real.log r < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
      have h2 : (n : ℝ) < Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
      linarith
    have hL0 : 0 < L := Real.exp_pos _
    have hint_ioc : IntegrableOn (tsSubRemDensity₂ c α a (erratumTemperingFn α)) (Ioc L r) :=
      hint.mono_set ((Ioc_subset_Ioc_left hL0.le).trans Ioc_subset_Ioi_self)
    have hderiv : ∀ x ∈ uIcc L r,
        HasDerivAt (fun y : ℝ ↦ -Real.log (-Real.log y)) (1 / (x * (-Real.log x))) x := by
      intro x hx
      rw [uIcc_of_le hLr.le, mem_Icc] at hx
      have hx0 : 0 < x := hL0.trans_le hx.1
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hr_lt1
      have hlogx : -Real.log x ≠ 0 := (neg_pos.mpr (Real.log_neg hx0 hx1)).ne'
      have hd1 : HasDerivAt (fun y : ℝ ↦ -Real.log y) (-x⁻¹) x := (Real.hasDerivAt_log hx0.ne').neg
      convert (hd1.log hlogx).neg using 1
      field_simp [hx0.ne', hlogx]
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ 1 / (x * (-Real.log x))) (Icc L r) := by
      refine continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono ?_).neg) ?_
      · intro x hx; rw [mem_Icc] at hx; exact (hL0.trans_le hx.1).ne'
      · intro x hx
        rw [mem_Icc] at hx
        have hx0 : 0 < x := hL0.trans_le hx.1
        have hx1 : x < 1 := lt_of_le_of_lt hx.2 hr_lt1
        exact mul_ne_zero hx0.ne' (neg_pos.mpr (Real.log_neg hx0 hx1)).ne'
    have hinv_ii : IntervalIntegrable (fun x : ℝ ↦ 1 / (x * (-Real.log x))) volume L r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hLr.le).mpr hcont_inv.integrableOn_Icc
    have hftc : ∫ x in L..r, 1 / (x * (-Real.log x)) = (n : ℝ) - Real.log (-Real.log r) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv_ii, hL_exp, Real.log_exp]
      ring
    have hpw : ∀ x ∈ Ioc L r,
        c * (1 - a ^ α) * (1 / (x * (-Real.log x))) ≤
          tsSubRemDensity₂ c α a (erratumTemperingFn α) x := by
      intro x hx
      have hx0 : 0 < x := hL0.trans hx.1
      have hxa0 : 0 < x / a := div_pos hx0 ha0
      have hx_cut : x ≤ Real.exp (-2) := hx.2.trans hr_cut.le
      have hxa_cut : x / a ≤ Real.exp (-2) :=
        (div_le_iff₀ ha0).mpr (hx.2.trans_eq (mul_comm a (Real.exp (-2))))
      have hlogx : 0 < -Real.log x :=
        neg_pos.mpr (Real.log_neg hx0 (hx_cut.trans_lt erratum_cut_lt_one))
      have hlogxa : 0 < -Real.log (x / a) :=
        neg_pos.mpr (Real.log_neg hxa0 (hxa_cut.trans_lt erratum_cut_lt_one))
      have hlog_cmp : -Real.log (x / a) ≤ -Real.log x :=
        neg_le_neg
          (Real.log_le_log hx0 ((le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hx0.le ha1.le)))
      have hq_lb : (a ^ (-α) - 1) * x ^ α / (-Real.log x) ≤
          erratumTemperingFn α x - erratumTemperingFn α (x / a) := by
        rw [erratumTemperingFn, ite_eq_right (not_le.mpr hx0), ite_eq_left hx_cut,
          erratumTemperingFn, ite_eq_right (not_le.mpr hxa0), ite_eq_left hxa_cut]
        have h1 : (x / a) ^ α / (-Real.log x) ≤ (x / a) ^ α / (-Real.log (x / a)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hxa0.le α) hlogxa hlog_cmp
        have hdiv_pow : (x / a) ^ α = a ^ (-α) * x ^ α := by
          rw [Real.div_rpow hx0.le ha0.le, div_eq_mul_inv, Real.rpow_neg ha0.le]; ring
        linarith [show (a ^ (-α) - 1) * x ^ α / (-Real.log x) =
          (x / a) ^ α / (-Real.log x) - x ^ α / (-Real.log x) by rw [hdiv_pow]; ring]
      rw [tsSubRemDensity₂_of_pos _ _ _ _ hx0]
      have ha_pow : a ^ α * (a ^ (-α) - 1) = 1 - a ^ α := by
        rw [mul_sub, ← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero, mul_one]
      have hx_pow : x ^ (1 + α) = x * x ^ α := by
        rw [add_comm 1 α, Real.rpow_add_one hx0.ne', mul_comm]
      calc c * (1 - a ^ α) * (1 / (x * (-Real.log x)))
          = c * a ^ α * ((a ^ (-α) - 1) * x ^ α / (-Real.log x)) / x ^ (1 + α) := by
              rw [hx_pow]
              field_simp [hx0.ne', (Real.rpow_pos_of_pos hx0 α).ne', hlogx.ne']
              rw [← ha_pow]
        _ ≤ c * a ^ α * (erratumTemperingFn α x - erratumTemperingFn α (x / a)) /
              x ^ (1 + α) := by gcongr
    have hint_lb : IntegrableOn (fun x : ℝ ↦ c * (1 - a ^ α) * (1 / (x * (-Real.log x))))
        (Ioc L r) := by
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hLr.le).mp hinv_ii).const_mul _
    calc c * (1 - a ^ α) * ((n : ℝ) - Real.log (-Real.log r))
        = c * (1 - a ^ α) * ∫ x in L..r, 1 / (x * (-Real.log x)) := by rw [hftc]
      _ = ∫ x in Ioc L r, c * (1 - a ^ α) * (1 / (x * (-Real.log x))) := by
            rw [← intervalIntegral.integral_of_le hLr.le, intervalIntegral.integral_const_mul]
      _ ≤ ∫ x in Ioc L r, tsSubRemDensity₂ c α a (erratumTemperingFn α) x :=
            setIntegral_mono_on hint_lb hint_ioc measurableSet_Ioc hpw
      _ ≤ M := setIntegral_mono_set hint
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
              tsSubRemDensity₂_nonneg hc.le ha0 ha1.le
                (isOneSidedTemperingFunction_erratumTemperingFn hα0) x)
            ((Ioc_subset_Ioc_left hL0.le).trans Ioc_subset_Ioi_self).eventuallySubset
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (c * (1 - a ^ α)) + Real.log (-Real.log r) + N₀)
  have hN_ge : N₀ ≤ N := by
    have : (N₀ : ℝ) ≤ (N : ℝ) := by
      have hm_nn : 0 ≤ M :=
        setIntegral_nonneg measurableSet_Ioi fun x _ ↦
          tsSubRemDensity₂_nonneg hc.le ha0 ha1.le
            (isOneSidedTemperingFunction_erratumTemperingFn hα0) x
      have hlog_ge : 0 ≤ Real.log (-Real.log r) := by
        have h1 : 1 ≤ -Real.log r := by
          have := Real.log_le_log hr0 hr_cut.le
          rw [Real.log_exp] at this; linarith
        exact Real.log_nonneg h1
      linarith [div_nonneg hm_nn hK.le]
    exact Nat.cast_le.mp this
  have h1 := hbound N hN_ge
  have h2 : M < c * (1 - a ^ α) * ((N : ℝ) - Real.log (-Real.log r)) := by
    have hlt : M / (c * (1 - a ^ α)) < (N : ℝ) - Real.log (-Real.log r) := by
      have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
      linarith
    exact (div_lt_iff₀' hK).mp hlt
  linarith

end PropSubHomErratum

end Papers.arxiv_2011_09147

end
