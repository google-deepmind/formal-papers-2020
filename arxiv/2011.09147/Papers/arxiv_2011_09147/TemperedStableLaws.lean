module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicola Cufaro Petroni and Piergiacomo Sabino, "Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes", arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2011_09147.ClassicalTemperedStable
public import Papers.arxiv_2011_09147.OUPreliminaries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bilateral Tempered Stable Laws, Sato $a$-Remainders, and Finite-Variation Decompositions
(`arXiv:2011.09147v1`, Sections 2 & 3)

Formalization of the bilateral finite-variation tempered stable family (`eq:ts:levy`) and the
self-decomposable $a$-remainder triplet results (`prop:sdpp`, `eq:laplace:sub++`, `eq:levy:law++`,
`eq:levy:measures:ou++_Z`, `fvdef`, `subdef`) of Nicola Cufaro Petroni and Piergiacomo Sabino,
*Tempered stable distributions and finite variation Ornstein-Uhlenbeck processes*
(`arXiv:2011.09147v1`):

1. **Bilateral finite-variation TS laws** (`eq:ts:levy`): two-sided tempering functions,
   `tsLevyDensity`, `tsSatoK`, `tsLevyMeasure`, finite variation and self-decomposability of
   `tsLaw`, and decomposition of bilateral CTS laws as the difference of two independent one-sided
   CTS subordinators (`tsLaw_bilateralCts_eq_conv`).
2. **Sato's $a$-remainder Lévy triplet** (`prop:sdpp`, `eq:laplace:sub++`, `eq:levy:law++`):
   threshold-rescaling identity `realUnitBallCharExp_eq_threshold_inv` for unit-ball truncation at
   $|x| \le 1/a$, and the general and finite-variation $a$-remainder triplet theorems.
3. **OU transition density links and FV decomposition** (`eq:levy:measures:ou++_Z`, `fvdef`,
   `subdef`): explicit integral and Sato-remainder formulas for `ouTransitionLevyDensity`, density
   criteria for finite variation and subordinators, and decomposition of any finite-variation
   pure-jump law into the difference of two independent subordinators.

## Main declarations

* `Papers.arxiv_2011_09147.IsBilateralTemperingFunction`,
  `Papers.arxiv_2011_09147.tsLevyDensity`, `Papers.arxiv_2011_09147.tsSatoK`,
  `Papers.arxiv_2011_09147.tsLevyMeasure`, `Papers.arxiv_2011_09147.tsLaw`,
  `Papers.arxiv_2011_09147.isFiniteVariationLevyMeasure_tsLevyMeasure`,
  `Papers.arxiv_2011_09147.isSelfDecomposable_tsLaw`,
  `Papers.arxiv_2011_09147.bilateralCtsTemperingFn`,
  `Papers.arxiv_2011_09147.tsLaw_bilateralCts_eq_conv`.
* `Papers.arxiv_2011_09147.realUnitBallCharExp_eq_threshold_inv`,
  `Papers.arxiv_2011_09147.prop_sdpp`,
  `Papers.arxiv_2011_09147.prop_sdpp_finiteVariation`,
  `Papers.arxiv_2011_09147.ouStationarySatoK`,
  `Papers.arxiv_2011_09147.ouTransitionLevyDensity_eq_sato_aRemainder`,
  `Papers.arxiv_2011_09147.ouTransitionLevyDensity_eq_integral_cases`.
* `Papers.arxiv_2011_09147.isFiniteVariationLevyMeasure_withDensity_iff`,
  `Papers.arxiv_2011_09147.isSubordinatorLevyMeasure_withDensity_iff`,
  `Papers.arxiv_2011_09147.pureJumpLevyMeasure_eq_conv_subordinators`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 2 (`\label{eq:ts:levy}`)
  and Section 3 (`\label{prop:sdpp}`, `\label{eq:levy:law++}`, `\label{eq:laplace:sub++}`,
  `\label{eq:levy:measures:ou++_Z}`, `\label{fvdef}`, `\label{subdef}`).

## Formalization notes

None in the statements formalized here. (Equation `fvdef` prints $\int_{|x|\le 1} x\,\nu(x)\,dx <
+\infty$ rather than $\int_{|x|\le 1} |x|\,\nu(x)\,dx < +\infty$ for bilateral densities; Lebesgue
integrability of $x\,\nu(x)$ on $[-1, 1]$ coincides with that of $|x|\,\nu(x)$ when $\nu \ge 0$,
which is formalized in `isFiniteVariationLevyMeasure_withDensity_iff`.)
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section BilateralTemperedStable

/-- Bilateral tempering function $q : \mathbb{R} \to \mathbb{R}$ (`eq:ts:levy`): measurable,
nonnegative, $q(0) = 1$, increasing on $(-\infty, 0]$ with $q(-\infty) = 0$, and decreasing on
$[0, \infty)$ with $q(+\infty) = 0$. -/
def IsBilateralTemperingFunction (q : ℝ → ℝ) : Prop :=
  Measurable q ∧ (∀ x, 0 ≤ q x) ∧ q 0 = 1 ∧ MonotoneOn q (Iic 0) ∧ AntitoneOn q (Ici 0) ∧
    Tendsto q atBot (𝓝 0) ∧ Tendsto q atTop (𝓝 0)

/-- Definitional unfolding of `IsBilateralTemperingFunction`. -/
theorem isBilateralTemperingFunction_def (q : ℝ → ℝ) :
    IsBilateralTemperingFunction q ↔
      Measurable q ∧ (∀ x, 0 ≤ q x) ∧ q 0 = 1 ∧ MonotoneOn q (Iic 0) ∧ AntitoneOn q (Ici 0) ∧
        Tendsto q atBot (𝓝 0) ∧ Tendsto q atTop (𝓝 0) := Iff.rfl

/-- Every bilateral tempering function satisfies $q(x) \le 1$ on $\mathbb{R}$. -/
theorem IsBilateralTemperingFunction.le_one {q : ℝ → ℝ} (hq : IsBilateralTemperingFunction q)
    (x : ℝ) : q x ≤ 1 := by
  rcases le_total x 0 with hx | hx
  · have := hq.2.2.2.1 hx (Set.mem_Iic.mpr le_rfl) hx
    rwa [hq.2.2.1] at this
  · have := hq.2.2.2.2.1 (Set.mem_Ici.mpr le_rfl) hx hx
    rwa [hq.2.2.1] at this

/-- Bilateral tempered stable Lévy density $\nu(x) = c\,q(x)/|x|^{1+\alpha}$ (`eq:ts:levy`). -/
def tsLevyDensity (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≠ 0 then c * q x / |x| ^ (1 + α) else 0

/-- Definitional unfolding of `tsLevyDensity`. -/
theorem tsLevyDensity_def (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    tsLevyDensity c α q x = if x ≠ 0 then c * q x / |x| ^ (1 + α) else 0 := rfl

@[simp, grind =]
theorem tsLevyDensity_zero (c α : ℝ) (q : ℝ → ℝ) : tsLevyDensity c α q 0 = 0 := by
  simp [tsLevyDensity_def]

@[simp, grind =]
theorem tsLevyDensity_of_ne_zero (c α : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    tsLevyDensity c α q x = c * q x / |x| ^ (1 + α) := ite_eq_left hx

theorem tsLevyDensity_nonneg {c α : ℝ} (hc : 0 ≤ c) {q : ℝ → ℝ} (hq : ∀ x, 0 ≤ q x) (x : ℝ) :
    0 ≤ tsLevyDensity c α q x := by
  rw [tsLevyDensity_def]; split_ifs
  · exact div_nonneg (mul_nonneg hc (hq x)) (Real.rpow_nonneg (abs_nonneg x) _)
  · exact le_rfl

/-- Sato $k$-function associated with a bilateral tempered stable Lévy density:
$k(x) = c\,q(x)/|x|^\alpha$ for $x \ne 0$, and $0$ at $0$. -/
def tsSatoK (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≠ 0 then c * q x / |x| ^ α else 0

/-- Definitional unfolding of `tsSatoK`. -/
theorem tsSatoK_def (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    tsSatoK c α q x = if x ≠ 0 then c * q x / |x| ^ α else 0 := rfl

@[simp, grind =]
theorem tsSatoK_zero (c α : ℝ) (q : ℝ → ℝ) : tsSatoK c α q 0 = 0 := by
  simp [tsSatoK_def]

@[simp, grind =]
theorem tsSatoK_of_ne_zero (c α : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    tsSatoK c α q x = c * q x / |x| ^ α := ite_eq_left hx

/-- Bilateral tempered stable Lévy measure on $\mathbb{R}$ (`eq:ts:levy`). -/
def tsLevyMeasure (c α : ℝ) (q : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (tsLevyDensity c α q x)

/-- Definitional unfolding of `tsLevyMeasure`. -/
theorem tsLevyMeasure_def (c α : ℝ) (q : ℝ → ℝ) :
    tsLevyMeasure c α q = volume.withDensity fun x ↦ ENNReal.ofReal (tsLevyDensity c α q x) := rfl

/-- Pointwise Sato density identity `satoLevyDensity (tsSatoK c α q) = tsLevyDensity c α q`. -/
theorem satoLevyDensity_tsSatoK (c α : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    satoLevyDensity (tsSatoK c α q) x = tsLevyDensity c α q x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < |x| := abs_pos.mpr hx
    rw [satoLevyDensity_def, tsSatoK_of_ne_zero _ _ _ hx, tsLevyDensity_of_ne_zero _ _ _ hx,
      div_div, ← Real.rpow_add_one hpos.ne', add_comm α 1]

/-- Measure identity `satoLevyMeasure (tsSatoK c α q) = tsLevyMeasure c α q`. -/
theorem satoLevyMeasure_tsSatoK (c α : ℝ) (q : ℝ → ℝ) :
    satoLevyMeasure (tsSatoK c α q) = tsLevyMeasure c α q := by
  rw [satoLevyMeasure_def, tsLevyMeasure_def]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ by simp [satoLevyDensity_tsSatoK])

private lemma measurable_tsSatoK {c α : ℝ} {q : ℝ → ℝ} (hq : Measurable q) :
    Measurable (tsSatoK c α q) := by
  rw [show tsSatoK c α q = fun x ↦ if x ≠ 0 then c * q x / |x| ^ α else 0 from
    funext (tsSatoK_def c α q)]
  exact Measurable.ite (measurableSet_singleton 0).compl
    ((measurable_const.mul hq).div (by fun_prop)) measurable_const

private lemma isSubordinator_pos_slice {c α : ℝ} {q : ℝ → ℝ} (hc : 0 ≤ c) (hα1 : α < 1)
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_le : ∀ x ≥ 0, q x ≤ 1)
    (htail : 0 < α ∨ IntegrableOn (fun x : ℝ ↦ q x / x ^ (1 + α)) (Ici 1)) :
    IsSubordinatorLevyMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then c * q x / x ^ (1 + α) else 0)) := by
  let g : ℝ → ℝ := fun x ↦ if 0 < x then c * q x / x ^ (1 + α) else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi ((measurable_const.mul hq_meas).div (by fun_prop))
      measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp [g]; split_ifs with hx
    · exact div_nonneg (mul_nonneg hc (hq_nn x)) (Real.rpow_nonneg hx.le _)
    · exact le_rfl
  have hg_zero : ∀ x ≤ 0, g x = 0 := fun x hx ↦ ite_eq_right (not_lt.mpr hx)
  have hsmall : IntegrableOn (fun x : ℝ ↦ x * g x) (Ioo 0 1) := by
    have hpow : IntegrableOn (fun x : ℝ ↦ c * x ^ (-α)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul c
    refine hpow.mono' (measurable_id.mul hg_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [show g x = c * q x / x ^ (1 + α) from ite_eq_left hx.1]
    have hpos_val : 0 ≤ x * (c * q x / x ^ (1 + α)) :=
      mul_nonneg hx.1.le (div_nonneg (mul_nonneg hc (hq_nn x)) (Real.rpow_nonneg hx.1.le _))
    rw [Real.norm_of_nonneg hpos_val]
    have hpow_eq : x / x ^ (1 + α) = x ^ (-α) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx.1.le, mul_comm, ← Real.rpow_add_one hx.1.ne']
      congr 1; ring
    calc x * (c * q x / x ^ (1 + α)) = (c * x ^ (-α)) * q x := by
          rw [← hpow_eq]; ring
      _ ≤ (c * x ^ (-α)) * 1 :=
          mul_le_mul_of_nonneg_left (hq_le x hx.1.le) (mul_nonneg hc (Real.rpow_nonneg hx.1.le _))
      _ = c * x ^ (-α) := mul_one _
  have hlarge : IntegrableOn g (Ici 1) := by
    rcases htail with hα0 | hint
    · have hpow : IntegrableOn (fun x : ℝ ↦ c * x ^ (-(1 + α))) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          ((integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith))).const_mul c
      refine hpow.mono' hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [show g x = c * q x / x ^ (1 + α) from ite_eq_left hx0,
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hc (hq_nn x)) (Real.rpow_nonneg hx0.le _)),
        div_eq_mul_inv, ← Real.rpow_neg hx0.le]
      calc c * q x * x ^ (-(1 + α)) ≤ c * 1 * x ^ (-(1 + α)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq_le x hx0.le) hc)
              (Real.rpow_nonneg hx0.le _)
        _ = c * x ^ (-(1 + α)) := by ring
    · refine IntegrableOn.congr_fun (hint.const_mul c) (fun x hx ↦ ?_) measurableSet_Ici
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [show g x = c * q x / x ^ (1 + α) from ite_eq_left hx0]; ring
  exact isSubordinatorLevyMeasure_withDensity hg_meas hg_nn hg_zero hsmall hlarge

private lemma map_neg_withDensity_ofReal {f : ℝ → ℝ} (hf : Measurable f) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map Neg.neg =
      volume.withDensity fun x ↦ ENNReal.ofReal (f (-x)) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (f (-x)) :=
    (hf.comp measurable_neg).ennreal_ofReal
  have heq : ∫⁻ x in Neg.neg ⁻¹' s, ENNReal.ofReal (f x) =
      ∫⁻ x in Neg.neg ⁻¹' s, ENNReal.ofReal (f (-(-x))) :=
    setLIntegral_congr_fun (measurable_neg hs) fun x _ ↦ by simp
  rw [heq, ← setLIntegral_map hs hm measurable_neg, Measure.map_neg_eq_self]

/-- For $c \ge 0$, $\alpha < 1$, and a bilateral tempering function $q$ satisfying tail
integrability (automatic when $0 < \alpha$), `tsLevyMeasure c α q` is a finite-variation Lévy
measure. -/
theorem isFiniteVariationLevyMeasure_tsLevyMeasure {c α : ℝ} {q : ℝ → ℝ} (hc : 0 ≤ c)
    (hα1 : α < 1) (hq : IsBilateralTemperingFunction q)
    (htail : 0 < α ∨ (IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Ici 1) ∧
      IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Iic (-1)))) :
    IsFiniteVariationLevyMeasure (tsLevyMeasure c α q) := by
  have htail_pos : 0 < α ∨ IntegrableOn (fun x : ℝ ↦ q x / x ^ (1 + α)) (Ici 1) := by
    rcases htail with h | ⟨hpos, _⟩
    · exact Or.inl h
    · refine Or.inr (hpos.congr_fun (fun x (hx : 1 ≤ x) ↦ ?_) measurableSet_Ici)
      dsimp only; rw [abs_of_pos (zero_lt_one.trans_le hx)]
  have htail_neg : 0 < α ∨ IntegrableOn (fun x : ℝ ↦ q (-x) / x ^ (1 + α)) (Ici 1) := by
    rcases htail with h | ⟨_, hneg⟩
    · exact Or.inl h
    · refine Or.inr ?_
      have hmap : IntegrableOn (fun x : ℝ ↦ q (-x) / |-x| ^ (1 + α)) (Ici 1) := by
        rw [IntegrableOn, ← Measure.map_neg_eq_self (volume : Measure ℝ),
          Measure.restrict_map measurable_neg measurableSet_Ici]
        have hpre : Neg.neg ⁻¹' Ici (1 : ℝ) = Iic (-1 : ℝ) := by
          ext x; change (1 : ℝ) ≤ -x ↔ x ≤ -1; constructor <;> intro h <;> linarith
        rw [hpre]
        have hm : Measurable fun x : ℝ ↦ q (-x) / |-x| ^ (1 + α) :=
          (hq.1.comp measurable_neg).div (by fun_prop)
        have hneg' : Integrable ((fun x : ℝ ↦ q (-x) / |-x| ^ (1 + α)) ∘ Neg.neg)
            (volume.restrict (Iic (-1))) :=
          hneg.congr_fun (fun x _ ↦ by dsimp [Function.comp_def]; rw [neg_neg])
            measurableSet_Iic
        exact (integrable_map_measure hm.aestronglyMeasurable
          measurable_neg.aemeasurable).mpr hneg'
      exact hmap.congr_fun (fun x (hx : 1 ≤ x) ↦ by
        dsimp only; rw [abs_neg, abs_of_pos (zero_lt_one.trans_le hx)]) measurableSet_Ici
  let νPos := volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then c * q x / x ^ (1 + α) else 0)
  let νNeg := volume.withDensity fun x ↦
    ENNReal.ofReal (if 0 < x then c * q (-x) / x ^ (1 + α) else 0)
  have hPos := isSubordinator_pos_slice hc hα1 hq.1 hq.2.1 (fun x _ ↦ hq.le_one x) htail_pos
  have hNeg := isSubordinator_pos_slice hc hα1 (hq.1.comp measurable_neg) (fun x ↦ hq.2.1 (-x))
    (fun x _ ↦ hq.le_one (-x)) htail_neg
  have hPos_fv := (isSubordinatorLevyMeasure_iff_finiteVariation.mp hPos).2
  have hNeg_fv := (isSubordinatorLevyMeasure_iff_finiteVariation.mp hNeg).2
  have hcomb : tsLevyMeasure c α q = νPos + νNeg.map Neg.neg := by
    have hmeasPos : Measurable fun x : ℝ ↦
        ENNReal.ofReal (if 0 < x then c * q x / x ^ (1 + α) else 0) :=
      (Measurable.ite measurableSet_Ioi ((measurable_const.mul hq.1).div (by fun_prop))
        measurable_const).ennreal_ofReal
    have hmeasNeg : Measurable fun x : ℝ ↦ if 0 < x then c * q (-x) / x ^ (1 + α) else 0 :=
      Measurable.ite measurableSet_Ioi
        ((measurable_const.mul (hq.1.comp measurable_neg)).div (by fun_prop)) measurable_const
    rw [map_neg_withDensity_ofReal hmeasNeg, ← withDensity_add_left hmeasPos, tsLevyMeasure_def]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    have hnn1 (y : ℝ) : 0 ≤ (if 0 < y then c * q y / y ^ (1 + α) else 0) := by
      split_ifs with hy
      · exact div_nonneg (mul_nonneg hc (hq.2.1 y)) (Real.rpow_nonneg hy.le _)
      · exact le_rfl
    have hnn2 (y : ℝ) : 0 ≤ (if 0 < -y then c * q (- -y) / (-y) ^ (1 + α) else 0) := by
      split_ifs with hy
      · exact div_nonneg (mul_nonneg hc (hq.2.1 _)) (Real.rpow_nonneg hy.le _)
      · exact le_rfl
    rw [← ENNReal.ofReal_add (hnn1 x) (hnn2 x)]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [ite_eq_right (not_lt.mpr hx.le), ite_eq_left (neg_pos.mpr hx), neg_neg, zero_add,
        tsLevyDensity_of_ne_zero _ _ _ hx.ne, abs_of_neg hx]
    · simp [tsLevyDensity_zero]
    · rw [ite_eq_left hx, ite_eq_right (not_lt.mpr (neg_nonpos.mpr hx.le)), add_zero,
        tsLevyDensity_of_ne_zero _ _ _ hx.ne', abs_of_pos hx]
  rw [hcomb]
  exact isFiniteVariationLevyMeasure_add hPos_fv (isFiniteVariationLevyMeasure_map_neg hNeg_fv)

/-- Canonical bilateral finite-variation tempered stable law (`eq:ts:levy`). -/
def tsLaw (c α : ℝ) (q : ℝ → ℝ) : Measure ℝ :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : 0 ≤ c ∧ α < 1 ∧ IsBilateralTemperingFunction q ∧
        (0 < α ∨ (IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Ici 1) ∧
          IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Iic (-1)))) ↦
      pureJumpLevyMeasure 0 (tsLevyMeasure c α q)
        (isFiniteVariationLevyMeasure_tsLevyMeasure h.1 h.2.1 h.2.2.1 h.2.2.2))
    (fun _ ↦ Measure.dirac 0)

instance instIsProbabilityMeasureTsLaw (c α : ℝ) (q : ℝ → ℝ) :
    IsProbabilityMeasure (tsLaw c α q) := by
  classical
  by_cases h : 0 ≤ c ∧ α < 1 ∧ IsBilateralTemperingFunction q ∧
      (0 < α ∨ (IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Ici 1) ∧
        IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Iic (-1))))
  · rw [tsLaw, dite_eq_left h]; infer_instance
  · rw [tsLaw, dite_eq_right h]; infer_instance

/-- Unfolding `tsLaw` as `pureJumpLevyMeasure 0 (tsLevyMeasure c α q) _` in the valid parameter
domain. -/
theorem tsLaw_eq_pureJumpLevyMeasure {c α : ℝ} {q : ℝ → ℝ} (hc : 0 ≤ c) (hα1 : α < 1)
    (hq : IsBilateralTemperingFunction q)
    (htail : 0 < α ∨ (IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Ici 1) ∧
      IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Iic (-1)))) :
    tsLaw c α q = pureJumpLevyMeasure 0 (tsLevyMeasure c α q)
      (isFiniteVariationLevyMeasure_tsLevyMeasure hc hα1 hq htail) := by
  rw [tsLaw, dite_eq_left ⟨hc, hα1, hq, htail⟩]

/-- Every finite-variation bilateral tempered stable distribution (`eq:ts:levy`) is
self-decomposable. -/
theorem isSelfDecomposable_tsLaw {c α : ℝ} {q : ℝ → ℝ} (hc : 0 ≤ c) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq : IsBilateralTemperingFunction q)
    (htail : 0 < α ∨ (IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Ici 1) ∧
      IntegrableOn (fun x : ℝ ↦ q x / |x| ^ (1 + α)) (Iic (-1)))) :
    IsSelfDecomposable (tsLaw c α q) := by
  rw [tsLaw_eq_pureJumpLevyMeasure hc hα1 hq htail]
  have hsato : IsSatoKFunction (tsSatoK c α q) := by
    refine ⟨measurable_tsSatoK hq.1, fun x ↦ by
        rw [tsSatoK_def]; split_ifs
        · exact div_nonneg (mul_nonneg hc (hq.2.1 x)) (Real.rpow_nonneg (abs_nonneg x) _)
        · exact le_rfl,
      tsSatoK_zero c α q, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
    · rw [tsSatoK_of_ne_zero _ _ _ (ne_of_lt hx), tsSatoK_of_ne_zero _ _ _ (ne_of_lt hy),
        abs_of_neg hx, abs_of_neg hy]
      exact div_le_div₀ (mul_nonneg hc (hq.2.1 y))
        (mul_le_mul_of_nonneg_left (hq.2.2.2.1 (le_of_lt hx) (le_of_lt hy) hxy) hc)
        (Real.rpow_pos_of_pos (neg_pos.mpr hy) α)
        (Real.rpow_le_rpow (neg_nonneg.mpr (le_of_lt hy)) (neg_le_neg hxy) hα0)
    · rw [tsSatoK_of_ne_zero _ _ _ (ne_of_gt hx), tsSatoK_of_ne_zero _ _ _ (ne_of_gt hy),
        abs_of_pos hx, abs_of_pos hy]
      exact div_le_div₀ (mul_nonneg hc (hq.2.1 x))
        (mul_le_mul_of_nonneg_left (hq.2.2.2.2.1 (le_of_lt hx) (le_of_lt hy) hxy) hc)
        (Real.rpow_pos_of_pos hx α) (Real.rpow_le_rpow (le_of_lt hx) hxy hα0)
    · rw [satoLevyMeasure_tsSatoK]
      exact (isFiniteVariationLevyMeasure_tsLevyMeasure hc hα1 hq htail).1
  have heq : pureJumpLevyMeasure 0 (tsLevyMeasure c α q)
      (isFiniteVariationLevyMeasure_tsLevyMeasure hc hα1 hq htail) =
      pureJumpLevyMeasure 0 (satoLevyMeasure (tsSatoK c α q))
        (satoLevyMeasure_tsSatoK c α q ▸
          isFiniteVariationLevyMeasure_tsLevyMeasure hc hα1 hq htail) := by
    simp only [pureJumpLevyMeasure_def, satoLevyMeasure_tsSatoK]
  rw [heq]
  exact isSelfDecomposable_pureJumpLevyMeasure_sato hsato _

/-- Bilateral CTS tempering function (`eq:ts:levy`): $q(x) = e^{-\beta_1 x}$ for $x \ge 0$ and
$q(x) = e^{\beta_2 x}$ for $x < 0$. -/
def bilateralCtsTemperingFn (β₁ β₂ x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-(β₁ * x)) else Real.exp (β₂ * x)

/-- Definitional unfolding of `bilateralCtsTemperingFn`. -/
theorem bilateralCtsTemperingFn_def (β₁ β₂ x : ℝ) :
    bilateralCtsTemperingFn β₁ β₂ x =
      if 0 ≤ x then Real.exp (-(β₁ * x)) else Real.exp (β₂ * x) := rfl

/-- For $\beta_1, \beta_2 > 0$, `bilateralCtsTemperingFn β₁ β₂` is a bilateral tempering
function. -/
theorem isBilateralTemperingFunction_bilateralCts {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    IsBilateralTemperingFunction (bilateralCtsTemperingFn β₁ β₂) := by
  refine ⟨Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop),
    fun x ↦ by rw [bilateralCtsTemperingFn_def]; split_ifs <;> exact (Real.exp_pos _).le,
    by simp [bilateralCtsTemperingFn_def], fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le (hy : y ≤ 0) with rfl | hy0
    · rcases eq_or_lt_of_le (hx : x ≤ 0) with rfl | hx0
      · exact le_rfl
      · rw [bilateralCtsTemperingFn_def, ite_eq_right (not_le.mpr hx0),
          bilateralCtsTemperingFn_def, ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ₂.le hx0.le)
    · rw [bilateralCtsTemperingFn_def, ite_eq_right (not_le.mpr (lt_of_le_of_lt hxy hy0)),
        bilateralCtsTemperingFn_def, ite_eq_right (not_le.mpr hy0)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hβ₂.le)
  · rw [bilateralCtsTemperingFn_def, bilateralCtsTemperingFn_def, ite_eq_left (mem_Ici.mp hx),
      ite_eq_left (mem_Ici.mp hy)]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy hβ₁.le))
  · have hev : bilateralCtsTemperingFn β₁ β₂ =ᶠ[atBot] fun x ↦ Real.exp (β₂ * x) := by
      filter_upwards [eventually_lt_atBot 0] with x hx
      rw [bilateralCtsTemperingFn_def, ite_eq_right (not_le.mpr hx)]
    refine (Real.tendsto_exp_atBot.comp ?_).congr' hev.symm
    simpa [mul_comm] using tendsto_id.atBot_mul_const hβ₂
  · have hev : bilateralCtsTemperingFn β₁ β₂ =ᶠ[atTop] fun x ↦ Real.exp (-(β₁ * x)) := by
      filter_upwards [eventually_ge_atTop 0] with x hx
      rw [bilateralCtsTemperingFn_def, ite_eq_left hx]
    refine (Real.tendsto_exp_atBot.comp ?_).congr' hev.symm
    simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ₁)

/-- A bilateral CTS distribution decomposes as the convolution $X_+ - X_-$ of two independent
one-sided CTS subordinators (`eq:ts:levy`). -/
theorem tsLaw_bilateralCts_eq_conv {c α β₁ β₂ : ℝ} (hc : 0 ≤ c) (hα1 : α < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    tsLaw c α (bilateralCtsTemperingFn β₁ β₂) =
      ctsLaw α β₁ c ∗ (ctsLaw α β₂ c).map Neg.neg := by
  have hq := isBilateralTemperingFunction_bilateralCts hβ₁ hβ₂
  have htail : 0 < α ∨ (IntegrableOn (fun x : ℝ ↦
      bilateralCtsTemperingFn β₁ β₂ x / |x| ^ (1 + α)) (Ici 1) ∧
      IntegrableOn (fun x : ℝ ↦ bilateralCtsTemperingFn β₁ β₂ x / |x| ^ (1 + α)) (Iic (-1))) := by
    refine Or.inr ⟨?_, ?_⟩
    · have hc1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(β₁ * x)) / x ^ (1 + α)) (Ici 1) := by
        have h := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := -α) hβ₁ zero_lt_one
        rw [← integrableOn_Ici_iff_integrableOn_Ioi] at h
        refine h.congr_fun (fun x (hx : 1 ≤ x) ↦ ?_) measurableSet_Ici
        have hx0 : 0 < x := zero_lt_one.trans_le hx
        dsimp only
        rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le, show -(1 + α) = -α - 1 by ring, mul_comm]
      refine hc1.congr_fun (fun x (hx : 1 ≤ x) ↦ ?_) measurableSet_Ici
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      dsimp only
      rw [bilateralCtsTemperingFn_def, ite_eq_left hx0.le, abs_of_pos hx0]
    · have hc2_pos : IntegrableOn (fun y : ℝ ↦ Real.exp (-(β₂ * y)) / y ^ (1 + α)) (Ici 1) := by
        have h := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := -α) hβ₂ zero_lt_one
        rw [← integrableOn_Ici_iff_integrableOn_Ioi] at h
        refine h.congr_fun (fun y (hy : 1 ≤ y) ↦ ?_) measurableSet_Ici
        have hy0 : 0 < y := zero_lt_one.trans_le hy
        dsimp only
        rw [div_eq_mul_inv, ← Real.rpow_neg hy0.le, show -(1 + α) = -α - 1 by ring, mul_comm]
      have hmap : IntegrableOn (fun x : ℝ ↦ Real.exp (-(β₂ * (-x))) / (-x) ^ (1 + α))
          (Iic (-1)) := by
        rw [IntegrableOn, ← Measure.map_neg_eq_self (volume : Measure ℝ),
          Measure.restrict_map measurable_neg measurableSet_Iic]
        have hpre : Neg.neg ⁻¹' Iic (-1 : ℝ) = Ici (1 : ℝ) := by
          ext y; change -y ≤ -1 ↔ 1 ≤ y; constructor <;> intro h <;> linarith
        rw [hpre]
        have hm : Measurable fun x : ℝ ↦ Real.exp (-(β₂ * -x)) / (-x) ^ (1 + α) :=
          ((Real.continuous_exp.measurable.comp (by fun_prop))).div (by fun_prop)
        have hc2' : Integrable ((fun x : ℝ ↦ Real.exp (-(β₂ * -x)) / (-x) ^ (1 + α)) ∘ Neg.neg)
            (volume.restrict (Ici 1)) :=
          hc2_pos.congr_fun (fun x _ ↦ by dsimp [Function.comp_def]; rw [neg_neg])
            measurableSet_Ici
        exact (integrable_map_measure hm.aestronglyMeasurable
          measurable_neg.aemeasurable).mpr hc2'
      refine hmap.congr_fun (fun x (hx : x ≤ -1) ↦ ?_) measurableSet_Iic
      have hxn : x < 0 := lt_of_le_of_lt hx (by norm_num)
      dsimp only
      rw [bilateralCtsTemperingFn_def, ite_eq_right (not_le.mpr hxn), abs_of_neg hxn, mul_neg,
        neg_neg]
  have hfv1 := isFiniteVariationLevyMeasure_ctsLevyMeasure hα1 hβ₁ hc
  have hfv2 := isFiniteVariationLevyMeasure_ctsLevyMeasure hα1 hβ₂ hc
  rw [tsLaw_eq_pureJumpLevyMeasure hc hα1 hq htail,
    ctsLaw_eq_pureJumpLevyMeasure hα1 hβ₁ hc, ctsLaw_eq_pureJumpLevyMeasure hα1 hβ₂ hc]
  have hsplit : tsLevyMeasure c α (bilateralCtsTemperingFn β₁ β₂) =
      ctsLevyMeasure α β₁ c + (ctsLevyMeasure α β₂ c).map Neg.neg := by
    rw [ctsLevyMeasure_def, ctsLevyMeasure_def,
      map_neg_withDensity_ofReal (measurable_ctsLevyDensity α β₂ c),
      ← withDensity_add_left (measurable_ctsLevyDensity α β₁ c).ennreal_ofReal, tsLevyMeasure_def]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (ctsLevyDensity_nonneg α β₁ hc x)
      (ctsLevyDensity_nonneg α β₂ hc (-x))]
    congr 1
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [tsLevyDensity_of_ne_zero _ _ _ hx.ne, bilateralCtsTemperingFn_def,
        ite_eq_right (not_le.mpr hx), abs_of_neg hx,
        ctsLevyDensity_of_nonpos α β₁ c hx.le, zero_add,
        ctsLevyDensity_of_pos α β₂ c (neg_pos.mpr hx), mul_neg, neg_neg]
    · simp [tsLevyDensity_zero]
    · rw [tsLevyDensity_of_ne_zero _ _ _ hx.ne', bilateralCtsTemperingFn_def,
        ite_eq_left hx.le, abs_of_pos hx, ctsLevyDensity_of_pos α β₁ c hx,
        ctsLevyDensity_of_nonpos α β₂ c (neg_nonpos.mpr hx.le), add_zero]
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hm2 : Measurable (Neg.neg : ℝ → ℝ) := measurable_neg
  have hprob2 : IsProbabilityMeasure ((pureJumpLevyMeasure 0 (ctsLevyMeasure α β₂ c) hfv2).map
      Neg.neg) := (Measure.isProbabilityMeasure_map_iff hm2.aemeasurable).mpr inferInstance
  have hchar_neg : charFun ((pureJumpLevyMeasure 0 (ctsLevyMeasure α β₂ c) hfv2).map Neg.neg) u =
      charFun (pureJumpLevyMeasure 0 (ctsLevyMeasure α β₂ c) hfv2) (-u) := by
    rw [show (Neg.neg : ℝ → ℝ) = ((-1 : ℝ) * ·) from funext fun x ↦ by ring]
    simpa only [neg_one_mul] using
      (charFun_map_mul (μ := pureJumpLevyMeasure 0 (ctsLevyMeasure α β₂ c) hfv2) (-1) u)
  rw [charFun_conv, hchar_neg, charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure,
    charFun_pureJumpLevyMeasure, pureJumpCharFun_def, pureJumpCharFun_def, pureJumpCharFun_def,
    Complex.ofReal_one, one_mul, one_mul, one_mul, ← Complex.exp_add]
  congr 1
  simp only [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
  have heq_neg : (∫ x, (Complex.exp (Complex.I * (-u : ℝ) * x) - 1) ∂ctsLevyMeasure α β₂ c) =
      ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂((ctsLevyMeasure α β₂ c).map Neg.neg) := by
    rw [integral_map hm2.aemeasurable
      (integrable_cexp_sub_one_of_isFiniteVariation (isFiniteVariationLevyMeasure_map_neg hfv2)
        u).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    push_cast; ring_nf
  rw [heq_neg, ← integral_add_measure (integrable_cexp_sub_one_of_isFiniteVariation hfv1 u)
    (integrable_cexp_sub_one_of_isFiniteVariation (isFiniteVariationLevyMeasure_map_neg hfv2) u),
    ← hsplit]

end BilateralTemperedStable

section SatoARemainderTriplet

/-- Truncation-threshold rescaling identity (`eq:laplace:sub++`): replacing the unit-ball cutoff
$|x| \le 1$ by $|x| \le 1/a$ for $0 < a < 1$ shifts the drift from $\gamma$ to $\gamma'$. -/
theorem realUnitBallCharExp_eq_threshold_inv {k : ℝ → ℝ} (hk : IsSatoKFunction k) (γ σ : ℝ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (u : ℝ) :
    let γ' := γ + ∫ x, Real.sign x * ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
      (if |x| ≤ 1 then (1 : ℝ) else 0)) * k x
    Integrable (fun x : ℝ ↦
        Complex.exp (Complex.I * u * x) - 1 - if |x| ≤ 1 / a then Complex.I * u * x else 0)
        (satoLevyMeasure k) ∧
      realUnitBallCharExp γ σ (satoLevyMeasure k) u =
        Complex.I * γ' * u - ((1 / 2 : ℝ) * σ ^ 2 * u ^ 2 : ℝ) +
          ∫ x, (Complex.exp (Complex.I * u * x) - 1 -
            if |x| ≤ 1 / a then Complex.I * u * x else 0) ∂(satoLevyMeasure k) := by
  intro γ'
  have hfin : IsFiniteMeasure ((satoLevyMeasure k).restrict {x : ℝ | (1 : ℝ) ≤ ‖x‖}) :=
    hk.isLevyMeasure.isFiniteMeasure_restrict_norm_ge zero_lt_one
  have hann : Integrable (fun x : ℝ ↦
      ((if |x| ≤ 1 / a then (1 : ℝ) else 0) - (if |x| ≤ 1 then (1 : ℝ) else 0)) * x)
      (satoLevyMeasure k) := by
    have hmeas : Measurable fun x : ℝ ↦
        ((if |x| ≤ 1 / a then (1 : ℝ) else 0) - (if |x| ≤ 1 then (1 : ℝ) else 0)) * x :=
      ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const measurable_const).sub
        (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
          measurable_const measurable_const)).mul measurable_id
    have hbd : IntegrableOn (fun x : ℝ ↦
        ((if |x| ≤ 1 / a then (1 : ℝ) else 0) - (if |x| ≤ 1 then (1 : ℝ) else 0)) * x)
        {x : ℝ | (1 : ℝ) ≤ ‖x‖} (satoLevyMeasure k) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable (1 / a) ?_
      filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_norm).measurableSet]
        with x _
      rw [Real.norm_eq_abs, abs_mul]
      by_cases h1 : |x| ≤ 1
      · have h1a : |x| ≤ 1 / a := h1.trans (one_le_one_div ha0 ha1.le)
        rw [ite_eq_left h1, ite_eq_left h1a, sub_self, abs_zero, zero_mul]
        exact (div_pos one_pos ha0).le
      · by_cases h1a : |x| ≤ 1 / a
        · rw [ite_eq_right h1, ite_eq_left h1a, sub_zero, abs_one, one_mul]; exact h1a
        · rw [ite_eq_right h1, ite_eq_right h1a, sub_self, abs_zero, zero_mul]
          exact (div_pos one_pos ha0).le
    have hzero : IntegrableOn (fun x : ℝ ↦
        ((if |x| ≤ 1 / a then (1 : ℝ) else 0) - (if |x| ≤ 1 then (1 : ℝ) else 0)) * x)
        {x : ℝ | (1 : ℝ) ≤ ‖x‖}ᶜ (satoLevyMeasure k) := by
      refine integrableOn_zero.congr_fun (fun x hx ↦ ?_)
        (isClosed_le continuous_const continuous_norm).measurableSet.compl
      have hx1 : |x| ≤ 1 := (not_le.mp hx).le
      have h1a : |x| ≤ 1 / a := hx1.trans (one_le_one_div ha0 ha1.le)
      rw [ite_eq_left hx1, ite_eq_left h1a, sub_self, zero_mul]
    rw [← integrableOn_univ, ← Set.union_compl_self {x : ℝ | (1 : ℝ) ≤ ‖x‖}]
    exact hbd.union hzero
  have hsub_eq : (fun x : ℝ ↦ Complex.exp (Complex.I * u * x) - 1 -
      if |x| ≤ 1 / a then Complex.I * u * x else 0) =
      fun x : ℝ ↦ realUnitBallLevyIntegrand u x -
        Complex.I * u * ((((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
          (if |x| ≤ 1 then (1 : ℝ) else 0)) * x : ℝ) : ℂ) := by
    ext x
    rw [realUnitBallLevyIntegrand_def]
    by_cases h1 : |x| ≤ 1
    · have h1a : |x| ≤ 1 / a := h1.trans (one_le_one_div ha0 ha1.le)
      simp only [h1, h1a, ↓reduceIte]; push_cast; ring
    · by_cases h1a : |x| ≤ 1 / a
      · simp only [h1, h1a, ↓reduceIte]; push_cast; ring
      · simp only [h1, h1a, ↓reduceIte]; push_cast; ring
  have hint_sub : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * u * x) - 1 -
      if |x| ≤ 1 / a then Complex.I * u * x else 0) (satoLevyMeasure k) := by
    rw [hsub_eq]
    exact (integrable_realUnitBallLevyIntegrand hk.isLevyMeasure u).sub
      (hann.ofReal.const_mul (Complex.I * u))
  refine ⟨hint_sub, ?_⟩
  have hann_k : (∫ x, ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
      (if |x| ≤ 1 then (1 : ℝ) else 0)) * x ∂(satoLevyMeasure k)) =
      ∫ x, Real.sign x * ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
        (if |x| ≤ 1 then (1 : ℝ) else 0)) * k x := by
    rw [satoLevyMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_satoLevyDensity hk.measurable).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (satoLevyDensity_nonneg hk.nonneg x), smul_eq_mul,
      satoLevyDensity_def]
    have hsign : Real.sign x = x / |x| := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [Real.sign_of_neg hx, abs_of_neg hx, div_neg_eq_neg_div, div_self hx.ne]
      · simp
      · rw [Real.sign_of_pos hx, abs_of_pos hx, div_self hx.ne']
    rw [hsign]; ring
  have h1 := integrable_realUnitBallLevyIntegrand hk.isLevyMeasure u
  have h2 : Integrable (fun x : ℝ ↦ Complex.I * (u : ℂ) *
      Complex.ofReal (((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
        (if |x| ≤ 1 then (1 : ℝ) else 0)) * x)) (satoLevyMeasure k) :=
    hann.ofReal.const_mul (Complex.I * u)
  have hdiff : (∫ x, (realUnitBallLevyIntegrand u x - Complex.I * (u : ℂ) *
        Complex.ofReal (((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
          (if |x| ≤ 1 then (1 : ℝ) else 0)) * x)) ∂(satoLevyMeasure k)) =
      (∫ x, realUnitBallLevyIntegrand u x ∂(satoLevyMeasure k)) -
        Complex.I * (u : ℂ) * Complex.ofReal (∫ x, ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
          (if |x| ≤ 1 then (1 : ℝ) else 0)) * x ∂(satoLevyMeasure k)) := by
    rw [integral_sub h1 h2, integral_const_mul, integral_complex_ofReal]
  have hint_add : (∫ x, realUnitBallLevyIntegrand u x ∂(satoLevyMeasure k)) =
      (∫ x, (realUnitBallLevyIntegrand u x - Complex.I * (u : ℂ) *
        Complex.ofReal (((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
          (if |x| ≤ 1 then (1 : ℝ) else 0)) * x)) ∂(satoLevyMeasure k)) +
        Complex.I * (u : ℂ) * Complex.ofReal (∫ x, ((if |x| ≤ 1 / a then (1 : ℝ) else 0) -
          (if |x| ≤ 1 then (1 : ℝ) else 0)) * x ∂(satoLevyMeasure k)) := by
    rw [hdiff, sub_add_cancel]
  rw [realUnitBallCharExp_def, hint_add, ← hsub_eq, hann_k]
  dsimp only [γ']
  push_cast; ring

/-- **Proposition `prop:sdpp` and `eq:levy:law++`**: for any self-decomposable law defined by a Sato
$k$-function $k$ with triplet $(\gamma, \sigma, \nu)$ and any $0 < a < 1$, its $a$-remainder has
triplet $(\gamma_a, \sigma_a, \nu_a)$ with density
$\nu_a(x) = (k(x) - k(x/a))/|x| = \nu(x) - \nu(x/a)/a$. -/
theorem prop_sdpp {k : ℝ → ℝ} (hk : IsSatoKFunction k) (γ σ : ℝ) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) :
    IsARemainder (realUnitBallLevyMeasure γ σ (satoLevyMeasure k) hk.isLevyMeasure)
      (realUnitBallLevyMeasure (aRemainderDrift γ k a) (aRemainderSigma σ a)
        (aRemainderLevyMeasure k a) (isLevyMeasure_aRemainderLevyMeasure hk a)) a ∧
      (∀ u : ℝ, realUnitBallCharExp γ σ (satoLevyMeasure k) u -
          realUnitBallCharExp γ σ (satoLevyMeasure k) (a * u) =
        realUnitBallCharExp (aRemainderDrift γ k a) (aRemainderSigma σ a)
          (aRemainderLevyMeasure k a) u) ∧
      (∀ x : ℝ,
        aRemainderLevyDensity k a x = satoLevyDensity k x - satoLevyDensity k (x / a) / a) :=
  ⟨isARemainder_realUnitBallLevyMeasure_sato hk γ σ ha0 ha1,
    realUnitBallCharExp_aRemainder hk γ σ ha0 ha1,
    aRemainderLevyDensity_eq_sub k ha0⟩

/-- Finite-variation zero-drift specialization of `prop:sdpp`. -/
theorem prop_sdpp_finiteVariation {k : ℝ → ℝ} (hk : IsSatoKFunction k)
    (hfv : IsFiniteVariationLevyMeasure (satoLevyMeasure k)) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsARemainder (pureJumpLevyMeasure 0 (satoLevyMeasure k) hfv)
      (pureJumpLevyMeasure 0 (aRemainderLevyMeasure k a)
        (isFiniteVariationLevyMeasure_aRemainderLevyMeasure hk hfv a)) a :=
  isARemainder_pureJumpLevyMeasure_sato hk hfv ha0 ha1

/-- Sato $k$-function $U(x)/(T b)$ corresponding to the stationary OU Lévy density
$\overline{\nu}_X(x) = U(x)/(T b |x|)$ (`eq:levy:measures:ou++_Z`). -/
def ouStationarySatoK (νL : ℝ → ℝ) (T b x : ℝ) : ℝ :=
  ouStationaryTailU νL x / (T * b)

/-- Definitional unfolding of `ouStationarySatoK`. -/
theorem ouStationarySatoK_def (νL : ℝ → ℝ) (T b x : ℝ) :
    ouStationarySatoK νL T b x = ouStationaryTailU νL x / (T * b) := rfl

/-- `eq:levy:measures:ou++_Z` (Sato $a$-remainder form): the OU transition Lévy density equals
`aRemainderLevyDensity (ouStationarySatoK νL T b) (exp (-b t)) x` and also
$\overline{\nu}_X(x) - \overline{\nu}_X(x/a)/a$. -/
theorem ouTransitionLevyDensity_eq_sato_aRemainder {νL : ℝ → ℝ} {T b t x : ℝ} (hx : x ≠ 0)
    (ht : 0 ≤ t) (hb : 0 < b) (hneg : x < 0 → IntegrableOn νL (Iic x))
    (hpos : 0 < x → IntegrableOn νL (Ici x)) :
    ouTransitionLevyDensity νL T b t x =
      aRemainderLevyDensity (ouStationarySatoK νL T b) (Real.exp (-b * t)) x ∧
      ouTransitionLevyDensity νL T b t x =
        ouStationaryLevyDensity νL T b x -
          ouStationaryLevyDensity νL T b (x / Real.exp (-b * t)) / Real.exp (-b * t) := by
  refine ⟨?_, ouTransitionLevyDensity_eq_sub hx ht hb hneg hpos⟩
  rw [ouTransitionLevyDensity_eq_aRemainder hx ht hb hneg hpos, aRemainderLevyDensity_def,
    ouStationarySatoK_def, ouStationarySatoK_def]
  ring

/-- `eq:levy:measures:ou++_Z` (integral form on both half-lines):
$\nu_Z(x, t) = \frac{1}{T b |x|} \int_{x/a}^x \nu_L(y)\,dy$ for $x < 0$ and
$\frac{1}{T b |x|} \int_x^{x/a} \nu_L(y)\,dy$ for $x > 0$. -/
theorem ouTransitionLevyDensity_eq_integral_cases (νL : ℝ → ℝ) (T b t x : ℝ) :
    ouTransitionLevyDensity νL T b t x =
      if x < 0 then (∫ y in Icc (x / Real.exp (-b * t)) x, νL y) / (T * b * |x|)
      else if 0 < x then (∫ y in Icc x (x / Real.exp (-b * t)), νL y) / (T * b * |x|)
      else 0 :=
  ouTransitionLevyDensity_def νL T b t x

end SatoARemainderTriplet

section FiniteVariationAndSubordinators

/-- Density criterion for finite variation (`fvdef`): for a nonnegative measurable density
$\nu : \mathbb{R} \to \mathbb{R}$, the induced measure `withDensity (ENNReal.ofReal ∘ ν)` is a
finite-variation Lévy measure iff $\int_{|x|\le 1} |x|\,\nu(x)\,dx < +\infty$ (equivalently
`IntegrableOn (fun x ↦ x * ν x) (Icc (-1) 1)`) and $\int_{|x| > 1} \nu(x)\,dx < +\infty$. -/
theorem isFiniteVariationLevyMeasure_withDensity_iff {ν : ℝ → ℝ} (hmeas : Measurable ν)
    (hnn : ∀ x, 0 ≤ ν x) :
    IsFiniteVariationLevyMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ν x)) ↔
      IntegrableOn (fun x : ℝ ↦ x * ν x) (Icc (-1) 1) ∧
        IntegrableOn ν {x : ℝ | (1 : ℝ) < |x|} := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ν x)
  have hμ0 : μ {0} = 0 := by simp [μ]
  have hlarge_iff : ∫⁻ x in {x : ℝ | (1 : ℝ) ≤ ‖x‖}, 1 ∂μ < ∞ ↔
      IntegrableOn ν {x : ℝ | (1 : ℝ) < |x|} := by
    have hsplit : {x : ℝ | (1 : ℝ) ≤ ‖x‖} =ᵐ[volume] {x : ℝ | (1 : ℝ) < |x|} := by
      have hdiff : {x : ℝ | (1 : ℝ) ≤ ‖x‖} \ {x : ℝ | (1 : ℝ) < |x|} = {-1, 1} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Real.norm_eq_abs, not_lt,
          mem_insert_iff, mem_singleton_iff]
        constructor
        · intro ⟨h1, h2⟩
          rcases abs_eq (by linarith : (0 : ℝ) ≤ 1) |>.mp (le_antisymm h2 h1) with rfl | rfl <;>
            simp
        · rintro (rfl | rfl) <;> norm_num
      have hsub : {x : ℝ | (1 : ℝ) < |x|} ⊆ {x : ℝ | (1 : ℝ) ≤ ‖x‖} := fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hx.le
      rw [Filter.eventuallyEqSet_iff, ae_iff]
      have hsymm : {x | ¬((x ∈ {x : ℝ | (1 : ℝ) ≤ ‖x‖}) ↔ (x ∈ {x : ℝ | (1 : ℝ) < |x|}))} =
          {-1, 1} := by
        ext x; constructor
        · intro hx
          have hmem : x ∈ {x : ℝ | (1 : ℝ) ≤ ‖x‖} \ {x : ℝ | (1 : ℝ) < |x|} := by
            by_contra h
            apply hx; exact ⟨fun h1 ↦ by by_contra h2; exact h ⟨h1, h2⟩, fun h2 ↦ hsub h2⟩
          rwa [hdiff] at hmem
        · rintro (rfl | rfl) <;> simp [Real.norm_eq_abs]
      rw [hsymm]
      exact (Set.toFinite _).measure_zero volume
    have hm1 : MeasurableSet {x : ℝ | (1 : ℝ) ≤ ‖x‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    have hm2 : MeasurableSet {x : ℝ | (1 : ℝ) < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    dsimp only [μ]
    rw [setLIntegral_const, one_mul, withDensity_apply _ hm1, setLIntegral_congr hsplit,
      ← setLIntegral_congr_fun hm2 fun x _ ↦ Real.eNorm_eq_ofReal (hnn x)]
    exact ⟨fun h ↦ ⟨hmeas.aestronglyMeasurable, h⟩, fun h ↦ h.2⟩
  have hmin_iff : ∫⁻ x, ENNReal.ofReal (min |x| 1) ∂μ < ∞ ↔
      IntegrableOn (fun x : ℝ ↦ x * ν x) (Icc (-1) 1) ∧
        ∫⁻ x in {x : ℝ | (1 : ℝ) ≤ ‖x‖}, 1 ∂μ < ∞ := by
    have h1 : IntegrableOn (fun x : ℝ ↦ x * ν x) (Icc (-1) 1) ↔
        ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (|x| * ν x) < ∞ := by
      have hm_icc : MeasurableSet (Icc (-1 : ℝ) 1) := measurableSet_Icc
      have heq : ∫⁻ x in Icc (-1 : ℝ) 1, ‖x * ν x‖ₑ =
          ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (|x| * ν x) :=
        setLIntegral_congr_fun hm_icc fun x _ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hnn x)]
      exact ⟨fun h ↦ heq ▸ h.2, fun h ↦ ⟨(measurable_id.mul hmeas).aestronglyMeasurable,
        by change ∫⁻ x in Icc (-1 : ℝ) 1, ‖x * ν x‖ₑ < ∞; rw [heq]; exact h⟩⟩
    have hmin_eq : ∫⁻ x, ENNReal.ofReal (min |x| 1) ∂μ =
        (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (|x| * ν x)) +
          ∫⁻ x in {x : ℝ | (1 : ℝ) < |x|}, ENNReal.ofReal (ν x) := by
      have huniv : (univ : Set ℝ) = Icc (-1 : ℝ) 1 ∪ {x : ℝ | (1 : ℝ) < |x|} := by
        ext x; simp only [mem_univ, mem_union, mem_Icc, Set.mem_ofPred_eq, true_iff]
        by_cases h : |x| ≤ 1
        · exact Or.inl (abs_le.mp h)
        · exact Or.inr (not_le.mp h)
      have hdis : Disjoint (Icc (-1 : ℝ) 1) {x : ℝ | (1 : ℝ) < |x|} :=
        disjoint_left.mpr fun x hx1 hx2 ↦ not_le.mpr hx2 (abs_le.mpr hx1)
      rw [← setLIntegral_univ, huniv, lintegral_union
        (isOpen_lt continuous_const continuous_abs).measurableSet hdis]
      have ha : ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (min |x| 1) ∂μ =
          ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (|x| * ν x) := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas.ennreal_ofReal
          (by fun_prop) measurableSet_Icc]
        refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [Pi.mul_apply, min_eq_left (abs_le.mpr hx), ← ENNReal.ofReal_mul (hnn x), mul_comm]
      have hb : ∫⁻ x in {x : ℝ | (1 : ℝ) < |x|}, ENNReal.ofReal (min |x| 1) ∂μ =
          ∫⁻ x in {x : ℝ | (1 : ℝ) < |x|}, ENNReal.ofReal (ν x) := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas.ennreal_ofReal
          (by fun_prop) (isOpen_lt continuous_const continuous_abs).measurableSet]
        refine setLIntegral_congr_fun (isOpen_lt continuous_const continuous_abs).measurableSet
          fun x (hx : 1 < |x|) ↦ ?_
        rw [Pi.mul_apply, min_eq_right hx.le, ENNReal.ofReal_one, mul_one]
      rw [ha, hb]
    have hsplit_eq : ∫⁻ x in {x : ℝ | (1 : ℝ) ≤ ‖x‖}, 1 ∂μ < ∞ ↔
        ∫⁻ x in {x : ℝ | (1 : ℝ) < |x|}, ENNReal.ofReal (ν x) < ∞ := by
      rw [hlarge_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨hmeas.aestronglyMeasurable, ?_⟩⟩
      · refine (setLIntegral_congr_fun (isOpen_lt continuous_const continuous_abs).measurableSet
          fun x _ ↦ (Real.eNorm_eq_ofReal (hnn x)).symm).trans_lt h.2
      · change ∫⁻ x in {x : ℝ | (1 : ℝ) < |x|}, ‖ν x‖ₑ < ∞
        exact (setLIntegral_congr_fun (isOpen_lt continuous_const continuous_abs).measurableSet
          fun x _ ↦ Real.eNorm_eq_ofReal (hnn x)).trans_lt h
    rw [hmin_eq, ENNReal.add_lt_top, h1, hsplit_eq]
  constructor
  · intro h
    have hfv : ∫⁻ x, ENNReal.ofReal (min |x| 1) ∂μ < ∞ := by
      simpa only [Real.norm_eq_abs] using h.2
    have hl : ∫⁻ x in {x : ℝ | (1 : ℝ) ≤ ‖x‖}, 1 ∂μ < ∞ := by
      have h2 := h.1.2
      calc ∫⁻ x in {x : ℝ | (1 : ℝ) ≤ ‖x‖}, 1 ∂μ
          = ∫⁻ x in {x : ℝ | (1 : ℝ) ≤ ‖x‖}, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂μ :=
            setLIntegral_congr_fun (isClosed_le continuous_const continuous_norm).measurableSet
              fun x hx ↦ by
                rw [min_eq_right (one_le_pow₀ (by simpa using hx)), ENNReal.ofReal_one]
        _ ≤ ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂μ := setLIntegral_le_lintegral _ _
        _ < ∞ := h2
    obtain ⟨h1, _⟩ := hmin_iff.mp hfv
    exact ⟨h1, hlarge_iff.mp hl⟩
  · rintro ⟨hsmall, hlarge⟩
    have hl : ∫⁻ x in {x : ℝ | (1 : ℝ) ≤ ‖x‖}, 1 ∂μ < ∞ := hlarge_iff.mpr hlarge
    have hmin_lt : ∫⁻ x, ENNReal.ofReal (min |x| 1) ∂μ < ∞ := hmin_iff.mpr ⟨hsmall, hl⟩
    have hlevy : IsLevyMeasure μ := by
      refine ⟨hμ0, ?_⟩
      calc ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (min |x| 1) ∂μ := by
            refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
            rw [Real.norm_eq_abs]
            by_cases hx : |x| ≤ 1
            · rw [min_eq_left hx, min_eq_left (by nlinarith [abs_nonneg x])]
              nlinarith [abs_nonneg x]
            · have h1 := (not_le.mp hx).le
              rw [min_eq_right h1, min_eq_right (one_le_pow₀ h1)]
        _ < ∞ := hmin_lt
    exact ⟨hlevy, by simpa only [Real.norm_eq_abs] using hmin_lt⟩

/-- Density criterion for subordinators (`subdef`): for a nonnegative measurable density
$\nu : \mathbb{R} \to \mathbb{R}$ vanishing on $(-\infty, 0]$, `withDensity (ENNReal.ofReal ∘ ν)`
is a subordinator Lévy measure iff $\int_0^\infty (x \wedge 1)\,\nu(x)\,dx < +\infty$. -/
theorem isSubordinatorLevyMeasure_withDensity_iff {ν : ℝ → ℝ} (hmeas : Measurable ν)
    (hnn : ∀ x, 0 ≤ ν x) (hzero : ∀ x ≤ 0, ν x = 0) :
    IsSubordinatorLevyMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ν x)) ↔
      IntegrableOn (fun x : ℝ ↦ min x 1 * ν x) (Ioi 0) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ν x)
  have hsub_iff := isSubordinatorLevyMeasure_iff_finiteVariation (Q := μ)
  have hIic : μ (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by rw [hzero x hx, ENNReal.ofReal_zero]]
    exact lintegral_zero
  have heq : ∫⁻ x, ENNReal.ofReal (min |x| 1) ∂μ =
      ∫⁻ x in Ioi (0 : ℝ), ‖min x 1 * ν x‖ₑ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas.ennreal_ofReal (by fun_prop),
      ← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
    have h0 : ∫⁻ x in Iic (0 : ℝ),
        ((fun x ↦ ENNReal.ofReal (ν x)) * fun x ↦ ENNReal.ofReal (min |x| 1)) x = 0 :=
      calc ∫⁻ x in Iic (0 : ℝ),
            ((fun x ↦ ENNReal.ofReal (ν x)) * fun x ↦ ENNReal.ofReal (min |x| 1)) x
          = ∫⁻ _ in Iic (0 : ℝ), 0 :=
            setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
              simp [Pi.mul_apply, hzero x hx]
        _ = 0 := lintegral_zero
    rw [h0, zero_add]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Pi.mul_apply, Real.eNorm_eq_ofReal (mul_nonneg (le_min hx.le zero_le_one) (hnn x)),
      abs_of_pos hx, mul_comm (min x 1) (ν x), ENNReal.ofReal_mul (hnn x)]
  have hfv_equiv : IsFiniteVariationLevyMeasure μ ↔
      IntegrableOn (fun x : ℝ ↦ min x 1 * ν x) (Ioi 0) := by
    constructor
    · intro hfv
      refine ⟨((measurable_id.min measurable_const).mul hmeas).aestronglyMeasurable, ?_⟩
      change ∫⁻ x in Ioi (0 : ℝ), ‖min x 1 * ν x‖ₑ < ∞
      rw [← heq]
      simpa only [Real.norm_eq_abs] using hfv.2
    · intro hint
      have hint2 : ∫⁻ x in Ioi (0 : ℝ), ‖min x 1 * ν x‖ₑ < ∞ := hint.2
      refine ⟨⟨by simp [μ], ?_⟩, ?_⟩
      · have hmin : ∫⁻ x, ENNReal.ofReal (min |x| 1) ∂μ < ∞ := by rw [heq]; exact hint2
        calc ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂μ
            ≤ ∫⁻ x, ENNReal.ofReal (min |x| 1) ∂μ := by
              refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
              rw [Real.norm_eq_abs]
              by_cases hx : |x| ≤ 1
              · rw [min_eq_left hx, min_eq_left (by nlinarith [abs_nonneg x])]
                nlinarith [abs_nonneg x]
              · have h1 := (not_le.mp hx).le
                rw [min_eq_right h1, min_eq_right (one_le_pow₀ h1)]
          _ < ∞ := hmin
      · rw [show (fun x ↦ ENNReal.ofReal (min ‖x‖ 1)) = fun x ↦ ENNReal.ofReal (min |x| 1) from
          funext fun x ↦ by rw [Real.norm_eq_abs], heq]
        exact hint2
  rw [hsub_iff]
  constructor
  · intro ⟨_, hfv⟩; exact hfv_equiv.mp hfv
  · intro hint
    have hfv := hfv_equiv.mpr hint
    exact ⟨⟨hfv.1, hIic⟩, hfv⟩

/-- Restricting a finite-variation Lévy measure to `(0, ∞)` yields a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_restrict_Ioi {ν : Measure ℝ}
    (hν : IsFiniteVariationLevyMeasure ν) :
    IsSubordinatorLevyMeasure (ν.restrict (Ioi 0)) := by
  refine isSubordinatorLevyMeasure_iff.mpr ⟨⟨⟨by simp [Measure.restrict_apply], ?_⟩,
    by rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Set.Ioc_self, measure_empty]⟩,
    ?_⟩
  · exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hν.1.2
  · calc ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(ν.restrict (Ioi 0))
        ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (min ‖x‖ 1) ∂ν := by
          rw [Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi, max_eq_right le_rfl]
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_pos hx.1, min_eq_left hx.2.le]
      _ ≤ ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂ν := setLIntegral_le_lintegral _ _
      _ < ∞ := hν.2

/-- Reflecting the negative part `ν.restrict (Iio 0)` across `0` yields a subordinator Lévy
measure. -/
theorem isSubordinatorLevyMeasure_map_neg_restrict_Iio {ν : Measure ℝ}
    (hν : IsFiniteVariationLevyMeasure ν) :
    IsSubordinatorLevyMeasure ((ν.restrict (Iio 0)).map Neg.neg) := by
  refine isSubordinatorLevyMeasure_iff.mpr ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [Measure.map_apply measurable_neg (measurableSet_singleton 0),
      Measure.restrict_apply (measurable_neg (measurableSet_singleton 0))]
    have h0 : Neg.neg ⁻¹' ({0} : Set ℝ) ∩ Iio 0 = ∅ := by ext x; simp
    rw [h0, measure_empty]
  · rw [lintegral_map (by fun_prop) measurable_neg]
    exact (lintegral_mono' Measure.restrict_le_self fun x ↦ by simp).trans_lt hν.1.2
  · rw [Measure.map_apply measurable_neg measurableSet_Iic,
      Measure.restrict_apply (measurable_neg measurableSet_Iic)]
    have h0 : Neg.neg ⁻¹' Iic (0 : ℝ) ∩ Iio 0 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Iio, mem_empty_iff_false,
        iff_false, not_and, not_lt]
      intro h1; linarith [show (0 : ℝ) ≤ x from neg_nonpos.mp h1]
    rw [h0, measure_empty]
  · rw [Measure.restrict_map measurable_neg measurableSet_Ioo,
      lintegral_map (by fun_prop) measurable_neg]
    have hpre : Neg.neg ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
        linarith
    rw [hpre, Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Iio, min_self]
    calc ∫⁻ x in Ioo (-1 : ℝ) 0, ENNReal.ofReal (-x) ∂ν
        ≤ ∫⁻ x in Ioo (-1 : ℝ) 0, ENNReal.ofReal (min ‖x‖ 1) ∂ν := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_neg hx.2, min_eq_left (by linarith [hx.1])]
      _ ≤ ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂ν := setLIntegral_le_lintegral _ _
      _ < ∞ := hν.2

/-- Bilateral finite-variation decomposition (`fvdef`, `subdef`, Section 3): any finite-variation
pure-jump Lévy measure $\nu$ splits into two independent subordinators
$\nu_+ = \nu\vert_{(0,\infty)}$ and $\nu_- = (\nu\vert_{(-\infty,0)}).\mathrm{map}\,(-·)$ so that
a bilateral finite-variation distribution equals the difference $X_+ - X_-$ of two independent
subordinators. -/
theorem pureJumpLevyMeasure_eq_conv_subordinators {ν : Measure ℝ}
    (hν : IsFiniteVariationLevyMeasure ν) :
    let νPos := ν.restrict (Ioi 0)
    let νNeg := (ν.restrict (Iio 0)).map Neg.neg
    IsSubordinatorLevyMeasure νPos ∧ IsSubordinatorLevyMeasure νNeg ∧
      pureJumpLevyMeasure 0 ν hν =
        pureJumpLevyMeasure 0 νPos
          (isSubordinatorLevyMeasure_iff_finiteVariation.mp
            (isSubordinatorLevyMeasure_restrict_Ioi hν)).2 ∗
        (pureJumpLevyMeasure 0 νNeg
          (isSubordinatorLevyMeasure_iff_finiteVariation.mp
            (isSubordinatorLevyMeasure_map_neg_restrict_Iio hν)).2).map Neg.neg := by
  intro νPos νNeg
  have hPos : IsSubordinatorLevyMeasure νPos := isSubordinatorLevyMeasure_restrict_Ioi hν
  have hNeg : IsSubordinatorLevyMeasure νNeg := isSubordinatorLevyMeasure_map_neg_restrict_Iio hν
  refine ⟨hPos, hNeg, ?_⟩
  have hPos_fv := (isSubordinatorLevyMeasure_iff_finiteVariation.mp hPos).2
  have hNeg_fv := (isSubordinatorLevyMeasure_iff_finiteVariation.mp hNeg).2
  have hsplit : ν = νPos + νNeg.map Neg.neg := by
    have hNeg_eq : νNeg.map Neg.neg = ν.restrict (Iio 0) := by
      rw [Measure.map_map measurable_neg measurable_neg]
      simp
    rw [hNeg_eq]
    ext s hs
    have hdis : Disjoint (Ioi (0 : ℝ)) (Iio 0) := disjoint_left.mpr fun x h1 h2 ↦ lt_asymm h1 h2
    have hparts : ν s = ν (s ∩ Ioi 0) + ν (s ∩ Iio 0) := by
      have hunion : s = (s ∩ Ioi 0) ∪ (s ∩ Iio 0) ∪ (s ∩ {0}) := by
        ext x; simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iio, mem_singleton_iff]
        rcases lt_trichotomy x 0 with h | rfl | h <;> tauto
      conv_lhs => rw [hunion]
      have h12 : Disjoint (s ∩ Ioi 0) (s ∩ Iio 0) :=
        hdis.mono inter_subset_right inter_subset_right
      have h123 : Disjoint ((s ∩ Ioi 0) ∪ (s ∩ Iio 0)) (s ∩ {0}) :=
        disjoint_left.mpr fun x hx h3 ↦ by
          rcases hx with ⟨_, hgt⟩ | ⟨_, hlt⟩ <;> [exact hgt.ne' h3.2; exact hlt.ne h3.2]
      rw [measure_union h123 (hs.inter (measurableSet_singleton 0)),
        measure_union h12 (hs.inter measurableSet_Iio),
        le_antisymm ((measure_mono inter_subset_right).trans_eq hν.1.1) bot_le, add_zero]
    rw [FunLike.coe_add, Pi.add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs, hparts]
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hprob_neg : IsProbabilityMeasure ((pureJumpLevyMeasure 0 νNeg hNeg_fv).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hchar_neg : charFun ((pureJumpLevyMeasure 0 νNeg hNeg_fv).map Neg.neg) u =
      charFun (pureJumpLevyMeasure 0 νNeg hNeg_fv) (-u) := by
    rw [show (Neg.neg : ℝ → ℝ) = ((-1 : ℝ) * ·) from funext fun x ↦ by ring]
    simpa only [neg_one_mul] using
      (charFun_map_mul (μ := pureJumpLevyMeasure 0 νNeg hNeg_fv) (-1) u)
  rw [charFun_conv, hchar_neg, charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure,
    charFun_pureJumpLevyMeasure, pureJumpCharFun_def, pureJumpCharFun_def, pureJumpCharFun_def,
    Complex.ofReal_one, one_mul, one_mul, one_mul, ← Complex.exp_add]
  congr 1
  simp only [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
  have heq_neg : (∫ x, (Complex.exp (Complex.I * (-u : ℝ) * x) - 1) ∂νNeg) =
      ∫ x, (Complex.exp (Complex.I * u * x) - 1) ∂(νNeg.map Neg.neg) := by
    rw [integral_map measurable_neg.aemeasurable
      (integrable_cexp_sub_one_of_isFiniteVariation (isFiniteVariationLevyMeasure_map_neg hNeg_fv)
        u).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    push_cast; ring_nf
  rw [heq_neg, ← integral_add_measure
    (integrable_cexp_sub_one_of_isFiniteVariation hPos_fv u)
    (integrable_cexp_sub_one_of_isFiniteVariation (isFiniteVariationLevyMeasure_map_neg hNeg_fv) u),
    ← hsplit]

end FiniteVariationAndSubordinators

end Papers.arxiv_2011_09147

end
