module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicola Cufaro Petroni and Piergiacomo Sabino, "Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes", arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2011_09147.TemperedStableLaws
public import Papers.arxiv_2011_09147.TemperedStableOU

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# $\alpha = 0$ Compound-Poisson BDLP (`arXiv:2011.09147v1`, Section 3)

Formalization of the $\alpha = 0$ compound-Poisson BDLP equations (`eq:cp:bdlp`, `fj`) at the end
of Section 3 of Nicola Cufaro Petroni and Piergiacomo Sabino, *Tempered stable distributions and
finite variation Ornstein-Uhlenbeck processes* (`arXiv:2011.09147v1`):

1. **BDLP tail and jump law for $\alpha = 0$ TS-OU processes** (Equations (27)–(28)): when the
   stationary law is a one-sided TS law at $\alpha = 0$ with differentiable tempering function $q$
   ($q(0) = 1$, $q(+\infty) = 0$), the time-$T$ BDLP Lévy density $\nu_L(x) = -T c b\, q'(x)$ has
   total mass $T c b$ and jump PDF $f_J(x) = -q'(x)$ on $(0, \infty)$, corresponding to a unit-time
   Poisson rate $\lambda = c b$ for $N(t)$ in Equation (27).
2. **Time-scale $T \ne 1$ discrepancy in Equation (28)**: while the unit-time Poisson process $N(t)$
   in Equation (27) has rate $\lambda = c b$, Equation (28) writes $f_J(x) = \nu_L(x)/\lambda =
   -q'(x)$, omitting the $1/T$ factor in $\nu_L(x)/(T\lambda)$ when $T \ne 1$.

## Main declarations

* `Papers.arxiv_2011_09147.tsOuAlphaZeroBdlpDensity`,
  `Papers.arxiv_2011_09147.tsOuAlphaZeroBdlpIntensity`,
  `Papers.arxiv_2011_09147.tsOuAlphaZeroJumpPDF`,
  `Papers.arxiv_2011_09147.tsOuAlphaZeroJumpLaw`,
  `Papers.arxiv_2011_09147.ouStationaryTailU_tsOuAlphaZeroBdlpDensity`,
  `Papers.arxiv_2011_09147.ouStationaryLevyDensity_tsOuAlphaZeroBdlpDensity`,
  `Papers.arxiv_2011_09147.integral_tsOuAlphaZeroBdlpDensity`,
  `Papers.arxiv_2011_09147.isProbabilityMeasure_tsOuAlphaZeroJumpLaw`,
  `Papers.arxiv_2011_09147.tsOuAlphaZeroBdlp_eq_compoundPoisson`,
  `Papers.arxiv_2011_09147.tsOuAlphaZeroBdlp_printedIntensity_ne_true`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 3 (`\label{eq:cp:bdlp}`,
  `\label{fj}`).

## Formalization notes

* In Section 3, Equations (27)–(28), the text derives $\int_0^{+\infty} \nu_L(x)\,dx = T c b$
  and $\nu_L(x) = -T c b\, q'(x)$ for the time-$T$ BDLP random variable $L(T)$, and sets
  $L(t) = \sum_{k=1}^{N(t)} J_k$ with unit-time Poisson rate $\lambda = c b$ (under the Section 2
  scaling $\psi_L(u, t) = (t/T)\psi_L(u)$, so $\mathbb{E}[N(T)] = T c b$). Equation (28) then writes
  $f_J(x) = \nu_L(x)/\lambda = -q'(x)$, omitting the factor $1/T$ in $\nu_L(x)/(T\lambda)$ when
  $T \ne 1$ (`tsOuAlphaZeroBdlp_printedIntensity_ne_true`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section AlphaZeroBDLP

/-- BDLP Lévy density $\nu_L(x) = -T c b q'(x)$ on $(0, \infty)$ for an $\alpha = 0$ TS-OU
process (`eq:cp:bdlp`). -/
def tsOuAlphaZeroBdlpDensity (T c b : ℝ) (q' : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then -(T * c * b * q' x) else 0

/-- Definitional unfolding of `tsOuAlphaZeroBdlpDensity`. -/
theorem tsOuAlphaZeroBdlpDensity_def (T c b : ℝ) (q' : ℝ → ℝ) (x : ℝ) :
    tsOuAlphaZeroBdlpDensity T c b q' x = if 0 < x then -(T * c * b * q' x) else 0 := rfl

@[simp, grind =]
theorem tsOuAlphaZeroBdlpDensity_of_pos (T c b : ℝ) (q' : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    tsOuAlphaZeroBdlpDensity T c b q' x = -(T * c * b * q' x) := ite_eq_left hx

@[simp, grind =]
theorem tsOuAlphaZeroBdlpDensity_of_nonpos (T c b : ℝ) (q' : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    tsOuAlphaZeroBdlpDensity T c b q' x = 0 := ite_eq_right (not_lt.mpr hx)

/-- True total Poisson intensity $\lambda = T c b$ of the BDLP for an $\alpha = 0$ TS-OU process
(`eq:cp:bdlp`). -/
def tsOuAlphaZeroBdlpIntensity (T c b : ℝ) : ℝ := T * c * b

/-- Definitional unfolding of `tsOuAlphaZeroBdlpIntensity`. -/
theorem tsOuAlphaZeroBdlpIntensity_def (T c b : ℝ) :
    tsOuAlphaZeroBdlpIntensity T c b = T * c * b := rfl

/-- Jump probability density function $f_J(x) = -q'(x)$ on $(0, \infty)$ (`fj`). -/
def tsOuAlphaZeroJumpPDF (q' : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then -q' x else 0

/-- Definitional unfolding of `tsOuAlphaZeroJumpPDF`. -/
theorem tsOuAlphaZeroJumpPDF_def (q' : ℝ → ℝ) (x : ℝ) :
    tsOuAlphaZeroJumpPDF q' x = if 0 < x then -q' x else 0 := rfl

@[simp, grind =]
theorem tsOuAlphaZeroJumpPDF_of_pos (q' : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    tsOuAlphaZeroJumpPDF q' x = -q' x := ite_eq_left hx

@[simp, grind =]
theorem tsOuAlphaZeroJumpPDF_of_nonpos (q' : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    tsOuAlphaZeroJumpPDF q' x = 0 := ite_eq_right (not_lt.mpr hx)

/-- Jump probability measure `volume.withDensity (ENNReal.ofReal ∘ tsOuAlphaZeroJumpPDF q')` on
$\mathbb{R}$. -/
def tsOuAlphaZeroJumpLaw (q' : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (tsOuAlphaZeroJumpPDF q' x)

/-- Definitional unfolding of `tsOuAlphaZeroJumpLaw`. -/
theorem tsOuAlphaZeroJumpLaw_def (q' : ℝ → ℝ) :
    tsOuAlphaZeroJumpLaw q' =
      volume.withDensity fun x ↦ ENNReal.ofReal (tsOuAlphaZeroJumpPDF q' x) := rfl

private lemma antitone_nonpos_deriv {q q' : ℝ → ℝ} (hq_ant : AntitoneOn q (Ici 0))
    (hq_deriv : ∀ x > 0, HasDerivAt q (q' x) x) {x : ℝ} (hx : 0 < x) : q' x ≤ 0 := by
  have hwithin : HasDerivWithinAt q (q' x) (Ioi 0) x := (hq_deriv x hx).hasDerivWithinAt
  have hle : derivWithin q (Ioi 0) x ≤ 0 := (hq_ant.mono Ioi_subset_Ici_self).derivWithin_nonpos
  rwa [hwithin.derivWithin (uniqueDiffOn_Ioi (0 : ℝ) x hx)] at hle

private lemma measurable_indicator_of_continuousOn_Ioi {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) : Measurable ((Ioi (0 : ℝ)).indicator f) := by
  have hm : Measurable (fun x : ℝ ↦ if 0 < x then f x else 0) := by
    refine measurable_of_Iio fun c ↦ ?_
    have hpre : (fun x : ℝ ↦ if 0 < x then f x else 0) ⁻¹' Iio c =
        ({x : ℝ | 0 < x} ∩ {x : ℝ | x ∈ Ioi 0 ∧ f x < c}) ∪
          ({x : ℝ | x ≤ 0} ∩ {x : ℝ | (0 : ℝ) < c}) := by
      ext x; simp only [mem_preimage, mem_Iio, mem_ofPred_eq, mem_union, mem_inter_iff, mem_Ioi]
      by_cases hx : 0 < x <;> simp [hx, not_lt.mp]
    rw [hpre]
    have hopen : IsOpen {x : ℝ | x ∈ Ioi (0 : ℝ) ∧ f x < c} :=
      hf.isOpen_inter_preimage isOpen_Ioi isOpen_Iio
    exact (measurableSet_Ioi.inter hopen.measurableSet).union
      (measurableSet_Iic.inter (MeasurableSet.const _))
  convert hm using 1
  ext x; by_cases hx : 0 < x
  · rw [indicator_of_mem hx, ite_eq_left hx]
  · rw [indicator_of_notMem hx, ite_eq_right hx]

private lemma measurable_tsOuAlphaZeroBdlpDensity (T c b : ℝ) {q' : ℝ → ℝ}
    (hq'_cont : ContinuousOn q' (Ioi 0)) :
    Measurable (tsOuAlphaZeroBdlpDensity T c b q') := by
  have hcont : ContinuousOn (fun y : ℝ ↦ -(T * c * b * q' y)) (Ioi 0) :=
    (continuousOn_const.mul hq'_cont).neg
  convert measurable_indicator_of_continuousOn_Ioi hcont using 1
  ext y; by_cases hy : 0 < y
  · rw [tsOuAlphaZeroBdlpDensity_of_pos T c b q' hy, indicator_of_mem hy]
  · rw [tsOuAlphaZeroBdlpDensity_of_nonpos T c b q' (not_lt.mp hy), indicator_of_notMem hy]

private lemma measurable_tsOuAlphaZeroJumpPDF {q' : ℝ → ℝ} (hq'_cont : ContinuousOn q' (Ioi 0)) :
    Measurable (tsOuAlphaZeroJumpPDF q') := by
  convert measurable_indicator_of_continuousOn_Ioi hq'_cont.neg using 1
  ext y; by_cases hy : 0 < y
  · rw [tsOuAlphaZeroJumpPDF_of_pos q' hy, indicator_of_mem hy]; simp
  · rw [tsOuAlphaZeroJumpPDF_of_nonpos q' (not_lt.mp hy), indicator_of_notMem hy]

/-- Tail integral of `tsOuAlphaZeroBdlpDensity`: for an antitone tempering function $q$ with
continuous derivative $q'$ on $(0, \infty)$ and $q(x) \to 0$ as $x \to \infty$,
$\int_x^\infty \nu_L(y)\,\mathrm{d}y = T c b q(x)$ for all $x > 0$ (`eq:cp:bdlp`). -/
theorem ouStationaryTailU_tsOuAlphaZeroBdlpDensity {T c b x : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hb : 0 ≤ b) {q q' : ℝ → ℝ} (hq_ant : AntitoneOn q (Ici 0))
    (hq_deriv : ∀ y > 0, HasDerivAt q (q' y) y) (hq'_cont : ContinuousOn q' (Ioi 0))
    (hq_top : Tendsto q atTop (𝓝 0)) (hx : 0 < x) :
    IntegrableOn (tsOuAlphaZeroBdlpDensity T c b q') (Ici x) ∧
      ouStationaryTailU (tsOuAlphaZeroBdlpDensity T c b q') x = T * c * b * q x := by
  have hq'_nonpos : ∀ y > 0, q' y ≤ 0 := fun y hy ↦ antitone_nonpos_deriv hq_ant hq_deriv hy
  have hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ tsOuAlphaZeroBdlpDensity T c b q' y :=
    fun y (hy : 0 < y) ↦ by
      rw [tsOuAlphaZeroBdlpDensity_of_pos T c b q' hy]
      have : 0 ≤ -q' y := neg_nonneg.mpr (hq'_nonpos y hy)
      calc 0 ≤ (T * c * b) * (-q' y) := by positivity
        _ = -(T * c * b * q' y) := by ring
  have hmeas := measurable_tsOuAlphaZeroBdlpDensity T c b hq'_cont
  let s : ℕ → Set ℝ := fun n ↦ Ioc x (x + (n : ℝ) + 1)
  have hs_mono : Monotone s := fun n m hnm y hy ↦ ⟨hy.1, by
    have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    linarith [hy.2]⟩
  have hs_union : ⋃ n : ℕ, s n = Ioi x := by
    ext y; simp only [mem_iUnion, mem_Ioc, mem_Ioi, s]
    refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hy ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (y - x)
    exact ⟨n, hy, by linarith⟩
  have hftc : ∀ n : ℕ,
      ∫ y in x..(x + (n : ℝ) + 1), tsOuAlphaZeroBdlpDensity T c b q' y =
        T * c * b * (q x - q (x + (n : ℝ) + 1)) := fun n ↦ by
    have hle : x ≤ x + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsub_ioi : uIcc x (x + (n : ℝ) + 1) ⊆ Ioi 0 := fun y hy ↦ by
      rw [uIcc_of_le hle] at hy; exact hx.trans_le hy.1
    have hderiv : ∀ y ∈ uIcc x (x + (n : ℝ) + 1),
        HasDerivAt (fun z : ℝ ↦ -(T * c * b * q z)) (tsOuAlphaZeroBdlpDensity T c b q' y) y := by
      intro y hy
      rw [tsOuAlphaZeroBdlpDensity_of_pos T c b q' (hsub_ioi hy)]
      exact ((hq_deriv y (hsub_ioi hy)).const_mul (T * c * b)).neg
    have hii : IntervalIntegrable (tsOuAlphaZeroBdlpDensity T c b q') volume x
        (x + (n : ℝ) + 1) := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr ?_
      have hcont_seg : ContinuousOn (fun y : ℝ ↦ -(T * c * b * q' y))
          (Icc x (x + (n : ℝ) + 1)) :=
        ((continuousOn_const.mul hq'_cont).neg).mono (fun y hy ↦ hx.trans_le hy.1)
      exact hcont_seg.integrableOn_Icc.congr_fun
        (fun y hy ↦ (tsOuAlphaZeroBdlpDensity_of_pos T c b q' (hx.trans_le hy.1)).symm)
        measurableSet_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii]
    ring
  have hlim : Tendsto
      (fun n : ℕ ↦ ∫ y in x..(x + (n : ℝ) + 1), tsOuAlphaZeroBdlpDensity T c b q' y)
      atTop (𝓝 (T * c * b * q x)) := by
    simp_rw [hftc]
    have harg : Tendsto (fun n : ℕ ↦ x + (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    have hcomp : Tendsto (fun n : ℕ ↦ q (x + (n : ℝ) + 1)) atTop (𝓝 0) :=
      hq_top.comp harg
    simpa only [sub_zero] using (tendsto_const_nhds.sub hcomp).const_mul (T * c * b)
  let φ : ℕ → ℝ → ℝ≥0∞ := fun n y ↦
    (s n).indicator (fun z ↦ ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' z)) y
  have hφ_mono : Monotone φ := fun n m hnm y ↦
    Set.indicator_le_indicator_of_subset (hs_mono hnm) (fun _ ↦ zero_le) y
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦
    hmeas.ennreal_ofReal.indicator measurableSet_Ioc
  have hφ_sup : (⨆ n : ℕ, φ n) =
      (Ioi x).indicator (fun z ↦ ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' z)) := by
    ext y; rw [iSup_apply]
    by_cases hy : y ∈ Ioi x
    · rw [← hs_union] at hy
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
      rw [indicator_of_mem (hs_union ▸ mem_iUnion.mpr ⟨n₀, hn₀⟩)]
      exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
        (le_iSup_of_le n₀ (by dsimp only [φ]; rw [indicator_of_mem hn₀]))
    · have hnot : ∀ n, y ∉ s n := fun n hn ↦ hy (hs_union ▸ mem_iUnion.mpr ⟨n, hn⟩)
      simp [φ, hy, hnot]
  have hlint_sup : ∫⁻ y in Ioi x, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' y) =
      ⨆ n : ℕ, ∫⁻ y in s n, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' y) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hφ_sup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hφ_meas hφ_mono]
    refine iSup_congr fun n ↦ ?_
    dsimp only [φ]
    rw [lintegral_indicator measurableSet_Ioc]
  have hlint_eq : ∀ n : ℕ,
      ∫⁻ y in s n, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' y) =
        ENNReal.ofReal (∫ y in x..(x + (n : ℝ) + 1), tsOuAlphaZeroBdlpDensity T c b q' y) :=
    fun n ↦ by
      have hle : x ≤ x + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hint_sn : IntegrableOn (tsOuAlphaZeroBdlpDensity T c b q') (s n) := by
        have hcont_seg : ContinuousOn (fun y : ℝ ↦ -(T * c * b * q' y))
            (Icc x (x + (n : ℝ) + 1)) :=
          ((continuousOn_const.mul hq'_cont).neg).mono (fun y hy ↦ hx.trans_le hy.1)
        exact (hcont_seg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun y hy ↦ (tsOuAlphaZeroBdlpDensity_of_pos T c b q' (hx.trans hy.1)).symm)
          measurableSet_Ioc
      rw [intervalIntegral.integral_of_le hle]
      exact (ofReal_integral_eq_lintegral_ofReal hint_sn
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hnn y (hx.trans hy.1))).symm
  have hmono_lint : Monotone (fun n : ℕ ↦
      ∫⁻ y in s n, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' y)) :=
    fun n m hnm ↦ lintegral_mono_set (hs_mono hnm)
  have hlim_ofReal : Tendsto
      (fun n : ℕ ↦ ∫⁻ y in s n, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' y))
      atTop (𝓝 (ENNReal.ofReal (T * c * b * q x))) := by
    simp_rw [hlint_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hlint_val : ∫⁻ y in Ioi x, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' y) =
      ENNReal.ofReal (T * c * b * q x) := by
    rw [hlint_sup]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_lint) hlim_ofReal
  have hint_ioi : IntegrableOn (tsOuAlphaZeroBdlpDensity T c b q') (Ioi x) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    change ∫⁻ y in Ioi x, ‖tsOuAlphaZeroBdlpDensity T c b q' y‖ₑ < ∞
    have heq : ∫⁻ y in Ioi x, ‖tsOuAlphaZeroBdlpDensity T c b q' y‖ₑ =
        ∫⁻ y in Ioi x, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' y) :=
      setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
        Real.eNorm_eq_ofReal (hnn y (hx.trans hy))
    rw [heq, hlint_val]
    exact ENNReal.ofReal_lt_top
  have hint_ici : IntegrableOn (tsOuAlphaZeroBdlpDensity T c b q') (Ici x) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_ioi
  refine ⟨hint_ici, ?_⟩
  have hres_nn : 0 ≤ T * c * b * q x := by
    refine ge_of_tendsto' hlim fun n ↦ ?_
    have hle : x ≤ x + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hnn y (hx.trans hy.1)
  have hofReal : ENNReal.ofReal (ouStationaryTailU (tsOuAlphaZeroBdlpDensity T c b q') x) =
      ENNReal.ofReal (T * c * b * q x) := by
    rw [ouStationaryTailU_of_pos _ hx, integral_Ici_eq_integral_Ioi,
      ofReal_integral_eq_lintegral_ofReal hint_ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ hnn y (hx.trans hy)),
      hlint_val]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (by rw [ouStationaryTailU_of_pos _ hx]
        exact setIntegral_nonneg measurableSet_Ici fun y hy ↦ hnn y (hx.trans_le hy))
    hres_nn).mp hofReal

/-- Stationary Lévy density induced by `tsOuAlphaZeroBdlpDensity`:
$\overline{\nu}_X(x) = U(x) / (T b |x|) = c q(x) / x$ on $(0, \infty)$ for $T > 0$, $b > 0$
(`eq:cp:bdlp`). -/
theorem ouStationaryLevyDensity_tsOuAlphaZeroBdlpDensity {T c b x : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (hb : 0 < b) {q q' : ℝ → ℝ} (hq_ant : AntitoneOn q (Ici 0))
    (hq_deriv : ∀ y > 0, HasDerivAt q (q' y) y) (hq'_cont : ContinuousOn q' (Ioi 0))
    (hq_top : Tendsto q atTop (𝓝 0)) (hx : 0 < x) :
    ouStationaryLevyDensity (tsOuAlphaZeroBdlpDensity T c b q') T b x =
      tsSubLevyDensity c 0 q x := by
  have hU := (ouStationaryTailU_tsOuAlphaZeroBdlpDensity hT.le hc hb.le hq_ant hq_deriv hq'_cont
    hq_top hx).2
  rw [ouStationaryLevyDensity_def, hU, abs_of_pos hx, tsSubLevyDensity_of_pos _ _ _ hx, add_zero,
    Real.rpow_one]
  field_simp [hT.ne', hb.ne', hx.ne']

/-- Total BDLP intensity on $(0, \infty)$ (`eq:cp:bdlp`): when $q$ is continuous at $0$ with
$q(0) = 1$, $\int_0^\infty \nu_L(x)\,\mathrm{d}x = T c b$. -/
theorem integral_tsOuAlphaZeroBdlpDensity {T c b : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (hb : 0 ≤ b)
    {q q' : ℝ → ℝ} (hq0 : q 0 = 1) (hq_ant : AntitoneOn q (Ici 0))
    (hq_cont0 : ContinuousWithinAt q (Ici 0) 0)
    (hq_deriv : ∀ y > 0, HasDerivAt q (q' y) y) (hq'_cont : ContinuousOn q' (Ioi 0))
    (hq_top : Tendsto q atTop (𝓝 0)) :
    IntegrableOn (tsOuAlphaZeroBdlpDensity T c b q') (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), tsOuAlphaZeroBdlpDensity T c b q' x = T * c * b := by
  have hq'_nonpos : ∀ y > 0, q' y ≤ 0 := fun y hy ↦ antitone_nonpos_deriv hq_ant hq_deriv hy
  have hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ tsOuAlphaZeroBdlpDensity T c b q' y :=
    fun y (hy : 0 < y) ↦ by
      rw [tsOuAlphaZeroBdlpDensity_of_pos T c b q' hy]
      have : 0 ≤ -q' y := neg_nonneg.mpr (hq'_nonpos y hy)
      calc 0 ≤ (T * c * b) * (-q' y) := by positivity
        _ = -(T * c * b * q' y) := by ring
  have hmeas := measurable_tsOuAlphaZeroBdlpDensity T c b hq'_cont
  let s : ℕ → Set ℝ := fun n ↦ Ioi (1 / ((n : ℝ) + 1))
  have hs_mono : Monotone s := fun n m hnm y hy ↦ by
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact h1.trans_lt hy
  have hs_union : ⋃ n : ℕ, s n = Ioi (0 : ℝ) := by
    ext y; simp only [mem_iUnion, mem_Ioi, s]
    refine ⟨fun ⟨_, h1⟩ ↦ lt_trans (by positivity) h1, fun hy ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / y)
    refine ⟨n, ?_⟩
    rw [one_div_lt (by positivity) hy]
    exact hn.trans (by linarith)
  have htail_eq : ∀ n : ℕ,
      ∫ x in s n, tsOuAlphaZeroBdlpDensity T c b q' x =
        T * c * b * q (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hU := (ouStationaryTailU_tsOuAlphaZeroBdlpDensity hT hc hb hq_ant hq_deriv hq'_cont
      hq_top hε).2
    rwa [ouStationaryTailU_of_pos _ hε, integral_Ici_eq_integral_Ioi] at hU
  have hlim : Tendsto
      (fun n : ℕ ↦ ∫ x in s n, tsOuAlphaZeroBdlpDensity T c b q' x)
      atTop (𝓝 (T * c * b)) := by
    simp_rw [htail_eq]
    have hε_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)
    have hcomp : Tendsto (fun n : ℕ ↦ q (1 / ((n : ℝ) + 1))) atTop (𝓝 (q 0)) :=
      hq_cont0.tendsto.comp hε_tend
    rw [hq0] at hcomp
    simpa only [mul_one] using hcomp.const_mul (T * c * b)
  let φ : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    (s n).indicator (fun z ↦ ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' z)) x
  have hφ_mono : Monotone φ := fun n m hnm x ↦
    Set.indicator_le_indicator_of_subset (hs_mono hnm) (fun _ ↦ zero_le) x
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦
    hmeas.ennreal_ofReal.indicator measurableSet_Ioi
  have hφ_sup : (⨆ n : ℕ, φ n) =
      (Ioi (0 : ℝ)).indicator (fun z ↦ ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' z)) := by
    ext x; rw [iSup_apply]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [← hs_union] at hx
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx
      rw [indicator_of_mem (hs_union ▸ mem_iUnion.mpr ⟨n₀, hn₀⟩)]
      exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
        (le_iSup_of_le n₀ (by dsimp only [φ]; rw [indicator_of_mem hn₀]))
    · have hnot : ∀ n, x ∉ s n := fun n hn ↦ hx (hs_union ▸ mem_iUnion.mpr ⟨n, hn⟩)
      simp [φ, hx, hnot]
  have hlint_sup : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' x) =
      ⨆ n : ℕ, ∫⁻ x in s n, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' x) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hφ_sup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hφ_meas hφ_mono]
    refine iSup_congr fun n ↦ ?_
    dsimp only [φ]
    rw [lintegral_indicator measurableSet_Ioi]
  have hlint_eq : ∀ n : ℕ,
      ∫⁻ x in s n, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' x) =
        ENNReal.ofReal (∫ x in s n, tsOuAlphaZeroBdlpDensity T c b q' x) := fun n ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hint_sn := (integrableOn_Ici_iff_integrableOn_Ioi).mp
      (ouStationaryTailU_tsOuAlphaZeroBdlpDensity hT hc hb hq_ant hq_deriv hq'_cont hq_top hε).1
    exact (ofReal_integral_eq_lintegral_ofReal hint_sn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hnn x (hε.trans hx))).symm
  have hmono_lint : Monotone (fun n : ℕ ↦
      ∫⁻ x in s n, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' x)) :=
    fun n m hnm ↦ lintegral_mono_set (hs_mono hnm)
  have hlim_ofReal : Tendsto
      (fun n : ℕ ↦ ∫⁻ x in s n, ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' x))
      atTop (𝓝 (ENNReal.ofReal (T * c * b))) := by
    simp_rw [hlint_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hlint_val : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' x) =
      ENNReal.ofReal (T * c * b) := by
    rw [hlint_sup]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_lint) hlim_ofReal
  have hint_ioi : IntegrableOn (tsOuAlphaZeroBdlpDensity T c b q') (Ioi 0) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    change ∫⁻ x in Ioi (0 : ℝ), ‖tsOuAlphaZeroBdlpDensity T c b q' x‖ₑ < ∞
    have heq : ∫⁻ x in Ioi (0 : ℝ), ‖tsOuAlphaZeroBdlpDensity T c b q' x‖ₑ =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' x) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ Real.eNorm_eq_ofReal (hnn x hx)
    rw [heq, hlint_val]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_ioi, ?_⟩
  have hofReal : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), tsOuAlphaZeroBdlpDensity T c b q' x) =
      ENNReal.ofReal (T * c * b) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn), hlint_val]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi hnn) (by positivity)).mp hofReal

/-- `tsOuAlphaZeroJumpLaw q'` is a probability measure on $\mathbb{R}$ (`fj`). -/
theorem isProbabilityMeasure_tsOuAlphaZeroJumpLaw {q q' : ℝ → ℝ} (hq0 : q 0 = 1)
    (hq_ant : AntitoneOn q (Ici 0)) (hq_cont0 : ContinuousWithinAt q (Ici 0) 0)
    (hq_deriv : ∀ y > 0, HasDerivAt q (q' y) y) (hq'_cont : ContinuousOn q' (Ioi 0))
    (hq_top : Tendsto q atTop (𝓝 0)) :
    IsProbabilityMeasure (tsOuAlphaZeroJumpLaw q') := by
  have hint1 := integral_tsOuAlphaZeroBdlpDensity zero_le_one zero_le_one zero_le_one
    hq0 hq_ant hq_cont0 hq_deriv hq'_cont hq_top
  have heq : tsOuAlphaZeroJumpPDF q' = tsOuAlphaZeroBdlpDensity 1 1 1 q' := by
    ext x; rw [tsOuAlphaZeroJumpPDF_def, tsOuAlphaZeroBdlpDensity_def]; split_ifs <;> ring
  have hnn : ∀ x, 0 ≤ tsOuAlphaZeroJumpPDF q' x := fun x ↦ by
    rw [tsOuAlphaZeroJumpPDF_def]; split_ifs with hx
    · exact neg_nonneg.mpr (antitone_nonpos_deriv hq_ant hq_deriv hx)
    · exact le_rfl
  have hsub : IntegrableOn (tsOuAlphaZeroJumpPDF q') (Iic 0) :=
    integrableOn_zero.congr_fun (fun x hx ↦ (tsOuAlphaZeroJumpPDF_of_nonpos _ hx).symm)
      measurableSet_Iic
  have huniv : Integrable (tsOuAlphaZeroJumpPDF q') := by
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
    exact hsub.union (heq ▸ hint1.1)
  refine ⟨?_⟩
  rw [tsOuAlphaZeroJumpLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal huniv (ae_of_all _ hnn),
    ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hsub (heq ▸ hint1.1),
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ tsOuAlphaZeroJumpPDF_of_nonpos _ hx,
    zero_add]
  have hval : ∫ x in Ioi (0 : ℝ), tsOuAlphaZeroJumpPDF q' x = 1 := by
    rw [heq, hint1.2]; ring
  rw [hval, ENNReal.ofReal_one]

/-- **Compound-Poisson BDLP theorem at $\alpha = 0$** (Equations (27)–(28)): for an $\alpha = 0$
TS-OU process with time scale $T \ge 0$, rate $b \ge 0$, scale $c \ge 0$, and smooth tempering
function $q$, the pure-jump time-$T$ BDLP law $L(T)$ (with Lévy density $\nu_L(x) = -T c b\, q'(x)$)
equals the compound Poisson distribution with time-$T$ intensity $T c b$ (corresponding to unit-time
Poisson rate $\lambda = c b$) and jump PDF $f_J(x) = -q'(x)$. -/
theorem tsOuAlphaZeroBdlp_eq_compoundPoisson {T c b : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (hb : 0 ≤ b)
    {q q' : ℝ → ℝ} (hq0 : q 0 = 1) (hq_ant : AntitoneOn q (Ici 0))
    (hq_cont0 : ContinuousWithinAt q (Ici 0) 0)
    (hq_deriv : ∀ y > 0, HasDerivAt q (q' y) y) (hq'_cont : ContinuousOn q' (Ioi 0))
    (hq_top : Tendsto q atTop (𝓝 0)) :
    let νL : Measure ℝ := volume.withDensity fun x ↦
      ENNReal.ofReal (tsOuAlphaZeroBdlpDensity T c b q' x)
    have hfv : IsFiniteVariationLevyMeasure νL := by
      have hint := (integral_tsOuAlphaZeroBdlpDensity hT hc hb hq0 hq_ant hq_cont0 hq_deriv
        hq'_cont hq_top).1
      have hsub : IntegrableOn (tsOuAlphaZeroBdlpDensity T c b q') (Iic 0) :=
        integrableOn_zero.congr_fun
          (fun x hx ↦ (tsOuAlphaZeroBdlpDensity_of_nonpos _ _ _ _ hx).symm) measurableSet_Iic
      have huniv : Integrable (tsOuAlphaZeroBdlpDensity T c b q') := by
        rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
        exact hsub.union hint
      have hfin : IsFiniteMeasure νL := by
        refine ⟨?_⟩
        dsimp only [νL]
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal huniv (ae_of_all _ fun x ↦ by
            rw [tsOuAlphaZeroBdlpDensity_def]; split_ifs with hx
            · have : 0 ≤ -q' x := neg_nonneg.mpr (antitone_nonpos_deriv hq_ant hq_deriv hx)
              calc 0 ≤ (T * c * b) * (-q' x) := by positivity
                _ = -(T * c * b * q' x) := by ring
            · exact le_rfl)]
        exact ENNReal.ofReal_lt_top
      exact isFiniteVariationLevyMeasure_of_isFiniteMeasure (by simp [νL])
    pureJumpLevyMeasure 0 νL hfv =
      compoundPoissonMeasure (Real.toNNReal (tsOuAlphaZeroBdlpIntensity T c b))
        (tsOuAlphaZeroJumpLaw q') := by
  intro νL hfv
  have hprob := isProbabilityMeasure_tsOuAlphaZeroJumpLaw hq0 hq_ant hq_cont0 hq_deriv hq'_cont
    hq_top
  have hJ0 : tsOuAlphaZeroJumpLaw q' {0} = 0 := by
    rw [tsOuAlphaZeroJumpLaw_def, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hsmul : νL =
      ENNReal.ofReal (tsOuAlphaZeroBdlpIntensity T c b) • tsOuAlphaZeroJumpLaw q' := by
    ext s hs
    dsimp only [νL]
    rw [smul_apply, smul_eq_mul, tsOuAlphaZeroJumpLaw_def, withDensity_apply _ hs,
      withDensity_apply _ hs, ← lintegral_const_mul _
      (measurable_tsOuAlphaZeroJumpPDF hq'_cont).ennreal_ofReal]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by rw [tsOuAlphaZeroBdlpIntensity_def]; positivity)]
    congr 1
    rw [tsOuAlphaZeroBdlpIntensity_def, tsOuAlphaZeroBdlpDensity_def, tsOuAlphaZeroJumpPDF_def]
    split_ifs <;> ring
  have heq_m : pureJumpLevyMeasure 0 νL hfv =
      pureJumpLevyMeasure 0
        (ENNReal.ofReal (tsOuAlphaZeroBdlpIntensity T c b) • tsOuAlphaZeroJumpLaw q')
        (isFiniteVariationLevyMeasure_smul hJ0) := by
    simp only [pureJumpLevyMeasure_def, hsmul]
  rw [heq_m]
  exact pureJumpLevyMeasure_smul_eq_compoundPoisson
    (by rw [tsOuAlphaZeroBdlpIntensity_def]; positivity) _ hJ0

/-- **Time-scale $T \ne 1$ discrepancy in Equations (27)–(28)**: for the standard Gamma-OU case
$q(x) = e^{-\beta x}$ ($\beta > 0$, $c > 0$, $b > 0$) and any $T > 0$ with $T \ne 1$, the time-$T$
BDLP Lévy mass $\int_0^\infty \nu_L(x)\,\mathrm{d}x = T c b$ differs from the unit-time Poisson
rate $\lambda = c b$, so Equation (28) requires $f_J(x) = \nu_L(x)/(T\lambda)$ rather than
$\nu_L(x)/\lambda$. -/
theorem tsOuAlphaZeroBdlp_printedIntensity_ne_true {T c b β : ℝ} (hT : 0 < T) (hT1 : T ≠ 1)
    (hc : 0 < c) (hb : 0 < b) (hβ : 0 < β) :
    (∫ x in Ioi (0 : ℝ),
      tsOuAlphaZeroBdlpDensity T c b (fun y ↦ -β * Real.exp (-(β * y))) x) ≠ c * b := by
  have hderiv : ∀ y > 0, HasDerivAt (fun z : ℝ ↦ Real.exp (-(β * z)))
      (-β * Real.exp (-(β * y))) y := fun y _ ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ Real.exp ((-β) * z)) ((-β) * Real.exp ((-β) * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul (-β)).exp
    simpa only [neg_mul] using hd
  have hint := (integral_tsOuAlphaZeroBdlpDensity hT.le hc.le hb.le
    (q := fun y ↦ Real.exp (-(β * y))) (by simp)
    (fun x _ y _ hxy ↦ Real.exp_le_exp.mpr (by nlinarith))
    (Continuous.continuousWithinAt (by fun_prop))
    hderiv
    (Continuous.continuousOn (by fun_prop))
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hβ)))).2
  rw [hint]
  intro h
  have hcb : c * b ≠ 0 := (mul_pos hc hb).ne'
  exact hT1 (mul_right_cancel₀ hcb (by linarith [show T * c * b = T * (c * b) by ring]))

end AlphaZeroBDLP

end Papers.arxiv_2011_09147
