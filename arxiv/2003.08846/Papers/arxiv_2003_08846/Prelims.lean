module

/- Source paper provenance (public-domain dedication):
   Adapted (AI-generated Lean 4 formalization) from: Ta Thi Hoai An and Nguyen Viet Phuong,
   "A note on Hayman's conjecture", arXiv:2003.08846 (v1, 2020-03-19),
   https://arxiv.org/abs/2003.08846. Dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
-/

public import PaperLib.Analysis.Nevanlinna.LogDensity
public import PaperLib.Analysis.Nevanlinna.Milloux

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.FiniteOrderShift
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Asymptotic
import Mathlib.Analysis.Meromorphic.LogDeriv
import TauCeti.Analysis.Meromorphic.Multiset

/-!
# Preliminaries: Nevanlinna Shift, Milloux, and Divisor Helpers

Foundational Nevanlinna preliminaries supporting the formalization of Ta Thi Hoai An and Nguyen
Viet Phuong, *A note on Hayman's conjecture* (`arXiv:2003.08846v1`):

1. **Finite-order shift lemma and Milloux inequality**: Chiang–Feng shift bounds for proximity
   and characteristic functions (`lemma3_5_*`) and Milloux's differential-value inequality
   (`lemma3_2`, `lemma3_2_isSmallError`).
2. **Zero-multiplicity and counting bridge**: codiscrete and nonzero-scaling invariance of zero
   multiplicity and counting functions, plus criteria deducing infinitely many zeros from
   frequent or small-error lower bounds (`infinite_zeroMultiplicity_*`) and zero logarithmic
   density exceptional sets (`hasZeroLogDensity_of_isSmallError`).
3. **Polynomial composition, transcendence transfer, and Valiron bounds**: root-multiplicity
   degree sum (`sum_rootMultiplicity_roots_toFinset`), transcendence of `Q ∘ f`
   (`isTranscendental_polynomial_comp`), transfer of `IsSmallError` across characteristic
   comparisons, Gol'dberg–Grinshtein/Nevanlinna logarithmic-derivative small-error bounds under
   linear characteristic domination, truncated zero/pole counting bounds for `Q ∘ f`, First Main
   Theorem bounds for finite point sums, and Valiron's polynomial characteristic bound.
4. **Log-derivative divisor and constancy helpers**: local meromorphic order of `logDeriv g` at
   regular points, zeros, and poles; pole-divisor truncation bound `divisor_logDeriv_negPart_le`;
   codiscrete constancy from `deriv g =ᶠ 0`; and nonzero constant-multiple proportionality from
   `logDeriv u =ᶠ logDeriv v`.

## Main declarations

In `namespace Papers.arxiv_2003_08846`:

* `lemma3_5_proximity`, `lemma3_5_characteristic`, `lemma3_5_characteristic_isSmallError`,
  `lemma3_5_proximity_shift_div_isSmallError`, `lemma3_5_proximity_div_shift_isSmallError`
* `lemma3_2`, `lemma3_2_isSmallError`
* `zeroMultiplicity_congr_codiscrete`, `zeroMultiplicity_const_mul`, `logCounting_const_mul_zero`,
  `infinite_zeroMultiplicity_of_frequently_le_logCounting`,
  `infinite_zeroMultiplicity_of_isSmallError_le_logCounting`,
  `infinite_zeroMultiplicity_of_isSmallError_le_truncatedLogCounting`,
  `hasZeroLogDensity_of_isSmallError`
* `natDegree_pos_of_roots_card_add_le`, `sum_rootMultiplicity_roots_toFinset`,
  `isTranscendental_polynomial_comp`, `isSmallError_of_le_characteristic`,
  `isSmallError_of_characteristic_le`, `isSmallError_proximity_logDeriv_of_characteristic_le`,
  `truncatedLogCounting_polynomial_comp_top_eq`, `truncatedLogCounting_polynomial_comp_zero_le`,
  `exists_logCounting_coe_le_characteristic`, `exists_truncatedLogCounting_coe_le_characteristic`,
  `exists_truncatedLogCounting_finset_sum_le_mul_characteristic`,
  `characteristic_polynomial_comp_sub_bdd`
* `meromorphicOrderAt_logDeriv_nonneg_of_eq_zero`,
  `meromorphicOrderAt_logDeriv_eq_neg_one_of_ne_zero`, `divisor_logDeriv_negPart_le`,
  `exists_eventuallyEq_const_of_deriv_eventuallyEq_zero`,
  `exists_eventuallyEq_const_mul_of_logDeriv_eq`

## Source correspondence

* `main.tex` (`arXiv:2003.08846v1`):
  - Lemma 1 (L161–165): `lemma3_5_proximity`, `lemma3_5_characteristic`,
    `lemma3_5_characteristic_isSmallError`, `lemma3_5_proximity_shift_div_isSmallError`,
    `lemma3_5_proximity_div_shift_isSmallError`.
  - Lemma 2 (L167–170): `lemma3_2`, `lemma3_2_isSmallError`.
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Polynomial Real Set Topology

namespace Papers.arxiv_2003_08846

open ValueDistribution

/-! ### Section 1: Chiang–Feng Shift Lemma and Milloux's Inequality -/

section PaperLemmas

/-- Chiang–Feng finite-order shift proximity bound: for a transcendental meromorphic function
`f : ℂ → ℂ` of finite Nevanlinna order and any `c : ℂ`, `m(r, f(· + c) / f)` is a small error
term outside an exceptional set of finite logarithmic measure. -/
theorem lemma3_5_proximity {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        proximity (fun z ↦ f (z + c) / f z) ⊤ r ≤ ε * characteristic f ⊤ r :=
  proximity_shift_div_hasFiniteLogMeasure hf_tr hf_ord c

/-- Chiang–Feng finite-order shift characteristic invariance: for a transcendental meromorphic
function `f : ℂ → ℂ` of finite Nevanlinna order and any `c : ℂ`,
`|T(r, f(· + c)) - T(r, f)| ≤ ε * T(r, f)` eventually outside a set of finite logarithmic
measure for every `ε > 0`. -/
theorem lemma3_5_characteristic {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E →
        |characteristic (fun z ↦ f (z + c)) ⊤ r - characteristic f ⊤ r| ≤
          ε * characteristic f ⊤ r :=
  characteristic_shift_sub_hasFiniteLogMeasure hf_tr hf_ord c

/-- Small-error form of Chiang–Feng shift characteristic invariance for transcendental meromorphic
functions of finite Nevanlinna order. -/
theorem lemma3_5_characteristic_isSmallError {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    IsSmallError f (fun r ↦ characteristic (fun z ↦ f (z + c)) ⊤ r - characteristic f ⊤ r) := by
  obtain ⟨E, hE, hbd⟩ := characteristic_shift_sub_hasFiniteLogMeasure hf_tr hf_ord c
  exact (isSmallError_def _ _).mpr ⟨E, hE.hasZeroUpperDensity, hbd⟩

/-- Small-error form of the Chiang–Feng forward shift proximity bound `m(r, f(· + c) / f) = S(r, f)`
for transcendental meromorphic functions of finite Nevanlinna order. -/
theorem lemma3_5_proximity_shift_div_isSmallError {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ f (z + c) / f z) ⊤ r) := by
  obtain ⟨E, hE, hbd⟩ := proximity_shift_div_hasFiniteLogMeasure hf_tr hf_ord c
  refine (isSmallError_def _ _).mpr ⟨E, hE.hasZeroUpperDensity, fun ε hε ↦ ?_⟩
  refine (hbd ε hε).mono fun r hr hrE ↦ ?_
  rw [abs_of_nonneg (proximity_nonneg (f := fun z ↦ f (z + c) / f z) (a := ⊤) r)]
  exact hr hrE

/-- Small-error form of the Chiang–Feng reciprocal shift proximity bound
`m(r, f / f(· + c)) = S(r, f)` for transcendental meromorphic functions of finite Nevanlinna
order. -/
theorem lemma3_5_proximity_div_shift_isSmallError {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hf_ord : IsFiniteNevanlinnaOrder f) (c : ℂ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ f z / f (z + c)) ⊤ r) := by
  obtain ⟨E, hE, hbd⟩ := proximity_div_shift_hasFiniteLogMeasure hf_tr hf_ord c
  refine (isSmallError_def _ _).mpr ⟨E, hE.hasZeroUpperDensity, fun ε hε ↦ ?_⟩
  refine (hbd ε hε).mono fun r hr hrE ↦ ?_
  rw [abs_of_nonneg (proximity_nonneg (f := fun z ↦ f z / f (z + c)) (a := ⊤) r)]
  exact hr hrE

/-- Milloux's inequality: for any transcendental meromorphic `f : ℂ → ℂ` and `k : ℕ`, there
exists `R : ℝ → ℝ` satisfying `|R r| ≤ ε * T(r, f)` eventually outside a measurable set
`E : Set ℝ` of finite Lebesgue measure (`volume E < ⊤`) for every `ε > 0`, such that eventually
`T(r, f) ≤ N̄(r, f) + N(r, 1 / f) + N(r, 1 / (f⁽ᵏ⁾ - 1)) - N(r, 1 / f⁽ᵏ⁺¹⁾) + R r`. -/
theorem lemma3_2 {f : ℂ → ℂ} (hf : IsTranscendental f) (k : ℕ) :
    ∃ R : ℝ → ℝ,
      (∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧
        ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |R r| ≤ ε * characteristic f ⊤ r) ∧
      ∀ᶠ r in atTop,
        characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + logCounting f 0 r +
            logCounting (fun z ↦ iteratedDeriv k f z - 1) 0 r -
            logCounting (iteratedDeriv (k + 1) f) 0 r + R r := by
  have hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0) :=
    fun h0 ↦ hf.not_eventuallyEq_codiscrete_const ⟨0, h0⟩
  obtain ⟨E, hEm, hEt, C, hC, hbd⟩ :=
    milloux_inequality_volume_lt_top hf.meromorphic hf0 k
      (hf.not_iteratedDeriv_eventuallyEq_zero (k + 1))
  let L : ℝ → ℝ := fun r ↦
    truncatedLogCounting f ⊤ r + logCounting f 0 r +
      logCounting (fun z ↦ iteratedDeriv k f z - 1) 0 r -
      logCounting (iteratedDeriv (k + 1) f) 0 r
  let R : ℝ → ℝ := fun r ↦ max 0 (characteristic f ⊤ r - L r)
  have hlim : Tendsto (fun r : ℝ ↦
      C * (posLog (characteristic f ⊤ r) + Real.log r + 1) / characteristic f ⊤ r)
      atTop (𝓝 0) := by
    have hlogT : Tendsto (fun r : ℝ ↦ posLog (characteristic f ⊤ r) / characteristic f ⊤ r)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      refine (h0.comp hf.tendsto_characteristic_top_atTop).congr' ?_
      filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop 1] with r hr1
      rw [Function.comp_apply, posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hr1)]
    have h1 : Tendsto (fun r : ℝ ↦ (1 : ℝ) / characteristic f ⊤ r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hf.tendsto_characteristic_top_atTop
    have hsum := ((hlogT.add ((isTranscendental_def f).mp hf).2.2).add h1).const_mul C
    simp only [add_zero, mul_zero] at hsum
    exact hsum.congr fun r ↦ by ring
  refine ⟨R, ⟨E, hEm, hEt, fun ε hε ↦ ?_⟩, Eventually.of_forall fun r ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ), ((isTranscendental_def f).mp hf).2.1,
      hlim.eventually (Iio_mem_nhds hε)] with r hr1 hTp hlt hrE
    have hR_nn : 0 ≤ R r := le_max_left 0 _
    have hR_le : R r ≤ C * (posLog (characteristic f ⊤ r) + Real.log r + 1) := by
      refine max_le (mul_nonneg hC (by
        linarith [posLog_nonneg (x := characteristic f ⊤ r), Real.log_nonneg hr1])) ?_
      have hmill := hbd hr1 hrE
      dsimp only [L]
      linarith
    rw [abs_of_nonneg hR_nn]
    exact hR_le.trans ((div_lt_iff₀ hTp).mp hlt).le
  · dsimp only [R, L]
    linarith [le_max_right 0 (characteristic f ⊤ r - L r)]

/-- Milloux's inequality (`IsSmallError` form): for any transcendental meromorphic `f : ℂ → ℂ`
and `k : ℕ`, there exists `R : ℝ → ℝ` with `IsSmallError f R` such that eventually
`T(r, f) ≤ N̄(r, f) + N(r, 1 / f) + N(r, 1 / (f⁽ᵏ⁾ - 1)) - N(r, 1 / f⁽ᵏ⁺¹⁾) + R r`. -/
theorem lemma3_2_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f) (k : ℕ) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + logCounting f 0 r +
            logCounting (fun z ↦ iteratedDeriv k f z - 1) 0 r -
            logCounting (iteratedDeriv (k + 1) f) 0 r + R r := by
  obtain ⟨R, ⟨E, _, hEt, hbd⟩, hev⟩ := lemma3_2 hf k
  exact ⟨R, (isSmallError_def f R).mpr ⟨E, hasZeroUpperDensity_of_measure_ne_top hEt.ne, hbd⟩,
    hev⟩

end PaperLemmas

/-! ### Section 2: Zero-Multiplicity and Counting-to-Infinitely-Many-Zeros Bridge -/

section ZeroMultiplicityBridge

/-- Codiscretely equal functions have the same zero multiplicity at every point of `ℂ`. -/
theorem zeroMultiplicity_congr_codiscrete {g₁ g₂ : ℂ → ℂ} (h : g₁ =ᶠ[codiscrete ℂ] g₂) (z : ℂ) :
    zeroMultiplicity g₁ z = zeroMultiplicity g₂ z := by
  rw [zeroMultiplicity_def, zeroMultiplicity_def, divisor_congr_codiscreteWithin h isOpen_univ]

/-- Scaling by a nonzero constant preserves zero multiplicity at every point of `ℂ`. -/
theorem zeroMultiplicity_const_mul {c : ℂ} (hc : c ≠ 0) (g : ℂ → ℂ) (z : ℂ) :
    zeroMultiplicity (fun w ↦ c * g w) z = zeroMultiplicity g z := by
  rw [zeroMultiplicity_def, zeroMultiplicity_def]
  change (divisor (fun w ↦ c • g w) univ z).toNat = (divisor g univ z).toNat
  rw [divisor_fun_const_smul hc]

/-- Scaling by a nonzero constant preserves `logCounting · 0`. -/
theorem logCounting_const_mul_zero {c : ℂ} (hc : c ≠ 0) (g : ℂ → ℂ) (r : ℝ) :
    logCounting (fun w ↦ c * g w) 0 r = logCounting g 0 r := by
  rw [logCounting_zero, logCounting_zero]
  change ((divisor (fun w ↦ c • g w) univ)⁺).logCounting r = ((divisor g univ)⁺).logCounting r
  rw [divisor_fun_const_smul hc]

/-- If `f` is transcendental meromorphic and `c * T(r, f) ≤ N(r, 1 / g)` frequently as
`r → +∞` for some `c > 0`, then `g` has infinitely many zeros in `ℂ`. -/
theorem infinite_zeroMultiplicity_of_frequently_le_logCounting {f g : ℂ → ℂ}
    (hf : IsTranscendental f) {c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ r : ℝ in atTop, c * characteristic f ⊤ r ≤ logCounting g 0 r) :
    {z : ℂ | 0 < zeroMultiplicity g z}.Infinite := by
  by_contra hnot
  have hfin : {z : ℂ | 0 < zeroMultiplicity g z}.Finite := Set.not_infinite.mp hnot
  have hsupp_eq : (divisor g univ)⁺.support = {z : ℂ | 0 < zeroMultiplicity g z} := by
    ext z
    rw [Function.mem_support, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
      Set.mem_ofPred_eq, zeroMultiplicity_def]
    omega
  have hO : logCounting g 0 =O[atTop] Real.log := by
    rw [logCounting_zero]
    exact Function.locallyFinsuppWithin.logCounting_isBigO_log_of_finite_support
      (hsupp_eq ▸ hfin)
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  have hlim : Tendsto (fun r : ℝ ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0) :=
    ((isTranscendental_def f).mp hf).2.2
  have hT_pos : ∀ᶠ r in atTop, 0 < characteristic f ⊤ r := ((isTranscendental_def f).mp hf).2.1
  have hsmall : ∀ᶠ r in atTop,
      Real.log r / characteristic f ⊤ r < c / (2 * C) := by
    have hd := hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < c / (2 * C)))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hT_pos, hd] with r hr1 hTp hdist
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Real.log_nonneg hr1) hTp.le)] at hdist
    exact hdist
  have hev : ∀ᶠ r in atTop, logCounting g 0 r < c * characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hT_pos, hC.bound, hsmall] with
      r hr1 hTp hbd hsm
    have hN_nn : 0 ≤ logCounting g 0 r := logCounting_nonneg hr1
    have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
    rw [Real.norm_of_nonneg hN_nn, Real.norm_of_nonneg hlog_nn] at hbd
    have hlog_lt : Real.log r < (c / (2 * C)) * characteristic f ⊤ r := (div_lt_iff₀ hTp).mp hsm
    have hC_lt : C * Real.log r < (c / 2) * characteristic f ⊤ r := by
      calc
        C * Real.log r < C * ((c / (2 * C)) * characteristic f ⊤ r) :=
          mul_lt_mul_of_pos_left hlog_lt hC_pos
        _ = (c / 2) * characteristic f ⊤ r := by field_simp [hC_pos.ne']
    have hhalf : (c / 2) * characteristic f ⊤ r < c * characteristic f ⊤ r := by nlinarith
    exact (hbd.trans_lt hC_lt).trans hhalf
  obtain ⟨r, hle, hlt⟩ := (hfreq.and_eventually hev).exists
  exact (hlt.trans_le hle).false

/-- If `f` is transcendental meromorphic and `c * T(r, f) ≤ N(r, 1 / g) + S(r, f)` eventually
for some `c > 0`, then `g` has infinitely many zeros in `ℂ`. -/
theorem infinite_zeroMultiplicity_of_isSmallError_le_logCounting {f g : ℂ → ℂ}
    (hf : IsTranscendental f) {R : ℝ → ℝ} (hR : IsSmallError f R) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ r : ℝ in atTop, c * characteristic f ⊤ r ≤ logCounting g 0 r + R r) :
    {z : ℂ | 0 < zeroMultiplicity g z}.Infinite := by
  obtain ⟨E, hE, hR_bd⟩ := (isSmallError_def f R).mp hR
  have hev : ∀ᶠ r in atTop, r ∉ E → (c / 2) * characteristic f ⊤ r ≤ logCounting g 0 r := by
    filter_upwards [hle, hR_bd (c / 2) (half_pos hc)] with r hr hbd hrE
    have hRle : R r ≤ (c / 2) * characteristic f ⊤ r := (le_abs_self (R r)).trans (hbd hrE)
    linarith
  have hfreq : ∃ᶠ r in atTop, (c / 2) * characteristic f ⊤ r ≤ logCounting g 0 r :=
    (hE.frequently_notMem.and_eventually hev).mono fun _ ⟨hrE, h⟩ ↦ h hrE
  exact infinite_zeroMultiplicity_of_frequently_le_logCounting hf (half_pos hc) hfreq

/-- If `f` is transcendental meromorphic and `c * T(r, f) ≤ N̄(r, 1 / g) + S(r, f)` eventually
for some `c > 0`, then `g` has infinitely many zeros in `ℂ`. -/
theorem infinite_zeroMultiplicity_of_isSmallError_le_truncatedLogCounting {f g : ℂ → ℂ}
    (hf : IsTranscendental f) {R : ℝ → ℝ} (hR : IsSmallError f R) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ r : ℝ in atTop,
      c * characteristic f ⊤ r ≤ truncatedLogCounting g 0 r + R r) :
    {z : ℂ | 0 < zeroMultiplicity g z}.Infinite := by
  refine infinite_zeroMultiplicity_of_isSmallError_le_logCounting hf hR hc ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hle] with r hr1 hr
  linarith [truncatedLogCounting_le (f := g) (a := (0 : WithTop ℂ)) hr1]

/-- Every small error term `IsSmallError f R` admits an exceptional set of zero logarithmic
density. -/
theorem hasZeroLogDensity_of_isSmallError {f : ℂ → ℂ} {R : ℝ → ℝ} (hR : IsSmallError f R) :
    ∃ E : Set ℝ, HasZeroLogDensity E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |R r| ≤ ε * characteristic f ⊤ r :=
  exists_hasZeroLogDensity_of_isSmallError hR

end ZeroMultiplicityBridge

/-! ### Section 3: Polynomial Roots, Transcendence Transfer, and Valiron Helpers -/

section PolynomialAndValiron

/-- If `Q.roots.toFinset.card + k ≤ Q.natDegree` with `1 ≤ k`, then `1 ≤ Q.natDegree` and
`Q ≠ 0`. -/
theorem natDegree_pos_of_roots_card_add_le {Q : Polynomial ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hq : Q.roots.toFinset.card + k ≤ Q.natDegree) : 1 ≤ Q.natDegree ∧ Q ≠ 0 := by
  have hdeg : 1 ≤ Q.natDegree := by omega
  exact ⟨hdeg, fun h0 ↦ by simp [h0] at hdeg⟩

/-- Over `ℂ`, the sum of root multiplicities over distinct roots of `Q` equals `Q.natDegree`. -/
theorem sum_rootMultiplicity_roots_toFinset {Q : Polynomial ℂ} :
    ∑ α ∈ Q.roots.toFinset, Q.rootMultiplicity α = Q.natDegree := by
  classical
  calc
    ∑ α ∈ Q.roots.toFinset, Q.rootMultiplicity α = ∑ α ∈ Q.roots.toFinset, Q.roots.count α :=
      Finset.sum_congr rfl fun α _ ↦ (Q.count_roots (a := α)).symm
    _ = Q.roots.card := Multiset.toFinset_sum_count_eq Q.roots
    _ = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree

/-- Postcomposing a transcendental meromorphic function with a polynomial of positive degree yields
a transcendental meromorphic function. -/
theorem isTranscendental_polynomial_comp {f : ℂ → ℂ} (hf : IsTranscendental f)
    {Q : Polynomial ℂ} (hQ_deg : 1 ≤ Q.natDegree) :
    IsTranscendental (fun z ↦ Q.eval (f z)) := by
  have hQ : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_deg
  have hQm : Meromorphic (fun z ↦ Q.eval (f z)) := meromorphic_polynomial_comp Q hf.meromorphic
  obtain ⟨C, _, hC⟩ := exists_abs_characteristic_polynomial_comp_sub_le hQ hf.meromorphic
  have hq1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) := by exact_mod_cast hQ_deg
  have hhalf : ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ r / 2 ≤ characteristic (fun z ↦ Q.eval (f z)) ⊤ r := by
    filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * C + 2)] with
      r hr
    have hdiff := (abs_le.mp (hC r)).1
    have hT0 : 0 ≤ characteristic f ⊤ r := by linarith
    nlinarith
  rw [isTranscendental_def]
  refine ⟨hQm, by filter_upwards [((isTranscendental_def f).mp hf).2.1, hhalf] with r hT hle
                  linarith, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((isTranscendental_def f).mp hf).2.2.const_mul 2) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ), ((isTranscendental_def f).mp hf).2.1, hhalf] with
      r hr1 hT hle
    exact div_nonneg (Real.log_nonneg hr1) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), ((isTranscendental_def f).mp hf).2.1, hhalf] with
      r hr1 hT hle
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hle).trans_eq
      (by field_simp [hT.ne'])

/-- If `c * T(r, f) ≤ T(r, g) + R r` eventually with `0 < c` and `R = S(r, f)`, then every
`S = S(r, f)` is also `S(r, g)`. -/
theorem isSmallError_of_le_characteristic {f g : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    {R : ℝ → ℝ} (hR : IsSmallError f R)
    (hle : ∀ᶠ r in atTop, c * characteristic f ⊤ r ≤ characteristic g ⊤ r + R r)
    {S : ℝ → ℝ} (hS : IsSmallError f S) :
    IsSmallError g S := by
  obtain ⟨E₁, hE₁, hR_bd⟩ := (isSmallError_def f R).mp hR
  obtain ⟨E₂, hE₂, hS_bd⟩ := (isSmallError_def f S).mp hS
  refine (isSmallError_def g S).mpr ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [hle, hR_bd (c / 2) (half_pos hc), hS_bd (ε * c / 2) (by positivity)] with
    r hle_r hRr hSr hrE
  have hrE₁ : r ∉ E₁ := fun h ↦ hrE (Or.inl h)
  have hrE₂ : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
  have hR_le : R r ≤ (c / 2) * characteristic f ⊤ r := (le_abs_self (R r)).trans (hRr hrE₁)
  have hTf_le : (c / 2) * characteristic f ⊤ r ≤ characteristic g ⊤ r := by linarith
  have hmul := mul_le_mul_of_nonneg_left hTf_le hε.le
  have heq : ε * ((c / 2) * characteristic f ⊤ r) = (ε * c / 2) * characteristic f ⊤ r := by ring
  linarith [hSr hrE₂]

/-- If `T(r, g) ≤ M * T(r, f) + R r` eventually with `0 ≤ M` and `R = S(r, f)`, then every
`S = S(r, g)` is also `S(r, f)`. -/
theorem isSmallError_of_characteristic_le {f g : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    {R : ℝ → ℝ} (hR : IsSmallError f R)
    (hle : ∀ᶠ r in atTop, characteristic g ⊤ r ≤ M * characteristic f ⊤ r + R r)
    {S : ℝ → ℝ} (hS : IsSmallError g S) :
    IsSmallError f S := by
  obtain ⟨E₁, hE₁, hR_bd⟩ := (isSmallError_def f R).mp hR
  obtain ⟨E₂, hE₂, hS_bd⟩ := (isSmallError_def g S).mp hS
  have hM1 : 0 < M + 1 := by linarith
  refine (isSmallError_def f S).mpr ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [hle, hR_bd 1 zero_lt_one, hS_bd (ε / (M + 1)) (div_pos hε hM1)] with
    r hle_r hRr hSr hrE
  have hrE₁ : r ∉ E₁ := fun h ↦ hrE (Or.inl h)
  have hrE₂ : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
  have hR_le : R r ≤ characteristic f ⊤ r := by
    have h1 := (le_abs_self (R r)).trans (hRr hrE₁)
    linarith
  have hTg_le : characteristic g ⊤ r ≤ (M + 1) * characteristic f ⊤ r := by linarith
  have hmul := mul_le_mul_of_nonneg_left hTg_le (div_pos hε hM1).le
  rw [← mul_assoc, div_mul_cancel₀ _ hM1.ne'] at hmul
  exact (hSr hrE₂).trans hmul

/-- If `f` is transcendental meromorphic, `g` is meromorphic, and `T(r, g) ≤ M * T(r, f) + R r`
eventually with `R = S(r, f)`, then `m(r, logDeriv g) = S(r, f)`. -/
theorem isSmallError_proximity_logDeriv_of_characteristic_le {f g : ℂ → ℂ}
    (hf : IsTranscendental f) (hg : Meromorphic g) {M : ℝ}
    {R : ℝ → ℝ} (hR : IsSmallError f R)
    (hle : ∀ᶠ r in atTop, characteristic g ⊤ r ≤ M * characteristic f ⊤ r + R r) :
    IsSmallError f (fun r ↦ proximity (logDeriv g) ⊤ r) := by
  obtain ⟨E₁, _, _, hEt₁, C, hC, hbd⟩ := exists_measurableSet_volume_lt_top_proximity_logDeriv_le hg
  obtain ⟨E₂, hE₂, hR_bd⟩ := (isSmallError_def f R).mp hR
  have hE₁ : HasZeroUpperDensity E₁ := hasZeroUpperDensity_of_measure_ne_top hEt₁.ne
  set K : ℝ := 1 + posLog (M + 1)
  have hlim : Tendsto (fun r : ℝ ↦
      C * (posLog (characteristic f ⊤ r) + Real.log r + K) / characteristic f ⊤ r)
      atTop (𝓝 0) := by
    have hlogT : Tendsto (fun r : ℝ ↦ posLog (characteristic f ⊤ r) / characteristic f ⊤ r)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      refine (h0.comp hf.tendsto_characteristic_top_atTop).congr' ?_
      filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop 1] with r hr1
      rw [Function.comp_apply, posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hr1)]
    have hK : Tendsto (fun r : ℝ ↦ K / characteristic f ⊤ r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hf.tendsto_characteristic_top_atTop
    have hsum := ((hlogT.add ((isTranscendental_def f).mp hf).2.2).add hK).const_mul C
    simp only [add_zero, mul_zero] at hsum
    exact hsum.congr fun r ↦ by ring
  refine (isSmallError_def f _).mpr ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), ((isTranscendental_def f).mp hf).2.1, hle,
    hR_bd 1 zero_lt_one, hlim.eventually (Iio_mem_nhds hε)] with r hr1 hTp hle_r hRr hlt hrE
  have hrE₁ : r ∉ E₁ := fun h ↦ hrE (Or.inl h)
  have hrE₂ : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
  have hR_le : R r ≤ characteristic f ⊤ r := by
    have h1 := (le_abs_self (R r)).trans (hRr hrE₂)
    linarith
  have hTg_le : characteristic g ⊤ r ≤ (M + 1) * characteristic f ⊤ r := by linarith
  have hpl_g : posLog (characteristic g ⊤ r) ≤
      posLog (M + 1) + posLog (characteristic f ⊤ r) := by
    have h1 := posLog_le_posLog (neg_one_lt_zero.le.trans (characteristic_nonneg hr1)) hTg_le
    exact h1.trans posLog_mul
  have hp_le : proximity (logDeriv g) ⊤ r ≤
      C * (posLog (characteristic f ⊤ r) + Real.log r + K) := by
    have h1 := (hbd hr1 hrE₁).1
    have hC_nn : 0 ≤ C := by linarith
    calc
      proximity (logDeriv g) ⊤ r ≤ C * (posLog (characteristic g ⊤ r) + Real.log r + 1) := h1
      _ ≤ C * (posLog (characteristic f ⊤ r) + Real.log r + K) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_nn
          dsimp only [K]; linarith
  rw [abs_of_nonneg (proximity_nonneg r)]
  exact hp_le.trans ((div_lt_iff₀ hTp).mp hlt).le

private lemma meromorphicOrderAt_polynomial_comp_of_lt_zero {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) (hord : meromorphicOrderAt f z < 0) :
    meromorphicOrderAt (fun w ↦ Q.eval (f w)) z = Q.natDegree • meromorphicOrderAt f z := by
  have hsplit := IsAlgClosed.splits Q
  have hfun : (fun w ↦ Q.eval (f w)) =
      Q.leadingCoeff • (Q.roots.map fun α : ℂ ↦ fun w ↦ f w - α).prod := by
    ext w
    rw [hsplit.eval_eq_prod_roots, Pi.smul_apply, smul_eq_mul, Pi.multiset_prod_apply,
      Multiset.map_map]
    rfl
  rw [hfun,
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (Polynomial.leadingCoeff_ne_zero.mpr hQ),
    meromorphicOrderAt_multisetProd (fun α _ ↦ hf.fun_sub (MeromorphicAt.const α z))]
  have hsub_ord : ∀ α : ℂ, meromorphicOrderAt (fun w ↦ f w - α) z = meromorphicOrderAt f z := by
    intro α
    rw [show (fun w ↦ f w - α) = f + fun _ ↦ -α from funext fun w ↦ sub_eq_add_neg _ _]
    exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-α) z)
      (hord.trans_le analyticAt_const.meromorphicOrderAt_nonneg)
  have hmap : Q.roots.map (fun α : ℂ ↦ meromorphicOrderAt (fun w ↦ f w - α) z) =
      Multiset.replicate Q.natDegree (meromorphicOrderAt f z) := by
    rw [← (IsAlgClosed.card_roots_eq_natDegree : Q.roots.card = Q.natDegree), ← Multiset.map_const]
    exact Multiset.map_congr rfl fun α _ ↦ hsub_ord α
  rw [hmap, Multiset.sum_replicate]

/-- For a polynomial `Q` of degree at least `1` and meromorphic `f`, the truncated pole counting
function of `Q ∘ f` equals that of `f`. -/
theorem truncatedLogCounting_polynomial_comp_top_eq {Q : Polynomial ℂ} (hQ_deg : 1 ≤ Q.natDegree)
    {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    truncatedLogCounting (fun z ↦ Q.eval (f z)) ⊤ r = truncatedLogCounting f ⊤ r := by
  have hQ : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_deg
  have hQf : Meromorphic (fun z ↦ Q.eval (f z)) := meromorphic_polynomial_comp Q hf
  have htr : (divisor (fun z ↦ Q.eval (f z)) univ)⁻.truncate₁ = (divisor f univ)⁻.truncate₁ := by
    ext z
    simp only [Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.negPart_apply]
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
    · have hQord := meromorphicOrderAt_polynomial_comp_of_lt_zero hQ (hf z) hneg
      lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
      have hn_neg : n < 0 := by simpa [← hn] using hneg
      have hQord' : meromorphicOrderAt (fun w ↦ Q.eval (f w)) z =
          ((Q.natDegree * n : ℤ) : WithTop ℤ) := by
        rw [hQord]; norm_cast
      have hdiv_f : divisor f univ z = n := by
        rw [divisor_apply hf.meromorphicOn (mem_univ z), ← hn]; rfl
      have hdiv_Qf : divisor (fun w ↦ Q.eval (f w)) univ z = Q.natDegree * n := by
        rw [divisor_apply hQf.meromorphicOn (mem_univ z), hQord']; rfl
      rw [hdiv_f, hdiv_Qf, negPart_def, negPart_def]
      have hpos1 : 1 ≤ -n := by omega
      have hpos2 : 1 ≤ -(Q.natDegree * n) := by nlinarith
      omega
    · obtain ⟨g, hg_an, hfg⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp hnn
      have hQnn : 0 ≤ meromorphicOrderAt (fun w ↦ Q.eval (f w)) z := by
        rw [meromorphicOrderAt_congr (hfg.mono fun _ hw ↦ congr_arg Q.eval hw)]
        exact (hg_an.aeval_polynomial Q).meromorphicOrderAt_nonneg
      have hdiv_f : 0 ≤ divisor f univ z := by
        rw [divisor_apply hf.meromorphicOn (mem_univ z)]
        exact WithTop.untop₀_nonneg.mpr hnn
      have hdiv_Qf : 0 ≤ divisor (fun w ↦ Q.eval (f w)) univ z := by
        rw [divisor_apply hQf.meromorphicOn (mem_univ z)]
        exact WithTop.untop₀_nonneg.mpr hQnn
      rw [negPart_eq_zero.mpr hdiv_Qf, negPart_eq_zero.mpr hdiv_f]
  simp only [truncatedLogCounting_top, htr]

/-- For a nonzero polynomial `Q` and meromorphic `f`, the truncated zero counting function of
`Q ∘ f` at radius `1 ≤ r` is bounded above by the sum of truncated `α`-counting functions of `f`
over the distinct roots `α` of `Q`. -/
theorem truncatedLogCounting_polynomial_comp_zero_le {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    {f : ℂ → ℂ} (hf : Meromorphic f) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (fun z ↦ Q.eval (f z)) 0 r ≤
      ∑ α ∈ Q.roots.toFinset, truncatedLogCounting f α r := by
  classical
  have hQf : Meromorphic (fun z ↦ Q.eval (f z)) := meromorphic_polynomial_comp Q hf
  have hdiv : (divisor (fun z ↦ Q.eval (f z)) univ)⁺.truncate₁ ≤
      ∑ α ∈ Q.roots.toFinset, (divisor (fun z ↦ f z - α) univ)⁺.truncate₁ := by
    intro z
    simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
      Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.posPart_apply]
    have hrhs_nn : ∀ α ∈ Q.roots.toFinset,
        (0 : ℤ) ≤ min ((divisor (fun z ↦ f z - α) univ z)⁺) 1 := fun α _ ↦
      le_min (posPart_nonneg _) zero_le_one
    have hzero_le_rhs : (0 : ℤ) ≤
        ∑ α ∈ Q.roots.toFinset, min ((divisor (fun z ↦ f z - α) univ z)⁺) 1 :=
      Finset.sum_nonneg hrhs_nn
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
    · have hQord := meromorphicOrderAt_polynomial_comp_of_lt_zero hQ (hf z) hneg
      lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
      have hn_neg : n < 0 := by simpa [← hn] using hneg
      have hQord' : meromorphicOrderAt (fun w ↦ Q.eval (f w)) z =
          ((Q.natDegree * n : ℤ) : WithTop ℤ) := by
        rw [hQord]; norm_cast
      have hdiv_Qf : divisor (fun w ↦ Q.eval (f w)) univ z ≤ 0 := by
        rw [divisor_apply hQf.meromorphicOn (mem_univ z), hQord', WithTop.untop₀_coe]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn_neg.le
      rw [posPart_eq_zero.mpr hdiv_Qf, min_eq_left zero_le_one]
      exact hzero_le_rhs
    · by_cases htop : meromorphicOrderAt (fun w ↦ Q.eval (f w)) z = ⊤
      · have hdiv_Qf : divisor (fun w ↦ Q.eval (f w)) univ z = 0 := by
          rw [divisor_apply hQf.meromorphicOn (mem_univ z), htop, WithTop.untop₀_top]
        rw [hdiv_Qf, posPart_zero, min_eq_left zero_le_one]
        exact hzero_le_rhs
      · obtain ⟨g, hg_an, hfg⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp hnn
        have hQord_eq : meromorphicOrderAt (fun w ↦ Q.eval (f w)) z =
            meromorphicOrderAt (fun w ↦ Q.eval (g w)) z :=
          meromorphicOrderAt_congr (hfg.mono fun _ hw ↦ congr_arg Q.eval hw)
        by_cases hQg : Q.eval (g z) = 0
        · set α₀ : ℂ := g z
          have hα₀ : α₀ ∈ Q.roots.toFinset :=
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hQg)
          have hsub_ntop : meromorphicOrderAt (fun w ↦ f w - α₀) z ≠ ⊤ := by
            intro hsub_top
            have hfg_sub : (fun w ↦ f w - α₀) =ᶠ[𝓝[≠] z] (fun w ↦ g w - α₀) :=
              hfg.mono fun w hw ↦ by simp [hw]
            have hgf : ∀ᶠ w in 𝓝[≠] z, g w - α₀ = 0 := by
              rw [← meromorphicOrderAt_eq_top_iff, ← meromorphicOrderAt_congr hfg_sub]
              exact hsub_top
            have hQ0 : ∀ᶠ w in 𝓝[≠] z, Q.eval (g w) = 0 :=
              hgf.mono fun w hw ↦ by
                have hgw : g w = α₀ := sub_eq_zero.mp hw
                simp [hgw, α₀, hQg]
            exact htop (hQord_eq.trans (meromorphicOrderAt_eq_top_iff.mpr hQ0))
          have hsub_pos : 0 < meromorphicOrderAt (fun w ↦ f w - α₀) z := by
            have hfg_sub : (fun w ↦ f w - α₀) =ᶠ[𝓝[≠] z] (fun w ↦ g w - α₀) :=
              hfg.mono fun w hw ↦ by simp [hw]
            rw [meromorphicOrderAt_congr hfg_sub]
            have han_sub : AnalyticAt ℂ (fun w ↦ g w - α₀) z := hg_an.sub analyticAt_const
            have h0 : g z - α₀ = 0 := sub_self α₀
            rw [← tendsto_zero_iff_meromorphicOrderAt_pos han_sub.meromorphicAt]
            simpa [h0] using han_sub.continuousAt.continuousWithinAt.tendsto
          have hdiv_sub : 1 ≤ divisor (fun w ↦ f w - α₀) univ z := by
            rw [divisor_apply (hf.fun_sub (Meromorphic.const α₀)).meromorphicOn (mem_univ z)]
            lift meromorphicOrderAt (fun w ↦ f w - α₀) z to ℤ using hsub_ntop with m hm
            have hm0 : 0 < m := by simpa [← hm] using hsub_pos
            rw [WithTop.untop₀_coe]
            omega
          have hmin_sub : min ((divisor (fun w ↦ f w - α₀) univ z)⁺) 1 = 1 := by
            rw [posPart_def]; omega
          have h1_le_rhs : (1 : ℤ) ≤
              ∑ α ∈ Q.roots.toFinset, min ((divisor (fun w ↦ f w - α) univ z)⁺) 1 := by
            calc
              (1 : ℤ) = min ((divisor (fun w ↦ f w - α₀) univ z)⁺) 1 := hmin_sub.symm
              _ ≤ ∑ α ∈ Q.roots.toFinset, min ((divisor (fun w ↦ f w - α) univ z)⁺) 1 :=
                  Finset.single_le_sum hrhs_nn hα₀
          exact (min_le_right _ 1).trans h1_le_rhs
        · have hQan : AnalyticAt ℂ (fun w ↦ Q.eval (g w)) z := hg_an.aeval_polynomial Q
          have hQ0 : meromorphicOrderAt (fun w ↦ Q.eval (g w)) z = 0 := by
            rw [hQan.meromorphicOrderAt_eq, hQan.analyticOrderAt_eq_zero.mpr hQg]; simp
          have hdiv_Qf : divisor (fun w ↦ Q.eval (f w)) univ z = 0 := by
            rw [divisor_apply hQf.meromorphicOn (mem_univ z), hQord_eq, hQ0]; simp
          rw [hdiv_Qf, posPart_zero, min_eq_left zero_le_one]
          exact hzero_le_rhs
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  rw [map_sum] at hle
  simpa only [Finset.sum_apply, truncatedLogCounting_zero, truncatedLogCounting_coe] using hle

/-- First Main Theorem bound for `logCounting f α r` at a finite point `α : ℂ`. -/
theorem exists_logCounting_coe_le_characteristic {f : ℂ → ℂ} (hf : Meromorphic f) (α : ℂ) :
    ∃ C ≥ 0, ∀ r : ℝ, logCounting f α r ≤ characteristic f ⊤ r + C := by
  let g : ℂ → ℂ := fun w ↦ f w - α
  have hg : Meromorphic g := hf.fun_sub (Meromorphic.const α)
  set C₁ : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  set C₂ : ℝ := Real.posLog ‖α‖ + Real.log 2
  refine ⟨C₁ + C₂, add_nonneg ((abs_nonneg _).trans (le_max_left _ _))
    (add_nonneg Real.posLog_nonneg (Real.log_nonneg one_le_two)), fun r ↦ ?_⟩
  have h1 : logCounting f α r ≤ characteristic g⁻¹ ⊤ r := by
    rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]
    have hp : 0 ≤ proximity g⁻¹ ⊤ r := proximity_nonneg r
    change logCounting g⁻¹ ⊤ r ≤ proximity g⁻¹ ⊤ r + logCounting g⁻¹ ⊤ r
    linarith
  have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le hg (R := r))).1
  have h3 := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le hf (a₀ := α) (r := r))).1
  change -C₂ ≤ characteristic f ⊤ r - characteristic g ⊤ r at h3
  change -C₁ ≤ characteristic g ⊤ r - characteristic g⁻¹ ⊤ r at h2
  linarith

/-- First Main Theorem bound for `truncatedLogCounting f α r` at a finite point `α : ℂ` for
`1 ≤ r`. -/
theorem exists_truncatedLogCounting_coe_le_characteristic {f : ℂ → ℂ} (hf : Meromorphic f)
    (α : ℂ) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 1 ≤ r → truncatedLogCounting f α r ≤ characteristic f ⊤ r + C := by
  obtain ⟨C, hC0, hC⟩ := exists_logCounting_coe_le_characteristic hf α
  exact ⟨C, hC0, fun {r} hr1 ↦ (truncatedLogCounting_le (f := f) (a := α) hr1).trans (hC r)⟩

/-- First Main Theorem bound for a finite sum of truncated counting functions `∑ α ∈ s, N̄(r, α, f)`
for `1 ≤ r`. -/
theorem exists_truncatedLogCounting_finset_sum_le_mul_characteristic {f : ℂ → ℂ}
    (hf : Meromorphic f) (s : Finset ℂ) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 1 ≤ r →
      ∑ α ∈ s, truncatedLogCounting f α r ≤ (s.card : ℝ) * characteristic f ⊤ r + C := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, le_rfl, fun {r} _ ↦ by simp⟩
  | insert a t ha ih =>
    obtain ⟨C₁, hC₁, hbd₁⟩ := exists_truncatedLogCounting_coe_le_characteristic hf a
    obtain ⟨C₂, hC₂, hbd₂⟩ := ih
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {r} hr1 ↦ ?_⟩
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    linarith [hbd₁ hr1, hbd₂ hr1]

/-- Valiron's polynomial characteristic bound: for a nonzero polynomial `Q` and meromorphic `f`,
`characteristic (Q ∘ f) ⊤ r` differs from `Q.natDegree * characteristic f ⊤ r` by a uniform
constant. -/
theorem characteristic_polynomial_comp_sub_bdd {Q : Polynomial ℂ} (hQ : Q ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) :
    ∃ C ≥ 0, ∀ r : ℝ,
      |characteristic (fun z ↦ Q.eval (f z)) ⊤ r - (Q.natDegree : ℝ) * characteristic f ⊤ r| ≤
        C :=
  exists_abs_characteristic_polynomial_comp_sub_le hQ hf

end PolynomialAndValiron

/-! ### Section 4: Log-Derivative Divisor and Constancy Helpers -/

section LogDerivAndConstancy

/-- At a point where `g` is meromorphic of order `0`, `logDeriv g` has nonnegative order. -/
theorem meromorphicOrderAt_logDeriv_nonneg_of_eq_zero {g : ℂ → ℂ} (hg : Meromorphic g)
    {z : ℂ} (hord : meromorphicOrderAt g z = 0) :
    0 ≤ meromorphicOrderAt (logDeriv g) z :=
  meromorphicOrderAt_logDeriv_nonneg (hg z) hord

/-- At a zero or pole of `g` of finite nonzero order `m`, `logDeriv g` has a simple pole
(`meromorphicOrderAt = -1`). -/
theorem meromorphicOrderAt_logDeriv_eq_neg_one_of_ne_zero {g : ℂ → ℂ}
    {z : ℂ} {m : ℤ} (hm : m ≠ 0) (hord : meromorphicOrderAt g z = (m : WithTop ℤ)) :
    meromorphicOrderAt (logDeriv g) z = (-1 : WithTop ℤ) :=
  meromorphicOrderAt_logDeriv_eq_neg_one
    (by rw [hord]; exact WithTop.coe_ne_zero.mpr hm)
    (by rw [hord]; exact WithTop.coe_ne_top)

/-- Global pole-divisor bound for `logDeriv g`: when `g` has finite meromorphic order everywhere,
every pole of `logDeriv g` is simple and occurs only at zeros or poles of `g`. -/
theorem divisor_logDeriv_negPart_le {g : ℂ → ℂ} (hg : Meromorphic g)
    (hntop : ∀ z, meromorphicOrderAt g z ≠ ⊤) :
    (divisor (logDeriv g) univ)⁻ ≤ (divisor g univ)⁺.truncate₁ + (divisor g univ)⁻.truncate₁ := by
  intro z
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.truncate_apply,
    Function.locallyFinsuppWithin.posPart_apply]
  lift meromorphicOrderAt g z to ℤ using hntop z with m hm
  by_cases hm0 : m = 0
  · have hord0 : meromorphicOrderAt g z = 0 := by rw [← hm, hm0]; rfl
    have hnn : 0 ≤ meromorphicOrderAt (logDeriv g) z :=
      meromorphicOrderAt_logDeriv_nonneg_of_eq_zero hg hord0
    have hdiv_nn : 0 ≤ divisor (logDeriv g) univ z := by
      rw [divisor_apply hg.logDeriv.meromorphicOn (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr hnn
    rw [negPart_eq_zero.mpr hdiv_nn]
    exact add_nonneg (le_min (posPart_nonneg _) zero_le_one) (le_min (negPart_nonneg _) zero_le_one)
  · have hord_ld : meromorphicOrderAt (logDeriv g) z = (-1 : WithTop ℤ) :=
      meromorphicOrderAt_logDeriv_eq_neg_one_of_ne_zero hm0 hm.symm
    have hdiv_ld : divisor (logDeriv g) univ z = -1 := by
      rw [divisor_apply hg.logDeriv.meromorphicOn (mem_univ z), hord_ld]; rfl
    have hdiv_g : divisor g univ z = m := by
      rw [divisor_apply hg.meromorphicOn (mem_univ z), ← hm]; rfl
    rw [hdiv_ld, hdiv_g, negPart_def, posPart_def, negPart_def]
    omega

/-- A meromorphic function `g : ℂ → ℂ` with `deriv g =ᶠ[codiscrete ℂ] 0` agrees codiscretely with
a constant. -/
theorem exists_eventuallyEq_const_of_deriv_eventuallyEq_zero {g : ℂ → ℂ} (hg : Meromorphic g)
    (hd : deriv g =ᶠ[codiscrete ℂ] 0) :
    ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  have hnn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt g z := fun z ↦ by
    by_contra! hneg
    lift meromorphicOrderAt g z to ℤ using hneg.ne_top with n hn
    have hn_neg : n < 0 := by simpa [← hn] using hneg
    have hord_d : meromorphicOrderAt (deriv g) z = ((n - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn_neg.ne) hn.symm
    have hd_nhds : deriv g =ᶠ[𝓝[≠] z] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hd z
    have hord_top : meromorphicOrderAt (deriv g) z = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr hd_nhds
    rw [hord_top] at hord_d
    exact WithTop.top_ne_coe hord_d
  set g₀ := toMeromorphicNFOn g univ
  have hg_eq : g =ᶠ[codiscrete ℂ] g₀ := toMeromorphicNFOn_eqOn_codiscrete hg.meromorphicOn
  have hg₀_nf : MeromorphicNFOn g₀ univ := meromorphicNFOn_toMeromorphicNFOn g univ
  have hg₀_an : ∀ z : ℂ, AnalyticAt ℂ g₀ z := fun z ↦ by
    rw [← (hg₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hg.meromorphicOn (mem_univ z)]
    exact hnn z
  have hg₀_diff : Differentiable ℂ g₀ := fun z ↦ (hg₀_an z).differentiableAt
  have hderiv_diff : Differentiable ℂ (deriv g₀) := fun z ↦ (hg₀_an z).deriv.differentiableAt
  have hd_eq : deriv g₀ =ᶠ[codiscrete ℂ] 0 := by
    have h1 := (hg₀_nf.meromorphicOn.deriv_eventuallyEq_codiscreteWithin hg.meromorphicOn
      hg_eq.symm)
    exact h1.trans hd
  have hderiv_zero : ∀ z : ℂ, deriv g₀ z = 0 := fun z ↦ by
    have hlim1 : Tendsto (deriv g₀) (𝓝[≠] z) (𝓝 (deriv g₀ z)) :=
      (hderiv_diff z).continuousAt.continuousWithinAt.tendsto
    have hlim2 : Tendsto (deriv g₀) (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (mem_codiscrete_iff_forall_mem_nhdsNE.mp hd_eq.symm z)
    exact tendsto_nhds_unique hlim1 hlim2
  have hconst := is_const_of_deriv_eq_zero hg₀_diff hderiv_zero
  exact ⟨g₀ 0, hg_eq.mono fun z hz ↦ hz.trans (hconst z 0)⟩

/-- If two meromorphic functions `u, v : ℂ → ℂ` are not codiscretely zero and satisfy
`logDeriv u =ᶠ[codiscrete ℂ] logDeriv v`, then `u =ᶠ[codiscrete ℂ] fun z ↦ c * v z` for some
nonzero constant `c : ℂ`. -/
theorem exists_eventuallyEq_const_mul_of_logDeriv_eq {u v : ℂ → ℂ}
    (hu : Meromorphic u) (hv : Meromorphic v)
    (hu0 : ¬ (u =ᶠ[codiscrete ℂ] 0)) (hv0 : ¬ (v =ᶠ[codiscrete ℂ] 0))
    (hlog : logDeriv u =ᶠ[codiscrete ℂ] logDeriv v) :
    ∃ c : ℂ, c ≠ 0 ∧ u =ᶠ[codiscrete ℂ] fun z ↦ c * v z := by
  have hunt : ∀ z, meromorphicOrderAt u z ≠ ⊤ := fun z hz ↦
    hu0 (hu.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, hz⟩)
  have hvnt : ∀ z, meromorphicOrderAt v z ≠ ⊤ := fun z hz ↦
    hv0 (hv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, hz⟩)
  have hu_an : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ u z :=
    hu.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hv_an : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ v z :=
    hv.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hu_ne : ∀ᶠ z in codiscrete ℂ, u z ≠ 0 :=
    hu.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hunt z
  have hv_ne : ∀ᶠ z in codiscrete ℂ, v z ≠ 0 :=
    hv.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hvnt z
  let g : ℂ → ℂ := fun z ↦ u z / v z
  have hg : Meromorphic g := hu.div hv
  have hdg0 : deriv g =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hu_an, hv_an, hu_ne, hv_ne, hlog] with z hua hva huz hvz hlogz
    have hdg : deriv g z = (deriv u z * v z - u z * deriv v z) / v z ^ 2 :=
      deriv_fun_div hua.differentiableAt hva.differentiableAt hvz
    rw [logDeriv_apply, logDeriv_apply] at hlogz
    have hcross : deriv u z * v z = u z * deriv v z := by
      calc
        deriv u z * v z = (deriv u z / u z) * (u z * v z) := by field_simp [huz]
        _ = (deriv v z / v z) * (u z * v z) := by rw [hlogz]
        _ = u z * deriv v z := by field_simp [hvz]
    rw [Pi.zero_apply, hdg, hcross, sub_self, zero_div]
  obtain ⟨c, hc_eq⟩ := exists_eventuallyEq_const_of_deriv_eventuallyEq_zero hg hdg0
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    have hbot : ∀ᶠ _ : ℂ in codiscrete ℂ, False := by
      filter_upwards [hc_eq, hu_ne, hv_ne] with z hcz huz hvz
      exact huz (by simpa [g, hvz] using hcz)
    exact (Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp hbot (0 : ℂ))).elim
      fun _ hf ↦ hf
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hc_eq, hv_ne] with z hcz hvz
  exact (div_eq_iff hvz).mp hcz

end LogDerivAndConstancy

end Papers.arxiv_2003_08846
