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

public import PaperLib.Analysis.Nevanlinna.Counting

import Papers.arxiv_2003_08846.Prelims
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Examples, Non-Vacuity Witnesses, and Formalization-Notes Counterexamples

Concrete examples, intended-domain non-vacuity checks, and counterexamples supporting the
formalization of Ta Thi Hoai An and Nguyen Viet Phuong, *A note on Hayman's conjecture*
(`arXiv:2003.08846v1`):

1. **Eremenko–Langley counterexample** (`eremenkoLangleyFn`, `eremenkoLangleyDiff`): the entire
   transcendental function `f(z) = 1 + exp (-z ^ 2)` and the linear differential polynomial
   `L[f] = f'' + 2 z f' + 3 f = 3 + exp (-z ^ 2)` satisfy `f z ≠ 1` and `L[f] z ≠ 3` everywhere,
   demonstrating that Hayman's alternative fails for general linear differential polynomials.
2. **Intended-domain non-vacuity**: `recipExpSubOne z := (Complex.exp z - 1)⁻¹` is a genuine
   meromorphic-with-poles transcendental function of finite Nevanlinna order with simple poles at
   `2 π i k` for every `k : ℤ`; together with the entire witness `Complex.exp`, we verify joint
   satisfiability of every hypothesis bundle of the main results.
3. **Counterexamples supporting `README.md` (`## Formalization Notes`)**:
   - For `P(z) = z` and `Q(z) = -a z ^ n + b` with `a, b ≠ 0` and `n ≥ 1`, `Q` is separable with
     `n` distinct roots, so `Q.natDegree < 2 * P.natDegree + Q.roots.toFinset.card + 2`.
   - For `P(z) = z ^ 7`, `Q(z) = z`, `f = exp`, `α ≡ 1`, `c₁ = 2 π i`, `c₂ = -1`, all un-repaired
     hypotheses of the difference product theorem hold while `f (z + c₁) + c₂ f z ≡ 0` and the
     zero set is empty.
   - Four counterexamples (`erratum3_infinite_order_counterexample`,
     `erratum3_periodic_counterexample`, `erratum3_alpha_cancel_counterexample`,
     `erratum3_negative_s_counterexample`) showing the necessity of finite Nevanlinna order,
     non-periodicity `f(· + c) - f ≠ 0` when `s ≠ 0`, non-cancellation `α + a ≠ 0`, and `s ≥ 0`.

## Main declarations

In `namespace Papers.arxiv_2003_08846`:

* `eremenkoLangleyFn`, `eremenkoLangleyFn_def`, `eremenkoLangleyFn_apply`,
  `differentiable_eremenkoLangleyFn`, `meromorphic_eremenkoLangleyFn`,
  `isTranscendental_eremenkoLangleyFn`, `eremenkoLangleyDiff`, `eremenkoLangleyDiff_def`,
  `eremenkoLangleyDiff_apply`, `eremenkoLangleyDiff_eq`, `eremenkoLangleyFn_ne_one`,
  `eremenkoLangleyDiff_ne_three`
* `recipExpSubOne`, `recipExpSubOne_def`, `recipExpSubOne_apply`, `meromorphic_recipExpSubOne`,
  `isTranscendental_recipExpSubOne`, `isFiniteNevanlinnaOrder_recipExpSubOne`,
  `poleMultiplicity_recipExpSubOne_twoPiMulI`, `th1_meromorphic_nonvacuity`,
  `th1_entire_nonvacuity`, `th3_meromorphic_nonvacuity`, `th3_entire_nonvacuity`,
  `corollary4_meromorphic_nonvacuity`, `corollary4_entire_nonvacuity`,
  `th2_meromorphic_nonvacuity`, `th2_entire_nonvacuity`
* `erratum1_th3_hyp_fails`, `erratum2_th2_counterexample`,
  `erratum3_infinite_order_counterexample`, `erratum3_periodic_counterexample`,
  `erratum3_alpha_cancel_counterexample`, `erratum3_negative_s_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2003.08846v1`):
  - Section 1 (L92, Eremenko–Langley example): `eremenkoLangleyFn`, `eremenkoLangleyDiff`,
    `eremenkoLangleyDiff_eq`, `eremenkoLangleyFn_ne_one`, `eremenkoLangleyDiff_ne_three`.
  - Theorem 1 (L107–109): `th1_meromorphic_nonvacuity`, `th1_entire_nonvacuity`.
  - Theorem 2 (L130–135): `th3_meromorphic_nonvacuity`, `th3_entire_nonvacuity`.
  - Corollary 4 (L137–140): `corollary4_meromorphic_nonvacuity`,
    `corollary4_entire_nonvacuity`, `erratum1_th3_hyp_fails`.
  - Theorem 3 (L142–146): `th2_meromorphic_nonvacuity`, `th2_entire_nonvacuity`,
    `erratum2_th2_counterexample`.
  - Corollary 5 (L150–151): `erratum3_infinite_order_counterexample`,
    `erratum3_periodic_counterexample`, `erratum3_alpha_cancel_counterexample`,
    `erratum3_negative_s_counterexample`.

## Formalization notes

* Corollary 4 (`main.tex` L137–138): for `P(z) = z` and `Q(z) = -a z ^ n + b` with `b ≠ 0`, `Q`
  has `n` distinct roots, so `q < (1 + 1) p + l + 2` (`erratum1_th3_hyp_fails`).
* Theorem 3 (`main.tex` L142–146): requires non-vanishing of `f(· + c₁) + c₂ f` (or of
  `Q(f(· + c₁) + c₂ f)`); otherwise `f = exp`, `c₁ = 2 π i`, `c₂ = -1` makes the product vanish
  identically (`erratum2_th2_counterexample`).
* Corollary 5 (`main.tex` L150–151): omits finite Nevanlinna order on `f`, non-periodicity
  `f(· + c) - f ≠ 0` when `s ≠ 0`, non-cancellation `α + a ≠ 0`, and `0 ≤ s`
  (`erratum3_infinite_order_counterexample`, `erratum3_periodic_counterexample`,
  `erratum3_alpha_cancel_counterexample`, `erratum3_negative_s_counterexample`).
-/

public section

open Asymptotics Filter MeromorphicOn Polynomial Real Set Topology

namespace Papers.arxiv_2003_08846

open ValueDistribution

/-! ### Private Helpers -/

section Helpers

private lemma isTranscendental_of_differentiable_linear_lower {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {c : ℝ} (hc : 0 < c)
    (hpt : ∀ r : ℝ, 1 ≤ r → ∃ w : ℂ, ‖w‖ = r / 2 ∧ c * r ≤ Real.posLog ‖g w‖) :
    IsTranscendental g := by
  have hm : Meromorphic g :=
    fun z ↦ ((hg.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have hlower : ∀ r : ℝ, 1 ≤ r → (c / 3) * r ≤ characteristic g ⊤ r := fun r hr ↦ by
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    obtain ⟨w, hw_norm, hw_pos⟩ := hpt r hr
    have hbound := posLog_norm_le_characteristic_of_differentiable hg w (R := r)
      (by rw [hw_norm]; linarith)
    have hratio : (r + ‖w‖) / (r - ‖w‖) = 3 := by rw [hw_norm]; field_simp [hr_pos.ne']; ring
    rw [hratio] at hbound
    linarith
  rw [isTranscendental_def]
  refine ⟨hm, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hc3 : 0 < (c / 3) * r := by positivity
      exact hc3.trans_le (hlower r hr),
    squeeze_zero_norm' (a := fun r ↦ (3 / c) * (Real.log r / r)) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hT_pos : 0 < characteristic g ⊤ r := lt_of_lt_of_le (by positivity) (hlower r hr)
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr) hT_pos.le)]
    calc
      Real.log r / characteristic g ⊤ r ≤ Real.log r / ((c / 3) * r) :=
        div_le_div_of_nonneg_left (Real.log_nonneg hr) (by positivity) (hlower r hr)
      _ = (3 / c) * (Real.log r / r) := by field_simp [hr_pos.ne', hc.ne']
  · simpa [rpow_one] using
      ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).const_mul (3 / c)

private lemma not_eventuallyEq_codiscrete_zero_of_continuous {g : ℂ → ℂ} (hg : Continuous g)
    {z₀ : ℂ} (hz₀ : g z₀ ≠ 0) : ¬ (g =ᶠ[codiscrete ℂ] 0) := by
  intro h0
  have hnhds : g =ᶠ[𝓝[≠] z₀] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 z₀
  have hlim : Tendsto g (𝓝[≠] z₀) (𝓝 (g z₀)) := hg.continuousAt.continuousWithinAt.tendsto
  have hlim0 : Tendsto g (𝓝[≠] z₀) (𝓝 0) := tendsto_const_nhds.congr' hnhds.symm
  exact hz₀ (tendsto_nhds_unique hlim hlim0)

private lemma not_eventuallyEq_codiscrete_const_of_continuous {g : ℂ → ℂ} (hg : Continuous g)
    {z₁ z₂ : ℂ} (hne : g z₁ ≠ g z₂) : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  have heval : ∀ z : ℂ, g z = w := fun z ↦
    ((hg.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp
      (mem_codiscrete_iff_forall_mem_nhdsNE.mp hw z)).eq_of_nhds
  exact hne ((heval z₁).trans (heval z₂).symm)

private lemma zeroMultiplicity_eq_zero_of_continuousAt_ne_zero {g : ℂ → ℂ} {z : ℂ}
    (hg : ContinuousAt g z) (hne : g z ≠ 0) : zeroMultiplicity g z = 0 := by
  rw [zeroMultiplicity_def]
  by_cases hm : MeromorphicOn g univ
  · by_cases htop : meromorphicOrderAt g z = ⊤
    · rw [divisor_apply hm (mem_univ z), htop]; simp
    · have hnot : ¬ 0 < meromorphicOrderAt g z := fun hpos ↦ by
        have hlim0 := tendsto_zero_of_meromorphicOrderAt_pos hpos
        exact hne (tendsto_nhds_unique hg.continuousWithinAt.tendsto hlim0)
      have hle0 : meromorphicOrderAt g z ≤ 0 := le_of_not_gt hnot
      rw [divisor_apply hm (mem_univ z)]
      lift meromorphicOrderAt g z to ℤ using htop with m hm_eq
      have hm_le : m ≤ 0 := by simpa [← hm_eq] using hle0
      rw [WithTop.untop₀_coe]
      omega
  · rw [divisor_eq_zero_of_not_meromorphicOn hm]; simp

private lemma setOf_zeroMultiplicity_eq_empty_of_continuous_ne_zero {g : ℂ → ℂ}
    (hg : Continuous g) (hne : ∀ z : ℂ, g z ≠ 0) :
    {z : ℂ | 0 < zeroMultiplicity g z} = ∅ := by
  ext z
  simp [zeroMultiplicity_eq_zero_of_continuousAt_ne_zero hg.continuousAt (hne z)]

private lemma setOf_zeroMultiplicity_const_eq_empty {c : ℂ} :
    {z : ℂ | 0 < zeroMultiplicity (fun _ ↦ c) z} = ∅ := by
  ext z
  simp [zeroMultiplicity_const]

private lemma isSmallError_const_zero {f : ℂ → ℂ} (hf : IsTranscendental f) (c : ℂ) :
    IsSmallError f (characteristic (fun _ : ℂ ↦ c) ⊤) := by
  simpa [characteristic_const] using IsSmallError.of_const hf (Real.posLog ‖c‖)

end Helpers

/-! ### Section 1: Eremenko–Langley Counterexample -/

section EremenkoLangley

/-- The Eremenko–Langley entire witness `f(z) = 1 + exp (-z ^ 2)`. -/
noncomputable def eremenkoLangleyFn (z : ℂ) : ℂ :=
  1 + Complex.exp (-z ^ 2)

/-- Definitional formula for `eremenkoLangleyFn`. -/
theorem eremenkoLangleyFn_def :
    eremenkoLangleyFn = fun z : ℂ ↦ 1 + Complex.exp (-z ^ 2) := by rfl

/-- Evaluation lemma for `eremenkoLangleyFn`. -/
@[simp, grind =]
theorem eremenkoLangleyFn_apply (z : ℂ) :
    eremenkoLangleyFn z = 1 + Complex.exp (-z ^ 2) := by rfl

/-- `eremenkoLangleyFn` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_eremenkoLangleyFn : Differentiable ℂ eremenkoLangleyFn := by
  rw [eremenkoLangleyFn_def]
  fun_prop

/-- `eremenkoLangleyFn` is transcendental meromorphic on `ℂ`. -/
theorem isTranscendental_eremenkoLangleyFn : IsTranscendental eremenkoLangleyFn := by
  refine isTranscendental_of_differentiable_linear_lower differentiable_eremenkoLangleyFn
    (by norm_num : (0 : ℝ) < 1 / 4) fun r hr ↦ ?_
  refine ⟨((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
  · have hexp_arg : -(((r / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = ((r ^ 2 / 4 : ℝ) : ℂ) := by
      calc
        -(((r / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = -(((r / 2 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2) := by
          ring
        _ = ((r / 2 : ℝ) : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = ((r ^ 2 / 4 : ℝ) : ℂ) := by push_cast; ring
    have hval : eremenkoLangleyFn (((r / 2 : ℝ) : ℂ) * Complex.I) =
        ((1 + Real.exp (r ^ 2 / 4) : ℝ) : ℂ) := by
      rw [eremenkoLangleyFn_apply, hexp_arg, ← Complex.ofReal_exp]
      push_cast; rfl
    have hnorm : ‖eremenkoLangleyFn (((r / 2 : ℝ) : ℂ) * Complex.I)‖ =
        1 + Real.exp (r ^ 2 / 4) := by
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp_ge1 : 1 ≤ Real.exp (r ^ 2 / 4) := Real.one_le_exp (by positivity)
    have hle_norm : Real.exp (r ^ 2 / 4) ≤ ‖eremenkoLangleyFn (((r / 2 : ℝ) : ℂ) * Complex.I)‖ := by
      rw [hnorm]; linarith
    have hpl := Real.posLog_le_posLog (by linarith [Real.exp_pos (r ^ 2 / 4)]) hle_norm
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg (Real.exp_pos _).le]; exact hexp_ge1),
      Real.log_exp] at hpl
    nlinarith

/-- `eremenkoLangleyFn` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_eremenkoLangleyFn : Meromorphic eremenkoLangleyFn :=
  isTranscendental_eremenkoLangleyFn.meromorphic

/-- The linear differential polynomial `L[f] = f'' + 2 z f' + 3 f` applied to
`eremenkoLangleyFn`. -/
noncomputable def eremenkoLangleyDiff (z : ℂ) : ℂ :=
  iteratedDeriv 2 eremenkoLangleyFn z + 2 * z * deriv eremenkoLangleyFn z +
    3 * eremenkoLangleyFn z

/-- Definitional formula for `eremenkoLangleyDiff`. -/
theorem eremenkoLangleyDiff_def :
    eremenkoLangleyDiff = fun z : ℂ ↦
      iteratedDeriv 2 eremenkoLangleyFn z + 2 * z * deriv eremenkoLangleyFn z +
        3 * eremenkoLangleyFn z := by rfl

/-- Evaluation lemma for `eremenkoLangleyDiff`. -/
@[simp, grind =]
theorem eremenkoLangleyDiff_apply (z : ℂ) :
    eremenkoLangleyDiff z =
      iteratedDeriv 2 eremenkoLangleyFn z + 2 * z * deriv eremenkoLangleyFn z +
        3 * eremenkoLangleyFn z := by rfl

private lemma deriv_eremenkoLangleyFn_eq :
    deriv eremenkoLangleyFn = fun w : ℂ ↦ (-2 * w) * Complex.exp (-w ^ 2) := by
  ext w
  have hd_sq : HasDerivAt (fun u : ℂ ↦ -u ^ 2) (-2 * w) w := by
    simpa [Pi.neg_def, mul_comm, neg_mul] using (hasDerivAt_pow 2 w).neg
  have hd_exp : HasDerivAt eremenkoLangleyFn (Complex.exp (-w ^ 2) * (-2 * w)) w := by
    simpa [eremenkoLangleyFn_def, Function.comp_def, Pi.add_def] using
      (hasDerivAt_const w (1 : ℂ)).add ((Complex.hasDerivAt_exp (-w ^ 2)).comp w hd_sq)
  rw [hd_exp.deriv, mul_comm]

/-- Closed-form identity for the Eremenko–Langley differential polynomial:
`L[f](z) = 3 + exp (-z ^ 2)`. -/
theorem eremenkoLangleyDiff_eq (z : ℂ) :
    eremenkoLangleyDiff z = 3 + Complex.exp (-z ^ 2) := by
  have hd1 : deriv eremenkoLangleyFn z = (-2 * z) * Complex.exp (-z ^ 2) :=
    congrFun deriv_eremenkoLangleyFn_eq z
  have hd_sq : HasDerivAt (fun u : ℂ ↦ -u ^ 2) (-2 * z) z := by
    simpa [Pi.neg_def, mul_comm, neg_mul] using (hasDerivAt_pow 2 z).neg
  have hd_exp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u ^ 2))
      (Complex.exp (-z ^ 2) * (-2 * z)) z :=
    (Complex.hasDerivAt_exp (-z ^ 2)).comp z hd_sq
  have hd_lin : HasDerivAt (fun u : ℂ ↦ -2 * u) (-2) z := by
    simpa using (hasDerivAt_id z).const_mul (-2 : ℂ)
  have hd2 : HasDerivAt (deriv eremenkoLangleyFn)
      ((-2) * Complex.exp (-z ^ 2) + (-2 * z) * (Complex.exp (-z ^ 2) * (-2 * z))) z := by
    rw [deriv_eremenkoLangleyFn_eq]
    exact hd_lin.mul hd_exp
  have hit2 : iteratedDeriv 2 eremenkoLangleyFn z =
      (-2) * Complex.exp (-z ^ 2) + (-2 * z) * (Complex.exp (-z ^ 2) * (-2 * z)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
  rw [eremenkoLangleyDiff_apply, hit2, hd1, eremenkoLangleyFn_apply]
  ring

/-- `eremenkoLangleyFn` omits `1` everywhere on `ℂ`. -/
theorem eremenkoLangleyFn_ne_one : ∀ z : ℂ, eremenkoLangleyFn z ≠ 1 := fun z ↦ by
  simp [Complex.exp_ne_zero]

/-- `eremenkoLangleyDiff` omits `3` everywhere on `ℂ`. -/
theorem eremenkoLangleyDiff_ne_three : ∀ z : ℂ, eremenkoLangleyDiff z ≠ 3 := fun z ↦ by
  rw [eremenkoLangleyDiff_eq]
  simp [Complex.exp_ne_zero]

end EremenkoLangley

/-! ### Section 2: Meromorphic-with-Poles Witness and Joint Non-Vacuity Checks -/

section NonVacuity

/-- Meromorphic-with-poles witness `recipExpSubOne z := (Complex.exp z - 1)⁻¹`. -/
noncomputable def recipExpSubOne (z : ℂ) : ℂ :=
  (Complex.exp z - 1)⁻¹

/-- Definitional formula for `recipExpSubOne`. -/
theorem recipExpSubOne_def :
    recipExpSubOne = fun z : ℂ ↦ (Complex.exp z - 1)⁻¹ := by rfl

/-- Evaluation lemma for `recipExpSubOne`. -/
@[simp, grind =]
theorem recipExpSubOne_apply (z : ℂ) :
    recipExpSubOne z = (Complex.exp z - 1)⁻¹ := by rfl

/-- `recipExpSubOne` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_recipExpSubOne : Meromorphic recipExpSubOne := by
  rw [recipExpSubOne_def]
  exact fun z ↦ (by fun_prop : AnalyticAt ℂ (fun w ↦ Complex.exp w - 1) z).meromorphicAt.inv

private lemma exists_abs_characteristic_recipExpSubOne_sub_exp_le :
    ∃ C ≥ 0, ∀ r : ℝ, |characteristic recipExpSubOne ⊤ r - characteristic Complex.exp ⊤ r| ≤ C := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp z - 1
  have hg : Meromorphic g := fun z ↦ (by fun_prop : AnalyticAt ℂ g z).meromorphicAt
  have hinv_eq : recipExpSubOne = g⁻¹ := rfl
  set C₁ : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  set C₂ : ℝ := Real.posLog ‖(1 : ℂ)‖ + Real.log 2
  refine ⟨C₁ + C₂, add_nonneg ((abs_nonneg _).trans (le_max_left _ _))
    (add_nonneg Real.posLog_nonneg (Real.log_nonneg one_le_two)), fun r ↦ ?_⟩
  have h1 := characteristic_sub_characteristic_inv_le hg (R := r)
  have h2 := abs_characteristic_sub_characteristic_shift_le
    (f := Complex.exp) (a₀ := (1 : ℂ)) (r := r) isTranscendental_exp.meromorphic
  rw [hinv_eq]
  change |characteristic g⁻¹ ⊤ r - characteristic Complex.exp ⊤ r| ≤ C₁ + C₂
  have htri := abs_add_le (characteristic g⁻¹ ⊤ r - characteristic g ⊤ r)
    (characteristic g ⊤ r - characteristic Complex.exp ⊤ r)
  rw [sub_add_sub_cancel] at htri
  rw [abs_sub_comm] at h1 h2
  exact htri.trans (add_le_add h1 h2)

/-- `recipExpSubOne` is transcendental meromorphic on `ℂ`. -/
theorem isTranscendental_recipExpSubOne : IsTranscendental recipExpSubOne := by
  obtain ⟨C, _, hC⟩ := exists_abs_characteristic_recipExpSubOne_sub_exp_le
  have hexp_tr := isTranscendental_exp
  have hhalf : ∀ᶠ r : ℝ in atTop,
      characteristic Complex.exp ⊤ r / 2 ≤ characteristic recipExpSubOne ⊤ r := by
    filter_upwards [hexp_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * C + 2)]
      with r hr
    have hdiff := (abs_le.mp (hC r)).1
    linarith
  rw [isTranscendental_def]
  refine ⟨meromorphic_recipExpSubOne,
    by
      filter_upwards [((isTranscendental_def _).mp hexp_tr).2.1, hhalf] with r hT hle
      linarith,
    squeeze_zero_norm' (a := fun r ↦ 2 * (Real.log r / characteristic Complex.exp ⊤ r)) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ), ((isTranscendental_def _).mp hexp_tr).2.1,
        hhalf] with r hr1 hT hle
    have hT_rec : 0 < characteristic recipExpSubOne ⊤ r := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr1) hT_rec.le)]
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hle).trans_eq
      (by field_simp [hT.ne'])
  · simpa using ((isTranscendental_def _).mp hexp_tr).2.2.const_mul 2

/-- `recipExpSubOne` has finite Nevanlinna order on `ℂ`. -/
theorem isFiniteNevanlinnaOrder_recipExpSubOne : IsFiniteNevanlinnaOrder recipExpSubOne := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_characteristic_recipExpSubOne_sub_exp_le
  have hord1 : HasOrderLE Complex.exp 1 := (hasOrderLE_cexp_iff (σ := 1) zero_le_one).mpr le_rfl
  refine (isFiniteNevanlinnaOrder_def _).mpr ⟨1, zero_le_one, fun σ' hσ' ↦ ?_⟩
  have hσ'_pos : 0 < σ' := zero_lt_one.trans hσ'
  have hO_C : (fun _ : ℝ ↦ C) =O[atTop] fun r : ℝ ↦ r ^ σ' :=
    (isLittleO_const_left.mpr <| .inr <|
      tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hσ'_pos)).isBigO
  obtain ⟨M, _, hM⟩ := ((hord1 σ' hσ').add hO_C).exists_pos
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hM.bound] with r hr1 hrsum
  have hr_rec : 0 ≤ characteristic recipExpSubOne ⊤ r := characteristic_nonneg hr1
  have hle : characteristic recipExpSubOne ⊤ r ≤ characteristic Complex.exp ⊤ r + C := by
    linarith [(abs_le.mp (hC r)).2]
  have hnorm_sum : ‖characteristic Complex.exp ⊤ r + C‖ = characteristic Complex.exp ⊤ r + C :=
    Real.norm_of_nonneg (add_nonneg (characteristic_nonneg hr1) hC0)
  rw [Real.norm_of_nonneg hr_rec]
  rw [hnorm_sum] at hrsum
  exact hle.trans hrsum

/-- Every integer multiple `2 π i k` is a pole of `recipExpSubOne`. -/
theorem poleMultiplicity_recipExpSubOne_twoPiMulI :
    ∀ k : ℤ, 0 < poleMultiplicity recipExpSubOne ((2 * Real.pi * Complex.I) * k) := by
  intro k
  let z : ℂ := (2 * Real.pi * Complex.I) * k
  let g : ℂ → ℂ := fun w ↦ Complex.exp w - 1
  have hinv : recipExpSubOne = g⁻¹ := rfl
  rw [hinv, poleMultiplicity_inv_eq_zeroMultiplicity]
  have hg : Meromorphic g := fun w ↦ (by fun_prop : AnalyticAt ℂ g w).meromorphicAt
  have hg_an : AnalyticAt ℂ g z := by fun_prop
  have hexp_z : Complex.exp z = 1 := by
    simpa [z, mul_comm] using Complex.exp_int_mul_two_pi_mul_I k
  have hgz : g z = 0 := by simp [g, hexp_z]
  have hderiv : deriv g z = 1 := by
    have hd : HasDerivAt g (Complex.exp z) z := by
      simpa [g, Pi.sub_def] using (Complex.hasDerivAt_exp z).sub (hasDerivAt_const z (1 : ℂ))
    rw [hd.deriv, hexp_z]
  have hntop : meromorphicOrderAt g z ≠ ⊤ := by
    intro htop
    have hnhdsNE : g =ᶠ[𝓝[≠] z] fun _ ↦ (0 : ℂ) :=
      (meromorphicOrderAt_eq_top_iff.mp htop).mono fun _ hw ↦ hw
    have hnhds : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
      (hg_an.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp hnhdsNE
    have hd0 : deriv g z = 0 := by simpa using hnhds.deriv_eq
    rw [hderiv] at hd0
    exact one_ne_zero hd0
  have hpos : 0 < meromorphicOrderAt g z := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos hg_an.meromorphicAt]
    simpa [hgz] using hg_an.continuousAt.continuousWithinAt.tendsto
  rw [zeroMultiplicity_def, divisor_apply hg.meromorphicOn (mem_univ z)]
  lift meromorphicOrderAt g z to ℤ using hntop with m hm
  have hm_pos : 0 < m := by simpa [← hm] using hpos
  rw [WithTop.untop₀_coe]
  omega

private lemma meromorphicOrderAt_recipExpSubOne_zero_lt :
    meromorphicOrderAt recipExpSubOne 0 < 0 := by
  have hp := poleMultiplicity_recipExpSubOne_twoPiMulI 0
  simp only [Int.cast_zero, mul_zero] at hp
  rw [poleMultiplicity_def, divisor_apply meromorphic_recipExpSubOne.meromorphicOn (mem_univ 0)]
    at hp
  by_cases htop : meromorphicOrderAt recipExpSubOne 0 = ⊤
  · simp [htop] at hp
  · lift meromorphicOrderAt recipExpSubOne 0 to ℤ using htop with m hm
    rw [WithTop.untop₀_coe] at hp
    have hm_neg : m < 0 := by omega
    simpa [← hm] using hm_neg

private lemma not_eventuallyEq_codiscrete_zero_of_meromorphicOrderAt_lt_zero {g : ℂ → ℂ} {z : ℂ}
    (hneg : meromorphicOrderAt g z < 0) : ¬ (g =ᶠ[codiscrete ℂ] 0) := by
  intro h0
  have htop : meromorphicOrderAt g z = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 z)
  rw [htop] at hneg
  exact not_lt_of_ge le_top hneg

private lemma not_eventuallyEq_codiscrete_const_of_meromorphicOrderAt_lt_zero {g : ℂ → ℂ}
    {z : ℂ} (hneg : meromorphicOrderAt g z < 0) :
    ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  have hord : meromorphicOrderAt g z = meromorphicOrderAt (fun _ ↦ w) z :=
    meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hw z)
  have hnn : 0 ≤ meromorphicOrderAt (fun _ : ℂ ↦ w) z :=
    (analyticAt_const : AnalyticAt ℂ (fun _ ↦ w) z).meromorphicOrderAt_nonneg
  rw [← hord] at hnn
  exact not_lt_of_ge hnn hneg

private lemma card_toFinset_roots_X_pow {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.X ^ k : Polynomial ℂ).roots.toFinset.card = 1 := by
  have hk0 : k ≠ 0 := by omega
  have hroots : (Polynomial.X ^ k : Polynomial ℂ).roots.toFinset = {(0 : ℂ)} := by
    rw [Polynomial.roots_X_pow k, Multiset.toFinset_nsmul _ _ hk0, Multiset.toFinset_singleton]
  rw [hroots, Finset.card_singleton]

/-- Joint non-vacuity check for the degree and transcendence hypotheses of the `Q(f)⁽ᵏ⁾`
value-distribution theorem on the meromorphic-with-poles witness `recipExpSubOne`. -/
theorem th1_meromorphic_nonvacuity :
    let k : ℕ := 1
    let Q : Polynomial ℂ := Polynomial.X ^ 2
    let f : ℂ → ℂ := recipExpSubOne
    let a : ℂ := 1
    1 ≤ k ∧ IsTranscendental f ∧
      (∀ m : ℤ, 0 < poleMultiplicity f ((2 * Real.pi * Complex.I) * m)) ∧
      Q ≠ 0 ∧ Q.roots.toFinset.card + 1 ≤ Q.natDegree ∧ a ≠ 0 := by
  dsimp only
  refine ⟨le_rfl, isTranscendental_recipExpSubOne, poleMultiplicity_recipExpSubOne_twoPiMulI,
    pow_ne_zero 2 Polynomial.X_ne_zero, ?_, one_ne_zero⟩
  rw [card_toFinset_roots_X_pow (by norm_num), Polynomial.natDegree_X_pow]

/-- Joint non-vacuity check for the degree and transcendence hypotheses of the `Q(f)⁽ᵏ⁾`
value-distribution theorem on the entire witness `Complex.exp`. -/
theorem th1_entire_nonvacuity :
    let k : ℕ := 1
    let Q : Polynomial ℂ := Polynomial.X ^ 2
    let f : ℂ → ℂ := Complex.exp
    let a : ℂ := 1
    1 ≤ k ∧ IsTranscendental f ∧ Differentiable ℂ f ∧
      Q ≠ 0 ∧ Q.roots.toFinset.card + 1 ≤ Q.natDegree ∧ a ≠ 0 := by
  dsimp only
  refine ⟨le_rfl, isTranscendental_exp, Complex.differentiable_exp,
    pow_ne_zero 2 Polynomial.X_ne_zero, ?_, one_ne_zero⟩
  rw [card_toFinset_roots_X_pow (by norm_num), Polynomial.natDegree_X_pow]

/-- Joint non-vacuity check for the degree and transcendence hypotheses of the `Q(f) + P(f⁽ᵏ⁾)`
zero-distribution theorem on the meromorphic-with-poles witness `recipExpSubOne`. -/
theorem th3_meromorphic_nonvacuity :
    let k : ℕ := 1
    let P : Polynomial ℂ := Polynomial.X
    let Q : Polynomial ℂ := Polynomial.X ^ 5
    let f : ℂ → ℂ := recipExpSubOne
    1 ≤ k ∧ IsTranscendental f ∧
      (∀ m : ℤ, 0 < poleMultiplicity f ((2 * Real.pi * Complex.I) * m)) ∧
      P ≠ 0 ∧ Q ≠ 0 ∧
      (k + 1) * P.natDegree + Q.roots.toFinset.card + 2 ≤ Q.natDegree := by
  dsimp only
  refine ⟨le_rfl, isTranscendental_recipExpSubOne, poleMultiplicity_recipExpSubOne_twoPiMulI,
    Polynomial.X_ne_zero, pow_ne_zero 5 Polynomial.X_ne_zero, ?_⟩
  rw [Polynomial.natDegree_X, card_toFinset_roots_X_pow (by norm_num), Polynomial.natDegree_X_pow]

/-- Joint non-vacuity check for the degree and transcendence hypotheses of the `Q(f) + P(f⁽ᵏ⁾)`
zero-distribution theorem on the entire witness `Complex.exp`. -/
theorem th3_entire_nonvacuity :
    let k : ℕ := 1
    let P : Polynomial ℂ := Polynomial.X
    let Q : Polynomial ℂ := Polynomial.X ^ 5
    let f : ℂ → ℂ := Complex.exp
    1 ≤ k ∧ IsTranscendental f ∧ Differentiable ℂ f ∧ P ≠ 0 ∧ Q ≠ 0 ∧
      (k + 1) * P.natDegree + Q.roots.toFinset.card + 2 ≤ Q.natDegree := by
  dsimp only
  refine ⟨le_rfl, isTranscendental_exp, Complex.differentiable_exp,
    Polynomial.X_ne_zero, pow_ne_zero 5 Polynomial.X_ne_zero, ?_⟩
  rw [Polynomial.natDegree_X, card_toFinset_roots_X_pow (by norm_num), Polynomial.natDegree_X_pow]

/-- Joint non-vacuity check for `f'(z) - a f(z) ^ n` on the meromorphic-with-poles witness
`recipExpSubOne`. -/
theorem corollary4_meromorphic_nonvacuity :
    let f : ℂ → ℂ := recipExpSubOne
    let n : ℕ := 5
    let a : ℂ := 1
    IsTranscendental f ∧
      (∀ m : ℤ, 0 < poleMultiplicity f ((2 * Real.pi * Complex.I) * m)) ∧
      5 ≤ n ∧ a ≠ 0 :=
  ⟨isTranscendental_recipExpSubOne, poleMultiplicity_recipExpSubOne_twoPiMulI, le_rfl, one_ne_zero⟩

/-- Joint non-vacuity check for `f'(z) - a f(z) ^ n` on the entire witness `Complex.exp`. -/
theorem corollary4_entire_nonvacuity :
    let f : ℂ → ℂ := Complex.exp
    let n : ℕ := 5
    let a : ℂ := 1
    IsTranscendental f ∧ Differentiable ℂ f ∧ 5 ≤ n ∧ a ≠ 0 :=
  ⟨isTranscendental_exp, Complex.differentiable_exp, le_rfl, one_ne_zero⟩

/-- Joint non-vacuity check for the meromorphic difference-product theorem on the genuine
meromorphic-with-poles witness `recipExpSubOne`. -/
theorem th2_meromorphic_nonvacuity :
    let P : Polynomial ℂ := Polynomial.X ^ 7
    let Q : Polynomial ℂ := Polynomial.X
    let f : ℂ → ℂ := recipExpSubOne
    let α : ℂ → ℂ := fun _ ↦ 1
    let c₁ : ℂ := 1
    let c₂ : ℂ := 1
    P ≠ 0 ∧ Q ≠ 0 ∧ IsTranscendental f ∧ IsFiniteNevanlinnaOrder f ∧
      (∀ m : ℤ, 0 < poleMultiplicity f ((2 * Real.pi * Complex.I) * m)) ∧
      Meromorphic α ∧ ¬ (α =ᶠ[codiscrete ℂ] 0) ∧ IsSmallError f (characteristic α ⊤) ∧
      Q.natDegree + P.roots.toFinset.card + 2 * Q.roots.toFinset.card + 2 < P.natDegree ∧
      (¬ ∃ w : ℂ, (fun z ↦ f (z + c₁) + c₂ * f z) =ᶠ[codiscrete ℂ] (fun _ ↦ w)) ∧
      ¬ ((fun z ↦ f (z + c₁) + c₂ * f z) =ᶠ[codiscrete ℂ] 0) ∧
      ¬ ((fun z ↦ Q.eval (f (z + c₁) + c₂ * f z)) =ᶠ[codiscrete ℂ] 0) ∧
      ¬ ((fun z ↦ P.eval (f z) * Q.eval (f (z + c₁) + c₂ * f z)) =ᶠ[codiscrete ℂ] 0) ∧
      ¬ ((fun z ↦ P.eval (f z) * Q.eval (f (z + c₁) + c₂ * f z) - α z) =ᶠ[codiscrete ℂ] 0) := by
  dsimp only
  let f : ℂ → ℂ := recipExpSubOne
  let h : ℂ → ℂ := fun z ↦ f (z + 1) + 1 * f z
  have hf_lt : meromorphicOrderAt f 0 < 0 := meromorphicOrderAt_recipExpSubOne_zero_lt
  have hshift_an : AnalyticAt ℂ (fun z ↦ f (z + 1)) 0 := by
    have hne : Complex.exp (0 + 1) - 1 ≠ 0 := by
      rw [zero_add, sub_ne_zero]
      intro h1
      have hre := congr_arg Complex.re h1
      have hexp1 : (Complex.exp 1).re = Real.exp 1 := by simpa using Complex.exp_ofReal_re 1
      rw [hexp1, Complex.one_re] at hre
      have hgt : (1 : ℝ) < Real.exp 1 := by simp
      linarith
    have han : AnalyticAt ℂ (fun z ↦ Complex.exp (z + 1) - 1) 0 := by fun_prop
    exact han.fun_inv (by simpa using hne)
  have hh_lt : meromorphicOrderAt h 0 < 0 := by
    have heq : h = (fun z ↦ f (z + 1)) + f := by ext z; simp [h]
    rw [heq, meromorphicOrderAt_add_eq_right_of_lt hshift_an.meromorphicAt
      (hf_lt.trans_le hshift_an.meromorphicOrderAt_nonneg)]
    exact hf_lt
  have hprod_lt : meromorphicOrderAt (fun z ↦ f z ^ 7 * h z) 0 < 0 := by
    have hf_ntop : meromorphicOrderAt f 0 ≠ ⊤ := hf_lt.ne_top
    have hh_ntop : meromorphicOrderAt h 0 ≠ ⊤ := hh_lt.ne_top
    have hm_f : MeromorphicAt f 0 := meromorphic_recipExpSubOne 0
    have hm_h : MeromorphicAt h 0 := by
      have heq : h = (fun z ↦ f (z + 1)) + f := by ext z; simp [h]
      rw [heq]
      exact hshift_an.meromorphicAt.add (meromorphic_recipExpSubOne 0)
    have hord_mul := meromorphicOrderAt_mul (hm_f.fun_pow 7) hm_h
    have hord_pow : meromorphicOrderAt (fun z ↦ f z ^ 7) 0 =
        ((7 : ℤ) : WithTop ℤ) * meromorphicOrderAt f 0 :=
      meromorphicOrderAt_pow (n := 7) hm_f
    change meromorphicOrderAt (fun z ↦ f z ^ 7 * h z) 0 =
      meromorphicOrderAt (fun z ↦ f z ^ 7) 0 + meromorphicOrderAt h 0 at hord_mul
    rw [hord_mul, hord_pow]
    lift meromorphicOrderAt f 0 to ℤ using hf_ntop with mf hmf
    lift meromorphicOrderAt h 0 to ℤ using hh_ntop with mh hmh
    have hmf_neg : mf < 0 := by simpa [← hmf] using hf_lt
    have hmh_neg : mh < 0 := by simpa [← hmh] using hh_lt
    have hsum_neg : (7 : ℤ) * mf + mh < 0 := by omega
    norm_cast
  have hsub_lt : meromorphicOrderAt (fun z ↦ f z ^ 7 * h z - 1) 0 < 0 := by
    have heq : (fun z ↦ f z ^ 7 * h z - 1) = (fun z ↦ f z ^ 7 * h z) + fun _ ↦ (-1 : ℂ) := by
      ext z; rw [sub_eq_add_neg]; rfl
    rw [heq, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-1) 0)
      (hprod_lt.trans_le analyticAt_const.meromorphicOrderAt_nonneg)]
    exact hprod_lt
  refine ⟨pow_ne_zero 7 Polynomial.X_ne_zero, Polynomial.X_ne_zero,
    isTranscendental_recipExpSubOne, isFiniteNevanlinnaOrder_recipExpSubOne,
    poleMultiplicity_recipExpSubOne_twoPiMulI, Meromorphic.const 1,
    not_eventuallyEq_codiscrete_zero_of_continuous continuous_const (z₀ := 0) one_ne_zero,
    isSmallError_const_zero isTranscendental_recipExpSubOne 1, ?_,
    not_eventuallyEq_codiscrete_const_of_meromorphicOrderAt_lt_zero hh_lt,
    not_eventuallyEq_codiscrete_zero_of_meromorphicOrderAt_lt_zero hh_lt,
    by
      simp only [Polynomial.eval_X]
      exact not_eventuallyEq_codiscrete_zero_of_meromorphicOrderAt_lt_zero hh_lt,
    by
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      exact not_eventuallyEq_codiscrete_zero_of_meromorphicOrderAt_lt_zero hprod_lt,
    by
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      exact not_eventuallyEq_codiscrete_zero_of_meromorphicOrderAt_lt_zero hsub_lt⟩
  rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow,
    card_toFinset_roots_X_pow (by norm_num), Polynomial.roots_X,
    Multiset.toFinset_singleton, Finset.card_singleton]
  norm_num

/-- Joint non-vacuity check for the entire difference-product theorem on the entire witness
`Complex.exp`. -/
theorem th2_entire_nonvacuity :
    let P : Polynomial ℂ := Polynomial.X ^ 7
    let Q : Polynomial ℂ := Polynomial.X
    let f : ℂ → ℂ := Complex.exp
    let α : ℂ → ℂ := fun _ ↦ 1
    let c₁ : ℂ := 1
    let c₂ : ℂ := 1
    P ≠ 0 ∧ Q ≠ 0 ∧ IsTranscendental f ∧ Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧
      Meromorphic α ∧ ¬ (α =ᶠ[codiscrete ℂ] 0) ∧ IsSmallError f (characteristic α ⊤) ∧
      P.roots.toFinset.card + Q.roots.toFinset.card < P.natDegree ∧
      (¬ ∃ w : ℂ, (fun z ↦ f (z + c₁) + c₂ * f z) =ᶠ[codiscrete ℂ] (fun _ ↦ w)) ∧
      ¬ ((fun z ↦ f (z + c₁) + c₂ * f z) =ᶠ[codiscrete ℂ] 0) ∧
      ¬ ((fun z ↦ Q.eval (f (z + c₁) + c₂ * f z)) =ᶠ[codiscrete ℂ] 0) ∧
      ¬ ((fun z ↦ P.eval (f z) * Q.eval (f (z + c₁) + c₂ * f z)) =ᶠ[codiscrete ℂ] 0) ∧
      ¬ ((fun z ↦ P.eval (f z) * Q.eval (f (z + c₁) + c₂ * f z) - α z) =ᶠ[codiscrete ℂ] 0) := by
  dsimp only
  let h : ℂ → ℂ := fun z ↦ Complex.exp (z + 1) + 1 * Complex.exp z
  have hh_cont : Continuous h := by fun_prop
  have hexp1_gt : (1 : ℝ) < Real.exp 1 := by simp
  have hexp1_re : (Complex.exp 1).re = Real.exp 1 := by simpa using Complex.exp_ofReal_re 1
  have hh0 : h 0 ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [h, zero_add, one_mul, Complex.exp_zero, Complex.add_re, hexp1_re, Complex.one_re,
      Complex.zero_re] at hre
    linarith
  have hh01 : h 0 ≠ h 1 := by
    intro h01
    have h1 : h 0 = Complex.exp 1 + 1 := by simp [h]
    have h2 : h 1 = (Complex.exp 1 + 1) * Complex.exp 1 := by
      simp only [h, one_mul, Complex.exp_add]; ring
    rw [h1, h2] at h01
    have hne : Complex.exp 1 + 1 ≠ 0 := by simpa [h] using hh0
    have hexp_eq : Complex.exp 1 = 1 := by
      apply mul_left_cancel₀ hne
      simpa [mul_one] using h01.symm
    have hre := congr_arg Complex.re hexp_eq
    rw [hexp1_re, Complex.one_re] at hre
    linarith
  have hprod0 : Complex.exp 0 ^ 7 * h 0 ≠ 0 := by simpa using hh0
  have hsub0 : Complex.exp 0 ^ 7 * h 0 - 1 ≠ 0 := by
    simp only [h, Complex.exp_zero, one_pow, one_mul, zero_add]
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.sub_re, hexp1_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  refine ⟨pow_ne_zero 7 Polynomial.X_ne_zero, Polynomial.X_ne_zero,
    isTranscendental_exp, Complex.differentiable_exp, isFiniteNevanlinnaOrder_cexp,
    Meromorphic.const 1,
    not_eventuallyEq_codiscrete_zero_of_continuous continuous_const (z₀ := 0) one_ne_zero,
    isSmallError_const_zero isTranscendental_exp 1, ?_,
    not_eventuallyEq_codiscrete_const_of_continuous hh_cont hh01,
    not_eventuallyEq_codiscrete_zero_of_continuous hh_cont hh0,
    by
      simp only [Polynomial.eval_X]
      exact not_eventuallyEq_codiscrete_zero_of_continuous hh_cont hh0,
    by
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      exact not_eventuallyEq_codiscrete_zero_of_continuous (by fun_prop : Continuous fun z ↦
        Complex.exp z ^ 7 * h z) hprod0,
    by
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      exact not_eventuallyEq_codiscrete_zero_of_continuous (by fun_prop : Continuous fun z ↦
        Complex.exp z ^ 7 * h z - 1) hsub0⟩
  rw [Polynomial.natDegree_X_pow, card_toFinset_roots_X_pow (by norm_num),
    Polynomial.roots_X, Multiset.toFinset_singleton, Finset.card_singleton]
  norm_num

end NonVacuity

/-! ### Section 3: Counterexamples Supporting Formalization Notes -/

section FormalizationNotesCounterexamples

/-- For `a ≠ 0`, `b ≠ 0`, and `n ≥ 1`, the polynomial `Q(z) = -a z ^ n + b` is separable with `n`
distinct roots, so `Q.natDegree < (1 + 1) * P.natDegree + Q.roots.toFinset.card + 2` for
`P(z) = z`. -/
theorem erratum1_th3_hyp_fails {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    let P : Polynomial ℂ := Polynomial.X
    let Q : Polynomial ℂ := -Polynomial.C a * Polynomial.X ^ n + Polynomial.C b
    Q.roots.toFinset.card = n ∧
      Q.natDegree < (1 + 1) * P.natDegree + Q.roots.toFinset.card + 2 := by
  dsimp only
  let P : Polynomial ℂ := Polynomial.X
  let Q : Polynomial ℂ := -Polynomial.C a * Polynomial.X ^ n + Polynomial.C b
  have ha_neg : -a ≠ 0 := neg_ne_zero.mpr ha
  have hQ_eq : Q = Polynomial.C (-a) * Polynomial.X ^ n + Polynomial.C b := by
    simp [Q, map_neg]
  have hdeg_lead : (Polynomial.C (-a) * Polynomial.X ^ n).natDegree = n :=
    Polynomial.natDegree_C_mul_X_pow n (-a) ha_neg
  have hdeg_lt : (Polynomial.C b).natDegree < (Polynomial.C (-a) * Polynomial.X ^ n).natDegree := by
    rw [Polynomial.natDegree_C, hdeg_lead]
    exact hn
  have hQ_deg : Q.natDegree = n := by
    rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt, hdeg_lead]
  have hderiv : Polynomial.derivative Q =
      Polynomial.C (-a * (n : ℂ)) * Polynomial.X ^ (n - 1) := by
    rw [hQ_eq, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnb_ne : (n : ℂ) * b ≠ 0 := mul_ne_zero hn_ne hb
  have hbez : Polynomial.C (((n : ℂ) * b)⁻¹ * (n : ℂ)) * Q +
      (-Polynomial.C ((n : ℂ) * b)⁻¹ * Polynomial.X) * Polynomial.derivative Q = 1 := by
    have hX : Polynomial.X * Polynomial.derivative Q =
        Polynomial.C (-a * (n : ℂ)) * Polynomial.X ^ n := by
      rw [hderiv, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn]
    calc
      Polynomial.C (((n : ℂ) * b)⁻¹ * (n : ℂ)) * Q +
          (-Polynomial.C ((n : ℂ) * b)⁻¹ * Polynomial.X) * Polynomial.derivative Q
        = Polynomial.C ((n : ℂ) * b)⁻¹ *
            (Polynomial.C (n : ℂ) * Q - Polynomial.X * Polynomial.derivative Q) := by
          rw [map_mul]
          ring
      _ = Polynomial.C ((n : ℂ) * b)⁻¹ * Polynomial.C ((n : ℂ) * b) := by
          congr 1
          rw [hX]
          nth_rw 1 [hQ_eq]
          rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, mul_comm (n : ℂ) (-a)]
          ring
      _ = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hnb_ne, map_one]
  have hsep : Q.Separable := (Polynomial.separable_def' Q).mpr ⟨_, _, hbez⟩
  have hnodup : Q.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard_roots : Q.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hQ_deg]
  refine ⟨hcard_roots, ?_⟩
  rw [hQ_deg, hcard_roots, Polynomial.natDegree_X]
  omega

/-- Without non-vanishing of `f(· + c₁) + c₂ f`, all un-repaired hypotheses of the difference
product theorem hold for `P = X ^ 7`, `Q = X`, `f = Complex.exp`, `α ≡ 1`, `c₁ = 2 π i`, and
`c₂ = -1`, yet `P(f z) Q(f(z + c₁) + c₂ f z) - α z ≡ -1` has empty zero set. -/
theorem erratum2_th2_counterexample :
    let P : Polynomial ℂ := Polynomial.X ^ 7
    let Q : Polynomial ℂ := Polynomial.X
    let f : ℂ → ℂ := Complex.exp
    let α : ℂ → ℂ := fun _ ↦ 1
    let c₁ : ℂ := 2 * Real.pi * Complex.I
    let c₂ : ℂ := -1
    Q ≠ 0 ∧ IsTranscendental f ∧ Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧
      Meromorphic α ∧ ¬ (α =ᶠ[codiscrete ℂ] 0) ∧ IsSmallError f (characteristic α ⊤) ∧
      Q.natDegree + P.roots.toFinset.card + 2 * Q.roots.toFinset.card + 2 < P.natDegree ∧
      P.roots.toFinset.card + Q.roots.toFinset.card < P.natDegree ∧
      {z : ℂ | 0 < zeroMultiplicity (fun w ↦
        P.eval (f w) * Q.eval (f (w + c₁) + c₂ * f w) - α w) z} = ∅ := by
  dsimp only
  have hvan : (fun w : ℂ ↦
      (Polynomial.X ^ 7 : Polynomial ℂ).eval (Complex.exp w) *
        Polynomial.X.eval (Complex.exp (w + 2 * Real.pi * Complex.I) + (-1) * Complex.exp w) -
        (1 : ℂ)) = fun _ ↦ (-1 : ℂ) := by
    ext w
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I]
    simp
  refine ⟨Polynomial.X_ne_zero, isTranscendental_exp, Complex.differentiable_exp,
    isFiniteNevanlinnaOrder_cexp, Meromorphic.const 1,
    not_eventuallyEq_codiscrete_zero_of_continuous continuous_const (z₀ := 0) one_ne_zero,
    isSmallError_const_zero isTranscendental_exp 1, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow,
      card_toFinset_roots_X_pow (by norm_num), Polynomial.roots_X,
      Multiset.toFinset_singleton, Finset.card_singleton]
    norm_num
  · rw [Polynomial.natDegree_X_pow, card_toFinset_roots_X_pow (by norm_num),
      Polynomial.roots_X, Multiset.toFinset_singleton, Finset.card_singleton]
    norm_num
  · rw [hvan]
    exact setOf_zeroMultiplicity_const_eq_empty

private lemma log_neg_seven_ne_zero : Complex.log (-7) ≠ 0 := by
  intro h0
  have hre := congr_arg Complex.re h0
  rw [Complex.log_re, Complex.zero_re] at hre
  have hnorm : ‖(-7 : ℂ)‖ = 7 := by simp
  rw [hnorm] at hre
  have hpos : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num)
  linarith

/-- Infinite-order counterexample to the un-repaired difference monomial corollary:
for `f(z) = exp (exp (z * log (-7)))`, `n = 7`, `s = 1`, `c = 1`, `α ≡ 1/2`, `a = 1/2`,
`f` is transcendental entire of infinite Nevanlinna order with `f(· + 1) - f ≠ᶠ 0`, `α + a ≠ᶠ 0`,
and `1 + 6 ≤ 7`, yet `f(w) ^ 7 * (f(w + 1) - f(w)) ^ 1 - α(w) - a = -f(w) ^ 8` has empty zero
set. -/
theorem erratum3_infinite_order_counterexample :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp (z * Complex.log (-7)))
    let α : ℂ → ℂ := fun _ ↦ (1 / 2 : ℂ)
    let a : ℂ := (1 / 2 : ℂ)
    IsTranscendental f ∧ Differentiable ℂ f ∧ ¬ IsFiniteNevanlinnaOrder f ∧
      Meromorphic α ∧ IsSmallError f (characteristic α ⊤) ∧
      ¬ ((fun w ↦ f (w + 1) - f w) =ᶠ[codiscrete ℂ] 0) ∧
      ¬ ((fun w ↦ α w + a) =ᶠ[codiscrete ℂ] 0) ∧
      (1 : ℕ) + 6 ≤ 7 ∧
      {z : ℂ | 0 < zeroMultiplicity (fun w ↦
        f w ^ 7 * (f (w + 1) - f w) ^ 1 - α w - a) z} = ∅ := by
  dsimp only
  let c₀ : ℂ := Complex.log (-7)
  let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp (z * c₀))
  let α : ℂ → ℂ := fun _ ↦ (1 / 2 : ℂ)
  let a : ℂ := (1 / 2 : ℂ)
  have hc₀_ne : c₀ ≠ 0 := log_neg_seven_ne_zero
  have hnorm_c₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
  have hf_diff : Differentiable ℂ f := by fun_prop
  have hexp_pt : ∀ r : ℝ, 1 ≤ r →
      let w : ℂ := ((r / 2 : ℝ) : ℂ) * ((‖c₀‖ : ℂ) / c₀)
      ‖w‖ = r / 2 ∧ Real.posLog ‖f w‖ = Real.exp (r / 2 * ‖c₀‖) := fun r hr ↦ by
    dsimp only
    set w : ℂ := ((r / 2 : ℝ) : ℂ) * ((‖c₀‖ : ℂ) / c₀)
    have hw_norm : ‖w‖ = r / 2 := by
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2),
        Real.norm_of_nonneg hnorm_c₀_pos.le, div_self hnorm_c₀_pos.ne', mul_one]
    have hmul : w * c₀ = ((r / 2 * ‖c₀‖ : ℝ) : ℂ) := by
      dsimp only [w]
      rw [mul_assoc, div_mul_cancel₀ _ hc₀_ne]
      push_cast; ring
    have hfw : ‖f w‖ = Real.exp (Real.exp (r / 2 * ‖c₀‖)) := by
      simp only [f, hmul, Complex.norm_exp, Complex.exp_ofReal_re]
    refine ⟨hw_norm, ?_⟩
    rw [hfw, Real.posLog_eq_log (by
      rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp (Real.exp_pos _).le),
      Real.log_exp]
  have hf_tr : IsTranscendental f := by
    refine isTranscendental_of_differentiable_linear_lower hf_diff
      (half_pos hnorm_c₀_pos) fun r hr ↦ ?_
    obtain ⟨hw_norm, hpl⟩ := hexp_pt r hr
    refine ⟨((r / 2 : ℝ) : ℂ) * ((‖c₀‖ : ℂ) / c₀), hw_norm, ?_⟩
    rw [hpl]
    have hexp_ge := Real.add_one_le_exp (r / 2 * ‖c₀‖)
    nlinarith
  have hf_not_fin : ¬ IsFiniteNevanlinnaOrder f := by
    intro hfin
    refine not_isSubnormal_of_exponential_growth (C := 1 / 3)
      (α := Real.exp (‖c₀‖ / 2)) (by norm_num) (Real.one_lt_exp_iff.mpr (half_pos hnorm_c₀_pos))
      ?_ hfin.isSubnormal
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    obtain ⟨hw_norm, hpl⟩ := hexp_pt r hr
    set w : ℂ := ((r / 2 : ℝ) : ℂ) * ((‖c₀‖ : ℂ) / c₀)
    have hbound := posLog_norm_le_characteristic_of_differentiable hf_diff w (R := r)
      (by rw [hw_norm]; linarith)
    have hratio : (r + ‖w‖) / (r - ‖w‖) = 3 := by
      rw [hw_norm]; field_simp [(zero_lt_one.trans_le hr).ne']; ring
    have hrpow : Real.exp (‖c₀‖ / 2) ^ r = Real.exp (r / 2 * ‖c₀‖) := by
      rw [← Real.exp_mul]; ring_nf
    rw [hratio, hpl] at hbound
    rw [hrpow]; linarith
  have hexp_c₀ : Complex.exp c₀ = -7 := Complex.exp_log (by norm_num)
  have hf_shift : ∀ w : ℂ, f (w + 1) = (f w ^ 7)⁻¹ := fun w ↦ by
    have h1 : Complex.exp ((w + 1) * c₀) = -(7 * Complex.exp (w * c₀)) := by
      rw [add_mul, one_mul, Complex.exp_add, hexp_c₀]; ring
    have h2 : f w ^ 7 = Complex.exp (7 * Complex.exp (w * c₀)) := by
      simp only [f, ← Complex.exp_nat_mul]; ring_nf
    simp only [f, h1, Complex.exp_neg, h2]
  have hdiff0 : f (0 + 1) - f 0 ≠ 0 := by
    have hf0 : f 0 = Complex.exp 1 := by simp [f]
    have hf1 : f (0 + 1) = Complex.exp (-7) := by
      rw [hf_shift, hf0, ← Complex.exp_nat_mul, ← Complex.exp_neg]; ring_nf
    rw [hf0, hf1]
    intro h0
    have hre := congr_arg Complex.re h0
    have hre1 : (Complex.exp 1).re = Real.exp 1 := by simpa using Complex.exp_ofReal_re 1
    have hre7 : (Complex.exp (-7)).re = Real.exp (-7) := by simpa using Complex.exp_ofReal_re (-7)
    rw [Complex.sub_re, hre1, hre7, Complex.zero_re] at hre
    have hlt : Real.exp (-7) < Real.exp 1 := Real.exp_strictMono (by norm_num)
    linarith
  have hαa_ne : ¬ ((fun w : ℂ ↦ α w + a) =ᶠ[codiscrete ℂ] 0) :=
    not_eventuallyEq_codiscrete_zero_of_continuous (by fun_prop) (z₀ := 0) (by norm_num [α, a])
  have hid : (fun w : ℂ ↦ f w ^ 7 * (f (w + 1) - f w) ^ 1 - α w - a) =
      fun w ↦ -f w ^ 8 := by
    ext w
    rw [hf_shift w, pow_one, mul_sub, mul_inv_cancel₀ (pow_ne_zero 7 (Complex.exp_ne_zero _))]
    have hαa : α w + a = 1 := by norm_num [α, a]
    linear_combination (by ring :
      1 - f w ^ 7 * f w - α w - a = (1 - (α w + a)) - f w ^ 8) + hαa
  refine ⟨hf_tr, hf_diff, hf_not_fin, Meromorphic.const (1 / 2),
    isSmallError_const_zero hf_tr (1 / 2),
    not_eventuallyEq_codiscrete_zero_of_continuous (by fun_prop) hdiff0,
    hαa_ne, by norm_num, ?_⟩
  rw [hid]
  exact setOf_zeroMultiplicity_eq_empty_of_continuous_ne_zero (by fun_prop)
    fun z ↦ neg_ne_zero.mpr (pow_ne_zero 8 (Complex.exp_ne_zero _))

/-- Periodic counterexample when `s ≠ 0` and `f(· + c) - f ≡ 0`: for `f = Complex.exp`,
`n = 7`, `s = 1`, `c = 2 π i`, `α ≡ 0`, and `a = 1`, all remaining repaired hypotheses hold,
yet the zero set is empty. -/
theorem erratum3_periodic_counterexample :
    let f : ℂ → ℂ := Complex.exp
    let c : ℂ := 2 * Real.pi * Complex.I
    let α : ℂ → ℂ := fun _ ↦ 0
    let a : ℂ := 1
    IsTranscendental f ∧ Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧
      Meromorphic α ∧ IsSmallError f (characteristic α ⊤) ∧
      (fun w ↦ f (w + c) - f w) =ᶠ[codiscrete ℂ] 0 ∧
      ¬ ((fun w ↦ α w + a) =ᶠ[codiscrete ℂ] 0) ∧ a ≠ 0 ∧ (1 : ℕ) + 6 ≤ 7 ∧
      {z : ℂ | 0 < zeroMultiplicity (fun w ↦
        f w ^ 7 * (f (w + c) - f w) ^ 1 - α w - a) z} = ∅ := by
  dsimp only
  have hper : (fun w : ℂ ↦ Complex.exp (w + 2 * Real.pi * Complex.I) - Complex.exp w) = 0 := by
    ext w
    rw [Pi.zero_apply, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, sub_self]
  have hval : (fun w : ℂ ↦
      Complex.exp w ^ 7 * (Complex.exp (w + 2 * Real.pi * Complex.I) - Complex.exp w) ^ 1 -
        (0 : ℂ) - 1) = fun _ ↦ (-1 : ℂ) := by
    ext w
    have hw : Complex.exp (w + 2 * Real.pi * Complex.I) - Complex.exp w = 0 :=
      congrFun hper w
    simp [hw]
  refine ⟨isTranscendental_exp, Complex.differentiable_exp, isFiniteNevanlinnaOrder_cexp,
    Meromorphic.const 0, isSmallError_const_zero isTranscendental_exp 0, by rw [hper],
    not_eventuallyEq_codiscrete_zero_of_continuous continuous_const (z₀ := 0) (by norm_num),
    one_ne_zero, by norm_num, ?_⟩
  rw [hval]
  exact setOf_zeroMultiplicity_const_eq_empty

/-- Cancellation counterexample when `α + a ≡ 0`: for `f = Complex.exp`, `n = 7`, `s = 1`,
`c = Real.log 2`, `α ≡ -1`, and `a = 1`, all remaining repaired hypotheses hold (including
`f(· + c) - f ≠ᶠ 0`), yet the zero set is empty. -/
theorem erratum3_alpha_cancel_counterexample :
    let f : ℂ → ℂ := Complex.exp
    let c : ℂ := (Real.log 2 : ℂ)
    let α : ℂ → ℂ := fun _ ↦ (-1 : ℂ)
    let a : ℂ := 1
    IsTranscendental f ∧ Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧
      Meromorphic α ∧ ¬ (α =ᶠ[codiscrete ℂ] 0) ∧ IsSmallError f (characteristic α ⊤) ∧
      ¬ ((fun w ↦ f (w + c) - f w) =ᶠ[codiscrete ℂ] 0) ∧
      (fun w ↦ α w + a) =ᶠ[codiscrete ℂ] 0 ∧ a ≠ 0 ∧ (1 : ℕ) + 6 ≤ 7 ∧
      {z : ℂ | 0 < zeroMultiplicity (fun w ↦
        f w ^ 7 * (f (w + c) - f w) ^ 1 - α w - a) z} = ∅ := by
  dsimp only
  have hexp_log2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hdiff : (fun w : ℂ ↦ Complex.exp (w + (Real.log 2 : ℂ)) - Complex.exp w) = Complex.exp := by
    ext w
    rw [Complex.exp_add, hexp_log2]
    ring
  have hval : (fun w : ℂ ↦
      Complex.exp w ^ 7 * (Complex.exp (w + (Real.log 2 : ℂ)) - Complex.exp w) ^ 1 - (-1 : ℂ) -
        1) = fun w ↦ Complex.exp w ^ 8 := by
    ext w
    have hw : Complex.exp (w + (Real.log 2 : ℂ)) - Complex.exp w = Complex.exp w :=
      congrFun hdiff w
    rw [hw]
    ring
  refine ⟨isTranscendental_exp, Complex.differentiable_exp, isFiniteNevanlinnaOrder_cexp,
    Meromorphic.const (-1),
    not_eventuallyEq_codiscrete_zero_of_continuous continuous_const (z₀ := 0) (by norm_num),
    isSmallError_const_zero isTranscendental_exp (-1),
    by
      rw [hdiff]
      exact not_eventuallyEq_codiscrete_zero_of_continuous Complex.continuous_exp (z₀ := 0)
        (Complex.exp_ne_zero 0),
    by
      have h0 : (fun w : ℂ ↦ (-1 : ℂ) + 1) = (0 : ℂ → ℂ) := by ext; norm_num
      rw [h0],
    one_ne_zero, by norm_num, ?_⟩
  rw [hval]
  exact setOf_zeroMultiplicity_eq_empty_of_continuous_ne_zero (by fun_prop)
    fun z ↦ pow_ne_zero 8 (Complex.exp_ne_zero z)

/-- Negative-exponent counterexample when `s < 0`: for `f(z) = exp z + z`, `n = 0`, `s = -6`,
`c = 2 π i`, `α ≡ 0`, and `a = 1`, `f` is transcendental entire of finite Nevanlinna order,
`f(· + c) - f ≡ 2 π i ≠ 0`, and `s + 6 ≤ n`, yet
`f(w) ^ 0 * (f(w + c) - f(w)) ^ (-6) - α(w) - a ≡ (2 π i) ^ (-6) - 1 ≠ 0` has empty zero set. -/
theorem erratum3_negative_s_counterexample :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z + z
    let n : ℤ := 0
    let s : ℤ := -6
    let c : ℂ := 2 * Real.pi * Complex.I
    let α : ℂ → ℂ := fun _ ↦ 0
    let a : ℂ := 1
    IsTranscendental f ∧ Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧
      Meromorphic α ∧ IsSmallError f (characteristic α ⊤) ∧
      (fun w ↦ f (w + c) - f w) = (fun _ ↦ 2 * Real.pi * Complex.I) ∧
      ¬ ((fun w ↦ f (w + c) - f w) =ᶠ[codiscrete ℂ] 0) ∧
      ¬ ((fun w ↦ α w + a) =ᶠ[codiscrete ℂ] 0) ∧ a ≠ 0 ∧ s + 6 ≤ n ∧
      (fun w ↦ f w ^ n * (f (w + c) - f w) ^ s - α w - a) =
        (fun _ ↦ (2 * Real.pi * Complex.I : ℂ) ^ (-6 : ℤ) - 1) ∧
      (2 * Real.pi * Complex.I : ℂ) ^ (-6 : ℤ) - 1 ≠ 0 ∧
      {z : ℂ | 0 < zeroMultiplicity (fun w ↦
        f w ^ n * (f (w + c) - f w) ^ s - α w - a) z} = ∅ := by
  dsimp only
  let f : ℂ → ℂ := fun z ↦ Complex.exp z + z
  have hf_diff : Differentiable ℂ f := by fun_prop
  have hf_tr : IsTranscendental f := by
    refine isTranscendental_of_differentiable_linear_lower hf_diff
      (by norm_num : (0 : ℝ) < 1 / 2) fun r hr ↦ ?_
    refine ⟨((r / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
    · have hfw : ‖f ((r / 2 : ℝ) : ℂ)‖ = Real.exp (r / 2) + r / 2 := by
        have hval : f ((r / 2 : ℝ) : ℂ) = ((Real.exp (r / 2) + r / 2 : ℝ) : ℂ) := by
          simp only [f, ← Complex.ofReal_exp]
          push_cast; rfl
        rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hge : Real.exp (r / 2) ≤ ‖f ((r / 2 : ℝ) : ℂ)‖ := by rw [hfw]; linarith
      have hpl := Real.posLog_le_posLog (by linarith [Real.exp_pos (r / 2)]) hge
      rw [Real.posLog_eq_log (by
        rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp (by positivity)),
        Real.log_exp] at hpl
      linarith
  have hf_fin : IsFiniteNevanlinnaOrder f := by
    rw [isFiniteNevanlinnaOrder_iff_isFiniteOrder hf_diff]
    have hX : TauCeti.IsFiniteOrder (fun z : ℂ ↦ z) := by
      simpa using Polynomial.X.isFiniteOrder_eval
    exact TauCeti.isFiniteOrder_cexp.add hX
  have hdiff_eq : (fun w : ℂ ↦ f (w + 2 * Real.pi * Complex.I) - f w) =
      fun _ ↦ 2 * Real.pi * Complex.I := by
    ext w
    dsimp only [f]
    rw [show w + 2 * Real.pi * Complex.I = w + (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    ring
  have hc_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hconst_eq : (fun w : ℂ ↦
      f w ^ (0 : ℤ) * (f (w + 2 * Real.pi * Complex.I) - f w) ^ (-6 : ℤ) - (0 : ℂ) - 1) =
      fun _ ↦ (2 * Real.pi * Complex.I : ℂ) ^ (-6 : ℤ) - 1 := by
    ext w
    have hw : f (w + 2 * Real.pi * Complex.I) - f w = 2 * Real.pi * Complex.I :=
      congrFun hdiff_eq w
    rw [zpow_zero, one_mul, hw, sub_zero]
  have hconst_ne : (2 * Real.pi * Complex.I : ℂ) ^ (-6 : ℤ) - 1 ≠ 0 := by
    intro h0
    have heq : (2 * Real.pi * Complex.I : ℂ) ^ (-6 : ℤ) = 1 := sub_eq_zero.mp h0
    have hnorm := congr_arg norm heq
    rw [norm_zpow, norm_one] at hnorm
    have hnorm_c : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg
        Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [hnorm_c] at hnorm
    have hgt1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hpow_gt : 1 < (2 * Real.pi) ^ (6 : ℕ) := one_lt_pow₀ hgt1 (by norm_num)
    have hlt1 : (2 * Real.pi) ^ (-6 : ℤ) < 1 := by
      rw [show (-6 : ℤ) = -(6 : ℕ) by rfl, zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ hpow_gt
    linarith
  refine ⟨hf_tr, hf_diff, hf_fin, Meromorphic.const 0, isSmallError_const_zero hf_tr 0, hdiff_eq,
    by
      rw [hdiff_eq]
      exact not_eventuallyEq_codiscrete_zero_of_continuous continuous_const (z₀ := 0) hc_ne,
    not_eventuallyEq_codiscrete_zero_of_continuous continuous_const (z₀ := 0) (by norm_num),
    one_ne_zero, by norm_num, hconst_eq, hconst_ne, ?_⟩
  rw [hconst_eq]
  exact setOf_zeroMultiplicity_const_eq_empty

end FormalizationNotesCounterexamples

end Papers.arxiv_2003_08846
