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
import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.LogDeriv
import TauCeti.Analysis.Meromorphic.Multiset

/-!
# Hayman's Conjecture for Differential Polynomials `Q(f) + P(f⁽ᵏ⁾)`

Formalization of the value-distribution results for differential polynomials `Q(f) + P(f⁽ᵏ⁾)` from
Ta Thi Hoai An and Nguyen Viet Phuong, *A note on Hayman's conjecture* (`arXiv:2003.08846v1`):

1. **Differential polynomial zero-distribution (`th3`)**: if `f : ℂ → ℂ` is transcendental
   meromorphic, `P ≠ 0`, and `q ≥ (k + 1) * p + l + 2` where `p = deg P`, `q = deg Q`, and `l` is
   the number of distinct roots of `Q`, then `Q(f) + P(f⁽ᵏ⁾)` has infinitely many zeros.
2. **Hayman's first-derivative alternative (`corollary4`)**: if `f : ℂ → ℂ` is transcendental
   meromorphic, `n ≥ 5`, and `a ≠ 0`, then `f' - a f ^ n - b` has infinitely many zeros for every
   `b : ℂ`.

## Main declarations

In `namespace Papers.arxiv_2003_08846`:

* `th3`
* `corollary4`

## Source correspondence

* `main.tex` (`arXiv:2003.08846v1`):
  - Theorem 2 (L130–135, proof L205–262): `th3`.
  - Corollary 4 (L139–140): `corollary4`.

## Formalization notes

* Corollary 4 (`main.tex`, `arXiv:2003.08846v1`, L137–138): the specialization note proposes
  deriving the result for `f' - a f ^ n - b` by taking `P(z) = z` and `Q(z) = -a z ^ n + b` in
  Theorem 2. For `b ≠ 0` and `a ≠ 0`, however, `-a z ^ n + b` has `l = n` distinct roots over `ℂ`,
  so the hypothesis `q ≥ (k + 1) p + l + 2` becomes `n ≥ 2 * 1 + n + 2 = n + 4`, which never holds.
  The conclusion `corollary4` remains true and is proved directly under standard Lean axioms via
  Hayman's logarithmic-derivative identity.
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology

namespace Papers.arxiv_2003_08846

open ValueDistribution

/-! ### Section 1: Meromorphic Order, Divisor, and Proximity Helpers -/

section Helpers

private lemma meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero {g : ℂ → ℂ} (hg : Meromorphic g)
    (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0)) (z : ℂ) : meromorphicOrderAt g z ≠ ⊤ := fun htop ↦
  hg0 ((hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)

private lemma eventually_ne_zero_of_not_eventuallyEq_zero {g : ℂ → ℂ} (hg : Meromorphic g)
    (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0)) : ∀ᶠ w in codiscrete ℂ, g w ≠ 0 :=
  hg.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
    fun z _ ↦ meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hg hg0 z

private lemma meromorphicOrderAt_iteratedDeriv_of_pole {f : ℂ → ℂ} {z : ℂ} {s : ℤ} (hs : 1 ≤ s)
    (hord : meromorphicOrderAt f z = ((-s : ℤ) : WithTop ℤ)) (k : ℕ) :
    meromorphicOrderAt (iteratedDeriv k f) z = ((-(s + (k : ℤ)) : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hord
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hne : ((-(s + (k : ℤ)) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hd := meromorphicOrderAt_deriv_eq_sub_one hne ih
    convert hd using 2
    push_cast
    ring

private lemma meromorphicOrderAt_iteratedDeriv_nonneg {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hnn : 0 ≤ meromorphicOrderAt f z) (k : ℕ) :
    0 ≤ meromorphicOrderAt (iteratedDeriv k f) z := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hnn
  | succ k ih =>
    rw [iteratedDeriv_succ]
    obtain ⟨g, hg_an, hfg⟩ :=
      ((meromorphic_iteratedDeriv hf k z).meromorphicOrderAt_nonneg_iff).mp ih
    rw [meromorphicOrderAt_congr hfg.nhdsNE_deriv]
    exact hg_an.deriv.meromorphicOrderAt_nonneg

private lemma nsmul_withTop_coe (k : ℕ) (m : ℤ) :
    k • (m : WithTop ℤ) = (((k : ℤ) * m : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

private lemma meromorphicOrderAt_polynomial_comp_of_pole {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) {s : ℤ} (hs : 1 ≤ s)
    (hord : meromorphicOrderAt f z = ((-s : ℤ) : WithTop ℤ)) :
    meromorphicOrderAt (fun w ↦ Q.eval (f w)) z = ((-(Q.natDegree : ℤ) * s : ℤ) : WithTop ℤ) := by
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
  have hsub_ord : ∀ α : ℂ, meromorphicOrderAt (fun w ↦ f w - α) z = ((-s : ℤ) : WithTop ℤ) := by
    intro α
    rw [show (fun w ↦ f w - α) = f + fun _ ↦ -α from funext fun w ↦ sub_eq_add_neg _ _]
    have hlt : meromorphicOrderAt f z < meromorphicOrderAt (fun _ : ℂ ↦ -α) z := by
      rw [hord]
      exact (WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le
        analyticAt_const.meromorphicOrderAt_nonneg
    exact (meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-α) z) hlt).trans hord
  have hmap : Q.roots.map (fun α : ℂ ↦ meromorphicOrderAt (fun w ↦ f w - α) z) =
      Multiset.replicate Q.natDegree ((-s : ℤ) : WithTop ℤ) := by
    rw [← (IsAlgClosed.card_roots_eq_natDegree : Q.roots.card = Q.natDegree), ← Multiset.map_const]
    exact Multiset.map_congr rfl fun α _ ↦ hsub_ord α
  rw [hmap, Multiset.sum_replicate, nsmul_withTop_coe]
  congr 1
  ring

private lemma meromorphicOrderAt_polynomial_comp_nonneg {Q : Polynomial ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hnn : 0 ≤ meromorphicOrderAt f z) :
    0 ≤ meromorphicOrderAt (fun w ↦ Q.eval (f w)) z := by
  obtain ⟨g, hg_an, hfg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp hnn
  rw [meromorphicOrderAt_congr (hfg.mono fun _ hw ↦ congr_arg Q.eval hw)]
  exact (hg_an.aeval_polynomial Q).meromorphicOrderAt_nonneg

private lemma divisor_negPart_sub_le {g₁ g₂ : ℂ → ℂ} (hg₁ : Meromorphic g₁) (hg₂ : Meromorphic g₂) :
    (divisor (fun w ↦ g₁ w - g₂ w) univ)⁻ ≤ (divisor g₁ univ)⁻ + (divisor g₂ univ)⁻ := by
  have hsub : (fun w ↦ g₁ w - g₂ w) = g₁ + (-g₂) := funext fun w ↦ sub_eq_add_neg _ _
  have hneg : divisor (-g₂) univ = divisor g₂ univ := by
    ext z
    rw [divisor_apply hg₂.neg.meromorphicOn (mem_univ z),
      divisor_apply hg₂.meromorphicOn (mem_univ z), ← meromorphicOrderAt_neg]
  rw [hsub, ← hneg]
  exact negPart_divisor_add_le_add hg₁.meromorphicOn hg₂.neg.meromorphicOn

private lemma divisor_negPart_mul_le {g₁ g₂ : ℂ → ℂ} (hg₁ : Meromorphic g₁) (hg₂ : Meromorphic g₂) :
    (divisor (g₁ * g₂) univ)⁻ ≤ (divisor g₁ univ)⁻ + (divisor g₂ univ)⁻ := by
  intro z
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.negPart_apply]
  by_cases htop : meromorphicOrderAt (g₁ * g₂) z = ⊤
  · have h0 : divisor (g₁ * g₂) univ z = 0 := by
      rw [divisor_apply (hg₁.mul hg₂).meromorphicOn (mem_univ z), htop, WithTop.untop₀_top]
    rw [h0, negPart_zero]
    exact add_nonneg (negPart_nonneg (divisor g₁ univ z)) (negPart_nonneg (divisor g₂ univ z))
  · have hord := meromorphicOrderAt_mul (hg₁ z) (hg₂ z)
    lift meromorphicOrderAt g₁ z to ℤ using
      fun h ↦ htop (by rw [hord, h, WithTop.top_add]) with a ha
    lift meromorphicOrderAt g₂ z to ℤ using
      fun h ↦ htop (by rw [hord, h, WithTop.add_top]) with b hb
    have hdiv_mul : divisor (g₁ * g₂) univ z = a + b := by
      rw [divisor_apply (hg₁.mul hg₂).meromorphicOn (mem_univ z), hord]; rfl
    have hdiv₁ : divisor g₁ univ z = a := by
      rw [divisor_apply hg₁.meromorphicOn (mem_univ z), ← ha]; rfl
    have hdiv₂ : divisor g₂ univ z = b := by
      rw [divisor_apply hg₂.meromorphicOn (mem_univ z), ← hb]; rfl
    rw [hdiv_mul, hdiv₁, hdiv₂, negPart_def, negPart_def, negPart_def]
    omega

private lemma proximity_sub_top_le {g₁ g₂ : ℂ → ℂ} (hg₁ : Meromorphic g₁) (hg₂ : Meromorphic g₂)
    (r : ℝ) :
    proximity (fun w ↦ g₁ w - g₂ w) ⊤ r ≤
      proximity g₁ ⊤ r + proximity g₂ ⊤ r + Real.log 2 := by
  have hsub : (fun w ↦ g₁ w - g₂ w) = g₁ + (-g₂) := funext fun w ↦ sub_eq_add_neg _ _
  have hneg : proximity (-g₂) ⊤ r = proximity g₂ ⊤ r := by simp [proximity_top]
  rw [hsub, ← hneg]
  exact proximity_add_top_le hg₁ hg₂.neg r

private lemma proximity_const_mul_top_le (c : ℂ) {g : ℂ → ℂ} (hg : Meromorphic g) (r : ℝ) :
    proximity (fun w ↦ c * g w) ⊤ r ≤ Real.posLog ‖c‖ + proximity g ⊤ r := by
  have h := proximity_mul_top_le (Meromorphic.const c) hg r
  have hc : proximity (fun _ : ℂ ↦ c) ⊤ r = Real.posLog ‖c‖ := by simp [proximity_const]
  change proximity (fun w ↦ c * g w) ⊤ r ≤ proximity (fun _ : ℂ ↦ c) ⊤ r + proximity g ⊤ r at h
  linarith

private lemma logCounting_top_eq_zero_of_nonneg {g : ℂ → ℂ} (hg : Meromorphic g)
    (hnn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt g z) (r : ℝ) :
    logCounting g ⊤ r = 0 := by
  have hdiv0 : (divisor g univ)⁻ = 0 := by
    ext z
    rw [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.coe_zero,
      Pi.zero_apply, negPart_eq_zero, divisor_apply hg.meromorphicOn (mem_univ z)]
    exact WithTop.untop₀_nonneg.mpr (hnn z)
  simp [logCounting_top, hdiv0]

private lemma isSmallError_of_nonneg_le {f : ℂ → ℂ} {S U : ℝ → ℝ}
    (hS_nn : ∀ᶠ r in atTop, 0 ≤ S r) (hle : ∀ᶠ r in atTop, S r ≤ U r)
    (hU : IsSmallError f U) : IsSmallError f S :=
  IsSmallError.of_abs_le (by
    filter_upwards [hS_nn, hle] with r h0 h
    rw [abs_of_nonneg h0]
    exact h.trans (le_abs_self _)) hU

private lemma false_of_mul_characteristic_le_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f)
    {c : ℝ} (hc : 0 < c) {S : ℝ → ℝ} (hS : IsSmallError f S)
    (hle : ∀ᶠ r in atTop, c * characteristic f ⊤ r ≤ S r) : False := by
  have hdiv_le : ∀ᶠ r in atTop, characteristic f ⊤ r ≤ c⁻¹ * S r := by
    filter_upwards [hle] with r hr
    have h1 : characteristic f ⊤ r ≤ S r / c := (le_div_iff₀ hc).mpr (by linarith)
    simpa [div_eq_mul_inv, mul_comm] using h1
  have hchar_small : IsSmallError f (characteristic f ⊤) :=
    isSmallError_of_nonneg_le
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ characteristic_nonneg hr)
      hdiv_le (hS.const_mul c⁻¹)
  exact hf.not_isSmallError_characteristic hchar_small

private lemma characteristic_sub_const_le {g : ℂ → ℂ} (hg : Meromorphic g) (b : ℂ) (r : ℝ) :
    characteristic (fun w ↦ g w - b) ⊤ r ≤ characteristic g ⊤ r + Real.posLog ‖b‖ + Real.log 2 := by
  linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le hg (a₀ := b) (r := r))).1]

private lemma proximity_inv_le_of_fmt {g : ℂ → ℂ} (hg : Meromorphic g) (r : ℝ) :
    proximity g⁻¹ ⊤ r ≤
      proximity g ⊤ r + logCounting g ⊤ r - logCounting g 0 r +
        max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| := by
  have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hg (R := r))).1
  rw [← logCounting_inv]
  change -(max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|) ≤
    (proximity g ⊤ r + logCounting g ⊤ r) - (proximity g⁻¹ ⊤ r + logCounting g⁻¹ ⊤ r) at hfmt
  linarith

end Helpers

/-! ### Section 2: Differential Polynomial Theorem (`th3`) -/

section Theorem3

private lemma th3_not_const_mul {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) {k : ℕ}
    {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hq : (k + 1) * P.natDegree + 3 ≤ Q.natDegree)
    {a : ℂ} (ha : a ≠ 0) :
    ¬ ((fun w ↦ Q.eval (f w)) =ᶠ[codiscrete ℂ] fun w ↦ a * P.eval (iteratedDeriv k f w)) := by
  intro heq
  set p := P.natDegree
  set q := Q.natDegree
  have hfk_m : Meromorphic (iteratedDeriv k f) := meromorphic_iteratedDeriv hf.meromorphic k
  have hf_poles_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z := fun z ↦ by
    by_contra! hneg
    lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
    have hn_neg : n < 0 := by simpa [← hn] using hneg
    set s : ℤ := -n
    have hs1 : 1 ≤ s := by omega
    have hord_f : meromorphicOrderAt f z = ((-s : ℤ) : WithTop ℤ) := by
      rw [← hn]; congr 1; omega
    have hU := meromorphicOrderAt_polynomial_comp_of_pole hQ (hf.meromorphic z) hs1 hord_f
    have hfk := meromorphicOrderAt_iteratedDeriv_of_pole hs1 hord_f k
    have hV := meromorphicOrderAt_polynomial_comp_of_pole hP (hfk_m z) (by omega) hfk
    have haV : meromorphicOrderAt (fun w ↦ a * P.eval (iteratedDeriv k f w)) z =
        meromorphicOrderAt (fun w ↦ P.eval (iteratedDeriv k f w)) z := by
      rw [show (fun w ↦ a * P.eval (iteratedDeriv k f w)) =
        fun w ↦ a • P.eval (iteratedDeriv k f w) from rfl]
      exact meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt ha
    have hord_eq : meromorphicOrderAt (fun w ↦ Q.eval (f w)) z =
        meromorphicOrderAt (fun w ↦ a * P.eval (iteratedDeriv k f w)) z :=
      meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp heq z)
    have hqs : (q : ℤ) * s = (p : ℤ) * (s + (k : ℤ)) := by
      have h1 : ((-(q : ℤ) * s : ℤ) : WithTop ℤ) =
          ((-(p : ℤ) * (s + (k : ℤ)) : ℤ) : WithTop ℤ) :=
        hU.symm.trans (hord_eq.trans (haV.trans hV))
      have h2 := WithTop.coe_inj.mp h1
      linarith
    have hpk_le : (p : ℤ) * (k : ℤ) ≤ (p : ℤ) * (k : ℤ) * s := by
      have hpk0 : 0 ≤ (p : ℤ) * (k : ℤ) := by positivity
      nlinarith
    have hq_z : ((k : ℤ) + 1) * (p : ℤ) + 3 ≤ (q : ℤ) := by exact_mod_cast hq
    nlinarith
  obtain ⟨CQ, hCQ0, hCQ⟩ := exists_abs_proximity_polynomial_comp_sub_le hQ hf.meromorphic
  obtain ⟨CP, hCP0, hCP⟩ := exists_abs_proximity_polynomial_comp_sub_le hP hfk_m
  have hq_sub_p_pos : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
    have hlt : p < q := by nlinarith
    exact sub_pos.mpr (by exact_mod_cast hlt)
  have hle : ∀ᶠ r in atTop,
      ((q : ℝ) - (p : ℝ)) * characteristic f ⊤ r ≤
        (p : ℝ) * proximity (fun w ↦ iteratedDeriv k f w / f w) ⊤ r +
          (CQ + Real.posLog ‖a‖ + CP) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hN0 : logCounting f ⊤ r = 0 :=
      logCounting_top_eq_zero_of_nonneg hf.meromorphic hf_poles_nn r
    have hT_eq : characteristic f ⊤ r = proximity f ⊤ r := by
      simp [characteristic, hN0]
    have h1 : (q : ℝ) * proximity f ⊤ r - CQ ≤ proximity (fun w ↦ Q.eval (f w)) ⊤ r := by
      linarith [(abs_le.mp (hCQ r)).1]
    have h2 : proximity (fun w ↦ Q.eval (f w)) ⊤ r =
        proximity (fun w ↦ a * P.eval (iteratedDeriv k f w)) ⊤ r :=
      proximity_congr_codiscrete heq hr0
    have h3 : proximity (fun w ↦ a * P.eval (iteratedDeriv k f w)) ⊤ r ≤
        Real.posLog ‖a‖ + proximity (fun w ↦ P.eval (iteratedDeriv k f w)) ⊤ r :=
      proximity_const_mul_top_le a (meromorphic_polynomial_comp P hfk_m) r
    have h4 : proximity (fun w ↦ P.eval (iteratedDeriv k f w)) ⊤ r ≤
        (p : ℝ) * proximity (iteratedDeriv k f) ⊤ r + CP := by
      linarith [(abs_le.mp (hCP r)).2]
    have hfac : iteratedDeriv k f =ᶠ[codiscrete ℂ] (fun w ↦ iteratedDeriv k f w / f w) * f :=
      (eventually_ne_zero_of_not_eventuallyEq_zero hf.meromorphic
        fun h0 ↦ hf.not_eventuallyEq_codiscrete_const ⟨0, h0⟩).mono fun w hw ↦ by
        simp [Pi.mul_apply, div_mul_cancel₀ _ hw]
    have h5 : proximity (iteratedDeriv k f) ⊤ r ≤
        proximity (fun w ↦ iteratedDeriv k f w / f w) ⊤ r + proximity f ⊤ r := by
      rw [proximity_congr_codiscrete hfac hr0]
      exact proximity_mul_top_le (hfk_m.div hf.meromorphic) hf.meromorphic r
    have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  have hS_small : IsSmallError f (fun r ↦
      (p : ℝ) * proximity (fun w ↦ iteratedDeriv k f w / f w) ⊤ r +
        (CQ + Real.posLog ‖a‖ + CP)) :=
    ((PaperLib.ValueDistribution.proximity_iteratedDeriv_div_isSmallError hf k).const_mul
      (p : ℝ)).add (IsSmallError.of_const hf _)
  exact false_of_mul_characteristic_le_isSmallError hf hq_sub_p_pos hS_small hle

private lemma th3_pole_order_R {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) {k : ℕ}
    {f : ℂ → ℂ} (hf : Meromorphic f)
    (hq : (k + 1) * P.natDegree + 3 ≤ Q.natDegree)
    {R : ℂ → ℂ} (hRm : Meromorphic R) (hR_ntop : ∀ z, meromorphicOrderAt R z ≠ ⊤)
    (hUR_eq_H : (fun w ↦ Q.eval (f w) * R w) =ᶠ[codiscrete ℂ]
      fun w ↦ P.eval (iteratedDeriv k f w) *
        (logDeriv (fun t ↦ Q.eval (f t) + P.eval (iteratedDeriv k f t)) w -
          logDeriv (fun t ↦ P.eval (iteratedDeriv k f t)) w))
    {z : ℂ} (hneg : meromorphicOrderAt f z < 0) :
    ∃ s m : ℤ, 1 ≤ s ∧ (divisor f univ)⁻ z = s ∧ divisor R univ z = m ∧ 1 ≤ m ∧
      (Q.natDegree : ℤ) * s - ((P.natDegree : ℤ) * (s + (k : ℤ)) + 1) ≤ m := by
  set p := P.natDegree
  set q := Q.natDegree
  set U : ℂ → ℂ := fun w ↦ Q.eval (f w)
  set V : ℂ → ℂ := fun w ↦ P.eval (iteratedDeriv k f w)
  set F : ℂ → ℂ := fun w ↦ U w + V w
  set H : ℂ → ℂ := fun w ↦ V w * (logDeriv F w - logDeriv V w)
  have hfk_m : Meromorphic (iteratedDeriv k f) := meromorphic_iteratedDeriv hf k
  have hU : Meromorphic U := meromorphic_polynomial_comp Q hf
  have hV : Meromorphic V := meromorphic_polynomial_comp P hfk_m
  have hF : Meromorphic F := hU.add hV
  lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
  have hn_neg : n < 0 := by simpa [← hn] using hneg
  set s : ℤ := -n
  have hs1 : 1 ≤ s := by omega
  have hord_f : meromorphicOrderAt f z = ((-s : ℤ) : WithTop ℤ) := by
    rw [← hn]; congr 1; omega
  have hU_ord := meromorphicOrderAt_polynomial_comp_of_pole hQ (hf z) hs1 hord_f
  have hfk_ord := meromorphicOrderAt_iteratedDeriv_of_pole hs1 hord_f k
  have hV_ord := meromorphicOrderAt_polynomial_comp_of_pole hP (hfk_m z) (by omega) hfk_ord
  have hpk_le : (p : ℤ) * (k : ℤ) ≤ (p : ℤ) * (k : ℤ) * s := by
    have hpk0 : 0 ≤ (p : ℤ) * (k : ℤ) := by positivity
    nlinarith
  have hq_z : ((k : ℤ) + 1) * (p : ℤ) + 3 ≤ (q : ℤ) := by exact_mod_cast hq
  have hqs_gt : (p : ℤ) * (s + (k : ℤ)) + 3 ≤ (q : ℤ) * s := by nlinarith
  have hlt_UV : meromorphicOrderAt U z < meromorphicOrderAt V z := by
    rw [hU_ord, hV_ord]
    exact WithTop.coe_lt_coe.mpr (by linarith)
  have hF_ord : meromorphicOrderAt F z = ((-(q : ℤ) * s : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (U + V) z = _
    rw [meromorphicOrderAt_add_eq_left_of_lt (hV z) hlt_UV, hU_ord]
  have hldF_ord : meromorphicOrderAt (logDeriv F) z = (-1 : WithTop ℤ) :=
    meromorphicOrderAt_logDeriv_eq_neg_one_of_ne_zero (by nlinarith : -(q : ℤ) * s ≠ 0) hF_ord
  have hldV_ge : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv V) z := by
    by_cases hp0 : P.natDegree = 0
    · have hV0_ord : meromorphicOrderAt V z = 0 := by rw [hV_ord, hp0]; simp
      exact (WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ 0)).trans
        (meromorphicOrderAt_logDeriv_nonneg_of_eq_zero hV hV0_ord)
    · have hldV_ord := meromorphicOrderAt_logDeriv_eq_neg_one_of_ne_zero
        (by
          have hp_pos : (1 : ℤ) ≤ P.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hp0
          nlinarith : -(P.natDegree : ℤ) * (s + (k : ℤ)) ≠ 0)
        hV_ord
      exact hldV_ord.ge
  have hdiff_ge : ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun w ↦ logDeriv F w - logDeriv V w) z := by
    have hsub : (fun w ↦ logDeriv F w - logDeriv V w) = logDeriv F + (-logDeriv V) :=
      funext fun w ↦ sub_eq_add_neg _ _
    rw [hsub]
    have hmin : ((-1 : ℤ) : WithTop ℤ) ≤
        min (meromorphicOrderAt (logDeriv F) z) (meromorphicOrderAt (-logDeriv V) z) := by
      rw [hldF_ord, ← meromorphicOrderAt_neg]
      exact le_min le_rfl hldV_ge
    exact hmin.trans (meromorphicOrderAt_add (hF.logDeriv z) (hV.logDeriv.neg z))
  have hH_ge : ((-((p : ℤ) * (s + (k : ℤ)) + 1) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt H z := by
    have hmul := meromorphicOrderAt_mul (hV z) ((hF.logDeriv.sub hV.logDeriv) z)
    change meromorphicOrderAt H z = _ at hmul
    rw [hmul, hV_ord]
    have hadd := add_le_add_right hdiff_ge ((-(p : ℤ) * (s + (k : ℤ)) : ℤ) : WithTop ℤ)
    refine le_trans ?_ hadd
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    dsimp only [p]
    linarith
  have hUR_ord : meromorphicOrderAt U z + meromorphicOrderAt R z = meromorphicOrderAt H z := by
    rw [← meromorphicOrderAt_mul (hU z) (hRm z)]
    exact meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hUR_eq_H z)
  lift meromorphicOrderAt R z to ℤ using hR_ntop z with m hm
  have hm_ge : (q : ℤ) * s - ((p : ℤ) * (s + (k : ℤ)) + 1) ≤ m := by
    have hUR_ord' :
        ((-(q : ℤ) * s : ℤ) : WithTop ℤ) + (m : WithTop ℤ) = meromorphicOrderAt H z := by
      dsimp only [U] at hU_ord hUR_ord
      dsimp only [q]
      rwa [hU_ord] at hUR_ord
    have h1 : ((-((p : ℤ) * (s + (k : ℤ)) + 1) : ℤ) : WithTop ℤ) ≤
        ((-(q : ℤ) * s : ℤ) : WithTop ℤ) + (m : WithTop ℤ) :=
      hH_ge.trans_eq hUR_ord'.symm
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h1
    dsimp only [p, q] at h1 ⊢
    linarith
  have hm_pos : 1 ≤ m := by linarith
  have hdiv_f : (divisor f univ)⁻ z = s := by
    rw [Function.locallyFinsuppWithin.negPart_apply, divisor_apply hf.meromorphicOn (mem_univ z),
      hord_f, WithTop.untop₀_coe, negPart_def]
    omega
  have hdiv_R : divisor R univ z = m := by
    rw [divisor_apply hRm.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe]
  exact ⟨s, m, hs1, hdiv_f, hdiv_R, hm_pos, hm_ge⟩

/-- If `P` and `Q` are complex polynomials with `P ≠ 0`, `f : ℂ → ℂ` is transcendental
meromorphic, and `(k + 1) * P.natDegree + Q.roots.toFinset.card + 2 ≤ Q.natDegree`, then
`z ↦ Q.eval (f z) + P.eval (iteratedDeriv k f z)` has infinitely many zeros in `ℂ`. -/
theorem th3 {P Q : Polynomial ℂ} (hP : P ≠ 0) {k : ℕ} {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hq : (k + 1) * P.natDegree + Q.roots.toFinset.card + 2 ≤ Q.natDegree) :
    {z : ℂ |
      0 < zeroMultiplicity (fun w ↦ Q.eval (f w) + P.eval (iteratedDeriv k f w)) z}.Infinite := by
  set p := P.natDegree
  set q := Q.natDegree
  set l := Q.roots.toFinset.card
  have hq2 : 2 ≤ q := by omega
  have hQ : Q ≠ 0 := fun h0 ↦ by simp [q, h0] at hq2
  have hl1 : 1 ≤ l := by
    by_contra hl0
    have hl_eq0 : Q.roots.toFinset.card = 0 := by omega
    have hroots0 : Q.roots = 0 := by
      rw [Finset.card_eq_zero, Multiset.toFinset_eq_empty] at hl_eq0
      exact hl_eq0
    have hcard := IsAlgClosed.card_roots_eq_natDegree (p := Q)
    rw [hroots0, Multiset.card_zero] at hcard
    omega
  have hq_sub3 : (k + 1) * p + 3 ≤ q := by omega
  have hp_le_q : p ≤ q := by nlinarith
  set U : ℂ → ℂ := fun w ↦ Q.eval (f w)
  set V : ℂ → ℂ := fun w ↦ P.eval (iteratedDeriv k f w)
  set F : ℂ → ℂ := fun w ↦ U w + V w
  have hfk_m : Meromorphic (iteratedDeriv k f) := meromorphic_iteratedDeriv hf.meromorphic k
  have hU : Meromorphic U := meromorphic_polynomial_comp Q hf.meromorphic
  have hV : Meromorphic V := meromorphic_polynomial_comp P hfk_m
  have hF : Meromorphic F := hU.add hV
  have hU_ntop : ∀ z, meromorphicOrderAt U z ≠ ⊤ :=
    meromorphicOrderAt_polynomial_comp_ne_top hQ hf.meromorphic hf.not_eventuallyEq_codiscrete_const
  have hV_ntop : ∀ z, meromorphicOrderAt V z ≠ ⊤ :=
    meromorphicOrderAt_polynomial_comp_ne_top hP hfk_m (hf.not_iteratedDeriv_eventuallyEq_const k)
  have hU0 : ¬ (U =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
    hU_ntop 0 (meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 0))
  have hV0 : ¬ (V =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
    hV_ntop 0 (meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 0))
  have hF0 : ¬ (F =ᶠ[codiscrete ℂ] 0) := by
    intro h0
    have heq : U =ᶠ[codiscrete ℂ] fun w ↦ (-1 : ℂ) * V w :=
      h0.mono fun w hw ↦ by
        have hw' : U w + V w = 0 := hw
        linear_combination hw'
    exact th3_not_const_mul hP hQ hf hq_sub3 (by norm_num) heq
  have hF_ntop : ∀ z, meromorphicOrderAt F z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hF hF0
  set R : ℂ → ℂ := fun w ↦ logDeriv U w - logDeriv F w
  set H : ℂ → ℂ := fun w ↦ V w * (logDeriv F w - logDeriv V w)
  have hR_m : Meromorphic R := hU.logDeriv.sub hF.logDeriv
  have hUR_eq_H : (fun w ↦ U w * R w) =ᶠ[codiscrete ℂ] H := by
    have hU_an : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ U w :=
      hU.meromorphicOn.analyticAt_mem_codiscreteWithin
    have hV_an : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ V w :=
      hV.meromorphicOn.analyticAt_mem_codiscreteWithin
    have hU_ne : ∀ᶠ w in codiscrete ℂ, U w ≠ 0 :=
      eventually_ne_zero_of_not_eventuallyEq_zero hU hU0
    have hV_ne : ∀ᶠ w in codiscrete ℂ, V w ≠ 0 :=
      eventually_ne_zero_of_not_eventuallyEq_zero hV hV0
    have hF_ne : ∀ᶠ w in codiscrete ℂ, F w ≠ 0 :=
      eventually_ne_zero_of_not_eventuallyEq_zero hF hF0
    filter_upwards [hU_an, hV_an, hU_ne, hV_ne, hF_ne] with w hUa hVa hUw hVw hFw
    have hdF : deriv F w = deriv U w + deriv V w :=
      deriv_add hUa.differentiableAt hVa.differentiableAt
    simp only [R, H, logDeriv_apply, hdF]
    have hF_eq : F w = U w + V w := rfl
    field_simp [hUw, hVw, hFw]
    rw [hF_eq]
    ring
  have hR0 : ¬ (R =ᶠ[codiscrete ℂ] 0) := by
    intro h0
    have hld : logDeriv U =ᶠ[codiscrete ℂ] logDeriv F :=
      h0.mono fun w hw ↦ sub_eq_zero.mp hw
    obtain ⟨c, hc0, hc_eq⟩ := exists_eventuallyEq_const_mul_of_logDeriv_eq hU hF hU0 hF0 hld
    by_cases hc1 : c = 1
    · subst hc1
      have hV_zero : V =ᶠ[codiscrete ℂ] 0 := hc_eq.mono fun w hw ↦ by
        have hw' : U w = 1 * (U w + V w) := hw
        change V w = 0
        linear_combination -hw'
      exact hV0 hV_zero
    · have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
      have hUV : U =ᶠ[codiscrete ℂ] fun w ↦ (c / (1 - c)) * V w := hc_eq.mono fun w hw ↦ by
        have hw' : U w = c * (U w + V w) := hw
        field_simp [h1c]
        linear_combination hw'
      exact th3_not_const_mul hP hQ hf hq_sub3 (div_ne_zero hc0 h1c) hUV
  have hR_ntop : ∀ z, meromorphicOrderAt R z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hR_m hR0
  obtain ⟨CQ', hCQ'0, hCQ'⟩ := characteristic_polynomial_comp_sub_bdd hQ hf.meromorphic
  obtain ⟨CP', hCP'0, hCP'⟩ := characteristic_polynomial_comp_sub_bdd hP hfk_m
  obtain ⟨Sk, hSk_small, hSk⟩ :=
    PaperLib.ValueDistribution.characteristic_iteratedDeriv_le_add_one_mul hf k
  have hTF_small : IsSmallError f (fun r ↦ CQ' + (p : ℝ) * Sk r + CP' + Real.log 2) :=
    (((IsSmallError.of_const hf CQ').add (hSk_small.const_mul (p : ℝ))).add
      (IsSmallError.of_const hf CP')).add (IsSmallError.of_const hf _)
  have hTU_le : ∀ᶠ r in atTop, characteristic U ⊤ r ≤ (q : ℝ) * characteristic f ⊤ r + CQ' :=
    (eventually_ge_atTop (1 : ℝ)).mono fun r _ ↦ by linarith [(abs_le.mp (hCQ' r)).2]
  have hTV_le : ∀ᶠ r in atTop,
      characteristic V ⊤ r ≤
        (p : ℝ) * (k + 1 : ℝ) * characteristic f ⊤ r + ((p : ℝ) * Sk r + CP') := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hSk] with r _ hrk
    have hV1 : characteristic V ⊤ r ≤ (p : ℝ) * characteristic (iteratedDeriv k f) ⊤ r + CP' := by
      linarith [(abs_le.mp (hCP' r)).2]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  have hTF_le : ∀ᶠ r in atTop,
      characteristic F ⊤ r ≤
        ((q : ℝ) + (p : ℝ) * (k + 1 : ℝ)) * characteristic f ⊤ r +
          (CQ' + (p : ℝ) * Sk r + CP' + Real.log 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hTU_le, hTV_le] with r hr1 hrU hrV
    have hadd := characteristic_add_top_le hU hV hr1
    change characteristic F ⊤ r ≤ characteristic U ⊤ r + characteristic V ⊤ r + Real.log 2 at hadd
    linarith
  have hldU_small : IsSmallError f (fun r ↦ proximity (logDeriv U) ⊤ r) :=
    isSmallError_proximity_logDeriv_of_characteristic_le hf hU (IsSmallError.of_const hf CQ') hTU_le
  have hldV_small : IsSmallError f (fun r ↦ proximity (logDeriv V) ⊤ r) :=
    isSmallError_proximity_logDeriv_of_characteristic_le hf hV
      ((hSk_small.const_mul (p : ℝ)).add (IsSmallError.of_const hf CP')) hTV_le
  have hldF_small : IsSmallError f (fun r ↦ proximity (logDeriv F) ⊤ r) :=
    isSmallError_proximity_logDeriv_of_characteristic_le hf hF hTF_small hTF_le
  have hR_prox_small : IsSmallError f (fun r ↦ proximity R ⊤ r) :=
    isSmallError_of_nonneg_le
      ((eventually_ge_atTop (1 : ℝ)).mono fun r _ ↦ proximity_nonneg r)
      ((eventually_ge_atTop (1 : ℝ)).mono fun r _ ↦
        proximity_sub_top_le hU.logDeriv hF.logDeriv r)
      ((hldU_small.add hldF_small).add (IsSmallError.of_const hf _))
  obtain ⟨CQ, hCQ0, hCQ⟩ := exists_abs_proximity_polynomial_comp_sub_le hQ hf.meromorphic
  obtain ⟨CP, hCP0, hCP⟩ := exists_abs_proximity_polynomial_comp_sub_le hP hfk_m
  have hprox_H_le : ∀ r : ℝ, 1 ≤ r →
      proximity H ⊤ r ≤
        (p : ℝ) * proximity f ⊤ r + (p : ℝ) * proximity (fun w ↦ iteratedDeriv k f w / f w) ⊤ r +
          proximity (logDeriv F) ⊤ r + proximity (logDeriv V) ⊤ r + (CP + Real.log 2) := by
    intro r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hmul := proximity_mul_top_le hV (hF.logDeriv.sub hV.logDeriv) r
    have hsub := proximity_sub_top_le hF.logDeriv hV.logDeriv r
    have hV_prox : proximity V ⊤ r ≤ (p : ℝ) * proximity (iteratedDeriv k f) ⊤ r + CP := by
      linarith [(abs_le.mp (hCP r)).2]
    have hfac : iteratedDeriv k f =ᶠ[codiscrete ℂ] (fun w ↦ iteratedDeriv k f w / f w) * f :=
      (eventually_ne_zero_of_not_eventuallyEq_zero hf.meromorphic
        fun h0 ↦ hf.not_eventuallyEq_codiscrete_const ⟨0, h0⟩).mono fun w hw ↦ by
        simp [Pi.mul_apply, div_mul_cancel₀ _ hw]
    have hfk_prox : proximity (iteratedDeriv k f) ⊤ r ≤
        proximity (fun w ↦ iteratedDeriv k f w / f w) ⊤ r + proximity f ⊤ r := by
      rw [proximity_congr_codiscrete hfac hr0]
      exact proximity_mul_top_le (hfk_m.div hf.meromorphic) hf.meromorphic r
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    change proximity H ⊤ r ≤ proximity V ⊤ r +
      proximity (fun w ↦ logDeriv F w - logDeriv V w) ⊤ r at hmul
    nlinarith
  have hprox_m_le : ∀ r : ℝ, 1 ≤ r →
      ((q : ℝ) - (p : ℝ)) * proximity f ⊤ r ≤
        proximity R⁻¹ ⊤ r +
          ((p : ℝ) * proximity (fun w ↦ iteratedDeriv k f w / f w) ⊤ r +
            proximity (logDeriv F) ⊤ r + proximity (logDeriv V) ⊤ r + (CQ + CP + Real.log 2)) := by
    intro r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hU_eq : U =ᶠ[codiscrete ℂ] H * R⁻¹ := by
      filter_upwards [hUR_eq_H, eventually_ne_zero_of_not_eventuallyEq_zero hR_m hR0] with w hUR hRw
      simp [Pi.mul_apply, Pi.inv_apply, ← hUR, mul_inv_cancel_right₀ hRw]
    have hU_prox : proximity U ⊤ r ≤ proximity H ⊤ r + proximity R⁻¹ ⊤ r := by
      rw [proximity_congr_codiscrete hU_eq hr0]
      exact proximity_mul_top_le (hV.mul (hF.logDeriv.sub hV.logDeriv)) hR_m.inv r
    have hq_prox : (q : ℝ) * proximity f ⊤ r - CQ ≤ proximity U ⊤ r := by
      linarith [(abs_le.mp (hCQ r)).1]
    linarith [hprox_H_le r hr1]
  have hdiv_R_neg :
      (divisor R univ)⁻ ≤ (divisor F univ)⁺.truncate₁ + (divisor U univ)⁺.truncate₁ := by
    intro z
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.posPart_apply]
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
    · obtain ⟨s, m, _, _, hdiv_R, hm_pos, _⟩ :=
        th3_pole_order_R hP hQ hf.meromorphic hq_sub3 hR_m hR_ntop hUR_eq_H hneg
      rw [hdiv_R, negPart_def]
      have h0 : max (-m) 0 = 0 := by omega
      rw [h0]
      exact add_nonneg (le_min (posPart_nonneg _) zero_le_one)
        (le_min (posPart_nonneg _) zero_le_one)
    · have hU_nn : 0 ≤ meromorphicOrderAt U z :=
        meromorphicOrderAt_polynomial_comp_nonneg (hf.meromorphic z) hnn
      have hfk_nn : 0 ≤ meromorphicOrderAt (iteratedDeriv k f) z :=
        meromorphicOrderAt_iteratedDeriv_nonneg hf.meromorphic hnn k
      have hV_nn : 0 ≤ meromorphicOrderAt V z :=
        meromorphicOrderAt_polynomial_comp_nonneg (hfk_m z) hfk_nn
      have hF_nn : 0 ≤ meromorphicOrderAt F z :=
        (le_min hU_nn hV_nn).trans (meromorphicOrderAt_add (hU z) (hV z))
      have hU_neg : ((divisor U univ z)⁻) = 0 := by
        rw [negPart_eq_zero, divisor_apply hU.meromorphicOn (mem_univ z)]
        exact WithTop.untop₀_nonneg.mpr hU_nn
      have hF_neg : ((divisor F univ z)⁻) = 0 := by
        rw [negPart_eq_zero, divisor_apply hF.meromorphicOn (mem_univ z)]
        exact WithTop.untop₀_nonneg.mpr hF_nn
      have hsub_le := divisor_negPart_sub_le hU.logDeriv hF.logDeriv z
      have hldU_le := divisor_logDeriv_negPart_le hU hU_ntop z
      have hldF_le := divisor_logDeriv_negPart_le hF hF_ntop z
      simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
        Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.truncate_apply,
        Function.locallyFinsuppWithin.posPart_apply] at hsub_le hldU_le hldF_le
      rw [hU_neg] at hldU_le
      rw [hF_neg] at hldF_le
      simp only [min_eq_left zero_le_one, add_zero] at hldU_le hldF_le
      linarith
  have hdiv_f_pos :
      (q - p) • (divisor f univ)⁻ ≤
        (divisor R univ)⁺ + (k * p + 1) • (divisor f univ)⁻.truncate₁ := by
    intro z
    simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.add_apply, Pi.smul_apply, Function.locallyFinsuppWithin.negPart_apply,
      Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.truncate_apply]
    simp only [nsmul_eq_mul]
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
    · obtain ⟨s, m, hs1, hdiv_f, hdiv_R, _, hm_ge⟩ :=
        th3_pole_order_R hP hQ hf.meromorphic hq_sub3 hR_m hR_ntop hUR_eq_H hneg
      rw [Function.locallyFinsuppWithin.negPart_apply] at hdiv_f
      rw [hdiv_f, hdiv_R, min_eq_right hs1, Nat.cast_sub hp_le_q]
      push_cast
      have hm_le_pos : m ≤ m⁺ := by rw [posPart_def]; exact le_max_left m 0
      nlinarith
    · have hf_neg : (divisor f univ z)⁻ = 0 := by
        rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z), negPart_eq_zero]
        exact WithTop.untop₀_nonneg.mpr hnn
      rw [hf_neg]
      simp only [mul_zero, zero_le_one, inf_of_le_left, add_zero]
      exact posPart_nonneg _
  obtain ⟨Croots, hCroots0, hCroots⟩ :=
    exists_truncatedLogCounting_finset_sum_le_mul_characteristic hf.meromorphic Q.roots.toFinset
  set CR := max |Real.log ‖R 0‖| |Real.log ‖meromorphicTrailingCoeffAt R 0‖|
  set S_tot : ℝ → ℝ := fun r ↦
    (p : ℝ) * proximity (fun w ↦ iteratedDeriv k f w / f w) ⊤ r +
      proximity (logDeriv F) ⊤ r + proximity (logDeriv V) ⊤ r + proximity R ⊤ r +
      (CQ + CP + Real.log 2 + CR + Croots)
  have hS_tot_small : IsSmallError f S_tot :=
    ((((((PaperLib.ValueDistribution.proximity_iteratedDeriv_div_isSmallError hf k).const_mul
      (p : ℝ)).add hldF_small).add hldV_small).add hR_prox_small).add (IsSmallError.of_const hf _))
  have hc_pos : (0 : ℝ) < (q : ℝ) - ((k + 1 : ℕ) : ℝ) * (p : ℝ) - (l : ℝ) - 1 := by
    have h1 : (k + 1) * p + l + 2 ≤ q := hq
    have h2 : ((k + 1 : ℕ) : ℝ) * (p : ℝ) + (l : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast h1
    linarith
  have hmain : ∀ᶠ r in atTop,
      ((q : ℝ) - ((k + 1 : ℕ) : ℝ) * (p : ℝ) - (l : ℝ) - 1) * characteristic f ⊤ r ≤
        truncatedLogCounting F 0 r + S_tot r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hN_R : logCounting R ⊤ r ≤ truncatedLogCounting F 0 r + truncatedLogCounting U 0 r := by
      have hle := Function.locallyFinsuppWithin.logCounting_le hdiv_R_neg hr1
      rw [map_add, Pi.add_apply] at hle
      simpa only [logCounting_top, truncatedLogCounting_zero] using hle
    have hN_U : truncatedLogCounting U 0 r ≤ (l : ℝ) * characteristic f ⊤ r + Croots :=
      (truncatedLogCounting_polynomial_comp_zero_le hQ hf.meromorphic hr1).trans (hCroots hr1)
    have hN_f : ((q : ℝ) - (p : ℝ)) * logCounting f ⊤ r ≤
        logCounting R 0 r + ((k : ℝ) * (p : ℝ) + 1) * truncatedLogCounting f ⊤ r := by
      have hle := Function.locallyFinsuppWithin.logCounting_le hdiv_f_pos hr1
      rw [map_add, map_nsmul, map_nsmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hp_le_q] at hle
      simpa only [logCounting_top, logCounting_zero, truncatedLogCounting_top, Nat.cast_add,
        Nat.cast_mul, Nat.cast_one] using hle
    have hfmt_R := proximity_inv_le_of_fmt hR_m r
    have hm_f := hprox_m_le r hr1
    have hNbar_le : truncatedLogCounting f ⊤ r ≤ characteristic f ⊤ r := by
      have h1 := truncatedLogCounting_le (f := f) (a := (⊤ : WithTop ℂ)) hr1
      have hm0 : 0 ≤ proximity f ⊤ r := proximity_nonneg r
      have hT : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
      linarith
    have hkp_nn : (0 : ℝ) ≤ (k : ℝ) * (p : ℝ) + 1 := by positivity
    have hkp_mul : ((k : ℝ) * (p : ℝ) + 1) * truncatedLogCounting f ⊤ r ≤
        ((k : ℝ) * (p : ℝ) + 1) * characteristic f ⊤ r :=
      mul_le_mul_of_nonneg_left hNbar_le hkp_nn
    have hT_split : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
    have hT_mul : ((q : ℝ) - (p : ℝ)) * characteristic f ⊤ r =
        ((q : ℝ) - (p : ℝ)) * proximity f ⊤ r + ((q : ℝ) - (p : ℝ)) * logCounting f ⊤ r := by
      rw [hT_split, mul_add]
    have hcoeff : ((q : ℝ) - ((k + 1 : ℕ) : ℝ) * (p : ℝ) - (l : ℝ) - 1) * characteristic f ⊤ r =
        ((q : ℝ) - (p : ℝ)) * characteristic f ⊤ r -
          ((l : ℝ) * characteristic f ⊤ r + ((k : ℝ) * (p : ℝ) + 1) * characteristic f ⊤ r) := by
      push_cast; ring
    rw [hcoeff, hT_mul]
    dsimp only [S_tot, CR]
    linarith
  exact infinite_zeroMultiplicity_of_isSmallError_le_truncatedLogCounting
    hf hS_tot_small hc_pos hmain

end Theorem3

/-! ### Section 3: Hayman's First-Derivative Corollary (`corollary4`) -/

section Corollary4

private lemma not_deriv_sub_const_mul_pow_eventuallyEq_zero {f : ℂ → ℂ} (hf : IsTranscendental f)
    {n : ℕ} (hn : 5 ≤ n) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    ¬ ((fun w ↦ deriv f w - a * f w ^ n - b) =ᶠ[codiscrete ℂ] 0) := by
  intro heq
  have hf_poles_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z := fun z ↦ by
    by_contra! hneg
    lift meromorphicOrderAt f z to ℤ using hneg.ne_top with m hm
    have hm_neg : m < 0 := by simpa [← hm] using hneg
    set s : ℤ := -m
    have hs1 : 1 ≤ s := by omega
    have hord_f : meromorphicOrderAt f z = ((-s : ℤ) : WithTop ℤ) := by
      rw [← hm]; congr 1; omega
    have hord_df : meromorphicOrderAt (deriv f) z = ((-(s + 1) : ℤ) : WithTop ℤ) := by
      simpa [iteratedDeriv_one] using meromorphicOrderAt_iteratedDeriv_of_pole hs1 hord_f 1
    have hord_pow : meromorphicOrderAt (fun w ↦ a * f w ^ n) z =
        ((-(n : ℤ) * s : ℤ) : WithTop ℤ) := by
      rw [show (fun w ↦ a * f w ^ n) = fun w ↦ a • (f w ^ n) from rfl,
        meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt ha,
        show (fun w ↦ f w ^ n) = f ^ n from rfl, meromorphicOrderAt_pow (hf.meromorphic z), hord_f,
        ← WithTop.coe_natCast, ← WithTop.coe_mul, WithTop.coe_inj]
      ring
    have hord_dfb : meromorphicOrderAt (fun w ↦ deriv f w - b) z =
        ((-(s + 1) : ℤ) : WithTop ℤ) := by
      rw [show (fun w ↦ deriv f w - b) = deriv f + fun _ ↦ -b from
        funext fun w ↦ sub_eq_add_neg _ _]
      have hlt : meromorphicOrderAt (deriv f) z < meromorphicOrderAt (fun _ : ℂ ↦ -b) z := by
        rw [hord_df]
        exact (WithTop.coe_lt_coe.mpr (by omega : -(s + 1) < 0)).trans_le
          analyticAt_const.meromorphicOrderAt_nonneg
      exact (meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-b) z) hlt).trans hord_df
    have heq' : (fun w ↦ a * f w ^ n) =ᶠ[codiscrete ℂ] fun w ↦ deriv f w - b :=
      heq.mono fun w hw ↦ by
        have hw' : deriv f w - a * f w ^ n - b = 0 := hw
        linear_combination -hw'
    have hord_eq : meromorphicOrderAt (fun w ↦ a * f w ^ n) z =
        meromorphicOrderAt (fun w ↦ deriv f w - b) z :=
      meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp heq' z)
    rw [hord_pow, hord_dfb, WithTop.coe_inj] at hord_eq
    have hn5_z : (5 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hle : ∀ᶠ r in atTop,
      ((n : ℝ) - 1) * characteristic f ⊤ r ≤
        proximity (fun w ↦ deriv f w / f w) ⊤ r +
          (Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hN0 : logCounting f ⊤ r = 0 :=
      logCounting_top_eq_zero_of_nonneg hf.meromorphic hf_poles_nn r
    have hT_eq : characteristic f ⊤ r = proximity f ⊤ r := by simp [characteristic, hN0]
    have heq_fn : (f ^ n) =ᶠ[codiscrete ℂ] fun w ↦ a⁻¹ * (deriv f w - b) :=
      heq.mono fun w hw ↦ by
        have hw' : deriv f w - a * f w ^ n - b = 0 := hw
        have h1 : a * f w ^ n = deriv f w - b := by linear_combination -hw'
        change f w ^ n = a⁻¹ * (deriv f w - b)
        field_simp [ha]
        rw [mul_comm]
        exact h1
    have h1 : (n : ℝ) * proximity f ⊤ r = proximity (f ^ n) ⊤ r := by
      simp [proximity_pow_top, nsmul_eq_mul]
    have h2 : proximity (f ^ n) ⊤ r = proximity (fun w ↦ a⁻¹ * (deriv f w - b)) ⊤ r :=
      proximity_congr_codiscrete heq_fn hr0
    have h3 : proximity (fun w ↦ a⁻¹ * (deriv f w - b)) ⊤ r ≤
        Real.posLog ‖a⁻¹‖ + proximity (fun w ↦ deriv f w - b) ⊤ r :=
      proximity_const_mul_top_le a⁻¹ (hf.meromorphic.deriv.sub (Meromorphic.const b)) r
    have h4 : proximity (fun w ↦ deriv f w - b) ⊤ r ≤
        proximity (deriv f) ⊤ r + Real.posLog ‖b‖ + Real.log 2 := by
      have h := proximity_sub_top_le hf.meromorphic.deriv (Meromorphic.const b) r
      simpa [proximity_const] using h
    have h5 : proximity (deriv f) ⊤ r ≤
        proximity (fun w ↦ deriv f w / f w) ⊤ r + proximity f ⊤ r :=
      proximity_deriv_top_le hf.meromorphic hr0
    rw [hT_eq]
    linarith
  have hS_small : IsSmallError f (fun r ↦
      proximity (fun w ↦ deriv f w / f w) ⊤ r +
        (Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 2)) :=
    (PaperLib.ValueDistribution.proximity_deriv_div_isSmallError hf).add
      (IsSmallError.of_const hf _)
  exact false_of_mul_characteristic_le_isSmallError hf hn1 hS_small hle

private lemma corollary4_pole_order_H {f : ℂ → ℂ} (hf : Meromorphic f) {n : ℕ} (hn : 5 ≤ n)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) {H : ℂ → ℂ} (hH : Meromorphic H)
    (hH_ntop : ∀ z, meromorphicOrderAt H z ≠ ⊤)
    (hHayman : (fun w ↦ a * f w ^ (n - 1) * H w) =ᶠ[codiscrete ℂ]
      fun w ↦ iteratedDeriv 2 f w -
        logDeriv (fun t ↦ deriv f t - a * f t ^ n - b) w * deriv f w +
        b * logDeriv (fun t ↦ deriv f t - a * f t ^ n - b) w)
    {z : ℂ} (hneg : meromorphicOrderAt f z < 0) :
    ∃ s kH : ℤ, 1 ≤ s ∧ (divisor f univ)⁻ z = s ∧ divisor H univ z = kH ∧ 1 ≤ kH ∧
      ((n : ℤ) - 2) * s - 2 ≤ kH := by
  set ψ : ℂ → ℂ := fun w ↦ deriv f w - a * f w ^ n - b
  have h2m : Meromorphic (iteratedDeriv 2 f) := meromorphic_iteratedDeriv hf 2
  have hfn_m : Meromorphic (fun w ↦ f w ^ n) := fun w ↦ (hf w).pow n
  have hψ : Meromorphic ψ := (hf.deriv.sub ((Meromorphic.const a).mul hfn_m)).sub
    (Meromorphic.const b)
  lift meromorphicOrderAt f z to ℤ using hneg.ne_top with m hm
  have hm_neg : m < 0 := by simpa [← hm] using hneg
  set s : ℤ := -m
  have hs1 : 1 ≤ s := by omega
  have hord_f : meromorphicOrderAt f z = ((-s : ℤ) : WithTop ℤ) := by
    rw [← hm]; congr 1; omega
  have hord_df : meromorphicOrderAt (deriv f) z = ((-(s + 1) : ℤ) : WithTop ℤ) := by
    simpa [iteratedDeriv_one] using meromorphicOrderAt_iteratedDeriv_of_pole hs1 hord_f 1
  have hord_d2f : meromorphicOrderAt (iteratedDeriv 2 f) z =
      ((-(s + 2) : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_iteratedDeriv_of_pole hs1 hord_f 2
  have hord_pow : meromorphicOrderAt (fun w ↦ a * f w ^ n) z =
      ((-(n : ℤ) * s : ℤ) : WithTop ℤ) := by
    rw [show (fun w ↦ a * f w ^ n) = fun w ↦ a • (f w ^ n) from rfl,
      meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt ha,
      show (fun w ↦ f w ^ n) = f ^ n from rfl, meromorphicOrderAt_pow (hf z), hord_f,
      ← WithTop.coe_natCast, ← WithTop.coe_mul, WithTop.coe_inj]
    ring
  have hord_dfb : meromorphicOrderAt (fun w ↦ deriv f w - b) z =
      ((-(s + 1) : ℤ) : WithTop ℤ) := by
    rw [show (fun w ↦ deriv f w - b) = deriv f + fun _ ↦ -b from
      funext fun w ↦ sub_eq_add_neg _ _]
    have hlt : meromorphicOrderAt (deriv f) z < meromorphicOrderAt (fun _ : ℂ ↦ -b) z := by
      rw [hord_df]
      exact (WithTop.coe_lt_coe.mpr (by omega : -(s + 1) < 0)).trans_le
        analyticAt_const.meromorphicOrderAt_nonneg
    exact (meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-b) z) hlt).trans hord_df
  have hord_ψ : meromorphicOrderAt ψ z = ((-(n : ℤ) * s : ℤ) : WithTop ℤ) := by
    have hψ_eq : ψ = (fun w ↦ -(a * f w ^ n)) + (fun w ↦ deriv f w - b) :=
      funext fun w ↦ by simp only [ψ, Pi.add_apply]; ring
    rw [hψ_eq]
    have hn5_z : (5 : ℤ) ≤ n := by exact_mod_cast hn
    have hlt : meromorphicOrderAt (fun w ↦ -(a * f w ^ n)) z <
        meromorphicOrderAt (fun w ↦ deriv f w - b) z := by
      rw [← meromorphicOrderAt_fun_neg, hord_pow, hord_dfb]
      exact WithTop.coe_lt_coe.mpr (by nlinarith)
    have hdfbm : MeromorphicAt (fun w ↦ deriv f w - b) z :=
      (hf.deriv.sub (Meromorphic.const b)) z
    rw [meromorphicOrderAt_add_eq_left_of_lt hdfbm hlt, ← meromorphicOrderAt_fun_neg, hord_pow]
  have hldψ_ord : meromorphicOrderAt (logDeriv ψ) z = (-1 : WithTop ℤ) :=
    meromorphicOrderAt_logDeriv_eq_neg_one_of_ne_zero
      (by
        have hn5_z : (5 : ℤ) ≤ n := by exact_mod_cast hn
        nlinarith : -(n : ℤ) * s ≠ 0) hord_ψ
  have hrhs_ge : ((-(s + 2) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt
        (fun w ↦ iteratedDeriv 2 f w - logDeriv ψ w * deriv f w + b * logDeriv ψ w) z := by
    have hm1 : ((-(s + 2) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (iteratedDeriv 2 f) z := by
      rw [hord_d2f]
    have hm2 : ((-(s + 2) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun w ↦ -(logDeriv ψ w * deriv f w)) z := by
      rw [← meromorphicOrderAt_fun_neg]
      change ((-(s + 2) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv ψ * deriv f) z
      rw [meromorphicOrderAt_mul (hψ.logDeriv z) (hf.deriv z), hldψ_ord, hord_df,
        show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add,
        WithTop.coe_le_coe]
      omega
    have hm3 : ((-(s + 2) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun w ↦ b * logDeriv ψ w) z := by
      change ((-(s + 2) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt ((fun _ : ℂ ↦ b) * logDeriv ψ) z
      rw [meromorphicOrderAt_mul (MeromorphicAt.const b z) (hψ.logDeriv z), hldψ_ord]
      by_cases hb : b = 0
      · simp [hb, meromorphicOrderAt_const]
      · simp only [meromorphicOrderAt_const, hb, ite_false, zero_add]
        rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe]
        omega
    have hadd1 := (le_min hm1 hm2).trans
      (meromorphicOrderAt_add (h2m z) ((hψ.logDeriv.mul hf.deriv).neg z))
    have hadd2 := (le_min hadd1 hm3).trans
      (meromorphicOrderAt_add ((h2m.add (hψ.logDeriv.mul hf.deriv).neg) z)
        (((Meromorphic.const b).mul hψ.logDeriv) z))
    convert hadd2 using 2
  have hLHS_ord :
      meromorphicOrderAt (fun w ↦ a * f w ^ (n - 1)) z + meromorphicOrderAt H z =
        meromorphicOrderAt
          (fun w ↦ iteratedDeriv 2 f w - logDeriv ψ w * deriv f w + b * logDeriv ψ w) z := by
    have hfn1_m : Meromorphic (fun w ↦ f w ^ (n - 1)) := fun w ↦ (hf w).pow (n - 1)
    change meromorphicOrderAt (((fun _ : ℂ ↦ a) * fun w ↦ f w ^ (n - 1))) z +
      meromorphicOrderAt H z = _
    rw [← meromorphicOrderAt_mul (((Meromorphic.const a).mul hfn1_m) z) (hH z)]
    exact meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hHayman z)
  have hpow1_ord : meromorphicOrderAt (fun w ↦ a * f w ^ (n - 1)) z =
      ((-((n - 1 : ℕ) : ℤ) * s : ℤ) : WithTop ℤ) := by
    rw [show (fun w ↦ a * f w ^ (n - 1)) = fun w ↦ a • (f w ^ (n - 1)) from rfl,
      meromorphicOrderAt_fun_const_smul_eq_meromorphicOrderAt ha,
      show (fun w ↦ f w ^ (n - 1)) = f ^ (n - 1) from rfl, meromorphicOrderAt_pow (hf z),
      hord_f, ← WithTop.coe_natCast, ← WithTop.coe_mul, WithTop.coe_inj]
    ring
  lift meromorphicOrderAt H z to ℤ using hH_ntop z with kH hkH
  have hkH_ge : ((n : ℤ) - 2) * s - 2 ≤ kH := by
    have hLHS_ord' :
        ((-((n - 1 : ℕ) : ℤ) * s : ℤ) : WithTop ℤ) + (kH : WithTop ℤ) =
          meromorphicOrderAt
            (fun w ↦ iteratedDeriv 2 f w - logDeriv ψ w * deriv f w + b * logDeriv ψ w) z := by
      rwa [hpow1_ord] at hLHS_ord
    have h1 : ((-(s + 2) : ℤ) : WithTop ℤ) ≤
        ((-((n - 1 : ℕ) : ℤ) * s : ℤ) : WithTop ℤ) + (kH : WithTop ℤ) :=
      hrhs_ge.trans_eq hLHS_ord'.symm
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h1
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hn1] at h1
    nlinarith
  have hkH_pos : 1 ≤ kH := by
    have hn5_z : (5 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hdiv_f : (divisor f univ)⁻ z = s := by
    rw [Function.locallyFinsuppWithin.negPart_apply, divisor_apply hf.meromorphicOn (mem_univ z),
      hord_f, WithTop.untop₀_coe, negPart_def]
    omega
  have hdiv_H : divisor H univ z = kH := by
    rw [divisor_apply hH.meromorphicOn (mem_univ z), ← hkH, WithTop.untop₀_coe]
  exact ⟨s, kH, hs1, hdiv_f, hdiv_H, hkH_pos, hkH_ge⟩

/-- If `f : ℂ → ℂ` is transcendental meromorphic, `5 ≤ n`, and `a ≠ 0`, then
`z ↦ deriv f z - a * f z ^ n - b` has infinitely many zeros in `ℂ` for every `b : ℂ`. -/
theorem corollary4 {f : ℂ → ℂ} (hf : IsTranscendental f) {n : ℕ} (hn : 5 ≤ n) {a : ℂ} (ha : a ≠ 0)
    (b : ℂ) :
    {z : ℂ | 0 < zeroMultiplicity (fun w ↦ deriv f w - a * f w ^ n - b) z}.Infinite := by
  set ψ : ℂ → ℂ := fun w ↦ deriv f w - a * f w ^ n - b
  set H : ℂ → ℂ := fun w ↦ (n : ℂ) * deriv f w - logDeriv ψ w * f w
  have hm := hf.meromorphic
  have h2m : Meromorphic (iteratedDeriv 2 f) := meromorphic_iteratedDeriv hm 2
  have hfn_m : Meromorphic (fun w ↦ f w ^ n) := fun w ↦ (hm w).pow n
  have hfn2_m : Meromorphic (fun w ↦ f w ^ (n - 2)) := fun w ↦ (hm w).pow (n - 2)
  have hψ : Meromorphic ψ := (hm.deriv.sub ((Meromorphic.const a).mul hfn_m)).sub
    (Meromorphic.const b)
  have hH : Meromorphic H := ((Meromorphic.const (n : ℂ)).mul hm.deriv).sub (hψ.logDeriv.mul hm)
  have hψ0 : ¬ (ψ =ᶠ[codiscrete ℂ] 0) :=
    not_deriv_sub_const_mul_pow_eventuallyEq_zero hf hn ha b
  have hψ_ntop : ∀ z, meromorphicOrderAt ψ z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hψ hψ0
  have hf_ne : ∀ᶠ w in codiscrete ℂ, f w ≠ 0 :=
    eventually_ne_zero_of_not_eventuallyEq_zero hm fun h0 ↦
      hf.not_eventuallyEq_codiscrete_const ⟨0, h0⟩
  have hψ_ne : ∀ᶠ w in codiscrete ℂ, ψ w ≠ 0 :=
    eventually_ne_zero_of_not_eventuallyEq_zero hψ hψ0
  have hHayman : (fun w ↦ a * f w ^ (n - 1) * H w) =ᶠ[codiscrete ℂ]
      fun w ↦ iteratedDeriv 2 f w - logDeriv ψ w * deriv f w + b * logDeriv ψ w := by
    filter_upwards [hm.meromorphicOn.analyticAt_mem_codiscreteWithin, hψ_ne] with w hfa hψw
    have hd_f : HasDerivAt f (deriv f w) w := hfa.differentiableAt.hasDerivAt
    have hd_df : HasDerivAt (deriv f) (iteratedDeriv 2 f w) w := by
      have h := hfa.deriv.differentiableAt.hasDerivAt
      rwa [show deriv (deriv f) w = iteratedDeriv 2 f w by
        rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
    have hd_pow : HasDerivAt (fun t ↦ a * f t ^ n) (a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) w :=
      (hd_f.pow n).const_mul a
    have hd_ψ : HasDerivAt ψ
        (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) w :=
      (hd_df.sub hd_pow).sub_const b
    have hpow_n : f w ^ (n - 1) * f w = f w ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hld : logDeriv ψ w =
        (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) / ψ w := by
      rw [logDeriv_apply, hd_ψ.deriv]
    have hψ_def : ψ w = deriv f w - a * f w ^ n - b := rfl
    have h1 : a * f w ^ (n - 1) * H w * ψ w =
        a * (n : ℂ) * f w ^ (n - 1) * deriv f w * ψ w -
          (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) * (a * f w ^ n) := by
      dsimp only [H]
      rw [hld]
      calc a * f w ^ (n - 1) * ((n : ℂ) * deriv f w -
              (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) / ψ w * f w) *
            ψ w
          = a * (n : ℂ) * f w ^ (n - 1) * deriv f w * ψ w -
              a * (f w ^ (n - 1) * f w) *
                ((iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) / ψ w * ψ w) :=
            by ring
        _ = _ := by rw [hpow_n, div_mul_cancel₀ _ hψw]; ring
    have h2 : (iteratedDeriv 2 f w - logDeriv ψ w * deriv f w + b * logDeriv ψ w) * ψ w =
        a * (n : ℂ) * f w ^ (n - 1) * deriv f w * ψ w -
          (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) * (a * f w ^ n) := by
      rw [hld]
      have hmul_ψ : ∀ u : ℂ, u / ψ w * ψ w = u := fun u ↦ div_mul_cancel₀ u hψw
      calc (iteratedDeriv 2 f w -
              (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) / ψ w * deriv f w +
              b * ((iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) / ψ w)) * ψ w
          = iteratedDeriv 2 f w * ψ w -
              ((iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) * deriv f w) /
                ψ w * ψ w +
              (b * (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w))) / ψ w * ψ w :=
            by ring
        _ = iteratedDeriv 2 f w * ψ w -
              (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) * deriv f w +
              b * (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) := by
            rw [hmul_ψ, hmul_ψ]
        _ = a * (n : ℂ) * f w ^ (n - 1) * deriv f w * ψ w -
              (iteratedDeriv 2 f w - a * ((n : ℂ) * f w ^ (n - 1) * deriv f w)) *
                (a * f w ^ n) := by
            rw [hψ_def]; ring
    exact mul_right_cancel₀ hψw (h1.trans h2.symm)
  have hH0 : ¬ (H =ᶠ[codiscrete ℂ] 0) := by
    intro h0
    have hfn0 : ¬ ((fun w ↦ f w ^ n) =ᶠ[codiscrete ℂ] 0) := fun hfn ↦ by
      have hf0 : f =ᶠ[codiscrete ℂ] 0 := hfn.mono fun w hw ↦ by
        by_contra hne
        exact pow_ne_zero n hne hw
      exact hf.not_eventuallyEq_codiscrete_const ⟨0, hf0⟩
    have hld : logDeriv ψ =ᶠ[codiscrete ℂ] logDeriv (fun w ↦ f w ^ n) := by
      filter_upwards [h0, hm.meromorphicOn.analyticAt_mem_codiscreteWithin, hf_ne, hψ_ne] with
        w hHw hfa hfw hψw
      have hHw' : (n : ℂ) * deriv f w - logDeriv ψ w * f w = 0 := hHw
      have hld_fn : logDeriv (fun t ↦ f t ^ n) w = (n : ℂ) * logDeriv f w := by
        have hd_fn : HasDerivAt (fun t ↦ f t ^ n) ((n : ℂ) * f w ^ (n - 1) * deriv f w) w :=
          hfa.differentiableAt.hasDerivAt.pow n
        rw [logDeriv_apply, hd_fn.deriv, logDeriv_apply]
        have hpow_n : f w ^ (n - 1) * f w = f w ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
        have hfn_ne : f w ^ n ≠ 0 := pow_ne_zero n hfw
        field_simp [hfw, hfn_ne]
        rw [mul_assoc (n : ℂ) (deriv f w) (f w ^ n), ← hpow_n]
        ring
      rw [hld_fn, logDeriv_apply]
      have hlogψ : logDeriv ψ w = (n : ℂ) * (deriv f w / f w) := by
        have h1 : logDeriv ψ w * f w = (n : ℂ) * deriv f w := by linear_combination -hHw'
        calc logDeriv ψ w = (logDeriv ψ w * f w) / f w := (mul_div_cancel_right₀ _ hfw).symm
          _ = ((n : ℂ) * deriv f w) / f w := by rw [h1]
          _ = (n : ℂ) * (deriv f w / f w) := by ring
      exact hlogψ
    obtain ⟨c, hc0, hc_eq⟩ := exists_eventuallyEq_const_mul_of_logDeriv_eq hψ hfn_m hψ0 hfn0 hld
    by_cases hac : a + c = 0
    · have hdf_b : deriv f =ᶠ[codiscrete ℂ] fun _ ↦ b := hc_eq.mono fun w hw ↦ by
        have hw' : deriv f w - a * f w ^ n - b = c * f w ^ n := hw
        have hw'' : deriv f w - b = (a + c) * f w ^ n := by linear_combination hw'
        rw [hac, zero_mul] at hw''
        exact sub_eq_zero.mp hw''
      exact hf.not_iteratedDeriv_eventuallyEq_const 1 ⟨b, by simpa [iteratedDeriv_one] using hdf_b⟩
    · have hbad : (fun w ↦ deriv f w - (a + c) * f w ^ n - b) =ᶠ[codiscrete ℂ] 0 :=
        hc_eq.mono fun w hw ↦ by
          have hw' : deriv f w - a * f w ^ n - b = c * f w ^ n := hw
          change deriv f w - (a + c) * f w ^ n - b = 0
          linear_combination hw'
      exact not_deriv_sub_const_mul_pow_eventuallyEq_zero hf hn hac b hbad
  have hH_ntop : ∀ z, meromorphicOrderAt H z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hH hH0
  obtain ⟨Sdf, hSdf_small, hSdf⟩ :=
    PaperLib.ValueDistribution.characteristic_deriv_le_two_mul_add hf
  have hTψ_small :
      IsSmallError f (fun r ↦ Sdf r + Real.posLog ‖a‖ + Real.posLog ‖b‖ + 2 * Real.log 2) :=
    (((hSdf_small.add (IsSmallError.of_const hf _)).add (IsSmallError.of_const hf _)).add
      (IsSmallError.of_const hf _))
  have hTψ_le : ∀ᶠ r in atTop,
      characteristic ψ ⊤ r ≤
        ((n : ℝ) + 2) * characteristic f ⊤ r +
          (Sdf r + Real.posLog ‖a‖ + Real.posLog ‖b‖ + 2 * Real.log 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hSdf] with r hr1 hrdf
    have h1 := characteristic_sub_const_le (hm.deriv.sub ((Meromorphic.const a).mul hfn_m)) b r
    have h2 : characteristic (fun w ↦ deriv f w - a * f w ^ n) ⊤ r ≤
        characteristic (deriv f) ⊤ r + characteristic (fun w ↦ a * f w ^ n) ⊤ r + Real.log 2 := by
      have hdiv_neg :
          divisor (-(fun w ↦ a * f w ^ n)) univ = divisor (fun w ↦ a * f w ^ n) univ := by
        ext z
        have hfn_a : Meromorphic (fun w ↦ a * f w ^ n) := (Meromorphic.const a).mul hfn_m
        rw [divisor_apply hfn_a.neg.meromorphicOn (mem_univ z),
          divisor_apply hfn_a.meromorphicOn (mem_univ z)]
        change (meromorphicOrderAt (-(fun w ↦ a * f w ^ n)) z).untop₀ =
          (meromorphicOrderAt (fun w ↦ a * f w ^ n) z).untop₀
        rw [← meromorphicOrderAt_neg]
      have hneg : characteristic (-(fun w ↦ a * f w ^ n)) ⊤ r =
          characteristic (fun w ↦ a * f w ^ n) ⊤ r := by
        simp [characteristic, proximity_top, logCounting_top, hdiv_neg]
      have hadd := characteristic_add_top_le hm.deriv ((Meromorphic.const a).mul hfn_m).neg hr1
      change characteristic (fun w ↦ deriv f w - a * f w ^ n) ⊤ r ≤
        characteristic (deriv f) ⊤ r + characteristic (-(fun w ↦ a * f w ^ n)) ⊤ r +
          Real.log 2 at hadd
      linarith
    have h3 : characteristic (fun w ↦ a * f w ^ n) ⊤ r ≤
        Real.posLog ‖a‖ + (n : ℝ) * characteristic f ⊤ r := by
      have hm1 := characteristic_mul_top_le_add (Meromorphic.const a) hfn_m hr1
      have ha_c : characteristic (fun _ : ℂ ↦ a) ⊤ r = Real.posLog ‖a‖ := by
        simp [characteristic_const]
      have hfn_c : characteristic (fun w ↦ f w ^ n) ⊤ r = (n : ℝ) * characteristic f ⊤ r := by
        have hp := characteristic_pow_top (f := f) (n := n) hm
        change characteristic (f ^ n) ⊤ r = (n : ℝ) * characteristic f ⊤ r
        rw [hp, Pi.smul_apply, nsmul_eq_mul]
      change characteristic (fun w ↦ a * f w ^ n) ⊤ r ≤
        characteristic (fun _ : ℂ ↦ a) ⊤ r + characteristic (fun w ↦ f w ^ n) ⊤ r at hm1
      linarith
    have h1' : characteristic ψ ⊤ r ≤
        characteristic (fun w ↦ deriv f w - a * f w ^ n) ⊤ r + Real.posLog ‖b‖ + Real.log 2 := h1
    linarith
  have hldψ_small : IsSmallError f (fun r ↦ proximity (logDeriv ψ) ⊤ r) :=
    isSmallError_proximity_logDeriv_of_characteristic_le hf hψ hTψ_small hTψ_le
  have hH_prox_le : ∀ r : ℝ, 1 ≤ r →
      proximity H ⊤ r ≤
        proximity f ⊤ r + Real.posLog ‖(n : ℂ)‖ + proximity (logDeriv f) ⊤ r +
          proximity (logDeriv ψ) ⊤ r + Real.log 2 := by
    intro r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hfac : H =ᶠ[codiscrete ℂ] f * fun w ↦ (n : ℂ) * logDeriv f w - logDeriv ψ w :=
      hf_ne.mono fun w hfw ↦ by
        simp only [H, Pi.mul_apply, logDeriv_apply]
        field_simp [hfw]
    have h1 : proximity H ⊤ r ≤
        proximity f ⊤ r + proximity (fun w ↦ (n : ℂ) * logDeriv f w - logDeriv ψ w) ⊤ r := by
      rw [proximity_congr_codiscrete hfac hr0]
      exact proximity_mul_top_le hm
        (((Meromorphic.const (n : ℂ)).mul hm.logDeriv).sub hψ.logDeriv) r
    have h2 : proximity (fun w ↦ (n : ℂ) * logDeriv f w - logDeriv ψ w) ⊤ r ≤
        proximity (fun w ↦ (n : ℂ) * logDeriv f w) ⊤ r + proximity (logDeriv ψ) ⊤ r + Real.log 2 :=
      proximity_sub_top_le ((Meromorphic.const (n : ℂ)).mul hm.logDeriv) hψ.logDeriv r
    have h3 := proximity_const_mul_top_le (n : ℂ) hm.logDeriv r
    linarith
  have hfn2H_prox_le : ∀ r : ℝ, 1 ≤ r →
      proximity (fun w ↦ f w ^ (n - 2) * H w) ⊤ r ≤
        proximity H ⊤ r + proximity (fun w ↦ iteratedDeriv 2 f w / f w) ⊤ r +
          proximity (fun w ↦ deriv f w / f w) ⊤ r + 2 * proximity (logDeriv ψ) ⊤ r +
          (Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 3) := by
    intro r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    set G₁ : ℂ → ℝ := fun w ↦ Real.posLog ‖f w ^ (n - 2) * H w‖
    set G₂ : ℂ → ℝ := fun w ↦
      Real.posLog ‖H w‖ + (Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 3) +
        Real.posLog ‖iteratedDeriv 2 f w / f w‖ + Real.posLog ‖deriv f w / f w‖ +
        2 * Real.posLog ‖logDeriv ψ w‖
    have hpt : ∀ᶠ w in codiscreteWithin (sphere (0 : ℂ) |r|), G₁ w ≤ G₂ w := by
      have hcod := codiscreteWithin_mono (subset_univ (sphere (0 : ℂ) |r|))
        (hf_ne.and hHayman)
      filter_upwards [hcod] with w ⟨hfw, hHay⟩
      have hG₁_nn : 0 ≤ Real.posLog ‖H w‖ := Real.posLog_nonneg
      have hextra_nn : 0 ≤ (Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 3) +
          Real.posLog ‖iteratedDeriv 2 f w / f w‖ + Real.posLog ‖deriv f w / f w‖ +
          2 * Real.posLog ‖logDeriv ψ w‖ := by
        have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        linarith [Real.posLog_nonneg (x := ‖a⁻¹‖), Real.posLog_nonneg (x := ‖b‖),
          Real.posLog_nonneg (x := ‖iteratedDeriv 2 f w / f w‖),
          Real.posLog_nonneg (x := ‖deriv f w / f w‖),
          Real.posLog_nonneg (x := ‖logDeriv ψ w‖)]
      rcases le_or_gt ‖f w‖ 1 with hle1 | hgt1
      · have hnorm_le : ‖f w ^ (n - 2) * H w‖ ≤ ‖H w‖ := by
          rw [norm_mul, norm_pow]
          have hpow1 : ‖f w‖ ^ (n - 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hle1
          calc ‖f w‖ ^ (n - 2) * ‖H w‖ ≤ 1 * ‖H w‖ :=
              mul_le_mul_of_nonneg_right hpow1 (norm_nonneg _)
            _ = ‖H w‖ := one_mul _
        have hpl := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hnorm_le
        dsimp only [G₁, G₂]
        linarith
      · have hpow_split : f w ^ (n - 1) = f w ^ (n - 2) * f w := by
          rw [← pow_succ, show (n - 2) + 1 = n - 1 by omega]
        have heq_w : f w ^ (n - 2) * H w =
            a⁻¹ * (iteratedDeriv 2 f w / f w - logDeriv ψ w * (deriv f w / f w) +
              b * logDeriv ψ w / f w) := by
          have hmul : a * f w * (f w ^ (n - 2) * H w) =
              a * f w ^ (n - 1) * H w := by
            calc a * f w * (f w ^ (n - 2) * H w) = a * (f w ^ (n - 2) * f w) * H w := by ring
              _ = a * f w ^ (n - 1) * H w := by rw [← hpow_split]
          have hstep : a * f w * (f w ^ (n - 2) * H w) =
              iteratedDeriv 2 f w - logDeriv ψ w * deriv f w + b * logDeriv ψ w :=
            hmul.trans hHay
          calc f w ^ (n - 2) * H w
              = (a * f w)⁻¹ * (a * f w * (f w ^ (n - 2) * H w)) := by
                  field_simp [ha, hfw]
            _ = (a * f w)⁻¹ *
                  (iteratedDeriv 2 f w - logDeriv ψ w * deriv f w + b * logDeriv ψ w) := by
                  rw [hstep]
            _ = a⁻¹ * (iteratedDeriv 2 f w / f w - logDeriv ψ w * (deriv f w / f w) +
                  b * logDeriv ψ w / f w) := by
                  field_simp [ha, hfw]
        have hdiv_f_le : ‖b * logDeriv ψ w / f w‖ ≤ ‖b‖ * ‖logDeriv ψ w‖ := by
          rw [norm_div, norm_mul]
          exact div_le_self (mul_nonneg (norm_nonneg b) (norm_nonneg (logDeriv ψ w))) hgt1.le
        have hnorm_rhs : ‖f w ^ (n - 2) * H w‖ ≤
            ‖a⁻¹‖ * (‖iteratedDeriv 2 f w / f w‖ + ‖logDeriv ψ w‖ * ‖deriv f w / f w‖ +
              ‖b‖ * ‖logDeriv ψ w‖) := by
          rw [heq_w, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h1 := norm_add_le (iteratedDeriv 2 f w / f w - logDeriv ψ w * (deriv f w / f w))
            (b * logDeriv ψ w / f w)
          have h2 := norm_sub_le (iteratedDeriv 2 f w / f w) (logDeriv ψ w * (deriv f w / f w))
          rw [norm_mul] at h2
          linarith
        have hpl1 := (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _))
          hnorm_rhs).trans Real.posLog_mul
        have hsum3 : Real.posLog (‖iteratedDeriv 2 f w / f w‖ +
            ‖logDeriv ψ w‖ * ‖deriv f w / f w‖ + ‖b‖ * ‖logDeriv ψ w‖) ≤
            Real.log 3 + Real.posLog ‖iteratedDeriv 2 f w / f w‖ +
              Real.posLog (‖logDeriv ψ w‖ * ‖deriv f w / f w‖) +
              Real.posLog (‖b‖ * ‖logDeriv ψ w‖) := by
          have h := Real.posLog_sum Finset.univ
            ![‖iteratedDeriv 2 f w / f w‖, ‖logDeriv ψ w‖ * ‖deriv f w / f w‖,
              ‖b‖ * ‖logDeriv ψ w‖]
          simpa [Fin.sum_univ_three, add_assoc] using h
        have hm1 : Real.posLog (‖logDeriv ψ w‖ * ‖deriv f w / f w‖) ≤
            Real.posLog ‖logDeriv ψ w‖ + Real.posLog ‖deriv f w / f w‖ := Real.posLog_mul
        have hm2 : Real.posLog (‖b‖ * ‖logDeriv ψ w‖) ≤
            Real.posLog ‖b‖ + Real.posLog ‖logDeriv ψ w‖ := Real.posLog_mul
        dsimp only [G₁, G₂]
        linarith
    have hG₁_int : CircleIntegrable G₁ 0 r :=
      (hfn2_m.mul hH).meromorphicOn.circleIntegrable_posLog_norm
    have hInt_H : CircleIntegrable (fun w ↦ Real.posLog ‖H w‖) 0 r :=
      hH.meromorphicOn.circleIntegrable_posLog_norm
    have hInt_c :
        CircleIntegrable (fun _ : ℂ ↦ Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 3) 0 r :=
      circleIntegrable_const _ 0 r
    have hInt_f2 : CircleIntegrable (fun w ↦ Real.posLog ‖iteratedDeriv 2 f w / f w‖) 0 r :=
      (h2m.div hm).meromorphicOn.circleIntegrable_posLog_norm
    have hInt_f1 : CircleIntegrable (fun w ↦ Real.posLog ‖deriv f w / f w‖) 0 r :=
      (hm.deriv.div hm).meromorphicOn.circleIntegrable_posLog_norm
    have hInt_ldψ : CircleIntegrable (fun w ↦ 2 * Real.posLog ‖logDeriv ψ w‖) 0 r :=
      hψ.logDeriv.meromorphicOn.circleIntegrable_posLog_norm.const_mul 2
    have hInt_Hc : CircleIntegrable (fun w ↦
        Real.posLog ‖H w‖ + (Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 3)) 0 r :=
      hInt_H.add hInt_c
    have hInt_Hcf2 : CircleIntegrable (fun w ↦
        Real.posLog ‖H w‖ + (Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 3) +
          Real.posLog ‖iteratedDeriv 2 f w / f w‖) 0 r :=
      hInt_Hc.add hInt_f2
    have hInt_Hcf21 : CircleIntegrable (fun w ↦
        Real.posLog ‖H w‖ + (Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 3) +
          Real.posLog ‖iteratedDeriv 2 f w / f w‖ + Real.posLog ‖deriv f w / f w‖) 0 r :=
      hInt_Hcf2.add hInt_f1
    have hG₂_int : CircleIntegrable G₂ 0 r := hInt_Hcf21.add hInt_ldψ
    have heq_min : G₁ =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] fun w ↦ min (G₁ w) (G₂ w) :=
      hpt.mono fun _ hw ↦ (min_eq_left hw).symm
    have havg_le : circleAverage G₁ 0 r ≤ circleAverage G₂ 0 r := by
      rw [circleAverage_congr_codiscreteWithin heq_min hr0]
      exact circleAverage_mono (hG₁_int.congr_codiscreteWithin heq_min) hG₂_int
        fun _ _ ↦ min_le_right _ _
    have hG₂_avg : circleAverage G₂ 0 r =
        proximity H ⊤ r + (Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ + Real.log 3) +
          proximity (fun w ↦ iteratedDeriv 2 f w / f w) ⊤ r +
          proximity (fun w ↦ deriv f w / f w) ⊤ r + 2 * proximity (logDeriv ψ) ⊤ r := by
      dsimp only [G₂]
      rw [circleAverage_fun_add hInt_Hcf21 hInt_ldψ,
        circleAverage_fun_add hInt_Hcf2 hInt_f1,
        circleAverage_fun_add hInt_Hc hInt_f2,
        circleAverage_fun_add hInt_H hInt_c, circleAverage_const]
      have h2_avg : circleAverage (fun w ↦ 2 * Real.posLog ‖logDeriv ψ w‖) 0 r =
          2 * proximity (logDeriv ψ) ⊤ r := by
        simpa [proximity_top, smul_eq_mul] using
          circleAverage_fun_smul (a := (2 : ℝ)) (f := fun w ↦ Real.posLog ‖logDeriv ψ w‖)
            (c := 0) (R := r)
      rw [h2_avg]
      rfl
    change circleAverage G₁ 0 r ≤ _
    linarith
  have hdiv_H_neg : (divisor H univ)⁻ ≤ (divisor ψ univ)⁺.truncate₁ := by
    intro z
    simp only [Function.locallyFinsuppWithin.negPart_apply,
      Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.posPart_apply]
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
    · obtain ⟨_, kH, _, _, hdiv_H, hkH_pos, _⟩ :=
        corollary4_pole_order_H hm hn ha b hH hH_ntop hHayman hneg
      rw [hdiv_H, negPart_def]
      have h0 : max (-kH) 0 = 0 := by omega
      rw [h0]
      exact le_min (posPart_nonneg _) zero_le_one
    · have hdf_nn : 0 ≤ meromorphicOrderAt (deriv f) z := by
        simpa [iteratedDeriv_one] using meromorphicOrderAt_iteratedDeriv_nonneg hm hnn 1
      have hψ_nn : 0 ≤ meromorphicOrderAt ψ z := by
        obtain ⟨g, hg_an, hfg⟩ := (hm z).meromorphicOrderAt_nonneg_iff.mp hnn
        have hd_eq : deriv f =ᶠ[𝓝[≠] z] deriv g := hfg.nhdsNE_deriv
        have hψ_eq : ψ =ᶠ[𝓝[≠] z] fun w ↦ deriv g w - a * g w ^ n - b := by
          filter_upwards [hfg, hd_eq] with w hfw hdw
          simp [ψ, hfw, hdw]
        rw [meromorphicOrderAt_congr hψ_eq]
        exact ((hg_an.deriv.sub (analyticAt_const.mul (hg_an.pow n))).sub
          analyticAt_const).meromorphicOrderAt_nonneg
      have hsub_le : ((divisor H univ z)⁻) ≤
          ((divisor ((fun _ : ℂ ↦ (n : ℂ)) * deriv f) univ z)⁻) +
            ((divisor (logDeriv ψ * f) univ z)⁻) :=
        divisor_negPart_sub_le ((Meromorphic.const (n : ℂ)).mul hm.deriv)
          (hψ.logDeriv.mul hm) z
      have hmul_le := divisor_negPart_mul_le hψ.logDeriv hm z
      have hndf_neg : ((divisor ((fun _ : ℂ ↦ (n : ℂ)) * deriv f) univ z)⁻) = 0 := by
        rw [negPart_eq_zero,
          divisor_apply ((Meromorphic.const (n : ℂ)).mul hm.deriv).meromorphicOn (mem_univ z)]
        refine WithTop.untop₀_nonneg.mpr ?_
        rw [meromorphicOrderAt_mul (MeromorphicAt.const (n : ℂ) z) (hm.deriv z)]
        exact add_nonneg analyticAt_const.meromorphicOrderAt_nonneg hdf_nn
      have hf_neg : ((divisor f univ z)⁻) = 0 := by
        rw [negPart_eq_zero, divisor_apply hm.meromorphicOn (mem_univ z)]
        exact WithTop.untop₀_nonneg.mpr hnn
      have hψ_neg : ((divisor ψ univ z)⁻) = 0 := by
        rw [negPart_eq_zero, divisor_apply hψ.meromorphicOn (mem_univ z)]
        exact WithTop.untop₀_nonneg.mpr hψ_nn
      have hldψ_le := divisor_logDeriv_negPart_le hψ hψ_ntop z
      simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
        Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.truncate_apply,
        Function.locallyFinsuppWithin.posPart_apply] at hmul_le hldψ_le
      rw [hndf_neg, zero_add] at hsub_le
      rw [hf_neg, add_zero] at hmul_le
      rw [hψ_neg, min_eq_left zero_le_one, add_zero] at hldψ_le
      exact hsub_le.trans (hmul_le.trans hldψ_le)
  have hdiv_f_pos :
      (n - 2) • (divisor f univ)⁻ ≤ (divisor H univ)⁺ + 2 • (divisor f univ)⁻.truncate₁ := by
    intro z
    simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.add_apply, Pi.smul_apply, Function.locallyFinsuppWithin.negPart_apply,
      Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.truncate_apply]
    simp only [nsmul_eq_mul]
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
    · obtain ⟨s, kH, hs1, hdiv_f, hdiv_H, _, hkH_ge⟩ :=
        corollary4_pole_order_H hm hn ha b hH hH_ntop hHayman hneg
      rw [Function.locallyFinsuppWithin.negPart_apply] at hdiv_f
      rw [hdiv_f, hdiv_H, min_eq_right hs1, Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast
      have hkH_le_pos : kH ≤ kH⁺ := by rw [posPart_def]; exact le_max_left kH 0
      nlinarith
    · have hf_neg : (divisor f univ z)⁻ = 0 := by
        rw [divisor_apply hm.meromorphicOn (mem_univ z), negPart_eq_zero]
        exact WithTop.untop₀_nonneg.mpr hnn
      rw [hf_neg]
      simp only [mul_zero, zero_le_one, inf_of_le_left, add_zero]
      exact posPart_nonneg _
  set CH := max |Real.log ‖H 0‖| |Real.log ‖meromorphicTrailingCoeffAt H 0‖|
  set S_tot : ℝ → ℝ := fun r ↦
    proximity (fun w ↦ iteratedDeriv 2 f w / f w) ⊤ r +
      proximity (fun w ↦ deriv f w / f w) ⊤ r +
      2 * proximity (logDeriv f) ⊤ r +
      4 * proximity (logDeriv ψ) ⊤ r +
      (2 * Real.posLog ‖(n : ℂ)‖ + 2 * Real.log 2 + Real.posLog ‖a⁻¹‖ + Real.posLog ‖b‖ +
        Real.log 3 + CH)
  have hldf_small : IsSmallError f (fun r ↦ proximity (logDeriv f) ⊤ r) := by
    rw [show logDeriv f = fun w ↦ deriv f w / f w from funext fun w ↦ logDeriv_apply f w]
    exact PaperLib.ValueDistribution.proximity_deriv_div_isSmallError hf
  have hS_tot_small : IsSmallError f S_tot :=
    (((((PaperLib.ValueDistribution.proximity_iteratedDeriv_div_isSmallError hf 2).add
      (PaperLib.ValueDistribution.proximity_deriv_div_isSmallError hf)).add
      (hldf_small.const_mul 2)).add (hldψ_small.const_mul 4)).add (IsSmallError.of_const hf _))
  have hc_pos : (0 : ℝ) < (n : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmain : ∀ᶠ r in atTop,
      ((n : ℝ) - 4) * characteristic f ⊤ r ≤ truncatedLogCounting ψ 0 r + S_tot r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hN_H : logCounting H ⊤ r ≤ truncatedLogCounting ψ 0 r := by
      have hle := Function.locallyFinsuppWithin.logCounting_le hdiv_H_neg hr1
      simpa only [logCounting_top, truncatedLogCounting_zero] using hle
    have hN_f : ((n : ℝ) - 2) * logCounting f ⊤ r ≤
        logCounting H 0 r + 2 * truncatedLogCounting f ⊤ r := by
      have hle := Function.locallyFinsuppWithin.logCounting_le hdiv_f_pos hr1
      rw [map_add, map_nsmul, map_nsmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ n)] at hle
      simpa only [logCounting_top, logCounting_zero, truncatedLogCounting_top, Nat.cast_ofNat]
        using hle
    have hNbar_le : truncatedLogCounting f ⊤ r ≤ logCounting f ⊤ r :=
      truncatedLogCounting_le (f := f) (a := (⊤ : WithTop ℂ)) hr1
    have hfn2_eq : (f ^ (n - 2)) =ᶠ[codiscrete ℂ] (fun w ↦ f w ^ (n - 2) * H w) * H⁻¹ := by
      filter_upwards [eventually_ne_zero_of_not_eventuallyEq_zero hH hH0] with w hHw
      simp [Pi.mul_apply, Pi.inv_apply, mul_inv_cancel_right₀ hHw]
    have hm_fn2 : ((n : ℝ) - 2) * proximity f ⊤ r ≤
        proximity (fun w ↦ f w ^ (n - 2) * H w) ⊤ r + proximity H⁻¹ ⊤ r := by
      have hpow_m : proximity (f ^ (n - 2)) ⊤ r = ((n : ℝ) - 2) * proximity f ⊤ r := by
        rw [proximity_pow_top, Pi.smul_apply, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ n)]
        simp
      rw [← hpow_m, proximity_congr_codiscrete hfn2_eq hr0]
      exact proximity_mul_top_le (hfn2_m.mul hH) hH.inv r
    have hfmt_H := proximity_inv_le_of_fmt hH r
    have hH_p := hH_prox_le r hr1
    have hfn2H_p := hfn2H_prox_le r hr1
    have hT_split : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
    have hT_mul : ((n : ℝ) - 4) * characteristic f ⊤ r =
        ((n : ℝ) - 2) * proximity f ⊤ r - 2 * proximity f ⊤ r +
          (((n : ℝ) - 2) * logCounting f ⊤ r - 2 * logCounting f ⊤ r) := by
      rw [hT_split]; ring
    rw [hT_mul]
    dsimp only [S_tot, CH]
    linarith
  exact infinite_zeroMultiplicity_of_isSmallError_le_truncatedLogCounting
    hf hS_tot_small hc_pos hmain

end Corollary4

end Papers.arxiv_2003_08846
