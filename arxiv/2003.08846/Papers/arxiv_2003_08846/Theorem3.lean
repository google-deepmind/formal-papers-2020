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
import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Hayman's Conjecture for Shifted Polynomial Products

Formalization of Theorem 3 and Corollary 5 of Ta Thi Hoai An and Nguyen Viet Phuong,
*A note on Hayman's conjecture* (`arXiv:2003.08846v1`):

1. **Meromorphic shift-polynomial value distribution** (`th2_meromorphic`): for a finite-order
   transcendental meromorphic function `f : ℂ → ℂ`, nonzero polynomials `P, Q : ℂ[X]` satisfying
   `Q.natDegree + #P.roots.toFinset + 2 * #Q.roots.toFinset + 2 < P.natDegree`, constants
   `c₁, c₂ : ℂ` with `Q (f (· + c₁) + c₂ f)` not codiscretely zero, and a nonzero small meromorphic
   function `α`, `P(f z) Q(f (z + c₁) + c₂ f z) - α z` has infinitely many zeros.
2. **Entire specialization** (`th2_entire`): when `f` is additionally entire, the degree condition
   weakens to `#P.roots.toFinset + #Q.roots.toFinset < P.natDegree`.
3. **Difference Hayman corollary** (`corollary3`): for finite-order transcendental meromorphic `f`,
   integer `s` with `s + 6 ≤ n`, shift `c : ℂ` with `f (· + c) - f` not codiscretely zero when
   `s ≠ 0`, small function `α`, and `a : ℂ` with `α + a` not codiscretely zero,
   `f z ^ n * (f (z + c) - f z) ^ s - α z - a` has infinitely many zeros.

## Main declarations

In `namespace Papers.arxiv_2003_08846`:

* `th2_meromorphic`
* `th2_entire`
* `corollary3`

## Source correspondence

* `main.tex` (`arXiv:2003.08846v1`):
  - Theorem 3 (L142–146, proof L265–331): `th2_meromorphic`, `th2_entire`.
  - Corollary 5 (L150–151): `corollary3`.

## Formalization notes

1. Theorem 3 (`main.tex` L142–146) requires
   `¬ ((fun z ↦ Q.eval (f (z + c₁) + c₂ * f z)) =ᶠ[codiscrete ℂ] 0)` (together with `Q ≠ 0` and
   `¬ (α =ᶠ[codiscrete ℂ] 0)` from the standing assumptions); line L327 of the proof also writes
   `T(r, G)` where `T(r, f)` is intended.
2. Corollary 5 (`main.tex` L150) requires `IsFiniteNevanlinnaOrder f`, nonnegative
   `s : ℕ`, `s ≠ 0 → ¬ ((fun z ↦ f (z + c) - f z) =ᶠ[codiscrete ℂ] 0)`, and
   `¬ ((fun z ↦ α z + a) =ᶠ[codiscrete ℂ] 0)`.
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Polynomial Real Set Topology

namespace Papers.arxiv_2003_08846

open ValueDistribution

/-! ### Private Helpers -/

private lemma eventually_exists_notMem_Icc_half {E : Set ℝ} (hE : HasZeroUpperDensity E) :
    ∀ᶠ r : ℝ in atTop, ∃ t ∈ Icc (r / 2) r, t ∉ E := by
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp ((hasZeroUpperDensity_def E).mp hE))
    (1 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop (max R₁ 1)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_right R₁ 1).trans hr)
  by_contra! hall
  have hmeas : ENNReal.ofReal (r / 2) ≤ volume (E ∩ Icc 0 r) := by
    have h1 : volume (Icc (r / 2) r) ≤ volume (E ∩ Icc 0 r) :=
      measure_mono fun t ht ↦ ⟨hall t ht, by linarith [ht.1], ht.2⟩
    rwa [Real.volume_Icc, show r - r / 2 = r / 2 by ring] at h1
  have hfin : volume (E ∩ Icc 0 r) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hto := ENNReal.toReal_mono hfin hmeas
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  have hd := hR₁ r ((le_max_left R₁ 1).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hr_pos.le)] at hd
  have hlt := (div_lt_iff₀ hr_pos).mp hd
  linarith

private lemma isTranscendental_of_le_characteristic {f g : ℂ → ℂ} (hf : IsTranscendental f)
    (hg : Meromorphic g) {c : ℝ} (hc : 0 < c) {R : ℝ → ℝ} (hR : IsSmallError f R)
    (hle : ∀ᶠ r : ℝ in atTop, c * characteristic f ⊤ r ≤ characteristic g ⊤ r + R r) :
    IsTranscendental g := by
  obtain ⟨E, hE, hR_bd⟩ := (isSmallError_def f R).mp hR
  have hlo_notE : ∀ᶠ r : ℝ in atTop,
      r ∉ E → (c / 2) * characteristic f ⊤ r ≤ characteristic g ⊤ r := by
    filter_upwards [hle, hR_bd (c / 2) (half_pos hc)] with r hr hbd hrE
    have hRle : R r ≤ (c / 2) * characteristic f ⊤ r := (le_abs_self (R r)).trans (hbd hrE)
    linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hlo_notE
  have hlo : ∀ᶠ r : ℝ in atTop,
      (c / 2) * characteristic f ⊤ (r / 2) ≤ characteristic g ⊤ r := by
    filter_upwards [eventually_exists_notMem_Icc_half hE,
      eventually_ge_atTop (max (2 * R₀) 2)] with r ⟨t, ht, htE⟩ hr
    have ht1 : 1 ≤ t := by linarith [ht.1, le_max_right (2 * R₀) 2]
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hr_pos : 0 < r := by linarith [le_max_right (2 * R₀) 2]
    have hhalf_pos : 0 < r / 2 := by linarith
    have hmono_g := characteristic_monotoneOn hg ht_pos hr_pos ht.2
    have hmono_f := characteristic_monotoneOn hf.meromorphic hhalf_pos ht_pos ht.1
    have hct := hR₀ t (by linarith [ht.1, le_max_left (2 * R₀) 2]) htE
    have hmul : (c / 2) * characteristic f ⊤ (r / 2) ≤ (c / 2) * characteristic f ⊤ t :=
      mul_le_mul_of_nonneg_left hmono_f (half_pos hc).le
    linarith
  obtain ⟨R_pos, hR_pos⟩ := eventually_atTop.mp ((isTranscendental_def f).mp hf).2.1
  have hf_half_pos : ∀ᶠ r : ℝ in atTop, 0 < characteristic f ⊤ (r / 2) :=
    (eventually_ge_atTop (2 * R_pos)).mono fun r hr ↦ hR_pos (r / 2) (by linarith)
  refine (isTranscendental_def g).mpr ⟨hg,
    by filter_upwards [hlo, hf_half_pos] with r h1 hpos; nlinarith, ?_⟩
  have htend : Tendsto (fun r : ℝ ↦ r / 2) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hf_lim : Tendsto (fun r : ℝ ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0) :=
    ((isTranscendental_def f).mp hf).2.2
  have hlim_half : Tendsto (fun r : ℝ ↦
      (2 / c) * (Real.log (r / 2) / characteristic f ⊤ (r / 2)) +
        (2 / c) * Real.log 2 / characteristic f ⊤ (r / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦
        (2 / c) * (Real.log (r / 2) / characteristic f ⊤ (r / 2))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hf_lim.comp htend).const_mul (2 / c)
    have h2 : Tendsto (fun r : ℝ ↦ (2 / c) * Real.log 2 / characteristic f ⊤ (r / 2))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hf.tendsto_characteristic_top_atTop.comp htend)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_half ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hlo, hf_half_pos] with r hr1 h1 hpos
    exact div_nonneg (Real.log_nonneg hr1) (by nlinarith)
  · filter_upwards [eventually_ge_atTop (2 : ℝ), hlo, hf_half_pos] with r hr2 h1 hpos
    have hlog_eq : Real.log r = Real.log (r / 2) + Real.log 2 := by
      rw [← Real.log_mul (by linarith) two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
    have hhalf_c_pos : 0 < (c / 2) * characteristic f ⊤ (r / 2) := mul_pos (half_pos hc) hpos
    have hdiv : Real.log r / characteristic g ⊤ r ≤
        Real.log r / ((c / 2) * characteristic f ⊤ (r / 2)) :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hhalf_c_pos h1
    refine hdiv.trans_eq ?_
    rw [hlog_eq]
    field_simp [hc.ne', hpos.ne']

private lemma meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero {g : ℂ → ℂ} (hg : Meromorphic g)
    (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0)) (z : ℂ) : meromorphicOrderAt g z ≠ ⊤ := fun htop ↦
  hg0 ((hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)

private lemma meromorphic_multiset_prod {s : Multiset ℂ} {F : ℂ → ℂ → ℂ}
    (hF : ∀ α ∈ s, Meromorphic (F α)) :
    Meromorphic (fun z ↦ (s.map fun α ↦ F α z).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using Meromorphic.const (1 : ℂ)
  | cons α t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hF α (Multiset.mem_cons_self α t)).mul
      (ih fun β hβ ↦ hF β (Multiset.mem_cons_of_mem hβ))

private lemma characteristic_multiset_prod_top_le {s : Multiset ℂ} {F : ℂ → ℂ → ℂ}
    (hF : ∀ α ∈ s, Meromorphic (F α)) {r : ℝ} (hr : 1 ≤ r) :
    characteristic (fun z ↦ (s.map fun α ↦ F α z).prod) ⊤ r ≤
      (s.map fun α ↦ characteristic (F α) ⊤ r).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [characteristic_const]
  | cons α t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have hα := hF α (Multiset.mem_cons_self α t)
    have ht := meromorphic_multiset_prod (s := t) fun β hβ ↦ hF β (Multiset.mem_cons_of_mem hβ)
    have hmul := characteristic_mul_top_le_add hα ht hr
    have hih := ih fun β hβ ↦ hF β (Multiset.mem_cons_of_mem hβ)
    change characteristic (fun z ↦ F α z * (t.map fun β ↦ F β z).prod) ⊤ r ≤
      characteristic (F α) ⊤ r +
        characteristic (fun z ↦ (t.map fun β ↦ F β z).prod) ⊤ r at hmul
    linarith

private lemma multiset_prod_sub_div_const (s : Multiset ℂ) (w c : ℂ) :
    (s.map fun α ↦ (w - α) / c).prod = (s.map fun α ↦ w - α).prod / c ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    rw [div_mul_div_comm, ← pow_succ']

private lemma polynomial_factorization_codiscrete {P Q : Polynomial ℂ}
    {f g₂ : ℂ → ℂ} (hf : IsTranscendental f) (hg₂ : Meromorphic g₂)
    (hQ_ne : ¬ ((fun z ↦ Q.eval (g₂ z)) =ᶠ[codiscrete ℂ] 0)) :
    (fun z ↦ ((Polynomial.X ^ Q.natDegree * P).eval (f z))⁻¹) =ᶠ[codiscrete ℂ]
      fun z ↦ (P.eval (f z) * Q.eval (g₂ z))⁻¹ * Q.leadingCoeff *
        (Q.roots.map fun α ↦ (g₂ z - α) / f z).prod := by
  have hf_ne : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦
      hf.meromorphicOrderAt_ne_top z
  have hQg₂_m : Meromorphic (fun z ↦ Q.eval (g₂ z)) := meromorphic_polynomial_comp Q hg₂
  have hQg₂_ne : ∀ᶠ z in codiscrete ℂ, Q.eval (g₂ z) ≠ 0 :=
    hQg₂_m.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦
      meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hQg₂_m hQ_ne z
  have hsplit := IsAlgClosed.splits Q
  have hcard : Q.roots.card = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  filter_upwards [hf_ne, hQg₂_ne] with z hfz hQz
  have hQ_eval : Q.eval (g₂ z) = Q.leadingCoeff * (Q.roots.map fun α ↦ g₂ z - α).prod := by
    simpa using hsplit.eval_eq_prod_roots (g₂ z)
  rw [multiset_prod_sub_div_const, hcard, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, mul_inv]
  have hprod_eq : (P.eval (f z) * Q.eval (g₂ z))⁻¹ * Q.leadingCoeff *
      ((Q.roots.map fun α ↦ g₂ z - α).prod / f z ^ Q.natDegree) =
      (P.eval (f z) * Q.eval (g₂ z))⁻¹ * Q.eval (g₂ z) / f z ^ Q.natDegree := by
    rw [hQ_eval]; ring
  rw [hprod_eq, mul_inv, mul_assoc, inv_mul_cancel₀ hQz, mul_one, div_eq_mul_inv, mul_comm]

private lemma lower_characteristic_of_root_bound {P Q : Polynomial ℂ} (hP : P ≠ 0)
    {f g₂ : ℂ → ℂ} (hf : IsTranscendental f) (hg₂ : Meromorphic g₂)
    (hQ_ne : ¬ ((fun z ↦ Q.eval (g₂ z)) =ᶠ[codiscrete ℂ] 0)) {k : ℝ}
    (hroot : ∀ α : ℂ, ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        characteristic (fun z ↦ (g₂ z - α) / f z) ⊤ r ≤ k * characteristic f ⊤ r + R r) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        ((P.natDegree : ℝ) + (Q.natDegree : ℝ) - (Q.natDegree : ℝ) * k) *
            characteristic f ⊤ r ≤
          characteristic (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) ⊤ r + R r := by
  have hsum_roots : ∀ s : Multiset ℂ, ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        (s.map fun α ↦ characteristic (fun z ↦ (g₂ z - α) / f z) ⊤ r).sum ≤
          (s.card : ℝ) * k * characteristic f ⊤ r + R r := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ 0, IsSmallError.zero f, Eventually.of_forall fun _ ↦ by simp⟩
    | cons α t ih =>
      obtain ⟨R₁, hR₁, hbd₁⟩ := hroot α
      obtain ⟨R₂, hR₂, hbd₂⟩ := ih
      refine ⟨fun r ↦ R₁ r + R₂ r, hR₁.add hR₂, ?_⟩
      filter_upwards [hbd₁, hbd₂] with r hr₁ hr₂
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      nlinarith
  obtain ⟨R_roots, hR_roots, hbd_roots⟩ := hsum_roots Q.roots
  have hcard : (Q.roots.card : ℝ) = (Q.natDegree : ℝ) := by
    exact_mod_cast IsAlgClosed.card_roots_eq_natDegree
  rw [hcard] at hbd_roots
  let PQ : Polynomial ℂ := Polynomial.X ^ Q.natDegree * P
  have hPQ : PQ ≠ 0 := mul_ne_zero (pow_ne_zero Q.natDegree Polynomial.X_ne_zero) hP
  have hPQ_deg : PQ.natDegree = Q.natDegree + P.natDegree := by
    rw [Polynomial.natDegree_mul (pow_ne_zero Q.natDegree Polynomial.X_ne_zero) hP,
      Polynomial.natDegree_X_pow]
  let H₁ : ℂ → ℂ := fun z ↦ PQ.eval (f z)
  let G : ℂ → ℂ := fun z ↦ P.eval (f z) * Q.eval (g₂ z)
  have hH₁_m : Meromorphic H₁ := meromorphic_polynomial_comp PQ hf.meromorphic
  have hG_m : Meromorphic G :=
    (meromorphic_polynomial_comp P hf.meromorphic).mul (meromorphic_polynomial_comp Q hg₂)
  obtain ⟨C₁, _, hC₁⟩ := characteristic_polynomial_comp_sub_bdd hPQ hf.meromorphic
  set C₂ : ℝ := max |Real.log ‖H₁ 0‖| |Real.log ‖meromorphicTrailingCoeffAt H₁ 0‖|
  set C_G : ℝ := max |Real.log ‖G 0‖| |Real.log ‖meromorphicTrailingCoeffAt G 0‖|
  set C_tot : ℝ := C₁ + C₂ + Real.posLog ‖Q.leadingCoeff‖ + C_G
  refine ⟨fun r ↦ R_roots r + C_tot, hR_roots.add (IsSmallError.of_const hf C_tot), ?_⟩
  have hfac := polynomial_factorization_codiscrete (P := P) hf hg₂ hQ_ne
  have hF_m : ∀ α ∈ Q.roots, Meromorphic (fun z ↦ (g₂ z - α) / f z) := fun α _ ↦
    (hg₂.sub (Meromorphic.const α)).div hf.meromorphic
  have hprod_m : Meromorphic (fun z ↦ (Q.roots.map fun α ↦ (g₂ z - α) / f z).prod) :=
    meromorphic_multiset_prod hF_m
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbd_roots] with r hr1 hroots
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hval := (abs_le.mp (hC₁ r)).1
  rw [hPQ_deg, Nat.cast_add] at hval
  have hinv_H₁ := (abs_le.mp (characteristic_sub_characteristic_inv_le hH₁_m (R := r))).2
  have hinv_G := (abs_le.mp (characteristic_sub_characteristic_inv_le hG_m (R := r))).1
  have hcongr : characteristic H₁⁻¹ ⊤ r = characteristic
      (fun z ↦ (G z)⁻¹ * Q.leadingCoeff * (Q.roots.map fun α ↦ (g₂ z - α) / f z).prod) ⊤ r :=
    characteristic_congr_codiscrete (hfac.mono fun z hz ↦ by simpa [H₁, PQ, G] using hz) hr0
  have hmul₁ := characteristic_mul_top_le_add
    (hG_m.inv.mul (Meromorphic.const Q.leadingCoeff)) hprod_m hr1
  have hmul₂ := characteristic_mul_top_le_add hG_m.inv (Meromorphic.const Q.leadingCoeff) hr1
  have hprod_le := characteristic_multiset_prod_top_le hF_m hr1
  change characteristic
      (fun z ↦ (G z)⁻¹ * Q.leadingCoeff * (Q.roots.map fun α ↦ (g₂ z - α) / f z).prod) ⊤ r ≤
      characteristic (fun z ↦ (G z)⁻¹ * Q.leadingCoeff) ⊤ r +
        characteristic (fun z ↦ (Q.roots.map fun α ↦ (g₂ z - α) / f z).prod) ⊤ r at hmul₁
  change characteristic (fun z ↦ (G z)⁻¹ * Q.leadingCoeff) ⊤ r ≤
      characteristic G⁻¹ ⊤ r + characteristic (fun _ ↦ Q.leadingCoeff) ⊤ r at hmul₂
  rw [characteristic_const] at hmul₂
  dsimp only [C_tot, C₂, C_G] at hinv_H₁ hinv_G ⊢
  linarith

private lemma truncatedLogCounting_mul_zero_le {u v : ℂ → ℂ} (hu : Meromorphic u)
    (hv : Meromorphic v) (hu0 : ¬ (u =ᶠ[codiscrete ℂ] 0)) (hv0 : ¬ (v =ᶠ[codiscrete ℂ] 0))
    {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (fun z ↦ u z * v z) 0 r ≤
      truncatedLogCounting u 0 r + truncatedLogCounting v 0 r := by
  have hunt : ∀ z, meromorphicOrderAt u z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hu hu0
  have hvnt : ∀ z, meromorphicOrderAt v z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventuallyEq_zero hv hv0
  have hdiv : (divisor (fun z ↦ u z * v z) univ)⁺.truncate₁ ≤
      (divisor u univ)⁺.truncate₁ + (divisor v univ)⁺.truncate₁ := by
    intro z
    have hmul : divisor (fun w ↦ u w * v w) univ = divisor u univ + divisor v univ :=
      divisor_mul hu.meromorphicOn hv.meromorphicOn (fun w _ ↦ hunt w) (fun w _ ↦ hvnt w)
    have hadd : (divisor u univ + divisor v univ)⁺ z ≤
        (divisor u univ)⁺ z + (divisor v univ)⁺ z := by
      have hle := Function.locallyFinsuppWithin.posPart_add (divisor u univ) (divisor v univ) z
      simpa only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply] using hle
    have ha : (0 : ℤ) ≤ (divisor u univ)⁺ z := by
      rw [Function.locallyFinsuppWithin.posPart_apply]; exact posPart_nonneg _
    have hb : (0 : ℤ) ≤ (divisor v univ)⁺ z := by
      rw [Function.locallyFinsuppWithin.posPart_apply]; exact posPart_nonneg _
    have hc : (0 : ℤ) ≤ (divisor u univ + divisor v univ)⁺ z := by
      rw [Function.locallyFinsuppWithin.posPart_apply]; exact posPart_nonneg _
    simp only [hmul, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.truncate_apply]
    omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  rw [map_add] at hle
  simpa only [Pi.add_apply, truncatedLogCounting_zero] using hle

private lemma th2_core {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) {f α g₂ : ℂ → ℂ}
    (hf : IsTranscendental f) (hg₂ : Meromorphic g₂)
    (hα : Meromorphic α) (hα0 : ¬ (α =ᶠ[codiscrete ℂ] 0))
    (hα_small : IsSmallError f (characteristic α ⊤))
    (hQ_ne : ¬ ((fun z ↦ Q.eval (g₂ z)) =ᶠ[codiscrete ℂ] 0))
    {k_g₂ c_lo k_pole : ℝ} (hk_g₂ : 0 ≤ k_g₂) (hc_lo : 0 < c_lo)
    {R_g₂ R_lo R_pole : ℝ → ℝ}
    (hR_g₂ : IsSmallError f R_g₂) (hR_lo : IsSmallError f R_lo) (hR_pole : IsSmallError f R_pole)
    (hg₂_up : ∀ᶠ r in atTop, characteristic g₂ ⊤ r ≤ k_g₂ * characteristic f ⊤ r + R_g₂ r)
    (hG_lo : ∀ᶠ r in atTop, c_lo * characteristic f ⊤ r ≤
      characteristic (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) ⊤ r + R_lo r)
    (hG_pole : ∀ᶠ r in atTop,
      truncatedLogCounting (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) ⊤ r ≤
        k_pole * characteristic f ⊤ r + R_pole r)
    (h_pos : 0 < c_lo - k_pole - (P.roots.toFinset.card : ℝ) -
      k_g₂ * (Q.roots.toFinset.card : ℝ)) :
    {z : ℂ | 0 < zeroMultiplicity (fun z ↦ P.eval (f z) * Q.eval (g₂ z) - α z) z}.Infinite := by
  let G : ℂ → ℂ := fun z ↦ P.eval (f z) * Q.eval (g₂ z)
  have hPf_m : Meromorphic (fun z ↦ P.eval (f z)) := meromorphic_polynomial_comp P hf.meromorphic
  have hQg₂_m : Meromorphic (fun z ↦ Q.eval (g₂ z)) := meromorphic_polynomial_comp Q hg₂
  have hG_m : Meromorphic G := hPf_m.mul hQg₂_m
  have hG_tr : IsTranscendental G :=
    isTranscendental_of_le_characteristic hf hG_m hc_lo hR_lo hG_lo
  have hα_small_G : IsSmallError G (characteristic α ⊤) :=
    isSmallError_of_le_characteristic hc_lo hR_lo hG_lo hα_small
  obtain ⟨R_SMT, hR_SMT_G, hSMT⟩ :=
    secondMainTheorem_zero_top_smallFun_isSmallError hG_tr hα hα0 hα_small_G
  obtain ⟨CP, _, hCP⟩ := characteristic_polynomial_comp_sub_bdd hP hf.meromorphic
  obtain ⟨CQ, _, hCQ⟩ := characteristic_polynomial_comp_sub_bdd hQ hg₂
  let R_up : ℝ → ℝ := fun r ↦ (Q.natDegree : ℝ) * R_g₂ r + (CP + CQ)
  have hR_up : IsSmallError f R_up :=
    (hR_g₂.const_mul (Q.natDegree : ℝ)).add (IsSmallError.of_const hf (CP + CQ))
  have hG_up : ∀ᶠ r in atTop,
      characteristic G ⊤ r ≤
        ((P.natDegree : ℝ) + k_g₂ * (Q.natDegree : ℝ)) * characteristic f ⊤ r + R_up r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hg₂_up] with r hr1 hg₂_r
    have hmul := characteristic_mul_top_le_add hPf_m hQg₂_m hr1
    have hP_bd := (abs_le.mp (hCP r)).2
    have hQ_bd := (abs_le.mp (hCQ r)).2
    have hQmul : (Q.natDegree : ℝ) * characteristic g₂ ⊤ r ≤
        (Q.natDegree : ℝ) * (k_g₂ * characteristic f ⊤ r + R_g₂ r) :=
      mul_le_mul_of_nonneg_left hg₂_r (Nat.cast_nonneg _)
    change characteristic (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) ⊤ r ≤
      characteristic (fun z ↦ P.eval (f z)) ⊤ r + characteristic (fun z ↦ Q.eval (g₂ z)) ⊤ r
      at hmul
    dsimp only [G, R_up]
    linarith
  have hM_nn : 0 ≤ (P.natDegree : ℝ) + k_g₂ * (Q.natDegree : ℝ) := by positivity
  have hR_SMT_f : IsSmallError f R_SMT :=
    isSmallError_of_characteristic_le hM_nn hR_up hG_up hR_SMT_G
  have hPf_ne : ¬ ((fun z ↦ P.eval (f z)) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ by
    have hne := codiscrete_polynomial_comp_ne_zero hP hf.meromorphic
      hf.not_eventuallyEq_codiscrete_const
    have hbot : ∀ᶠ _ : ℂ in codiscrete ℂ, False := by
      filter_upwards [h0, hne] with z hz hnz
      exact hnz hz
    exact (Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp hbot (0 : ℂ))).elim
      fun _ hf_bot ↦ hf_bot
  obtain ⟨CP_cnt, _, hCP_cnt⟩ :=
    exists_truncatedLogCounting_finset_sum_le_mul_characteristic hf.meromorphic P.roots.toFinset
  obtain ⟨CQ_cnt, _, hCQ_cnt⟩ :=
    exists_truncatedLogCounting_finset_sum_le_mul_characteristic hg₂ Q.roots.toFinset
  let R_zeros : ℝ → ℝ := fun r ↦
    (Q.roots.toFinset.card : ℝ) * R_g₂ r + (CP_cnt + CQ_cnt)
  have hR_zeros : IsSmallError f R_zeros :=
    (hR_g₂.const_mul (Q.roots.toFinset.card : ℝ)).add
      (IsSmallError.of_const hf (CP_cnt + CQ_cnt))
  have hG_zeros : ∀ᶠ r in atTop,
      truncatedLogCounting G 0 r ≤
        ((P.roots.toFinset.card : ℝ) + k_g₂ * (Q.roots.toFinset.card : ℝ)) *
          characteristic f ⊤ r + R_zeros r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hg₂_up] with r hr1 hg₂_r
    have hmul0 := truncatedLogCounting_mul_zero_le hPf_m hQg₂_m hPf_ne hQ_ne hr1
    have hP0 := truncatedLogCounting_polynomial_comp_zero_le hP hf.meromorphic hr1
    have hQ0 := truncatedLogCounting_polynomial_comp_zero_le hQ hg₂ hr1
    have hPsum := hCP_cnt hr1
    have hQsum := hCQ_cnt hr1
    have hQmul : (Q.roots.toFinset.card : ℝ) * characteristic g₂ ⊤ r ≤
        (Q.roots.toFinset.card : ℝ) * (k_g₂ * characteristic f ⊤ r + R_g₂ r) :=
      mul_le_mul_of_nonneg_left hg₂_r (Nat.cast_nonneg _)
    dsimp only [G, R_zeros]
    linarith
  let R_tot : ℝ → ℝ := fun r ↦ R_lo r + R_pole r + R_zeros r + R_SMT r
  have hR_tot : IsSmallError f R_tot := ((hR_lo.add hR_pole).add hR_zeros).add hR_SMT_f
  refine infinite_zeroMultiplicity_of_isSmallError_le_truncatedLogCounting hf hR_tot h_pos ?_
  filter_upwards [hG_lo, hSMT, hG_pole, hG_zeros] with r hlo hsmt hpole hzeros
  dsimp only [G, R_tot] at hlo hsmt hpole hzeros ⊢
  linarith

/-! ### Main Theorems -/

/-- For a transcendental meromorphic function `f : ℂ → ℂ` of finite Nevanlinna order, nonzero
polynomials `P, Q : ℂ[X]` satisfying `deg Q + #P.roots + 2 * #Q.roots + 2 < deg P`, complex
shifts `c₁, c₂ : ℂ` with `Q (f (· + c₁) + c₂ f)` not codiscretely zero, and a nonzero small
meromorphic function `α : ℂ → ℂ`, `P(f z) * Q(f (z + c₁) + c₂ * f z) - α z` has infinitely many
zeros in `ℂ`. -/
theorem th2_meromorphic {P Q : Polynomial ℂ} (hQ : Q ≠ 0) {f α : ℂ → ℂ}
    (hf : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f)
    (hα : Meromorphic α) (hα0 : ¬ (α =ᶠ[codiscrete ℂ] 0))
    (hα_small : IsSmallError f (characteristic α ⊤)) (c₁ c₂ : ℂ)
    (hQ_ne : ¬ ((fun z ↦ Q.eval (f (z + c₁) + c₂ * f z)) =ᶠ[codiscrete ℂ] 0))
    (hdeg : Q.natDegree + P.roots.toFinset.card + 2 * Q.roots.toFinset.card + 2 < P.natDegree) :
    {z : ℂ | 0 < zeroMultiplicity
      (fun z ↦ P.eval (f z) * Q.eval (f (z + c₁) + c₂ * f z) - α z) z}.Infinite := by
  have hP : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  let g₂ : ℂ → ℂ := fun z ↦ f (z + c₁) + c₂ * f z
  have hf_shift_m : Meromorphic (fun z ↦ f (z + c₁)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf.meromorphic
  have hg₂_m : Meromorphic g₂ := hf_shift_m.add ((Meromorphic.const c₂).mul hf.meromorphic)
  have hshift_small := lemma3_5_characteristic_isSmallError hf hf_ord c₁
  let R_g₂ : ℝ → ℝ := fun r ↦
    (characteristic (fun z ↦ f (z + c₁)) ⊤ r - characteristic f ⊤ r) +
      (Real.posLog ‖c₂‖ + Real.log 2)
  have hR_g₂ : IsSmallError f R_g₂ :=
    hshift_small.add (IsSmallError.of_const hf (Real.posLog ‖c₂‖ + Real.log 2))
  have hg₂_up : ∀ᶠ r in atTop, characteristic g₂ ⊤ r ≤ 2 * characteristic f ⊤ r + R_g₂ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hadd := characteristic_add_top_le hf_shift_m
      ((Meromorphic.const c₂).mul hf.meromorphic) hr1
    have hmul := characteristic_mul_top_le_add (Meromorphic.const c₂) hf.meromorphic hr1
    rw [characteristic_const] at hmul
    change characteristic g₂ ⊤ r ≤
      characteristic (fun z ↦ f (z + c₁)) ⊤ r + characteristic (fun z ↦ c₂ * f z) ⊤ r +
        Real.log 2 at hadd
    change characteristic (fun z ↦ c₂ * f z) ⊤ r ≤ Real.posLog ‖c₂‖ + characteristic f ⊤ r at hmul
    dsimp only [R_g₂]
    linarith
  have hf_ne : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦
      hf.meromorphicOrderAt_ne_top z
  set Cf : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hroot : ∀ a : ℂ, ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        characteristic (fun z ↦ (g₂ z - a) / f z) ⊤ r ≤ 2 * characteristic f ⊤ r + R r := by
    intro a
    set Ca : ℝ := Real.posLog ‖a‖ + Real.posLog ‖c₂‖ + 2 * Real.log 2 + Cf
    refine ⟨fun r ↦ (characteristic (fun z ↦ f (z + c₁)) ⊤ r - characteristic f ⊤ r) + Ca,
      hshift_small.add (IsSmallError.of_const hf Ca), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hcod : (fun z ↦ (g₂ z - a) / f z) =ᶠ[codiscrete ℂ]
        fun z ↦ (f (z + c₁) - a) / f z + c₂ := by
      filter_upwards [hf_ne] with z hfz
      dsimp only [g₂]
      field_simp [hfz]
      ring
    rw [characteristic_congr_codiscrete hcod hr0]
    have hadd := characteristic_add_top_le
      ((hf_shift_m.sub (Meromorphic.const a)).div hf.meromorphic) (Meromorphic.const c₂) hr1
    rw [characteristic_const] at hadd
    have hmul := characteristic_mul_top_le_add (hf_shift_m.sub (Meromorphic.const a))
      hf.meromorphic.inv hr1
    have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le hf_shift_m
      (a₀ := a) (r := r))).1
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hf.meromorphic
      (R := r))).1
    change characteristic (fun z ↦ (f (z + c₁) - a) / f z + c₂) ⊤ r ≤
      characteristic (fun z ↦ (f (z + c₁) - a) / f z) ⊤ r + Real.posLog ‖c₂‖ + Real.log 2 at hadd
    change characteristic (fun z ↦ (f (z + c₁) - a) / f z) ⊤ r ≤
      characteristic (fun z ↦ f (z + c₁) - a) ⊤ r + characteristic f⁻¹ ⊤ r at hmul
    dsimp only [Ca, Cf] at hinv ⊢
    linarith
  obtain ⟨R_lo, hR_lo, hG_lo⟩ := lower_characteristic_of_root_bound hP hf hg₂_m hQ_ne hroot
  have hG_lo' : ∀ᶠ r in atTop,
      ((P.natDegree : ℝ) - (Q.natDegree : ℝ)) * characteristic f ⊤ r ≤
        characteristic (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) ⊤ r + R_lo r := by
    filter_upwards [hG_lo] with r hr
    linarith
  have hPf_m : Meromorphic (fun z ↦ P.eval (f z)) := meromorphic_polynomial_comp P hf.meromorphic
  have hQg₂_m : Meromorphic (fun z ↦ Q.eval (g₂ z)) := meromorphic_polynomial_comp Q hg₂_m
  have hG_pole : ∀ᶠ r in atTop,
      truncatedLogCounting (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) ⊤ r ≤
        2 * characteristic f ⊤ r +
          (characteristic (fun z ↦ f (z + c₁)) ⊤ r - characteristic f ⊤ r) := by
    have hdiv : (divisor (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) univ)⁻.truncate₁ ≤
        (divisor f univ)⁻.truncate₁ + (divisor (fun z ↦ f (z + c₁)) univ)⁻.truncate₁ := by
      intro z
      simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
        Function.locallyFinsuppWithin.truncate_apply,
        Function.locallyFinsuppWithin.negPart_apply]
      by_cases hpole : 0 ≤ meromorphicOrderAt f z ∧ 0 ≤ meromorphicOrderAt (fun w ↦ f (w + c₁)) z
      · have hPf_nn : 0 ≤ meromorphicOrderAt (fun w ↦ P.eval (f w)) z := by
          obtain ⟨u, hu_an, hfu⟩ := (hf.meromorphic z).meromorphicOrderAt_nonneg_iff.mp hpole.1
          rw [meromorphicOrderAt_congr (hfu.mono fun _ hw ↦ congr_arg P.eval hw)]
          exact (hu_an.aeval_polynomial P).meromorphicOrderAt_nonneg
        have hc₂f_nn : 0 ≤ meromorphicOrderAt (fun w ↦ c₂ * f w) z := by
          have hmul := meromorphicOrderAt_mul (MeromorphicAt.const c₂ z) (hf.meromorphic z)
          change meromorphicOrderAt (fun w ↦ c₂ * f w) z = _ at hmul
          rw [hmul]
          exact add_nonneg analyticAt_const.meromorphicOrderAt_nonneg hpole.1
        have hg₂_nn : 0 ≤ meromorphicOrderAt g₂ z := by
          have hadd := meromorphicOrderAt_add (hf_shift_m z)
            ((Meromorphic.const c₂).mul hf.meromorphic z)
          exact (le_min hpole.2 hc₂f_nn).trans hadd
        have hQg₂_nn : 0 ≤ meromorphicOrderAt (fun w ↦ Q.eval (g₂ w)) z := by
          obtain ⟨v, hv_an, hgv⟩ := (hg₂_m z).meromorphicOrderAt_nonneg_iff.mp hg₂_nn
          rw [meromorphicOrderAt_congr (hgv.mono fun _ hw ↦ congr_arg Q.eval hw)]
          exact (hv_an.aeval_polynomial Q).meromorphicOrderAt_nonneg
        have hG_nn : 0 ≤ meromorphicOrderAt (fun w ↦ P.eval (f w) * Q.eval (g₂ w)) z := by
          have hmul := meromorphicOrderAt_mul (hPf_m z) (hQg₂_m z)
          change meromorphicOrderAt (fun w ↦ P.eval (f w) * Q.eval (g₂ w)) z = _ at hmul
          rw [hmul]
          exact add_nonneg hPf_nn hQg₂_nn
        have hG_div_nn : 0 ≤ divisor (fun w ↦ P.eval (f w) * Q.eval (g₂ w)) univ z := by
          rw [divisor_apply (hPf_m.fun_mul hQg₂_m).meromorphicOn (mem_univ z)]
          exact WithTop.untop₀_nonneg.mpr hG_nn
        rw [negPart_eq_zero.mpr hG_div_nn, min_eq_left zero_le_one]
        have hf_nn : (0 : ℤ) ≤ (divisor f univ)⁻ z := negPart_nonneg (divisor f univ) z
        have hsh_nn : (0 : ℤ) ≤ (divisor (fun w ↦ f (w + c₁)) univ)⁻ z :=
          negPart_nonneg (divisor (fun w ↦ f (w + c₁)) univ) z
        rw [Function.locallyFinsuppWithin.negPart_apply] at hf_nn hsh_nn
        exact add_nonneg (le_min hf_nn zero_le_one) (le_min hsh_nn zero_le_one)
      · rw [not_and_or] at hpole
        have hle1 : min ((divisor (fun w ↦ P.eval (f w) * Q.eval (g₂ w)) univ z)⁻) 1 ≤ 1 :=
          min_le_right _ 1
        rcases hpole with hf_lt | hsh_lt
        · have hf_neg : meromorphicOrderAt f z < 0 := lt_of_not_ge hf_lt
          have hdiv_neg : divisor f univ z < 0 := by
            rw [divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)]
            lift meromorphicOrderAt f z to ℤ using hf_neg.ne_top with m hm
            simpa [← hm] using hf_neg
          have hmin : min ((divisor f univ z)⁻) 1 = 1 := by rw [negPart_def]; omega
          have hother : (0 : ℤ) ≤ min ((divisor (fun w ↦ f (w + c₁)) univ z)⁻) 1 := by
            have hsh_nn : (0 : ℤ) ≤ (divisor (fun w ↦ f (w + c₁)) univ)⁻ z :=
              negPart_nonneg (divisor (fun w ↦ f (w + c₁)) univ) z
            rw [Function.locallyFinsuppWithin.negPart_apply] at hsh_nn
            exact le_min hsh_nn zero_le_one
          linarith
        · have hsh_neg : meromorphicOrderAt (fun w ↦ f (w + c₁)) z < 0 := lt_of_not_ge hsh_lt
          have hdiv_neg : divisor (fun w ↦ f (w + c₁)) univ z < 0 := by
            rw [divisor_apply hf_shift_m.meromorphicOn (mem_univ z)]
            lift meromorphicOrderAt (fun w ↦ f (w + c₁)) z to ℤ using hsh_neg.ne_top with m hm
            simpa [← hm] using hsh_neg
          have hmin : min ((divisor (fun w ↦ f (w + c₁)) univ z)⁻) 1 = 1 := by
            rw [negPart_def]; omega
          have hother : (0 : ℤ) ≤ min ((divisor f univ z)⁻) 1 := by
            have hf_nn : (0 : ℤ) ≤ (divisor f univ)⁻ z := negPart_nonneg (divisor f univ) z
            rw [Function.locallyFinsuppWithin.negPart_apply] at hf_nn
            exact le_min hf_nn zero_le_one
          linarith
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hcnt := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
    rw [map_add] at hcnt
    change truncatedLogCounting (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) ⊤ r ≤
      truncatedLogCounting f ⊤ r + truncatedLogCounting (fun z ↦ f (z + c₁)) ⊤ r at hcnt
    have htr_f : truncatedLogCounting f ⊤ r ≤ characteristic f ⊤ r :=
      (truncatedLogCounting_le (f := f) (a := (⊤ : WithTop ℂ)) hr1).trans
        (le_add_of_nonneg_left (proximity_nonneg (f := f) (a := (⊤ : WithTop ℂ)) r))
    have htr_sh : truncatedLogCounting (fun z ↦ f (z + c₁)) ⊤ r ≤
        characteristic (fun z ↦ f (z + c₁)) ⊤ r :=
      (truncatedLogCounting_le (f := fun z ↦ f (z + c₁)) (a := (⊤ : WithTop ℂ)) hr1).trans
        (le_add_of_nonneg_left
          (proximity_nonneg (f := fun z ↦ f (z + c₁)) (a := (⊤ : WithTop ℂ)) r))
    linarith
  have hc_lo : (0 : ℝ) < (P.natDegree : ℝ) - (Q.natDegree : ℝ) := by
    have hnat : Q.natDegree < P.natDegree := by omega
    exact sub_pos.mpr (by exact_mod_cast hnat)
  have hpos : (0 : ℝ) < ((P.natDegree : ℝ) - (Q.natDegree : ℝ)) - 2 -
      (P.roots.toFinset.card : ℝ) - 2 * (Q.roots.toFinset.card : ℝ) := by
    have hnat : Q.natDegree + P.roots.toFinset.card + 2 * Q.roots.toFinset.card + 2 <
        P.natDegree := hdeg
    have hr : ((Q.natDegree + P.roots.toFinset.card + 2 * Q.roots.toFinset.card + 2 : ℕ) : ℝ) <
        (P.natDegree : ℝ) := by exact_mod_cast hnat
    push_cast at hr
    linarith
  exact th2_core hP hQ hf hg₂_m hα hα0 hα_small hQ_ne (by norm_num) hc_lo hR_g₂ hR_lo
    hshift_small hg₂_up hG_lo' hG_pole hpos

/-- For a transcendental entire function `f : ℂ → ℂ` of finite Nevanlinna order, nonzero
polynomials `P, Q : ℂ[X]` satisfying `#P.roots + #Q.roots < deg P`, complex shifts `c₁, c₂ : ℂ`
with `Q (f (· + c₁) + c₂ f)` not codiscretely zero, and a nonzero small meromorphic function
`α : ℂ → ℂ`, `P(f z) * Q(f (z + c₁) + c₂ * f z) - α z` has infinitely many zeros in `ℂ`. -/
theorem th2_entire {P Q : Polynomial ℂ} (hQ : Q ≠ 0) {f α : ℂ → ℂ}
    (hf : IsTranscendental f) (hf_ent : Differentiable ℂ f) (hf_ord : IsFiniteNevanlinnaOrder f)
    (hα : Meromorphic α) (hα0 : ¬ (α =ᶠ[codiscrete ℂ] 0))
    (hα_small : IsSmallError f (characteristic α ⊤)) (c₁ c₂ : ℂ)
    (hQ_ne : ¬ ((fun z ↦ Q.eval (f (z + c₁) + c₂ * f z)) =ᶠ[codiscrete ℂ] 0))
    (hdeg : P.roots.toFinset.card + Q.roots.toFinset.card < P.natDegree) :
    {z : ℂ | 0 < zeroMultiplicity
      (fun z ↦ P.eval (f z) * Q.eval (f (z + c₁) + c₂ * f z) - α z) z}.Infinite := by
  have hP : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  let g₂ : ℂ → ℂ := fun z ↦ f (z + c₁) + c₂ * f z
  have hf_shift_ent : Differentiable ℂ (fun z ↦ f (z + c₁)) :=
    hf_ent.comp (differentiable_id.add (differentiable_const c₁))
  have hg₂_ent : Differentiable ℂ g₂ := hf_shift_ent.add ((differentiable_const c₂).mul hf_ent)
  have hf_shift_m : Meromorphic (fun z ↦ f (z + c₁)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf.meromorphic
  have hg₂_m : Meromorphic g₂ := hf_shift_m.add ((Meromorphic.const c₂).mul hf.meromorphic)
  have hpoly_diff : ∀ R : Polynomial ℂ, ∀ u : ℂ → ℂ, Differentiable ℂ u →
      Differentiable ℂ (fun z ↦ R.eval (u z)) := fun R u hu ↦ by
    have hEq : (fun z ↦ R.eval (u z)) =
        fun z ↦ ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * u z ^ i := by
      ext z; exact R.eval_eq_sum_range (u z)
    rw [hEq]
    fun_prop
  have hG_ent : Differentiable ℂ (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) :=
    (hpoly_diff P f hf_ent).mul (hpoly_diff Q g₂ hg₂_ent)
  have hf_ne : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦
      hf.meromorphicOrderAt_ne_top z
  have hprox_shift := lemma3_5_proximity_shift_div_isSmallError hf hf_ord c₁
  let R_g₂ : ℝ → ℝ := fun r ↦
    proximity (fun z ↦ f (z + c₁) / f z) ⊤ r + (Real.posLog ‖c₂‖ + Real.log 2)
  have hR_g₂ : IsSmallError f R_g₂ :=
    hprox_shift.add (IsSmallError.of_const hf (Real.posLog ‖c₂‖ + Real.log 2))
  have hg₂_up : ∀ᶠ r in atTop, characteristic g₂ ⊤ r ≤ 1 * characteristic f ⊤ r + R_g₂ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    rw [characteristic_top_eq_proximity_of_differentiable hg₂_ent r,
      characteristic_top_eq_proximity_of_differentiable hf_ent r]
    have hcod : g₂ =ᶠ[codiscrete ℂ] fun z ↦ f z * (f (z + c₁) / f z + c₂) := by
      filter_upwards [hf_ne] with z hfz
      dsimp only [g₂]
      field_simp [hfz]
    rw [proximity_congr_codiscrete hcod hr0]
    have hmul := proximity_mul_top_le hf.meromorphic
      ((hf_shift_m.div hf.meromorphic).add (Meromorphic.const c₂)) r
    have hadd := proximity_add_top_le (hf_shift_m.div hf.meromorphic) (Meromorphic.const c₂) r
    rw [proximity_const] at hadd
    change proximity (fun z ↦ f z * (f (z + c₁) / f z + c₂)) ⊤ r ≤
      proximity f ⊤ r + proximity (fun z ↦ f (z + c₁) / f z + c₂) ⊤ r at hmul
    change proximity (fun z ↦ f (z + c₁) / f z + c₂) ⊤ r ≤
      proximity (fun z ↦ f (z + c₁) / f z) ⊤ r + Real.posLog ‖c₂‖ + Real.log 2 at hadd
    dsimp only [R_g₂]
    linarith
  set Cf : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hroot : ∀ a : ℂ, ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        characteristic (fun z ↦ (g₂ z - a) / f z) ⊤ r ≤ 1 * characteristic f ⊤ r + R r := by
    intro a
    set Ca : ℝ := Real.posLog ‖-a‖ + Real.posLog ‖c₂‖ + 2 * Real.log 2 + Cf
    refine ⟨fun r ↦ proximity (fun z ↦ f (z + c₁) / f z) ⊤ r + Ca,
      hprox_shift.add (IsSmallError.of_const hf Ca), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hcod : (fun z ↦ (g₂ z - a) / f z) =ᶠ[codiscrete ℂ]
        fun z ↦ (f (z + c₁) - a) / f z + c₂ := by
      filter_upwards [hf_ne] with z hfz
      dsimp only [g₂]
      field_simp [hfz]
      ring
    rw [characteristic_congr_codiscrete hcod hr0]
    have hadd_c₂ := characteristic_add_top_le
      ((hf_shift_m.sub (Meromorphic.const a)).div hf.meromorphic) (Meromorphic.const c₂) hr1
    rw [characteristic_const] at hadd_c₂
    have hsub_eq : (fun z ↦ (f (z + c₁) - a) / f z) =
        (fun z ↦ f (z + c₁) / f z) + fun z ↦ (-a) * (f z)⁻¹ := by
      ext z; simp only [Pi.add_apply, div_eq_mul_inv]; ring
    have hu_ent : Differentiable ℂ (fun z ↦ f (z + c₁) - a) :=
      hf_shift_ent.sub (differentiable_const a)
    have hu_m : Meromorphic (fun z ↦ f (z + c₁) - a) := hf_shift_m.sub (Meromorphic.const a)
    have hprox_div : proximity (fun z ↦ (f (z + c₁) - a) / f z) ⊤ r ≤
        proximity (fun z ↦ f (z + c₁) / f z) ⊤ r + Real.posLog ‖-a‖ +
          proximity f⁻¹ ⊤ r + Real.log 2 := by
      rw [hsub_eq]
      have ha1 := proximity_add_top_le (hf_shift_m.div hf.meromorphic)
        ((Meromorphic.const (-a)).mul hf.meromorphic.inv) r
      have hm1 := proximity_mul_top_le (Meromorphic.const (-a)) hf.meromorphic.inv r
      rw [proximity_const] at hm1
      change proximity ((fun z ↦ f (z + c₁) / f z) + fun z ↦ (-a) * (f z)⁻¹) ⊤ r ≤
        proximity (fun z ↦ f (z + c₁) / f z) ⊤ r +
          proximity (fun z ↦ (-a) * (f z)⁻¹) ⊤ r + Real.log 2 at ha1
      change proximity (fun z ↦ (-a) * (f z)⁻¹) ⊤ r ≤
        Real.posLog ‖-a‖ + proximity f⁻¹ ⊤ r at hm1
      linarith
    have hlog_div : logCounting (fun z ↦ (f (z + c₁) - a) / f z) ⊤ r ≤ logCounting f⁻¹ ⊤ r := by
      by_cases hu0 : ∀ z, meromorphicOrderAt (fun w ↦ f (w + c₁) - a) z ≠ ⊤
      · have hmul_N := logCounting_mul_top_le hr1 hu_m hu0 hf.meromorphic.inv
          (fun z htop ↦ hf.meromorphicOrderAt_ne_top z
            (by simpa [meromorphicOrderAt_inv] using htop))
        change logCounting (fun z ↦ (f (z + c₁) - a) * (f z)⁻¹) ⊤ r ≤
          logCounting (fun z ↦ f (z + c₁) - a) ⊤ r + logCounting f⁻¹ ⊤ r at hmul_N
        simp_rw [← div_eq_mul_inv] at hmul_N
        rw [logCounting_top_of_differentiable hu_ent r, zero_add] at hmul_N
        exact hmul_N
      · push Not at hu0
        have hu_zero : (fun z ↦ f (z + c₁) - a) =ᶠ[codiscrete ℂ] 0 :=
          hu_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp hu0
        have hdiv_zero : (fun z ↦ (f (z + c₁) - a) / f z) =ᶠ[codiscrete ℂ] 0 :=
          hu_zero.mono fun z hz ↦ by simp [hz]
        rw [logCounting_congr_codiscrete hdiv_zero, logCounting_const_zero, Pi.zero_apply]
        exact logCounting_nonneg hr1
    have hchar_div : characteristic (fun z ↦ (f (z + c₁) - a) / f z) ⊤ r ≤
        proximity (fun z ↦ f (z + c₁) / f z) ⊤ r + characteristic f⁻¹ ⊤ r +
          Real.posLog ‖-a‖ + Real.log 2 := by
      change proximity (fun z ↦ (f (z + c₁) - a) / f z) ⊤ r +
          logCounting (fun z ↦ (f (z + c₁) - a) / f z) ⊤ r ≤
        proximity (fun z ↦ f (z + c₁) / f z) ⊤ r +
          (proximity f⁻¹ ⊤ r + logCounting f⁻¹ ⊤ r) + Real.posLog ‖-a‖ + Real.log 2
      linarith
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hf.meromorphic
      (R := r))).1
    change characteristic (fun z ↦ (f (z + c₁) - a) / f z + c₂) ⊤ r ≤
      characteristic (fun z ↦ (f (z + c₁) - a) / f z) ⊤ r + Real.posLog ‖c₂‖ + Real.log 2
      at hadd_c₂
    dsimp only [Ca, Cf] at hinv ⊢
    linarith
  obtain ⟨R_lo, hR_lo, hG_lo⟩ := lower_characteristic_of_root_bound hP hf hg₂_m hQ_ne hroot
  have hG_lo' : ∀ᶠ r in atTop,
      (P.natDegree : ℝ) * characteristic f ⊤ r ≤
        characteristic (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) ⊤ r + R_lo r := by
    filter_upwards [hG_lo] with r hr
    linarith
  have hG_pole : ∀ᶠ r in atTop,
      truncatedLogCounting (fun z ↦ P.eval (f z) * Q.eval (g₂ z)) ⊤ r ≤
        0 * characteristic f ⊤ r + 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have htr := truncatedLogCounting_le (f := fun z ↦ P.eval (f z) * Q.eval (g₂ z))
      (a := (⊤ : WithTop ℂ)) hr1
    rw [logCounting_top_of_differentiable hG_ent r] at htr
    linarith
  have hc_lo : (0 : ℝ) < (P.natDegree : ℝ) := by
    have hnat : 0 < P.natDegree := by omega
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (P.natDegree : ℝ) - 0 -
      (P.roots.toFinset.card : ℝ) - 1 * (Q.roots.toFinset.card : ℝ) := by
    have hr : ((P.roots.toFinset.card + Q.roots.toFinset.card : ℕ) : ℝ) <
        (P.natDegree : ℝ) := by exact_mod_cast hdeg
    push_cast at hr
    linarith
  exact th2_core hP hQ hf hg₂_m hα hα0 hα_small hQ_ne zero_le_one hc_lo hR_g₂ hR_lo
    (IsSmallError.zero f) hg₂_up hG_lo' hG_pole hpos

/-- For a transcendental meromorphic function `f : ℂ → ℂ` of finite Nevanlinna order, a small
meromorphic function `α : ℂ → ℂ`, `n, s : ℕ` with `s + 6 ≤ n`, `c : ℂ` with `f (· + c) - f` not
codiscretely zero when `s ≠ 0`, and `a : ℂ` with `α + a` not codiscretely zero,
`f z ^ n * (f (z + c) - f z) ^ s - α z - a` has infinitely many zeros in `ℂ`. -/
theorem corollary3 {f α : ℂ → ℂ} (hf : IsTranscendental f)
    (hf_ord : IsFiniteNevanlinnaOrder f)
    (hα : Meromorphic α) (hα_small : IsSmallError f (characteristic α ⊤))
    {n s : ℕ} (hs6 : s + 6 ≤ n) (c : ℂ)
    (hs_ne : s ≠ 0 → ¬ ((fun z ↦ f (z + c) - f z) =ᶠ[codiscrete ℂ] 0))
    (a : ℂ) (hαa : ¬ ((fun z ↦ α z + a) =ᶠ[codiscrete ℂ] 0)) :
    {z : ℂ | 0 < zeroMultiplicity
      (fun z ↦ f z ^ n * (f (z + c) - f z) ^ s - α z - a) z}.Infinite := by
  let P : Polynomial ℂ := Polynomial.X ^ n
  let Q : Polynomial ℂ := Polynomial.X ^ s
  have hQ : Q ≠ 0 := pow_ne_zero s Polynomial.X_ne_zero
  have hαa_m : Meromorphic (fun z ↦ α z + a) := hα.add (Meromorphic.const a)
  have hαa_small : IsSmallError f (characteristic (fun z ↦ α z + a) ⊤) := by
    have hdiff : IsSmallError f
        (fun r ↦ characteristic (fun z ↦ α z + a) ⊤ r - characteristic α ⊤ r) := by
      refine IsSmallError.of_abs_le (Eventually.of_forall fun r ↦ ?_)
        (IsSmallError.of_const hf (Real.posLog ‖-a‖ + Real.log 2))
      have hsh := abs_characteristic_sub_characteristic_shift_le hα (a₀ := -a) (r := r)
      have heq : (fun z ↦ α z - -a) = fun z ↦ α z + a := by ext z; simp
      rw [heq, abs_sub_comm] at hsh
      exact hsh.trans (le_abs_self _)
    exact (hα_small.add hdiff).congr_eventually (Eventually.of_forall fun r ↦ by ring)
  have hQ_ne : ¬ ((fun z ↦ Q.eval (f (z + c) + (-1 : ℂ) * f z)) =ᶠ[codiscrete ℂ] 0) := by
    have hpow : (fun z ↦ Q.eval (f (z + c) + (-1 : ℂ) * f z)) =
        fun z ↦ (f (z + c) - f z) ^ s := by
      ext z
      simp [Q, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_add_neg]
    rw [hpow]
    rcases eq_or_ne s 0 with rfl | hs0
    · intro h0
      have hbot : ∀ᶠ _ : ℂ in codiscrete ℂ, False := h0.mono fun z hz ↦ by simp at hz
      exact (Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp hbot (0 : ℂ))).elim
        fun _ hf_bot ↦ hf_bot
    · intro h0
      exact hs_ne hs0 (h0.mono fun z hz ↦ eq_zero_of_pow_eq_zero hz)
  have hroots_card_le : ∀ k : ℕ, (Polynomial.X ^ k : Polynomial ℂ).roots.toFinset.card ≤ 1 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [Polynomial.roots_X_pow k, Multiset.toFinset_nsmul {0} k hk0, Multiset.toFinset_singleton,
        Finset.card_singleton]
  have hdeg :
      Q.natDegree + P.roots.toFinset.card + 2 * Q.roots.toFinset.card + 2 < P.natDegree := by
    have hP_deg : P.natDegree = n := Polynomial.natDegree_X_pow n
    have hQ_deg : Q.natDegree = s := Polynomial.natDegree_X_pow s
    have hPr : P.roots.toFinset.card ≤ 1 := hroots_card_le n
    have hQr : Q.roots.toFinset.card ≤ 1 := hroots_card_le s
    omega
  have hmain := th2_meromorphic hQ hf hf_ord hαa_m hαa hαa_small c (-1 : ℂ) hQ_ne hdeg
  have heq : (fun z ↦ P.eval (f z) * Q.eval (f (z + c) + (-1 : ℂ) * f z) - (α z + a)) =
      fun z ↦ f z ^ n * (f (z + c) - f z) ^ s - α z - a := by
    ext z
    simp [P, Q, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  simpa only [heq] using hmain

end Papers.arxiv_2003_08846
