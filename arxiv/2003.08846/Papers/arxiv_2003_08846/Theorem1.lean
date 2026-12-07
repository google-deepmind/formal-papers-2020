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

import Papers.arxiv_2003_08846.Prelims
import PaperLib.Analysis.Nevanlinna.Yamanoi

/-!
# Hayman's Conjecture for Polynomial Compositions via Yamanoi's Theorem

Formalization of Yamanoi's higher-derivative zeros lemma, the main value-distribution theorem on
`(Q ∘ f)⁽ᵏ⁾`, and its corollaries (including Hayman's conjecture for `fⁿ f'`, `(fⁿ)⁽ᵏ⁾`, and
square-product polynomials) from Ta Thi Hoai An and Nguyen Viet Phuong,
*A note on Hayman's conjecture* (`arXiv:2003.08846v1`).

## Main declarations

In `namespace Papers.arxiv_2003_08846`:

* `lemma3_3`
* `th1`
* `corollary1`
* `corollary2`
* `corollary_sq_prod`

## Source correspondence

* `main.tex` (`arXiv:2003.08846v1`):
  - Lemma 3 (L174–179): `lemma3_3`.
  - Theorem 1 (L107–109, proof L181–203): `th1`.
  - Corollary 1 (L116–118): `corollary1`.
  - Corollary 2 (L121–122): `corollary2`.
  - Corollary 3 (L126–128): `corollary_sq_prod`.
-/

public section

open Filter MeromorphicOn Set

namespace Papers.arxiv_2003_08846

open ValueDistribution

/-- Yamanoi's inequality on zeros of higher derivatives: for a transcendental meromorphic function
`f : ℂ → ℂ`, `1 ≤ k`, `0 < ε`, and a finite set `A : Finset ℂ`, there exists `E ⊆ (e, ∞)` of
zero logarithmic density such that for all `r > e` outside `E`,
`k * N̄(r, f) + ∑ a ∈ A, (N(r, 1/(f - a)) - N̄(r, 1/(f - a))) ≤ N(r, 1/f⁽ᵏ⁺¹⁾) + ε * T(r, f)`. -/
theorem lemma3_3 {f : ℂ → ℂ} (hf : IsTranscendental f) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (A : Finset ℂ) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi (Real.exp 1) ∧ HasZeroLogDensity E ∧
      ∀ r : ℝ, Real.exp 1 < r → r ∉ E →
        (k : ℝ) * truncatedLogCounting f ⊤ r +
            ∑ a ∈ A, (logCounting f a r - truncatedLogCounting f a r) ≤
          logCounting (iteratedDeriv (k + 1) f) 0 r + ε * characteristic f ⊤ r :=
  yamanoi_higher_deriv_zeros hf hk hε A

/-- For a transcendental meromorphic function `f : ℂ → ℂ`, `1 ≤ k`, a complex polynomial `Q`
satisfying `Q.roots.toFinset.card + 1 ≤ Q.natDegree`, and `a ≠ 0`, the function
`(Q ∘ f)⁽ᵏ⁾ - a` has infinitely many zeros in `ℂ`. -/
theorem th1 {Q : Polynomial ℂ} {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hq : Q.roots.toFinset.card + 1 ≤ Q.natDegree) {a : ℂ} (ha : a ≠ 0) :
    {z : ℂ | 0 < zeroMultiplicity
      (fun w ↦ iteratedDeriv k (fun t ↦ Q.eval (f t)) w - a) z}.Infinite := by
  classical
  obtain ⟨hQ_deg, hQ_ne⟩ := natDegree_pos_of_roots_card_add_le le_rfl hq
  let Q₁ : Polynomial ℂ := Polynomial.C a⁻¹ * Q
  have ha_inv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hQ₁_ne : Q₁ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr ha_inv) hQ_ne
  have hQ₁_deg : Q₁.natDegree = Q.natDegree := Polynomial.natDegree_C_mul ha_inv
  have hQ₁_deg_pos : 1 ≤ Q₁.natDegree := hQ₁_deg ▸ hQ_deg
  have hQ₁_roots : Q₁.roots = Q.roots := Polynomial.roots_C_mul Q ha_inv
  let g : ℂ → ℂ := fun z ↦ Q₁.eval (f z)
  have hg_tr : IsTranscendental g := isTranscendental_polynomial_comp hf hQ₁_deg_pos
  set q : ℝ := (Q.natDegree : ℝ)
  have hq_ge_one : 1 ≤ q := by dsimp only [q]; exact_mod_cast hQ_deg
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge_one
  obtain ⟨R, hR_small, hR_ev⟩ := lemma3_2_isSmallError hg_tr k
  obtain ⟨E₀, hE₀_dens, hE₀_bd⟩ := hasZeroLogDensity_of_isSmallError hR_small
  have hYam := yamanoi_higher_deriv_zeros_singleton_zero_frequently hg_tr hk
    (ε := 1 / (2 * q)) (by positivity) hE₀_dens
  obtain ⟨C₁, _, hC₁⟩ := characteristic_polynomial_comp_sub_bdd hQ₁_ne hf.meromorphic
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_truncatedLogCounting_finset_sum_le_mul_characteristic hf.meromorphic Q.roots.toFinset
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl_le : (Q.roots.toFinset.card : ℝ) ≤ q - 1 := by
    have hcast : (Q.roots.toFinset.card : ℝ) + 1 ≤ q := by dsimp only [q]; exact_mod_cast hq
    linarith
  set C_tot : ℝ := ((q - 1) * C₁) / q + C₂
  have hT_big : ∀ᶠ r in atTop, 8 * q * C_tot ≤ characteristic g ⊤ r :=
    hg_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop (8 * q * C_tot)
  have hR_bd : ∀ᶠ r in atTop, r ∉ E₀ → |R r| ≤ (1 / (4 * q)) * characteristic g ⊤ r :=
    hE₀_bd (1 / (4 * q)) (by positivity)
  have hev : ∀ᶠ r in atTop,
      characteristic g ⊤ r ≤
        truncatedLogCounting g ⊤ r + logCounting g 0 r +
          logCounting (fun z ↦ iteratedDeriv k g z - 1) 0 r -
          logCounting (iteratedDeriv (k + 1) g) 0 r + R r ∧
      (r ∉ E₀ → |R r| ≤ (1 / (4 * q)) * characteristic g ⊤ r) ∧
      8 * q * C_tot ≤ characteristic g ⊤ r :=
    hR_ev.and (hR_bd.and hT_big)
  have hfreq : ∃ᶠ r in atTop,
      (1 / (8 * q)) * characteristic g ⊤ r ≤
        logCounting (fun w ↦ iteratedDeriv k g w - 1) 0 r := by
    refine (hYam.and_eventually hev).mono ?_
    rintro r ⟨⟨hrE₀, hr_exp, hYam_r⟩, hMill_r, hR_r, hT_r⟩
    have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr_exp.le
    have hN_top_nn : 0 ≤ truncatedLogCounting g ⊤ r := truncatedLogCounting_nonneg hr1
    have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
    have hkN_le : truncatedLogCounting g ⊤ r ≤ (k : ℝ) * truncatedLogCounting g ⊤ r := by
      nlinarith
    have hR_le : R r ≤ (1 / (4 * q)) * characteristic g ⊤ r :=
      (le_abs_self (R r)).trans (hR_r hrE₀)
    have hN0_le : truncatedLogCounting g 0 r ≤ (q - 1) * characteristic f ⊤ r + C₂ := by
      have h1 := truncatedLogCounting_polynomial_comp_zero_le hQ₁_ne hf.meromorphic hr1
      rw [hQ₁_roots] at h1
      have h2 := hC₂ hr1
      have h3 : (Q.roots.toFinset.card : ℝ) * characteristic f ⊤ r ≤
          (q - 1) * characteristic f ⊤ r :=
        mul_le_mul_of_nonneg_right hl_le hTf_nn
      change truncatedLogCounting g 0 r ≤ _ at h1
      linarith
    have hTf_le : characteristic f ⊤ r ≤ (1 / q) * characteristic g ⊤ r + C₁ / q := by
      have hval := (abs_le.mp (hC₁ r)).1
      rw [hQ₁_deg] at hval
      change -C₁ ≤ characteristic g ⊤ r - q * characteristic f ⊤ r at hval
      have hqf : q * characteristic f ⊤ r ≤ characteristic g ⊤ r + C₁ := by linarith
      have hdiv := div_le_div_of_nonneg_right hqf hq_pos.le
      rw [mul_div_cancel_left₀ _ hq_pos.ne', add_div, div_eq_inv_mul, ← one_div] at hdiv
      exact hdiv
    have hq1_Tf : (q - 1) * characteristic f ⊤ r ≤
        (1 - 1 / q) * characteristic g ⊤ r + ((q - 1) * C₁) / q := by
      have hmul := mul_le_mul_of_nonneg_left hTf_le (by linarith : 0 ≤ q - 1)
      have hrew : (q - 1) * ((1 / q) * characteristic g ⊤ r + C₁ / q) =
          (1 - 1 / q) * characteristic g ⊤ r + ((q - 1) * C₁) / q := by
        field_simp [hq_pos.ne']
      exact hmul.trans_eq hrew
    have hcomb : characteristic g ⊤ r ≤
        truncatedLogCounting g 0 r + logCounting (fun w ↦ iteratedDeriv k g w - 1) 0 r +
          (1 / (2 * q)) * characteristic g ⊤ r + R r := by
      linarith
    have hcomb2 : characteristic g ⊤ r ≤
        (1 - 1 / (4 * q)) * characteristic g ⊤ r +
          logCounting (fun w ↦ iteratedDeriv k g w - 1) 0 r + C_tot := by
      have hrew : (1 - 1 / q) * characteristic g ⊤ r + (1 / (2 * q)) * characteristic g ⊤ r +
          (1 / (4 * q)) * characteristic g ⊤ r = (1 - 1 / (4 * q)) * characteristic g ⊤ r := by
        field_simp [hq_pos.ne']; ring
      dsimp only [C_tot]
      linarith
    have h14 : (1 / (4 * q)) * characteristic g ⊤ r ≤
        logCounting (fun w ↦ iteratedDeriv k g w - 1) 0 r + C_tot := by
      linarith
    have hC_tot_le : C_tot ≤ (1 / (8 * q)) * characteristic g ⊤ r := by
      have h1 : 8 * q * C_tot / (8 * q) ≤ characteristic g ⊤ r / (8 * q) :=
        div_le_div_of_nonneg_right hT_r (by positivity)
      rw [mul_div_cancel_left₀ _ (by positivity : (8 * q : ℝ) ≠ 0), div_eq_inv_mul, ← one_div]
        at h1
      exact h1
    have h14_sub : (1 / (4 * q)) * characteristic g ⊤ r - (1 / (8 * q)) * characteristic g ⊤ r =
        (1 / (8 * q)) * characteristic g ⊤ r := by
      field_simp [hq_pos.ne']; ring
    linarith
  have hderiv_eq : (fun w ↦ iteratedDeriv k g w - 1) =
      fun w ↦ a⁻¹ * (iteratedDeriv k (fun t ↦ Q.eval (f t)) w - a) := by
    ext w
    have hg_fun : g = fun t ↦ a⁻¹ * Q.eval (f t) := by
      ext t; simp [g, Q₁]
    rw [hg_fun, iteratedDeriv_const_mul_field, mul_sub, inv_mul_cancel₀ ha]
  have hset : {z : ℂ | 0 < zeroMultiplicity (fun w ↦ iteratedDeriv k g w - 1) z} =
      {z : ℂ | 0 < zeroMultiplicity
        (fun w ↦ iteratedDeriv k (fun t ↦ Q.eval (f t)) w - a) z} := by
    ext z
    change (0 < zeroMultiplicity (fun w ↦ iteratedDeriv k g w - 1) z) ↔
      (0 < zeroMultiplicity (fun w ↦ iteratedDeriv k (fun t ↦ Q.eval (f t)) w - a) z)
    rw [hderiv_eq,
      zeroMultiplicity_const_mul ha_inv (fun w ↦ iteratedDeriv k (fun t ↦ Q.eval (f t)) w - a) z]
  exact hset ▸ infinite_zeroMultiplicity_of_frequently_le_logCounting hg_tr (by positivity) hfreq

/-- Hayman's conjecture: for a transcendental meromorphic function `f : ℂ → ℂ`, `1 ≤ n`, and
`a ≠ 0`, `f ^ n * deriv f - a` has infinitely many zeros in `ℂ`. -/
theorem corollary1 {f : ℂ → ℂ} (hf : IsTranscendental f) {n : ℕ} (hn : 1 ≤ n) {a : ℂ}
    (ha : a ≠ 0) :
    {z : ℂ | 0 < zeroMultiplicity (fun w ↦ f w ^ n * deriv f w - a) z}.Infinite := by
  classical
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  let Q : Polynomial ℂ := Polynomial.C (((n + 1 : ℕ) : ℂ)⁻¹) * Polynomial.X ^ (n + 1)
  have hdeg : Q.natDegree = n + 1 :=
    Polynomial.natDegree_C_mul_X_pow (n + 1) _ (inv_ne_zero hn1)
  have hroots : Q.roots.toFinset = {0} := by
    rw [show Q = Polynomial.C (((n + 1 : ℕ) : ℂ)⁻¹) * Polynomial.X ^ (n + 1) from rfl,
      Polynomial.roots_C_mul_X_pow (inv_ne_zero hn1) (n + 1)]
    simp
  have hq : Q.roots.toFinset.card + 1 ≤ Q.natDegree := by
    rw [hroots, hdeg, Finset.card_singleton]
    omega
  have hinf := th1 (hk := le_rfl) hf hq ha
  have hcod : (fun w ↦ iteratedDeriv 1 (fun t ↦ Q.eval (f t)) w - a) =ᶠ[codiscrete ℂ]
      fun w ↦ f w ^ n * deriv f w - a := by
    filter_upwards [hf.meromorphic.meromorphicOn.analyticAt_mem_codiscreteWithin] with w hwa
    have hQfun : (fun t ↦ Q.eval (f t)) =
        fun t ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * f t ^ (n + 1) := by
      ext t; simp [Q]
    have hd : HasDerivAt (fun t ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * f t ^ (n + 1))
        (f w ^ n * deriv f w) w := by
      have h1 := (hwa.differentiableAt.hasDerivAt.pow (n + 1)).const_mul (((n + 1 : ℕ) : ℂ)⁻¹)
      convert h1 using 1
      have hn1' : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [Nat.add_sub_cancel]
      field_simp [hn1']
    rw [iteratedDeriv_one, hQfun, hd.deriv]
  have hset :
      {z : ℂ | 0 < zeroMultiplicity (fun w ↦ iteratedDeriv 1 (fun t ↦ Q.eval (f t)) w - a) z} =
      {z : ℂ | 0 < zeroMultiplicity (fun w ↦ f w ^ n * deriv f w - a) z} := by
    ext z
    change (0 < zeroMultiplicity (fun w ↦ iteratedDeriv 1 (fun t ↦ Q.eval (f t)) w - a) z) ↔
      (0 < zeroMultiplicity (fun w ↦ f w ^ n * deriv f w - a) z)
    rw [zeroMultiplicity_congr_codiscrete hcod z]
  exact hset ▸ hinf

/-- For a transcendental meromorphic function `f : ℂ → ℂ`, `2 ≤ n`, `1 ≤ k`, and `a ≠ 0`,
`(f ^ n)⁽ᵏ⁾ - a` has infinitely many zeros in `ℂ`. -/
theorem corollary2 {f : ℂ → ℂ} (hf : IsTranscendental f) {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {a : ℂ} (ha : a ≠ 0) :
    {z : ℂ | 0 < zeroMultiplicity
      (fun w ↦ iteratedDeriv k (fun t ↦ f t ^ n) w - a) z}.Infinite := by
  classical
  let Q : Polynomial ℂ := Polynomial.X ^ n
  have hdeg : Q.natDegree = n := Polynomial.natDegree_X_pow n
  have hroots : Q.roots.toFinset = {0} := by
    have hn0 : n ≠ 0 := by omega
    simp [Q, hn0]
  have hq : Q.roots.toFinset.card + 1 ≤ Q.natDegree := by
    rw [hroots, hdeg, Finset.card_singleton]
    omega
  simpa [Q] using th1 hk hf hq ha

/-- For a transcendental meromorphic function `f : ℂ → ℂ`, `1 ≤ k`, `1 ≤ l`, any family
`a : Fin l → ℂ`, and `b ≠ 0`, the `k`-th derivative of
`(f - a 0) ^ 2 * ∏ i ≠ 0, (f - a i)` takes the value `b` infinitely often in `ℂ`. -/
theorem corollary_sq_prod {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (a : Fin l → ℂ) {f : ℂ → ℂ}
    (hf : IsTranscendental f) {b : ℂ} (hb : b ≠ 0) :
    {z : ℂ | 0 < zeroMultiplicity (fun w ↦ iteratedDeriv k (fun t ↦
      (f t - a ⟨0, hl⟩) ^ 2 * ∏ i ∈ Finset.univ.erase ⟨0, hl⟩, (f t - a i)) w - b) z}.Infinite := by
  classical
  let idx₀ : Fin l := ⟨0, hl⟩
  let P₁ : Polynomial ℂ := (Polynomial.X - Polynomial.C (a idx₀)) ^ 2
  let P₂ : Polynomial ℂ := ∏ i ∈ Finset.univ.erase idx₀, (Polynomial.X - Polynomial.C (a i))
  let Q : Polynomial ℂ := P₁ * P₂
  have hP₁_monic : P₁.Monic := (Polynomial.monic_X_sub_C (a idx₀)).pow 2
  have hP₂_monic : P₂.Monic := Polynomial.monic_prod_X_sub_C a (Finset.univ.erase idx₀)
  have hQ_monic : Q.Monic := hP₁_monic.mul hP₂_monic
  have hP₁_deg : P₁.natDegree = 2 := by
    rw [show P₁ = (Polynomial.X - Polynomial.C (a idx₀)) ^ 2 from rfl,
      (Polynomial.monic_X_sub_C (a idx₀)).natDegree_pow 2, Polynomial.natDegree_X_sub_C, mul_one]
  have hP₂_deg : P₂.natDegree = l - 1 := by
    rw [show P₂ = ∏ i ∈ Finset.univ.erase idx₀, (Polynomial.X - Polynomial.C (a i)) from rfl,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (a i)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ idx₀)]
  have hQ_deg : Q.natDegree = l + 1 := by
    rw [show Q = P₁ * P₂ from rfl, hP₁_monic.natDegree_mul hP₂_monic, hP₁_deg, hP₂_deg]
    omega
  have hsub : Q.roots.toFinset ⊆ Finset.univ.image a := by
    intro α hα
    have heval : Q.eval α = 0 :=
      (Polynomial.mem_roots hQ_monic.ne_zero).mp (Multiset.mem_toFinset.mp hα)
    simp only [Q, P₁, P₂, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, mul_eq_zero, pow_eq_zero_iff,
      OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, Finset.prod_eq_zero_iff] at heval
    rcases heval with h0 | ⟨i, _, hi⟩
    · exact Finset.mem_image.mpr ⟨idx₀, Finset.mem_univ idx₀, (sub_eq_zero.mp h0).symm⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (sub_eq_zero.mp hi).symm⟩
  have hq : Q.roots.toFinset.card + 1 ≤ Q.natDegree := by
    have hcard : Q.roots.toFinset.card ≤ l :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    omega
  have hinf := th1 hk hf hq hb
  simpa [Q, P₁, P₂, idx₀, Polynomial.eval_prod] using hinf

end Papers.arxiv_2003_08846
