/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Siyao Guo,
   Ilan Komargodski, "Threshold Secret Sharing Requires a Linear-Size Alphabet",
   Theory of Computing, Volume 16 (2), 2020, pp. 1–18, DOI: 10.4086/toc.2020.v016a002.
   Original paper copyright (c) 2020 Andrej Bogdanov, Siyao Guo, and Ilan Komargodski,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties. Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.toc_2020_v016a002.ZeroSumGame
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Choose.Basic

/-!
# Limitations of the Game Relaxation (Section 4)

This module formalizes Section 4 of Bogdanov, Guo, and Komargodski (2020),
*"Threshold Secret Sharing Requires a Linear-Size Alphabet"*
(Theory of Computing, Vol. 16, Art. 2, 2020, DOI: 10.4086/toc.2020.v016a002, CC-BY-3.0).

* `minTerms`: the collection of minimal qualified sets (minterms) of an access structure.
* `thm_1_4`: Alice has a winning strategy in `G(A, θ)` whenever `0 ≤ θ` and
  `((minTerms A).card - 1 : ℝ) * θ ≤ 1` (i.e. `θ ≤ 1 / (|min A| - 1)`).
* `thm_1_3`: Alice has a winning strategy in `G(THR_n^t, θ)` whenever `0 < θ ≤ 1 / t`,
  showing that Theorem 1.2 is tight.
-/

public section

namespace Papers.toc_2020_v016a002

open scoped BigOperators
open Polynomial

section Theorem14

/-- Minimal qualified sets (minterms) of an access structure `A`. -/
def minTerms {n : ℕ} (A : AccessStructure n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun M ↦ M ∈ A.R ∧ ∀ M' ⊂ M, M' ∉ A.R

lemma minTerms_nonempty {n : ℕ} (A : AccessStructure n) : (minTerms A).Nonempty := by
  classical
  have hne : (Finset.univ.filter fun M : Finset (Fin n) ↦ M ∈ A.R).Nonempty := by
    obtain ⟨B, hB⟩ := A.R_nonempty
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩⟩
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, (Finset.mem_filter.mp hM).2, ?_⟩⟩
  intro M' hM' hM'R
  have hlt := Finset.card_lt_card hM'
  have hle := hmin M' (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hM'R⟩)
  omega

lemma exists_minTerm_subset {n : ℕ} (A : AccessStructure n) {B : Finset (Fin n)}
    (hB : B ∈ A.R) : ∃ M ∈ minTerms A, M ⊆ B := by
  classical
  have hne : (Finset.univ.filter fun M : Finset (Fin n) ↦ M ⊆ B ∧ M ∈ A.R).Nonempty :=
    ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B, Finset.Subset.rfl, hB⟩⟩
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨_, hMB, hMR⟩ := Finset.mem_filter.mp hM
  refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hMR, ?_⟩, hMB⟩
  intro M' hM' hM'R
  have hlt := Finset.card_lt_card hM'
  have hle := hmin M'
    (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hM'.subset.trans hMB, hM'R⟩)
  omega

private noncomputable def uniformMintermStrategy {n : ℕ} (A : AccessStructure n) :
    AliceStrategy A where
  w X := if X ∈ minTerms A then (1 : ℝ) / (minTerms A).card else 0
  nonneg X := by
    split_ifs
    · positivity
    · exact le_rfl
  support_outside_S X hXS := by
    split_ifs with hX
    · exact False.elim (Finset.disjoint_left.mp A.disjoint hXS (Finset.mem_filter.mp hX).2.1)
    · rfl
  sum_eq_one := by
    have hpos : (0 : ℝ) < (minTerms A).card :=
      Nat.cast_pos.mpr (minTerms_nonempty A).card_pos
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hpos.ne']

private lemma sdiff_payoff_ge {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (M B : Finset (Fin n)) :
    (if M ⊆ B then (1 : ℝ) else -θ) ≤ (-θ) ^ (M \ B).card := by
  by_cases hMB : M ⊆ B
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hMB)),
      Finset.sdiff_eq_empty_iff_subset.mpr hMB, Finset.card_empty, pow_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hMB h))]
    have hne : (M \ B).Nonempty := Finset.sdiff_nonempty.mpr hMB
    obtain ⟨k, hk⟩ : ∃ k, (M \ B).card = k + 1 := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
    rw [hk, pow_succ', neg_mul]
    have hle : (-θ) ^ k ≤ 1 := by
      calc
        (-θ) ^ k ≤ |(-θ) ^ k| := le_abs_self _
        _ = θ ^ k := by rw [abs_pow, abs_neg, abs_of_nonneg hθ0]
        _ ≤ 1 := pow_le_one₀ hθ0 hθ1
    nlinarith [hθ0]

/-- **Theorem 1.4** (Bogdanov–Guo–Komargodski 2020): For every access structure `A`, Alice has
a winning strategy in `G(A, θ)` whenever `0 ≤ θ ≤ 1` and `(|min A| - 1) * θ ≤ 1`. -/
theorem thm_1_4 {n : ℕ} (A : AccessStructure n) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : ((minTerms A).card - 1 : ℝ) * θ ≤ 1) :
    AliceWins A (fun _ ↦ θ) := by
  refine ⟨uniformMintermStrategy A, fun B hBR ↦ ?_⟩
  have hgp : ∀ X : Finset (Fin n), gamePayoff (fun _ ↦ θ) X B = (-θ) ^ (X \ B).card := by
    intro X
    simp [gamePayoff, Finset.prod_const]
  simp_rw [hgp]
  obtain ⟨M₀, hM₀, hM₀B⟩ := exists_minTerm_subset A hBR
  have hm_pos : (0 : ℝ) < (minTerms A).card :=
    Nat.cast_pos.mpr (minTerms_nonempty A).card_pos
  have hsum :
      ((minTerms A).card : ℝ)⁻¹ * (1 + θ - (minTerms A).card * θ) ≤
        ∑ X : Finset (Fin n),
          (uniformMintermStrategy A).w X * (-θ) ^ (X \ B).card := by
    have h1 :
        ∑ X ∈ minTerms A, (1 : ℝ) / (minTerms A).card * (if X ⊆ B then (1 : ℝ) else -θ) ≤
          ∑ X : Finset (Fin n),
            (uniformMintermStrategy A).w X * (-θ) ^ (X \ B).card := by
      have hite :
          ∑ X : Finset (Fin n), (uniformMintermStrategy A).w X * (-θ) ^ (X \ B).card =
            ∑ X ∈ minTerms A, (1 : ℝ) / (minTerms A).card * (-θ) ^ (X \ B).card := by
        simp only [uniformMintermStrategy, ite_mul, zero_mul, Finset.sum_ite_mem,
          Finset.univ_inter]
      rw [hite]
      refine Finset.sum_le_sum fun X _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (sdiff_payoff_ge hθ0 hθ1 X B) (by positivity)
    have h2 :
        ((minTerms A).card : ℝ)⁻¹ * (1 + θ - (minTerms A).card * θ) ≤
          ∑ X ∈ minTerms A, (1 : ℝ) / (minTerms A).card * (if X ⊆ B then (1 : ℝ) else -θ) := by
      have hsub :
          ∑ X ∈ minTerms A, (if X ⊆ B then (1 : ℝ) else -θ) ≥
            1 - (((minTerms A).card : ℝ) - 1) * θ := by
        have hsplit := (Finset.add_sum_erase (minTerms A)
          (fun X ↦ if X ⊆ B then (1 : ℝ) else -θ) hM₀).symm
        rw [hsplit, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hM₀B))]
        have hrest :
            (((minTerms A).card : ℝ) - 1) * (-θ) ≤
              ∑ X ∈ (minTerms A).erase M₀, (if X ⊆ B then (1 : ℝ) else -θ) := by
          have hcard : (((minTerms A).erase M₀).card : ℝ) = (minTerms A).card - 1 := by
            rw [Finset.card_erase_of_mem hM₀,
              Nat.cast_sub (minTerms_nonempty A).card_pos, Nat.cast_one]
          rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun X _ ↦ ?_
          split_ifs <;> linarith
        linarith
      rw [← Finset.mul_sum, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    exact h2.trans h1
  refine le_trans ?_ hsum
  have hnn : 0 ≤ 1 + θ - (minTerms A).card * θ := by linarith
  exact mul_nonneg (by positivity) hnn

end Theorem14

section Theorem13

private noncomputable def charPoly (t : ℕ) (θ : ℝ) : Polynomial ℝ :=
  (X + 1) ^ t * (C (1 / θ) - X)

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, Finset.sum_insert ha, ih]

private lemma X_add_one_pow_coeff (t m : ℕ) :
    ((X + 1 : Polynomial ℝ) ^ t).coeff m = (t.choose m : ℝ) := by
  rw [add_pow]
  simp only [one_pow, mul_one, poly_sum_coeff]
  simp_rw [← C_eq_natCast, mul_comm (X ^ _), coeff_C_mul_X_pow, eq_comm (a := m)]
  rw [Finset.sum_ite_eq' (Finset.range (t + 1)) m (fun k ↦ (t.choose k : ℝ))]
  by_cases hm : m < t + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_range.mpr hm)))]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm (Finset.mem_range.mp h))),
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma charPoly_coeff_nonneg {t : ℕ} (ht : 1 ≤ t) {θ : ℝ} (hθ0 : 0 < θ)
    (hθt : θ ≤ 1 / (t : ℝ)) (j : ℕ) (hj : j ≤ t) :
    0 ≤ (charPoly t θ).coeff j := by
  have hsplit : charPoly t θ = C (1 / θ) * (X + 1) ^ t - X * (X + 1) ^ t := by
    simp only [charPoly, mul_sub, mul_comm ((X + 1) ^ t) (C (1 / θ)),
      mul_comm ((X + 1) ^ t) X]
  rw [hsplit, coeff_sub, coeff_C_mul]
  have hc : ∀ m, ((X + 1 : Polynomial ℝ) ^ t).coeff m = (t.choose m : ℝ) :=
    X_add_one_pow_coeff t
  cases j with
  | zero =>
    simp only [coeff_X_mul_zero, sub_zero, hc 0, Nat.choose_zero_right, Nat.cast_one, mul_one]
    positivity
  | succ k =>
    rw [coeff_X_mul, hc (k + 1), hc k]
    have hmul : ((k + 1 : ℕ) : ℝ) * (t.choose (k + 1) : ℝ) =
        ((t - k : ℕ) : ℝ) * (t.choose k : ℝ) := by
      have hid : t.choose (k + 1) * (k + 1) = t.choose k * (t - k) := by
        simpa [mul_comm] using Nat.choose_succ_right_eq t k
      have hid' : (k + 1) * t.choose (k + 1) = (t - k) * t.choose k := by
        linarith
      exact_mod_cast hid'
    have hj_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((t - k : ℕ) : ℝ) * (1 / θ) := by
      have h1 : (1 : ℕ) ≤ t - k := by omega
      have h1r : (1 : ℝ) ≤ ((t - k : ℕ) : ℝ) := by exact_mod_cast h1
      have ht_le : (t : ℝ) ≤ 1 / θ := (le_div_iff₀ hθ0).mpr (by
        have h' := mul_le_mul_of_nonneg_left hθt (Nat.cast_nonneg t)
        rwa [mul_one_div_cancel (by positivity)] at h')
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast hj
      nlinarith
    have hc_nn : (0 : ℝ) ≤ t.choose k := Nat.cast_nonneg _
    have hprod_nn :
        0 ≤ ((k + 1 : ℕ) : ℝ) * (1 / θ * (t.choose (k + 1) : ℝ) - (t.choose k : ℝ)) := by
      calc
        ((k + 1 : ℕ) : ℝ) * (1 / θ * (t.choose (k + 1) : ℝ) - (t.choose k : ℝ))
            = (1 / θ) * (((k + 1 : ℕ) : ℝ) * (t.choose (k + 1) : ℝ)) -
                ((k + 1 : ℕ) : ℝ) * (t.choose k : ℝ) := by ring
        _ = (((t - k : ℕ) : ℝ) * (1 / θ) - ((k + 1 : ℕ) : ℝ)) * (t.choose k : ℝ) := by
                rw [hmul]; ring
        _ ≥ 0 := mul_nonneg (by linarith) hc_nn
    nlinarith

private noncomputable def seqA (t : ℕ) (θ : ℝ) : ℕ → ℝ
  | s =>
    if s < t then 0
    else if s = t then 1
    else ∑ j : Fin (t + 1),
      (charPoly t θ).coeff j * seqA t θ (s - (t + 1) + j)
  decreasing_by
    have hj' : (j : ℕ) < t + 1 := j.isLt
    omega

private lemma seqA_lt {t : ℕ} {θ : ℝ} {s : ℕ} (hs : s < t) : seqA t θ s = 0 := by
  rw [seqA, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs))]

private lemma seqA_eq {t : ℕ} {θ : ℝ} : seqA t θ t = 1 := by
  rw [seqA, ite_eq_right_iff.mpr (fun h ↦ False.elim ((lt_irrefl t) h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]

private lemma seqA_succ {t : ℕ} {θ : ℝ} {s : ℕ} (hs : t < s) :
    seqA t θ s =
      ∑ j ∈ Finset.range (t + 1), (charPoly t θ).coeff j * seqA t θ (s - (t + 1) + j) := by
  conv_lhs => rw [seqA]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs.not_gt h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hs.ne' h))]
  exact Fin.sum_univ_eq_sum_range (fun j ↦ (charPoly t θ).coeff j * seqA t θ (s - (t + 1) + j)) _

private lemma seqA_nonneg {t : ℕ} (ht : 1 ≤ t) {θ : ℝ} (hθ0 : 0 < θ) (hθt : θ ≤ 1 / (t : ℝ)) :
    ∀ s, 0 ≤ seqA t θ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases h1 : s < t
    · rw [seqA_lt h1]
    · by_cases h2 : s = t
      · subst h2; rw [seqA_eq]; exact zero_le_one
      · have hs : t < s := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        rw [seqA_succ hs]
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hlt : s - (t + 1) + j < s := by omega
        exact mul_nonneg (charPoly_coeff_nonneg ht hθ0 hθt j hj') (ih _ hlt)

private lemma neg_charPoly_eq (t : ℕ) (θ : ℝ) :
    -charPoly t θ =
      X ^ (t + 1) - ∑ j ∈ Finset.range (t + 1), C ((charPoly t θ).coeff j) * X ^ j := by
  have hdeg : (charPoly t θ).natDegree ≤ t + 1 := by
    refine (natDegree_mul_le).trans ?_
    have h1 : ((X + 1 : Polynomial ℝ) ^ t).natDegree ≤ t :=
      (natDegree_pow_le).trans (by simp)
    have h2 : (C (1 / θ) - X : Polynomial ℝ).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp [natDegree_C, natDegree_X]
    omega
  have hlead : (charPoly t θ).coeff (t + 1) = -1 := by
    have hsp : charPoly t θ = C (1 / θ) * (X + 1) ^ t - X * (X + 1) ^ t := by
      simp only [charPoly, mul_sub, mul_comm ((X + 1) ^ t) (C (1 / θ)),
        mul_comm ((X + 1) ^ t) X]
    rw [hsp, coeff_sub, coeff_C_mul, coeff_X_mul]
    have hdeg' : ((X + 1 : Polynomial ℝ) ^ t).natDegree ≤ t :=
      (natDegree_pow_le).trans (by simp)
    have hzero : ((X + 1 : Polynomial ℝ) ^ t).coeff (t + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hm : ((X + 1 : Polynomial ℝ) ^ t).coeff t = 1 := by
      rw [X_add_one_pow_coeff, Nat.choose_self, Nat.cast_one]
    simp [hzero, hm]
  ext s
  rw [coeff_neg, coeff_sub, coeff_X_pow, poly_sum_coeff]
  simp_rw [coeff_C_mul_X_pow, eq_comm (a := s)]
  rw [Finset.sum_ite_eq' (Finset.range (t + 1)) s (fun j ↦ (charPoly t θ).coeff j)]
  by_cases hs1 : s = t + 1
  · subst hs1
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ite_eq_right_iff.mpr (fun h ↦ by simp at h), hlead]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs1 h.symm))]
    by_cases hs2 : s < t + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_range.mpr hs2)))]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs2 (Finset.mem_range.mp h)))]
      rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))]; ring

private lemma seqA_annihilates_shift (t n : ℕ) (θ : ℝ) (m : ℕ) (hm : m + t + 1 ≤ n) :
    ∑ s ∈ Finset.range (n + 1), seqA t θ s * (X ^ m * (-charPoly t θ)).coeff s = 0 := by
  have hexp :
      X ^ m * (-charPoly t θ) =
        X ^ (m + t + 1) -
          ∑ j ∈ Finset.range (t + 1), C ((charPoly t θ).coeff j) * X ^ (m + j) := by
    rw [neg_charPoly_eq, mul_sub, Finset.mul_sum, ← pow_add, show m + (t + 1) = m + t + 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (X ^ m) (C _), mul_assoc, ← pow_add]
  rw [hexp]
  simp_rw [coeff_sub, coeff_X_pow, poly_sum_coeff, coeff_C_mul_X_pow, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hlead :
      ∑ s ∈ Finset.range (n + 1), seqA t θ s * (if s = m + t + 1 then (1 : ℝ) else 0) =
        seqA t θ (m + t + 1) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
      show m + t + 1 < n + 1 by omega, ↓reduceIte]
  have htail :
      ∑ s ∈ Finset.range (n + 1),
          seqA t θ s * ∑ j ∈ Finset.range (t + 1),
            (if s = m + j then (charPoly t θ).coeff j else 0) =
        ∑ j ∈ Finset.range (t + 1), (charPoly t θ).coeff j * seqA t θ (m + j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < t + 1 := Finset.mem_range.mp hj
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
      show m + j < n + 1 by omega, ↓reduceIte]
    rw [mul_comm]
  rw [hlead, htail, seqA_succ (by omega), show m + t + 1 - (t + 1) = m by omega, sub_self]

private noncomputable def thresholdPoly (n : ℕ) (B : Finset (Fin n)) (θ : ℝ) : Polynomial ℝ :=
  (1 + X) ^ B.card * (1 - C θ * X) ^ (n - B.card)

private lemma prod_one_add_C_mul_X_coeff_aux {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) :
    ∀ s, (∏ i ∈ S, (1 + C (c i) * X)).coeff s =
      ∑ Y ∈ Finset.powersetCard s S, ∏ i ∈ Y, c i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro s
    cases s with
    | zero => simp
    | succ k =>
      rw [Finset.prod_empty, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero k h)),
        Finset.powersetCard_eq_filter, Finset.powerset_empty, Finset.filter_singleton,
        ite_eq_right_iff.mpr (fun h ↦ by simp at h), Finset.sum_empty]
  | @insert a S ha ih =>
    intro s
    rw [Finset.prod_insert ha, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
    cases s with
    | zero =>
      simp only [coeff_X_mul_zero, mul_zero, add_zero, Finset.powersetCard_zero,
        Finset.sum_singleton, Finset.prod_empty]
      simpa [Finset.powersetCard_zero] using ih 0
    | succ k =>
      have hdisj : Disjoint (Finset.powersetCard (k + 1) S)
          ((Finset.powersetCard k S).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro Y hY1 hY2
        obtain ⟨Z, _, rfl⟩ := Finset.mem_image.mp hY2
        exact ha ((Finset.mem_powersetCard.mp hY1).1 (Finset.mem_insert_self a Z))
      rw [coeff_X_mul, ih (k + 1), ih k, Finset.powersetCard_succ_insert ha,
        Finset.sum_union hdisj, Finset.sum_image]
      · congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y hY ↦ ?_
        rw [Finset.prod_insert (fun h ↦ ha ((Finset.mem_powersetCard.mp hY).1 h))]
      · intro x hx y hy hxy
        have hxa : a ∉ x := fun h ↦ ha ((Finset.mem_powersetCard.mp hx).1 h)
        have hya : a ∉ y := fun h ↦ ha ((Finset.mem_powersetCard.mp hy).1 h)
        simpa [Finset.erase_insert hxa, Finset.erase_insert hya] using
          congrArg (fun t ↦ t.erase a) hxy

private lemma thresholdPoly_coeff {n : ℕ} (B : Finset (Fin n)) (θ : ℝ) (s : ℕ) :
    (thresholdPoly n B θ).coeff s =
      ∑ Y ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
        ∏ i ∈ Y, (if i ∈ B then (1 : ℝ) else -θ) := by
  have hprod :
      (∏ i : Fin n, (1 + C (if i ∈ B then (1 : ℝ) else -θ) * X)) = thresholdPoly n B θ := by
    have hsplit :
        (∏ i : Fin n, (1 + C (if i ∈ B then (1 : ℝ) else -θ) * X)) =
          (∏ i ∈ B, (1 + C (1 : ℝ) * X)) *
            (∏ i ∈ Finset.univ \ B, (1 + C (-θ) * X)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ B)]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [hi]
      · have hsdiff : Finset.univ.filter (fun i ↦ i ∉ B) = Finset.univ \ B := by
          ext i; simp
        rw [hsdiff]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [(Finset.mem_sdiff.mp hi).2]
    rw [hsplit, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ B),
      Finset.card_univ, Fintype.card_fin]
    simp only [C_1, one_mul, C_neg, neg_mul, ← sub_eq_add_neg, thresholdPoly]
  rw [← hprod, prod_one_add_C_mul_X_coeff_aux]

private lemma charPoly_dvd_thresholdPoly {n t : ℕ} (B : Finset (Fin n)) (htB : t ≤ B.card)
    (hBn : B.card < n) {θ : ℝ} (hθ : θ ≠ 0) :
    -charPoly t θ ∣ thresholdPoly n B θ := by
  have h1 : (X + 1 : Polynomial ℝ) ^ t ∣ (1 + X) ^ B.card := by
    rw [add_comm 1 X]
    exact pow_dvd_pow (X + 1) htB
  have h2 : (C (1 / θ) - X : Polynomial ℝ) ∣ (1 - C θ * X) ^ (n - B.card) := by
    have hdvd1 : C (1 / θ) - X ∣ 1 - C θ * X := by
      refine ⟨C θ, ?_⟩
      rw [sub_mul, ← map_mul, one_div_mul_cancel hθ, map_one, mul_comm X (C θ)]
    exact hdvd1.trans (dvd_pow_self _ (by omega))
  exact neg_dvd.mpr (mul_dvd_mul h1 h2)

private lemma thresholdPoly_sum_eq_zero {n t : ℕ} (B : Finset (Fin n)) (ht : 1 ≤ t)
    (htB : t ≤ B.card) (hBn : B.card < n) {θ : ℝ} (hθ : θ ≠ 0) :
    ∑ s ∈ Finset.range (n + 1), seqA t θ s * (thresholdPoly n B θ).coeff s = 0 := by
  obtain ⟨h, hh⟩ := charPoly_dvd_thresholdPoly B htB hBn hθ
  have hg_deg : (thresholdPoly n B θ).natDegree ≤ n := by
    refine (natDegree_mul_le).trans ?_
    have h1 : ((1 + X : Polynomial ℝ) ^ B.card).natDegree ≤ B.card :=
      (natDegree_pow_le).trans (by simp)
    have h2 : ((1 - C θ * X : Polynomial ℝ) ^ (n - B.card)).natDegree ≤ n - B.card := by
      refine (natDegree_pow_le).trans ?_
      have hsub : (1 - C θ * X : Polynomial ℝ).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans ?_
        simp only [natDegree_one]
        exact max_le zero_le_one ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      nlinarith
    omega
  have hp_deg : (-charPoly t θ).natDegree = t + 1 := by
    rw [natDegree_neg, charPoly, natDegree_mul]
    · have h1 : ((X + 1 : Polynomial ℝ) ^ t).natDegree = t := by
        rw [natDegree_pow, show (X + 1 : Polynomial ℝ) = X + C 1 by simp, natDegree_X_add_C,
          mul_one]
      have h2 : (C (1 / θ) - X : Polynomial ℝ).natDegree = 1 := by
        rw [show C (1 / θ) - X = -(X - C (1 / θ)) by ring, natDegree_neg, natDegree_X_sub_C]
      rw [h1, h2]
    · exact pow_ne_zero t (X_add_C_ne_zero 1)
    · intro h0
      have := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0
      simp at this
  have hp_ne : (-charPoly t θ) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hp_deg
    omega
  have hh_deg : h.natDegree ≤ n - (t + 1) := by
    by_cases hh0 : h = 0
    · simp [hh0]
    · have hmul := natDegree_mul hp_ne hh0
      rw [← hh, hp_deg] at hmul
      omega
  have hh_sum : h = ∑ m ∈ Finset.range (n - t), C (h.coeff m) * X ^ m := by
    conv_lhs => rw [as_sum_range' h (n - t) (by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ C_mul_X_pow_eq_monomial.symm
  rw [hh, mul_comm (-charPoly t θ) h, hh_sum, Finset.sum_mul]
  simp_rw [poly_sum_coeff, mul_assoc, coeff_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm' : m + t + 1 ≤ n := by
    have := Finset.mem_range.mp hm
    omega
  calc
    ∑ s ∈ Finset.range (n + 1), seqA t θ s * (h.coeff m * (X ^ m * -charPoly t θ).coeff s)
        = h.coeff m *
            ∑ s ∈ Finset.range (n + 1), seqA t θ s * (X ^ m * -charPoly t θ).coeff s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = 0 := by rw [seqA_annihilates_shift t n θ m hm', mul_zero]

private noncomputable def thresholdAliceStrategy {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθt : θ ≤ 1 / (t : ℝ)) :
    AliceStrategy (thresholdAccess t n ht htn) :=
  let denom : ℝ := ∑ X : Finset (Fin n), seqA t θ X.card
  have hdenom_pos : 0 < denom := by
    obtain ⟨X₀, _, hX₀⟩ := Finset.exists_subset_card_eq
      (show t ≤ (Finset.univ : Finset (Fin n)).card by simpa using htn)
    have hX₀_mem : X₀ ∈ (Finset.univ : Finset (Finset (Fin n))) := Finset.mem_univ _
    have hle : seqA t θ X₀.card ≤ denom :=
      Finset.single_le_sum (fun X _ ↦ seqA_nonneg ht hθ0 hθt X.card) hX₀_mem
    rw [hX₀, seqA_eq] at hle
    linarith
  { w := fun X ↦ seqA t θ X.card / denom
    nonneg := fun X ↦ div_nonneg (seqA_nonneg ht hθ0 hθt X.card) hdenom_pos.le
    support_outside_S := fun X hXS ↦ by
      have hlt : X.card < t := by
        have hle := (Finset.mem_filter.mp hXS).2
        omega
      rw [seqA_lt hlt, zero_div]
    sum_eq_one := by
      rw [← Finset.sum_div, div_self hdenom_pos.ne'] }

/-- **Theorem 1.3** (Bogdanov–Guo–Komargodski 2020): For every threshold access structure
`THR_n^t` (`1 ≤ t ≤ n`), Alice has a winning strategy in `G(THR_n^t, θ)` whenever
`0 < θ ≤ 1 / t`. -/
theorem thm_1_3 {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθt : θ ≤ 1 / (t : ℝ)) :
    AliceWins (thresholdAccess t n ht htn) (fun _ ↦ θ) := by
  refine ⟨thresholdAliceStrategy ht htn hθ0 hθt, fun B hBR ↦ ?_⟩
  have hgp : ∀ X : Finset (Fin n), gamePayoff (fun _ ↦ θ) X B = (-θ) ^ (X \ B).card := by
    intro X
    simp [gamePayoff, Finset.prod_const]
  simp_rw [hgp]
  have htB : t ≤ B.card := (Finset.mem_filter.mp hBR).2
  by_cases hBuniv : B = Finset.univ
  · subst hBuniv
    have h1 : ∀ X : Finset (Fin n), (-θ) ^ (X \ Finset.univ).card = 1 := by
      intro X
      rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ X), Finset.card_empty, pow_zero]
    simp_rw [h1, mul_one]
    rw [(thresholdAliceStrategy ht htn hθ0 hθt).sum_eq_one]
    exact zero_le_one
  · have hBn : B.card < n := by
      have hss : B ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hBuniv
      simpa using Finset.card_lt_card hss
    have hpay :
        ∑ X : Finset (Fin n), seqA t θ X.card * (-θ) ^ (X \ B).card =
          ∑ s ∈ Finset.range (n + 1), seqA t θ s * (thresholdPoly n B θ).coeff s := by
      have hpow :
          ∀ X : Finset (Fin n), (-θ) ^ (X \ B).card =
            ∏ i ∈ X, (if i ∈ B then (1 : ℝ) else -θ) := by
        intro X
        rw [← Finset.prod_filter_mul_prod_filter_not X (· ∈ B)]
        have h1 : ∏ i ∈ X.filter (· ∈ B), (if i ∈ B then (1 : ℝ) else -θ) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        have h2 :
            ∏ i ∈ X.filter (fun i ↦ i ∉ B), (if i ∈ B then (1 : ℝ) else -θ) =
              (-θ) ^ (X \ B).card := by
          have hsdiff : X.filter (fun i ↦ i ∉ B) = X \ B := by ext i; simp
          rw [hsdiff]
          have hcongr : ∏ i ∈ X \ B, (if i ∈ B then (1 : ℝ) else -θ) = ∏ _i ∈ X \ B, (-θ) :=
            Finset.prod_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
              False.elim ((Finset.mem_sdiff.mp hi).2 h)
          rw [hcongr, Finset.prod_const]
        rw [h1, one_mul, h2]
      simp_rw [hpow, thresholdPoly_coeff]
      have hfib :
          ∑ X : Finset (Fin n), seqA t θ X.card * ∏ i ∈ X, (if i ∈ B then (1 : ℝ) else -θ) =
            ∑ s ∈ Finset.range (n + 1),
              ∑ X ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun X ↦ X.card = s),
                seqA t θ X.card * ∏ i ∈ X, (if i ∈ B then (1 : ℝ) else -θ) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun X _ ↦ ?_) _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ X))
      rw [hfib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hpw : Finset.powersetCard s (Finset.univ : Finset (Fin n)) =
          (Finset.univ : Finset (Finset (Fin n))).filter (fun X ↦ X.card = s) := by
        ext X; simp
      rw [hpw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [(Finset.mem_filter.mp hX).2]
    have hzero := thresholdPoly_sum_eq_zero B ht htB hBn hθ0.ne'
    have hnum0 : ∑ X : Finset (Fin n), seqA t θ X.card * (-θ) ^ (X \ B).card = 0 :=
      hpay.trans hzero
    have htot :
        ∑ X : Finset (Fin n),
          (thresholdAliceStrategy ht htn hθ0 hθt).w X * (-θ) ^ (X \ B).card = 0 := by
      have hw : ∀ X, (thresholdAliceStrategy ht htn hθ0 hθt).w X * (-θ) ^ (X \ B).card =
          (seqA t θ X.card * (-θ) ^ (X \ B).card) / ∑ Y : Finset (Fin n), seqA t θ Y.card := by
        intro X
        simp [thresholdAliceStrategy, div_mul_eq_mul_div]
      simp_rw [hw, ← Finset.sum_div, hnum0, zero_div]
    rw [htot]

end Theorem13

end Papers.toc_2020_v016a002

end
