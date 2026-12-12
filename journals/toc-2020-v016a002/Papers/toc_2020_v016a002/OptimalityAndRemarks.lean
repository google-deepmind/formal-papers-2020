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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of Theorem 1.2 and Concluding Remarks (Sections 5–6)

This module formalizes Sections 5 and 6 of Bogdanov, Guo, and Komargodski (2020),
*"Threshold Secret Sharing Requires a Linear-Size Alphabet"*
(Theory of Computing, Vol. 16, Art. 2, 2020, DOI: 10.4086/toc.2020.v016a002, CC-BY-3.0).

* `shamirPoly` & `claim_5_1`: For any finite field `F` of cardinality `n ≥ 2`, placing the secret
  `s ∈ F` as the coefficient of `X ^ (n - 2)` in `p(x) = s * x ^ (n - 2) + r(x)` (with
  `deg(r) < n - 2`) yields an `(n - 1)`-out-of-`n` secret sharing scheme over `F` with `F`-sized
  secrets and `F`-sized shares.
* `sdiff_prob_le` & `claim_6_1`: For any i.i.d. random subsets `A, B ⊆ Fin n`,
  `Pr[|A ∆ B| = s] ≤ C(n, s) * Pr[A = B]`, and consequently
  `E[(-1 / (c * n)) ^ |A ∆ B|] > 0` whenever `sinh(1 / c) < 1` (e.g. `c > 1 / ln(1 + √2)`).
-/

public section

namespace Papers.toc_2020_v016a002

open scoped BigOperators

section Claim51

open Polynomial

/-- Modified Shamir polynomial `p(x) = s * X ^ (n - 2) + r(x)` where `n = |F|` and
`r(x) = ∑ i : Fin (n - 2), c i * X ^ i`. -/
@[expose] noncomputable def shamirPoly (F : Type*) [Field F] [Fintype F]
    (s : F) (c : Fin (Fintype.card F - 2) → F) : Polynomial F :=
  C s * X ^ (Fintype.card F - 2) +
    ∑ i : Fin (Fintype.card F - 2), C (c i) * X ^ (i : ℕ)

private lemma coeffPoly_degree_lt {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F - 2) → F) :
    (∑ i : Fin (Fintype.card F - 2), C (c i) * X ^ (i : ℕ)).degree <
      ((Fintype.card F - 2 : ℕ) : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  refine (degree_mul_le _ _).trans_lt ?_
  have hC : (C (c i) : Polynomial F).degree ≤ 0 := degree_C_le
  have hX : (X ^ (i : ℕ) : Polynomial F).degree ≤ ((i : ℕ) : WithBot ℕ) := degree_X_pow_le _
  have hle : (C (c i) : Polynomial F).degree + (X ^ (i : ℕ) : Polynomial F).degree ≤
      ((i : ℕ) : WithBot ℕ) := by simpa using add_le_add hC hX
  exact hle.trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

private lemma coeffPoly_coeff_top {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F - 2) → F) :
    (∑ i : Fin (Fintype.card F - 2), C (c i) * X ^ (i : ℕ)).coeff (Fintype.card F - 2) = 0 :=
  coeff_eq_zero_of_degree_lt (coeffPoly_degree_lt c)

/-- Reconstruction for `claim_5_1`: any `n - 1` evaluations of `shamirPoly F s c`
uniquely determine the secret `s`. -/
theorem shamir_reconstruct {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ Fintype.card F) {s₁ s₂ : F}
    {c₁ c₂ : Fin (Fintype.card F - 2) → F}
    {B : Finset F} (hB : Fintype.card F - 1 ≤ B.card)
    (heq : ∀ x ∈ B, (shamirPoly F s₁ c₁).eval x = (shamirPoly F s₂ c₂).eval x) :
    s₁ = s₂ := by
  classical
  let p := shamirPoly F s₁ c₁ - shamirPoly F s₂ c₂
  have hp_deg : p.degree ≤ ((Fintype.card F - 2 : ℕ) : WithBot ℕ) := by
    have h1 : (C (s₁ - s₂) * X ^ (Fintype.card F - 2) : Polynomial F).degree ≤
        ((Fintype.card F - 2 : ℕ) : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ?_
      have hC : (C (s₁ - s₂) : Polynomial F).degree ≤ 0 := degree_C_le
      have hX : (X ^ (Fintype.card F - 2) : Polynomial F).degree ≤
          ((Fintype.card F - 2 : ℕ) : WithBot ℕ) := degree_X_pow_le _
      simpa using add_le_add hC hX
    let r₁ := ∑ i : Fin (Fintype.card F - 2), C (c₁ i) * X ^ (i : ℕ)
    let r₂ := ∑ i : Fin (Fintype.card F - 2), C (c₂ i) * X ^ (i : ℕ)
    have hsub : (r₁ - r₂).degree < ((Fintype.card F - 2 : ℕ) : WithBot ℕ) :=
      (degree_sub_le _ _).trans_lt (max_lt (coeffPoly_degree_lt c₁) (coeffPoly_degree_lt c₂))
    have hp_eq : p = C (s₁ - s₂) * X ^ (Fintype.card F - 2) + (r₁ - r₂) := by
      simp only [p, shamirPoly, r₁, r₂, map_sub]
      ring
    rw [hp_eq]
    exact (degree_add_le _ _).trans (max_le h1 hsub.le)
  have hp_zero : p = 0 := by
    by_contra hp0
    have hcard : B.card ≤ p.natDegree := by
      have hsub : B ⊆ p.roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, eval_sub, sub_eq_zero]
        exact heq x hx
      calc
        B.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := card_roots' p
    have hnat : p.natDegree ≤ Fintype.card F - 2 := natDegree_le_of_degree_le hp_deg
    omega
  have hc := congrArg (fun q : Polynomial F ↦ q.coeff (Fintype.card F - 2)) hp_zero
  simp only [p, shamirPoly, coeff_sub, coeff_add, coeff_C_mul_X_pow, ↓reduceIte,
    coeffPoly_coeff_top, add_zero, coeff_zero, sub_eq_zero] at hc
  exact hc

/-- Secrecy for `claim_5_1`: for any `S : Finset F` with `|S| ≤ n - 2` and any view `y : S → F`,
the number of coefficient vectors `c : Fin (n - 2) → F` consistent with `(shamirPoly F s c)|_S = y`
equals `|F| ^ (n - 2 - |S|)` and is independent of `s`. -/
theorem shamir_secrecy {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S : Finset F} (hS : S.card ≤ Fintype.card F - 2) (s : F) (y : S → F) :
    (Finset.univ.filter fun c : Fin (Fintype.card F - 2) → F ↦
      ∀ x : S, (shamirPoly F s c).eval x.1 = y x).card =
        Fintype.card F ^ (Fintype.card F - 2 - S.card) := by
  obtain ⟨T, hST, hTcard⟩ : ∃ T : Finset F, S ⊆ T ∧ T.card = Fintype.card F - 2 := by
    have hcompl : Fintype.card F - 2 - S.card ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      omega
    obtain ⟨U, hU, hUcard⟩ := Finset.exists_subset_card_eq hcompl
    refine ⟨S ∪ U, Finset.subset_union_left, ?_⟩
    have hdisj : Disjoint S U := by
      rw [Finset.disjoint_left]
      intro x hxS hxU
      exact (Finset.mem_sdiff.mp (hU hxU)).2 hxS
    rw [Finset.card_union_of_disjoint hdisj, hUcard]
    omega
  let polyOf : (Fin (Fintype.card F - 2) → F) → Polynomial F :=
    fun c ↦ ∑ i : Fin (Fintype.card F - 2), C (c i) * X ^ (i : ℕ)
  let evalT : (Fin (Fintype.card F - 2) → F) → (T → F) :=
    fun c x ↦ (polyOf c).eval x.1
  have hinjT : Function.Injective evalT := by
    intro c₁ c₂ hc
    have hdiff : ∀ x : T, (polyOf (c₁ - c₂)).eval x.1 = 0 := by
      intro x
      have hsub : polyOf (c₁ - c₂) = polyOf c₁ - polyOf c₂ := by
        simp only [polyOf, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, eval_sub, sub_eq_zero]
      exact congrFun hc x
    have hpoly0 : polyOf (c₁ - c₂) = 0 := by
      by_contra hr0
      have hsub : T ⊆ (polyOf (c₁ - c₂)).roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, mem_roots hr0, IsRoot.def]
        exact hdiff ⟨x, hx⟩
      have hcard : T.card ≤ (polyOf (c₁ - c₂)).natDegree :=
        (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
      have hdeg : ((polyOf (c₁ - c₂)).natDegree : WithBot ℕ) <
          ((Fintype.card F - 2 : ℕ) : WithBot ℕ) := by
        rw [← degree_eq_natDegree hr0]
        exact coeffPoly_degree_lt (c₁ - c₂)
      have hdeg' : (polyOf (c₁ - c₂)).natDegree < Fintype.card F - 2 := WithBot.coe_lt_coe.mp hdeg
      omega
    ext i
    have hi := congrArg (fun q : Polynomial F ↦ q.coeff (i : ℕ)) hpoly0
    have hcoeff_sum : (polyOf (c₁ - c₂)).coeff (i : ℕ) =
        ∑ j : Fin (Fintype.card F - 2), (C ((c₁ - c₂) j) * X ^ (j : ℕ)).coeff (i : ℕ) :=
      map_sum (lcoeff F (i : ℕ)) _ Finset.univ
    rw [hcoeff_sum, coeff_zero] at hi
    simp only [coeff_C_mul_X_pow] at hi
    have hite : ∑ j : Fin (Fintype.card F - 2),
        (if (i : ℕ) = (j : ℕ) then (c₁ - c₂) j else 0) = (c₁ - c₂) i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hji (Fin.ext h.symm)))]
      · intro h
        exact False.elim (h (Finset.mem_univ i))
    rw [hite, Pi.sub_apply, sub_eq_zero] at hi
    exact hi
  have hbijT : Function.Bijective evalT :=
    (Fintype.bijective_iff_injective_and_card evalT).mpr ⟨hinjT, by simp [hTcard]⟩
  let eT := Equiv.ofBijective evalT hbijT
  let y' : S → F := fun x ↦ y x - s * x.1 ^ (Fintype.card F - 2)
  have hcard1 :
      (Finset.univ.filter fun c : Fin (Fintype.card F - 2) → F ↦
        ∀ x : S, (shamirPoly F s c).eval x.1 = y x).card =
      (Finset.univ.filter fun g : T → F ↦ ∀ x : S, g ⟨x.1, hST x.2⟩ = y' x).card := by
    refine Finset.card_bij (fun c _ ↦ eT c) (fun c hc ↦ ?_)
      (fun c₁ _ c₂ _ h ↦ eT.injective h) (fun g hg ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      intro x
      have hx := hc x
      simp only [shamirPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
      change evalT c ⟨x.1, hST x.2⟩ = y x - s * x.1 ^ (Fintype.card F - 2)
      simp only [evalT, polyOf]
      exact eq_sub_of_add_eq' hx
    · refine ⟨eT.symm g, ?_, eT.apply_symm_apply g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      intro x
      have hgx := hg x
      have happly : evalT (eT.symm g) ⟨x.1, hST x.2⟩ = g ⟨x.1, hST x.2⟩ :=
        congrFun (eT.apply_symm_apply g) ⟨x.1, hST x.2⟩
      simp only [shamirPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      change s * x.1 ^ (Fintype.card F - 2) + evalT (eT.symm g) ⟨x.1, hST x.2⟩ = y x
      rw [happly, hgx]
      simp [y']
  rw [hcard1]
  have hcard2 :
      (Finset.univ.filter fun g : T → F ↦ ∀ x : S, g ⟨x.1, hST x.2⟩ = y' x).card =
        Fintype.card ((T \ S : Finset F) → F) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun g _ x ↦ g ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun g₁ hg₁ g₂ hg₂ h ↦ ?_) (fun f _ ↦ ?_)
    · ext x
      by_cases hxS : x.1 ∈ S
      · have h1 := (Finset.mem_filter.mp hg₁).2 ⟨x.1, hxS⟩
        have h2 := (Finset.mem_filter.mp hg₂).2 ⟨x.1, hxS⟩
        exact h1.trans h2.symm
      · exact congrFun h ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxS⟩⟩
    · refine ⟨fun x ↦ if hx : x.1 ∈ S then y' ⟨x.1, hx⟩
          else f ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro x
        simp [x.2]
      · ext x
        have hxS : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
        simp [hxS]
  rw [hcard2, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hST, hTcard]

/-- **Claim 5.1** (Bogdanov–Guo–Komargodski 2020): For every finite field `F` of size `n ≥ 2`,
the modified Shamir scheme `shamirPoly F s c` gives an `(n - 1)`-out-of-`n` secret sharing
scheme for `F`-valued secrets with `F`-valued shares. -/
theorem claim_5_1 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hn : 2 ≤ Fintype.card F) :
    (∀ {s₁ s₂ : F} {c₁ c₂ : Fin (Fintype.card F - 2) → F}
      {B : Finset F}, Fintype.card F - 1 ≤ B.card →
      (∀ x ∈ B, (shamirPoly F s₁ c₁).eval x = (shamirPoly F s₂ c₂).eval x) → s₁ = s₂) ∧
    (∀ {S : Finset F}, S.card ≤ Fintype.card F - 2 → ∀ (s : F) (y : S → F),
      (Finset.univ.filter fun c : Fin (Fintype.card F - 2) → F ↦
        ∀ x : S, (shamirPoly F s c).eval x.1 = y x).card =
          Fintype.card F ^ (Fintype.card F - 2 - S.card)) :=
  ⟨fun hB heq ↦ shamir_reconstruct hn hB heq,
   fun hS s y ↦ shamir_secrecy hS s y⟩

end Claim51

section Claim61

/-- **Claim 6.1** (first step): For any distribution `p` on `Finset (Fin n)`,
`Pr[|A ∆ B| = s] ≤ C(n, s) * Pr[A = B]`. -/
theorem sdiff_prob_le {n : ℕ} (p : Finset (Fin n) → ℝ) (hp0 : ∀ A, 0 ≤ p A) (s : ℕ) :
    ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun B ↦ (symmDiff A B).card = s), p A * p B ≤
      (n.choose s : ℝ) * ∑ A : Finset (Fin n), p A ^ 2 := by
  let Ss : Finset (Finset (Fin n)) := Finset.univ.filter (fun S ↦ S.card = s)
  have hrew :
      (∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun B ↦ (symmDiff A B).card = s), p A * p B) =
        ∑ x ∈ (Finset.univ : Finset (Finset (Fin n))) ×ˢ Ss,
          p x.1 * p (symmDiff x.1 x.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    refine Finset.sum_bij (fun B _ ↦ symmDiff A B) (fun B hB ↦ ?_) (fun B₁ _ B₂ _ h ↦ ?_)
      (fun S hS ↦ ?_) (fun B _ ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2⟩
    · have h' := congrArg (symmDiff A) h
      simpa [symmDiff_symmDiff_cancel_left] using h'
    · refine ⟨symmDiff A S, ?_, symmDiff_symmDiff_cancel_left A S⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [symmDiff_symmDiff_cancel_left] using (Finset.mem_filter.mp hS).2⟩
    · simp [symmDiff_symmDiff_cancel_left]
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    ((Finset.univ : Finset (Finset (Fin n))) ×ˢ Ss)
    (fun x ↦ p x.1) (fun x ↦ p (symmDiff x.1 x.2))
  have h1 :
      (∑ x ∈ (Finset.univ : Finset (Finset (Fin n))) ×ˢ Ss, p x.1 ^ 2) =
        (n.choose s : ℝ) * ∑ A : Finset (Fin n), p A ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm]
    simp only [Finset.sum_const, Ss]
    have hcard : (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = s)).card = n.choose s := by
      rw [← show Finset.powersetCard s (Finset.univ : Finset (Fin n)) =
            Finset.univ.filter (fun S ↦ S.card = s) by ext S; simp [Finset.mem_powersetCard],
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard, nsmul_eq_mul]
  have h2 :
      (∑ x ∈ (Finset.univ : Finset (Finset (Fin n))) ×ˢ Ss, p (symmDiff x.1 x.2) ^ 2) =
        (n.choose s : ℝ) * ∑ A : Finset (Fin n), p A ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm]
    have hinner : ∀ S ∈ Ss,
        ∑ A : Finset (Fin n), p (symmDiff A S) ^ 2 = ∑ A : Finset (Fin n), p A ^ 2 := by
      intro S _
      refine Finset.sum_bij (fun A _ ↦ symmDiff A S) (fun _ _ ↦ Finset.mem_univ _)
        (fun A₁ _ A₂ _ h ↦ by
          have h' := congrArg (fun X ↦ symmDiff X S) h
          simpa [symmDiff_symmDiff_cancel_right] using h')
        (fun B _ ↦ ⟨symmDiff B S, Finset.mem_univ _, by simp [symmDiff_symmDiff_cancel_right]⟩)
        (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const]
    have hcard : Ss.card = n.choose s := by
      rw [← show Finset.powersetCard s (Finset.univ : Finset (Fin n)) = Ss by
            ext S; simp [Ss, Finset.mem_powersetCard],
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard, nsmul_eq_mul]
  rw [h1, h2, ← sq] at hcs
  have hrhs_nn : 0 ≤ (n.choose s : ℝ) * ∑ A : Finset (Fin n), p A ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun A _ ↦ sq_nonneg (p A))
  have hlhs_nn : 0 ≤ ∑ x ∈ (Finset.univ : Finset (Finset (Fin n))) ×ˢ Ss,
      p x.1 * p (symmDiff x.1 x.2) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp0 _) (hp0 _)
  exact abs_le_of_sq_le_sq' hcs hrhs_nn |>.2

private lemma choose_div_pow_le {n s : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    (n.choose s : ℝ) / (c * n) ^ s ≤ (1 / c) ^ s / (s.factorial : ℝ) := by
  have hmul : (n.choose s : ℕ) * s.factorial ≤ n ^ s := by
    calc
      (n.choose s : ℕ) * s.factorial = s.factorial * n.choose s := Nat.mul_comm _ _
      _ = Nat.descFactorial n s := (Nat.descFactorial_eq_factorial_mul_choose n s).symm
      _ ≤ n ^ s := Nat.descFactorial_le_pow n s
  have hmul_r : (n.choose s : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast hmul
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
  rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ (by positivity) hs_pos]
  calc
    (n.choose s : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := hmul_r
    _ = (1 : ℝ) * (n : ℝ) ^ s := (one_mul _).symm
    _ ≤ (c ^ s)⁻¹ * (c ^ s * (n : ℝ) ^ s) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero s hc.ne'), one_mul]
    _ = 1 / c ^ s * (c ^ s * (n : ℝ) ^ s) := by rw [one_div]

private lemma odd_taylor_sum_lt_sinh {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∑ s ∈ (Finset.range (m + 1)).filter Odd, x ^ s / (s.factorial : ℝ) <
      (Real.exp x - Real.exp (-x)) / 2 := by
  have h_even_odd : ∀ k : ℕ,
      ∑ j ∈ Finset.range (2 * k), x ^ j / (j.factorial : ℝ) =
        ∑ j ∈ (Finset.range (2 * k)).filter Even, x ^ j / (j.factorial : ℝ) +
          ∑ j ∈ (Finset.range (2 * k)).filter Odd, x ^ j / (j.factorial : ℝ) := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k)) Even]
    congr 2
    ext j
    simp [Nat.not_even_iff_odd]
  have h_neg : ∀ k : ℕ,
      ∑ j ∈ Finset.range (2 * k), (-x) ^ j / (j.factorial : ℝ) =
        ∑ j ∈ (Finset.range (2 * k)).filter Even, x ^ j / (j.factorial : ℝ) -
          ∑ j ∈ (Finset.range (2 * k)).filter Odd, x ^ j / (j.factorial : ℝ) := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k)) Even]
    have h1 :
        ∑ j ∈ (Finset.range (2 * k)).filter Even, (-x) ^ j / (j.factorial : ℝ) =
          ∑ j ∈ (Finset.range (2 * k)).filter Even, x ^ j / (j.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2.neg_pow]
    have h2 :
        ∑ j ∈ (Finset.range (2 * k)).filter (fun j ↦ ¬Even j), (-x) ^ j / (j.factorial : ℝ) =
          -∑ j ∈ (Finset.range (2 * k)).filter Odd, x ^ j / (j.factorial : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      have hfil : (Finset.range (2 * k)).filter (fun j ↦ ¬Even j) =
          (Finset.range (2 * k)).filter Odd := by
        ext j; simp [Nat.not_even_iff_odd]
      rw [hfil]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2.neg_pow, neg_div]
    rw [h1, h2, sub_eq_add_neg]
  have hsum : ∀ k : ℕ,
      ∑ j ∈ (Finset.range (2 * k)).filter Odd, x ^ j / (j.factorial : ℝ) =
        (∑ j ∈ Finset.range (2 * k), x ^ j / (j.factorial : ℝ) -
          ∑ j ∈ Finset.range (2 * k), (-x) ^ j / (j.factorial : ℝ)) / 2 := by
    intro k
    rw [h_even_odd k, h_neg k]
    ring
  have htend_exp : ∀ y : ℝ,
      Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.range (2 * k), y ^ j / (j.factorial : ℝ))
        Filter.atTop (nhds (Real.exp y)) := by
    intro y
    have hhas : HasSum (fun j : ℕ ↦ y ^ j / (j.factorial : ℝ)) (Real.exp y) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [NormedSpace.expSeries, smul_eq_mul, div_eq_inv_mul] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
    exact hhas.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) Filter.tendsto_id)
  have htend :
      Filter.Tendsto
        (fun k ↦ ∑ s ∈ (Finset.range (2 * k)).filter Odd, x ^ s / (s.factorial : ℝ))
        Filter.atTop (nhds ((Real.exp x - Real.exp (-x)) / 2)) := by
    simp_rw [hsum]
    exact ((htend_exp x).sub (htend_exp (-x))).div_const 2
  have hk_strict : ∀ k : ℕ, m + 1 ≤ 2 * k →
      ∑ s ∈ (Finset.range (m + 1)).filter Odd, x ^ s / (s.factorial : ℝ) <
        ∑ s ∈ (Finset.range (2 * (k + 1))).filter Odd, x ^ s / (s.factorial : ℝ) := by
    intro k hk
    have hsub : (Finset.range (m + 1)).filter Odd ⊆ (Finset.range (2 * (k + 1))).filter Odd :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    refine Finset.sum_lt_sum_of_subset hsub
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, rfl⟩⟩) ?_ ?_ ?_
    · intro hmem
      have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      omega
    · positivity
    · intro s _ _; positivity
  have hmono : Monotone fun k ↦
      ∑ s ∈ (Finset.range (2 * k)).filter Odd, x ^ s / (s.factorial : ℝ) := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.range_mono (by omega))) (fun _ _ _ ↦ by positivity)
  have hle_lim :
      ∑ s ∈ (Finset.range (2 * (m + 2))).filter Odd, x ^ s / (s.factorial : ℝ) ≤
        (Real.exp x - Real.exp (-x)) / 2 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨m + 2, fun j hj ↦ hmono hj⟩)
  exact lt_of_lt_of_le (hk_strict (m + 1) (by omega)) hle_lim

/-- **Claim 6.1** (Bogdanov–Guo–Komargodski 2020): If `A, B ⊆ Fin n` (`n ≥ 1`) are i.i.d. with
distribution `p` and `c > 0` satisfies `(exp(1/c) - exp(-1/c)) / 2 ≤ 1`, then
`E[(-1 / (c * n)) ^ |A ∆ B|] > 0`. -/
theorem claim_6_1 {n : ℕ} (hn : 1 ≤ n) (p : Finset (Fin n) → ℝ)
    (hp0 : ∀ A, 0 ≤ p A) (hp1 : ∑ A : Finset (Fin n), p A = 1)
    {c : ℝ} (hc : 0 < c) (hc_sinh : (Real.exp (1 / c) - Real.exp (-1 / c)) / 2 ≤ 1) :
    0 < ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      p A * p B * (-1 / (c * n)) ^ (symmDiff A B).card := by
  have hsq_pos : 0 < ∑ A : Finset (Fin n), p A ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin n)))
      (fun _ ↦ (1 : ℝ)) p
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
    rw [hp1, one_pow] at hcs
    have hcard_pos : (0 : ℝ) < (Fintype.card (Finset (Fin n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  have hfib :
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          p A * p B * (-1 / (c * n)) ^ (symmDiff A B).card =
        ∑ s ∈ Finset.range (n + 1),
          (-1 / (c * n)) ^ s *
            ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun B ↦ (symmDiff A B).card = s), p A * p B := by
    have h1 : ∀ A : Finset (Fin n),
        ∑ B : Finset (Fin n), p A * p B * (-1 / (c * n)) ^ (symmDiff A B).card =
          ∑ s ∈ Finset.range (n + 1),
            (-1 / (c * n)) ^ s *
              ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                (fun B ↦ (symmDiff A B).card = s), p A * p B := by
      intro A
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
        (fun B _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          simpa using Finset.card_le_univ (symmDiff A B))))
        (fun B ↦ p A * p B * (-1 / (c * n)) ^ (symmDiff A B).card)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [(Finset.mem_filter.mp hB).2, mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [Finset.mul_sum]
  rw [hfib]
  have hsplit :
      ∑ s ∈ Finset.range (n + 1),
          (-1 / (c * n)) ^ s *
            ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun B ↦ (symmDiff A B).card = s), p A * p B =
        (∑ s ∈ (Finset.range (n + 1)).filter Even,
          (-1 / (c * n)) ^ s *
            ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun B ↦ (symmDiff A B).card = s), p A * p B) +
        (∑ s ∈ (Finset.range (n + 1)).filter Odd,
          (-1 / (c * n)) ^ s *
            ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun B ↦ (symmDiff A B).card = s), p A * p B) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
    congr 2
    ext s
    simp [Nat.not_even_iff_odd]
  rw [hsplit]
  have heven_ge :
      ∑ A : Finset (Fin n), p A ^ 2 ≤
        ∑ s ∈ (Finset.range (n + 1)).filter Even,
          (-1 / (c * n)) ^ s *
            ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun B ↦ (symmDiff A B).card = s), p A * p B := by
    have h0_mem : 0 ∈ (Finset.range (n + 1)).filter Even :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ⟨0, rfl⟩⟩
    have h0_val :
        ∑ A : Finset (Fin n), p A ^ 2 =
          (-1 / (c * n)) ^ 0 *
            ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun B ↦ (symmDiff A B).card = 0), p A * p B := by
      rw [pow_zero, one_mul]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hfil : (Finset.univ : Finset (Finset (Fin n))).filter (fun B ↦ (symmDiff A B).card = 0) =
          {A} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
          Finset.mem_singleton, ← Finset.bot_eq_empty, symmDiff_eq_bot]
        exact eq_comm
      rw [hfil, Finset.sum_singleton, sq]
    rw [h0_val]
    refine Finset.single_le_sum (f := fun s ↦ (-1 / (c * n)) ^ s *
        ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun B ↦ (symmDiff A B).card = s), p A * p B) (fun s hs ↦ ?_) h0_mem
    have hev : Even s := (Finset.mem_filter.mp hs).2
    have hneg_pow : 0 ≤ (-1 / (c * n)) ^ s := by
      rw [show (-1 / (c * n) : ℝ) = -(1 / (c * n)) by ring, hev.neg_pow]
      positivity
    refine mul_nonneg hneg_pow ?_
    exact Finset.sum_nonneg fun A _ ↦ Finset.sum_nonneg fun B _ ↦ mul_nonneg (hp0 A) (hp0 B)
  have hodd_ge :
      -(∑ s ∈ (Finset.range (n + 1)).filter Odd,
          (1 / c) ^ s / (s.factorial : ℝ)) * (∑ A : Finset (Fin n), p A ^ 2) ≤
        ∑ s ∈ (Finset.range (n + 1)).filter Odd,
          (-1 / (c * n)) ^ s *
            ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun B ↦ (symmDiff A B).card = s), p A * p B := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hodd : Odd s := (Finset.mem_filter.mp hs).2
    rw [show (-1 / (c * n) : ℝ) = -(1 / (c * n)) by ring, hodd.neg_pow, neg_mul, neg_le_neg_iff]
    have hprob := sdiff_prob_le p hp0 s
    have hdiv := choose_div_pow_le hn hc (s := s)
    calc
      (1 / (c * n)) ^ s *
          ∑ A : Finset (Fin n), ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun B ↦ (symmDiff A B).card = s), p A * p B
          ≤ (1 / (c * n)) ^ s * ((n.choose s : ℝ) * ∑ A : Finset (Fin n), p A ^ 2) :=
            mul_le_mul_of_nonneg_left hprob (by positivity)
      _ = ((n.choose s : ℝ) / (c * n) ^ s) * ∑ A : Finset (Fin n), p A ^ 2 := by
            rw [div_pow, one_pow]; ring
      _ ≤ ((1 / c) ^ s / (s.factorial : ℝ)) * ∑ A : Finset (Fin n), p A ^ 2 :=
            mul_le_mul_of_nonneg_right hdiv (le_of_lt hsq_pos)
  have htay := odd_taylor_sum_lt_sinh (one_div_pos.mpr hc) n
  rw [← neg_div] at htay
  have hlt1 : ∑ s ∈ (Finset.range (n + 1)).filter Odd, (1 / c) ^ s / (s.factorial : ℝ) < 1 :=
    lt_of_lt_of_le htay hc_sinh
  nlinarith

end Claim61

end Papers.toc_2020_v016a002

end
