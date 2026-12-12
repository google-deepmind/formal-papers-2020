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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Access Structures, Secret Sharing, and Lemma 2.4

Formalizes Section 2 of Bogdanov–Guo–Komargodski,
*Threshold Secret Sharing Requires a Linear-Size Alphabet*
(Theory of Computing 2020, `10.4086/toc.2020.v016a002`, CC-BY-3.0):
- `AccessStructure n` (Definition 2.1)
- `thresholdAccess` (`THR_n^t`) and `rampAccess` (`RAMP_{s,r}^n`)
- `SecretSharingScheme` (Definition 2.3): 1-bit secret sharing over `ZMod q`
- `lemma_2_4`: equivalence with a nonzero real function `f : (Fin n → ZMod q) → ℝ`
  satisfying quadratic reconstruction and Fourier/junta secrecy.
-/

namespace Papers.toc_2020_v016a002

public section

open Finset

/-- **Definition 2.1.** An access structure over `n` parties is a pair `(S, R)` of
nonempty disjoint collections of subsets of `Fin n`, with `R` upward-closed and
`S` downward-closed. -/
structure AccessStructure (n : ℕ) where
  /-- Unqualified subsets `S`. -/
  S : Finset (Finset (Fin n))
  /-- Qualified subsets `R`. -/
  R : Finset (Finset (Fin n))
  /-- `S` is nonempty (equivalently `∅ ∈ S`). -/
  S_nonempty : S.Nonempty
  /-- `R` is nonempty (equivalently `univ ∈ R`). -/
  R_nonempty : R.Nonempty
  /-- `S` and `R` are disjoint. -/
  disjoint : Disjoint S R
  /-- `R` is upward-closed. -/
  R_upward : ∀ B ∈ R, ∀ C : Finset (Fin n), B ⊆ C → C ∈ R
  /-- `S` is downward-closed. -/
  S_downward : ∀ B ∈ S, ∀ C : Finset (Fin n), C ⊆ B → C ∈ S

/-- An access structure is total if `S` and `R` partition all subsets of `Fin n`. -/
def AccessStructure.IsTotal {n : ℕ} (A : AccessStructure n) : Prop :=
  ∀ X : Finset (Fin n), X ∈ A.S ∨ X ∈ A.R

/-- **Ramp access structure `RAMP_{s,r}^n`:** sets of size `≤ s` are unqualified and
sets of size `≥ r` are qualified. -/
@[expose] def rampAccess (s r n : ℕ) (hsr : s < r) (hrn : r ≤ n) : AccessStructure n where
  S := Finset.univ.filter fun X : Finset (Fin n) ↦ #X ≤ s
  R := Finset.univ.filter fun X : Finset (Fin n) ↦ r ≤ #X
  S_nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  R_nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, by simpa using hrn⟩⟩
  disjoint := Finset.disjoint_left.mpr fun X hS hR ↦ by
    have h1 : #X ≤ s := (mem_filter.mp hS).right
    have h2 : r ≤ #X := (mem_filter.mp hR).right
    omega
  R_upward B hB C hBC := mem_filter.mpr ⟨mem_univ _,
    (mem_filter.mp hB).right.trans (Finset.card_le_card hBC)⟩
  S_downward B hB C hCB := mem_filter.mpr ⟨mem_univ _,
    (Finset.card_le_card hCB).trans (mem_filter.mp hB).right⟩

/-- **Threshold access structure `THR_n^t`:** sets of size `≤ t - 1` are unqualified
and sets of size `≥ t` are qualified (`1 ≤ t ≤ n`). -/
@[expose] def thresholdAccess (t n : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) : AccessStructure n :=
  rampAccess (t - 1) t n (by omega) htn

/-- Marginal probability mass of `p` on subset `T ⊆ Fin n` at restriction `z`. -/
@[expose] noncomputable def marginal {n q : ℕ} [NeZero q] (p : (Fin n → ZMod q) → ℝ)
    (T : Finset (Fin n)) (z : Fin n → ZMod q) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ ∀ i ∈ T, x i = z i), p x

/-- **Definition 2.3.** A 1-bit secret sharing scheme for `A` over alphabet `ZMod q`
is a pair `(p₀, p₁)` of probability distributions over `Fin n → ZMod q` with disjoint
marginals on every `R ∈ A.R` and identical marginals on every `S ∈ A.S`. -/
structure SecretSharingScheme {n : ℕ} (A : AccessStructure n) (q : ℕ) [NeZero q] where
  /-- Share distribution for secret `0`. -/
  p₀ : (Fin n → ZMod q) → ℝ
  /-- Share distribution for secret `1`. -/
  p₁ : (Fin n → ZMod q) → ℝ
  /-- `p₀` is nonnegative. -/
  p₀_nonneg : ∀ x, 0 ≤ p₀ x
  /-- `p₁` is nonnegative. -/
  p₁_nonneg : ∀ x, 0 ≤ p₁ x
  /-- `p₀` sums to `1`. -/
  p₀_sum : ∑ x, p₀ x = 1
  /-- `p₁` sums to `1`. -/
  p₁_sum : ∑ x, p₁ x = 1
  /-- Reconstruction: for every `R ∈ A.R`, `p₀` and `p₁` have disjoint marginals on `R`. -/
  reconstruction : ∀ R ∈ A.R, ∀ z : Fin n → ZMod q,
    marginal p₀ R z = 0 ∨ marginal p₁ R z = 0
  /-- Secrecy: for every `S ∈ A.S`, `p₀` and `p₁` have identical marginals on `S`. -/
  secrecy : ∀ S ∈ A.S, ∀ z : Fin n → ZMod q,
    marginal p₀ S z = marginal p₁ S z

/-- Support `[x] = {i | x i ≠ 0}`. -/
@[expose] def suppSet {n q : ℕ} (x : Fin n → ZMod q) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

/-- Complement of support `[x]^c = {i | x i = 0}`. -/
@[expose] def zeroSet {n q : ℕ} (x : Fin n → ZMod q) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = 0

/-- A function `φ : (Fin n → ZMod q) → ℂ` is an `S`-junta if it depends only on
coordinates in `S`. -/
@[expose] def IsJunta {n q : ℕ} (S : Finset (Fin n)) (φ : (Fin n → ZMod q) → ℂ) : Prop :=
  ∀ x y : Fin n → ZMod q, (∀ i ∈ S, x i = y i) → φ x = φ y

private lemma junta_expectation_eq {n q : ℕ} [NeZero q]
    (p₀ p₁ : (Fin n → ZMod q) → ℝ) (S : Finset (Fin n))
    (hmarg : ∀ z, marginal p₀ S z = marginal p₁ S z)
    (φ : (Fin n → ZMod q) → ℂ) (hφ : IsJunta S φ) :
    ∑ x : Fin n → ZMod q, ((p₀ x - p₁ x : ℝ) : ℂ) * φ x = 0 := by
  let rest (x : Fin n → ZMod q) : Fin n → ZMod q := fun i ↦ if i ∈ S then x i else 0
  have hfiber : ∀ p : (Fin n → ZMod q) → ℝ,
      ∑ x : Fin n → ZMod q, (p x : ℂ) * φ x =
      ∑ z ∈ Finset.univ.image rest,
        (∑ x ∈ Finset.univ.filter (fun x ↦ rest x = z), (p x : ℂ)) * φ z := by
    intro p
    calc
      ∑ x : Fin n → ZMod q, (p x : ℂ) * φ x
          = ∑ z ∈ Finset.univ.image rest,
              ∑ x ∈ Finset.univ.filter (fun x ↦ rest x = z), (p x : ℂ) * φ x := by
            rw [Finset.sum_fiberwise_of_maps_to
              (fun x _ ↦ mem_image_of_mem rest (mem_univ x))]
      _ = ∑ z ∈ Finset.univ.image rest,
            (∑ x ∈ Finset.univ.filter (fun x ↦ rest x = z), (p x : ℂ)) * φ z := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxz : rest x = z := (mem_filter.mp hx).right
          have hagree : ∀ i ∈ S, x i = z i := fun i hi ↦ by
            have := congrFun hxz i
            simpa [rest, hi] using this
          rw [hφ x z hagree]
  have h01 : ∀ p : (Fin n → ZMod q) → ℝ,
      ∑ x : Fin n → ZMod q, (p x : ℂ) * φ x =
      ∑ z ∈ Finset.univ.image rest, ((marginal p S z : ℝ) : ℂ) * φ z := by
    intro p
    rw [hfiber p]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨w, _, rfl⟩ := mem_image.mp hz
    have hfilt : Finset.univ.filter (fun x ↦ rest x = rest w) =
        Finset.univ.filter (fun x ↦ ∀ i ∈ S, x i = rest w i) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, funext_iff, rest]
      constructor
      · intro h i hi
        have hi_eq := h i
        simpa [hi] using hi_eq
      · intro h i
        split_ifs with hi
        · have hi_eq := h i hi
          simpa [hi] using hi_eq
        · rfl
    rw [hfilt]
    simp only [marginal, Complex.ofReal_sum]
  have hsum_eq : ∑ x : Fin n → ZMod q, (p₀ x : ℂ) * φ x =
      ∑ x : Fin n → ZMod q, (p₁ x : ℂ) * φ x := by
    rw [h01 p₀, h01 p₁]
    refine Finset.sum_congr rfl fun z _ ↦ by rw [hmarg z]
  calc
    ∑ x : Fin n → ZMod q, ((p₀ x - p₁ x : ℝ) : ℂ) * φ x
        = ∑ x : Fin n → ZMod q, ((p₀ x : ℂ) * φ x - (p₁ x : ℂ) * φ x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          push_cast
          ring
    _ = ∑ x : Fin n → ZMod q, (p₀ x : ℂ) * φ x -
          ∑ x : Fin n → ZMod q, (p₁ x : ℂ) * φ x := Finset.sum_sub_distrib _ _
    _ = 0 := sub_eq_zero.mpr hsum_eq

/-- Forward direction of **Lemma 2.4**: any secret sharing scheme `(p₀, p₁)` yields
`f x = p₀ x - p₁ x` satisfying reconstruction and junta secrecy. -/
theorem lemma_2_4_forward {n q : ℕ} [NeZero q] {A : AccessStructure n}
    (scheme : SecretSharingScheme A q) :
    ∃ f : (Fin n → ZMod q) → ℝ, (∃ x, f x ≠ 0) ∧
      (∀ x y : Fin n → ZMod q, zeroSet (x - y) ∈ A.R → 0 ≤ f x * f y) ∧
      (∀ S ∈ A.S, ∀ φ : (Fin n → ZMod q) → ℂ, IsJunta S φ →
        ∑ x : Fin n → ZMod q, (f x : ℂ) * φ x = 0) := by
  refine ⟨fun x ↦ scheme.p₀ x - scheme.p₁ x, ?_, ?_, ?_⟩
  · by_contra hzero
    push Not at hzero
    have heq : scheme.p₀ = scheme.p₁ := funext fun x ↦ sub_eq_zero.mp (hzero x)
    obtain ⟨R, hR⟩ := A.R_nonempty
    have hpos : ∃ x, 0 < scheme.p₀ x := by
      by_contra hnp
      push Not at hnp
      have h0 : ∑ x, scheme.p₀ x ≤ 0 := Finset.sum_nonpos fun x _ ↦ hnp x
      linarith [scheme.p₀_sum]
    obtain ⟨x, hx⟩ := hpos
    have hmx : 0 < marginal scheme.p₀ R x := by
      refine lt_of_lt_of_le hx (Finset.single_le_sum (fun y _ ↦ scheme.p₀_nonneg y) ?_)
      simp
    rcases scheme.reconstruction R hR x with h0 | h1
    · linarith
    · rw [← heq] at h1
      linarith
  · intro x y hxy
    have hx_mem : x ∈ Finset.univ.filter (fun w ↦ ∀ i ∈ zeroSet (x - y), w i = x i) := by
      simp
    have hy_mem : y ∈ Finset.univ.filter (fun w ↦ ∀ i ∈ zeroSet (x - y), w i = x i) := by
      simp only [mem_filter, mem_univ, true_and, zeroSet, Pi.sub_apply, sub_eq_zero]
      intro i hi
      exact hi.symm
    have hx0 : scheme.p₀ x ≤ marginal scheme.p₀ (zeroSet (x - y)) x :=
      Finset.single_le_sum (fun w _ ↦ scheme.p₀_nonneg w) hx_mem
    have hy0 : scheme.p₀ y ≤ marginal scheme.p₀ (zeroSet (x - y)) x :=
      Finset.single_le_sum (fun w _ ↦ scheme.p₀_nonneg w) hy_mem
    have hx1 : scheme.p₁ x ≤ marginal scheme.p₁ (zeroSet (x - y)) x :=
      Finset.single_le_sum (fun w _ ↦ scheme.p₁_nonneg w) hx_mem
    have hy1 : scheme.p₁ y ≤ marginal scheme.p₁ (zeroSet (x - y)) x :=
      Finset.single_le_sum (fun w _ ↦ scheme.p₁_nonneg w) hy_mem
    rcases scheme.reconstruction (zeroSet (x - y)) hxy x with h0 | h1
    · have hpx : scheme.p₀ x = 0 := le_antisymm (h0 ▸ hx0) (scheme.p₀_nonneg x)
      have hpy : scheme.p₀ y = 0 := le_antisymm (h0 ▸ hy0) (scheme.p₀_nonneg y)
      dsimp only
      rw [hpx, hpy]
      nlinarith [scheme.p₁_nonneg x, scheme.p₁_nonneg y]
    · have hpx : scheme.p₁ x = 0 := le_antisymm (h1 ▸ hx1) (scheme.p₁_nonneg x)
      have hpy : scheme.p₁ y = 0 := le_antisymm (h1 ▸ hy1) (scheme.p₁_nonneg y)
      dsimp only
      rw [hpx, hpy]
      nlinarith [scheme.p₀_nonneg x, scheme.p₀_nonneg y]
  · intro S hS φ hφ
    exact junta_expectation_eq scheme.p₀ scheme.p₁ S (scheme.secrecy S hS) φ hφ

/-- Converse direction of **Lemma 2.4**: any nonzero `f : (Fin n → ZMod q) → ℝ` satisfying
quadratic reconstruction and junta secrecy yields a `SecretSharingScheme A q` by normalizing
`max (f x) 0` and `max (-f x) 0`. -/
theorem lemma_2_4_converse {n q : ℕ} [NeZero q] {A : AccessStructure n}
    (f : (Fin n → ZMod q) → ℝ) (hf_ne : ∃ x, f x ≠ 0)
    (hf_rec : ∀ x y : Fin n → ZMod q, zeroSet (x - y) ∈ A.R → 0 ≤ f x * f y)
    (hf_sec : ∀ S ∈ A.S, ∀ φ : (Fin n → ZMod q) → ℂ, IsJunta S φ →
      ∑ x : Fin n → ZMod q, (f x : ℂ) * φ x = 0) :
    Nonempty (SecretSharingScheme A q) := by
  classical
  let fpos (x : Fin n → ZMod q) : ℝ := max (f x) 0
  let fneg (x : Fin n → ZMod q) : ℝ := max (-f x) 0
  have hf_split : ∀ x, f x = fpos x - fneg x := fun x ↦ by
    dsimp [fpos, fneg]
    rcases le_total (f x) 0 with h | h <;> simp [h]
  obtain ⟨S₀, hS₀⟩ := A.S_nonempty
  have hEmptyS : (∅ : Finset (Fin n)) ∈ A.S := A.S_downward S₀ hS₀ ∅ (Finset.empty_subset _)
  have hsum_zero_C : ∑ x : Fin n → ZMod q, (f x : ℂ) * 1 = 0 :=
    hf_sec ∅ hEmptyS (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  have hsum_zero : ∑ x : Fin n → ZMod q, f x = 0 := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum] using hsum_zero_C
  have hpos_eq_neg : ∑ x : Fin n → ZMod q, fpos x = ∑ x : Fin n → ZMod q, fneg x := by
    have hdiff : ∑ x : Fin n → ZMod q, (fpos x - fneg x) = 0 := by
      simpa [← hf_split] using hsum_zero
    rw [Finset.sum_sub_distrib] at hdiff
    exact sub_eq_zero.mp hdiff
  let Z : ℝ := ∑ x : Fin n → ZMod q, fpos x
  have hZ_pos : 0 < Z := by
    obtain ⟨x₀, hx₀⟩ := hf_ne
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · have hx_pos : 0 < fneg x₀ := by simp [fneg, hlt]
      have hle : fneg x₀ ≤ ∑ x : Fin n → ZMod q, fneg x :=
        Finset.single_le_sum (fun x _ ↦ le_max_right (-f x) 0) (Finset.mem_univ x₀)
      linarith [hpos_eq_neg]
    · have hx_pos : 0 < fpos x₀ := by simp [fpos, hgt]
      exact lt_of_lt_of_le hx_pos
        (Finset.single_le_sum (fun x _ ↦ le_max_right (f x) 0) (Finset.mem_univ x₀))
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  refine ⟨{
    p₀ := fun x ↦ fpos x / Z
    p₁ := fun x ↦ fneg x / Z
    p₀_nonneg := fun x ↦ div_nonneg (le_max_right _ _) hZ_pos.le
    p₁_nonneg := fun x ↦ div_nonneg (le_max_right _ _) hZ_pos.le
    p₀_sum := by
      rw [← Finset.sum_div]
      exact div_self hZ_ne
    p₁_sum := by
      rw [← Finset.sum_div, ← hpos_eq_neg]
      exact div_self hZ_ne
    reconstruction := fun R hR z ↦ by
      by_contra hboth
      rw [not_or] at hboth
      obtain ⟨hm0, hm1⟩ := hboth
      have hex0 : ∃ x ∈ Finset.univ.filter (fun w ↦ ∀ i ∈ R, w i = z i), 0 < fpos x := by
        by_contra hnone
        push Not at hnone
        have hsum0 : marginal (fun x ↦ fpos x / Z) R z = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hle : fpos x ≤ 0 := hnone x hx
          have heq : fpos x = 0 := le_antisymm hle (le_max_right _ _)
          simp [heq]
        exact hm0 hsum0
      have hex1 : ∃ y ∈ Finset.univ.filter (fun w ↦ ∀ i ∈ R, w i = z i), 0 < fneg y := by
        by_contra hnone
        push Not at hnone
        have hsum0 : marginal (fun x ↦ fneg x / Z) R z = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hle : fneg y ≤ 0 := hnone y hy
          have heq : fneg y = 0 := le_antisymm hle (le_max_right _ _)
          simp [heq]
        exact hm1 hsum0
      obtain ⟨x, hxR, hxpos⟩ := hex0
      obtain ⟨y, hyR, hypos⟩ := hex1
      have hfx : 0 < f x := by
        by_contra hle
        push Not at hle
        simp [fpos, hle] at hxpos
      have hfy : f y < 0 := by
        by_contra hge
        push Not at hge
        have hneg : -f y ≤ 0 := by linarith
        simp [fneg, hneg] at hypos
      have hR_sub : R ⊆ zeroSet (x - y) := fun i hi ↦ by
        have hxi : x i = z i := (mem_filter.mp hxR).right i hi
        have hyi : y i = z i := (mem_filter.mp hyR).right i hi
        simp [zeroSet, hxi, hyi]
      have hrec := hf_rec x y (A.R_upward R hR (zeroSet (x - y)) hR_sub)
      nlinarith
    secrecy := fun S hS z ↦ by
      let φ : (Fin n → ZMod q) → ℂ := fun x ↦ if ∀ i ∈ S, x i = z i then 1 else 0
      have hφ : IsJunta S φ := fun x y hxy ↦ by
        have hiff : (∀ i ∈ S, x i = z i) ↔ (∀ i ∈ S, y i = z i) :=
          ⟨fun hx i hi ↦ (hxy i hi).symm.trans (hx i hi),
           fun hy i hi ↦ (hxy i hi).trans (hy i hi)⟩
        simp [φ, hiff]
      have hsec_C := hf_sec S hS φ hφ
      have hsec_R : ∑ x : Fin n → ZMod q,
          (if ∀ i ∈ S, x i = z i then f x else 0) = 0 := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_sum, Complex.ofReal_zero]
        simpa [φ, apply_ite Complex.ofReal] using hsec_C
      have hm_diff : marginal (fun x ↦ fpos x / Z) S z -
          marginal (fun x ↦ fneg x / Z) S z = 0 := by
        simp only [marginal, Finset.sum_filter, ← Finset.sum_sub_distrib]
        have hrewrite :
            ∑ x : Fin n → ZMod q,
              ((if ∀ i ∈ S, x i = z i then fpos x / Z else 0) -
                if ∀ i ∈ S, x i = z i then fneg x / Z else 0) =
            (∑ x : Fin n → ZMod q, if ∀ i ∈ S, x i = z i then f x else 0) / Z := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs with h
          · rw [hf_split x]; ring
          · simp
        rw [hrewrite, hsec_R, zero_div]
      exact sub_eq_zero.mp hm_diff
  }⟩

/-- **Lemma 2.4** (Bogdanov–Guo–Komargodski): Existence of a 1-bit secret sharing scheme for
`A` over `ZMod q` is equivalent to existence of a nonzero `f : (Fin n → ZMod q) → ℝ`
satisfying quadratic reconstruction and junta secrecy. -/
theorem lemma_2_4 {n q : ℕ} [NeZero q] {A : AccessStructure n} :
    Nonempty (SecretSharingScheme A q) ↔
      ∃ f : (Fin n → ZMod q) → ℝ, (∃ x, f x ≠ 0) ∧
        (∀ x y : Fin n → ZMod q, zeroSet (x - y) ∈ A.R → 0 ≤ f x * f y) ∧
        (∀ S ∈ A.S, ∀ φ : (Fin n → ZMod q) → ℂ, IsJunta S φ →
          ∑ x : Fin n → ZMod q, (f x : ℂ) * φ x = 0) :=
  ⟨fun ⟨s⟩ ↦ lemma_2_4_forward s,
   fun ⟨f, hne, hrec, hsec⟩ ↦ lemma_2_4_converse f hne hrec hsec⟩

end

end Papers.toc_2020_v016a002
