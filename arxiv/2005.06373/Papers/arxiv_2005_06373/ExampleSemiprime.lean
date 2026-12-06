module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Keller, Andrew Misseldine, Max
   Sullivan, "Counting Schur Rings over Cyclic Groups of Semi-prime Order", arXiv:2005.06373,
   https://arxiv.org/abs/2005.06373, DOI: https://doi.org/10.65908/gja.2026.8416.1028. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06373.Semiprime

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Explicit Enumeration of Schur Rings over Cyclic Groups of Orders 3, 7, and 21

This module formalizes Example 3.1 of Keller, Misseldine, and Sullivan,
*Counting Schur Rings over Cyclic Groups of Semi-prime Order* (`arXiv:2005.06373`), explicitly
constructing and verifying the complete, duplicate-free lists of Schur rings over:

1. $\mathcal{Z}_3$ ($\Omega(3) = 2$): $\mathcal{Z}_3^0$ and $\mathcal{Z}_3$.
2. $\mathcal{Z}_7$ ($\Omega(7) = 4$): $\mathcal{Z}_7^0$, $\mathcal{Z}_7^{\langle 2 \rangle}$,
   $\mathcal{Z}_7^\pm$, and $\mathcal{Z}_7$.
3. $\mathcal{Z}_{21}$ ($\Omega(21) = 27$): 8 left wedge products
   $\mathfrak{S}_3 \wedge \mathfrak{S}_7$, 8 right wedge products
   $\mathfrak{S}_7 \wedge \mathfrak{S}_3$, 8 direct products
   $\mathfrak{S}_3 \times \mathfrak{S}_7$ (with $\mathcal{Z}_3 \times \mathcal{Z}_7 =
   \mathcal{Z}_{21}$), and the 3 remaining rings $\mathcal{Z}_{21}^0$,
   $\mathcal{Z}_{21}^{\langle 5 \rangle}$, and $\mathcal{Z}_{21}^\pm$.

## Main declarations

* `z3SchurRings`, `z3SchurRings_def`, `schurRingCount_three`, `z3SchurRings_length`,
  `z3SchurRings_nodup`, `mem_z3SchurRings`.
* `z7AutTwo`, `z7AutTwo_apply`, `z7AutTwo_pow_three`, `z7AutTwoRing`, `z7AutTwoRing_def`,
  `z7SchurRings`, `z7SchurRings_def`, `schurRingCount_seven`, `z7SchurRings_length`,
  `z7SchurRings_nodup`, `mem_z7SchurRings`.
* `z21EquivProd`, `z21EquivProd_ofAdd`, `z21Wedge37`, `z21Wedge73`, `z21Prod37`,
  `z21Prod37_def`, `z21Prod37_discrete`, `z21AutFive`, `z21AutFive_apply`,
  `z21AutFive_pow_six`, `z21AutFiveRing`, `z21AutFiveRing_def`, `z21SchurRings`,
  `z21SchurRings_def`, `schurRingCount_21`, `z21SchurRings_length`, `z21SchurRings_nodup`,
  `mem_z21SchurRings`.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 3, Example 3.1 (lines 277–284): complete enumerations over $\mathcal{Z}_3$,
    $\mathcal{Z}_7$, and $\mathcal{Z}_{21}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

private local instance (n : ℕ) [n.AtLeastTwo] : Nontrivial (ZMod n) :=
  ZMod.nontrivial_iff.mpr (Nat.ne_of_gt Nat.AtLeastTwo.one_lt)

section GeneralHelpers

private abbrev Z3 := Multiplicative (ZMod 3)
private abbrev Z7 := Multiplicative (ZMod 7)
private abbrev Z21 := Multiplicative (ZMod 21)
private abbrev Z21Prod := Z3 × Z7

private def zmodUnitMulAutHom (n : ℕ) : (ZMod n)ˣ →* MulAut (Multiplicative (ZMod n)) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((u : ZMod n) * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x.toAdd)
      left_inv := fun x ↦ by
        change Multiplicative.ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) * x.toAdd)) = x
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]; rfl
      right_inv := fun x ↦ by
        change Multiplicative.ofAdd ((u : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x.toAdd)) = x
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; rfl
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd (mul_add (u : ZMod n) x.toAdd y.toAdd) }
  map_one' := MulEquiv.ext fun x ↦ by
    change Multiplicative.ofAdd ((1 : ZMod n) * x.toAdd) = x; rw [one_mul]; rfl
  map_mul' u v := MulEquiv.ext fun x ↦ by
    change Multiplicative.ofAdd (((u * v : (ZMod n)ˣ) : ZMod n) * x.toAdd) =
      Multiplicative.ofAdd ((u : ZMod n) * ((v : ZMod n) * x.toAdd))
    rw [Units.val_mul, mul_assoc]

private lemma zmodUnitMulAutHom_apply {n : ℕ} (u : (ZMod n)ˣ) (x : Multiplicative (ZMod n)) :
    zmodUnitMulAutHom n u x = Multiplicative.ofAdd ((u : ZMod n) * x.toAdd) := rfl

private lemma zmodUnitMulAutHom_neg_one (n : ℕ) :
    zmodUnitMulAutHom n (-1 : (ZMod n)ˣ) = MulEquiv.inv (Multiplicative (ZMod n)) :=
  MulEquiv.ext fun x ↦ congrArg Multiplicative.ofAdd (neg_one_mul x.toAdd)

private lemma map_injective {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) {S₁ S₂ : SchurRing G₁} (h : S₁.map e = S₂.map e) : S₁ = S₂ := by
  simpa only [SchurRing.map_symm_map] using congrArg (SchurRing.map e.symm) h

private def sameClass {G : Type*} [Group G] [Finite G] (S : SchurRing G) (g₁ g₂ : G) : Prop :=
  ∃ C ∈ S.classes, g₁ ∈ C ∧ g₂ ∈ C

private lemma sameClass_discrete_iff {G : Type*} [Group G] [Finite G] {g₁ g₂ : G} :
    sameClass (SchurRing.discrete G) g₁ g₂ ↔ g₁ = g₂ :=
  ⟨fun ⟨_, hC, h1, h2⟩ ↦ by
      rw [SchurRing.discrete_classes] at hC; obtain ⟨g, rfl⟩ := hC
      exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm,
   fun h ↦ h ▸ ⟨{g₁}, by rw [SchurRing.discrete_classes]; exact ⟨g₁, rfl⟩, rfl, rfl⟩⟩

private lemma sameClass_trivial_of_ne_one {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {g₁ g₂ : G} (h1 : g₁ ≠ 1) (h2 : g₂ ≠ 1) : sameClass (SchurRing.trivial G) g₁ g₂ :=
  ⟨({1} : Set G)ᶜ, by rw [SchurRing.trivial_classes_of_nontrivial]; simp, h1, h2⟩

private lemma sameClass_conjugateInverse_iff {G : Type*} [CommGroup G] [Finite G] {g₁ g₂ : G} :
    sameClass (SchurRing.conjugateInverse G) g₁ g₂ ↔ g₁ = g₂ ∨ g₁ = g₂⁻¹ :=
  ⟨fun ⟨_, hC, h1, h2⟩ ↦ by
      rw [SchurRing.conjugateInverse_classes] at hC; obtain ⟨g, rfl⟩ := hC
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp,
   fun h ↦ h.elim
      (fun h ↦ h ▸ ⟨{g₁, g₁⁻¹}, by rw [SchurRing.conjugateInverse_classes]; exact ⟨g₁, rfl⟩,
        Set.mem_insert _ _, Set.mem_insert _ _⟩)
      (fun h ↦ h ▸ ⟨{g₂, g₂⁻¹}, by rw [SchurRing.conjugateInverse_classes]; exact ⟨g₂, rfl⟩,
        Set.mem_insert_of_mem _ (Set.mem_singleton _), Set.mem_insert _ _⟩)⟩

private lemma sameClass_map_iff {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (S : SchurRing G₁) (g₁ g₂ : G₁) :
    sameClass (S.map e) (e g₁) (e g₂) ↔ sameClass S g₁ g₂ :=
  ⟨fun ⟨_, hL, h1, h2⟩ ↦ by
      obtain ⟨C, hC, rfl⟩ := (SchurRing.mem_map_classes_iff e S).mp hL
      obtain ⟨_, hx₁, he₁⟩ := h1; obtain ⟨_, hx₂, he₂⟩ := h2
      exact ⟨C, hC, e.injective he₁ ▸ hx₁, e.injective he₂ ▸ hx₂⟩,
   fun ⟨C, hC, h1, h2⟩ ↦ ⟨e '' C, (SchurRing.mem_map_classes_iff e S).mpr ⟨C, hC, rfl⟩,
      ⟨g₁, h1, rfl⟩, ⟨g₂, h2, rfl⟩⟩⟩

private lemma sameClass_automorphic_zpowers_unit_iff {n d : ℕ} [NeZero n]
    (hd : 0 < d) (u : (ZMod n)ˣ) (hu : u ^ d = 1) (a b : ZMod n) :
    sameClass (SchurRing.automorphic (Subgroup.zpowers (zmodUnitMulAutHom n u)))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      ∃ m < d, (u : ZMod n) ^ m * a = b := by
  rw [sameClass, SchurRing.same_automorphic_class_iff]
  refine ⟨fun ⟨φ, hφ, hEq⟩ ↦ ?_, fun ⟨m, _, hm⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hφ
    have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hd.ne')
    have hlt : (k % (d : ℤ)).toNat < d := by
      have := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hd); omega
    have hpow : u ^ k = u ^ (k % (d : ℤ)).toNat := by
      calc u ^ k = u ^ ((d : ℤ) * (k / (d : ℤ)) + k % (d : ℤ)) := by rw [Int.mul_ediv_add_emod]
        _ = (u ^ (d : ℤ)) ^ (k / (d : ℤ)) * u ^ (k % (d : ℤ)) := by rw [zpow_add, zpow_mul]
        _ = u ^ ((k % (d : ℤ)).toNat : ℤ) := by
            rw [zpow_natCast, hu, one_zpow, one_mul, Int.toNat_of_nonneg hnn]
        _ = u ^ (k % (d : ℤ)).toNat := zpow_natCast u _
    rw [← map_zpow, hpow, zmodUnitMulAutHom_apply, Units.val_pow_eq_pow_val] at hEq
    exact ⟨(k % (d : ℤ)).toNat, hlt, congrArg Multiplicative.toAdd hEq⟩
  · refine ⟨zmodUnitMulAutHom n u ^ (m : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩, ?_⟩
    rw [← map_zpow, zpow_natCast, zmodUnitMulAutHom_apply, Units.val_pow_eq_pow_val]
    exact congrArg Multiplicative.ofAdd hm

private lemma mem_list_of_nodup_of_card_eq {α : Type*} [Finite α]
    {L : List α} (hnd : L.Nodup) (hlen : L.length = Nat.card α) (x : α) : x ∈ L := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hcard : L.toFinset.card = Fintype.card α := by
    rw [List.toFinset_card_of_nodup hnd, hlen, Nat.card_eq_fintype_card]
  exact List.mem_toFinset.mp (Finset.eq_univ_of_card L.toFinset hcard ▸ Finset.mem_univ x)

private lemma nodup_flatMap_map {α β γ : Type*} {L₁ : List α} {L₂ : List β}
    {f : α → β → γ} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (hinj : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (L₁.flatMap fun a ↦ L₂.map fun b ↦ f a b).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a _ ↦ h2.map fun b₁ b₂ h ↦ (hinj a a b₁ b₂ h).2,
    h1.imp fun {a₁ a₂} hne x hx₁ hx₂ ↦ ?_⟩
  obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp hx₁; obtain ⟨b₂, _, hEq⟩ := List.mem_map.mp hx₂
  exact hne (hinj a₂ a₁ b₂ b₁ hEq).1.symm

end GeneralHelpers

section ZMod3

/-- The complete list of the 2 Schur rings over `Multiplicative (ZMod 3)`: the trivial Schur ring
and the discrete Schur ring. -/
noncomputable def z3SchurRings : List (SchurRing (Multiplicative (ZMod 3))) :=
  [SchurRing.trivial (Multiplicative (ZMod 3)), SchurRing.discrete (Multiplicative (ZMod 3))]

/-- Definitional formula for `z3SchurRings`. -/
theorem z3SchurRings_def :
    z3SchurRings =
      [SchurRing.trivial (Multiplicative (ZMod 3)),
        SchurRing.discrete (Multiplicative (ZMod 3))] := (rfl)

/-- There are exactly 2 Schur rings over `Multiplicative (ZMod 3)`. -/
theorem schurRingCount_three : schurRingCount 3 = 2 := by
  rw [schurRingCount_prime 3 (by decide)]; decide

/-- The list `z3SchurRings` has length 2. -/
@[simp] theorem z3SchurRings_length : z3SchurRings.length = 2 := (rfl)

/-- The 2 Schur rings listed in `z3SchurRings` are pairwise distinct. -/
theorem z3SchurRings_nodup : z3SchurRings.Nodup := by
  rw [z3SchurRings_def, List.nodup_cons, List.mem_singleton]
  refine ⟨fun hEq ↦ ?_, List.nodup_singleton _⟩
  have htriv : sameClass (SchurRing.trivial Z3)
      (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd (2 : ZMod 3)) :=
    sameClass_trivial_of_ne_one (by decide) (by decide)
  rw [hEq, sameClass_discrete_iff] at htriv
  exact absurd (congrArg Multiplicative.toAdd htriv) (by decide)

/-- Every Schur ring over `Multiplicative (ZMod 3)` appears in `z3SchurRings`. -/
theorem mem_z3SchurRings (S : SchurRing (Multiplicative (ZMod 3))) : S ∈ z3SchurRings :=
  mem_list_of_nodup_of_card_eq z3SchurRings_nodup
    (by rw [z3SchurRings_length, ← schurRingCount_def 3, schurRingCount_three]) S

end ZMod3

section ZMod7

private def z7UnitTwo : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)
private lemma z7UnitTwo_val : (z7UnitTwo : ZMod 7) = 2 :=
  ZMod.coe_unitOfCoprime 2 (by decide : Nat.Coprime 2 7)
private lemma z7UnitTwo_pow_three : z7UnitTwo ^ 3 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, z7UnitTwo_val]; decide

/-- The automorphism of `Multiplicative (ZMod 7)` given by multiplication by `2` (order 3). -/
def z7AutTwo : MulAut (Multiplicative (ZMod 7)) := zmodUnitMulAutHom 7 z7UnitTwo

/-- Evaluation of `z7AutTwo` on elements of `Multiplicative (ZMod 7)`. -/
@[simp] theorem z7AutTwo_apply (x : Multiplicative (ZMod 7)) :
    z7AutTwo x = Multiplicative.ofAdd ((2 : ZMod 7) * Multiplicative.toAdd x) := by
  change Multiplicative.ofAdd ((z7UnitTwo : ZMod 7) * x.toAdd) = _; rw [z7UnitTwo_val]

/-- The automorphism `z7AutTwo` satisfies `z7AutTwo ^ 3 = 1`. -/
theorem z7AutTwo_pow_three : z7AutTwo ^ 3 = 1 := by
  change (zmodUnitMulAutHom 7 z7UnitTwo) ^ 3 = 1
  rw [← map_pow, z7UnitTwo_pow_three, map_one]

/-- The automorphic Schur ring over `Multiplicative (ZMod 7)` generated by multiplication by `2`. -/
def z7AutTwoRing : SchurRing (Multiplicative (ZMod 7)) :=
  SchurRing.automorphic (Subgroup.zpowers z7AutTwo)

/-- Definitional formula for `z7AutTwoRing`. -/
theorem z7AutTwoRing_def :
    z7AutTwoRing = SchurRing.automorphic (Subgroup.zpowers z7AutTwo) := (rfl)

/-- The complete list of the 4 Schur rings over `Multiplicative (ZMod 7)`: trivial, automorphic
for multiplication by `2`, conjugate-inverse, and discrete. -/
noncomputable def z7SchurRings : List (SchurRing (Multiplicative (ZMod 7))) :=
  [SchurRing.trivial (Multiplicative (ZMod 7)), z7AutTwoRing,
    SchurRing.conjugateInverse (Multiplicative (ZMod 7)),
    SchurRing.discrete (Multiplicative (ZMod 7))]

/-- Definitional formula for `z7SchurRings`. -/
theorem z7SchurRings_def :
    z7SchurRings =
      [SchurRing.trivial (Multiplicative (ZMod 7)), z7AutTwoRing,
        SchurRing.conjugateInverse (Multiplicative (ZMod 7)),
        SchurRing.discrete (Multiplicative (ZMod 7))] := (rfl)

/-- There are exactly 4 Schur rings over `Multiplicative (ZMod 7)`. -/
theorem schurRingCount_seven : schurRingCount 7 = 4 := by
  rw [schurRingCount_prime 7 (by decide)]; decide

/-- The list `z7SchurRings` has length 4. -/
@[simp] theorem z7SchurRings_length : z7SchurRings.length = 4 := (rfl)

/-- The 4 Schur rings listed in `z7SchurRings` are pairwise distinct. -/
theorem z7SchurRings_nodup : z7SchurRings.Nodup := by
  let a1 : Z7 := Multiplicative.ofAdd (1 : ZMod 7)
  let a2 : Z7 := Multiplicative.ofAdd (2 : ZMod 7)
  let a6 : Z7 := Multiplicative.ofAdd (6 : ZMod 7)
  have htriv12 : sameClass (SchurRing.trivial Z7) a1 a2 :=
    sameClass_trivial_of_ne_one (by decide) (by decide)
  have htriv16 : sameClass (SchurRing.trivial Z7) a1 a6 :=
    sameClass_trivial_of_ne_one (by decide) (by decide)
  have haut12 : sameClass z7AutTwoRing a1 a2 := by
    rw [z7AutTwoRing_def, z7AutTwo,
      sameClass_automorphic_zpowers_unit_iff (by decide : 0 < 3) z7UnitTwo z7UnitTwo_pow_three]
    exact ⟨1, by decide, by rw [pow_one, z7UnitTwo_val]; decide⟩
  have haut16 : ¬ sameClass z7AutTwoRing a1 a6 := by
    rw [z7AutTwoRing_def, z7AutTwo,
      sameClass_automorphic_zpowers_unit_iff (by decide : 0 < 3) z7UnitTwo z7UnitTwo_pow_three]
    rintro ⟨m, hm, hEq⟩; rw [z7UnitTwo_val] at hEq
    interval_cases m <;> exact absurd hEq (by decide)
  have hpm12 : ¬ sameClass (SchurRing.conjugateInverse Z7) a1 a2 := fun h ↦ by
    rcases sameClass_conjugateInverse_iff.mp h with h | h <;>
      exact absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hpm16 : sameClass (SchurRing.conjugateInverse Z7) a1 a6 :=
    sameClass_conjugateInverse_iff.mpr
      (Or.inr (congrArg Multiplicative.ofAdd (by decide : (1 : ZMod 7) = -(6 : ZMod 7))))
  have hdisc12 : ¬ sameClass (SchurRing.discrete Z7) a1 a2 := fun h ↦
    absurd (congrArg Multiplicative.toAdd (sameClass_discrete_iff.mp h)) (by decide)
  have hdisc16 : ¬ sameClass (SchurRing.discrete Z7) a1 a6 := fun h ↦
    absurd (congrArg Multiplicative.toAdd (sameClass_discrete_iff.mp h)) (by decide)
  rw [z7SchurRings_def]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨fun h ↦ haut16 (by rwa [← h]), fun h ↦ hpm12 (by rwa [← h]),
      fun h ↦ hdisc12 (by rwa [← h])⟩,
    ⟨fun h ↦ hpm12 (by rwa [← h]), fun h ↦ hdisc12 (by rwa [← h])⟩,
    fun h ↦ hdisc16 (by rwa [← h])⟩

/-- Every Schur ring over `Multiplicative (ZMod 7)` appears in `z7SchurRings`. -/
theorem mem_z7SchurRings (S : SchurRing (Multiplicative (ZMod 7))) : S ∈ z7SchurRings :=
  mem_list_of_nodup_of_card_eq z7SchurRings_nodup
    (by rw [z7SchurRings_length, ← schurRingCount_def 7, schurRingCount_seven]) S

end ZMod7

section ZMod21

private def z21RingEquiv : ZMod 21 ≃+* ZMod 3 × ZMod 7 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 3 7)

/-- The canonical Chinese Remainder Theorem group isomorphism
`Multiplicative (ZMod 21) ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 7)`. -/
def z21EquivProd :
    Multiplicative (ZMod 21) ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 7) :=
  (AddEquiv.toMultiplicative z21RingEquiv.toAddEquiv).trans
    { toFun := fun x ↦ (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
      invFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Explicit evaluation of `z21EquivProd` on `Multiplicative.ofAdd a` via canonical modular
reductions `ZMod.castHom`. -/
theorem z21EquivProd_ofAdd (a : ZMod 21) :
    z21EquivProd (Multiplicative.ofAdd a) =
      (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 21) (ZMod 3) a),
        Multiplicative.ofAdd (ZMod.castHom (by decide : 7 ∣ 21) (ZMod 7) a)) := (rfl)

private abbrev z21LeftSubgroup : Subgroup Z21Prod := MonoidHom.range (MonoidHom.inl Z3 Z7)
private abbrev z21RightSubgroup : Subgroup Z21Prod := MonoidHom.range (MonoidHom.inr Z3 Z7)

private noncomputable def z21LeftFactorEquiv : Z3 ≃* z21LeftSubgroup :=
  MulEquiv.ofBijective (MonoidHom.inl Z3 Z7).rangeRestrict
    ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).1, fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩

private noncomputable def z21RightFactorEquiv : Z7 ≃* z21RightSubgroup :=
  MulEquiv.ofBijective (MonoidHom.inr Z3 Z7).rangeRestrict
    ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).2, fun ⟨_, b, rfl⟩ ↦ ⟨b, rfl⟩⟩

private noncomputable def z21LeftQuotientEquiv : (Z21Prod ⧸ z21LeftSubgroup) ≃* Z7 :=
  MulEquiv.ofBijective
    (QuotientGroup.lift z21LeftSubgroup (MonoidHom.snd Z3 Z7) fun _ ⟨_, hx⟩ ↦ hx ▸ rfl)
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
      change b₁ = b₂ at h; subst h; rw [QuotientGroup.eq]
      exact ⟨a₁⁻¹ * a₂, Prod.ext rfl (by simp)⟩,
     fun b ↦ ⟨QuotientGroup.mk (1, b), rfl⟩⟩

private noncomputable def z21RightQuotientEquiv : (Z21Prod ⧸ z21RightSubgroup) ≃* Z3 :=
  MulEquiv.ofBijective
    (QuotientGroup.lift z21RightSubgroup (MonoidHom.fst Z3 Z7) fun _ ⟨_, hx⟩ ↦ hx ▸ rfl)
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
      change a₁ = a₂ at h; subst h; rw [QuotientGroup.eq]
      exact ⟨b₁⁻¹ * b₂, Prod.ext (by simp) rfl⟩,
     fun a ↦ ⟨QuotientGroup.mk (a, 1), rfl⟩⟩

/-- The left wedge product $\mathfrak{S}_3 \wedge \mathfrak{S}_7$ over `Multiplicative (ZMod 21)`
formed over the order-3 subgroup and transported along `z21EquivProd.symm`. -/
noncomputable def z21Wedge37 (S₃ : SchurRing (Multiplicative (ZMod 3)))
    (S₇ : SchurRing (Multiplicative (ZMod 7))) : SchurRing (Multiplicative (ZMod 21)) :=
  (SchurRing.wedgeProductTrivial z21LeftSubgroup
    (S₃.map z21LeftFactorEquiv) (S₇.map z21LeftQuotientEquiv.symm)).map z21EquivProd.symm

/-- The right wedge product $\mathfrak{S}_7 \wedge \mathfrak{S}_3$ over `Multiplicative (ZMod 21)`
formed over the order-7 subgroup and transported along `z21EquivProd.symm`. -/
noncomputable def z21Wedge73 (S₇ : SchurRing (Multiplicative (ZMod 7)))
    (S₃ : SchurRing (Multiplicative (ZMod 3))) : SchurRing (Multiplicative (ZMod 21)) :=
  (SchurRing.wedgeProductTrivial z21RightSubgroup
    (S₇.map z21RightFactorEquiv) (S₃.map z21RightQuotientEquiv.symm)).map z21EquivProd.symm

/-- The direct product $\mathfrak{S}_3 \times \mathfrak{S}_7$ over `Multiplicative (ZMod 21)`
obtained by transporting `S₃.prod S₇` along `z21EquivProd.symm`. -/
def z21Prod37 (S₃ : SchurRing (Multiplicative (ZMod 3)))
    (S₇ : SchurRing (Multiplicative (ZMod 7))) : SchurRing (Multiplicative (ZMod 21)) :=
  (S₃.prod S₇).map z21EquivProd.symm

/-- Definitional formula for `z21Prod37`. -/
theorem z21Prod37_def (S₃ : SchurRing (Multiplicative (ZMod 3)))
    (S₇ : SchurRing (Multiplicative (ZMod 7))) :
    z21Prod37 S₃ S₇ = (S₃.prod S₇).map z21EquivProd.symm := (rfl)

/-- The direct product of the discrete Schur rings over `Multiplicative (ZMod 3)` and
`Multiplicative (ZMod 7)` equals the discrete Schur ring over `Multiplicative (ZMod 21)`. -/
theorem z21Prod37_discrete :
    z21Prod37 (SchurRing.discrete (Multiplicative (ZMod 3)))
      (SchurRing.discrete (Multiplicative (ZMod 7))) =
      SchurRing.discrete (Multiplicative (ZMod 21)) := by
  apply SchurRing.ext_classes; ext C
  rw [z21Prod37_def, SchurRing.mem_map_classes_iff, SchurRing.discrete_classes, Set.mem_range]
  refine ⟨fun ⟨_, hD, hC⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · subst hC
    obtain ⟨_, hC₃, _, hC₇, rfl⟩ := (SchurRing.mem_prod_classes_iff _ _).mp hD
    rw [SchurRing.discrete_classes] at hC₃ hC₇
    obtain ⟨a, rfl⟩ := hC₃; obtain ⟨b, rfl⟩ := hC₇
    exact ⟨z21EquivProd.symm (a, b), by rw [Set.singleton_prod_singleton, Set.image_singleton]⟩
  · subst hx
    refine ⟨{(z21EquivProd x).1} ×ˢ {(z21EquivProd x).2},
      (SchurRing.mem_prod_classes_iff _ _).mpr
        ⟨_, by rw [SchurRing.discrete_classes]; exact ⟨_, rfl⟩,
          _, by rw [SchurRing.discrete_classes]; exact ⟨_, rfl⟩, rfl⟩, ?_⟩
    rw [Set.singleton_prod_singleton, Set.image_singleton, Prod.mk.eta, MulEquiv.symm_apply_apply]

private def z21UnitFive : (ZMod 21)ˣ := ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 21)
private lemma z21UnitFive_val : (z21UnitFive : ZMod 21) = 5 :=
  ZMod.coe_unitOfCoprime 5 (by decide : Nat.Coprime 5 21)
private lemma z21UnitFive_pow_six : z21UnitFive ^ 6 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, z21UnitFive_val]; decide

/-- The automorphism of `Multiplicative (ZMod 21)` given by multiplication by `5` (order 6). -/
def z21AutFive : MulAut (Multiplicative (ZMod 21)) := zmodUnitMulAutHom 21 z21UnitFive

/-- Evaluation of `z21AutFive` on elements of `Multiplicative (ZMod 21)`. -/
@[simp] theorem z21AutFive_apply (x : Multiplicative (ZMod 21)) :
    z21AutFive x = Multiplicative.ofAdd ((5 : ZMod 21) * Multiplicative.toAdd x) := by
  change Multiplicative.ofAdd ((z21UnitFive : ZMod 21) * x.toAdd) = _; rw [z21UnitFive_val]

/-- The automorphism `z21AutFive` satisfies `z21AutFive ^ 6 = 1`. -/
theorem z21AutFive_pow_six : z21AutFive ^ 6 = 1 := by
  change (zmodUnitMulAutHom 21 z21UnitFive) ^ 6 = 1
  rw [← map_pow, z21UnitFive_pow_six, map_one]

/-- The automorphic Schur ring over `Multiplicative (ZMod 21)` generated by multiplication
by `5`. -/
def z21AutFiveRing : SchurRing (Multiplicative (ZMod 21)) :=
  SchurRing.automorphic (Subgroup.zpowers z21AutFive)

/-- Definitional formula for `z21AutFiveRing`. -/
theorem z21AutFiveRing_def :
    z21AutFiveRing = SchurRing.automorphic (Subgroup.zpowers z21AutFive) := (rfl)

/-- The complete list of all 27 Schur rings over `Multiplicative (ZMod 21)`: 8 left wedge products,
8 right wedge products, 8 direct products, and the 3 remaining rings (trivial, automorphic for
multiplication by `5`, and conjugate-inverse). -/
noncomputable def z21SchurRings : List (SchurRing (Multiplicative (ZMod 21))) :=
  (z3SchurRings.flatMap fun S₃ ↦ z7SchurRings.map fun S₇ ↦ z21Wedge37 S₃ S₇) ++
    (z3SchurRings.flatMap fun S₃ ↦ z7SchurRings.map fun S₇ ↦ z21Wedge73 S₇ S₃) ++
    (z3SchurRings.flatMap fun S₃ ↦ z7SchurRings.map fun S₇ ↦ z21Prod37 S₃ S₇) ++
    [SchurRing.trivial (Multiplicative (ZMod 21)), z21AutFiveRing,
      SchurRing.conjugateInverse (Multiplicative (ZMod 21))]

/-- Definitional formula for `z21SchurRings`. -/
theorem z21SchurRings_def :
    z21SchurRings =
      (z3SchurRings.flatMap fun S₃ ↦ z7SchurRings.map fun S₇ ↦ z21Wedge37 S₃ S₇) ++
        (z3SchurRings.flatMap fun S₃ ↦ z7SchurRings.map fun S₇ ↦ z21Wedge73 S₇ S₃) ++
        (z3SchurRings.flatMap fun S₃ ↦ z7SchurRings.map fun S₇ ↦ z21Prod37 S₃ S₇) ++
        [SchurRing.trivial (Multiplicative (ZMod 21)), z21AutFiveRing,
          SchurRing.conjugateInverse (Multiplicative (ZMod 21))] := (rfl)

/-- There are exactly 27 Schur rings over `Multiplicative (ZMod 21)`. -/
theorem schurRingCount_21 : schurRingCount 21 = 27 := by
  have h := schurRingCount_semiprime (p := 3) (q := 7) (by decide) (by decide) (by decide)
    (r := ![2, 3]) (k := ![1, 0]) (ℓ := ![1, 1])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> decide)
    (by simp [Fin.prod_univ_two]) (by simp [Fin.prod_univ_two])
  simpa [Fin.prod_univ_two, Finset.sum_range_succ] using h

/-- The list `z21SchurRings` has length 27. -/
@[simp] theorem z21SchurRings_length : z21SchurRings.length = 27 := by
  simp [z21SchurRings_def, z3SchurRings_def, z7SchurRings_def]

section ZMod21Separation

private lemma not_isSubgroup_of_wedgeProductTrivial {G : Type*} [CommGroup G] [Finite G]
    {H K : Subgroup G} {S : SchurRing H} {T : SchurRing (G ⧸ H)} {a b : G}
    (haH : a ∈ H) (hbK : b ∈ K) (haK : a ∉ K) (hbH : b ∉ H) :
    ¬ (SchurRing.wedgeProductTrivial H S T).IsSubgroup K := by
  intro hK
  obtain ⟨C, ⟨hC, hbC⟩, _⟩ := (SchurRing.wedgeProductTrivial H S T).isPartition_classes.2 b
  have hCK : C ⊆ (K : Set G) :=
    SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hK C hC ⟨b, hbC, hbK⟩
  rcases (SchurRing.mem_wedgeProductTrivial_classes_iff H S T).mp hC with
    ⟨_, _, rfl⟩ | ⟨L, _, _, rfl⟩
  · obtain ⟨x, _, rfl⟩ := hbC; exact hbH x.2
  · have hmul : b * a ∈ (QuotientGroup.mk' H) ⁻¹' L := by
      have hb' : QuotientGroup.mk' H b ∈ L := hbC
      change QuotientGroup.mk' H (b * a) ∈ L
      simpa only [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff a).mpr haH, mul_one]
        using hb'
    exact haK (by simpa using K.mul_mem (K.inv_mem hbK) (hCK hmul))

private lemma z21Wedge37_map_subgroups (S₃ : SchurRing Z3) (S₇ : SchurRing Z7) :
    ((z21Wedge37 S₃ S₇).map z21EquivProd).IsSubgroup z21LeftSubgroup ∧
      ¬ ((z21Wedge37 S₃ S₇).map z21EquivProd).IsSubgroup z21RightSubgroup := by
  unfold z21Wedge37; rw [SchurRing.map_map_symm]
  let a₀ : Z3 := Multiplicative.ofAdd (1 : ZMod 3)
  let b₀ : Z7 := Multiplicative.ofAdd (1 : ZMod 7)
  exact ⟨SchurRing.isSubgroup_wedgeProductTrivial z21LeftSubgroup _ _,
    not_isSubgroup_of_wedgeProductTrivial (a := (a₀, 1)) (b := (1, b₀)) ⟨a₀, rfl⟩ ⟨b₀, rfl⟩
      (fun ⟨_, h⟩ ↦ absurd (Prod.ext_iff.mp h).1.symm (by decide : a₀ ≠ 1))
      (fun ⟨_, h⟩ ↦ absurd (Prod.ext_iff.mp h).2.symm (by decide : b₀ ≠ 1))⟩

private lemma z21Wedge73_map_subgroups (S₇ : SchurRing Z7) (S₃ : SchurRing Z3) :
    ¬ ((z21Wedge73 S₇ S₃).map z21EquivProd).IsSubgroup z21LeftSubgroup ∧
      ((z21Wedge73 S₇ S₃).map z21EquivProd).IsSubgroup z21RightSubgroup := by
  unfold z21Wedge73; rw [SchurRing.map_map_symm]
  let a₀ : Z3 := Multiplicative.ofAdd (1 : ZMod 3)
  let b₀ : Z7 := Multiplicative.ofAdd (1 : ZMod 7)
  exact ⟨not_isSubgroup_of_wedgeProductTrivial (a := (1, b₀)) (b := (a₀, 1)) ⟨b₀, rfl⟩ ⟨a₀, rfl⟩
      (fun ⟨_, h⟩ ↦ absurd (Prod.ext_iff.mp h).2.symm (by decide : b₀ ≠ 1))
      (fun ⟨_, h⟩ ↦ absurd (Prod.ext_iff.mp h).1.symm (by decide : a₀ ≠ 1)),
    SchurRing.isSubgroup_wedgeProductTrivial z21RightSubgroup _ _⟩

private lemma z21Trivial_map_subgroups :
    ¬ ((SchurRing.trivial Z21).map z21EquivProd).IsSubgroup z21LeftSubgroup ∧
      ¬ ((SchurRing.trivial Z21).map z21EquivProd).IsSubgroup z21RightSubgroup := by
  have htriv : ∀ K : Subgroup Z21Prod,
      ((SchurRing.trivial Z21).map z21EquivProd).IsSubgroup K → K = ⊥ ∨ K = ⊤ := fun K hK ↦ by
    have hKeq : (K.map z21EquivProd.symm.toMonoidHom).map z21EquivProd.toMonoidHom = K := by
      ext x
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hx⟩ ↦ (by simpa using hx : y = x) ▸ hy,
        fun hx ↦ ⟨z21EquivProd.symm x, ⟨x, hx, rfl⟩, z21EquivProd.apply_symm_apply x⟩⟩
    have hsub := (SchurRing.isSubgroup_map_iff z21EquivProd _ _).mp (hKeq.symm ▸ hK)
    rcases (SchurRing.isPrimitive_iff _).mp (SchurRing.isPrimitive_trivial _) _ hsub with h | h
    · exact Or.inl (by rw [← hKeq, h, Subgroup.map_bot])
    · exact Or.inr (by rw [← hKeq, h, Subgroup.map_top_of_surjective _ z21EquivProd.surjective])
  let a₀ : Z3 := Multiplicative.ofAdd (1 : ZMod 3)
  let b₀ : Z7 := Multiplicative.ofAdd (1 : ZMod 7)
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · rcases htriv z21LeftSubgroup hA with hbot | htop
    · have hmem : ((a₀, 1) : Z21Prod) ∈ (⊥ : Subgroup Z21Prod) := hbot ▸ ⟨a₀, rfl⟩
      exact absurd (Prod.ext_iff.mp (Subgroup.mem_bot.mp hmem)).1 (by decide : a₀ ≠ 1)
    · obtain ⟨_, ha'⟩ : ((1, b₀) : Z21Prod) ∈ z21LeftSubgroup := htop.symm ▸ Subgroup.mem_top _
      exact absurd (Prod.ext_iff.mp ha').2.symm (by decide : b₀ ≠ 1)
  · rcases htriv z21RightSubgroup hB with hbot | htop
    · have hmem : ((1, b₀) : Z21Prod) ∈ (⊥ : Subgroup Z21Prod) := hbot ▸ ⟨b₀, rfl⟩
      exact absurd (Prod.ext_iff.mp (Subgroup.mem_bot.mp hmem)).2 (by decide : b₀ ≠ 1)
    · obtain ⟨_, hb'⟩ : ((a₀, 1) : Z21Prod) ∈ z21RightSubgroup := htop.symm ▸ Subgroup.mem_top _
      exact absurd (Prod.ext_iff.mp hb').1.symm (by decide : a₀ ≠ 1)

private lemma z21AutomorphicUnit_map_subgroups (u : (ZMod 21)ˣ) :
    ((SchurRing.automorphic (Subgroup.zpowers (zmodUnitMulAutHom 21 u))).map
        z21EquivProd).IsSubgroup z21LeftSubgroup ∧
      ((SchurRing.automorphic (Subgroup.zpowers (zmodUnitMulAutHom 21 u))).map
        z21EquivProd).IsSubgroup z21RightSubgroup := by
  have hstep : ∀ {L : Set Z21Prod},
      L ∈ ((SchurRing.automorphic (Subgroup.zpowers (zmodUnitMulAutHom 21 u))).map
        z21EquivProd).classes → ∀ {x y : Z21Prod}, x ∈ L → y ∈ L →
      (x.2 = 1 → y.2 = 1) ∧ (x.1 = 1 → y.1 = 1) := by
    intro L hL x y hxL hyL
    have hsame : sameClass
        ((SchurRing.automorphic (Subgroup.zpowers (zmodUnitMulAutHom 21 u))).map z21EquivProd)
        (z21EquivProd (z21EquivProd.symm x)) (z21EquivProd (z21EquivProd.symm y)) := by
      rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]; exact ⟨L, hL, hxL, hyL⟩
    rw [sameClass_map_iff, sameClass, SchurRing.same_automorphic_class_iff] at hsame
    obtain ⟨_, hφ, hEq⟩ := hsame; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hφ
    rw [← map_zpow, zmodUnitMulAutHom_apply] at hEq
    have hy := congrArg z21EquivProd hEq; rw [MulEquiv.apply_symm_apply] at hy
    have hm := map_mul z21RingEquiv ((u ^ k : (ZMod 21)ˣ) : ZMod 21) (z21EquivProd.symm x).toAdd
    have hx := z21EquivProd.apply_symm_apply x
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hx2 : (z21RingEquiv (z21EquivProd.symm x).toAdd).2 = 0 := by
        have := congrArg (fun p : Z21Prod ↦ p.2.toAdd) hx; rw [h0] at this; exact this
      have hy2 := congrArg (fun p : Z21Prod ↦ p.2.toAdd) hy
      change (z21RingEquiv _).2 = y.2.toAdd at hy2
      rw [toAdd_ofAdd, congrArg Prod.snd hm, Prod.snd_mul, hx2, mul_zero] at hy2
      exact Multiplicative.toAdd.injective hy2.symm
    · have hx1 : (z21RingEquiv (z21EquivProd.symm x).toAdd).1 = 0 := by
        have := congrArg (fun p : Z21Prod ↦ p.1.toAdd) hx; rw [h0] at this; exact this
      have hy1 := congrArg (fun p : Z21Prod ↦ p.1.toAdd) hy
      change (z21RingEquiv _).1 = y.1.toAdd at hy1
      rw [toAdd_ofAdd, congrArg Prod.fst hm, Prod.fst_mul, hx1, mul_zero] at hy1
      exact Multiplicative.toAdd.injective hy1.symm
  refine ⟨SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mpr
      fun L hL ⟨x, hxL, _, ha⟩ y hyL ↦ ⟨y.1, Prod.ext rfl
        ((hstep hL hxL hyL).1 (Prod.ext_iff.mp ha).2.symm).symm⟩,
    SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mpr
      fun L hL ⟨x, hxL, _, hb⟩ y hyL ↦ ⟨y.2, Prod.ext
        ((hstep hL hxL hyL).2 (Prod.ext_iff.mp hb).1.symm).symm rfl⟩⟩

private lemma wedgeProductTrivial_map_injective {G A B : Type*} [CommGroup G] [Finite G]
    [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (H : Subgroup G) (eA : A ≃* H) (eB : (G ⧸ H) ≃* B)
    {S S' : SchurRing A} {T T' : SchurRing B}
    (h : SchurRing.wedgeProductTrivial H (S.map eA) (T.map eB.symm) =
      SchurRing.wedgeProductTrivial H (S'.map eA) (T'.map eB.symm)) : S = S' ∧ T = T' :=
  ⟨map_injective eA (by
      rw [← SchurRing.subring_wedgeProductTrivial H (S.map eA) (T.map eB.symm),
        ← SchurRing.subring_wedgeProductTrivial H (S'.map eA) (T'.map eB.symm)]; congr 1),
   map_injective eB.symm (by
      rw [← SchurRing.quotient_wedgeProductTrivial H (S.map eA) (T.map eB.symm),
        ← SchurRing.quotient_wedgeProductTrivial H (S'.map eA) (T'.map eB.symm)]; congr 1)⟩

private lemma z21Prod37_injective {S₃ S₃' : SchurRing Z3} {S₇ S₇' : SchurRing Z7}
    (h : z21Prod37 S₃ S₇ = z21Prod37 S₃' S₇') : S₃ = S₃' ∧ S₇ = S₇' := by
  have hprod : S₃.prod S₇ = S₃'.prod S₇' := map_injective z21EquivProd.symm h
  have hS₃ : S₃ = S₃' := by
    have hsub : (S₃.prod S₇).subring z21LeftSubgroup (SchurRing.isSubgroup_range_inl_prod S₃ S₇) =
      (S₃'.prod S₇').subring z21LeftSubgroup (SchurRing.isSubgroup_range_inl_prod S₃' S₇') := by
      congr 1
    rw [SchurRing.subring_range_inl_prod, SchurRing.subring_range_inl_prod] at hsub
    exact map_injective _ hsub
  have hS₇ : S₇ = S₇' := by
    have hsub : (S₃.prod S₇).subring z21RightSubgroup (SchurRing.isSubgroup_range_inr_prod S₃ S₇) =
      (S₃'.prod S₇').subring z21RightSubgroup (SchurRing.isSubgroup_range_inr_prod S₃' S₇') := by
      congr 1
    rw [SchurRing.subring_range_inr_prod, SchurRing.subring_range_inr_prod] at hsub
    exact map_injective _ hsub
  exact ⟨hS₃, hS₇⟩

private lemma z21Prod37_sameClass_eight {S₃ : SchurRing Z3} {S₇ : SchurRing Z7} {b : ZMod 21}
    (hb3 : ZMod.castHom (by decide : 3 ∣ 21) (ZMod 3) b = 2)
    (h : sameClass (z21Prod37 S₃ S₇)
      (Multiplicative.ofAdd (1 : ZMod 21)) (Multiplicative.ofAdd b)) :
    sameClass (z21Prod37 S₃ S₇)
      (Multiplicative.ofAdd (1 : ZMod 21)) (Multiplicative.ofAdd (8 : ZMod 21)) := by
  have hm := (sameClass_map_iff z21EquivProd (z21Prod37 S₃ S₇) _ _).mpr h
  rw [z21Prod37_def, SchurRing.map_map_symm, z21EquivProd_ofAdd, z21EquivProd_ofAdd, hb3] at hm
  obtain ⟨_, hC, h1, h2⟩ := hm
  obtain ⟨C₃, hC₃, C₇, hC₇, rfl⟩ := (SchurRing.mem_prod_classes_iff S₃ S₇).mp hC
  have h1' : ZMod.castHom (by decide : 7 ∣ 21) (ZMod 7) (1 : ZMod 21) = 1 := by decide
  have h8 : ZMod.castHom (by decide : 3 ∣ 21) (ZMod 3) (8 : ZMod 21) = 2 := by decide
  have h8' : ZMod.castHom (by decide : 7 ∣ 21) (ZMod 7) (8 : ZMod 21) = 1 := by decide
  rw [← sameClass_map_iff z21EquivProd, z21Prod37_def, SchurRing.map_map_symm,
    z21EquivProd_ofAdd, z21EquivProd_ofAdd, h8, h8']
  exact ⟨C₃ ×ˢ C₇, (SchurRing.mem_prod_classes_iff S₃ S₇).mpr ⟨C₃, hC₃, C₇, hC₇, rfl⟩,
    h1, ⟨h2.1, h1' ▸ h1.2⟩⟩

private lemma z21AutFiveRing_sameClass_five :
    sameClass z21AutFiveRing
      (Multiplicative.ofAdd (1 : ZMod 21)) (Multiplicative.ofAdd (5 : ZMod 21)) := by
  rw [z21AutFiveRing_def, z21AutFive,
    sameClass_automorphic_zpowers_unit_iff (by decide : 0 < 6) z21UnitFive z21UnitFive_pow_six]
  exact ⟨1, by decide, by rw [pow_one, z21UnitFive_val]; decide⟩

private lemma z21Prod37_ne_z21AutFiveRing (S₃ : SchurRing Z3) (S₇ : SchurRing Z7) :
    z21Prod37 S₃ S₇ ≠ z21AutFiveRing := fun hEq ↦ by
  have h18 := z21Prod37_sameClass_eight (S₃ := S₃) (S₇ := S₇) (b := 5) (by decide)
    (hEq ▸ z21AutFiveRing_sameClass_five)
  rw [hEq, z21AutFiveRing_def, z21AutFive,
    sameClass_automorphic_zpowers_unit_iff (by decide : 0 < 6) z21UnitFive z21UnitFive_pow_six]
    at h18
  obtain ⟨m, hm, hmEq⟩ := h18; rw [z21UnitFive_val] at hmEq
  interval_cases m <;> exact absurd hmEq (by decide)

private lemma z21Prod37_ne_conjugateInverse (S₃ : SchurRing Z3) (S₇ : SchurRing Z7) :
    z21Prod37 S₃ S₇ ≠ SchurRing.conjugateInverse Z21 := fun hEq ↦ by
  have h120 : sameClass (SchurRing.conjugateInverse Z21)
      (Multiplicative.ofAdd (1 : ZMod 21)) (Multiplicative.ofAdd (20 : ZMod 21)) :=
    sameClass_conjugateInverse_iff.mpr
      (Or.inr (congrArg Multiplicative.ofAdd (by decide : (1 : ZMod 21) = -(20 : ZMod 21))))
  have h18 := z21Prod37_sameClass_eight (S₃ := S₃) (S₇ := S₇) (b := 20) (by decide) (hEq ▸ h120)
  rw [hEq, sameClass_conjugateInverse_iff] at h18
  rcases h18 with h | h <;> exact absurd (congrArg Multiplicative.toAdd h) (by decide)

private lemma z21AutFiveRing_ne_conjugateInverse :
    z21AutFiveRing ≠ SchurRing.conjugateInverse Z21 := fun hEq ↦ by
  have h15 := z21AutFiveRing_sameClass_five
  rw [hEq, sameClass_conjugateInverse_iff] at h15
  rcases h15 with h | h <;> exact absurd (congrArg Multiplicative.toAdd h) (by decide)

end ZMod21Separation

/-- The 27 Schur rings listed in `z21SchurRings` are pairwise distinct. -/
theorem z21SchurRings_nodup : z21SchurRings.Nodup := by
  let L₁ := z3SchurRings.flatMap fun S₃ ↦ z7SchurRings.map fun S₇ ↦ z21Wedge37 S₃ S₇
  let L₂ := z3SchurRings.flatMap fun S₃ ↦ z7SchurRings.map fun S₇ ↦ z21Wedge73 S₇ S₃
  let L₃ := z3SchurRings.flatMap fun S₃ ↦ z7SchurRings.map fun S₇ ↦ z21Prod37 S₃ S₇
  let L₄ : List (SchurRing Z21) :=
    [SchurRing.trivial Z21, z21AutFiveRing, SchurRing.conjugateInverse Z21]
  have haut5 := z21AutomorphicUnit_map_subgroups z21UnitFive
  have hconj : ((SchurRing.conjugateInverse Z21).map z21EquivProd).IsSubgroup z21LeftSubgroup ∧
      ((SchurRing.conjugateInverse Z21).map z21EquivProd).IsSubgroup z21RightSubgroup := by
    rw [SchurRing.conjugateInverse_def, ← zmodUnitMulAutHom_neg_one 21]
    exact z21AutomorphicUnit_map_subgroups (-1 : (ZMod 21)ˣ)
  have hnd₁ : L₁.Nodup := nodup_flatMap_map z3SchurRings_nodup z7SchurRings_nodup fun _ _ _ _ h ↦
    wedgeProductTrivial_map_injective z21LeftSubgroup z21LeftFactorEquiv z21LeftQuotientEquiv
      (map_injective z21EquivProd.symm h)
  have hnd₂ : L₂.Nodup := nodup_flatMap_map z3SchurRings_nodup z7SchurRings_nodup fun _ _ _ _ h ↦
    (wedgeProductTrivial_map_injective z21RightSubgroup z21RightFactorEquiv z21RightQuotientEquiv
      (map_injective z21EquivProd.symm h)).symm
  have hnd₃ : L₃.Nodup := nodup_flatMap_map z3SchurRings_nodup z7SchurRings_nodup
    fun _ _ _ _ h ↦ z21Prod37_injective h
  have hnd₄ : L₄.Nodup := by
    simp only [L₄, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h ↦ z21Trivial_map_subgroups.1 (h ▸ haut5.1),
        fun h ↦ z21Trivial_map_subgroups.1 (h ▸ hconj.1)⟩, z21AutFiveRing_ne_conjugateInverse⟩
  have hmem₁ : ∀ S ∈ L₁, (S.map z21EquivProd).IsSubgroup z21LeftSubgroup ∧
      ¬ (S.map z21EquivProd).IsSubgroup z21RightSubgroup := fun S hS ↦ by
    obtain ⟨S₃, _, hS'⟩ := List.mem_flatMap.mp hS
    obtain ⟨S₇, _, rfl⟩ := List.mem_map.mp hS'; exact z21Wedge37_map_subgroups S₃ S₇
  have hmem₂ : ∀ S ∈ L₂, ¬ (S.map z21EquivProd).IsSubgroup z21LeftSubgroup ∧
      (S.map z21EquivProd).IsSubgroup z21RightSubgroup := fun S hS ↦ by
    obtain ⟨S₃, _, hS'⟩ := List.mem_flatMap.mp hS
    obtain ⟨S₇, _, rfl⟩ := List.mem_map.mp hS'; exact z21Wedge73_map_subgroups S₇ S₃
  have hmem₃ : ∀ S ∈ L₃, (S.map z21EquivProd).IsSubgroup z21LeftSubgroup ∧
      (S.map z21EquivProd).IsSubgroup z21RightSubgroup := fun S hS ↦ by
    obtain ⟨S₃, _, hS'⟩ := List.mem_flatMap.mp hS; obtain ⟨S₇, _, rfl⟩ := List.mem_map.mp hS'
    rw [z21Prod37_def, SchurRing.map_map_symm]
    exact ⟨SchurRing.isSubgroup_range_inl_prod S₃ S₇, SchurRing.isSubgroup_range_inr_prod S₃ S₇⟩
  have hmem₄ : ∀ T ∈ L₄, ((T.map z21EquivProd).IsSubgroup z21LeftSubgroup ↔
      (T.map z21EquivProd).IsSubgroup z21RightSubgroup) := fun T hT ↦ by
    simp only [L₄, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl
    · exact iff_of_false z21Trivial_map_subgroups.1 z21Trivial_map_subgroups.2
    · exact iff_of_true haut5.1 haut5.2
    · exact iff_of_true hconj.1 hconj.2
  rw [z21SchurRings_def]; change (((L₁ ++ L₂) ++ L₃) ++ L₄).Nodup
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hnd₁, hnd₂, fun S hS₁ T hT₂ hEq ↦ (hmem₂ T hT₂).1 (hEq ▸ (hmem₁ S hS₁).1)⟩,
    hnd₃, fun S hS₁₂ T hT₃ hEq ↦ ?_⟩, hnd₄, fun S hS₁₂₃ T hT₄ hEq ↦ ?_⟩
  · rcases List.mem_append.mp hS₁₂ with hS₁ | hS₂
    · exact (hmem₁ S hS₁).2 (hEq ▸ (hmem₃ T hT₃).2)
    · exact (hmem₂ S hS₂).1 (hEq ▸ (hmem₃ T hT₃).1)
  · rcases List.mem_append.mp hS₁₂₃ with hS₁₂ | hS₃
    · rcases List.mem_append.mp hS₁₂ with hS₁ | hS₂
      · exact (hmem₁ S hS₁).2 (hEq.symm ▸ (hmem₄ T hT₄).mp (hEq ▸ (hmem₁ S hS₁).1))
      · exact (hmem₂ S hS₂).1 (hEq.symm ▸ (hmem₄ T hT₄).mpr (hEq ▸ (hmem₂ S hS₂).2))
    · obtain ⟨S₃, _, hS'⟩ := List.mem_flatMap.mp hS₃; obtain ⟨S₇, _, rfl⟩ := List.mem_map.mp hS'
      simp only [L₄, List.mem_cons, List.not_mem_nil, or_false] at hT₄
      rcases hT₄ with rfl | rfl | rfl
      · exact z21Trivial_map_subgroups.1 (hEq ▸ by
          rw [z21Prod37_def, SchurRing.map_map_symm]
          exact SchurRing.isSubgroup_range_inl_prod S₃ S₇)
      · exact z21Prod37_ne_z21AutFiveRing S₃ S₇ hEq
      · exact z21Prod37_ne_conjugateInverse S₃ S₇ hEq

/-- Every Schur ring over `Multiplicative (ZMod 21)` appears in `z21SchurRings`. -/
theorem mem_z21SchurRings (S : SchurRing (Multiplicative (ZMod 21))) : S ∈ z21SchurRings :=
  mem_list_of_nodup_of_card_eq z21SchurRings_nodup
    (by rw [z21SchurRings_length, ← schurRingCount_def 21, schurRingCount_21]) S

end ZMod21

end Papers.arxiv_2005_06373
