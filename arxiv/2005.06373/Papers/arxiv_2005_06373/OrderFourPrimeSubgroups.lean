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

import PaperLib.GroupTheory.Torsion.PiCoprimeDecomposition
import Mathlib.Data.ZMod.QuotientGroup
import Papers.arxiv_2005_06373.SubgroupCounting

/-!
# Subgroups, Quotients, and Small-Order Schur Rings for Order $4p$

Formalizes the structural prerequisites for Section 4 of Keller, Misseldine,
and Sullivan, *Counting Schur Rings over Cyclic Groups of Semi-prime Order* (`arXiv:2005.06373`):
coset invariance and wedge-product helper lemmas, the complete classification of Schur rings over
$\mathcal{Z}_4$, the subgroup and quotient lattice of $\mathcal{Z}_4 \times \mathcal{Z}_p$ for an
odd prime $p$, and the classification and subring counts of Schur rings over
$\mathcal{Z}_2 \times \mathcal{Z}_p$.

## Main declarations

* `IsCosetInvariant`, `isCosetInvariant_iff`, `isWedgeDecomposable_iff_exists_isCosetInvariant`,
  `isCosetInvariant_wedgeProduct`, `isCosetInvariant_wedgeProductTrivial`,
  `exists_eq_wedgeProduct_of_isCosetInvariant`, `exists_eq_wedgeProductTrivial_of_isCosetInvariant`.
* `eq_trivial_of_card_le_two`, `schurRing_eq_of_card_le_two`.
* `zmod4Subgroup2`, `zmod4Subgroup2Equiv`, `zmod4QuotSubgroup2Equiv`, `subgroup_zmod4_cases`,
  `zmod4Wedge`, `schurRing_zmod4_cases`, `schurRingCount_four`, `zmod4_isSubgroup_two_iff`,
  `natCard_schurRing_zmod4_isSubgroup_two`.
* `sub4pTwo`, `sub4pFour`, `sub4pPrime`, `sub4pTwoPrime`, `subgroup_four_prime_cases`,
  `sub4pTwoEquiv`, `sub4pFourEquiv`, `sub4pPrimeEquiv`, `sub4pTwoPrimeEquiv`,
  `quotSub4pTwoEquiv`, `quotSub4pFourEquiv`, `quotSub4pPrimeEquiv`, `quotSub4pTwoPrimeEquiv`.
* `sub2pPrimeEquiv`, `schurRingCount_two_mul_prime_of_odd`, `schurRing_two_mul_prime_cases`,
  `schurRing_two_mul_prime_isSubgroup_both_iff`, `natCard_schurRing_two_mul_prime_isSubgroup_two`,
  `natCard_schurRing_two_mul_prime_subring_eq`,
  `natCard_schurRing_two_mul_prime_isSubgroup_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (SupercharacterTheory
  quotientSubgroupOfMulEquiv)

private local instance (n : ℕ) [n.AtLeastTwo] : Nontrivial (ZMod n) :=
  ZMod.nontrivial_iff.mpr (Nat.ne_of_gt Nat.AtLeastTwo.one_lt)

section CosetInvarianceAndHelpers

private lemma natCard_zmodMul (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
private lemma zmod2_cases (y : Multiplicative (ZMod 2)) :
    y = 1 ∨ y = Multiplicative.ofAdd (1 : ZMod 2) := by revert y; decide
private lemma zmod4_cases (x : Multiplicative (ZMod 4)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 4) ∨
      x = Multiplicative.ofAdd (2 : ZMod 4) ∨ x = Multiplicative.ofAdd (3 : ZMod 4) := by
  revert x; decide
private lemma zmod4_one_ne_two : (1 : ZMod 4) ≠ 2 := by decide
private lemma ne_bot_of_mem {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (hx : x ∈ H) (h1 : x ≠ 1) : H ≠ ⊥ := fun h ↦ h1 (Subgroup.mem_bot.mp (h ▸ hx))
private lemma ne_top_of_not_mem {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (hx : x ∉ H) : H ≠ ⊤ := fun h ↦ hx (h.symm ▸ Subgroup.mem_top x)
private lemma subgroup_zmod_prime_cases {p : ℕ} [NeZero p] (hp : p.Prime)
    (K : Subgroup (Multiplicative (ZMod p))) : K = ⊥ ∨ K = ⊤ := by
  have hd := K.card_subgroup_dvd_card; rw [natCard_zmodMul p] at hd
  exact ((Nat.dvd_prime hp).mp hd).imp Subgroup.card_eq_one.mp
    fun h ↦ Subgroup.eq_top_of_card_eq K (h.trans (natCard_zmodMul p).symm)

private lemma natCard_split_prop {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x : α // P x} =
      Nat.card {x : α // P x ∧ Q x} + Nat.card {x : α // P x ∧ ¬ Q x} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl (fun x : {a : α // P a} ↦ Q x.1)), Nat.card_sum]
  exact congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q))
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun a ↦ ¬ Q a)))
private lemma natCard_or_of_disjoint {α : Type*} [Finite α] {P Q : α → Prop}
    (h : ∀ x, ¬ (P x ∧ Q x)) :
    Nat.card {x : α // P x ∨ Q x} = Nat.card {x : α // P x} + Nat.card {x : α // Q x} := by
  rw [natCard_split_prop (fun x ↦ P x ∨ Q x) P]
  exact congrArg₂ (· + ·)
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ ⟨fun hx ↦ hx.2, fun hx ↦ ⟨Or.inl hx, hx⟩⟩))
    (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦
      ⟨fun ⟨hpq, hnp⟩ ↦ hpq.resolve_left hnp, fun hq ↦ ⟨Or.inr hq, fun hp ↦ h x ⟨hp, hq⟩⟩⟩))
private lemma forall_of_natCard_subtype_eq {α : Type*} [Finite α] {P : α → Prop}
    (h : Nat.card {x : α // P x} = Nat.card α) (x : α) : P x := by
  by_contra hx
  have h1 : 0 < Nat.card {a : α // ¬ P a} := @Nat.card_pos _ ⟨⟨x, hx⟩⟩ _
  have h2 := natCard_split_prop (fun _ : α ↦ True) P
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial),
    Nat.card_congr (Equiv.subtypeEquivRight (p := fun a ↦ True ∧ P a) fun _ ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩),
    Nat.card_congr (Equiv.subtypeEquivRight (p := fun a ↦ True ∧ ¬ P a) fun _ ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩)] at h2
  omega

/-- Every Schur ring over a finite commutative group of cardinality at most `2` is trivial. -/
theorem eq_trivial_of_card_le_two {G : Type*} [CommGroup G] [Finite G] (hG : Nat.card G ≤ 2)
    (S : SchurRing G) : S = SchurRing.trivial G := by
  apply (schurRingEquivSupercharacterTheory G).injective
  rw [schurRingEquivSupercharacterTheory_trivial]
  exact SupercharacterTheory.eq_coarsest_of_card_le_two hG _
/-- Any two Schur rings over a finite commutative group of cardinality at most `2` coincide. -/
theorem schurRing_eq_of_card_le_two {G : Type*} [CommGroup G] [Finite G] (hG : Nat.card G ≤ 2)
    (S₁ S₂ : SchurRing G) : S₁ = S₂ :=
  (eq_trivial_of_card_le_two hG S₁).trans (eq_trivial_of_card_le_two hG S₂).symm
private lemma subring_congr {G : Type*} [Group G] [Finite G] {S₁ S₂ : SchurRing G} {H : Subgroup G}
    (h1 : S₁.IsSubgroup H) (h2 : S₂.IsSubgroup H) (h : S₁ = S₂) :
    S₁.subring H h1 = S₂.subring H h2 := by subst h; rfl
private lemma quotient_congr {G : Type*} [Group G] [Finite G] {S₁ S₂ : SchurRing G}
    {N : Subgroup G} [N.Normal] (h1 : S₁.IsSubgroup N) (h2 : S₂.IsSubgroup N) (h : S₁ = S₂) :
    S₁.quotient N h1 = S₂.quotient N h2 := by subst h; rfl
theorem wedgeProduct_congr {G : Type*} [CommGroup G] [Finite G] (U : SchurSection G)
    {S₁ S₂ : SchurRing U.upper} {T₁ T₂ : SchurRing (G ⧸ U.lower)} {hL₁ hL₂ hU₁ hU₂ hc₁ hc₂}
    (hS : S₁ = S₂) (hT : T₁ = T₂) :
    SchurRing.wedgeProduct U S₁ T₁ hL₁ hU₁ hc₁ =
      SchurRing.wedgeProduct U S₂ T₂ hL₂ hU₂ hc₂ := by
  subst hS hT; rfl
theorem wedgeProduct_quotient_eq {G : Type*} [CommGroup G] [Finite G] (U : SchurSection G)
    {S₁ S₂ : SchurRing U.upper} {T₁ T₂ : SchurRing (G ⧸ U.lower)} {hL₁ hL₂ hU₁ hU₂ hc₁ hc₂}
    (h : SchurRing.wedgeProduct U S₁ T₁ hL₁ hU₁ hc₁ =
      SchurRing.wedgeProduct U S₂ T₂ hL₂ hU₂ hc₂) : T₁ = T₂ := by
  rw [← SchurRing.quotient_lower_wedgeProduct U S₁ T₁ hL₁ hU₁ hc₁,
    ← SchurRing.quotient_lower_wedgeProduct U S₂ T₂ hL₂ hU₂ hc₂]
  exact quotient_congr _ _ h
theorem wedgeProduct_subring_eq {G : Type*} [CommGroup G] [Finite G] (U : SchurSection G)
    {S₁ S₂ : SchurRing U.upper} {T₁ T₂ : SchurRing (G ⧸ U.lower)} {hL₁ hL₂ hU₁ hU₂ hc₁ hc₂}
    (h : SchurRing.wedgeProduct U S₁ T₁ hL₁ hU₁ hc₁ =
      SchurRing.wedgeProduct U S₂ T₂ hL₂ hU₂ hc₂) : S₁ = S₂ := by
  rw [← SchurRing.subring_upper_wedgeProduct U S₁ T₁ hL₁ hU₁ hc₁,
    ← SchurRing.subring_upper_wedgeProduct U S₂ T₂ hL₂ hU₂ hc₂]
  exact subring_congr _ _ h
theorem wedgeProductTrivial_quotient_eq {G : Type*} [CommGroup G] [Finite G] {H : Subgroup G}
    {S₁ S₂ : SchurRing H} {T₁ T₂ : SchurRing (G ⧸ H)}
    (h : SchurRing.wedgeProductTrivial H S₁ T₁ = SchurRing.wedgeProductTrivial H S₂ T₂) :
    T₁ = T₂ := by
  rw [← SchurRing.quotient_wedgeProductTrivial H S₁ T₁,
    ← SchurRing.quotient_wedgeProductTrivial H S₂ T₂]
  exact quotient_congr _ _ h
theorem wedgeProductTrivial_subring_eq {G : Type*} [CommGroup G] [Finite G] {H : Subgroup G}
    {S₁ S₂ : SchurRing H} {T₁ T₂ : SchurRing (G ⧸ H)}
    (h : SchurRing.wedgeProductTrivial H S₁ T₁ = SchurRing.wedgeProductTrivial H S₂ T₂) :
    S₁ = S₂ := by
  rw [← SchurRing.subring_wedgeProductTrivial H S₁ T₁,
    ← SchurRing.subring_wedgeProductTrivial H S₂ T₂]
  exact subring_congr _ _ h
theorem isSubgroup_discrete {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    (SchurRing.discrete G).IsSubgroup H := by
  rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset, SchurRing.discrete_classes]
  rintro _ ⟨g, rfl⟩ ⟨_, rfl, hx⟩ _ rfl; exact hx
theorem map_discrete {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) : (SchurRing.discrete G₁).map e = SchurRing.discrete G₂ := by
  apply SchurRing.ext_classes; ext C
  rw [SchurRing.mem_map_classes_iff, SchurRing.discrete_classes, SchurRing.discrete_classes]
  exact ⟨fun ⟨_, ⟨g, rfl⟩, hC⟩ ↦ ⟨e g, by simpa using hC⟩,
    fun ⟨g, hg⟩ ↦ ⟨{e.symm g}, ⟨e.symm g, rfl⟩, by simpa using hg⟩⟩
theorem map_trivial {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) : (SchurRing.trivial G₁).map e = SchurRing.trivial G₂ := by
  apply SchurRing.ext_classes; ext C; rw [SchurRing.mem_map_classes_iff]
  by_cases h1 : Nontrivial G₁
  · have : Nontrivial G₂ := e.injective.nontrivial
    have h1' : (e : G₁ → G₂) '' ({1} : Set G₁) = {1} := by simp
    have hc' : (e : G₁ → G₂) '' ({1} : Set G₁)ᶜ = ({1} : Set G₂)ᶜ := by
      rw [Set.image_compl_eq e.bijective, h1']
    rw [SchurRing.trivial_classes_of_nontrivial, SchurRing.trivial_classes_of_nontrivial]
    simp [h1', hc', eq_comm]
  · have : Subsingleton G₁ := not_nontrivial_iff_subsingleton.mp h1
    have : Subsingleton G₂ := e.symm.injective.subsingleton
    rw [SchurRing.trivial_classes_of_subsingleton, SchurRing.trivial_classes_of_subsingleton]
    simp [eq_comm]
theorem not_isSubgroup_trivial {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) : ¬ (SchurRing.trivial G).IsSubgroup H := fun h ↦
  ((SchurRing.isPrimitive_iff _).mp (SchurRing.isPrimitive_trivial G) H h).elim hbot htop
theorem isSubgroup_subgroupOf_subring {G : Type*} [Group G] [Finite G] {S : SchurRing G}
    {K H : Subgroup G} (hK : S.IsSubgroup K) (hH : S.IsSubgroup H) :
    (S.subring H hH).IsSubgroup (K.subgroupOf H) := by
  rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset]
  rintro C hC ⟨x, hxC, hxK⟩ y hyC; rw [SchurRing.subring_classes, Set.mem_ofPred_eq] at hC
  exact SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hK _ hC
    ⟨x.1, ⟨x, hxC, rfl⟩, hxK⟩ ⟨y, hyC, rfl⟩
theorem isSubgroup_of_subring_isSubgroup {G : Type*} [Group G] [Finite G] {S : SchurRing G}
    {K H : Subgroup G} (hKH : K ≤ H) (hH : S.IsSubgroup H)
    (hK : (S.subring H hH).IsSubgroup (K.subgroupOf H)) : S.IsSubgroup K := by
  rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset]
  rintro C hC ⟨x, hxC, hxK⟩ y hyC
  have hCH : C ⊆ (H : Set G) :=
    SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hH C hC ⟨x, hxC, hKH hxK⟩
  have hC' : ((Subtype.val : H → G) ⁻¹' C) ∈ (S.subring H hH).classes :=
    (SchurRing.subring_classes_eq_preimage S H hH).symm ▸ ⟨C, ⟨hC, hCH⟩, rfl⟩
  exact SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hK _ hC'
    ⟨⟨x, hCH hxC⟩, hxC, hxK⟩ (show ⟨y, hCH hyC⟩ ∈ (Subtype.val : H → G) ⁻¹' C from hyC)
theorem isSubgroup_map_subring {G H' : Type*} [Group G] [Finite G] [Group H'] [Finite H']
    {S : SchurRing G} {K H : Subgroup G} {K' : Subgroup H'} (hK : S.IsSubgroup K)
    (hH : S.IsSubgroup H) (e : H ≃* H') (he : (K.subgroupOf H).map (e : H →* H') = K') :
    ((S.subring H hH).map e).IsSubgroup K' :=
  he ▸ (SchurRing.isSubgroup_map_iff e _ _).mpr (isSubgroup_subgroupOf_subring hK hH)
theorem isSubgroup_of_map_subring {G H' : Type*} [Group G] [Finite G] [Group H'] [Finite H']
    {S : SchurRing G} {K H : Subgroup G} {K' : Subgroup H'} (hKH : K ≤ H) (hH : S.IsSubgroup H)
    (e : H ≃* H') (he : (K.subgroupOf H).map (e : H →* H') = K')
    (h : ((S.subring H hH).map e).IsSubgroup K') : S.IsSubgroup K :=
  isSubgroup_of_subring_isSubgroup hKH hH ((SchurRing.isSubgroup_map_iff e _ _).mp (he.symm ▸ h))

/-- A Schur ring `S` over a finite commutative group `G` is **coset-invariant** on `(K, H)` if
both `K` and `H` are `S`-subgroups and every `S`-class not contained in `H` is invariant under
multiplication by elements of `K`. -/
def IsCosetInvariant {G : Type*} [CommGroup G] [Finite G] (S : SchurRing G)
    (K H : Subgroup G) : Prop :=
  S.IsSubgroup K ∧ S.IsSubgroup H ∧
    ∀ C ∈ S.classes, ¬ C ⊆ (H : Set G) → ∀ x ∈ C, ∀ k ∈ K, x * k ∈ C

theorem isCosetInvariant_iff {G : Type*} [CommGroup G] [Finite G] (S : SchurRing G)
    (K H : Subgroup G) :
    IsCosetInvariant S K H ↔ S.IsSubgroup K ∧ S.IsSubgroup H ∧
      ∀ C ∈ S.classes, ¬ C ⊆ (H : Set G) → ∀ x ∈ C, ∀ k ∈ K, x * k ∈ C := Iff.rfl
theorem IsCosetInvariant.isSubgroup_left {G : Type*} [CommGroup G] [Finite G]
    {S : SchurRing G} {K H : Subgroup G} (h : IsCosetInvariant S K H) : S.IsSubgroup K := h.1
theorem IsCosetInvariant.isSubgroup_right {G : Type*} [CommGroup G] [Finite G]
    {S : SchurRing G} {K H : Subgroup G} (h : IsCosetInvariant S K H) : S.IsSubgroup H := h.2.1
theorem IsCosetInvariant.mul_mem {G : Type*} [CommGroup G] [Finite G]
    {S : SchurRing G} {K H : Subgroup G} (h : IsCosetInvariant S K H)
    {C : Set G} (hC : C ∈ S.classes) (hnot : ¬ C ⊆ (H : Set G))
    {x : G} (hx : x ∈ C) {k : G} (hk : k ∈ K) : x * k ∈ C :=
  h.2.2 C hC hnot x hx k hk

/-- Reformulation of `SchurRing.isWedgeDecomposable_iff_isSubgroup` via `IsCosetInvariant`. -/
theorem isWedgeDecomposable_iff_exists_isCosetInvariant {G : Type*} [CommGroup G] [Finite G]
    (S : SchurRing G) :
    S.IsWedgeDecomposable ↔
      ∃ K H : Subgroup G, K ≤ H ∧ K ≠ ⊥ ∧ H ≠ ⊤ ∧ IsCosetInvariant S K H := by
  rw [SchurRing.isWedgeDecomposable_iff_isSubgroup]; simp only [isCosetInvariant_iff]

theorem isCosetInvariant_mono_left {G : Type*} [CommGroup G] [Finite G] {S : SchurRing G}
    {K K' H : Subgroup G} (hKK' : K ≤ K') (hK : S.IsSubgroup K) (h : IsCosetInvariant S K' H) :
    IsCosetInvariant S K H :=
  ⟨hK, h.2.1, fun C hC hnot x hx k hk ↦ h.2.2 C hC hnot x hx k (hKK' hk)⟩
theorem not_isSubgroup_of_isCosetInvariant {G : Type*} [CommGroup G] [Finite G]
    {S : SchurRing G} {K H L : Subgroup G} (h : IsCosetInvariant S K H)
    {x k : G} (hxL : x ∈ L) (hxH : x ∉ H) (hkK : k ∈ K) (hxkL : x * k ∉ L) :
    ¬ S.IsSubgroup L := fun hL ↦ by
  obtain ⟨C, ⟨hC, hxC⟩, _⟩ := S.isPartition_classes.2 x
  exact hxkL (SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hL C hC ⟨x, hxC, hxL⟩
    (h.2.2 C hC (fun hsub ↦ hxH (hsub hxC)) x hxC k hkK))

/-- Any wedge product on a section `U` is coset-invariant on `(U.lower, U.upper)`. -/
theorem isCosetInvariant_wedgeProduct {G : Type*} [CommGroup G] [Finite G]
    (U : SchurSection G) (S₀ : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S₀.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat : have := U.normal_lower
      (S₀.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT) :
    IsCosetInvariant (SchurRing.wedgeProduct U S₀ T hLS hUT hcompat) U.lower U.upper := by
  refine ⟨SchurRing.isSubgroup_lower_wedgeProduct U S₀ T hLS hUT hcompat,
    SchurRing.isSubgroup_upper_wedgeProduct U S₀ T hLS hUT hcompat, fun C hC hnot x hx k hk ↦ ?_⟩
  rcases (SchurRing.mem_wedgeProduct_classes_iff U S₀ T hLS hUT hcompat).mp hC with
    ⟨_, _, rfl⟩ | ⟨L, _, _, rfl⟩
  · exact False.elim (hnot fun _ ⟨m, _, hm⟩ ↦ hm ▸ m.2)
  · simpa only [Set.mem_preimage, map_mul, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff k).mpr hk, mul_one] using hx

/-- Any trivial-section wedge product on `H` is coset-invariant on `(H, H)`. -/
theorem isCosetInvariant_wedgeProductTrivial {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (S₀ : SchurRing H) (T : SchurRing (G ⧸ H)) :
    IsCosetInvariant (SchurRing.wedgeProductTrivial H S₀ T) H H := by
  refine ⟨SchurRing.isSubgroup_wedgeProductTrivial H S₀ T,
    SchurRing.isSubgroup_wedgeProductTrivial H S₀ T, fun C hC hnot x hx k hk ↦ ?_⟩
  rcases (SchurRing.mem_wedgeProductTrivial_classes_iff H S₀ T).mp hC with
    ⟨_, _, rfl⟩ | ⟨L, _, _, rfl⟩
  · exact False.elim (hnot fun _ ⟨m, _, hm⟩ ↦ hm ▸ m.2)
  · simpa only [Set.mem_preimage, map_mul, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff k).mpr hk, mul_one] using hx

/-- A Schur ring coset-invariant on a section `U` decomposes as a wedge product on `U`. -/
theorem exists_eq_wedgeProduct_of_isCosetInvariant {G : Type*} [CommGroup G] [Finite G]
    {S : SchurRing G} (U : SchurSection G) (h : IsCosetInvariant S U.lower U.upper) :
    ∃ (S₀ : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
      (hLS : S₀.IsSubgroup (U.lower.subgroupOf U.upper))
      (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
      (hcompat : have := U.normal_lower
        (S₀.quotient (U.lower.subgroupOf U.upper) hLS).map
            (quotientSubgroupOfMulEquiv U.lower U.upper) =
          T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT),
      S = SchurRing.wedgeProduct U S₀ T hLS hUT hcompat := by
  obtain ⟨𝒮, 𝒬, _, hNS, hMQ, hcompat, hEq⟩ :=
    (SupercharacterTheory.exists_eq_deltaProduct_iff
      (schurRingEquivSupercharacterTheory G S) U.le).mpr
      ⟨(isSubgroup_iff_isSupernormal S U.lower).mp h.1,
        (isSubgroup_iff_isSupernormal S U.upper).mp h.2.1, by
        rw [schurRingEquivSupercharacterTheory_superclasses]; exact h.2.2⟩
  refine ⟨(schurRingEquivSupercharacterTheory U.upper).symm 𝒮,
    (schurRingEquivSupercharacterTheory (G ⧸ U.lower)).symm 𝒬,
    by rw [isSubgroup_iff_isSupernormal, Equiv.apply_symm_apply]; exact hNS,
    by rw [isSubgroup_iff_isSupernormal, Equiv.apply_symm_apply]; exact hMQ,
    (schurRingEquivSupercharacterTheory _).injective (by
      simpa only [schurRingEquivSupercharacterTheory_map,
        schurRingEquivSupercharacterTheory_quotient, schurRingEquivSupercharacterTheory_subring,
        Equiv.apply_symm_apply] using hcompat),
    (schurRingEquivSupercharacterTheory G).injective (by
      rw [hEq]; apply SupercharacterTheory.ext_superclasses
      simp [schurRingEquivSupercharacterTheory_superclasses, SchurRing.wedgeProduct_classes,
        SupercharacterTheory.deltaProduct_superclasses,
        schurRingEquivSupercharacterTheory_symm_classes])⟩

/-- A Schur ring coset-invariant on `(H, H)` decomposes as a trivial-section wedge product
on `H`. -/
theorem exists_eq_wedgeProductTrivial_of_isCosetInvariant {G : Type*} [CommGroup G] [Finite G]
    {S : SchurRing G} {H : Subgroup G} (h : IsCosetInvariant S H H) :
    ∃ (S₀ : SchurRing H) (T : SchurRing (G ⧸ H)),
      S = SchurRing.wedgeProductTrivial H S₀ T := by
  obtain ⟨𝒮, 𝒬, _, _, _, _, hEq⟩ := (SupercharacterTheory.exists_eq_deltaProduct_iff
    (schurRingEquivSupercharacterTheory G S) (le_refl H)).mpr
    ⟨(isSubgroup_iff_isSupernormal S H).mp h.1, (isSubgroup_iff_isSupernormal S H).mp h.2.1, by
      rw [schurRingEquivSupercharacterTheory_superclasses]; exact h.2.2⟩
  exact ⟨(schurRingEquivSupercharacterTheory H).symm 𝒮,
    (schurRingEquivSupercharacterTheory (G ⧸ H)).symm 𝒬,
    (schurRingEquivSupercharacterTheory G).injective (by
      rw [hEq, SupercharacterTheory.deltaProduct_self_eq_starProduct,
        SchurRing.wedgeProductTrivial_eq_of_supercharacter,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply])⟩

theorem isCosetInvariant_of_subring {G : Type*} [CommGroup G] [Finite G]
    {S : SchurRing G} {K H : Subgroup G} (hKH : K ≤ H) (h : IsCosetInvariant S K H)
    (hsub : IsCosetInvariant (S.subring H h.isSubgroup_right) (K.subgroupOf H) (K.subgroupOf H)) :
    IsCosetInvariant S K K := by
  refine ⟨h.1, h.1, fun C hC hnotK x hxC k hkK ↦ ?_⟩
  by_cases hCH : C ⊆ (H : Set G)
  · have hC' : ((Subtype.val : H → G) ⁻¹' C) ∈ (S.subring H h.2.1).classes :=
      (SchurRing.subring_classes_eq_preimage S H h.2.1).symm ▸ ⟨C, ⟨hC, hCH⟩, rfl⟩
    exact hsub.2.2 _ hC' (fun hle ↦ hnotK fun y hyC ↦
      hle (show ⟨y, hCH hyC⟩ ∈ (Subtype.val : H → G) ⁻¹' C from hyC))
      ⟨x, hCH hxC⟩ hxC ⟨k, hKH hkK⟩ hkK
  · exact h.2.2 C hC hCH x hxC k hkK
theorem isCosetInvariant_map_iff {G₁ G₂ : Type*} [CommGroup G₁] [Finite G₁]
    [CommGroup G₂] [Finite G₂] (e : G₁ ≃* G₂) (S : SchurRing G₁) (K H : Subgroup G₁) :
    IsCosetInvariant (S.map e) (K.map (e : G₁ →* G₂)) (H.map (e : G₁ →* G₂)) ↔
      IsCosetInvariant S K H := by
  rw [isCosetInvariant_iff, isCosetInvariant_iff, SchurRing.isSubgroup_map_iff,
    SchurRing.isSubgroup_map_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h C hC hnot x hx k hk ↦ ?_,
    fun h D hD hnot x' hx' k' hk' ↦ ?_⟩
  · have hnot' : ¬ e '' C ⊆ ((H.map (e : G₁ →* G₂) : Subgroup G₂) : Set G₂) := fun hsub ↦
      hnot fun y hy ↦ by obtain ⟨z, hzH, hze⟩ := hsub ⟨y, hy, rfl⟩; exact e.injective hze ▸ hzH
    obtain ⟨w, hwC, hwe⟩ := h (e '' C) ((SchurRing.mem_map_classes_iff e S).mpr ⟨C, hC, rfl⟩)
      hnot' (e x) ⟨x, hx, rfl⟩ (e k) ⟨k, hk, rfl⟩
    rw [← map_mul] at hwe; exact e.injective hwe ▸ hwC
  · obtain ⟨C, hC, rfl⟩ := (SchurRing.mem_map_classes_iff e S).mp hD
    obtain ⟨x, hx, rfl⟩ := hx'; obtain ⟨k, hk, rfl⟩ := hk'
    exact ⟨x * k, h C hC (fun hsub ↦ hnot fun _ ⟨y, hy, hyEq⟩ ↦ ⟨y, hsub hy, hyEq⟩) x hx k hk,
      map_mul e x k⟩
theorem isCosetInvariant_of_map_subring {G H' : Type*} [CommGroup G] [Finite G]
    [CommGroup H'] [Finite H'] {S : SchurRing G} {K H : Subgroup G} {K' : Subgroup H'}
    (hKH : K ≤ H) (hci : IsCosetInvariant S K H) (e : H ≃* H')
    (he : (K.subgroupOf H).map (e : H →* H') = K')
    (h : IsCosetInvariant ((S.subring H hci.isSubgroup_right).map e) K' K') :
    IsCosetInvariant S K K :=
  isCosetInvariant_of_subring hKH hci ((isCosetInvariant_map_iff e _ _ _).mp (by rwa [he]))

private def topProdBotEquiv (A B : Type*) [Group A] [Group B] :
    ((Subgroup.prod (⊤ : Subgroup A) (⊥ : Subgroup B) : Subgroup (A × B))) ≃* A :=
  ⟨⟨fun x ↦ x.1.1, fun a ↦ ⟨(a, 1), Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, rfl⟩⟩,
    fun x ↦ Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp (Subgroup.mem_prod.mp x.2).2).symm),
    fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private def botProdTopEquiv (A B : Type*) [Group A] [Group B] :
    ((Subgroup.prod (⊥ : Subgroup A) (⊤ : Subgroup B) : Subgroup (A × B))) ≃* B :=
  ⟨⟨fun x ↦ x.1.2, fun b ↦ ⟨(1, b), Subgroup.mem_prod.mpr ⟨rfl, Subgroup.mem_top _⟩⟩,
    fun x ↦ Subtype.ext (Prod.ext (Subgroup.mem_bot.mp (Subgroup.mem_prod.mp x.2).1).symm rfl),
    fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private noncomputable def quotTopProdBotEquiv (A B : Type*) [CommGroup A] [CommGroup B] :
    ((A × B) ⧸ Subgroup.prod (⊤ : Subgroup A) (⊥ : Subgroup B)) ≃* B :=
  MulEquiv.ofBijective (QuotientGroup.lift _ (MonoidHom.snd A B) fun _ hx ↦
      Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hx).2)
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨⟨_, b₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨⟨_, b₂⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [QuotientGroup.eq, Subgroup.mem_prod, Subgroup.mem_bot]
      exact ⟨Subgroup.mem_top _, by change b₁ = b₂ at hq; simp [hq]⟩,
     fun b ↦ ⟨QuotientGroup.mk (1, b), rfl⟩⟩
private noncomputable def quotBotProdTopEquiv (A B : Type*) [CommGroup A] [CommGroup B] :
    ((A × B) ⧸ Subgroup.prod (⊥ : Subgroup A) (⊤ : Subgroup B)) ≃* A :=
  MulEquiv.ofBijective (QuotientGroup.lift _ (MonoidHom.fst A B) fun _ hx ↦
      Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hx).1)
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨⟨a₁, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨⟨a₂, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [QuotientGroup.eq, Subgroup.mem_prod, Subgroup.mem_bot]
      exact ⟨by change a₁ = a₂ at hq; simp [hq], Subgroup.mem_top _⟩,
     fun a ↦ ⟨QuotientGroup.mk (a, 1), rfl⟩⟩

theorem isSubgroup_top_prod_bot_prod {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (S₁ : SchurRing A) (S₂ : SchurRing B) :
    (S₁.prod S₂).IsSubgroup (Subgroup.prod (⊤ : Subgroup A) (⊥ : Subgroup B)) := by
  rw [show Subgroup.prod (⊤ : Subgroup A) (⊥ : Subgroup B) = MonoidHom.range (MonoidHom.inl A B)
    by ext ⟨a, b⟩; simp [MonoidHom.mem_range, Subgroup.mem_prod, Subgroup.mem_bot, eq_comm]]
  exact SchurRing.isSubgroup_range_inl_prod S₁ S₂
theorem isSubgroup_bot_prod_top_prod {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (S₁ : SchurRing A) (S₂ : SchurRing B) :
    (S₁.prod S₂).IsSubgroup (Subgroup.prod (⊥ : Subgroup A) (⊤ : Subgroup B)) := by
  rw [show Subgroup.prod (⊥ : Subgroup A) (⊤ : Subgroup B) = MonoidHom.range (MonoidHom.inr A B)
    by ext ⟨a, b⟩; simp [MonoidHom.mem_range, Subgroup.mem_prod, Subgroup.mem_bot, eq_comm]]
  exact SchurRing.isSubgroup_range_inr_prod S₁ S₂

private lemma subring_bot_prod_top_prod {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (S₁ : SchurRing A) (S₂ : SchurRing B)
    (h : (S₁.prod S₂).IsSubgroup (Subgroup.prod (⊥ : Subgroup A) (⊤ : Subgroup B))) :
    ((S₁.prod S₂).subring _ h).map (botProdTopEquiv A B) = S₂ := by
  apply SchurRing.ext_classes; ext C; rw [SchurRing.mem_map_classes_iff]
  simp_rw [SchurRing.subring_classes, Set.mem_ofPred_eq, SchurRing.mem_prod_classes_iff]
  constructor
  · rintro ⟨K, ⟨C₁, hC₁, C₂, hC₂, hEq⟩, hKC⟩; subst hKC
    obtain ⟨m, hmK⟩ := ((S₁.prod S₂).subring _ h).nonempty_of_mem_classes (by
      rw [SchurRing.subring_classes, Set.mem_ofPred_eq, SchurRing.mem_prod_classes_iff]
      exact ⟨C₁, hC₁, C₂, hC₂, hEq⟩)
    have hC₁1 : C₁ = {1} := S₁.eq_of_mem_classes_of_mem hC₁ S₁.singleton_one_mem_classes
      ((Subgroup.mem_bot.mp (Subgroup.mem_prod.mp m.2).1) ▸ (hEq ▸ ⟨m, hmK, rfl⟩ : _ ∈ C₁ ×ˢ C₂).1)
      rfl
    suffices botProdTopEquiv A B '' K = C₂ by rwa [this]
    ext b
    refine ⟨fun ⟨x, hxK, hxb⟩ ↦ hxb ▸ (hEq ▸ ⟨x, hxK, rfl⟩ : x.1 ∈ C₁ ×ˢ C₂).2, fun hb ↦ ?_⟩
    obtain ⟨x, hxK, hx⟩ := show ((1 : A), b) ∈ Subtype.val '' K by rw [hEq, hC₁1]; exact ⟨rfl, hb⟩
    exact ⟨x, hxK, congrArg Prod.snd hx⟩
  · intro hC
    refine ⟨(botProdTopEquiv A B).symm '' C, ⟨{1}, S₁.singleton_one_mem_classes, C, hC, ?_⟩, by
      rw [Set.image_image]; simp⟩
    ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hab⟩ ↦ by
        have hab' : ((1 : A), y) = (a, b) := hab
        rcases Prod.mk.inj hab' with ⟨rfl, rfl⟩; exact ⟨rfl, hy⟩,
      fun ⟨ha, hb⟩ ↦ ⟨(botProdTopEquiv A B).symm b, ⟨b, hb, rfl⟩, Prod.ext ha.symm rfl⟩⟩

end CosetInvarianceAndHelpers

section ZMod4SchurRings

private lemma natCard_mulAut_zmod4 : Nat.card (MulAut (Multiplicative (ZMod 4))) = 2 := by
  have e : MulAut (Multiplicative (ZMod 4)) ≃* (ZMod 4)ˣ :=
    (MulAutMultiplicative (ZMod 4)).trans (ZMod.AddAutEquivUnits 4).toMultiplicative
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide

/-- The unique order-2 subgroup of `Multiplicative (ZMod 4)`, generated by
`Multiplicative.ofAdd (2 : ZMod 4)`. -/
def zmod4Subgroup2 : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
theorem zmod4Subgroup2_def :
    zmod4Subgroup2 = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := (rfl)
@[simp]
theorem mem_zmod4Subgroup2_iff (x : Multiplicative (ZMod 4)) :
    x ∈ zmod4Subgroup2 ↔ x = 1 ∨ x = Multiplicative.ofAdd (2 : ZMod 4) := by
  rw [zmod4Subgroup2_def, Subgroup.mem_zpowers_iff]
  have hsq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩) (fun h2 ↦ ⟨1, by simp [h2]⟩)⟩
  subst hk; rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact Or.inl (by rw [← two_mul, zpow_mul, hsq, one_zpow])
  · exact Or.inr (by rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one])
theorem zmod4Subgroup2_ne_bot : zmod4Subgroup2 ≠ ⊥ :=
  ne_bot_of_mem ((mem_zmod4Subgroup2_iff _).mpr (Or.inr rfl)) (by decide)
theorem zmod4Subgroup2_ne_top : zmod4Subgroup2 ≠ ⊤ :=
  ne_top_of_not_mem (by simp [zmod4_one_ne_two] : Multiplicative.ofAdd (1 : ZMod 4) ∉ _)

/-- Canonical isomorphism `zmod4Subgroup2 ≃* Multiplicative (ZMod 2)`. -/
def zmod4Subgroup2Equiv : zmod4Subgroup2 ≃* Multiplicative (ZMod 2) where
  toFun x := if x.1 = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  invFun y := if y = 1 then 1 else
    ⟨Multiplicative.ofAdd (2 : ZMod 4), (mem_zmod4Subgroup2_iff _).mpr (Or.inr rfl)⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
    have h2 : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 := by decide
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    rcases (mem_zmod4Subgroup2_iff x).mp hx with rfl | rfl <;> simp [h2, h1])
  right_inv y := by rcases zmod2_cases y with rfl | rfl <;> decide
  map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    have h2 : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 := by decide
    have h22 : (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1 := by decide
    have h11 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
    rcases (mem_zmod4Subgroup2_iff x).mp hx with rfl | rfl <;>
      rcases (mem_zmod4Subgroup2_iff y).mp hy with rfl | rfl <;>
      simp [h2, ← sq, h22, h11]

theorem natCard_zmod4Subgroup2 : Nat.card zmod4Subgroup2 = 2 := by
  rw [Nat.card_congr zmod4Subgroup2Equiv.toEquiv, natCard_zmodMul 2]

/-- Canonical quotient isomorphism
`(Multiplicative (ZMod 4) ⧸ zmod4Subgroup2) ≃* Multiplicative (ZMod 2)`. -/
noncomputable def zmod4QuotSubgroup2Equiv :
    (Multiplicative (ZMod 4) ⧸ zmod4Subgroup2) ≃* Multiplicative (ZMod 2) := by
  let f : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2))
  refine MulEquiv.ofBijective (QuotientGroup.lift zmod4Subgroup2 f fun x hx ↦ by
      rcases (mem_zmod4Subgroup2_iff x).mp hx with rfl | rfl <;> decide)
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      change f x₁ = f x₂ at hq
      rw [QuotientGroup.eq, mem_zmod4Subgroup2_iff]; revert x₁ x₂ hq; decide,
     fun y ↦ by rcases zmod2_cases y with rfl | rfl
                exacts [⟨QuotientGroup.mk 1, map_one _⟩,
                  ⟨QuotientGroup.mk (Multiplicative.ofAdd (1 : ZMod 4)), rfl⟩]⟩
@[simp]
theorem zmod4QuotSubgroup2Equiv_mk (x : Multiplicative (ZMod 4)) :
    zmod4QuotSubgroup2Equiv (QuotientGroup.mk x) =
      Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) x.toAdd) := (rfl)

/-- The only subgroups of `Multiplicative (ZMod 4)` are `⊥`, `zmod4Subgroup2`, and `⊤`. -/
theorem subgroup_zmod4_cases (K : Subgroup (Multiplicative (ZMod 4))) :
    K = ⊥ ∨ K = zmod4Subgroup2 ∨ K = ⊤ := by
  have hdvd : Nat.card K ∣ 2 ^ 2 := by
    have h := K.card_subgroup_dvd_card; rwa [natCard_zmodMul 4] at h
  obtain ⟨k, hk, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  interval_cases k
  · exact Or.inl (Subgroup.card_eq_one.mp hcard)
  · refine Or.inr (Or.inl (Subgroup.eq_of_le_of_card_ge (fun x hx ↦ ?_)
      (by rw [hcard, natCard_zmod4Subgroup2]; rfl)))
    have hx2 : x ^ 2 = 1 := congrArg Subtype.val (hcard ▸ (pow_card_eq_one' (x := (⟨x, hx⟩ : K))))
    rw [mem_zmod4Subgroup2_iff]; rcases zmod4_cases x with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, absurd hx2 (by decide), Or.inr rfl, absurd hx2 (by decide)]
  · exact Or.inr (Or.inr (Subgroup.eq_top_of_card_eq K (hcard.trans (natCard_zmodMul 4).symm)))

/-- The wedge Schur ring $\mathcal{Z}_2 \wedge \mathcal{Z}_2 = \mathcal{Z}_4^{\pm}$ over
`Multiplicative (ZMod 4)`. -/
def zmod4Wedge : SchurRing (Multiplicative (ZMod 4)) :=
  SchurRing.conjugateInverse (Multiplicative (ZMod 4))
theorem zmod4Wedge_def : zmod4Wedge = SchurRing.conjugateInverse (Multiplicative (ZMod 4)) := (rfl)

theorem zmod4Wedge_classes :
    zmod4Wedge.classes =
      {{(1 : Multiplicative (ZMod 4))}, {Multiplicative.ofAdd (2 : ZMod 4)},
        {Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)}} := by
  rw [zmod4Wedge_def, SchurRing.conjugateInverse_classes]
  ext C; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, ?_⟩
  · subst hg; rcases zmod4_cases g with rfl | rfl | rfl | rfl
    exacts [Or.inl (by ext x; simp), Or.inr (Or.inr (by ext x; revert x; decide)),
      Or.inr (Or.inl (by ext x; revert x; decide)), Or.inr (Or.inr (by ext x; revert x; decide))]
  · rintro (rfl | rfl | rfl)
    exacts [⟨1, by ext x; simp⟩, ⟨Multiplicative.ofAdd (2 : ZMod 4), by ext x; revert x; decide⟩,
      ⟨Multiplicative.ofAdd (1 : ZMod 4), by ext x; revert x; decide⟩]

/-- `zmod4Wedge` is coset-invariant on `(zmod4Subgroup2, zmod4Subgroup2)`. -/
theorem zmod4Wedge_isCosetInvariant_two :
    IsCosetInvariant zmod4Wedge zmod4Subgroup2 zmod4Subgroup2 := by
  have hsub : zmod4Wedge.IsSubgroup zmod4Subgroup2 := by
    rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset, zmod4Wedge_classes]
    rintro C (rfl | rfl | rfl) ⟨x, hxC, hx2⟩ y hyC
    exacts [(mem_zmod4Subgroup2_iff y).mpr (Or.inl hyC),
      (mem_zmod4Subgroup2_iff y).mpr (Or.inr hyC),
      by rcases hxC with rfl | rfl
         · simp [zmod4_one_ne_two] at hx2
         · simp [show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide] at hx2]
  refine ⟨hsub, hsub, fun C hC hnot x hx k hk ↦ ?_⟩
  rw [zmod4Wedge_classes] at hC; rcases hC with rfl | rfl | rfl
  exacts [False.elim (hnot fun y hy ↦ (mem_zmod4Subgroup2_iff y).mpr (Or.inl hy)),
    False.elim (hnot fun y hy ↦ (mem_zmod4Subgroup2_iff y).mpr (Or.inr hy)),
    by rcases hx with rfl | rfl <;> rcases (mem_zmod4Subgroup2_iff k).mp hk with rfl | rfl <;>
       decide]

theorem zmod4Wedge_isWedgeDecomposable : zmod4Wedge.IsWedgeDecomposable :=
  (isWedgeDecomposable_iff_exists_isCosetInvariant zmod4Wedge).mpr
    ⟨zmod4Subgroup2, zmod4Subgroup2, le_rfl, zmod4Subgroup2_ne_bot, zmod4Subgroup2_ne_top,
      zmod4Wedge_isCosetInvariant_two⟩
theorem zmod4Wedge_eq_automorphic_top :
    zmod4Wedge = SchurRing.automorphic (⊤ : Subgroup (MulAut (Multiplicative (ZMod 4)))) := by
  rw [zmod4Wedge_def, SchurRing.conjugateInverse_def]; congr 1
  have hdvd : Nat.card (Subgroup.zpowers (MulEquiv.inv (Multiplicative (ZMod 4)))) ∣ 2 := by
    rw [← natCard_mulAut_zmod4]; exact Subgroup.card_subgroup_dvd_card _
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd (DFunLike.congr_fun (Subgroup.mem_bot.mp (Subgroup.card_eq_one.mp h1 ▸
      Subgroup.mem_zpowers _)) (Multiplicative.ofAdd (1 : ZMod 4))) (by decide)
  · exact Subgroup.eq_top_of_card_eq _ (h2.trans natCard_mulAut_zmod4.symm)
/-- Classification of Schur rings over $\mathcal{Z}_4$. -/
theorem schurRing_zmod4_cases (S : SchurRing (Multiplicative (ZMod 4))) :
    S = SchurRing.trivial (Multiplicative (ZMod 4)) ∨ S = zmod4Wedge ∨
      S = SchurRing.discrete (Multiplicative (ZMod 4)) := by
  by_cases htriv : S = SchurRing.trivial (Multiplicative (ZMod 4))
  · exact Or.inl htriv
  · rcases S.cyclic_classification_of_ne_trivial htriv with haut | hprod | hwedge
    · obtain ⟨H, rfl⟩ := (SchurRing.isAutomorphismOrbit_iff S).mp haut
      have hdvd : Nat.card H ∣ 2 := by rw [← natCard_mulAut_zmod4]; exact H.card_subgroup_dvd_card
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact Or.inr (Or.inr (by
          rw [Subgroup.card_eq_one.mp h1, SchurRing.automorphic_bot_eq_discrete]))
      · exact Or.inr (Or.inl (by
          rw [Subgroup.eq_top_of_card_eq H (h2.trans natCard_mulAut_zmod4.symm),
            zmod4Wedge_eq_automorphic_top]))
    · have hp2 : IsPGroup 2 (Multiplicative (ZMod 4)) :=
        IsPGroup.of_card (n := 2) (by rw [natCard_zmodMul 4]; norm_num)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact absurd ((SchurRing.isNontrivialDirectProduct_iff_supercharacter S).mp hprod)
        (SupercharacterTheory.not_isNontrivialDirectProduct_of_isCyclic_of_isPGroup hp2 _)
    · obtain ⟨K, H, hKH, hK_bot, hH_top, hci⟩ :=
        (isWedgeDecomposable_iff_exists_isCosetInvariant S).mp hwedge
      have hK : K = zmod4Subgroup2 := (subgroup_zmod4_cases K).elim (fun h ↦ absurd h hK_bot)
        (fun h ↦ h.resolve_right fun htop ↦ hH_top (top_unique (htop ▸ hKH)))
      have hH : H = zmod4Subgroup2 := (subgroup_zmod4_cases H).elim
        (fun h ↦ absurd (le_bot_iff.mp (h ▸ hKH)) hK_bot) (fun h ↦ h.resolve_right hH_top)
      subst hK hH
      obtain ⟨S₀, T₀, rfl⟩ := exists_eq_wedgeProductTrivial_of_isCosetInvariant hci
      obtain ⟨S₁, T₁, hW⟩ :=
        exists_eq_wedgeProductTrivial_of_isCosetInvariant zmod4Wedge_isCosetInvariant_two
      have hQ : Nat.card (Multiplicative (ZMod 4) ⧸ zmod4Subgroup2) = 2 := by
        rw [Nat.card_congr zmod4QuotSubgroup2Equiv.toEquiv, natCard_zmodMul 2]
      exact Or.inr (Or.inl (by
        rw [hW, schurRing_eq_of_card_le_two (by rw [natCard_zmod4Subgroup2]) S₀ S₁,
          schurRing_eq_of_card_le_two (by rw [hQ]) T₀ T₁]))
theorem trivial_ne_zmod4Wedge :
    SchurRing.trivial (Multiplicative (ZMod 4)) ≠ zmod4Wedge := fun h ↦
  not_isSubgroup_trivial zmod4Subgroup2_ne_bot zmod4Subgroup2_ne_top
    (h ▸ zmod4Wedge_isCosetInvariant_two.1)
theorem trivial_ne_discrete_zmod4 :
    SchurRing.trivial (Multiplicative (ZMod 4)) ≠ SchurRing.discrete (Multiplicative (ZMod 4)) :=
  fun h ↦ not_isSubgroup_trivial zmod4Subgroup2_ne_bot zmod4Subgroup2_ne_top
    (h ▸ isSubgroup_discrete zmod4Subgroup2)
theorem zmod4Wedge_ne_discrete :
    zmod4Wedge ≠ SchurRing.discrete (Multiplicative (ZMod 4)) := fun h ↦ by
  have hmem : ({Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)} :
      Set (Multiplicative (ZMod 4))) ∈ (SchurRing.discrete (Multiplicative (ZMod 4))).classes := by
    rw [← h, zmod4Wedge_classes]; exact Or.inr (Or.inr rfl)
  rw [SchurRing.discrete_classes] at hmem; obtain ⟨g, hg⟩ := hmem; dsimp only at hg
  have h1 : Multiplicative.ofAdd (1 : ZMod 4) = g :=
    Set.mem_singleton_iff.mp (by rw [hg]; exact Or.inl rfl)
  have h3 : Multiplicative.ofAdd (3 : ZMod 4) = g :=
    Set.mem_singleton_iff.mp (by rw [hg]; exact Or.inr rfl)
  exact absurd (h1.trans h3.symm) (by decide)
/-- There are exactly `3` Schur rings over $\mathcal{Z}_4$: $\Omega(4) = 3$. -/
theorem schurRingCount_four : schurRingCount 4 = 3 := by
  rw [schurRingCount_def 4]
  let f : Fin 3 → SchurRing (Multiplicative (ZMod 4)) :=
    ![SchurRing.trivial _, zmod4Wedge, SchurRing.discrete _]
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [f, trivial_ne_zmod4Wedge, trivial_ne_zmod4Wedge.symm,
        trivial_ne_discrete_zmod4, trivial_ne_discrete_zmod4.symm, zmod4Wedge_ne_discrete,
        zmod4Wedge_ne_discrete.symm] at hij ⊢,
     fun S ↦ by rcases schurRing_zmod4_cases S with rfl | rfl | rfl
                exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩), Nat.card_fin]
theorem zmod4_isSubgroup_two_iff (S : SchurRing (Multiplicative (ZMod 4))) :
    S.IsSubgroup zmod4Subgroup2 ↔
      S = zmod4Wedge ∨ S = SchurRing.discrete (Multiplicative (ZMod 4)) := by
  rcases schurRing_zmod4_cases S with rfl | rfl | rfl
  exacts [⟨fun h ↦ absurd h (not_isSubgroup_trivial zmod4Subgroup2_ne_bot zmod4Subgroup2_ne_top),
      fun h ↦ h.elim (fun h1 ↦ absurd h1 trivial_ne_zmod4Wedge)
        (fun h2 ↦ absurd h2 trivial_ne_discrete_zmod4)⟩,
    ⟨fun _ ↦ Or.inl rfl, fun _ ↦ zmod4Wedge_isCosetInvariant_two.1⟩,
    ⟨fun _ ↦ Or.inr rfl, fun _ ↦ isSubgroup_discrete zmod4Subgroup2⟩]
/-- Exactly `2` Schur rings over $\mathcal{Z}_4$ have `zmod4Subgroup2` as an `S`-subgroup. -/
theorem natCard_schurRing_zmod4_isSubgroup_two :
    Nat.card {S : SchurRing (Multiplicative (ZMod 4)) // S.IsSubgroup zmod4Subgroup2} = 2 := by
  let f : Fin 2 → {S : SchurRing (Multiplicative (ZMod 4)) // S.IsSubgroup zmod4Subgroup2} :=
    ![⟨zmod4Wedge, zmod4Wedge_isCosetInvariant_two.1⟩,
      ⟨SchurRing.discrete _, isSubgroup_discrete zmod4Subgroup2⟩]
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, zmod4Wedge_ne_discrete, zmod4Wedge_ne_discrete.symm] at hij ⊢,
     fun ⟨S, hS⟩ ↦ by rcases (zmod4_isSubgroup_two_iff S).mp hS with rfl | rfl
                      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩), Nat.card_fin]

end ZMod4SchurRings

section FourPrimeSubgroups

/-- The order-2 subgroup of `Multiplicative (ZMod 4) × Multiplicative (ZMod p)`. -/
def sub4pTwo (p : ℕ) : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod p)) :=
  Subgroup.prod zmod4Subgroup2 ⊥
/-- The order-4 subgroup of `Multiplicative (ZMod 4) × Multiplicative (ZMod p)`. -/
def sub4pFour (p : ℕ) : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod p)) :=
  Subgroup.prod ⊤ ⊥
/-- The order-`p` subgroup of `Multiplicative (ZMod 4) × Multiplicative (ZMod p)`. -/
def sub4pPrime (p : ℕ) : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod p)) :=
  Subgroup.prod ⊥ ⊤
/-- The order-`2p` subgroup of `Multiplicative (ZMod 4) × Multiplicative (ZMod p)`. -/
def sub4pTwoPrime (p : ℕ) : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod p)) :=
  Subgroup.prod zmod4Subgroup2 ⊤

theorem sub4pTwo_def (p : ℕ) : sub4pTwo p = Subgroup.prod zmod4Subgroup2 ⊥ := (rfl)
theorem sub4pFour_def (p : ℕ) : sub4pFour p = Subgroup.prod ⊤ ⊥ := (rfl)
theorem sub4pPrime_def (p : ℕ) : sub4pPrime p = Subgroup.prod ⊥ ⊤ := (rfl)
theorem sub4pTwoPrime_def (p : ℕ) : sub4pTwoPrime p = Subgroup.prod zmod4Subgroup2 ⊤ := (rfl)

@[simp]
theorem mem_sub4pTwo_iff {p : ℕ} (x : Multiplicative (ZMod 4) × Multiplicative (ZMod p)) :
    x ∈ sub4pTwo p ↔ x.1 ∈ zmod4Subgroup2 ∧ x.2 = 1 := by
  rw [sub4pTwo_def, Subgroup.mem_prod, Subgroup.mem_bot]
@[simp]
theorem mem_sub4pFour_iff {p : ℕ} (x : Multiplicative (ZMod 4) × Multiplicative (ZMod p)) :
    x ∈ sub4pFour p ↔ x.2 = 1 := by rw [sub4pFour_def, Subgroup.mem_prod, Subgroup.mem_bot]; simp
@[simp]
theorem mem_sub4pPrime_iff {p : ℕ} (x : Multiplicative (ZMod 4) × Multiplicative (ZMod p)) :
    x ∈ sub4pPrime p ↔ x.1 = 1 := by rw [sub4pPrime_def, Subgroup.mem_prod, Subgroup.mem_bot]; simp
@[simp]
theorem mem_sub4pTwoPrime_iff {p : ℕ} (x : Multiplicative (ZMod 4) × Multiplicative (ZMod p)) :
    x ∈ sub4pTwoPrime p ↔ x.1 ∈ zmod4Subgroup2 := by rw [sub4pTwoPrime_def, Subgroup.mem_prod]; simp

theorem sub4pTwo_le_four (p : ℕ) : sub4pTwo p ≤ sub4pFour p :=
  fun _ hx ↦ (mem_sub4pFour_iff _).mpr ((mem_sub4pTwo_iff _).mp hx).2
theorem sub4pTwo_le_twoPrime (p : ℕ) : sub4pTwo p ≤ sub4pTwoPrime p :=
  fun _ hx ↦ (mem_sub4pTwoPrime_iff _).mpr ((mem_sub4pTwo_iff _).mp hx).1
theorem sub4pPrime_le_twoPrime (p : ℕ) : sub4pPrime p ≤ sub4pTwoPrime p :=
  fun _ hx ↦ (mem_sub4pTwoPrime_iff _).mpr (((mem_sub4pPrime_iff _).mp hx).symm ▸
    zmod4Subgroup2.one_mem)

/-- Complete classification of the `6` subgroups of
`Multiplicative (ZMod 4) × Multiplicative (ZMod p)` for an odd prime `p`. -/
theorem subgroup_four_prime_cases {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (K : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod p))) :
    K = ⊥ ∨ K = sub4pTwo p ∨ K = sub4pFour p ∨ K = sub4pPrime p ∨ K = sub4pTwoPrime p ∨ K = ⊤ := by
  have hcop : Nat.Coprime (Nat.card (Multiplicative (ZMod 4)))
      (Nat.card (Multiplicative (ZMod p))) := by
    rw [natCard_zmodMul 4, natCard_zmodMul p]
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left 2
  have hdecomp := (areCoprimeMulTorsion_of_natCoprime_card hcop).eq_prod_map K
  rcases subgroup_zmod4_cases (K.map (MonoidHom.fst _ _)) with h1 | h1 | h1 <;>
    rcases subgroup_zmod_prime_cases hp (K.map (MonoidHom.snd _ _)) with h2 | h2 <;>
    (rw [hdecomp, h1, h2]; simp [sub4pTwo_def, sub4pFour_def, sub4pPrime_def, sub4pTwoPrime_def])

/-- Canonical isomorphism `sub4pTwo p ≃* Multiplicative (ZMod 2)`. -/
def sub4pTwoEquiv (p : ℕ) : sub4pTwo p ≃* Multiplicative (ZMod 2) :=
  ⟨⟨fun x ↦ zmod4Subgroup2Equiv ⟨x.1.1, ((mem_sub4pTwo_iff x.1).mp x.2).1⟩,
    fun y ↦ ⟨((zmod4Subgroup2Equiv.symm y : Multiplicative (ZMod 4)), 1),
      (mem_sub4pTwo_iff _).mpr ⟨(zmod4Subgroup2Equiv.symm y).2, rfl⟩⟩,
    fun x ↦ Subtype.ext (Prod.ext (congrArg Subtype.val (zmod4Subgroup2Equiv.symm_apply_apply
      ⟨x.1.1, ((mem_sub4pTwo_iff x.1).mp x.2).1⟩)) ((mem_sub4pTwo_iff x.1).mp x.2).2.symm),
    fun y ↦ zmod4Subgroup2Equiv.apply_symm_apply y⟩,
   fun x y ↦ map_mul zmod4Subgroup2Equiv ⟨x.1.1, ((mem_sub4pTwo_iff x.1).mp x.2).1⟩
     ⟨y.1.1, ((mem_sub4pTwo_iff y.1).mp y.2).1⟩⟩
@[simp]
theorem sub4pTwoEquiv_apply (p : ℕ) (x : sub4pTwo p) :
    sub4pTwoEquiv p x = zmod4Subgroup2Equiv ⟨x.1.1, ((mem_sub4pTwo_iff x.1).mp x.2).1⟩ := (rfl)
/-- Canonical isomorphism `sub4pFour p ≃* Multiplicative (ZMod 4)`. -/
def sub4pFourEquiv (p : ℕ) : sub4pFour p ≃* Multiplicative (ZMod 4) :=
  topProdBotEquiv (Multiplicative (ZMod 4)) (Multiplicative (ZMod p))
@[simp]
theorem sub4pFourEquiv_apply (p : ℕ) (x : sub4pFour p) : sub4pFourEquiv p x = x.1.1 := (rfl)
/-- Canonical isomorphism `sub4pPrime p ≃* Multiplicative (ZMod p)`. -/
def sub4pPrimeEquiv (p : ℕ) : sub4pPrime p ≃* Multiplicative (ZMod p) :=
  botProdTopEquiv (Multiplicative (ZMod 4)) (Multiplicative (ZMod p))
@[simp]
theorem sub4pPrimeEquiv_apply (p : ℕ) (x : sub4pPrime p) : sub4pPrimeEquiv p x = x.1.2 := (rfl)
/-- Canonical isomorphism
`sub4pTwoPrime p ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod p)`. -/
def sub4pTwoPrimeEquiv (p : ℕ) :
    sub4pTwoPrime p ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod p) :=
  ⟨⟨fun x ↦ (zmod4Subgroup2Equiv ⟨x.1.1, (mem_sub4pTwoPrime_iff x.1).mp x.2⟩, x.1.2),
    fun y ↦ ⟨((zmod4Subgroup2Equiv.symm y.1 : Multiplicative (ZMod 4)), y.2),
      (mem_sub4pTwoPrime_iff _).mpr (zmod4Subgroup2Equiv.symm y.1).2⟩,
    fun x ↦ Subtype.ext (Prod.ext (congrArg Subtype.val (zmod4Subgroup2Equiv.symm_apply_apply
      ⟨x.1.1, (mem_sub4pTwoPrime_iff x.1).mp x.2⟩)) rfl),
    fun y ↦ Prod.ext (zmod4Subgroup2Equiv.apply_symm_apply y.1) rfl⟩,
   fun x y ↦ Prod.ext (map_mul zmod4Subgroup2Equiv
     ⟨x.1.1, (mem_sub4pTwoPrime_iff x.1).mp x.2⟩ ⟨y.1.1, (mem_sub4pTwoPrime_iff y.1).mp y.2⟩) rfl⟩
@[simp]
theorem sub4pTwoPrimeEquiv_apply (p : ℕ) (x : sub4pTwoPrime p) :
    sub4pTwoPrimeEquiv p x =
      (zmod4Subgroup2Equiv ⟨x.1.1, (mem_sub4pTwoPrime_iff x.1).mp x.2⟩, x.1.2) := (rfl)
@[simp]
theorem sub4pTwoPrimeEquiv_symm_apply (p : ℕ)
    (y : Multiplicative (ZMod 2) × Multiplicative (ZMod p)) :
    (sub4pTwoPrimeEquiv p).symm y =
      ⟨((zmod4Subgroup2Equiv.symm y.1 : Multiplicative (ZMod 4)), y.2),
        (mem_sub4pTwoPrime_iff _).mpr (zmod4Subgroup2Equiv.symm y.1).2⟩ := (rfl)

/-- Canonical quotient isomorphism modulo `sub4pTwo p`. -/
noncomputable def quotSub4pTwoEquiv (p : ℕ) :
    ((Multiplicative (ZMod 4) × Multiplicative (ZMod p)) ⧸ sub4pTwo p) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod p) :=
  MulEquiv.ofBijective (QuotientGroup.lift (sub4pTwo p)
      ((zmod4QuotSubgroup2Equiv.toMonoidHom.comp (QuotientGroup.mk' zmod4Subgroup2)).prodMap
        (MonoidHom.id _)) fun ⟨a, b⟩ hx ↦ by
      obtain ⟨ha, rfl⟩ := (mem_sub4pTwo_iff (a, b)).mp hx; refine Prod.ext ?_ rfl
      change zmod4QuotSubgroup2Equiv (QuotientGroup.mk a) = 1
      rw [(QuotientGroup.eq_one_iff a).mpr ha, map_one])
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
      have h1 : zmod4QuotSubgroup2Equiv (QuotientGroup.mk a₁) =
          zmod4QuotSubgroup2Equiv (QuotientGroup.mk a₂) := (Prod.ext_iff.mp hq).1
      have h2 : b₁ = b₂ := (Prod.ext_iff.mp hq).2
      rw [QuotientGroup.eq, mem_sub4pTwo_iff]
      exact ⟨QuotientGroup.eq.mp (zmod4QuotSubgroup2Equiv.injective h1), by simp [h2]⟩,
     fun ⟨u, b⟩ ↦ by
      obtain ⟨q, rfl⟩ := zmod4QuotSubgroup2Equiv.surjective u
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk (a, b), rfl⟩⟩
@[simp]
theorem quotSub4pTwoEquiv_mk (p : ℕ) (a : Multiplicative (ZMod 4)) (b : Multiplicative (ZMod p)) :
    quotSub4pTwoEquiv p (QuotientGroup.mk (a, b)) =
      (zmod4QuotSubgroup2Equiv (QuotientGroup.mk a), b) := (rfl)
/-- Canonical quotient isomorphism modulo `sub4pFour p`. -/
noncomputable def quotSub4pFourEquiv (p : ℕ) :
    ((Multiplicative (ZMod 4) × Multiplicative (ZMod p)) ⧸ sub4pFour p) ≃*
      Multiplicative (ZMod p) :=
  quotTopProdBotEquiv (Multiplicative (ZMod 4)) (Multiplicative (ZMod p))
@[simp]
theorem quotSub4pFourEquiv_mk (p : ℕ) (a : Multiplicative (ZMod 4)) (b : Multiplicative (ZMod p)) :
    quotSub4pFourEquiv p (QuotientGroup.mk (a, b)) = b := (rfl)
/-- Canonical quotient isomorphism modulo `sub4pPrime p`. -/
noncomputable def quotSub4pPrimeEquiv (p : ℕ) :
    ((Multiplicative (ZMod 4) × Multiplicative (ZMod p)) ⧸ sub4pPrime p) ≃*
      Multiplicative (ZMod 4) :=
  quotBotProdTopEquiv (Multiplicative (ZMod 4)) (Multiplicative (ZMod p))
@[simp]
theorem quotSub4pPrimeEquiv_mk (p : ℕ) (a : Multiplicative (ZMod 4)) (b : Multiplicative (ZMod p)) :
    quotSub4pPrimeEquiv p (QuotientGroup.mk (a, b)) = a := (rfl)
/-- Canonical quotient isomorphism modulo `sub4pTwoPrime p`. -/
noncomputable def quotSub4pTwoPrimeEquiv (p : ℕ) :
    ((Multiplicative (ZMod 4) × Multiplicative (ZMod p)) ⧸ sub4pTwoPrime p) ≃*
      Multiplicative (ZMod 2) :=
  MulEquiv.ofBijective (QuotientGroup.lift (sub4pTwoPrime p)
      (zmod4QuotSubgroup2Equiv.toMonoidHom.comp
        ((QuotientGroup.mk' zmod4Subgroup2).comp (MonoidHom.fst _ _))) fun x hx ↦ by
      change zmod4QuotSubgroup2Equiv (QuotientGroup.mk x.1) = 1
      rw [(QuotientGroup.eq_one_iff x.1).mpr ((mem_sub4pTwoPrime_iff x).mp hx), map_one])
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨⟨a₁, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨⟨a₂, _⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [QuotientGroup.eq, mem_sub4pTwoPrime_iff]
      exact QuotientGroup.eq.mp (zmod4QuotSubgroup2Equiv.injective hq),
     fun u ↦ by
      obtain ⟨q, rfl⟩ := zmod4QuotSubgroup2Equiv.surjective u
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk (a, 1), rfl⟩⟩
@[simp]
theorem quotSub4pTwoPrimeEquiv_mk (p : ℕ) (a : Multiplicative (ZMod 4))
    (b : Multiplicative (ZMod p)) :
    quotSub4pTwoPrimeEquiv p (QuotientGroup.mk (a, b)) =
      zmod4QuotSubgroup2Equiv (QuotientGroup.mk a) := (rfl)

end FourPrimeSubgroups

section TwoPrimeSchurRings

private abbrev G2p (p : ℕ) := Multiplicative (ZMod 2) × Multiplicative (ZMod p)
private abbrev H2p_two (p : ℕ) : Subgroup (G2p p) := Subgroup.prod ⊤ ⊥
private abbrev H2p_prime (p : ℕ) : Subgroup (G2p p) := Subgroup.prod ⊥ ⊤

/-- Canonical isomorphism `Subgroup.prod ⊥ ⊤ ≃* Multiplicative (ZMod p)` inside
`Multiplicative (ZMod 2) × Multiplicative (ZMod p)`. -/
def sub2pPrimeEquiv (p : ℕ) :
    (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2)))
      (⊤ : Subgroup (Multiplicative (ZMod p)))) ≃* Multiplicative (ZMod p) :=
  botProdTopEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod p))
@[simp]
theorem sub2pPrimeEquiv_apply (p : ℕ)
    (x : Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2)))
      (⊤ : Subgroup (Multiplicative (ZMod p)))) : sub2pPrimeEquiv p x = x.1.2 := (rfl)

/-- For an odd prime `p`, $\Omega(2p) = 3\Omega(p) + 1$. -/
theorem schurRingCount_two_mul_prime_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    schurRingCount (2 * p) = 3 * schurRingCount p + 1 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have h2 : schurRingCount 2 = 1 := by rw [schurRingCount_prime 2 Nat.prime_two]; decide
  have hu2 : ∀ u : (ZMod 2)ˣ, u = 1 := fun u ↦ Units.ext (by
    rcases zmod2_cases (Multiplicative.ofAdd u.val) with h | h
    · exact absurd (by simpa [show u.val = 0 from h] using u.mul_inv) (zero_ne_one (α := ZMod 2))
    · exact h)
  let e_u : (ZMod 2)ˣ × (ZMod p)ˣ ≃* (ZMod p)ˣ :=
    ⟨⟨Prod.snd, fun v ↦ (1, v), fun ⟨u, _⟩ ↦ Prod.ext (hu2 u).symm rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩
  let e_aut : MulAut (Multiplicative (ZMod (2 * p))) ≃* MulAut (Multiplicative (ZMod p)) :=
    (MulAutMultiplicative (ZMod (2 * p))).trans <|
      (ZMod.AddAutEquivUnits (2 * p)).toMultiplicative.trans <|
        (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans <|
          MulEquiv.prodUnits.trans <|
            e_u.trans <| (ZMod.AddAutEquivUnits p).toMultiplicative.symm.trans
              (MulAutMultiplicative (ZMod p)).symm
  have haut : Nat.card (Subgroup (MulAut (Multiplicative (ZMod (2 * p))))) = schurRingCount p := by
    let eS : Subgroup (MulAut (Multiplicative (ZMod (2 * p)))) ≃
        Subgroup (MulAut (Multiplicative (ZMod p))) :=
      ⟨fun H ↦ H.map e_aut.toMonoidHom, fun K ↦ K.comap e_aut.toMonoidHom, fun H ↦ by ext x; simp,
        fun K ↦ by ext y; simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
                   exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
                     fun hy ↦ ⟨e_aut.symm y, by simpa using hy, e_aut.apply_symm_apply y⟩⟩⟩
    rw [Nat.card_congr eS, natCard_subgroup_mulAut_prime p hp, schurRingCount_prime p hp]
  rw [schurRingCount_semiprime_intermediate Nat.prime_two hp hp2.symm, haut, h2]; ring

theorem not_isSubgroup_two_trivial_two_mul_prime {p : ℕ} [NeZero p] (hp : p.Prime) :
    ¬ (SchurRing.trivial (Multiplicative (ZMod 2) × Multiplicative (ZMod p))).IsSubgroup
        (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥) := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  exact not_isSubgroup_trivial
    (ne_bot_of_mem (x := (Multiplicative.ofAdd (1 : ZMod 2), 1)) (by simp [Subgroup.mem_prod])
      (by simp)) (ne_top_of_not_mem (x := (1, b₀)) (by simp [Subgroup.mem_prod, hb₀]))
theorem not_isSubgroup_prime_trivial_two_mul_prime {p : ℕ} [NeZero p] (hp : p.Prime) :
    ¬ (SchurRing.trivial (Multiplicative (ZMod 2) × Multiplicative (ZMod p))).IsSubgroup
        (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) ⊤) := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  exact not_isSubgroup_trivial
    (ne_bot_of_mem (x := (1, b₀)) (by simp [Subgroup.mem_prod]) (by simp [hb₀]))
    (ne_top_of_not_mem (x := (Multiplicative.ofAdd (1 : ZMod 2), 1)) (by simp [Subgroup.mem_prod]))
theorem not_isSubgroup_prime_of_isCosetInvariant_two {p : ℕ} [NeZero p] (hp : p.Prime)
    {T : SchurRing (Multiplicative (ZMod 2) × Multiplicative (ZMod p))}
    (h : IsCosetInvariant T (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥)
      (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥)) :
    ¬ T.IsSubgroup (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) ⊤) := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  exact not_isSubgroup_of_isCosetInvariant h (L := H2p_prime p) (x := (1, b₀))
    (k := (Multiplicative.ofAdd (1 : ZMod 2), 1)) (by simp [Subgroup.mem_prod])
    (by simp [Subgroup.mem_prod, hb₀]) (by simp [Subgroup.mem_prod]) (by simp [Subgroup.mem_prod])
theorem not_isSubgroup_two_of_isCosetInvariant_prime {p : ℕ} [NeZero p] (hp : p.Prime)
    {T : SchurRing (Multiplicative (ZMod 2) × Multiplicative (ZMod p))}
    (h : IsCosetInvariant T (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) ⊤)
      (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) ⊤)) :
    ¬ T.IsSubgroup (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥) := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  exact not_isSubgroup_of_isCosetInvariant h (L := H2p_two p)
    (x := (Multiplicative.ofAdd (1 : ZMod 2), 1)) (k := (1, b₀)) (by simp [Subgroup.mem_prod])
    (by simp [Subgroup.mem_prod]) (by simp [Subgroup.mem_prod]) (by simp [Subgroup.mem_prod, hb₀])
theorem trivial_prod_injective {p : ℕ} [NeZero p] :
    Function.Injective (fun S' : SchurRing (Multiplicative (ZMod p)) ↦
      (SchurRing.trivial (Multiplicative (ZMod 2))).prod S') := fun S₁ S₂ hEq ↦ by
  have h1 := isSubgroup_bot_prod_top_prod (SchurRing.trivial (Multiplicative (ZMod 2))) S₁
  have h2 := isSubgroup_bot_prod_top_prod (SchurRing.trivial (Multiplicative (ZMod 2))) S₂
  rw [← subring_bot_prod_top_prod _ S₁ h1, ← subring_bot_prod_top_prod _ S₂ h2,
    subring_congr h1 h2 hEq]
private def P2pProd (p : ℕ) [NeZero p] (T : SchurRing (G2p p)) : Prop :=
  ∃ S' : SchurRing (Multiplicative (ZMod p)), T = (SchurRing.trivial _).prod S'
private def P2pW2 (p : ℕ) [NeZero p] (T : SchurRing (G2p p)) : Prop :=
  ∃ Q : SchurRing (G2p p ⧸ H2p_two p),
    T = SchurRing.wedgeProductTrivial (H2p_two p) (SchurRing.trivial _) Q
private def P2pWp (p : ℕ) [NeZero p] (T : SchurRing (G2p p)) : Prop :=
  ∃ S₀ : SchurRing (H2p_prime p),
    T = SchurRing.wedgeProductTrivial (H2p_prime p) S₀ (SchurRing.trivial _)
private lemma natCard_P2pProd {p : ℕ} [NeZero p] :
    Nat.card {T : SchurRing (G2p p) // P2pProd p T} = schurRingCount p := by
  rw [← Nat.card_congr (Equiv.ofBijective
    (fun S' ↦ (⟨(SchurRing.trivial _).prod S', S', rfl⟩ : {T : SchurRing (G2p p) // P2pProd p T}))
    ⟨fun _ _ h ↦ trivial_prod_injective (Subtype.ext_iff.mp h), fun ⟨_, S', rfl⟩ ↦ ⟨S', rfl⟩⟩),
    schurRingCount_def p]
private lemma natCard_P2pW2 {p : ℕ} [NeZero p] :
    Nat.card {T : SchurRing (G2p p) // P2pW2 p T} = schurRingCount p := by
  rw [← Nat.card_congr (Equiv.ofBijective
    (fun Q ↦ (⟨SchurRing.wedgeProductTrivial (H2p_two p) (SchurRing.trivial _) Q, Q, rfl⟩ :
      {T : SchurRing (G2p p) // P2pW2 p T}))
    ⟨fun _ _ h ↦ wedgeProductTrivial_quotient_eq (Subtype.ext_iff.mp h),
      fun ⟨_, Q, rfl⟩ ↦ ⟨Q, rfl⟩⟩),
    natCard_schurRing_eq_of_mulEquiv (quotTopProdBotEquiv _ _), schurRingCount_def p]
private lemma natCard_P2pWp {p : ℕ} [NeZero p] :
    Nat.card {T : SchurRing (G2p p) // P2pWp p T} = schurRingCount p := by
  rw [← Nat.card_congr (Equiv.ofBijective
    (fun S₀ ↦ (⟨SchurRing.wedgeProductTrivial (H2p_prime p) S₀ (SchurRing.trivial _), S₀, rfl⟩ :
      {T : SchurRing (G2p p) // P2pWp p T}))
    ⟨fun _ _ h ↦ wedgeProductTrivial_subring_eq (Subtype.ext_iff.mp h),
      fun ⟨_, S₀, rfl⟩ ↦ ⟨S₀, rfl⟩⟩),
    natCard_schurRing_eq_of_mulEquiv (botProdTopEquiv _ _), schurRingCount_def p]

/-- Complete four-family classification of Schur rings over $\mathcal{Z}_2 \times \mathcal{Z}_p$
for an odd prime `p`: trivial, direct product, wedge over $\mathcal{Z}_2$, or wedge over
$\mathcal{Z}_p$. -/
theorem schurRing_two_mul_prime_cases {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (T : SchurRing (Multiplicative (ZMod 2) × Multiplicative (ZMod p))) :
    T = SchurRing.trivial _ ∨
      (∃ S' : SchurRing (Multiplicative (ZMod p)),
        T = (SchurRing.trivial (Multiplicative (ZMod 2))).prod S') ∨
      (∃ Q : SchurRing ((Multiplicative (ZMod 2) × Multiplicative (ZMod p)) ⧸
          Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))
            (⊥ : Subgroup (Multiplicative (ZMod p)))),
        T = SchurRing.wedgeProductTrivial
          (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))
            (⊥ : Subgroup (Multiplicative (ZMod p)))) (SchurRing.trivial _) Q) ∨
      (∃ S₀ : SchurRing (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2)))
          (⊤ : Subgroup (Multiplicative (ZMod p)))),
        T = SchurRing.wedgeProductTrivial
          (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2)))
            (⊤ : Subgroup (Multiplicative (ZMod p)))) S₀ (SchurRing.trivial _)) := by
  change T = SchurRing.trivial _ ∨ P2pProd p T ∨ P2pW2 p T ∨ P2pWp p T
  have hd0 : ∀ R, ¬ (R = SchurRing.trivial _ ∧ (P2pProd p R ∨ P2pW2 p R ∨ P2pWp p R)) := by
    rintro _ ⟨rfl, ⟨S', h⟩ | ⟨Q, h⟩ | ⟨S₀, h⟩⟩
    exacts [not_isSubgroup_two_trivial_two_mul_prime hp
        (h.symm ▸ isSubgroup_top_prod_bot_prod _ S'),
      not_isSubgroup_two_trivial_two_mul_prime hp
        (h.symm ▸ SchurRing.isSubgroup_wedgeProductTrivial _ _ Q),
      not_isSubgroup_prime_trivial_two_mul_prime hp
        (h.symm ▸ SchurRing.isSubgroup_wedgeProductTrivial _ S₀ _)]
  have hd1 : ∀ R, ¬ (P2pProd p R ∧ (P2pW2 p R ∨ P2pWp p R)) := by
    rintro _ ⟨⟨S', rfl⟩, ⟨Q, h⟩ | ⟨S₀, h⟩⟩
    exacts [not_isSubgroup_prime_of_isCosetInvariant_two hp
        (isCosetInvariant_wedgeProductTrivial _ _ Q) (h ▸ isSubgroup_bot_prod_top_prod _ S'),
      not_isSubgroup_two_of_isCosetInvariant_prime hp
        (isCosetInvariant_wedgeProductTrivial _ S₀ _) (h ▸ isSubgroup_top_prod_bot_prod _ S')]
  have hd2 : ∀ R, ¬ (P2pW2 p R ∧ P2pWp p R) := fun _ ⟨⟨Q, hQ⟩, ⟨S₀, hS⟩⟩ ↦
    not_isSubgroup_two_of_isCosetInvariant_prime hp (isCosetInvariant_wedgeProductTrivial _ S₀ _)
      ((hQ.symm.trans hS) ▸ SchurRing.isSubgroup_wedgeProductTrivial _ _ Q)
  have : Unique {R : SchurRing (G2p p) // R = SchurRing.trivial _} :=
    ⟨⟨⟨SchurRing.trivial _, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  have hcyc : IsCyclic (G2p p) := Group.isCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, by
    rw [natCard_zmodMul 2, natCard_zmodMul p]
    exact (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm⟩
  refine forall_of_natCard_subtype_eq
    (P := fun R ↦ R = SchurRing.trivial _ ∨ P2pProd p R ∨ P2pW2 p R ∨ P2pWp p R) ?_ T
  rw [natCard_or_of_disjoint hd0, natCard_or_of_disjoint hd1, natCard_or_of_disjoint hd2,
    Nat.card_unique, natCard_P2pProd, natCard_P2pW2, natCard_P2pWp, natCard_schurRing_of_isCyclic,
    Nat.card_prod, natCard_zmodMul 2, natCard_zmodMul p,
    schurRingCount_two_mul_prime_of_odd hp hp2]; ring

/-- A Schur ring over $\mathcal{Z}_2 \times \mathcal{Z}_p$ (`p` odd prime) contains both
$\mathcal{Z}_2$ and $\mathcal{Z}_p$ as subgroups if and only if it is a direct product
`(SchurRing.trivial _).prod S'`. -/
theorem schurRing_two_mul_prime_isSubgroup_both_iff {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2)
    (T : SchurRing (Multiplicative (ZMod 2) × Multiplicative (ZMod p))) :
    T.IsSubgroup (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥) ∧
      T.IsSubgroup (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) ⊤) ↔
      ∃ S' : SchurRing (Multiplicative (ZMod p)),
        T = (SchurRing.trivial (Multiplicative (ZMod 2))).prod S' := by
  constructor
  · rintro ⟨h2, hp'⟩
    rcases schurRing_two_mul_prime_cases hp hp2 T with rfl | hprod | ⟨Q, rfl⟩ | ⟨S₀, rfl⟩
    exacts [absurd h2 (not_isSubgroup_two_trivial_two_mul_prime hp), hprod,
      absurd hp' (not_isSubgroup_prime_of_isCosetInvariant_two hp
        (isCosetInvariant_wedgeProductTrivial _ _ Q)),
      absurd h2 (not_isSubgroup_two_of_isCosetInvariant_prime hp
        (isCosetInvariant_wedgeProductTrivial _ S₀ _))]
  · rintro ⟨S', rfl⟩
    exact ⟨isSubgroup_top_prod_bot_prod _ S', isSubgroup_bot_prod_top_prod _ S'⟩

/-- Exactly `2 * schurRingCount p` Schur rings over $\mathcal{Z}_2 \times \mathcal{Z}_p$
(`p` odd prime) contain $\mathcal{Z}_2$ as a subgroup. -/
theorem natCard_schurRing_two_mul_prime_isSubgroup_two {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {T : SchurRing (Multiplicative (ZMod 2) × Multiplicative (ZMod p)) //
      T.IsSubgroup (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥)} =
      2 * schurRingCount p := by
  have hiff : ∀ T : SchurRing (G2p p), T.IsSubgroup (H2p_two p) ↔ P2pProd p T ∨ P2pW2 p T :=
    fun T ↦ ⟨fun h2 ↦ by
      rcases schurRing_two_mul_prime_cases hp hp2 T with rfl | h1 | h2' | ⟨S₀, rfl⟩
      exacts [absurd h2 (not_isSubgroup_two_trivial_two_mul_prime hp), Or.inl h1, Or.inr h2',
        absurd h2 (not_isSubgroup_two_of_isCosetInvariant_prime hp
          (isCosetInvariant_wedgeProductTrivial _ S₀ _))],
     by rintro (⟨S', rfl⟩ | ⟨Q, rfl⟩)
        exacts [isSubgroup_top_prod_bot_prod _ S', SchurRing.isSubgroup_wedgeProductTrivial _ _ Q]⟩
  have hdisj : ∀ T : SchurRing (G2p p), ¬ (P2pProd p T ∧ P2pW2 p T) := fun _ ⟨⟨S', h1⟩, ⟨Q, h2⟩⟩ ↦
    not_isSubgroup_prime_of_isCosetInvariant_two hp (isCosetInvariant_wedgeProductTrivial _ _ Q)
      ((h1.symm.trans h2) ▸ isSubgroup_bot_prod_top_prod _ S')
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), natCard_or_of_disjoint hdisj,
    natCard_P2pProd, natCard_P2pW2, two_mul]

/-- For a fixed Schur ring `S'` over $\mathcal{Z}_p$ (`p` odd prime), there are exactly `2` Schur
rings over $\mathcal{Z}_2 \times \mathcal{Z}_p$ containing $\mathcal{Z}_p$ as a subgroup with
induced subring `S'`. -/
theorem natCard_schurRing_two_mul_prime_subring_eq {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (S' : SchurRing (Multiplicative (ZMod p))) :
    Nat.card {T : SchurRing (Multiplicative (ZMod 2) × Multiplicative (ZMod p)) //
      ∃ h : T.IsSubgroup (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) ⊤),
        (T.subring _ h).map (sub2pPrimeEquiv p) = S'} = 2 := by
  let T₁ : SchurRing (G2p p) := (SchurRing.trivial _).prod S'
  let T₂ : SchurRing (G2p p) := SchurRing.wedgeProductTrivial (H2p_prime p)
    (S'.map (sub2pPrimeEquiv p).symm) (SchurRing.trivial _)
  have h1 : T₁.IsSubgroup (H2p_two p) := isSubgroup_top_prod_bot_prod _ S'
  have hne : T₁ ≠ T₂ := fun h ↦ not_isSubgroup_two_of_isCosetInvariant_prime hp
    (isCosetInvariant_wedgeProductTrivial _ _ _) (h ▸ h1)
  let f : Fin 2 → {T : SchurRing (G2p p) //
      ∃ h : T.IsSubgroup (H2p_prime p), (T.subring _ h).map (sub2pPrimeEquiv p) = S'} :=
    ![⟨T₁, isSubgroup_bot_prod_top_prod _ S', subring_bot_prod_top_prod _ S' _⟩,
      ⟨T₂, SchurRing.isSubgroup_wedgeProductTrivial _ _ _, by
        rw [SchurRing.subring_wedgeProductTrivial, SchurRing.map_map_symm]⟩]
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [f, hne, hne.symm] at hij ⊢,
     fun ⟨T, hp_sub, hsub⟩ ↦ by
      rcases schurRing_two_mul_prime_cases hp hp2 T with rfl | ⟨S'', rfl⟩ | ⟨Q, rfl⟩ | ⟨S₀, rfl⟩
      · exact absurd hp_sub (not_isSubgroup_prime_trivial_two_mul_prime hp)
      · change (((SchurRing.trivial _).prod S'').subring _ hp_sub).map (botProdTopEquiv _ _) = S'
          at hsub
        rw [subring_bot_prod_top_prod _ S'' hp_sub] at hsub
        exact ⟨0, Subtype.ext (by simp [f, T₁, hsub])⟩
      · exact absurd hp_sub (not_isSubgroup_prime_of_isCosetInvariant_two hp
          (isCosetInvariant_wedgeProductTrivial _ _ Q))
      · rw [SchurRing.subring_wedgeProductTrivial] at hsub
        exact ⟨1, Subtype.ext (by simp [f, T₂, ← hsub, SchurRing.map_symm_map])⟩⟩), Nat.card_fin]

/-- Exactly `2 * schurRingCount p` Schur rings over $\mathcal{Z}_2 \times \mathcal{Z}_p$
(`p` odd prime) contain $\mathcal{Z}_p$ as a subgroup. -/
theorem natCard_schurRing_two_mul_prime_isSubgroup_prime {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {T : SchurRing (Multiplicative (ZMod 2) × Multiplicative (ZMod p)) //
      T.IsSubgroup (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) ⊤)} =
      2 * schurRingCount p := by
  have hiff : ∀ T : SchurRing (G2p p), T.IsSubgroup (H2p_prime p) ↔ P2pProd p T ∨ P2pWp p T :=
    fun T ↦ ⟨fun hp' ↦ by
      rcases schurRing_two_mul_prime_cases hp hp2 T with rfl | h1 | ⟨Q, rfl⟩ | h3
      exacts [absurd hp' (not_isSubgroup_prime_trivial_two_mul_prime hp), Or.inl h1,
        absurd hp' (not_isSubgroup_prime_of_isCosetInvariant_two hp
          (isCosetInvariant_wedgeProductTrivial _ _ Q)), Or.inr h3],
     by rintro (⟨S', rfl⟩ | ⟨S₀, rfl⟩)
        exacts [isSubgroup_bot_prod_top_prod _ S', SchurRing.isSubgroup_wedgeProductTrivial _ S₀ _]⟩
  have hdisj : ∀ T : SchurRing (G2p p), ¬ (P2pProd p T ∧ P2pWp p T) := fun _ ⟨⟨S', h1⟩, ⟨S₀, h2⟩⟩ ↦
    not_isSubgroup_two_of_isCosetInvariant_prime hp (isCosetInvariant_wedgeProductTrivial _ S₀ _)
      ((h1.symm.trans h2) ▸ isSubgroup_top_prod_bot_prod _ S')
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), natCard_or_of_disjoint hdisj,
    natCard_P2pProd, natCard_P2pWp, two_mul]

end TwoPrimeSchurRings

end Papers.arxiv_2005_06373
