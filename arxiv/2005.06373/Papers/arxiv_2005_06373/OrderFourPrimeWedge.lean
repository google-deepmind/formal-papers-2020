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

public import Papers.arxiv_2005_06373.OrderFourPrimeSubgroups

/-!
# Wedge-Decomposable Schur Rings over Cyclic Groups of Order $4p$

Formalizes the wedge-core partition for $\mathcal{Z}_4 \times \mathcal{Z}_p$ ($p$ an odd prime)
from Section 4 of Keller, Misseldine, and Sullivan, *Counting Schur Rings over
Cyclic Groups of Semi-prime Order* (`arXiv:2005.06373`), establishing that there are exactly
$12\Omega(p) + 2$ wedge-decomposable Schur rings over $\mathcal{Z}_4 \times \mathcal{Z}_p$.

## Main declarations

* `natCard_wedgeDecomposable_four_mul_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (quotientSubgroupOfMulEquiv
  coe_quotientSubgroupOfMulEquiv_mk)

private local instance (n : ℕ) [n.AtLeastTwo] : Nontrivial (ZMod n) :=
  ZMod.nontrivial_iff.mpr (Nat.ne_of_gt Nat.AtLeastTwo.one_lt)

section OrderFourPrimeWedgeCount

private abbrev G4p (p : ℕ) := Multiplicative (ZMod 4) × Multiplicative (ZMod p)
private abbrev G2p (p : ℕ) := Multiplicative (ZMod 2) × Multiplicative (ZMod p)
private abbrev H2p_two (p : ℕ) : Subgroup (G2p p) := Subgroup.prod ⊤ ⊥
private abbrev H2p_prime (p : ℕ) : Subgroup (G2p p) := Subgroup.prod ⊥ ⊤

private lemma natCard_zmodMul (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
private lemma zmod4_two_ne_zero : (2 : ZMod 4) ≠ 0 := by decide
private lemma zmod4_one_ne_two : (1 : ZMod 4) ≠ 2 := by decide
private lemma ne_bot_of_mem {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (hx : x ∈ H) (h1 : x ≠ 1) : H ≠ ⊥ := fun h ↦ h1 (Subgroup.mem_bot.mp (h ▸ hx))
private lemma ne_top_of_not_mem {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (hx : x ∉ H) : H ≠ ⊤ := fun h ↦ hx (h.symm ▸ Subgroup.mem_top x)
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
private lemma natCard_or_add_and {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x : α // P x ∨ Q x} + Nat.card {x : α // P x ∧ Q x} =
      Nat.card {x : α // P x} + Nat.card {x : α // Q x} := by
  rw [natCard_split_prop (fun x ↦ P x ∨ Q x) P, natCard_split_prop Q P,
    Nat.card_congr (Equiv.subtypeEquivRight (p := fun x ↦ (P x ∨ Q x) ∧ P x) fun _ ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩),
    Nat.card_congr (Equiv.subtypeEquivRight (p := fun x ↦ (P x ∨ Q x) ∧ ¬ P x)
      (q := fun x ↦ Q x ∧ ¬ P x) fun _ ↦
      ⟨fun ⟨hpq, hnp⟩ ↦ ⟨hpq.resolve_left hnp, hnp⟩, fun ⟨hq, hnp⟩ ↦ ⟨Or.inr hq, hnp⟩⟩),
    Nat.card_congr (Equiv.subtypeEquivRight (p := fun x ↦ P x ∧ Q x) fun _ ↦ and_comm)]
  omega
private lemma natCard_top_prod_bot (A B : Type*) [Group A] [Group B] :
    Nat.card (Subgroup.prod (⊤ : Subgroup A) (⊥ : Subgroup B)) = Nat.card A :=
  Nat.card_congr ⟨fun x ↦ x.1.1,
    fun a ↦ ⟨(a, 1), Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, rfl⟩⟩,
    fun x ↦ Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp (Subgroup.mem_prod.mp x.2).2).symm),
    fun _ ↦ rfl⟩

private lemma natCard_subgroup_map {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) : Nat.card (H.map (e : G₁ →* G₂)) = Nat.card H :=
  Nat.card_congr (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective).toEquiv.symm

private lemma natCard_isSubgroup_eq_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Finite G₁]
    [Group G₂] [Finite G₂] (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    Nat.card {T : SchurRing G₁ // T.IsSubgroup H} =
      Nat.card {T : SchurRing G₂ // T.IsSubgroup (H.map (e : G₁ →* G₂))} :=
  Nat.card_congr ⟨fun ⟨T, hT⟩ ↦ ⟨T.map e, (SchurRing.isSubgroup_map_iff e T H).mpr hT⟩,
    fun ⟨T, hT⟩ ↦ ⟨T.map e.symm,
      (SchurRing.isSubgroup_map_iff e (T.map e.symm) H).mp (by rwa [SchurRing.map_map_symm])⟩,
    fun ⟨T, _⟩ ↦ Subtype.ext (SchurRing.map_symm_map e T),
    fun ⟨T, _⟩ ↦ Subtype.ext (SchurRing.map_map_symm e T)⟩

private lemma map_sub4pTwo_subgroupOf_four (p : ℕ) :
    ((sub4pTwo p).subgroupOf (sub4pFour p)).map (sub4pFourEquiv p : _ →* _) = zmod4Subgroup2 := by
  ext a; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, mem_sub4pTwo_iff]
  refine ⟨fun ⟨x, ⟨h1, _⟩, hx⟩ ↦ ?_,
    fun ha ↦ ⟨⟨(a, 1), (mem_sub4pFour_iff _).mpr rfl⟩, ⟨ha, rfl⟩, sub4pFourEquiv_apply p _⟩⟩
  have hx' : sub4pFourEquiv p x = a := hx
  rw [sub4pFourEquiv_apply] at hx'
  exact hx' ▸ h1

private lemma map_sub4pTwo_subgroupOf_twoPrime (p : ℕ) :
    ((sub4pTwo p).subgroupOf (sub4pTwoPrime p)).map (sub4pTwoPrimeEquiv p : _ →* _) =
      H2p_two p := by
  ext ⟨u, b⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, mem_sub4pTwo_iff,
    Subgroup.mem_prod, Subgroup.mem_top, Subgroup.mem_bot, true_and]
  refine ⟨fun ⟨x, ⟨_, hx2⟩, hEq⟩ ↦ ?_,
    fun hb ↦ ⟨⟨((zmod4Subgroup2Equiv.symm u : _), 1),
        (mem_sub4pTwoPrime_iff _).mpr (zmod4Subgroup2Equiv.symm u).2⟩,
      ⟨(zmod4Subgroup2Equiv.symm u).2, rfl⟩, by
        change sub4pTwoPrimeEquiv p _ = (u, b)
        rw [sub4pTwoPrimeEquiv_apply]
        exact Prod.ext (zmod4Subgroup2Equiv.apply_symm_apply u) hb.symm⟩⟩
  have hEq' : sub4pTwoPrimeEquiv p x = (u, b) := hEq
  rw [sub4pTwoPrimeEquiv_apply] at hEq'
  exact (Prod.ext_iff.mp hEq').2.symm.trans hx2

private lemma map_sub4pPrime_subgroupOf_twoPrime (p : ℕ) :
    ((sub4pPrime p).subgroupOf (sub4pTwoPrime p)).map (sub4pTwoPrimeEquiv p : _ →* _) =
      H2p_prime p := by
  ext ⟨u, b⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, mem_sub4pPrime_iff,
    Subgroup.mem_prod, Subgroup.mem_top, Subgroup.mem_bot, and_true]
  refine ⟨fun ⟨x, hx1, hEq⟩ ↦ ?_,
    fun hu ↦ ⟨⟨(1, b), (mem_sub4pTwoPrime_iff _).mpr zmod4Subgroup2.one_mem⟩, rfl, by
      change sub4pTwoPrimeEquiv p _ = (u, b)
      rw [sub4pTwoPrimeEquiv_apply]
      exact Prod.ext ((map_one zmod4Subgroup2Equiv).trans hu.symm) rfl⟩⟩
  have hEq' : sub4pTwoPrimeEquiv p x = (u, b) := hEq
  rw [sub4pTwoPrimeEquiv_apply] at hEq'
  have h1 : (⟨x.1.1, (mem_sub4pTwoPrime_iff x.1).mp x.2⟩ : zmod4Subgroup2) = 1 := Subtype.ext hx1
  rw [h1, map_one] at hEq'
  exact (Prod.ext_iff.mp hEq').1.symm

private lemma map_sub4pFour_quotTwo (p : ℕ) :
    ((sub4pFour p).map (QuotientGroup.mk' (sub4pTwo p))).map (quotSub4pTwoEquiv p : _ →* _) =
      H2p_two p := by
  ext ⟨u, b⟩; simp only [Subgroup.mem_map, QuotientGroup.mk'_apply, Subgroup.mem_prod,
    Subgroup.mem_top, Subgroup.mem_bot, true_and]
  refine ⟨fun ⟨_, ⟨⟨a, b'⟩, hb', rfl⟩, hEq⟩ ↦ ?_, fun hb ↦ ?_⟩
  · have hEq' : quotSub4pTwoEquiv p (QuotientGroup.mk (a, b')) = (u, b) := hEq
    rw [quotSub4pTwoEquiv_mk] at hEq'
    exact (Prod.ext_iff.mp hEq').2.symm.trans ((mem_sub4pFour_iff _).mp hb')
  · obtain ⟨q, rfl⟩ := zmod4QuotSubgroup2Equiv.surjective u
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk (a, 1), ⟨(a, 1), (mem_sub4pFour_iff _).mpr rfl, rfl⟩,
      by change quotSub4pTwoEquiv p _ = _; rw [quotSub4pTwoEquiv_mk, hb]⟩

private lemma map_sub4pTwoPrime_quotTwo (p : ℕ) :
    ((sub4pTwoPrime p).map (QuotientGroup.mk' (sub4pTwo p))).map (quotSub4pTwoEquiv p : _ →* _) =
      H2p_prime p := by
  ext ⟨u, b⟩; simp only [Subgroup.mem_map, QuotientGroup.mk'_apply, Subgroup.mem_prod,
    Subgroup.mem_top, Subgroup.mem_bot, and_true]
  refine ⟨fun ⟨_, ⟨⟨a, b'⟩, ha, rfl⟩, hEq⟩ ↦ by
      have hEq' : quotSub4pTwoEquiv p (QuotientGroup.mk (a, b')) = (u, b) := hEq
      rw [quotSub4pTwoEquiv_mk, (QuotientGroup.eq_one_iff a).mpr ((mem_sub4pTwoPrime_iff _).mp ha),
        map_one] at hEq'
      exact (Prod.ext_iff.mp hEq').1.symm,
    fun hu ↦ ⟨QuotientGroup.mk (1, b),
      ⟨(1, b), (mem_sub4pTwoPrime_iff _).mpr zmod4Subgroup2.one_mem, rfl⟩,
      by change quotSub4pTwoEquiv p _ = _
         rw [quotSub4pTwoEquiv_mk, hu]; exact Prod.ext (map_one _) rfl⟩⟩

private lemma map_sub4pTwoPrime_quotPrime (p : ℕ) :
    ((sub4pTwoPrime p).map (QuotientGroup.mk' (sub4pPrime p))).map
        (quotSub4pPrimeEquiv p : _ →* _) = zmod4Subgroup2 := by
  ext a; simp only [Subgroup.mem_map, QuotientGroup.mk'_apply]
  refine ⟨fun ⟨_, ⟨⟨a', b'⟩, ha', rfl⟩, hEq⟩ ↦ ?_,
    fun ha ↦ ⟨QuotientGroup.mk (a, 1), ⟨(a, 1), (mem_sub4pTwoPrime_iff _).mpr ha, rfl⟩,
      quotSub4pPrimeEquiv_mk p a 1⟩⟩
  have hEq' : quotSub4pPrimeEquiv p (QuotientGroup.mk (a', b')) = a := hEq
  rw [quotSub4pPrimeEquiv_mk] at hEq'
  exact hEq' ▸ (mem_sub4pTwoPrime_iff _).mp ha'

private noncomputable def sub4pTwoPrimeQuotTwoEquiv (p : ℕ) :
    ((sub4pTwoPrime p).map (QuotientGroup.mk' (sub4pTwo p))) ≃* Multiplicative (ZMod p) where
  toFun x := (quotSub4pTwoEquiv p x.1).2
  invFun b := ⟨QuotientGroup.mk (1, b),
    ⟨(1, b), (mem_sub4pTwoPrime_iff _).mpr zmod4Subgroup2.one_mem, rfl⟩⟩
  left_inv := fun ⟨_, hq⟩ ↦ Subtype.ext (by
    obtain ⟨⟨a, b⟩, ha, rfl⟩ := hq
    change QuotientGroup.mk (1, (quotSub4pTwoEquiv p (QuotientGroup.mk (a, b))).2) =
      QuotientGroup.mk (a, b)
    rw [quotSub4pTwoEquiv_mk, QuotientGroup.eq, mem_sub4pTwo_iff]
    exact ⟨by simpa using (mem_sub4pTwoPrime_iff _).mp ha, by simp⟩)
  right_inv b := by
    change (quotSub4pTwoEquiv p (QuotientGroup.mk (1, b))).2 = b
    rw [quotSub4pTwoEquiv_mk]
  map_mul' _ _ := by change (quotSub4pTwoEquiv p (_ * _)).2 = _; rw [map_mul]; rfl

private noncomputable def buildTwoPrimeRing {p : ℕ} [NeZero p]
    (S' : SchurRing (Multiplicative (ZMod p))) : SchurRing (sub4pTwoPrime p) :=
  ((SchurRing.trivial (Multiplicative (ZMod 2))).prod S').map (sub4pTwoPrimeEquiv p).symm

private lemma buildTwoPrimeRing_isSubgroup_two {p : ℕ} [NeZero p]
    (S' : SchurRing (Multiplicative (ZMod p))) :
    (buildTwoPrimeRing S').IsSubgroup ((sub4pTwo p).subgroupOf (sub4pTwoPrime p)) :=
  (SchurRing.isSubgroup_map_iff (sub4pTwoPrimeEquiv p) _ _).mp (by
    rw [map_sub4pTwo_subgroupOf_twoPrime, buildTwoPrimeRing, SchurRing.map_map_symm]
    exact isSubgroup_top_prod_bot_prod _ S')

private lemma buildTwoPrimeRing_isSubgroup_prime {p : ℕ} [NeZero p]
    (S' : SchurRing (Multiplicative (ZMod p))) :
    (buildTwoPrimeRing S').IsSubgroup ((sub4pPrime p).subgroupOf (sub4pTwoPrime p)) :=
  (SchurRing.isSubgroup_map_iff (sub4pTwoPrimeEquiv p) _ _).mp (by
    rw [map_sub4pPrime_subgroupOf_twoPrime, buildTwoPrimeRing, SchurRing.map_map_symm]
    exact isSubgroup_bot_prod_top_prod _ S')

private lemma buildTwoPrimeRing_injective {p : ℕ} [NeZero p] :
    Function.Injective (buildTwoPrimeRing (p := p)) := fun _ _ h ↦
  trivial_prod_injective (by
    simpa only [buildTwoPrimeRing, SchurRing.map_map_symm] using
      congrArg (SchurRing.map (sub4pTwoPrimeEquiv p)) h)

private lemma map_quotient_buildTwoPrimeRing {p : ℕ} [NeZero p]
    (S' : SchurRing (Multiplicative (ZMod p)))
    (hLS : (buildTwoPrimeRing S').IsSubgroup ((sub4pTwo p).subgroupOf (sub4pTwoPrime p))) :
    (((buildTwoPrimeRing S').quotient ((sub4pTwo p).subgroupOf (sub4pTwoPrime p)) hLS).map
        (quotientSubgroupOfMulEquiv (sub4pTwo p) (sub4pTwoPrime p))).map
        (sub4pTwoPrimeQuotTwoEquiv p) = S' := by
  let e := sub4pTwoPrimeEquiv p
  let qMap := quotientSubgroupOfMulEquiv (sub4pTwo p) (sub4pTwoPrime p)
  let ψ := sub4pTwoPrimeQuotTwoEquiv p
  let mk := QuotientGroup.mk' ((sub4pTwo p).subgroupOf (sub4pTwoPrime p))
  have hval : ∀ (u : Multiplicative (ZMod 2)) (b : Multiplicative (ZMod p)),
      ψ (qMap (mk (e.symm (u, b)))) = b := fun u b ↦ by
    change (quotSub4pTwoEquiv p (qMap (QuotientGroup.mk (e.symm (u, b))) : _)).2 = b
    rw [coe_quotientSubgroupOfMulEquiv_mk]
    change (quotSub4pTwoEquiv p (QuotientGroup.mk ((sub4pTwoPrimeEquiv p).symm (u, b) : G4p p))).2 =
      b
    rw [sub4pTwoPrimeEquiv_symm_apply, quotSub4pTwoEquiv_mk]
  have himg : ∀ (C₁ : Set (Multiplicative (ZMod 2))) (C₂ : Set (Multiplicative (ZMod p))),
      C₁.Nonempty → ψ '' (qMap '' (mk '' (e.symm '' (C₁ ×ˢ C₂)))) = C₂ := by
    intro C₁ C₂ ⟨u₀, hu₀⟩; ext b; simp only [Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨_, ⟨_, ⟨_, ⟨⟨u, b'⟩, ⟨_, hb'⟩, rfl⟩, rfl⟩, rfl⟩, hEq⟩ ↦ (hval u b' ▸ hEq) ▸ hb',
      fun hb ↦ ⟨_, ⟨_, ⟨_, ⟨(u₀, b), ⟨hu₀, hb⟩, rfl⟩, rfl⟩, rfl⟩, hval u₀ b⟩⟩
  apply SchurRing.ext_classes; ext C
  simp_rw [buildTwoPrimeRing, SchurRing.mem_map_classes_iff, SchurRing.mem_quotient_classes_iff,
    SchurRing.mem_map_classes_iff, SchurRing.mem_prod_classes_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq⟩
    subst hEq
    rwa [himg C₁ C₂ ((SchurRing.trivial _).nonempty_of_mem_classes hC₁)]
  · intro hC
    exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨{1}, (SchurRing.trivial _).singleton_one_mem_classes, C, hC, rfl⟩,
      rfl⟩, rfl⟩, rfl⟩, himg {1} C ⟨1, rfl⟩⟩

private lemma subring_sub4pTwoPrime_eq_build {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    {S₀ : SchurRing (sub4pTwoPrime p)}
    (h2 : S₀.IsSubgroup ((sub4pTwo p).subgroupOf (sub4pTwoPrime p)))
    (hp' : S₀.IsSubgroup ((sub4pPrime p).subgroupOf (sub4pTwoPrime p))) :
    ∃ S' : SchurRing (Multiplicative (ZMod p)), S₀ = buildTwoPrimeRing S' := by
  have h2' : (S₀.map (sub4pTwoPrimeEquiv p)).IsSubgroup (H2p_two p) :=
    map_sub4pTwo_subgroupOf_twoPrime p ▸ (SchurRing.isSubgroup_map_iff _ _ _).mpr h2
  have hp'' : (S₀.map (sub4pTwoPrimeEquiv p)).IsSubgroup (H2p_prime p) :=
    map_sub4pPrime_subgroupOf_twoPrime p ▸ (SchurRing.isSubgroup_map_iff _ _ _).mpr hp'
  obtain ⟨S', h⟩ := (schurRing_two_mul_prime_isSubgroup_both_iff hp hp2 _).mp ⟨h2', hp''⟩
  exact ⟨S', by rw [buildTwoPrimeRing, ← h, SchurRing.map_symm_map]⟩

private def W2 (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop :=
  IsCosetInvariant S (sub4pTwo p) (sub4pTwo p)

private def Wp (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop :=
  IsCosetInvariant S (sub4pPrime p) (sub4pPrime p)

private def W4a (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop :=
  IsCosetInvariant S (sub4pFour p) (sub4pFour p) ∧ ∃ h : S.IsSubgroup (sub4pFour p),
    (S.subring (sub4pFour p) h).map (sub4pFourEquiv p) = SchurRing.trivial _

private def W4b (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop :=
  IsCosetInvariant S (sub4pTwo p) (sub4pFour p) ∧ ∃ h : S.IsSubgroup (sub4pFour p),
    (S.subring (sub4pFour p) h).map (sub4pFourEquiv p) = SchurRing.discrete _

private def W4 (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop := W4a p S ∨ W4b p S

private def W2pa (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop :=
  IsCosetInvariant S (sub4pTwoPrime p) (sub4pTwoPrime p) ∧ ∃ h : S.IsSubgroup (sub4pTwoPrime p),
    S.subring (sub4pTwoPrime p) h = SchurRing.trivial _

private def W2pbTwo (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop :=
  S.IsSubgroup (sub4pTwo p) ∧ S.IsSubgroup (sub4pPrime p) ∧ S.IsSubgroup (sub4pTwoPrime p) ∧
    IsCosetInvariant S (sub4pTwo p) (sub4pTwoPrime p)

private def W2pbPrime (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop :=
  S.IsSubgroup (sub4pTwo p) ∧ S.IsSubgroup (sub4pPrime p) ∧ S.IsSubgroup (sub4pTwoPrime p) ∧
    IsCosetInvariant S (sub4pPrime p) (sub4pTwoPrime p)

private def W2pb (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop :=
  W2pbTwo p S ∨ W2pbPrime p S

private def W2p (p : ℕ) [NeZero p] (S : SchurRing (G4p p)) : Prop := W2pa p S ∨ W2pb p S

private lemma not_isSubgroup_two_of_W4a {p : ℕ} [NeZero p] {S : SchurRing (G4p p)} (h : W4a p S) :
    ¬ S.IsSubgroup (sub4pTwo p) := fun h2 ↦
  not_isSubgroup_trivial zmod4Subgroup2_ne_bot zmod4Subgroup2_ne_top
    (h.2.choose_spec ▸ isSubgroup_map_subring h2 h.2.choose (sub4pFourEquiv p)
      (map_sub4pTwo_subgroupOf_four p))

private lemma not_isSubgroup_two_of_W2pa {p : ℕ} [NeZero p] (hp : p.Prime)
    {S : SchurRing (G4p p)} (h : W2pa p S) : ¬ S.IsSubgroup (sub4pTwo p) := fun h2 ↦ by
  have hsub := isSubgroup_map_subring h2 h.2.choose (sub4pTwoPrimeEquiv p)
    (map_sub4pTwo_subgroupOf_twoPrime p)
  rw [h.2.choose_spec, map_trivial] at hsub
  exact not_isSubgroup_two_trivial_two_mul_prime hp hsub

private lemma not_isSubgroup_prime_of_W2pa {p : ℕ} [NeZero p] (hp : p.Prime)
    {S : SchurRing (G4p p)} (h : W2pa p S) : ¬ S.IsSubgroup (sub4pPrime p) := fun hp' ↦ by
  have hsub := isSubgroup_map_subring hp' h.2.choose (sub4pTwoPrimeEquiv p)
    (map_sub4pPrime_subgroupOf_twoPrime p)
  rw [h.2.choose_spec, map_trivial] at hsub
  exact not_isSubgroup_prime_trivial_two_mul_prime hp hsub

private lemma disjoint_W2_W4b {p : ℕ} [NeZero p] (S : SchurRing (G4p p)) :
    ¬ (W2 p S ∧ W4b p S) := fun ⟨h2, _, h4, hdisc⟩ ↦ by
  obtain ⟨C, ⟨hC, hx1⟩, _⟩ := S.isPartition_classes.2 (Multiplicative.ofAdd (1 : ZMod 4), 1)
  have hx3 : (Multiplicative.ofAdd (3 : ZMod 4), (1 : Multiplicative (ZMod p))) ∈ C := by
    simpa only [Prod.mk_mul_mk, mul_one,
      show Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (2 : ZMod 4) =
        Multiplicative.ofAdd (3 : ZMod 4) by decide] using
      h2.mul_mem hC (fun hs ↦ by have := hs hx1; simp [zmod4_one_ne_two] at this)
        hx1 (k := (Multiplicative.ofAdd (2 : ZMod 4), 1)) (by simp)
  have hCH4 : C ⊆ (sub4pFour p : Set (G4p p)) :=
    SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp h4 C hC ⟨_, hx1, by simp⟩
  have himg : sub4pFourEquiv p '' ((Subtype.val : sub4pFour p → G4p p) ⁻¹' C) ∈
      (SchurRing.discrete (Multiplicative (ZMod 4))).classes := by
    rw [← hdisc, SchurRing.mem_map_classes_iff]
    exact ⟨_, (SchurRing.subring_classes_eq_preimage S (sub4pFour p) h4).symm ▸
      ⟨C, ⟨hC, hCH4⟩, rfl⟩, rfl⟩
  rw [SchurRing.discrete_classes] at himg; obtain ⟨g, hg⟩ := himg; dsimp only at hg
  have h1mem : Multiplicative.ofAdd (1 : ZMod 4) ∈ ({g} : Set (Multiplicative (ZMod 4))) := by
    rw [hg]
    exact ⟨⟨(Multiplicative.ofAdd (1 : ZMod 4), 1), by simp⟩, hx1, sub4pFourEquiv_apply p _⟩
  have h3mem : Multiplicative.ofAdd (3 : ZMod 4) ∈ ({g} : Set (Multiplicative (ZMod 4))) := by
    rw [hg]
    exact ⟨⟨(Multiplicative.ofAdd (3 : ZMod 4), 1), by simp⟩, hx3, sub4pFourEquiv_apply p _⟩
  exact absurd ((Set.mem_singleton_iff.mp h1mem).trans (Set.mem_singleton_iff.mp h3mem).symm)
    (by decide)

private lemma sub4p_proper_section_cases {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    {K H : Subgroup (G4p p)} (hKH : K ≤ H) (hK : K ≠ ⊥) (hH : H ≠ ⊤) :
    (K = sub4pTwo p ∧ H = sub4pTwo p) ∨ (K = sub4pTwo p ∧ H = sub4pFour p) ∨
      (K = sub4pTwo p ∧ H = sub4pTwoPrime p) ∨ (K = sub4pFour p ∧ H = sub4pFour p) ∨
      (K = sub4pPrime p ∧ H = sub4pPrime p) ∨ (K = sub4pPrime p ∧ H = sub4pTwoPrime p) ∨
      (K = sub4pTwoPrime p ∧ H = sub4pTwoPrime p) := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  have hmem : ∀ x, x ∈ K → x ∈ H := fun _ hx ↦ hKH hx
  rcases subgroup_four_prime_cases hp hp2 K with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases subgroup_four_prime_cases hp hp2 H with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hK
    | exact absurd rfl hH
    | exact absurd (le_bot_iff.mp hKH) hK
    | exact absurd (top_unique hKH) hH
    | (simp; done)
    | (refine absurd (hmem (1, b₀) ?_) ?_ <;> simp [hb₀]; done)
    | (refine absurd (hmem (Multiplicative.ofAdd (1 : ZMod 4), 1) ?_) ?_ <;>
        simp [zmod4_one_ne_two]; done)
    | (refine absurd (hmem (Multiplicative.ofAdd (2 : ZMod 4), 1) ?_) ?_ <;>
        simp [zmod4_two_ne_zero])

private lemma isWedgeDecomposable_iff_core_partition {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) (S : SchurRing (G4p p)) :
    S.IsWedgeDecomposable ↔ W2 p S ∨ Wp p S ∨ W4 p S ∨ W2p p S := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  rw [isWedgeDecomposable_iff_exists_isCosetInvariant]; constructor
  · rintro ⟨K, H, hKH, hK_bot, hH_top, hci⟩
    have hcase4 : ∀ {L}, IsCosetInvariant S L (sub4pFour p) →
        (L = sub4pTwo p ∨ L = sub4pFour p) → W2 p S ∨ Wp p S ∨ W4 p S ∨ W2p p S := by
      intro L hci hLe
      have h2of := fun h ↦ isSubgroup_of_map_subring (sub4pTwo_le_four p) hci.isSubgroup_right
        (sub4pFourEquiv p) (map_sub4pTwo_subgroupOf_four p) h
      have hci2 : S.IsSubgroup (sub4pTwo p) → IsCosetInvariant S (sub4pTwo p) (sub4pFour p) :=
        fun h2 ↦ hLe.elim (fun h ↦ h ▸ hci)
          (fun h ↦ isCosetInvariant_mono_left (sub4pTwo_le_four p) h2 (h ▸ hci))
      rcases schurRing_zmod4_cases
          ((S.subring (sub4pFour p) hci.isSubgroup_right).map (sub4pFourEquiv p)) with
        hT | hW | hD
      · rcases hLe with rfl | rfl
        · exact absurd (hT ▸ isSubgroup_map_subring hci.isSubgroup_left hci.isSubgroup_right
            (sub4pFourEquiv p) (map_sub4pTwo_subgroupOf_four p))
            (not_isSubgroup_trivial zmod4Subgroup2_ne_bot zmod4Subgroup2_ne_top)
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hci, hci.isSubgroup_right, hT⟩)))
      · exact Or.inl (isCosetInvariant_of_map_subring (sub4pTwo_le_four p)
          (hci2 (h2of (hW ▸ zmod4Wedge_isCosetInvariant_two.isSubgroup_left))) (sub4pFourEquiv p)
          (map_sub4pTwo_subgroupOf_four p) (hW.symm ▸ zmod4Wedge_isCosetInvariant_two))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hci2 (h2of (hD ▸ isSubgroup_discrete _)),
          hci.isSubgroup_right, hD⟩)))
    have hcase2p : ∀ {L}, IsCosetInvariant S L (sub4pTwoPrime p) →
        (L = sub4pTwo p ∨ L = sub4pPrime p ∨ L = sub4pTwoPrime p) →
        W2 p S ∨ Wp p S ∨ W4 p S ∨ W2p p S := by
      intro L hci hLe
      have h2of := fun h ↦ isSubgroup_of_map_subring (sub4pTwo_le_twoPrime p) hci.isSubgroup_right
        (sub4pTwoPrimeEquiv p) (map_sub4pTwo_subgroupOf_twoPrime p) h
      have hpof := fun h ↦ isSubgroup_of_map_subring (sub4pPrime_le_twoPrime p) hci.isSubgroup_right
        (sub4pTwoPrimeEquiv p) (map_sub4pPrime_subgroupOf_twoPrime p) h
      rcases schurRing_two_mul_prime_cases hp hp2
          ((S.subring (sub4pTwoPrime p) hci.isSubgroup_right).map (sub4pTwoPrimeEquiv p)) with
          hT | ⟨S', hP⟩ | ⟨Q, hW⟩ | ⟨S₀, hW⟩
      · rcases hLe with rfl | rfl | rfl
        · exact absurd (hT ▸ isSubgroup_map_subring hci.isSubgroup_left hci.isSubgroup_right _
            (map_sub4pTwo_subgroupOf_twoPrime p)) (not_isSubgroup_two_trivial_two_mul_prime hp)
        · exact absurd (hT ▸ isSubgroup_map_subring hci.isSubgroup_left hci.isSubgroup_right _
            (map_sub4pPrime_subgroupOf_twoPrime p)) (not_isSubgroup_prime_trivial_two_mul_prime hp)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hci, hci.isSubgroup_right, by
            rw [← SchurRing.map_symm_map (sub4pTwoPrimeEquiv p) (S.subring _ hci.isSubgroup_right),
              hT, map_trivial]⟩)))
      · have h2s := h2of (hP ▸ isSubgroup_top_prod_bot_prod _ S')
        have hps := hpof (hP ▸ isSubgroup_bot_prod_top_prod _ S')
        rcases hLe with rfl | rfl | rfl
        exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2s, hps, hci.isSubgroup_right, hci⟩)))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2s, hps, hci.isSubgroup_right, hci⟩)))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2s, hps, hci.isSubgroup_right,
            isCosetInvariant_mono_left (sub4pTwo_le_twoPrime p) h2s hci⟩))))]
      · rcases hLe with rfl | rfl | rfl
        · exact Or.inl (isCosetInvariant_of_map_subring (sub4pTwo_le_twoPrime p) hci _
            (map_sub4pTwo_subgroupOf_twoPrime p)
            (hW.symm ▸ isCosetInvariant_wedgeProductTrivial _ _ Q))
        · exact absurd (hW ▸ isSubgroup_map_subring hci.isSubgroup_left hci.isSubgroup_right _
            (map_sub4pPrime_subgroupOf_twoPrime p))
            (not_isSubgroup_prime_of_isCosetInvariant_two hp
              (isCosetInvariant_wedgeProductTrivial _ _ Q))
        · exact Or.inl (isCosetInvariant_of_map_subring (sub4pTwo_le_twoPrime p)
            (isCosetInvariant_mono_left (sub4pTwo_le_twoPrime p)
              (h2of (hW ▸ SchurRing.isSubgroup_wedgeProductTrivial _ _ Q)) hci) _
            (map_sub4pTwo_subgroupOf_twoPrime p)
            (hW.symm ▸ isCosetInvariant_wedgeProductTrivial _ _ Q))
      · rcases hLe with rfl | rfl | rfl
        · exact absurd (hW ▸ isSubgroup_map_subring hci.isSubgroup_left hci.isSubgroup_right _
            (map_sub4pTwo_subgroupOf_twoPrime p))
            (not_isSubgroup_two_of_isCosetInvariant_prime hp
              (isCosetInvariant_wedgeProductTrivial _ S₀ _))
        · exact Or.inr (Or.inl (isCosetInvariant_of_map_subring (sub4pPrime_le_twoPrime p) hci _
            (map_sub4pPrime_subgroupOf_twoPrime p)
            (hW.symm ▸ isCosetInvariant_wedgeProductTrivial _ S₀ _)))
        · exact Or.inr (Or.inl (isCosetInvariant_of_map_subring (sub4pPrime_le_twoPrime p)
            (isCosetInvariant_mono_left (sub4pPrime_le_twoPrime p)
              (hpof (hW ▸ SchurRing.isSubgroup_wedgeProductTrivial _ S₀ _)) hci) _
            (map_sub4pPrime_subgroupOf_twoPrime p)
            (hW.symm ▸ isCosetInvariant_wedgeProductTrivial _ S₀ _)))
    rcases sub4p_proper_section_cases hp hp2 hKH hK_bot hH_top with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl hci, hcase4 hci (Or.inl rfl), hcase2p hci (Or.inl rfl),
      hcase4 hci (Or.inr rfl), Or.inr (Or.inl hci),
      hcase2p hci (Or.inr (Or.inl rfl)), hcase2p hci (Or.inr (Or.inr rfl))]
  · have h2b : sub4pTwo p ≠ ⊥ := ne_bot_of_mem (x := (Multiplicative.ofAdd (2 : ZMod 4), 1))
      (by simp) (by simp [zmod4_two_ne_zero])
    have h4b : sub4pFour p ≠ ⊥ := ne_bot_of_mem (x := (Multiplicative.ofAdd (1 : ZMod 4), 1))
      (by simp) (by simp)
    have hpb : sub4pPrime p ≠ ⊥ := ne_bot_of_mem (x := (1, b₀)) (by simp) (by simp [hb₀])
    have h2pb : sub4pTwoPrime p ≠ ⊥ := ne_bot_of_mem (x := (1, b₀)) (by simp) (by simp [hb₀])
    have h2t : sub4pTwo p ≠ ⊤ := ne_top_of_not_mem (x := (1, b₀)) (by simp [hb₀])
    have h4t : sub4pFour p ≠ ⊤ := ne_top_of_not_mem (x := (1, b₀)) (by simp [hb₀])
    have hpt : sub4pPrime p ≠ ⊤ := ne_top_of_not_mem (x := (Multiplicative.ofAdd (1 : ZMod 4), 1))
      (by simp)
    have h2pt : sub4pTwoPrime p ≠ ⊤ := ne_top_of_not_mem
      (x := (Multiplicative.ofAdd (1 : ZMod 4), 1)) (by simp [zmod4_one_ne_two])
    rintro (h | h | (h | h) | (h | (h | h)))
    exacts [⟨sub4pTwo p, sub4pTwo p, le_rfl, h2b, h2t, h⟩,
      ⟨sub4pPrime p, sub4pPrime p, le_rfl, hpb, hpt, h⟩,
      ⟨sub4pFour p, sub4pFour p, le_rfl, h4b, h4t, h.1⟩,
      ⟨sub4pTwo p, sub4pFour p, sub4pTwo_le_four p, h2b, h4t, h.1⟩,
      ⟨sub4pTwoPrime p, sub4pTwoPrime p, le_rfl, h2pb, h2pt, h.1⟩,
      ⟨sub4pTwo p, sub4pTwoPrime p, sub4pTwo_le_twoPrime p, h2b, h2pt, h.2.2.2⟩,
      ⟨sub4pPrime p, sub4pTwoPrime p, sub4pPrime_le_twoPrime p, hpb, h2pt, h.2.2.2⟩]

private lemma natCard_W2 {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {S : SchurRing (G4p p) // W2 p S} = 3 * schurRingCount p + 1 := by
  have hcard2 : Nat.card (sub4pTwo p) = 2 := by
    rw [Nat.card_congr (sub4pTwoEquiv p).toEquiv, natCard_zmodMul 2]
  have _ : IsCyclic (G2p p) := Group.isCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, by
    rw [natCard_zmodMul 2, natCard_zmodMul p]
    exact (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm⟩
  let f : SchurRing (G4p p ⧸ sub4pTwo p) → {S : SchurRing (G4p p) // W2 p S} := fun T ↦
    ⟨SchurRing.wedgeProductTrivial (sub4pTwo p) (SchurRing.trivial _) T,
      isCosetInvariant_wedgeProductTrivial (sub4pTwo p) _ T⟩
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun _ _ h ↦ wedgeProductTrivial_quotient_eq (Subtype.ext_iff.mp h), fun ⟨_, hS⟩ ↦ by
      obtain ⟨S₀, T, rfl⟩ := exists_eq_wedgeProductTrivial_of_isCosetInvariant hS
      refine ⟨T, Subtype.ext ?_⟩
      change SchurRing.wedgeProductTrivial (sub4pTwo p) (SchurRing.trivial _) T =
        SchurRing.wedgeProductTrivial (sub4pTwo p) S₀ T
      rw [eq_trivial_of_card_le_two (by rw [hcard2]) S₀]⟩),
    natCard_schurRing_eq_of_mulEquiv (quotSub4pTwoEquiv p), natCard_schurRing_of_isCyclic,
    Nat.card_prod, natCard_zmodMul 2, natCard_zmodMul p, schurRingCount_two_mul_prime_of_odd hp hp2]

private lemma natCard_Wp {p : ℕ} [NeZero p] :
    Nat.card {S : SchurRing (G4p p) // Wp p S} = 3 * schurRingCount p := by
  let f : SchurRing (sub4pPrime p) × SchurRing (G4p p ⧸ sub4pPrime p) →
      {S : SchurRing (G4p p) // Wp p S} := fun ⟨S₀, T⟩ ↦
    ⟨SchurRing.wedgeProductTrivial (sub4pPrime p) S₀ T,
      isCosetInvariant_wedgeProductTrivial (sub4pPrime p) S₀ T⟩
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (wedgeProductTrivial_subring_eq (Subtype.ext_iff.mp h))
      (wedgeProductTrivial_quotient_eq (Subtype.ext_iff.mp h)),
     fun ⟨_, hS⟩ ↦ by
      obtain ⟨S₀, T, rfl⟩ := exists_eq_wedgeProductTrivial_of_isCosetInvariant hS
      exact ⟨(S₀, T), rfl⟩⟩), Nat.card_prod,
    natCard_schurRing_eq_of_mulEquiv (sub4pPrimeEquiv p),
    natCard_schurRing_eq_of_mulEquiv (quotSub4pPrimeEquiv p),
    ← schurRingCount_def p, ← schurRingCount_def 4, schurRingCount_four, mul_comm]

private lemma natCard_W4a {p : ℕ} [NeZero p] :
    Nat.card {S : SchurRing (G4p p) // W4a p S} = schurRingCount p := by
  let f : SchurRing (G4p p ⧸ sub4pFour p) → {S : SchurRing (G4p p) // W4a p S} := fun T ↦
    ⟨SchurRing.wedgeProductTrivial (sub4pFour p) (SchurRing.trivial _) T,
      isCosetInvariant_wedgeProductTrivial (sub4pFour p) _ T,
      SchurRing.isSubgroup_wedgeProductTrivial (sub4pFour p) _ T, by
        rw [SchurRing.subring_wedgeProductTrivial, map_trivial]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun _ _ h ↦ wedgeProductTrivial_quotient_eq (Subtype.ext_iff.mp h), fun ⟨_, hci, _, htriv⟩ ↦ by
      obtain ⟨S₁, T, rfl⟩ := exists_eq_wedgeProductTrivial_of_isCosetInvariant hci
      rw [SchurRing.subring_wedgeProductTrivial] at htriv
      have hS₁ : S₁ = SchurRing.trivial _ := by
        rw [← SchurRing.map_symm_map (sub4pFourEquiv p) S₁, htriv, map_trivial]
      refine ⟨T, Subtype.ext ?_⟩
      change SchurRing.wedgeProductTrivial (sub4pFour p) (SchurRing.trivial _) T =
        SchurRing.wedgeProductTrivial (sub4pFour p) S₁ T
      rw [hS₁]⟩),
    natCard_schurRing_eq_of_mulEquiv (quotSub4pFourEquiv p), schurRingCount_def p]

private lemma natCard_W4b {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {S : SchurRing (G4p p) // W4b p S} = 2 * schurRingCount p := by
  let U : SchurSection (G4p p) := ⟨sub4pTwo p, sub4pFour p, sub4pTwo_le_four p, inferInstance⟩
  have hcardU : Nat.card ((sub4pFour p).map (QuotientGroup.mk' (sub4pTwo p))) = 2 := by
    rw [← natCard_subgroup_map (quotSub4pTwoEquiv p), map_sub4pFour_quotTwo,
      natCard_top_prod_bot, natCard_zmodMul 2]
  let f : {T : SchurRing (G4p p ⧸ sub4pTwo p) //
      T.IsSubgroup ((sub4pFour p).map (QuotientGroup.mk' (sub4pTwo p)))} →
      {S : SchurRing (G4p p) // W4b p S} := fun ⟨T, hUT⟩ ↦
    ⟨SchurRing.wedgeProduct U (SchurRing.discrete (sub4pFour p)) T (isSubgroup_discrete _) hUT
        (schurRing_eq_of_card_le_two (by rw [hcardU]) _ _),
      isCosetInvariant_wedgeProduct U _ T _ hUT _,
      SchurRing.isSubgroup_upper_wedgeProduct U _ T _ hUT _, by
        rw [SchurRing.subring_upper_wedgeProduct, map_discrete]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      have h' := Subtype.ext_iff.mp h; dsimp only [f] at h'
      exact Subtype.ext (wedgeProduct_quotient_eq U h'),
     fun ⟨_, hci, _, hdisc⟩ ↦ by
      obtain ⟨S₀, T, hLS, hUT, hcompat, rfl⟩ := exists_eq_wedgeProduct_of_isCosetInvariant U hci
      rw [SchurRing.subring_upper_wedgeProduct] at hdisc
      have hS₀ : S₀ = SchurRing.discrete (sub4pFour p) := by
        rw [← SchurRing.map_symm_map (sub4pFourEquiv p) S₀, hdisc, map_discrete]
      exact ⟨⟨T, hUT⟩, Subtype.ext (wedgeProduct_congr U hS₀.symm rfl)⟩⟩),
    natCard_isSubgroup_eq_of_mulEquiv (quotSub4pTwoEquiv p), map_sub4pFour_quotTwo,
    natCard_schurRing_two_mul_prime_isSubgroup_two hp hp2]

private lemma natCard_W4 {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {S : SchurRing (G4p p) // W4 p S} = 3 * schurRingCount p := by
  have hdisj : ∀ S : SchurRing (G4p p), ¬ (W4a p S ∧ W4b p S) := fun _ ⟨⟨_, _, hT⟩, ⟨_, _, hD⟩⟩ ↦
    trivial_ne_discrete_zmod4 (hT.symm.trans hD)
  rw [show (fun S ↦ W4 p S) = (fun S ↦ W4a p S ∨ W4b p S) from rfl,
    natCard_or_of_disjoint hdisj, natCard_W4a, natCard_W4b hp hp2]; ring

private lemma natCard_W2pa {p : ℕ} [NeZero p] :
    Nat.card {S : SchurRing (G4p p) // W2pa p S} = 1 := by
  have hcardQ : Nat.card (G4p p ⧸ sub4pTwoPrime p) = 2 := by
    rw [Nat.card_congr (quotSub4pTwoPrimeEquiv p).toEquiv, natCard_zmodMul 2]
  have : Unique {S : SchurRing (G4p p) // W2pa p S} :=
    ⟨⟨⟨SchurRing.wedgeProductTrivial (sub4pTwoPrime p) (SchurRing.trivial _) (SchurRing.trivial _),
        isCosetInvariant_wedgeProductTrivial _ _ _, SchurRing.isSubgroup_wedgeProductTrivial _ _ _,
        SchurRing.subring_wedgeProductTrivial _ _ _⟩⟩,
      fun ⟨_, hci, _, htriv⟩ ↦ by
        obtain ⟨S₀, T, rfl⟩ := exists_eq_wedgeProductTrivial_of_isCosetInvariant hci
        rw [SchurRing.subring_wedgeProductTrivial] at htriv
        refine Subtype.ext ?_
        change SchurRing.wedgeProductTrivial (sub4pTwoPrime p) S₀ T =
          SchurRing.wedgeProductTrivial (sub4pTwoPrime p) (SchurRing.trivial _)
            (SchurRing.trivial _)
        rw [htriv, eq_trivial_of_card_le_two (by rw [hcardQ]) T]⟩
  exact Nat.card_unique

private lemma natCard_W2pbTwo {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {S : SchurRing (G4p p) // W2pbTwo p S} = 2 * schurRingCount p := by
  let U : SchurSection (G4p p) :=
    ⟨sub4pTwo p, sub4pTwoPrime p, sub4pTwo_le_twoPrime p, inferInstance⟩
  let f : {T : SchurRing (G4p p ⧸ sub4pTwo p) //
      T.IsSubgroup ((sub4pTwoPrime p).map (QuotientGroup.mk' (sub4pTwo p)))} →
      {S : SchurRing (G4p p) // W2pbTwo p S} := fun ⟨T, hUT⟩ ↦
    let S' := (T.subring _ hUT).map (sub4pTwoPrimeQuotTwoEquiv p)
    have hcompat : ((buildTwoPrimeRing S').quotient _ (buildTwoPrimeRing_isSubgroup_two S')).map
        (quotientSubgroupOfMulEquiv (sub4pTwo p) (sub4pTwoPrime p)) = T.subring _ hUT :=
      (SchurRing.mapEquiv (sub4pTwoPrimeQuotTwoEquiv p)).injective (by
        rw [SchurRing.mapEquiv_apply, SchurRing.mapEquiv_apply]
        exact map_quotient_buildTwoPrimeRing S' (buildTwoPrimeRing_isSubgroup_two S'))
    ⟨SchurRing.wedgeProduct U (buildTwoPrimeRing S') T (buildTwoPrimeRing_isSubgroup_two S')
        hUT hcompat, SchurRing.isSubgroup_lower_wedgeProduct U _ T _ hUT hcompat,
      isSubgroup_of_subring_isSubgroup (sub4pPrime_le_twoPrime p)
        (SchurRing.isSubgroup_upper_wedgeProduct U _ T _ hUT hcompat)
        (by rw [SchurRing.subring_upper_wedgeProduct]; exact buildTwoPrimeRing_isSubgroup_prime S'),
      SchurRing.isSubgroup_upper_wedgeProduct U _ T _ hUT hcompat,
      isCosetInvariant_wedgeProduct U _ T _ hUT hcompat⟩
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      have h' := Subtype.ext_iff.mp h; dsimp only [f] at h'
      exact Subtype.ext (wedgeProduct_quotient_eq U h'),
     fun ⟨_, _, hp', h2p, hci⟩ ↦ by
      obtain ⟨S₀, T, hLS, hUT, hcompat, rfl⟩ := exists_eq_wedgeProduct_of_isCosetInvariant U hci
      have hPS : S₀.IsSubgroup ((sub4pPrime p).subgroupOf (sub4pTwoPrime p)) := by
        have hsub := isSubgroup_subgroupOf_subring hp' h2p
        rwa [SchurRing.subring_upper_wedgeProduct] at hsub
      obtain ⟨S', hS₀⟩ := subring_sub4pTwoPrime_eq_build hp hp2 hLS hPS
      have hS' : S' = (T.subring _ hUT).map (sub4pTwoPrimeQuotTwoEquiv p) := by
        subst hS₀; have hm := congrArg (SchurRing.map (sub4pTwoPrimeQuotTwoEquiv p)) hcompat
        rwa [map_quotient_buildTwoPrimeRing S' hLS] at hm
      exact ⟨⟨T, hUT⟩, Subtype.ext (wedgeProduct_congr U (by rw [hS₀, hS']) rfl)⟩⟩),
    natCard_isSubgroup_eq_of_mulEquiv (quotSub4pTwoEquiv p), map_sub4pTwoPrime_quotTwo,
    natCard_schurRing_two_mul_prime_isSubgroup_prime hp hp2]

private lemma natCard_W2pbPrime {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {S : SchurRing (G4p p) // W2pbPrime p S} = 2 * schurRingCount p := by
  let U : SchurSection (G4p p) :=
    ⟨sub4pPrime p, sub4pTwoPrime p, sub4pPrime_le_twoPrime p, inferInstance⟩
  have hcardU : Nat.card ((sub4pTwoPrime p).map (QuotientGroup.mk' (sub4pPrime p))) = 2 := by
    rw [← natCard_subgroup_map (quotSub4pPrimeEquiv p), map_sub4pTwoPrime_quotPrime,
      natCard_zmod4Subgroup2]
  let f : SchurRing (Multiplicative (ZMod p)) ×
      {T : SchurRing (G4p p ⧸ sub4pPrime p) //
        T.IsSubgroup ((sub4pTwoPrime p).map (QuotientGroup.mk' (sub4pPrime p)))} →
      {S : SchurRing (G4p p) // W2pbPrime p S} := fun ⟨S', T, hUT⟩ ↦
    ⟨SchurRing.wedgeProduct U (buildTwoPrimeRing S') T (buildTwoPrimeRing_isSubgroup_prime S')
        hUT (schurRing_eq_of_card_le_two (by rw [hcardU]) _ _),
      isSubgroup_of_subring_isSubgroup (sub4pTwo_le_twoPrime p)
        (SchurRing.isSubgroup_upper_wedgeProduct U _ T _ hUT _)
        (by rw [SchurRing.subring_upper_wedgeProduct]; exact buildTwoPrimeRing_isSubgroup_two S'),
      SchurRing.isSubgroup_lower_wedgeProduct U _ T _ hUT _,
      SchurRing.isSubgroup_upper_wedgeProduct U _ T _ hUT _,
      isCosetInvariant_wedgeProduct U _ T _ hUT _⟩
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
      have h' := Subtype.ext_iff.mp h; dsimp only [f] at h'
      exact Prod.ext (buildTwoPrimeRing_injective (wedgeProduct_subring_eq U h'))
        (Subtype.ext (wedgeProduct_quotient_eq U h')),
     fun ⟨_, h2, _, h2p, hci⟩ ↦ by
      obtain ⟨S₀, T, hLS, hUT, hcompat, rfl⟩ := exists_eq_wedgeProduct_of_isCosetInvariant U hci
      have h2S : S₀.IsSubgroup ((sub4pTwo p).subgroupOf (sub4pTwoPrime p)) := by
        have hsub := isSubgroup_subgroupOf_subring h2 h2p
        rwa [SchurRing.subring_upper_wedgeProduct] at hsub
      obtain ⟨S', hS₀⟩ := subring_sub4pTwoPrime_eq_build hp hp2 h2S hLS
      exact ⟨(S', ⟨T, hUT⟩), Subtype.ext (wedgeProduct_congr U hS₀.symm rfl)⟩⟩), Nat.card_prod,
    natCard_isSubgroup_eq_of_mulEquiv (quotSub4pPrimeEquiv p), map_sub4pTwoPrime_quotPrime,
    natCard_schurRing_zmod4_isSubgroup_two, schurRingCount_def p, mul_comm]

private lemma natCard_W2pb_and {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {S : SchurRing (G4p p) // W2pbTwo p S ∧ W2pbPrime p S} = schurRingCount p := by
  have hcardQ : Nat.card (G4p p ⧸ sub4pTwoPrime p) = 2 := by
    rw [Nat.card_congr (quotSub4pTwoPrimeEquiv p).toEquiv, natCard_zmodMul 2]
  let f : SchurRing (Multiplicative (ZMod p)) →
      {S : SchurRing (G4p p) // W2pbTwo p S ∧ W2pbPrime p S} := fun S' ↦
    let B := buildTwoPrimeRing S'
    let S := SchurRing.wedgeProductTrivial (sub4pTwoPrime p) B (SchurRing.trivial _)
    have h2p := SchurRing.isSubgroup_wedgeProductTrivial (sub4pTwoPrime p) B (SchurRing.trivial _)
    have h2 : S.IsSubgroup (sub4pTwo p) := isSubgroup_of_subring_isSubgroup (sub4pTwo_le_twoPrime p)
      h2p (by rw [SchurRing.subring_wedgeProductTrivial]; exact buildTwoPrimeRing_isSubgroup_two S')
    have hp' : S.IsSubgroup (sub4pPrime p) := isSubgroup_of_subring_isSubgroup
      (sub4pPrime_le_twoPrime p) h2p
      (by rw [SchurRing.subring_wedgeProductTrivial]; exact buildTwoPrimeRing_isSubgroup_prime S')
    have hci := isCosetInvariant_wedgeProductTrivial (sub4pTwoPrime p) B (SchurRing.trivial _)
    ⟨S, ⟨h2, hp', h2p, isCosetInvariant_mono_left (sub4pTwo_le_twoPrime p) h2 hci⟩,
      ⟨h2, hp', h2p, isCosetInvariant_mono_left (sub4pPrime_le_twoPrime p) hp' hci⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f
    ⟨fun _ _ h ↦ buildTwoPrimeRing_injective
        (wedgeProductTrivial_subring_eq (Subtype.ext_iff.mp h)),
     fun ⟨S, ⟨h2, hp', h2p, hci2⟩, ⟨_, _, _, hcip⟩⟩ ↦ by
      have hci2p : IsCosetInvariant S (sub4pTwoPrime p) (sub4pTwoPrime p) :=
        (isCosetInvariant_iff _ _ _).mpr ⟨h2p, h2p, fun C hC hnot x hx ⟨a, b⟩ hab ↦ by
          have h1 := hci2.mul_mem hC hnot hx
            ((mem_sub4pTwo_iff (a, 1)).mpr ⟨(mem_sub4pTwoPrime_iff (a, b)).mp hab, rfl⟩)
          simpa [mul_assoc] using
            hcip.mul_mem hC hnot h1 ((mem_sub4pPrime_iff (1, b)).mpr rfl)⟩
      obtain ⟨S₀, T, rfl⟩ := exists_eq_wedgeProductTrivial_of_isCosetInvariant hci2p
      have h2S : S₀.IsSubgroup ((sub4pTwo p).subgroupOf (sub4pTwoPrime p)) := by
        have h := isSubgroup_subgroupOf_subring h2 h2p
        rwa [SchurRing.subring_wedgeProductTrivial] at h
      have hPS : S₀.IsSubgroup ((sub4pPrime p).subgroupOf (sub4pTwoPrime p)) := by
        have h := isSubgroup_subgroupOf_subring hp' h2p
        rwa [SchurRing.subring_wedgeProductTrivial] at h
      obtain ⟨S', hS₀⟩ := subring_sub4pTwoPrime_eq_build hp hp2 h2S hPS
      refine ⟨S', Subtype.ext ?_⟩
      change SchurRing.wedgeProductTrivial (sub4pTwoPrime p) (buildTwoPrimeRing S')
          (SchurRing.trivial _) =
        SchurRing.wedgeProductTrivial (sub4pTwoPrime p) S₀ T
      rw [hS₀, eq_trivial_of_card_le_two (by rw [hcardQ]) T]⟩),
    schurRingCount_def p]

private lemma natCard_W2p {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {S : SchurRing (G4p p) // W2p p S} = 3 * schurRingCount p + 1 := by
  have hpb : Nat.card {S : SchurRing (G4p p) // W2pb p S} = 3 * schurRingCount p := by
    have h := natCard_or_add_and (W2pbTwo p) (W2pbPrime p)
    rw [natCard_W2pbTwo hp hp2, natCard_W2pbPrime hp hp2, natCard_W2pb_and hp hp2] at h
    change Nat.card {S : SchurRing (G4p p) // W2pbTwo p S ∨ W2pbPrime p S} = _; omega
  have hdisj : ∀ S : SchurRing (G4p p), ¬ (W2pa p S ∧ W2pb p S) := fun _ ⟨ha, hb⟩ ↦
    not_isSubgroup_two_of_W2pa hp ha (hb.elim (fun h ↦ h.1) (fun h ↦ h.1))
  rw [show (fun S ↦ W2p p S) = (fun S ↦ W2pa p S ∨ W2pb p S) from rfl,
    natCard_or_of_disjoint hdisj, natCard_W2pa, hpb]; ring

/-- For an odd prime `p`, the number of wedge-decomposable Schur rings over
$\mathcal{Z}_4 \times \mathcal{Z}_p$ is $12\Omega(p) + 2$. -/
theorem natCard_wedgeDecomposable_four_mul_prime {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {S : SchurRing (Multiplicative (ZMod 4) × Multiplicative (ZMod p)) //
      S.IsWedgeDecomposable} = 12 * schurRingCount p + 2 := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  rw [Nat.card_congr (Equiv.subtypeEquivRight (isWedgeDecomposable_iff_core_partition hp hp2))]
  have hnpW2 : ∀ {S}, W2 p S → ¬ S.IsSubgroup (sub4pPrime p) := fun h ↦
    not_isSubgroup_of_isCosetInvariant h (L := sub4pPrime p) (x := (1, b₀))
      (k := (Multiplicative.ofAdd (2 : ZMod 4), 1)) (by simp) (by simp [hb₀]) (by simp)
      (by simp [zmod4_two_ne_zero])
  have hn2pW4a : ∀ {S}, W4a p S → ¬ S.IsSubgroup (sub4pTwoPrime p) := fun h ↦
    not_isSubgroup_of_isCosetInvariant h.1 (L := sub4pTwoPrime p) (x := (1, b₀))
      (k := (Multiplicative.ofAdd (1 : ZMod 4), 1)) (by simp) (by simp [hb₀]) (by simp)
      (by simp [zmod4_one_ne_two])
  have hd1 : ∀ S, ¬ (W2 p S ∧ (Wp p S ∨ W4 p S ∨ W2p p S)) := fun S ⟨h2, hr⟩ ↦ by
    rcases hr with hp' | (h4a | h4b) | (h2pa | h2pb)
    exacts [hnpW2 h2 hp'.isSubgroup_left, not_isSubgroup_two_of_W4a h4a h2.isSubgroup_left,
      disjoint_W2_W4b S ⟨h2, h4b⟩, not_isSubgroup_two_of_W2pa hp h2pa h2.isSubgroup_left,
      hnpW2 h2 (h2pb.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1))]
  have hd2 : ∀ S, ¬ (Wp p S ∧ (W4 p S ∨ W2p p S)) := fun S ⟨hp', hr⟩ ↦ by
    have hn4 : ¬ S.IsSubgroup (sub4pFour p) := not_isSubgroup_of_isCosetInvariant hp'
      (L := sub4pFour p) (x := (Multiplicative.ofAdd (2 : ZMod 4), 1)) (k := (1, b₀))
      (by simp) (by simp [zmod4_two_ne_zero]) (by simp) (by simp [hb₀])
    have hn2 : ¬ S.IsSubgroup (sub4pTwo p) := not_isSubgroup_of_isCosetInvariant hp'
      (L := sub4pTwo p) (x := (Multiplicative.ofAdd (2 : ZMod 4), 1)) (k := (1, b₀))
      (by simp) (by simp [zmod4_two_ne_zero]) (by simp) (by simp [hb₀])
    rcases hr with (h4a | h4b) | (h2pa | h2pb)
    exacts [hn4 h4a.1.isSubgroup_right, hn4 h4b.1.isSubgroup_right,
      not_isSubgroup_prime_of_W2pa hp h2pa hp'.isSubgroup_left,
      hn2 (h2pb.elim (fun h ↦ h.1) (fun h ↦ h.1))]
  have hd3 : ∀ S, ¬ (W4 p S ∧ W2p p S) := fun S ⟨h4, h2p⟩ ↦ by
    rcases h4 with h4a | h4b <;> rcases h2p with h2pa | h2pb
    exacts [hn2pW4a h4a h2pa.1.isSubgroup_right,
      hn2pW4a h4a (h2pb.elim (fun h ↦ h.2.2.1) (fun h ↦ h.2.2.1)),
      not_isSubgroup_two_of_W2pa hp h2pa h4b.1.isSubgroup_left,
      not_isSubgroup_of_isCosetInvariant h4b.1 (L := sub4pPrime p) (x := (1, b₀))
        (k := (Multiplicative.ofAdd (2 : ZMod 4), 1)) (by simp) (by simp [hb₀]) (by simp)
        (by simp [zmod4_two_ne_zero]) (h2pb.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1))]
  rw [natCard_or_of_disjoint hd1, natCard_or_of_disjoint hd2, natCard_or_of_disjoint hd3,
    natCard_W2 hp hp2, natCard_Wp, natCard_W4 hp hp2, natCard_W2p hp hp2]; ring

end OrderFourPrimeWedgeCount

end Papers.arxiv_2005_06373
