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

public import Papers.arxiv_2005_06373.ExampleSemiprime

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2005_06373.SemiprimeCorollaries

/-!
# Explicit Enumeration of Schur Rings over Cyclic Groups of Orders 4 and 6

This module provides shared `ZMod` Schur-ring relation and wedge-product helpers together with
the complete, duplicate-free explicit enumerations of Schur rings over:

1. $\mathcal{Z}_4$ ($\Omega(4) = 3$): $\mathcal{Z}_4^0$, $\mathcal{Z}_2 \wedge \mathcal{Z}_2
   (= \mathcal{Z}_4^\pm)$, and $\mathcal{Z}_4$.
2. $\mathcal{Z}_6$ ($\Omega(6) = 7$):
   $\mathcal{Z}_2 \wedge \mathcal{Z}_3^0$, $\mathcal{Z}_2 \wedge \mathcal{Z}_3$,
   $\mathcal{Z}_3^0 \wedge \mathcal{Z}_2$, $\mathcal{Z}_3 \wedge \mathcal{Z}_2$,
   $\mathcal{Z}_6^0$, $\mathcal{Z}_2 \times \mathcal{Z}_3^0\ (= \mathcal{Z}_6^\pm)$, and
   $\mathcal{Z}_2 \times \mathcal{Z}_3\ (= \mathcal{Z}_6)$.

The enumeration over $\mathcal{Z}_{12}$ ($\Omega(12) = 32$) lives in
`Papers.arxiv_2005_06373.ExampleTwelve`.

## Main declarations

* Shared `ZMod` Schur-ring relation, wedge, and list-membership helpers: `sameClass`,
  `ext_sameClass`, `ext_sameClass_zmod`, `sameClass_discrete_iff`, `sameClass_trivial_iff`,
  `sameClass_conjugateInverse_iff`, `sameClass_automorphic_iff`, `sameClass_map_iff`,
  `sameClass_map_symm_iff`, `sameClass_prod_iff`, `mem_list_of_nodup_of_card_eq`,
  `zmodCastMulHom`, `zmodSubgroup`, `zmodQuotEquiv`, `zmodSubgroupEquiv`, `zmodWedge`,
  `sameClass_zmodWedge`, `zmodWedgeSec`, `sameClass_zmodWedgeSec`,
  `isWedgeDecomposable_zmodWedge`, `isWedgeDecomposable_zmodWedgeSec`, `relDiscrete`,
  `relTrivial`, `relConjInv`, `relWedge`, `relWedgeSec`, `sameClass_discrete_zmod`,
  `sameClass_trivial_zmod`, `sameClass_conjInv_zmod`, `sameClass_zmodWedge_rel`,
  `sameClass_zmodWedgeSec_rel`, `nodup_of_sameClass_rel`.
* `z4Wedge22`, `z4Wedge22_eq_conjugateInverse`, `z4SchurRings`, `z4SchurRings_def`,
  `z4SchurRings_length`, `z4SchurRings_nodup`, `mem_z4SchurRings`.
* `z6EquivProd`, `z6EquivProd_ofAdd`, `z6Wedge23`, `z6Wedge23_def`, `z6Wedge32`, `z6Wedge32_def`,
  `z6Prod23`, `z6Prod23_def`, `z6Prod23_trivial_eq_conjugateInverse`, `z6Prod23_discrete`,
  `z6SchurRings`, `z6SchurRings_def`, `schurRingCount_six`, `z6SchurRings_length`,
  `z6SchurRings_nodup`, `mem_z6SchurRings`.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 4, Example 4.1 (lines 323–332): complete enumeration over $\mathcal{Z}_6$ (and
    prerequisites over $\mathcal{Z}_4$).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (quotientSubgroupOfMulEquiv
  coe_quotientSubgroupOfMulEquiv_mk)

private local instance (n : ℕ) [n.AtLeastTwo] : Nontrivial (ZMod n) :=
  ZMod.nontrivial_iff.mpr (Nat.ne_of_gt Nat.AtLeastTwo.one_lt)

section GeneralHelpers
private abbrev Z2 := Multiplicative (ZMod 2)
private abbrev Z3 := Multiplicative (ZMod 3)
private abbrev Z4 := Multiplicative (ZMod 4)
private abbrev Z6 := Multiplicative (ZMod 6)
/-- Equivalence relation expressing that `g₁` and `g₂` belong to the same `S`-class. -/
def sameClass {G : Type*} [Group G] [Finite G] (S : SchurRing G) (g₁ g₂ : G) : Prop :=
  ∃ C ∈ S.classes, g₁ ∈ C ∧ g₂ ∈ C
private lemma sameClass_iff_mem_unique {G : Type*} [Group G] [Finite G]
    (S : SchurRing G) {C : Set G} (hC : C ∈ S.classes) {x y : G} (hx : x ∈ C) :
    sameClass S x y ↔ y ∈ C :=
  ⟨fun ⟨_, hD, hxD, hyD⟩ ↦ S.eq_of_mem_classes_of_mem hD hC hxD hx ▸ hyD,
   fun hy ↦ ⟨C, hC, hx, hy⟩⟩
/-- Two Schur rings over a finite group coincide if and only if they have the same class
relation `sameClass`. -/
theorem ext_sameClass {G : Type*} [Group G] [Finite G] {S₁ S₂ : SchurRing G}
    (h : ∀ x y : G, sameClass S₁ x y ↔ sameClass S₂ x y) : S₁ = S₂ := by
  apply SchurRing.ext_classes; ext C
  refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · obtain ⟨x, hx⟩ := S₁.nonempty_of_mem_classes hC
    obtain ⟨D, ⟨hD, hxD⟩, _⟩ := S₂.isPartition_classes.2 x
    have hCD : C = D := Set.ext fun y ↦ by
      rw [← sameClass_iff_mem_unique S₁ hC hx, ← sameClass_iff_mem_unique S₂ hD hxD, h x y]
    exact hCD ▸ hD
  · obtain ⟨x, hx⟩ := S₂.nonempty_of_mem_classes hC
    obtain ⟨D, ⟨hD, hxD⟩, _⟩ := S₁.isPartition_classes.2 x
    have hCD : C = D := Set.ext fun y ↦ by
      rw [← sameClass_iff_mem_unique S₂ hC hx, ← sameClass_iff_mem_unique S₁ hD hxD, h x y]
    exact hCD ▸ hD
/-- Extensionality by `sameClass` over `Multiplicative (ZMod n)`. -/
theorem ext_sameClass_zmod {n : ℕ} [NeZero n]
    {S₁ S₂ : SchurRing (Multiplicative (ZMod n))}
    (h : ∀ a b : ZMod n,
      sameClass S₁ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
        sameClass S₂ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)) : S₁ = S₂ :=
  ext_sameClass fun x y ↦ by simpa only [ofAdd_toAdd] using h x.toAdd y.toAdd
/-- Characterization of `sameClass` for `SchurRing.discrete`. -/
theorem sameClass_discrete_iff {G : Type*} [Group G] [Finite G] {g₁ g₂ : G} :
    sameClass (SchurRing.discrete G) g₁ g₂ ↔ g₁ = g₂ :=
  ⟨fun ⟨_, hC, h1, h2⟩ ↦ by
      rw [SchurRing.discrete_classes] at hC; obtain ⟨g, rfl⟩ := hC
      exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm,
   fun h ↦ h ▸ ⟨{g₁}, by rw [SchurRing.discrete_classes]; exact ⟨g₁, rfl⟩, rfl, rfl⟩⟩
/-- Characterization of `sameClass` for `SchurRing.trivial` on nontrivial finite groups. -/
theorem sameClass_trivial_iff {G : Type*} [Group G] [Finite G] [Nontrivial G] {g₁ g₂ : G} :
    sameClass (SchurRing.trivial G) g₁ g₂ ↔ (g₁ = 1 ∧ g₂ = 1) ∨ (g₁ ≠ 1 ∧ g₂ ≠ 1) := by
  refine ⟨fun ⟨C, hC, h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [SchurRing.trivial_classes_of_nontrivial] at hC
    rcases hC with rfl | hC
    · exact Or.inl ⟨Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2⟩
    · rw [Set.mem_singleton_iff.mp hC] at h1 h2; exact Or.inr ⟨h1, h2⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · exact ⟨{1}, (SchurRing.trivial G).singleton_one_mem_classes, rfl, rfl⟩
    · exact ⟨({1} : Set G)ᶜ, by rw [SchurRing.trivial_classes_of_nontrivial]; simp, h1, h2⟩
/-- Characterization of `sameClass` for `SchurRing.conjugateInverse`. -/
theorem sameClass_conjugateInverse_iff {G : Type*} [CommGroup G] [Finite G] {g₁ g₂ : G} :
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
/-- Characterization of `sameClass` for `SchurRing.automorphic`. -/
theorem sameClass_automorphic_iff {G : Type*} [Group G] [Finite G]
    (H : Subgroup (MulAut G)) {g₁ g₂ : G} :
    sameClass (SchurRing.automorphic H) g₁ g₂ ↔ ∃ φ ∈ H, φ g₁ = g₂ :=
  SchurRing.same_automorphic_class_iff H
/-- Characterization of `sameClass` under transport `SchurRing.map`. -/
theorem sameClass_map_iff {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (S : SchurRing G₁) (g₁ g₂ : G₁) :
    sameClass (S.map e) (e g₁) (e g₂) ↔ sameClass S g₁ g₂ :=
  ⟨fun ⟨_, hL, h1, h2⟩ ↦ by
      obtain ⟨C, hC, rfl⟩ := (SchurRing.mem_map_classes_iff e S).mp hL
      obtain ⟨_, hx₁, he₁⟩ := h1; obtain ⟨_, hx₂, he₂⟩ := h2
      exact ⟨C, hC, e.injective he₁ ▸ hx₁, e.injective he₂ ▸ hx₂⟩,
   fun ⟨C, hC, h1, h2⟩ ↦ ⟨e '' C, (SchurRing.mem_map_classes_iff e S).mpr ⟨C, hC, rfl⟩,
      ⟨g₁, h1, rfl⟩, ⟨g₂, h2, rfl⟩⟩⟩
/-- Characterization of `sameClass` under inverse transport `S.map e.symm`. -/
theorem sameClass_map_symm_iff {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (S : SchurRing G₂) (g₁ g₂ : G₁) :
    sameClass (S.map e.symm) g₁ g₂ ↔ sameClass S (e g₁) (e g₂) := by
  simpa only [MulEquiv.symm_apply_apply] using sameClass_map_iff e.symm S (e g₁) (e g₂)
/-- Characterization of `sameClass` for direct products `S₁.prod S₂`. -/
theorem sameClass_prod_iff {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) (p₁ p₂ : G₁ × G₂) :
    sameClass (S₁.prod S₂) p₁ p₂ ↔ sameClass S₁ p₁.1 p₂.1 ∧ sameClass S₂ p₁.2 p₂.2 :=
  ⟨fun ⟨_, hC, h1, h2⟩ ↦ by
      obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := (SchurRing.mem_prod_classes_iff S₁ S₂).mp hC
      exact ⟨⟨C₁, hC₁, h1.1, h2.1⟩, ⟨C₂, hC₂, h1.2, h2.2⟩⟩,
   fun ⟨⟨C₁, hC₁, h11, h21⟩, ⟨C₂, hC₂, h12, h22⟩⟩ ↦
      ⟨C₁ ×ˢ C₂, (SchurRing.mem_prod_classes_iff S₁ S₂).mpr ⟨C₁, hC₁, C₂, hC₂, rfl⟩,
        ⟨h11, h12⟩, ⟨h21, h22⟩⟩⟩
private lemma sameClass_subring_iff {G : Type*} [Group G] [Finite G]
    (S : SchurRing G) (H : Subgroup G) (hH : S.IsSubgroup H) (u v : H) :
    sameClass (S.subring H hH) u v ↔ sameClass S u.1 v.1 := by
  refine ⟨fun ⟨K, hK, hu, hv⟩ ↦ ?_, fun ⟨C, hC, hu, hv⟩ ↦ ?_⟩
  · rw [SchurRing.subring_classes] at hK
    exact ⟨Subtype.val '' K, hK, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  · have hCH : C ⊆ (H : Set G) :=
      SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hH C hC ⟨u.1, hu, u.2⟩
    have himg : (Subtype.val : H → G) '' (Subtype.val ⁻¹' C) = C :=
      Set.image_preimage_eq_iff.mpr fun g hg ↦ ⟨⟨g, hCH hg⟩, rfl⟩
    exact ⟨Subtype.val ⁻¹' C, by rw [SchurRing.subring_classes]; simpa [himg] using hC, hu, hv⟩
private lemma sameClass_quotient_iff {G : Type*} [Group G] [Finite G]
    (R : SchurRing G) (N : Subgroup G) [N.Normal] (hN : R.IsSubgroup N) (u v : G) :
    sameClass (R.quotient N hN) (QuotientGroup.mk' N u) (QuotientGroup.mk' N v) ↔
      ∃ w : G, sameClass R u w ∧ QuotientGroup.mk' N w = QuotientGroup.mk' N v := by
  refine ⟨fun ⟨L, hL, huL, hvL⟩ ↦ ?_, fun ⟨w, ⟨D, hD, huD, hwD⟩, hqw⟩ ↦ ?_⟩
  · obtain ⟨D, ⟨hD, huD⟩, _⟩ := R.isPartition_classes.2 u
    have hDL : (QuotientGroup.mk' N) '' D = L :=
      (R.quotient N hN).eq_of_mem_classes_of_mem
        ((SchurRing.mem_quotient_classes_iff R N hN).mpr ⟨D, hD, rfl⟩) hL ⟨u, huD, rfl⟩ huL
    obtain ⟨w, hwD, hqw⟩ := hDL.symm ▸ hvL
    exact ⟨w, ⟨D, hD, huD, hwD⟩, hqw⟩
  · exact ⟨(QuotientGroup.mk' N) '' D,
      (SchurRing.mem_quotient_classes_iff R N hN).mpr ⟨D, hD, rfl⟩,
      ⟨u, huD, rfl⟩, ⟨w, hwD, hqw⟩⟩

private lemma sameClass_wedgeProduct_iff {G : Type*} [CommGroup G] [Finite G]
    (U : SchurSection G) (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT)
    (x y : G) :
    sameClass (SchurRing.wedgeProduct U S T hLS hUT hcompat) x y ↔
      (∃ (hx : x ∈ U.upper) (hy : y ∈ U.upper), sameClass S ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (x ∉ U.upper ∧ y ∉ U.upper ∧
          sameClass T (QuotientGroup.mk' U.lower x) (QuotientGroup.mk' U.lower y)) := by
  have hmk_mem : ∀ z : G, QuotientGroup.mk' U.lower z ∈ U.upper.map (QuotientGroup.mk' U.lower) ↔
      z ∈ U.upper := fun z ↦ by
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
    have hdiv : u⁻¹ * z ∈ U.lower := (QuotientGroup.eq).mp (by simpa using heq)
    simpa using U.upper.mul_mem hu (U.le hdiv)
  constructor
  · rintro ⟨C, hC, hxC, hyC⟩
    rcases (SchurRing.mem_wedgeProduct_classes_iff U S T hLS hUT hcompat).mp hC with
      ⟨K, hK, rfl⟩ | ⟨L, hL, hLnot, rfl⟩
    · obtain ⟨⟨_, hx⟩, hxK, rfl⟩ := hxC; obtain ⟨⟨_, hy⟩, hyK, rfl⟩ := hyC
      exact Or.inl ⟨hx, hy, ⟨K, hK, hxK, hyK⟩⟩
    · have hdisj : Disjoint L (U.upper.map (QuotientGroup.mk' U.lower) : Set (G ⧸ U.lower)) :=
        (T.subset_or_disjoint_of_isSubgroup hUT hL).resolve_left hLnot
      exact Or.inr ⟨fun hx ↦ Set.disjoint_left.mp hdisj hxC ((hmk_mem x).mpr hx),
        fun hy ↦ Set.disjoint_left.mp hdisj hyC ((hmk_mem y).mpr hy), ⟨L, hL, hxC, hyC⟩⟩
  · rintro (⟨hx, hy, K, hK, hxK, hyK⟩ | ⟨hx, _, L, hL, hxL, hyL⟩)
    · exact ⟨Subtype.val '' K,
        (SchurRing.mem_wedgeProduct_classes_iff U S T hLS hUT hcompat).mpr (Or.inl ⟨K, hK, rfl⟩),
        ⟨⟨x, hx⟩, hxK, rfl⟩, ⟨⟨y, hy⟩, hyK, rfl⟩⟩
    · have hLnot : ¬ L ⊆ (U.upper.map (QuotientGroup.mk' U.lower) : Set (G ⧸ U.lower)) :=
        fun hsub ↦ hx ((hmk_mem x).mp (hsub hxL))
      exact ⟨(QuotientGroup.mk' U.lower) ⁻¹' L,
        (SchurRing.mem_wedgeProduct_classes_iff U S T hLS hUT hcompat).mpr
          (Or.inr ⟨L, hL, hLnot, rfl⟩), hxL, hyL⟩
private lemma sameClass_wedgeProductTrivial_iff {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (S : SchurRing H) (T : SchurRing (G ⧸ H)) (x y : G) :
    sameClass (SchurRing.wedgeProductTrivial H S T) x y ↔
      (∃ (hx : x ∈ H) (hy : y ∈ H), sameClass S ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (x ∉ H ∧ y ∉ H ∧ sameClass T (QuotientGroup.mk' H x) (QuotientGroup.mk' H y)) := by
  constructor
  · rintro ⟨C, hC, hxC, hyC⟩
    rcases (SchurRing.mem_wedgeProductTrivial_classes_iff H S T).mp hC with
      ⟨K, hK, rfl⟩ | ⟨L, hL, hL1, rfl⟩
    · obtain ⟨⟨_, hx⟩, hxK, rfl⟩ := hxC; obtain ⟨⟨_, hy⟩, hyK, rfl⟩ := hyC
      exact Or.inl ⟨hx, hy, ⟨K, hK, hxK, hyK⟩⟩
    · have hnot1 : (1 : G ⧸ H) ∉ L := fun h1 ↦
        hL1 (T.eq_of_mem_classes_of_mem hL T.singleton_one_mem_classes h1 rfl)
      exact Or.inr ⟨fun hx ↦ hnot1 (by simpa [(QuotientGroup.eq_one_iff x).mpr hx] using hxC),
        fun hy ↦ hnot1 (by simpa [(QuotientGroup.eq_one_iff y).mpr hy] using hyC),
        ⟨L, hL, hxC, hyC⟩⟩
  · rintro (⟨hx, hy, K, hK, hxK, hyK⟩ | ⟨hx, _, L, hL, hxL, hyL⟩)
    · exact ⟨Subtype.val '' K,
        (SchurRing.mem_wedgeProductTrivial_classes_iff H S T).mpr (Or.inl ⟨K, hK, rfl⟩),
        ⟨⟨x, hx⟩, hxK, rfl⟩, ⟨⟨y, hy⟩, hyK, rfl⟩⟩
    · have hL1 : L ≠ {1} := fun h ↦
        hx ((QuotientGroup.eq_one_iff x).mp (Set.mem_singleton_iff.mp (h ▸ hxL)))
      exact ⟨(QuotientGroup.mk' H) ⁻¹' L,
        (SchurRing.mem_wedgeProductTrivial_classes_iff H S T).mpr (Or.inr ⟨L, hL, hL1, rfl⟩),
        hxL, hyL⟩
private lemma eq_discrete_of_card_le_two {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G ≤ 2) (S : SchurRing G) : S = SchurRing.discrete G := by
  apply ext_sameClass; intro x y
  rw [sameClass_discrete_iff]
  refine ⟨fun ⟨C, hC, hxC, hyC⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    by_cases hx1 : x = 1
    · subst hx1
      have hC1 := S.eq_of_mem_classes_of_mem hC S.singleton_one_mem_classes hxC rfl
      exact hne (Set.mem_singleton_iff.mp (hC1 ▸ hyC)).symm
    · by_cases hy1 : y = 1
      · subst hy1
        have hC1 := S.eq_of_mem_classes_of_mem hC S.singleton_one_mem_classes hyC rfl
        exact hne (Set.mem_singleton_iff.mp (hC1 ▸ hxC))
      · classical
        let _ : Fintype G := Fintype.ofFinite G
        have h3 : 3 ≤ Fintype.card G := by
          have hcard : ({1, x, y} : Finset G).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
            simp [Ne.symm hx1, Ne.symm hy1]
          exact hcard ▸ Finset.card_le_card (Finset.subset_univ _)
        rw [Nat.card_eq_fintype_card] at hG; omega
  · subst h; obtain ⟨D, ⟨hD, hxD⟩, _⟩ := S.isPartition_classes.2 x; exact ⟨D, hD, hxD, hxD⟩
/-- Every element of a finite type `α` belongs to a duplicate-free list of length `Nat.card α`. -/
theorem mem_list_of_nodup_of_card_eq {α : Type*} [Finite α]
    {L : List α} (hnd : L.Nodup) (hlen : L.length = Nat.card α) (x : α) : x ∈ L := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hcard : L.toFinset.card = Fintype.card α := by
    rw [List.toFinset_card_of_nodup hnd, hlen, Nat.card_eq_fintype_card]
  exact List.mem_toFinset.mp (Finset.eq_univ_of_card L.toFinset hcard ▸ Finset.mem_univ x)
private lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype K := Fintype.ofFinite K
  have hsub : (H : Set G).toFinset ⊆ (K : Set G).toFinset := fun x hx ↦
    Set.mem_toFinset.mpr (hle (Set.mem_toFinset.mp hx))
  have hc : (H : Set G).toFinset.card = (K : Set G).toFinset.card := by
    rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact hcard
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hc.symm)
  ext x; simpa using congrArg (fun s : Finset G ↦ x ∈ s) heq
/-- Canonical projection homomorphism `Multiplicative (ZMod n) →* Multiplicative (ZMod m)` for
`m ∣ n`. -/
def zmodCastMulHom {n m : ℕ} (h : m ∣ n) :
    Multiplicative (ZMod n) →* Multiplicative (ZMod m) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom h (ZMod m)).toAddMonoidHom
/-- Kernel subgroup of `zmodCastMulHom h` inside `Multiplicative (ZMod n)` (order `n / m` when
`n ≠ 0`). -/
def zmodSubgroup {n m : ℕ} (h : m ∣ n) : Subgroup (Multiplicative (ZMod n)) :=
  (zmodCastMulHom h).ker
private lemma mem_zmodSubgroup_iff {n m : ℕ} (h : m ∣ n) (a : ZMod n) :
    Multiplicative.ofAdd a ∈ zmodSubgroup h ↔ ZMod.castHom h (ZMod m) a = 0 := Iff.rfl
private lemma dvd_val_of_castHom_eq_zero {n m : ℕ} [NeZero n] (h : m ∣ n)
    {a : ZMod n} (ha : ZMod.castHom h (ZMod m) a = 0) : m ∣ a.val := by
  have h1 := congrArg (ZMod.castHom h (ZMod m)) (ZMod.natCast_zmod_val a)
  rw [map_natCast] at h1
  exact (ZMod.natCast_eq_zero_iff a.val m).mp (h1.trans ha)
private lemma zmodSubgroup_le {n qh qk : ℕ} [NeZero n]
    (hqh : qh ∣ n) (hqk : qk ∣ n) (hdiv : qh ∣ qk) :
    zmodSubgroup hqk ≤ zmodSubgroup hqh := fun x hx ↦ by
  rw [← ofAdd_toAdd x, mem_zmodSubgroup_iff] at hx ⊢
  have hdvd : qh ∣ x.toAdd.val := dvd_trans hdiv (dvd_val_of_castHom_eq_zero hqk hx)
  rw [← ZMod.natCast_zmod_val x.toAdd, map_natCast]
  exact (ZMod.natCast_eq_zero_iff x.toAdd.val qh).mpr hdvd
/-- Canonical quotient isomorphism `(Multiplicative (ZMod n) ⧸ zmodSubgroup h) ≃*
Multiplicative (ZMod m)` for `m ∣ n`. -/
noncomputable def zmodQuotEquiv {n m : ℕ} (h : m ∣ n) :
    (Multiplicative (ZMod n) ⧸ zmodSubgroup h) ≃* Multiplicative (ZMod m) :=
  QuotientGroup.quotientKerEquivOfSurjective (zmodCastMulHom h) fun y ↦ by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective h y.toAdd
    exact ⟨Multiplicative.ofAdd x, congrArg Multiplicative.ofAdd hx⟩
private lemma zmodQuotEquiv_mk_ofAdd {n m : ℕ} (h : m ∣ n) (a : ZMod n) :
    zmodQuotEquiv h (QuotientGroup.mk' (zmodSubgroup h) (Multiplicative.ofAdd a)) =
      Multiplicative.ofAdd (ZMod.castHom h (ZMod m) a) := rfl
/-- Canonical isomorphism from `Multiplicative (ZMod d)` onto the order-`d` subgroup
`zmodSubgroup` of `Multiplicative (ZMod n)` whenever `d * m = n`. -/
def zmodSubgroupEquiv {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n]
    (hdm : d * m = n) :
    Multiplicative (ZMod d) ≃* zmodSubgroup ⟨d, hdm.symm.trans (mul_comm d m)⟩ where
  toFun x :=
    ⟨Multiplicative.ofAdd ((m : ZMod n) * (x.toAdd.val : ZMod n)), by
      rw [mem_zmodSubgroup_iff, map_mul, map_natCast, ZMod.natCast_self, zero_mul]⟩
  invFun y := Multiplicative.ofAdd ((y.1.toAdd.val / m : ℕ) : ZMod d)
  left_inv x := by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hlt : m * x.toAdd.val < n := by have := x.toAdd.val_lt; nlinarith
    have hval : ((m : ZMod n) * (x.toAdd.val : ZMod n)).val = m * x.toAdd.val := by
      rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt]
    change Multiplicative.ofAdd
      ((((m : ZMod n) * (x.toAdd.val : ZMod n)).val / m : ℕ) : ZMod d) = x
    rw [hval, Nat.mul_div_cancel_left _ hm_pos, ZMod.natCast_zmod_val]; rfl
  right_inv y := by
    apply Subtype.ext
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hdvd : m ∣ y.1.toAdd.val :=
      dvd_val_of_castHom_eq_zero ⟨d, hdm.symm.trans (mul_comm d m)⟩ y.2
    have hdiv_lt : y.1.toAdd.val / m < d :=
      (Nat.div_lt_iff_lt_mul hm_pos).mpr (lt_of_lt_of_eq y.1.toAdd.val_lt hdm.symm)
    change Multiplicative.ofAdd
      ((m : ZMod n) * (((y.1.toAdd.val / m : ℕ) : ZMod d).val : ZMod n)) = y.1
    rw [ZMod.val_natCast_of_lt hdiv_lt, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd,
      ZMod.natCast_zmod_val]; rfl
  map_mul' x y := by
    apply Subtype.ext
    change Multiplicative.ofAdd ((m : ZMod n) * ((x.toAdd + y.toAdd).val : ZMod n)) =
      Multiplicative.ofAdd
        ((m : ZMod n) * (x.toAdd.val : ZMod n) + (m : ZMod n) * (y.toAdd.val : ZMod n))
    apply congrArg Multiplicative.ofAdd
    rw [← mul_add, ← Nat.cast_add, ZMod.val_add]
    set s := x.toAdd.val + y.toAdd.val
    have hnat : m * (s % d) + n * (s / d) = m * s := by
      have hdiv := Nat.mod_add_div s d
      calc m * (s % d) + n * (s / d) = m * (s % d) + (d * m) * (s / d) := by rw [hdm]
        _ = m * (s % d + d * (s / d)) := by ring
        _ = m * s := by rw [hdiv]
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod n)) hnat
    simpa [ZMod.natCast_self] using hcast

private lemma natCard_zmodSubgroup {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n]
    (hdm : d * m = n) :
    Nat.card (zmodSubgroup (n := n) (m := m) ⟨d, hdm.symm.trans (mul_comm d m)⟩) = d := by
  rw [← Nat.card_congr (zmodSubgroupEquiv hdm).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Trivial-section wedge product `S ∧ T` over `Multiplicative (ZMod n)` along the order-`d`
subgroup when `d * m = n`. -/
noncomputable def zmodWedge {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n]
    (hdm : d * m = n) (S : SchurRing (Multiplicative (ZMod d)))
    (T : SchurRing (Multiplicative (ZMod m))) : SchurRing (Multiplicative (ZMod n)) :=
  SchurRing.wedgeProductTrivial
    (zmodSubgroup (n := n) (m := m) ⟨d, hdm.symm.trans (mul_comm d m)⟩)
    (S.map (zmodSubgroupEquiv hdm))
    (T.map (zmodQuotEquiv (n := n) (m := m) ⟨d, hdm.symm.trans (mul_comm d m)⟩).symm)

/-- Explicit `sameClass` characterization for `zmodWedge`. -/
theorem sameClass_zmodWedge {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n]
    (hdm : d * m = n) (S : SchurRing (Multiplicative (ZMod d)))
    (T : SchurRing (Multiplicative (ZMod m))) (a b : ZMod n) :
    sameClass (zmodWedge hdm S T) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      (ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) a = 0 ∧
        ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) b = 0 ∧
        sameClass S (Multiplicative.ofAdd ((a.val / m : ℕ) : ZMod d))
          (Multiplicative.ofAdd ((b.val / m : ℕ) : ZMod d))) ∨
      (ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) a ≠ 0 ∧
        ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) b ≠ 0 ∧
        sameClass T (Multiplicative.ofAdd
            (ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) a))
          (Multiplicative.ofAdd
            (ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) b))) := by
  unfold zmodWedge
  rw [sameClass_wedgeProductTrivial_iff]
  have hsub : ∀ (ha : Multiplicative.ofAdd a ∈ zmodSubgroup ⟨d, hdm.symm.trans (mul_comm d m)⟩)
      (hb : Multiplicative.ofAdd b ∈ zmodSubgroup ⟨d, hdm.symm.trans (mul_comm d m)⟩),
      sameClass (S.map (zmodSubgroupEquiv hdm)) ⟨Multiplicative.ofAdd a, ha⟩
          ⟨Multiplicative.ofAdd b, hb⟩ ↔
        sameClass S (Multiplicative.ofAdd ((a.val / m : ℕ) : ZMod d))
          (Multiplicative.ofAdd ((b.val / m : ℕ) : ZMod d)) := fun ha hb ↦ by
    have h1 := sameClass_map_iff (zmodSubgroupEquiv hdm) S
      ((zmodSubgroupEquiv hdm).symm ⟨Multiplicative.ofAdd a, ha⟩)
      ((zmodSubgroupEquiv hdm).symm ⟨Multiplicative.ofAdd b, hb⟩)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h1
    exact h1
  have hquot :
      sameClass (T.map (zmodQuotEquiv ⟨d, hdm.symm.trans (mul_comm d m)⟩).symm)
          (QuotientGroup.mk' (zmodSubgroup ⟨d, hdm.symm.trans (mul_comm d m)⟩)
            (Multiplicative.ofAdd a))
          (QuotientGroup.mk' (zmodSubgroup ⟨d, hdm.symm.trans (mul_comm d m)⟩)
            (Multiplicative.ofAdd b)) ↔
        sameClass T (Multiplicative.ofAdd
            (ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) a))
          (Multiplicative.ofAdd
            (ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) b)) := by
    rw [sameClass_map_symm_iff, zmodQuotEquiv_mk_ofAdd, zmodQuotEquiv_mk_ofAdd]
  simp only [mem_zmodSubgroup_iff, hquot]
  constructor
  · rintro (⟨ha, hb, hS⟩ | hT)
    · exact Or.inl ⟨ha, hb, (hsub ha hb).mp hS⟩
    · exact Or.inr hT
  · rintro (⟨ha, hb, hS⟩ | hT)
    · exact Or.inl ⟨ha, hb, (hsub ha hb).mpr hS⟩
    · exact Or.inr hT

private lemma isSubgroup_map_zmodSubgroupEquiv_iff {h qk qh n : ℕ}
    [NeZero h] [NeZero qh] [NeZero n]
    (hkh : ∃ k : ℕ, k * qk = n) (hhh : h * qh = n) (S : SchurRing (Multiplicative (ZMod h))) :
    (S.map (zmodSubgroupEquiv hhh)).IsSubgroup
        ((zmodSubgroup (n := n) (m := qk) ⟨hkh.choose, hkh.choose_spec.symm.trans
          (mul_comm _ qk)⟩).subgroupOf
          (zmodSubgroup (n := n) (m := qh) ⟨h, hhh.symm.trans (mul_comm h qh)⟩)) ↔
      ∀ a b : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) →
        ((qh * a.val : ℕ) : ZMod qk) = 0 → ((qh * b.val : ℕ) : ZMod qk) = 0 := by
  rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset]
  have hmem : ∀ a : ZMod h,
      zmodSubgroupEquiv hhh (Multiplicative.ofAdd a) ∈
        (zmodSubgroup (n := n) (m := qk) ⟨hkh.choose, hkh.choose_spec.symm.trans
          (mul_comm _ qk)⟩).subgroupOf
          (zmodSubgroup (n := n) (m := qh) ⟨h, hhh.symm.trans (mul_comm h qh)⟩) ↔
      ((qh * a.val : ℕ) : ZMod qk) = 0 := fun a ↦ by
    change ZMod.castHom ⟨hkh.choose, hkh.choose_spec.symm.trans (mul_comm _ qk)⟩ (ZMod qk)
      ((qh : ZMod n) * (a.val : ZMod n)) = 0 ↔ _
    rw [map_mul, map_natCast, map_natCast, ← Nat.cast_mul]
  constructor
  · intro hS a b hSab ha
    obtain ⟨C, hC, haC, hbC⟩ := (sameClass_map_iff (zmodSubgroupEquiv hhh) S _ _).mpr hSab
    exact (hmem b).mp (hS C hC ⟨_, haC, (hmem a).mpr ha⟩ hbC)
  · intro hS C hC ⟨u, huC, huK⟩ v hvC
    obtain ⟨a, rfl⟩ := (zmodSubgroupEquiv hhh).surjective u
    obtain ⟨b, rfl⟩ := (zmodSubgroupEquiv hhh).surjective v
    have hab : sameClass S (Multiplicative.ofAdd a.toAdd) (Multiplicative.ofAdd b.toAdd) := by
      simpa only [ofAdd_toAdd] using (sameClass_map_iff (zmodSubgroupEquiv hhh) S a b).mp
        ⟨C, hC, huC, hvC⟩
    have ha' : ((qh * a.toAdd.val : ℕ) : ZMod qk) = 0 := (hmem a.toAdd).mp (by simpa using huK)
    simpa using (hmem b.toAdd).mpr (hS a.toAdd b.toAdd hab ha')

private lemma isSubgroup_map_zmodQuotEquiv_symm_iff {qk qh n : ℕ}
    [NeZero qk] [NeZero n]
    (hqk : qk ∣ n) (hqh : qh ∣ n) (hdiv : qh ∣ qk)
    (T : SchurRing (Multiplicative (ZMod qk))) :
    (T.map (zmodQuotEquiv (n := n) (m := qk) hqk).symm).IsSubgroup
        ((zmodSubgroup (n := n) (m := qh) hqh).map (QuotientGroup.mk'
          (zmodSubgroup (n := n) (m := qk) hqk))) ↔
      ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) →
        ZMod.castHom hdiv (ZMod qh) x = 0 → ZMod.castHom hdiv (ZMod qh) y = 0 := by
  have hmem : ∀ x : ZMod qk,
      (zmodQuotEquiv hqk).symm (Multiplicative.ofAdd x) ∈
        (zmodSubgroup hqh).map (QuotientGroup.mk' (zmodSubgroup hqk)) ↔
      ZMod.castHom hdiv (ZMod qh) x = 0 := fun x ↦ by
    constructor
    · rintro ⟨u, huH, huq⟩
      have hx : x = ZMod.castHom hqk (ZMod qk) u.toAdd := by
        have h1 := congrArg (zmodQuotEquiv hqk) huq
        rw [MulEquiv.apply_symm_apply] at h1
        have h2 := zmodQuotEquiv_mk_ofAdd hqk u.toAdd
        rw [ofAdd_toAdd] at h2
        exact congrArg Multiplicative.toAdd (h1.symm.trans h2)
      rw [hx, ← ZMod.natCast_zmod_val u.toAdd, map_natCast, map_natCast]
      have hu0 : ZMod.castHom hqh (ZMod qh) u.toAdd = 0 := by
        simpa only [← mem_zmodSubgroup_iff, ofAdd_toAdd] using (SetLike.mem_coe.mp huH)
      exact (ZMod.natCast_eq_zero_iff u.toAdd.val qh).mpr (dvd_val_of_castHom_eq_zero hqh hu0)
    · intro hx
      obtain ⟨a, ha⟩ := ZMod.castHom_surjective hqk x
      have hcast : (a.val : ZMod qk) = x := by
        have h1 := congrArg (ZMod.castHom hqk (ZMod qk)) (ZMod.natCast_zmod_val a)
        rw [map_natCast] at h1; exact h1.trans ha
      have haH : Multiplicative.ofAdd a ∈ zmodSubgroup hqh := by
        rw [mem_zmodSubgroup_iff, ← ZMod.natCast_zmod_val a, map_natCast]
        have h1 := congrArg (ZMod.castHom hdiv (ZMod qh)) hcast
        rw [map_natCast] at h1; exact h1.trans hx
      refine ⟨Multiplicative.ofAdd a, haH, (zmodQuotEquiv hqk).injective ?_⟩
      rw [MulEquiv.apply_symm_apply, zmodQuotEquiv_mk_ofAdd, ha]
  rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset]
  constructor
  · intro hT x y hTxy hx
    obtain ⟨C, hC, hxC, hyC⟩ := (sameClass_map_iff (zmodQuotEquiv hqk).symm T _ _).mpr hTxy
    exact (hmem y).mp (hT C hC ⟨_, hxC, (hmem x).mpr hx⟩ hyC)
  · intro hT C hC ⟨u, huC, huH⟩ v hvC
    obtain ⟨x, rfl⟩ := (zmodQuotEquiv hqk).symm.surjective u
    obtain ⟨y, rfl⟩ := (zmodQuotEquiv hqk).symm.surjective v
    have hxy : sameClass T (Multiplicative.ofAdd x.toAdd) (Multiplicative.ofAdd y.toAdd) := by
      simpa only [ofAdd_toAdd] using (sameClass_map_iff (zmodQuotEquiv hqk).symm T x y).mp
        ⟨C, hC, huC, hvC⟩
    have hx' : ZMod.castHom hdiv (ZMod qh) x.toAdd = 0 := (hmem x.toAdd).mp (by simpa using huH)
    simpa using (hmem y.toAdd).mpr (hT x.toAdd y.toAdd hxy hx')

private lemma compat_zmodWedgeSec_iff {qk h qh n : ℕ}
    [NeZero qk] [NeZero h] [NeZero qh] [NeZero n]
    (hqk : qk ∣ n) (hhh : h * qh = n)
    (S : SchurRing (Multiplicative (ZMod h))) (T : SchurRing (Multiplicative (ZMod qk)))
    (hLS : (S.map (zmodSubgroupEquiv hhh)).IsSubgroup
      ((zmodSubgroup (n := n) (m := qk) hqk).subgroupOf
        (zmodSubgroup (n := n) (m := qh) ⟨h, hhh.symm.trans (mul_comm h qh)⟩)))
    (hUT : (T.map (zmodQuotEquiv (n := n) (m := qk) hqk).symm).IsSubgroup
      ((zmodSubgroup (n := n) (m := qh) ⟨h, hhh.symm.trans (mul_comm h qh)⟩).map
        (QuotientGroup.mk' (zmodSubgroup (n := n) (m := qk) hqk)))) :
    (((S.map (zmodSubgroupEquiv hhh)).quotient
        ((zmodSubgroup (n := n) (m := qk) hqk).subgroupOf
          (zmodSubgroup (n := n) (m := qh) ⟨h, hhh.symm.trans (mul_comm h qh)⟩)) hLS).map
      (quotientSubgroupOfMulEquiv
        (zmodSubgroup (n := n) (m := qk) hqk)
        (zmodSubgroup (n := n) (m := qh) ⟨h, hhh.symm.trans (mul_comm h qh)⟩)) =
      (T.map (zmodQuotEquiv (n := n) (m := qk) hqk).symm).subring
        ((zmodSubgroup (n := n) (m := qh) ⟨h, hhh.symm.trans (mul_comm h qh)⟩).map
          (QuotientGroup.mk' (zmodSubgroup (n := n) (m := qk) hqk))) hUT) ↔
      ∀ a b : ZMod h,
        (∃ c : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
          ((qh * c.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk)) ↔
        sameClass T (Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk))
          (Multiplicative.ofAdd ((qh * b.val : ℕ) : ZMod qk)) := by
  let hqh : qh ∣ n := ⟨h, hhh.symm.trans (mul_comm h qh)⟩
  let K := zmodSubgroup (n := n) (m := qk) hqk
  let H := zmodSubgroup (n := n) (m := qh) hqh
  let eH := zmodSubgroupEquiv hhh
  let eQ := zmodQuotEquiv (n := n) (m := qk) hqk
  have hQ_apply : ∀ a : ZMod h,
      eQ (QuotientGroup.mk' K (eH (Multiplicative.ofAdd a)).1) =
        Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk) := fun a ↦ by
    change Multiplicative.ofAdd (ZMod.castHom hqk (ZMod qk) ((qh : ZMod n) * (a.val : ZMod n))) = _
    rw [map_mul, map_natCast, map_natCast, ← Nat.cast_mul]
  have hmk_eq : ∀ a b : ZMod h,
      QuotientGroup.mk' (K.subgroupOf H) (eH (Multiplicative.ofAdd a)) =
        QuotientGroup.mk' (K.subgroupOf H) (eH (Multiplicative.ofAdd b)) ↔
      ((qh * a.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk) := fun a b ↦ by
    have h1 : QuotientGroup.mk' (K.subgroupOf H) (eH (Multiplicative.ofAdd a)) =
        QuotientGroup.mk' (K.subgroupOf H) (eH (Multiplicative.ofAdd b)) ↔
      QuotientGroup.mk' K (eH (Multiplicative.ofAdd a)).1 =
        QuotientGroup.mk' K (eH (Multiplicative.ofAdd b)).1 := by
      simp only [QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf]; rfl
    rw [h1, ← eQ.injective.eq_iff, hQ_apply, hQ_apply, Multiplicative.ofAdd.injective.eq_iff]
  have hpair : ∀ a b : ZMod h,
      (sameClass (((S.map eH).quotient (K.subgroupOf H) hLS).map
          (quotientSubgroupOfMulEquiv K H))
        ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd a)).1, ⟨_, (eH _).2, rfl⟩⟩
        ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd b)).1, ⟨_, (eH _).2, rfl⟩⟩ ↔
      sameClass ((T.map eQ.symm).subring (H.map (QuotientGroup.mk' K)) hUT)
        ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd a)).1, ⟨_, (eH _).2, rfl⟩⟩
        ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd b)).1, ⟨_, (eH _).2, rfl⟩⟩) ↔
      ((∃ c : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
          ((qh * c.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk)) ↔
        sameClass T (Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk))
          (Multiplicative.ofAdd ((qh * b.val : ℕ) : ZMod qk))) := fun a b ↦ by
    have ha_eq : (⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd a)).1, ⟨_, (eH _).2, rfl⟩⟩ :
        H.map (QuotientGroup.mk' K)) =
        quotientSubgroupOfMulEquiv K H
          (QuotientGroup.mk' (K.subgroupOf H) (eH (Multiplicative.ofAdd a))) :=
      Subtype.ext (coe_quotientSubgroupOfMulEquiv_mk K H _).symm
    have hb_eq : (⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd b)).1, ⟨_, (eH _).2, rfl⟩⟩ :
        H.map (QuotientGroup.mk' K)) =
        quotientSubgroupOfMulEquiv K H
          (QuotientGroup.mk' (K.subgroupOf H) (eH (Multiplicative.ofAdd b))) :=
      Subtype.ext (coe_quotientSubgroupOfMulEquiv_mk K H _).symm
    have hL : sameClass (((S.map eH).quotient (K.subgroupOf H) hLS).map
          (quotientSubgroupOfMulEquiv K H))
        ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd a)).1, ⟨_, (eH _).2, rfl⟩⟩
        ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd b)).1, ⟨_, (eH _).2, rfl⟩⟩ ↔
      ∃ c : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
        ((qh * c.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk) := by
      rw [ha_eq, hb_eq, sameClass_map_iff, sameClass_quotient_iff]
      refine ⟨fun ⟨w, hwS, hwq⟩ ↦ ?_, fun ⟨c, hcS, hcq⟩ ↦ ?_⟩
      · obtain ⟨c, rfl⟩ := eH.surjective w
        refine ⟨c.toAdd, ?_, (hmk_eq c.toAdd b).mp (by simpa only [ofAdd_toAdd] using hwq)⟩
        simpa only [ofAdd_toAdd] using (sameClass_map_iff eH S _ _).mp hwS
      · exact ⟨eH (Multiplicative.ofAdd c), (sameClass_map_iff eH S _ _).mpr hcS,
          (hmk_eq c b).mpr hcq⟩
    have hR : sameClass ((T.map eQ.symm).subring (H.map (QuotientGroup.mk' K)) hUT)
        ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd a)).1, ⟨_, (eH _).2, rfl⟩⟩
        ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd b)).1, ⟨_, (eH _).2, rfl⟩⟩ ↔
      sameClass T (Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk))
        (Multiplicative.ofAdd ((qh * b.val : ℕ) : ZMod qk)) := by
      rw [sameClass_subring_iff, sameClass_map_symm_iff, hQ_apply, hQ_apply]
    rw [hL, hR]
  constructor
  · intro hEq a b; rw [← hpair a b, hEq]
  · intro hAll
    apply ext_sameClass; intro x y
    obtain ⟨u, huH, hux⟩ := x.2; obtain ⟨v, hvH, hvy⟩ := y.2
    obtain ⟨a, ha⟩ := eH.surjective ⟨u, huH⟩; obtain ⟨b, hb⟩ := eH.surjective ⟨v, hvH⟩
    have hx : x = ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd a.toAdd)).1, ⟨_, (eH _).2, rfl⟩⟩ :=
      Subtype.ext (by rw [ofAdd_toAdd, ha]; exact hux.symm)
    have hy : y = ⟨QuotientGroup.mk' K (eH (Multiplicative.ofAdd b.toAdd)).1, ⟨_, (eH _).2, rfl⟩⟩ :=
      Subtype.ext (by rw [ofAdd_toAdd, hb]; exact hvy.symm)
    rw [hx, hy]; exact (hpair a.toAdd b.toAdd).mpr (hAll a.toAdd b.toAdd)

/-- Wedge product `S ∧_U T` over `Multiplicative (ZMod n)` along the section `[k, h]` (where
`k * qk = n`, `h * qh = n`, `qh ∣ qk`) given explicit subgroup and compatibility hypotheses. -/
noncomputable def zmodWedgeSec {k qk h qh n : ℕ}
    [NeZero qk] [NeZero h] [NeZero qh] [NeZero n]
    (hkh : k * qk = n) (hhh : h * qh = n) (hdiv : qh ∣ qk)
    (S : SchurRing (Multiplicative (ZMod h))) (T : SchurRing (Multiplicative (ZMod qk)))
    (hLS : ∀ a b : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) →
      ((qh * a.val : ℕ) : ZMod qk) = 0 → ((qh * b.val : ℕ) : ZMod qk) = 0)
    (hUT : ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) →
      ZMod.castHom hdiv (ZMod qh) x = 0 → ZMod.castHom hdiv (ZMod qh) y = 0)
    (hcompat : ∀ a b : ZMod h,
      (∃ c : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
        ((qh * c.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk)) ↔
      sameClass T (Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk))
        (Multiplicative.ofAdd ((qh * b.val : ℕ) : ZMod qk))) :
    SchurRing (Multiplicative (ZMod n)) :=
  let hqk : qk ∣ n := ⟨k, hkh.symm.trans (mul_comm k qk)⟩
  let U : SchurSection (Multiplicative (ZMod n)) :=
    ⟨zmodSubgroup hqk, zmodSubgroup ⟨h, hhh.symm.trans (mul_comm h qh)⟩,
      zmodSubgroup_le _ _ hdiv, inferInstance⟩
  let hLS' := (isSubgroup_map_zmodSubgroupEquiv_iff ⟨k, hkh⟩ hhh S).mpr hLS
  let hUT' := (isSubgroup_map_zmodQuotEquiv_symm_iff hqk ⟨h, hhh.symm.trans (mul_comm h qh)⟩
    hdiv T).mpr hUT
  SchurRing.wedgeProduct U (S.map (zmodSubgroupEquiv hhh))
    (T.map (zmodQuotEquiv hqk).symm)
    hLS' hUT' ((compat_zmodWedgeSec_iff hqk hhh S T hLS' hUT').mpr hcompat)

/-- Explicit `sameClass` characterization for `zmodWedgeSec`. -/
theorem sameClass_zmodWedgeSec {k qk h qh n : ℕ}
    [NeZero qk] [NeZero h] [NeZero qh] [NeZero n]
    (hkh : k * qk = n) (hhh : h * qh = n) (hdiv : qh ∣ qk)
    (S : SchurRing (Multiplicative (ZMod h))) (T : SchurRing (Multiplicative (ZMod qk)))
    (hLS : ∀ a b : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) →
      ((qh * a.val : ℕ) : ZMod qk) = 0 → ((qh * b.val : ℕ) : ZMod qk) = 0)
    (hUT : ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) →
      ZMod.castHom hdiv (ZMod qh) x = 0 → ZMod.castHom hdiv (ZMod qh) y = 0)
    (hcompat : ∀ a b : ZMod h,
      (∃ c : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
        ((qh * c.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk)) ↔
      sameClass T (Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk))
        (Multiplicative.ofAdd ((qh * b.val : ℕ) : ZMod qk)))
    (a b : ZMod n) :
    sameClass (zmodWedgeSec hkh hhh hdiv S T hLS hUT hcompat)
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      (ZMod.castHom ⟨h, hhh.symm.trans (mul_comm h qh)⟩ (ZMod qh) a = 0 ∧
        ZMod.castHom ⟨h, hhh.symm.trans (mul_comm h qh)⟩ (ZMod qh) b = 0 ∧
        sameClass S (Multiplicative.ofAdd ((a.val / qh : ℕ) : ZMod h))
          (Multiplicative.ofAdd ((b.val / qh : ℕ) : ZMod h))) ∨
      (ZMod.castHom ⟨h, hhh.symm.trans (mul_comm h qh)⟩ (ZMod qh) a ≠ 0 ∧
        ZMod.castHom ⟨h, hhh.symm.trans (mul_comm h qh)⟩ (ZMod qh) b ≠ 0 ∧
        sameClass T (Multiplicative.ofAdd
            (ZMod.castHom ⟨k, hkh.symm.trans (mul_comm k qk)⟩ (ZMod qk) a))
          (Multiplicative.ofAdd
            (ZMod.castHom ⟨k, hkh.symm.trans (mul_comm k qk)⟩ (ZMod qk) b))) := by
  unfold zmodWedgeSec
  rw [sameClass_wedgeProduct_iff]
  have hsub : ∀ (ha : Multiplicative.ofAdd a ∈ zmodSubgroup ⟨h, hhh.symm.trans (mul_comm h qh)⟩)
      (hb : Multiplicative.ofAdd b ∈ zmodSubgroup ⟨h, hhh.symm.trans (mul_comm h qh)⟩),
      sameClass (S.map (zmodSubgroupEquiv hhh)) ⟨Multiplicative.ofAdd a, ha⟩
          ⟨Multiplicative.ofAdd b, hb⟩ ↔
        sameClass S (Multiplicative.ofAdd ((a.val / qh : ℕ) : ZMod h))
          (Multiplicative.ofAdd ((b.val / qh : ℕ) : ZMod h)) := fun ha hb ↦ by
    have h1 := sameClass_map_iff (zmodSubgroupEquiv hhh) S
      ((zmodSubgroupEquiv hhh).symm ⟨Multiplicative.ofAdd a, ha⟩)
      ((zmodSubgroupEquiv hhh).symm ⟨Multiplicative.ofAdd b, hb⟩)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h1
    exact h1
  have hquot :
      sameClass (T.map (zmodQuotEquiv ⟨k, hkh.symm.trans (mul_comm k qk)⟩).symm)
          (QuotientGroup.mk' (zmodSubgroup ⟨k, hkh.symm.trans (mul_comm k qk)⟩)
            (Multiplicative.ofAdd a))
          (QuotientGroup.mk' (zmodSubgroup ⟨k, hkh.symm.trans (mul_comm k qk)⟩)
            (Multiplicative.ofAdd b)) ↔
        sameClass T (Multiplicative.ofAdd
            (ZMod.castHom ⟨k, hkh.symm.trans (mul_comm k qk)⟩ (ZMod qk) a))
          (Multiplicative.ofAdd
            (ZMod.castHom ⟨k, hkh.symm.trans (mul_comm k qk)⟩ (ZMod qk) b)) := by
    rw [sameClass_map_symm_iff, zmodQuotEquiv_mk_ofAdd, zmodQuotEquiv_mk_ofAdd]
  simp only [mem_zmodSubgroup_iff, hquot]
  constructor
  · rintro (⟨ha, hb, hS⟩ | hT)
    · exact Or.inl ⟨ha, hb, (hsub ha hb).mp hS⟩
    · exact Or.inr hT
  · rintro (⟨ha, hb, hS⟩ | hT)
    · exact Or.inl ⟨ha, hb, (hsub ha hb).mpr hS⟩
    · exact Or.inr hT
/-- A trivial-section wedge product `zmodWedge` with `1 < d` and `1 < m` is wedge-decomposable. -/
theorem isWedgeDecomposable_zmodWedge {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n]
    (hdm : d * m = n) (hd : 1 < d) (hm : 1 < m) (S : SchurRing (Multiplicative (ZMod d)))
    (T : SchurRing (Multiplicative (ZMod m))) : (zmodWedge hdm S T).IsWedgeDecomposable := by
  apply SchurRing.isWedgeDecomposable_wedgeProductTrivial
  · intro hbot
    have h1 := congrArg (fun H : Subgroup (Multiplicative (ZMod n)) ↦ Nat.card H) hbot
    rw [natCard_zmodSubgroup hdm, Nat.card_unique] at h1; omega
  · intro htop
    have hq : Nat.card (Multiplicative (ZMod n) ⧸
        zmodSubgroup (n := n) (m := m) ⟨d, hdm.symm.trans (mul_comm d m)⟩) = m := by
      rw [Nat.card_congr (zmodQuotEquiv _).toEquiv, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
    have hq1 : Nat.card (Multiplicative (ZMod n) ⧸
        zmodSubgroup (n := n) (m := m) ⟨d, hdm.symm.trans (mul_comm d m)⟩) = 1 := by
      rw [htop]
      have : Subsingleton (Multiplicative (ZMod n) ⧸ (⊤ : Subgroup _)) :=
        ⟨fun x y ↦ by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
          exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
      exact Nat.card_unique
    omega
/-- A general-section wedge product `zmodWedgeSec` with `1 < k` and `1 < qh` is
wedge-decomposable. -/
theorem isWedgeDecomposable_zmodWedgeSec {k qk h qh n : ℕ}
    [NeZero qk] [NeZero h] [NeZero qh] [NeZero n]
    (hkh : k * qk = n) (hhh : h * qh = n) (hdiv : qh ∣ qk) (hk : 1 < k) (hqh_lt : 1 < qh)
    (S : SchurRing (Multiplicative (ZMod h))) (T : SchurRing (Multiplicative (ZMod qk)))
    (hLS : ∀ a b : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) →
      ((qh * a.val : ℕ) : ZMod qk) = 0 → ((qh * b.val : ℕ) : ZMod qk) = 0)
    (hUT : ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) →
      ZMod.castHom hdiv (ZMod qh) x = 0 → ZMod.castHom hdiv (ZMod qh) y = 0)
    (hcompat : ∀ a b : ZMod h,
      (∃ c : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
        ((qh * c.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk)) ↔
      sameClass T (Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk))
        (Multiplicative.ofAdd ((qh * b.val : ℕ) : ZMod qk))) :
    (zmodWedgeSec hkh hhh hdiv S T hLS hUT hcompat).IsWedgeDecomposable := by
  let hqk : qk ∣ n := ⟨k, hkh.symm.trans (mul_comm k qk)⟩
  let hqh_dvd : qh ∣ n := ⟨h, hhh.symm.trans (mul_comm h qh)⟩
  let U : SchurSection (Multiplicative (ZMod n)) :=
    ⟨zmodSubgroup hqk, zmodSubgroup hqh_dvd, zmodSubgroup_le _ _ hdiv, inferInstance⟩
  have hU : U.IsProper := (SchurSection.isProper_iff U).mpr ⟨fun hbot ↦ by
      have h1 := congrArg (fun H : Subgroup (Multiplicative (ZMod n)) ↦ Nat.card H) hbot
      let _ : NeZero k := ⟨fun hk0 ↦ by omega⟩
      change Nat.card (zmodSubgroup hqk) = Nat.card (⊥ : Subgroup _) at h1
      rw [natCard_zmodSubgroup hkh, Nat.card_unique] at h1; omega,
    fun htop ↦ by
      have h1 := congrArg (fun H : Subgroup (Multiplicative (ZMod n)) ↦ Nat.card H) htop
      change Nat.card (zmodSubgroup hqh_dvd) = Nat.card (⊤ : Subgroup _) at h1
      rw [natCard_zmodSubgroup hhh, Nat.card_congr Subgroup.topEquiv.toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ← hhh] at h1
      have : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
      nlinarith⟩
  exact (SchurRing.isWedgeDecomposable_iff _).mpr ⟨U, hU, _, _, _, _, _, rfl⟩
/-- Boolean class relation for `SchurRing.discrete (Multiplicative (ZMod n))`. -/
def relDiscrete (n : ℕ) (a b : ZMod n) : Bool := decide (a = b)
/-- Boolean class relation for `SchurRing.trivial (Multiplicative (ZMod n))` (`n > 1`). -/
def relTrivial (n : ℕ) (a b : ZMod n) : Bool :=
  decide ((a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ b ≠ 0))
/-- Boolean class relation for `SchurRing.conjugateInverse (Multiplicative (ZMod n))`. -/
def relConjInv (n : ℕ) (a b : ZMod n) : Bool := decide (a = b ∨ a = -b)
/-- Boolean class relation for a trivial-section wedge product `zmodWedge`. -/
def relWedge {d m n : ℕ} (h : m ∣ n)
    (rS : ZMod d → ZMod d → Bool) (rT : ZMod m → ZMod m → Bool) (a b : ZMod n) : Bool :=
  let am := ZMod.castHom h (ZMod m) a
  let bm := ZMod.castHom h (ZMod m) b
  if am = 0 ∧ bm = 0 then rS ((a.val / m : ℕ) : ZMod d) ((b.val / m : ℕ) : ZMod d)
  else if am ≠ 0 ∧ bm ≠ 0 then rT am bm
  else false
/-- Boolean class relation for a general-section wedge product `zmodWedgeSec`. -/
def relWedgeSec {h qh qk n : ℕ} (hqh : qh ∣ n) (hqk : qk ∣ n)
    (rS : ZMod h → ZMod h → Bool) (rT : ZMod qk → ZMod qk → Bool) (a b : ZMod n) : Bool :=
  let ah := ZMod.castHom hqh (ZMod qh) a
  let bh := ZMod.castHom hqh (ZMod qh) b
  if ah = 0 ∧ bh = 0 then rS ((a.val / qh : ℕ) : ZMod h) ((b.val / qh : ℕ) : ZMod h)
  else if ah ≠ 0 ∧ bh ≠ 0 then rT (ZMod.castHom hqk (ZMod qk) a) (ZMod.castHom hqk (ZMod qk) b)
  else false
/-- Equivalence between `sameClass` of `SchurRing.discrete` and `relDiscrete`. -/
theorem sameClass_discrete_zmod {n : ℕ} [NeZero n] (a b : ZMod n) :
    sameClass (SchurRing.discrete (Multiplicative (ZMod n)))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ relDiscrete n a b = true := by
  rw [sameClass_discrete_iff, relDiscrete, decide_eq_true_eq]
  exact ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ congrArg Multiplicative.ofAdd h⟩
/-- Equivalence between `sameClass` of `SchurRing.trivial` and `relTrivial`. -/
theorem sameClass_trivial_zmod {n : ℕ} [NeZero n] [Nontrivial (ZMod n)] (a b : ZMod n) :
    sameClass (SchurRing.trivial (Multiplicative (ZMod n)))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ relTrivial n a b = true := by
  rw [sameClass_trivial_iff, relTrivial, decide_eq_true_eq]; simp
/-- Equivalence between `sameClass` of `SchurRing.conjugateInverse` and `relConjInv`. -/
theorem sameClass_conjInv_zmod {n : ℕ} [NeZero n] (a b : ZMod n) :
    sameClass (SchurRing.conjugateInverse (Multiplicative (ZMod n)))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ relConjInv n a b = true := by
  rw [sameClass_conjugateInverse_iff, relConjInv, decide_eq_true_eq]; simp [← ofAdd_neg]
/-- Transport of `sameClass` across `zmodWedge` via `relWedge`. -/
theorem sameClass_zmodWedge_rel {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n]
    (hdm : d * m = n) {S : SchurRing (Multiplicative (ZMod d))}
    {T : SchurRing (Multiplicative (ZMod m))}
    {rS : ZMod d → ZMod d → Bool} {rT : ZMod m → ZMod m → Bool}
    (hS : ∀ x y, sameClass S (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ rS x y = true)
    (hT : ∀ x y, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ rT x y = true)
    (a b : ZMod n) :
    sameClass (zmodWedge hdm S T) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      relWedge ⟨d, hdm.symm.trans (mul_comm d m)⟩ rS rT a b = true := by
  rw [sameClass_zmodWedge, hS, hT]; unfold relWedge; dsimp only
  generalize ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) a = am
  generalize ZMod.castHom ⟨d, hdm.symm.trans (mul_comm d m)⟩ (ZMod m) b = bm
  by_cases ha : am = 0 <;> by_cases hb : bm = 0 <;> simp [ha, hb]
/-- Transport of `sameClass` across `zmodWedgeSec` via `relWedgeSec`. -/
theorem sameClass_zmodWedgeSec_rel {k qk h qh n : ℕ}
    [NeZero qk] [NeZero h] [NeZero qh] [NeZero n]
    (hkh : k * qk = n) (hhh : h * qh = n) (hdiv : qh ∣ qk)
    {S : SchurRing (Multiplicative (ZMod h))} {T : SchurRing (Multiplicative (ZMod qk))}
    {rS : ZMod h → ZMod h → Bool} {rT : ZMod qk → ZMod qk → Bool}
    (hLS : ∀ a b : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) →
      ((qh * a.val : ℕ) : ZMod qk) = 0 → ((qh * b.val : ℕ) : ZMod qk) = 0)
    (hUT : ∀ x y : ZMod qk, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) →
      ZMod.castHom hdiv (ZMod qh) x = 0 → ZMod.castHom hdiv (ZMod qh) y = 0)
    (hcompat : ∀ a b : ZMod h,
      (∃ c : ZMod h, sameClass S (Multiplicative.ofAdd a) (Multiplicative.ofAdd c) ∧
        ((qh * c.val : ℕ) : ZMod qk) = ((qh * b.val : ℕ) : ZMod qk)) ↔
      sameClass T (Multiplicative.ofAdd ((qh * a.val : ℕ) : ZMod qk))
        (Multiplicative.ofAdd ((qh * b.val : ℕ) : ZMod qk)))
    (hS : ∀ x y, sameClass S (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ rS x y = true)
    (hT : ∀ x y, sameClass T (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ rT x y = true)
    (a b : ZMod n) :
    sameClass (zmodWedgeSec hkh hhh hdiv S T hLS hUT hcompat)
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      relWedgeSec ⟨h, hhh.symm.trans (mul_comm h qh)⟩ ⟨k, hkh.symm.trans (mul_comm k qk)⟩
        rS rT a b = true := by
  rw [sameClass_zmodWedgeSec, hS, hT]; unfold relWedgeSec; dsimp only
  generalize ZMod.castHom ⟨h, hhh.symm.trans (mul_comm h qh)⟩ (ZMod qh) a = ah
  generalize ZMod.castHom ⟨h, hhh.symm.trans (mul_comm h qh)⟩ (ZMod qh) b = bh
  by_cases ha : ah = 0 <;> by_cases hb : bh = 0 <;> simp [ha, hb]
/-- Deduces `L.Nodup` for a list of Schur rings over `Multiplicative (ZMod n)` from an injective
family of Boolean class relations `rel : Fin k → ZMod n → ZMod n → Bool`. -/
theorem nodup_of_sameClass_rel {n k : ℕ} [NeZero n]
    {L : List (SchurRing (Multiplicative (ZMod n)))} (hlen : L.length = k)
    (rel : Fin k → ZMod n → ZMod n → Bool)
    (hget : ∀ (i : Fin k) (a b : ZMod n),
      sameClass (L[i.1]'(hlen ▸ i.2)) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
        rel i a b = true)
    (hinj : ∀ i j : Fin k, (∀ a b : ZMod n, rel i a b = rel j a b) → i = j) :
    L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hfeq : (⟨i.1, hlen ▸ i.2⟩ : Fin k) = ⟨j.1, hlen ▸ j.2⟩ :=
    hinj ⟨i.1, hlen ▸ i.2⟩ ⟨j.1, hlen ▸ j.2⟩ fun a b ↦ by
      apply Bool.eq_iff_iff.mpr
      rw [← hget ⟨i.1, hlen ▸ i.2⟩, ← hget ⟨j.1, hlen ▸ j.2⟩]
      exact iff_of_eq (congrArg (fun S ↦ sameClass S _ _) hij)
  exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hfeq)
end GeneralHelpers
section ZMod4
private abbrev z4H2 : Subgroup Z4 := zmodSubgroup (n := 4) (m := 2) (by decide)
private lemma z4H2_eq_of_card_two (K : Subgroup Z4) (hK : Nat.card K = 2) : K = z4H2 := by
  have hsub : K ≤ z4H2 := fun x hx ↦ by
    classical
    let _ : Fintype K := Fintype.ofFinite K
    have hsq : x ^ 2 = 1 := by
      have := pow_card_eq_one (x := (⟨x, hx⟩ : K))
      rw [← Nat.card_eq_fintype_card, hK] at this; exact congrArg Subtype.val this
    have h2x : (2 : ZMod 4) * x.toAdd = 0 := by
      simpa [sq, two_mul] using congrArg Multiplicative.toAdd hsq
    rw [← ofAdd_toAdd x, mem_zmodSubgroup_iff]
    exact (by decide : ∀ a : ZMod 4, (2 : ZMod 4) * a = 0 →
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 0) x.toAdd h2x
  exact subgroup_eq_of_le_of_card_eq hsub
    (hK.trans (natCard_zmodSubgroup (d := 2) (m := 2) (n := 4) rfl).symm)
private lemma subgroup_z4_cases (K : Subgroup Z4) : K = ⊥ ∨ K = z4H2 ∨ K = ⊤ := by
  have hdvd : Nat.card K ∣ 4 := by
    have := Subgroup.card_subgroup_dvd_card K
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
  have hpos : 0 < Nat.card K := Nat.card_pos
  have hle : Nat.card K ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : Nat.card K
  · exact Or.inl (Subgroup.eq_bot_of_card_eq K h)
  · exact Or.inr (Or.inl (z4H2_eq_of_card_two K h))
  · exact absurd hdvd (by decide)
  · exact Or.inr (Or.inr (Subgroup.eq_top_of_card_eq K
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; exact h)))
/-- The wedge product $\mathcal{Z}_2 \wedge \mathcal{Z}_2$ over `Multiplicative (ZMod 4)` formed
over the unique order-2 subgroup. -/
noncomputable def z4Wedge22 : SchurRing (Multiplicative (ZMod 4)) :=
  zmodWedge (d := 2) (m := 2) (n := 4) rfl (SchurRing.discrete Z2) (SchurRing.discrete Z2)
private lemma sameClass_z4Wedge22 (a b : ZMod 4) :
    sameClass z4Wedge22 (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      relConjInv 4 a b = true := by
  unfold z4Wedge22
  rw [sameClass_zmodWedge_rel rfl sameClass_discrete_zmod sameClass_discrete_zmod]
  revert a b; decide
/-- Over `Multiplicative (ZMod 4)`, the wedge product $\mathcal{Z}_2 \wedge \mathcal{Z}_2$ equals
the conjugate-inverse Schur ring $\mathcal{Z}_4^\pm$. -/
theorem z4Wedge22_eq_conjugateInverse :
    z4Wedge22 = SchurRing.conjugateInverse (Multiplicative (ZMod 4)) :=
  ext_sameClass_zmod fun a b ↦ by rw [sameClass_z4Wedge22, sameClass_conjInv_zmod]
/-- The complete list of the 3 Schur rings over `Multiplicative (ZMod 4)`: the trivial Schur ring,
the wedge product $\mathcal{Z}_2 \wedge \mathcal{Z}_2$, and the discrete Schur ring. -/
noncomputable def z4SchurRings : List (SchurRing (Multiplicative (ZMod 4))) :=
  [SchurRing.trivial _, z4Wedge22, SchurRing.discrete _]
/-- Definitional formula for `z4SchurRings`. -/
theorem z4SchurRings_def : z4SchurRings =
    [SchurRing.trivial (Multiplicative (ZMod 4)), z4Wedge22,
      SchurRing.discrete (Multiplicative (ZMod 4))] := (rfl)
/-- The list `z4SchurRings` has length 3. -/
@[simp] theorem z4SchurRings_length : z4SchurRings.length = 3 := (rfl)
private def z4Rel : Fin 3 → ZMod 4 → ZMod 4 → Bool
  | 0, a, b => relTrivial 4 a b
  | 1, a, b => relConjInv 4 a b
  | 2, a, b => relDiscrete 4 a b
private lemma sameClass_z4SchurRings_get (i : Fin 3) (a b : ZMod 4) :
    sameClass (z4SchurRings[i.1]'(by rw [z4SchurRings_length]; exact i.2))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ z4Rel i a b = true := by
  fin_cases i
  · exact sameClass_trivial_zmod a b
  · exact sameClass_z4Wedge22 a b
  · exact sameClass_discrete_zmod a b
/-- The 3 Schur rings listed in `z4SchurRings` are pairwise distinct. -/
theorem z4SchurRings_nodup : z4SchurRings.Nodup :=
  nodup_of_sameClass_rel z4SchurRings_length z4Rel sameClass_z4SchurRings_get (by decide)
/-- Every Schur ring over `Multiplicative (ZMod 4)` appears in `z4SchurRings`. -/
theorem mem_z4SchurRings (S : SchurRing (Multiplicative (ZMod 4))) : S ∈ z4SchurRings := by
  rw [z4SchurRings_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  by_cases htriv : S = SchurRing.trivial Z4
  · exact Or.inl htriv
  · have hcls := SchurRing.cyclic_classification_of_ne_trivial S htriv
    rw [SchurRing.isAutomorphismOrbit_iff, SchurRing.isNontrivialDirectProduct_iff,
      SchurRing.isWedgeDecomposable_iff] at hcls
    rcases hcls with ⟨H, rfl⟩ | ⟨H₁, H₂, _, _, e, _, _, _⟩ | ⟨U, hU, S', T', _, _, _, rfl⟩
    · have hall : ∀ φ : MulAut Z4, φ = 1 ∨ φ = MulEquiv.inv Z4 := fun φ ↦ by
        have hsq_ne : (φ (Multiplicative.ofAdd (1 : ZMod 4))) ^ 2 ≠ 1 := fun h ↦ by
          have h1sq : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 := φ.injective (by simp [h])
          exact absurd (congrArg Multiplicative.toAdd h1sq) (by decide)
        have h2ne : (2 : ZMod 4) * (φ (Multiplicative.ofAdd (1 : ZMod 4))).toAdd ≠ 0 :=
          fun h ↦ hsq_ne (Multiplicative.toAdd.injective (by simpa [sq, two_mul] using h))
        rcases (by decide : ∀ a : ZMod 4, (2 : ZMod 4) * a ≠ 0 → a = 1 ∨ a = 3) _ h2ne with
          h1 | h1
        · left; ext x
          have hx : x = Multiplicative.ofAdd (1 : ZMod 4) ^ x.toAdd.val :=
            Multiplicative.toAdd.injective (by simp [toAdd_pow])
          rw [hx, map_pow, Multiplicative.toAdd.injective h1]; rfl
        · right; ext x
          have hx : x = Multiplicative.ofAdd (1 : ZMod 4) ^ x.toAdd.val :=
            Multiplicative.toAdd.injective (by simp [toAdd_pow])
          have h1' : φ (Multiplicative.ofAdd (1 : ZMod 4)) = Multiplicative.ofAdd (3 : ZMod 4) :=
            Multiplicative.toAdd.injective h1
          rw [hx, map_pow, h1']
          apply Multiplicative.toAdd.injective
          rw [← hx, toAdd_pow, toAdd_ofAdd, MulEquiv.inv_apply, toAdd_inv, nsmul_eq_mul,
            ZMod.natCast_zmod_val]
          exact (by decide : ∀ a : ZMod 4, a * 3 = -a) x.toAdd
      by_cases hinv : MulEquiv.inv Z4 ∈ H
      · right; left; rw [z4Wedge22_eq_conjugateInverse, SchurRing.conjugateInverse_def]
        congr 1; exact le_antisymm (fun φ hφ ↦ (hall φ).elim (fun h ↦ h ▸ Subgroup.one_mem _)
          (fun h ↦ h ▸ Subgroup.mem_zpowers _)) (Subgroup.zpowers_le.mpr hinv)
      · right; right; rw [← SchurRing.automorphic_bot_eq_discrete]
        congr 1; rw [eq_bot_iff]; intro φ hφ
        exact (hall φ).elim (fun h ↦ h ▸ Subgroup.mem_bot.mpr rfl) fun h ↦ absurd (h ▸ hφ) hinv
    · exfalso
      have hprod : Nat.card H₁ * Nat.card H₂ = 4 := by
        rw [← Nat.card_prod, Nat.card_congr e.toEquiv,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have h1 : 2 ≤ Nat.card H₁ := Finite.one_lt_card
      have h2 : 2 ≤ Nat.card H₂ := Finite.one_lt_card
      have hc1 : Nat.card H₁ = 2 := by nlinarith
      have hc2 : Nat.card H₂ = 2 := by nlinarith
      have hsq : ∀ p : H₁ × H₂, p ^ 2 = 1 := fun ⟨a, b⟩ ↦ by
        classical
        let _ : Fintype H₁ := Fintype.ofFinite H₁
        let _ : Fintype H₂ := Fintype.ofFinite H₂
        apply Prod.ext
        · have := pow_card_eq_one (x := a); rwa [← Nat.card_eq_fintype_card, hc1] at this
        · have := pow_card_eq_one (x := b); rwa [← Nat.card_eq_fintype_card, hc2] at this
      have h1sq : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 := by
        have := congrArg e (hsq (e.symm (Multiplicative.ofAdd (1 : ZMod 4))))
        simpa [map_pow] using this
      exact absurd (congrArg Multiplicative.toAdd h1sq) (by decide)
    · rw [SchurSection.isProper_iff] at hU
      have hL : U.lower = z4H2 := (subgroup_z4_cases U.lower).elim
        (fun h ↦ absurd h hU.1) (fun h ↦ h.resolve_right fun ht ↦ hU.2 (eq_top_iff.mpr (ht ▸ U.le)))
      have hH : U.upper = z4H2 := (subgroup_z4_cases U.upper).elim
        (fun h ↦ absurd (eq_bot_iff.mpr (h ▸ U.le)) hU.1) (fun h ↦ h.resolve_right hU.2)
      right; left
      have hS' : S' = SchurRing.discrete U.upper :=
        eq_discrete_of_card_le_two (by rw [hH, natCard_zmodSubgroup (d := 2) (m := 2) rfl]) S'
      have hT' : T' = SchurRing.discrete (Z4 ⧸ U.lower) := eq_discrete_of_card_le_two (by
        have heq := zmodQuotEquiv (n := 4) (m := 2) (by decide)
        rw [hL, Nat.card_congr heq.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) T'
      apply ext_sameClass; intro x y
      rw [sameClass_wedgeProduct_iff, hS', hT']
      unfold z4Wedge22 zmodWedge; rw [sameClass_wedgeProductTrivial_iff]
      have hq : ∀ u v : Z4,
          (QuotientGroup.mk' U.lower u = QuotientGroup.mk' U.lower v ↔
            QuotientGroup.mk' z4H2 u = QuotientGroup.mk' z4H2 v) := fun u v ↦ by
        simp only [QuotientGroup.mk'_apply, QuotientGroup.eq, hL]
      have hdiscH : (SchurRing.discrete Z2).map (zmodSubgroupEquiv (d := 2) (m := 2) rfl) =
          SchurRing.discrete z4H2 :=
        eq_discrete_of_card_le_two (by rw [natCard_zmodSubgroup (d := 2) (m := 2) rfl]) _
      have hdiscQ : (SchurRing.discrete Z2).map (zmodQuotEquiv (n := 4) (m := 2) (by decide)).symm =
          SchurRing.discrete (Z4 ⧸ z4H2) := eq_discrete_of_card_le_two (by
        have heq := zmodQuotEquiv (n := 4) (m := 2) (by decide)
        rw [Nat.card_congr heq.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) _
      rw [hdiscH, hdiscQ]
      simp only [sameClass_discrete_iff, Subtype.mk.injEq, hH, hq]
end ZMod4
section ZMod6
private def z6RingEquiv : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)
/-- The canonical Chinese Remainder Theorem group isomorphism
`Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 3)`. -/
def z6EquivProd : Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
  (AddEquiv.toMultiplicative z6RingEquiv.toAddEquiv).trans
    { toFun := fun x ↦ (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
      invFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
/-- Explicit evaluation of `z6EquivProd` on `Multiplicative.ofAdd a` via canonical modular
reductions `ZMod.castHom`. -/
theorem z6EquivProd_ofAdd (a : ZMod 6) : z6EquivProd (Multiplicative.ofAdd a) =
    (Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) a),
      Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) a)) := (rfl)
/-- The left wedge product $\mathfrak{S}_2 \wedge \mathfrak{S}_3$ over `Multiplicative (ZMod 6)`
formed over the unique order-2 subgroup. -/
noncomputable def z6Wedge23 (S₂ : SchurRing (Multiplicative (ZMod 2)))
    (S₃ : SchurRing (Multiplicative (ZMod 3))) : SchurRing (Multiplicative (ZMod 6)) :=
  zmodWedge (d := 2) (m := 3) (n := 6) rfl S₂ S₃
/-- Definitional formula for `z6Wedge23`. -/
theorem z6Wedge23_def (S₂ : SchurRing (Multiplicative (ZMod 2)))
    (S₃ : SchurRing (Multiplicative (ZMod 3))) :
    z6Wedge23 S₂ S₃ = zmodWedge (d := 2) (m := 3) (n := 6) rfl S₂ S₃ := (rfl)
/-- The right wedge product $\mathfrak{S}_3 \wedge \mathfrak{S}_2$ over `Multiplicative (ZMod 6)`
formed over the unique order-3 subgroup. -/
noncomputable def z6Wedge32 (S₃ : SchurRing (Multiplicative (ZMod 3)))
    (S₂ : SchurRing (Multiplicative (ZMod 2))) : SchurRing (Multiplicative (ZMod 6)) :=
  zmodWedge (d := 3) (m := 2) (n := 6) rfl S₃ S₂
/-- Definitional formula for `z6Wedge32`. -/
theorem z6Wedge32_def (S₃ : SchurRing (Multiplicative (ZMod 3)))
    (S₂ : SchurRing (Multiplicative (ZMod 2))) :
    z6Wedge32 S₃ S₂ = zmodWedge (d := 3) (m := 2) (n := 6) rfl S₃ S₂ := (rfl)
/-- The direct product $\mathfrak{S}_2 \times \mathfrak{S}_3$ over `Multiplicative (ZMod 6)`
obtained by transporting `S₂.prod S₃` along `z6EquivProd.symm`. -/
def z6Prod23 (S₂ : SchurRing (Multiplicative (ZMod 2)))
    (S₃ : SchurRing (Multiplicative (ZMod 3))) : SchurRing (Multiplicative (ZMod 6)) :=
  (S₂.prod S₃).map z6EquivProd.symm
/-- Definitional formula for `z6Prod23`. -/
theorem z6Prod23_def (S₂ : SchurRing (Multiplicative (ZMod 2)))
    (S₃ : SchurRing (Multiplicative (ZMod 3))) :
    z6Prod23 S₂ S₃ = (S₂.prod S₃).map z6EquivProd.symm := (rfl)
private lemma sameClass_z6Prod23 (S₂ : SchurRing Z2) (S₃ : SchurRing Z3) (a b : ZMod 6) :
    sameClass (z6Prod23 S₂ S₃) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      sameClass S₂ (Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) a))
        (Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) b)) ∧
      sameClass S₃ (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) a))
        (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) b)) := by
  rw [z6Prod23_def, sameClass_map_symm_iff, sameClass_prod_iff, z6EquivProd_ofAdd,
    z6EquivProd_ofAdd]
/-- Over `Multiplicative (ZMod 6)`, the direct product $\mathcal{Z}_2 \times \mathcal{Z}_3^0$
equals the conjugate-inverse Schur ring $\mathcal{Z}_6^\pm$. -/
theorem z6Prod23_trivial_eq_conjugateInverse :
    z6Prod23 (SchurRing.discrete (Multiplicative (ZMod 2)))
      (SchurRing.trivial (Multiplicative (ZMod 3))) =
      SchurRing.conjugateInverse (Multiplicative (ZMod 6)) :=
  ext_sameClass_zmod fun a b ↦ by
    rw [sameClass_z6Prod23, sameClass_discrete_zmod, sameClass_trivial_zmod, sameClass_conjInv_zmod]
    revert a b; decide
/-- Over `Multiplicative (ZMod 6)`, the direct product $\mathcal{Z}_2 \times \mathcal{Z}_3$
equals the discrete Schur ring $\mathcal{Z}_6$. -/
theorem z6Prod23_discrete :
    z6Prod23 (SchurRing.discrete (Multiplicative (ZMod 2)))
      (SchurRing.discrete (Multiplicative (ZMod 3))) =
      SchurRing.discrete (Multiplicative (ZMod 6)) :=
  ext_sameClass_zmod fun a b ↦ by
    rw [sameClass_z6Prod23, sameClass_discrete_zmod, sameClass_discrete_zmod,
      sameClass_discrete_zmod]
    revert a b; decide
/-- The complete list of the 7 Schur rings over `Multiplicative (ZMod 6)`:
$\mathcal{Z}_2 \wedge \mathcal{Z}_3^0$, $\mathcal{Z}_2 \wedge \mathcal{Z}_3$,
$\mathcal{Z}_3^0 \wedge \mathcal{Z}_2$, $\mathcal{Z}_3 \wedge \mathcal{Z}_2$,
$\mathcal{Z}_6^0$, $\mathcal{Z}_2 \times \mathcal{Z}_3^0\ (= \mathcal{Z}_6^\pm)$, and
$\mathcal{Z}_2 \times \mathcal{Z}_3\ (= \mathcal{Z}_6)$. -/
noncomputable def z6SchurRings : List (SchurRing (Multiplicative (ZMod 6))) :=
  [z6Wedge23 (SchurRing.discrete _) (SchurRing.trivial _),
    z6Wedge23 (SchurRing.discrete _) (SchurRing.discrete _),
    z6Wedge32 (SchurRing.trivial _) (SchurRing.discrete _),
    z6Wedge32 (SchurRing.discrete _) (SchurRing.discrete _),
    SchurRing.trivial _,
    z6Prod23 (SchurRing.discrete _) (SchurRing.trivial _),
    z6Prod23 (SchurRing.discrete _) (SchurRing.discrete _)]
/-- Definitional formula for `z6SchurRings`. -/
theorem z6SchurRings_def : z6SchurRings =
    [z6Wedge23 (SchurRing.discrete (Multiplicative (ZMod 2)))
        (SchurRing.trivial (Multiplicative (ZMod 3))),
      z6Wedge23 (SchurRing.discrete (Multiplicative (ZMod 2)))
        (SchurRing.discrete (Multiplicative (ZMod 3))),
      z6Wedge32 (SchurRing.trivial (Multiplicative (ZMod 3)))
        (SchurRing.discrete (Multiplicative (ZMod 2))),
      z6Wedge32 (SchurRing.discrete (Multiplicative (ZMod 3)))
        (SchurRing.discrete (Multiplicative (ZMod 2))),
      SchurRing.trivial (Multiplicative (ZMod 6)),
      z6Prod23 (SchurRing.discrete (Multiplicative (ZMod 2)))
        (SchurRing.trivial (Multiplicative (ZMod 3))),
      z6Prod23 (SchurRing.discrete (Multiplicative (ZMod 2)))
        (SchurRing.discrete (Multiplicative (ZMod 3)))] := (rfl)
/-- There are exactly 7 Schur rings over `Multiplicative (ZMod 6)`. -/
theorem schurRingCount_six : schurRingCount 6 = 7 := table_semiprime_values.1
/-- The list `z6SchurRings` has length 7. -/
@[simp] theorem z6SchurRings_length : z6SchurRings.length = 7 := (rfl)
private def z6Rel : Fin 7 → ZMod 6 → ZMod 6 → Bool
  | 0, a, b => relWedge (d := 2) (m := 3) (by decide) (relDiscrete 2) (relTrivial 3) a b
  | 1, a, b => relWedge (d := 2) (m := 3) (by decide) (relDiscrete 2) (relDiscrete 3) a b
  | 2, a, b => relWedge (d := 3) (m := 2) (by decide) (relTrivial 3) (relDiscrete 2) a b
  | 3, a, b => relWedge (d := 3) (m := 2) (by decide) (relDiscrete 3) (relDiscrete 2) a b
  | 4, a, b => relTrivial 6 a b
  | 5, a, b => relConjInv 6 a b
  | 6, a, b => relDiscrete 6 a b
private lemma sameClass_z6SchurRings_get (i : Fin 7) (a b : ZMod 6) :
    sameClass (z6SchurRings[i.1]'(by rw [z6SchurRings_length]; exact i.2))
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ z6Rel i a b = true := by
  fin_cases i
  · exact sameClass_zmodWedge_rel (d := 2) (m := 3) rfl
      sameClass_discrete_zmod sameClass_trivial_zmod a b
  · exact sameClass_zmodWedge_rel (d := 2) (m := 3) rfl
      sameClass_discrete_zmod sameClass_discrete_zmod a b
  · exact sameClass_zmodWedge_rel (d := 3) (m := 2) rfl
      sameClass_trivial_zmod sameClass_discrete_zmod a b
  · exact sameClass_zmodWedge_rel (d := 3) (m := 2) rfl
      sameClass_discrete_zmod sameClass_discrete_zmod a b
  · exact sameClass_trivial_zmod a b
  · change sameClass (z6Prod23 _ _) _ _ ↔ _
    rw [z6Prod23_trivial_eq_conjugateInverse]; exact sameClass_conjInv_zmod a b
  · change sameClass (z6Prod23 _ _) _ _ ↔ _
    rw [z6Prod23_discrete]; exact sameClass_discrete_zmod a b
/-- The 7 Schur rings listed in `z6SchurRings` are pairwise distinct. -/
theorem z6SchurRings_nodup : z6SchurRings.Nodup :=
  nodup_of_sameClass_rel z6SchurRings_length z6Rel sameClass_z6SchurRings_get (by decide)
/-- Every Schur ring over `Multiplicative (ZMod 6)` appears in `z6SchurRings`. -/
theorem mem_z6SchurRings (S : SchurRing (Multiplicative (ZMod 6))) : S ∈ z6SchurRings :=
  mem_list_of_nodup_of_card_eq z6SchurRings_nodup
    (by rw [z6SchurRings_length, ← schurRingCount_def 6, schurRingCount_six]) S
end ZMod6
end Papers.arxiv_2005_06373
