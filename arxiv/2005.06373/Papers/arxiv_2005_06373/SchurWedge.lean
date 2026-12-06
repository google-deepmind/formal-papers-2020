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

public import Papers.arxiv_2005_06373.SchurEquiv

/-!
# Wedge Products, Wedge-Decomposability, and Cyclic Classification of Schur Rings

This module formalizes the wedge product $\mathfrak{S} \wedge_U \mathfrak{T}$, wedge-decomposable
and wedge-indecomposable Schur rings, and the Leung--Man cyclic classification from Section 2 of
Keller, Misseldine, and Sullivan, *Counting Schur Rings over Cyclic Groups of Semi-prime Order*
(`arXiv:2005.06373`).

## Main declarations

* `SchurRing.wedgeProduct`, `SchurRing.wedgeProduct_classes`,
  `SchurRing.mem_wedgeProduct_classes_iff`, `SchurRing.isSubgroup_lower_wedgeProduct`,
  `SchurRing.isSubgroup_upper_wedgeProduct`, `SchurRing.subring_upper_wedgeProduct`,
  `SchurRing.quotient_lower_wedgeProduct`: wedge product $\mathfrak{S} \wedge_U \mathfrak{T}$
  over a compatible section $U = [K, H]$.
* `SchurRing.wedgeProductTrivial`, `SchurRing.wedgeProductTrivial_classes`: trivial-section
  specialization $\mathfrak{S} \wedge_{[H, H]} \mathfrak{T}$ where compatibility is automatic.
* `SchurRing.IsWedgeDecomposable`, `SchurRing.isWedgeDecomposable_iff`,
  `SchurRing.IsWedgeIndecomposable`, `SchurRing.isWedgeIndecomposable_iff`,
  `SchurRing.isWedgeDecomposable_iff_supercharacter`,
  `SchurRing.isWedgeDecomposable_iff_isSubgroup`,
  `SchurRing.isWedgeDecomposable_map_iff`.
* `SchurRing.cyclic_classification_of_ne_trivial`: Leung--Man classification of Schur rings over
  any nontrivial finite cyclic group.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 2: wedge product $\mathfrak{S} \wedge_U \mathfrak{T}$,
    compatibility $\pi(\mathfrak{S}) = \mathfrak{T}_{H/K}$, wedge-decomposable /
    wedge-indecomposable Schur rings, and the Fundamental Theorem of Schur Rings over Cyclic
    Groups (Leung and Man).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (SupercharacterTheory
  quotientSubgroupOfMulEquiv)

section WedgeProduct

namespace SchurRing

variable {G : Type*} [CommGroup G] [Finite G]

/-- The **wedge product** $\mathfrak{S} \wedge_U \mathfrak{T}$ of a Schur ring `S` over
`U.upper` and a Schur ring `T` over `G ⧸ U.lower` along a section `U = [K, H]` satisfying the
compatibility condition $\pi(\mathfrak{S}) = \mathfrak{T}_{H/K}$. -/
noncomputable def wedgeProduct (U : SchurSection G)
    (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT) :
    SchurRing G :=
  have := U.normal_lower
  let eU := schurRingEquivSupercharacterTheory U.upper
  let eQ := schurRingEquivSupercharacterTheory (G ⧸ U.lower)
  let hNS : (eU S).IsSupernormal (U.lower.subgroupOf U.upper) :=
    (isSubgroup_iff_isSupernormal S (U.lower.subgroupOf U.upper)).mp hLS
  let hMQ : (eQ T).IsSupernormal (U.upper.map (QuotientGroup.mk' U.lower)) :=
    (isSubgroup_iff_isSupernormal T (U.upper.map (QuotientGroup.mk' U.lower))).mp hUT
  have hcompat' :
      ((eU S).deflate (U.lower.subgroupOf U.upper) hNS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        (eQ T).restrict (U.upper.map (QuotientGroup.mk' U.lower)) hMQ := by
    have hc := congrArg
      (schurRingEquivSupercharacterTheory (U.upper.map (QuotientGroup.mk' U.lower))) hcompat
    simpa only [eU, eQ, schurRingEquivSupercharacterTheory_map,
      schurRingEquivSupercharacterTheory_quotient,
      schurRingEquivSupercharacterTheory_subring] using hc
  (schurRingEquivSupercharacterTheory G).symm <|
    SupercharacterTheory.deltaProduct U.le (eU S) (eQ T)
      (SupercharacterTheory.isConjInvariant_of_commGroup (eU S)) hNS hMQ hcompat'

private lemma apply_wedgeProduct (U : SchurSection G)
    (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT) :
    ∃ (hNS : (schurRingEquivSupercharacterTheory U.upper S).IsSupernormal
          (U.lower.subgroupOf U.upper))
      (hMQ : (schurRingEquivSupercharacterTheory (G ⧸ U.lower) T).IsSupernormal
          (U.upper.map (QuotientGroup.mk' U.lower)))
      (hcompat' :
        have := U.normal_lower
        ((schurRingEquivSupercharacterTheory U.upper S).deflate
            (U.lower.subgroupOf U.upper) hNS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
          (schurRingEquivSupercharacterTheory (G ⧸ U.lower) T).restrict
            (U.upper.map (QuotientGroup.mk' U.lower)) hMQ),
      have := U.normal_lower
      schurRingEquivSupercharacterTheory G (wedgeProduct U S T hLS hUT hcompat) =
        SupercharacterTheory.deltaProduct U.le
          (schurRingEquivSupercharacterTheory U.upper S)
          (schurRingEquivSupercharacterTheory (G ⧸ U.lower) T)
          (SupercharacterTheory.isConjInvariant_of_commGroup _) hNS hMQ hcompat' := by
  have := U.normal_lower
  exact ⟨_, _, _, (schurRingEquivSupercharacterTheory G).apply_symm_apply _⟩

@[simp, grind =]
theorem wedgeProduct_classes (U : SchurSection G)
    (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT) :
    (wedgeProduct U S T hLS hUT hcompat).classes =
      ((fun K : Set U.upper ↦ (Subtype.val : U.upper → G) '' K) '' S.classes) ∪
        ((fun L : Set (G ⧸ U.lower) ↦ (QuotientGroup.mk' U.lower) ⁻¹' L) ''
          {L ∈ T.classes |
            ¬ L ⊆ (U.upper.map (QuotientGroup.mk' U.lower) : Set (G ⧸ U.lower))}) := by
  have := U.normal_lower
  obtain ⟨hNS, hMQ, hcompat', hEq⟩ := apply_wedgeProduct U S T hLS hUT hcompat
  rw [← schurRingEquivSupercharacterTheory_superclasses, hEq,
    SupercharacterTheory.deltaProduct_superclasses,
    schurRingEquivSupercharacterTheory_superclasses,
    schurRingEquivSupercharacterTheory_superclasses]

theorem mem_wedgeProduct_classes_iff (U : SchurSection G)
    (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT)
    {C : Set G} :
    C ∈ (wedgeProduct U S T hLS hUT hcompat).classes ↔
      (∃ K ∈ S.classes, (Subtype.val : U.upper → G) '' K = C) ∨
        (∃ L ∈ T.classes, ¬ L ⊆ (U.upper.map (QuotientGroup.mk' U.lower) : Set (G ⧸ U.lower)) ∧
          (QuotientGroup.mk' U.lower) ⁻¹' L = C) := by
  rw [wedgeProduct_classes]
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, and_assoc]

theorem isSubgroup_lower_wedgeProduct (U : SchurSection G)
    (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT) :
    (wedgeProduct U S T hLS hUT hcompat).IsSubgroup U.lower := by
  have := U.normal_lower
  obtain ⟨_, _, _, hEq⟩ := apply_wedgeProduct U S T hLS hUT hcompat
  rw [isSubgroup_iff_isSupernormal, hEq]
  exact SupercharacterTheory.isSupernormal_left_deltaProduct U.le _ _ _ _ _ _

theorem isSubgroup_upper_wedgeProduct (U : SchurSection G)
    (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT) :
    (wedgeProduct U S T hLS hUT hcompat).IsSubgroup U.upper := by
  have := U.normal_lower
  obtain ⟨_, _, _, hEq⟩ := apply_wedgeProduct U S T hLS hUT hcompat
  rw [isSubgroup_iff_isSupernormal, hEq]
  exact SupercharacterTheory.isSupernormal_right_deltaProduct U.le _ _ _ _ _ _

@[simp]
theorem subring_upper_wedgeProduct (U : SchurSection G)
    (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT) :
    (wedgeProduct U S T hLS hUT hcompat).subring U.upper
      (isSubgroup_upper_wedgeProduct U S T hLS hUT hcompat) = S := by
  have := U.normal_lower
  obtain ⟨hNS, hMQ, hcompat', hEq⟩ := apply_wedgeProduct U S T hLS hUT hcompat
  apply (schurRingEquivSupercharacterTheory U.upper).injective
  rw [schurRingEquivSupercharacterTheory_subring]
  have h1 : ∀ (𝒯 : SupercharacterTheory G) (hM : 𝒯.IsSupernormal U.upper),
      𝒯 = SupercharacterTheory.deltaProduct U.le
        (schurRingEquivSupercharacterTheory U.upper S)
        (schurRingEquivSupercharacterTheory (G ⧸ U.lower) T)
        (SupercharacterTheory.isConjInvariant_of_commGroup _) hNS hMQ hcompat' →
      𝒯.restrict U.upper hM =
        (SupercharacterTheory.deltaProduct U.le
          (schurRingEquivSupercharacterTheory U.upper S)
          (schurRingEquivSupercharacterTheory (G ⧸ U.lower) T)
          (SupercharacterTheory.isConjInvariant_of_commGroup _) hNS hMQ hcompat').restrict
          U.upper
          (SupercharacterTheory.isSupernormal_right_deltaProduct U.le _ _ _ _ _ _) := by
    rintro _ _ rfl; rfl
  rw [h1 _ _ hEq]
  exact SupercharacterTheory.restrict_deltaProduct U.le _ _ _ _ _ _ _

@[simp]
theorem quotient_lower_wedgeProduct (U : SchurSection G)
    (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT) :
    have := U.normal_lower
    (wedgeProduct U S T hLS hUT hcompat).quotient U.lower
      (isSubgroup_lower_wedgeProduct U S T hLS hUT hcompat) = T := by
  have := U.normal_lower
  obtain ⟨hNS, hMQ, hcompat', hEq⟩ := apply_wedgeProduct U S T hLS hUT hcompat
  apply (schurRingEquivSupercharacterTheory (G ⧸ U.lower)).injective
  rw [schurRingEquivSupercharacterTheory_quotient]
  have h1 : ∀ (𝒯 : SupercharacterTheory G) (hN : 𝒯.IsSupernormal U.lower),
      𝒯 = SupercharacterTheory.deltaProduct U.le
        (schurRingEquivSupercharacterTheory U.upper S)
        (schurRingEquivSupercharacterTheory (G ⧸ U.lower) T)
        (SupercharacterTheory.isConjInvariant_of_commGroup _) hNS hMQ hcompat' →
      𝒯.deflate U.lower hN =
        (SupercharacterTheory.deltaProduct U.le
          (schurRingEquivSupercharacterTheory U.upper S)
          (schurRingEquivSupercharacterTheory (G ⧸ U.lower) T)
          (SupercharacterTheory.isConjInvariant_of_commGroup _) hNS hMQ hcompat').deflate
          U.lower
          (SupercharacterTheory.isSupernormal_left_deltaProduct U.le _ _ _ _ _ _) := by
    rintro _ _ rfl; rfl
  rw [h1 _ _ hEq]
  exact SupercharacterTheory.deflate_deltaProduct U.le _ _ _ _ _ _ _

/-- The wedge product $\mathfrak{S} \wedge_{[H, H]} \mathfrak{T}$ along a trivial section
$U = [H, H]$, where compatibility holds automatically for every `S : SchurRing H` and
`T : SchurRing (G ⧸ H)`. -/
noncomputable def wedgeProductTrivial (H : Subgroup G) (S : SchurRing H)
    (T : SchurRing (G ⧸ H)) : SchurRing G :=
  (schurRingEquivSupercharacterTheory G).symm <|
    SupercharacterTheory.starProduct H
      (schurRingEquivSupercharacterTheory H S)
      (schurRingEquivSupercharacterTheory (G ⧸ H) T)
      (SupercharacterTheory.isConjInvariant_of_commGroup _)

/-- Applying `schurRingEquivSupercharacterTheory` to `wedgeProductTrivial` yields
`SupercharacterTheory.starProduct`. -/
theorem wedgeProductTrivial_eq_of_supercharacter (H : Subgroup G) (S : SchurRing H)
    (T : SchurRing (G ⧸ H)) :
    schurRingEquivSupercharacterTheory G (wedgeProductTrivial H S T) =
      SupercharacterTheory.starProduct H
        (schurRingEquivSupercharacterTheory H S)
        (schurRingEquivSupercharacterTheory (G ⧸ H) T)
        (SupercharacterTheory.isConjInvariant_of_commGroup _) :=
  (schurRingEquivSupercharacterTheory G).apply_symm_apply _

@[simp, grind =]
theorem wedgeProductTrivial_classes (H : Subgroup G) (S : SchurRing H)
    (T : SchurRing (G ⧸ H)) :
    (wedgeProductTrivial H S T).classes =
      ((fun K : Set H ↦ (Subtype.val : H → G) '' K) '' S.classes) ∪
        ((fun L : Set (G ⧸ H) ↦ (QuotientGroup.mk' H) ⁻¹' L) '' (T.classes \ {{1}})) := by
  rw [← schurRingEquivSupercharacterTheory_superclasses, wedgeProductTrivial_eq_of_supercharacter,
    SupercharacterTheory.starProduct_superclasses,
    schurRingEquivSupercharacterTheory_superclasses,
    schurRingEquivSupercharacterTheory_superclasses]

theorem mem_wedgeProductTrivial_classes_iff (H : Subgroup G) (S : SchurRing H)
    (T : SchurRing (G ⧸ H)) {C : Set G} :
    C ∈ (wedgeProductTrivial H S T).classes ↔
      (∃ K ∈ S.classes, (Subtype.val : H → G) '' K = C) ∨
        (∃ L ∈ T.classes, L ≠ {1} ∧ (QuotientGroup.mk' H) ⁻¹' L = C) := by
  rw [wedgeProductTrivial_classes]
  simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, and_assoc]

/-- `H` is an `(wedgeProductTrivial H S T)`-subgroup. -/
theorem isSubgroup_wedgeProductTrivial (H : Subgroup G) (S : SchurRing H)
    (T : SchurRing (G ⧸ H)) :
    (wedgeProductTrivial H S T).IsSubgroup H := by
  rw [isSubgroup_iff_isSupernormal, wedgeProductTrivial_eq_of_supercharacter]
  exact SupercharacterTheory.isSupernormal_starProduct H _ _ _

@[simp]
theorem subring_wedgeProductTrivial (H : Subgroup G) (S : SchurRing H)
    (T : SchurRing (G ⧸ H))
    (hH : (wedgeProductTrivial H S T).IsSubgroup H := isSubgroup_wedgeProductTrivial H S T) :
    (wedgeProductTrivial H S T).subring H hH = S := by
  apply (schurRingEquivSupercharacterTheory H).injective
  rw [schurRingEquivSupercharacterTheory_subring]
  have h1 : ∀ (𝒯 : SupercharacterTheory G) (hN : 𝒯.IsSupernormal H),
      𝒯 = SupercharacterTheory.starProduct H
        (schurRingEquivSupercharacterTheory H S)
        (schurRingEquivSupercharacterTheory (G ⧸ H) T)
        (SupercharacterTheory.isConjInvariant_of_commGroup _) →
      𝒯.restrict H hN =
        (SupercharacterTheory.starProduct H
          (schurRingEquivSupercharacterTheory H S)
          (schurRingEquivSupercharacterTheory (G ⧸ H) T)
          (SupercharacterTheory.isConjInvariant_of_commGroup _)).restrict H
          (SupercharacterTheory.isSupernormal_starProduct H _ _ _) := by
    rintro _ _ rfl; rfl
  rw [h1 _ _ (wedgeProductTrivial_eq_of_supercharacter H S T)]
  exact SupercharacterTheory.restrict_starProduct H _ _ _ _

@[simp]
theorem quotient_wedgeProductTrivial (H : Subgroup G) (S : SchurRing H)
    (T : SchurRing (G ⧸ H))
    (hH : (wedgeProductTrivial H S T).IsSubgroup H := isSubgroup_wedgeProductTrivial H S T) :
    (wedgeProductTrivial H S T).quotient H hH = T := by
  apply (schurRingEquivSupercharacterTheory (G ⧸ H)).injective
  rw [schurRingEquivSupercharacterTheory_quotient]
  have h1 : ∀ (𝒯 : SupercharacterTheory G) (hN : 𝒯.IsSupernormal H),
      𝒯 = SupercharacterTheory.starProduct H
        (schurRingEquivSupercharacterTheory H S)
        (schurRingEquivSupercharacterTheory (G ⧸ H) T)
        (SupercharacterTheory.isConjInvariant_of_commGroup _) →
      𝒯.deflate H hN =
        (SupercharacterTheory.starProduct H
          (schurRingEquivSupercharacterTheory H S)
          (schurRingEquivSupercharacterTheory (G ⧸ H) T)
          (SupercharacterTheory.isConjInvariant_of_commGroup _)).deflate H
          (SupercharacterTheory.isSupernormal_starProduct H _ _ _) := by
    rintro _ _ rfl; rfl
  rw [h1 _ _ (wedgeProductTrivial_eq_of_supercharacter H S T)]
  exact SupercharacterTheory.deflate_starProduct H _ _ _ _

end SchurRing

end WedgeProduct

section WedgeDecomposability

namespace SchurRing

variable {G : Type*} [CommGroup G] [Finite G]

/-- A Schur ring `R` over `G` is **wedge-decomposable** if there exist a proper section
`U = [K, H]` (`⊥ < K ≤ H < ⊤`) and compatible Schur rings `S` over `H` and `T` over `G ⧸ K` such
that `R = wedgeProduct U S T hLS hUT hcompat`. -/
def IsWedgeDecomposable (R : SchurRing G) : Prop :=
  ∃ (U : SchurSection G) (_ : U.IsProper)
    (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
    (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
    (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
    (hcompat :
      have := U.normal_lower
      (S.quotient (U.lower.subgroupOf U.upper) hLS).map
          (quotientSubgroupOfMulEquiv U.lower U.upper) =
        T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT),
    R = wedgeProduct U S T hLS hUT hcompat

theorem isWedgeDecomposable_iff (R : SchurRing G) :
    R.IsWedgeDecomposable ↔
      ∃ (U : SchurSection G) (_ : U.IsProper)
        (S : SchurRing U.upper) (T : SchurRing (G ⧸ U.lower))
        (hLS : S.IsSubgroup (U.lower.subgroupOf U.upper))
        (hUT : T.IsSubgroup (U.upper.map (QuotientGroup.mk' U.lower)))
        (hcompat :
          have := U.normal_lower
          (S.quotient (U.lower.subgroupOf U.upper) hLS).map
              (quotientSubgroupOfMulEquiv U.lower U.upper) =
            T.subring (U.upper.map (QuotientGroup.mk' U.lower)) hUT),
        R = wedgeProduct U S T hLS hUT hcompat :=
  Iff.rfl

/-- A Schur ring `R` over `G` is **wedge-indecomposable** if it is not wedge-decomposable. -/
def IsWedgeIndecomposable (R : SchurRing G) : Prop :=
  ¬ R.IsWedgeDecomposable

theorem isWedgeIndecomposable_iff (R : SchurRing G) :
    R.IsWedgeIndecomposable ↔ ¬ R.IsWedgeDecomposable :=
  Iff.rfl

/-- Equivalence between `SchurRing.IsWedgeDecomposable` and
`SupercharacterTheory.IsNontrivialDeltaProduct` under
`schurRingEquivSupercharacterTheory`. -/
theorem isWedgeDecomposable_iff_supercharacter (R : SchurRing G) :
    R.IsWedgeDecomposable ↔
      (schurRingEquivSupercharacterTheory G R).IsNontrivialDeltaProduct := by
  rw [isWedgeDecomposable_iff, SupercharacterTheory.isNontrivialDeltaProduct_iff]
  constructor
  · rintro ⟨U, hU, S, T, hLS, hUT, hcompat, rfl⟩
    have := U.normal_lower
    rw [SchurSection.isProper_iff] at hU
    obtain ⟨hNS, hMQ, hcompat', hEq⟩ := apply_wedgeProduct U S T hLS hUT hcompat
    exact ⟨U.lower, U.upper, U.normal_lower, inferInstance, U.le, hU.1, hU.2,
      schurRingEquivSupercharacterTheory U.upper S,
      schurRingEquivSupercharacterTheory (G ⧸ U.lower) T,
      SupercharacterTheory.isConjInvariant_of_commGroup _,
      hNS, hMQ, hcompat', hEq⟩
  · rintro ⟨K, H, hK_norm, _, hKH, hK_bot, hH_top, 𝒮, 𝒬, _, hNS, hMH, hcompat, hEq⟩
    let U : SchurSection G := ⟨K, H, hKH, hK_norm⟩
    have hU : U.IsProper := (SchurSection.isProper_iff U).mpr ⟨hK_bot, hH_top⟩
    let S := (schurRingEquivSupercharacterTheory H).symm 𝒮
    let T := (schurRingEquivSupercharacterTheory (G ⧸ K)).symm 𝒬
    have hLS : S.IsSubgroup (K.subgroupOf H) := by
      rw [isSubgroup_iff_isSupernormal, Equiv.apply_symm_apply]
      exact hNS
    have hUT : T.IsSubgroup (H.map (QuotientGroup.mk' K)) := by
      rw [isSubgroup_iff_isSupernormal, Equiv.apply_symm_apply]
      exact hMH
    have hcompat' :
        (S.quotient (K.subgroupOf H) hLS).map (quotientSubgroupOfMulEquiv K H) =
          T.subring (H.map (QuotientGroup.mk' K)) hUT := by
      apply (schurRingEquivSupercharacterTheory (H.map (QuotientGroup.mk' K))).injective
      simpa only [S, T, schurRingEquivSupercharacterTheory_map,
        schurRingEquivSupercharacterTheory_quotient,
        schurRingEquivSupercharacterTheory_subring, Equiv.apply_symm_apply] using hcompat
    obtain ⟨_, _, _, hEq'⟩ := apply_wedgeProduct U S T hLS hUT hcompat'
    refine ⟨U, hU, S, T, hLS, hUT, hcompat',
      (schurRingEquivSupercharacterTheory G).injective ?_⟩
    rw [hEq, hEq']
    simp only [U, S, T, Equiv.apply_symm_apply]

/-- Coset-invariance characterization of `SchurRing.IsWedgeDecomposable`: `R` is
wedge-decomposable if and only if there exist subgroups `K ≤ H` with `K ≠ ⊥` and `H ≠ ⊤` that are
both `R`-subgroups and such that every `R`-class outside `H` is a union of `K`-cosets. -/
theorem isWedgeDecomposable_iff_isSubgroup (R : SchurRing G) :
    R.IsWedgeDecomposable ↔
      ∃ (K H : Subgroup G), K ≤ H ∧ K ≠ ⊥ ∧ H ≠ ⊤ ∧
        R.IsSubgroup K ∧ R.IsSubgroup H ∧
        ∀ C ∈ R.classes, ¬ C ⊆ (H : Set G) → ∀ x ∈ C, ∀ k ∈ K, x * k ∈ C := by
  rw [isWedgeDecomposable_iff_supercharacter,
    SupercharacterTheory.isNontrivialDeltaProduct_iff_supernormal,
    schurRingEquivSupercharacterTheory_superclasses]
  simp_rw [isSubgroup_iff_isSupernormal]

theorem isWedgeDecomposable_wedgeProductTrivial {H : Subgroup G} (hH_bot : H ≠ ⊥)
    (hH_top : H ≠ ⊤) (S : SchurRing H) (T : SchurRing (G ⧸ H)) :
    (wedgeProductTrivial H S T).IsWedgeDecomposable := by
  rw [isWedgeDecomposable_iff_isSubgroup]
  have hH_sub : (wedgeProductTrivial H S T).IsSubgroup H :=
    isSubgroup_wedgeProductTrivial H S T
  refine ⟨H, H, le_rfl, hH_bot, hH_top, hH_sub, hH_sub, fun C hC hnot x hx k hk ↦ ?_⟩
  rcases (mem_wedgeProductTrivial_classes_iff H S T).mp hC with
    ⟨K, _, rfl⟩ | ⟨L, _, _, rfl⟩
  · exact False.elim (hnot fun _ ⟨h, _, heq⟩ ↦ heq ▸ h.2)
  · change QuotientGroup.mk' H (x * k) ∈ L
    have hx' : QuotientGroup.mk' H x ∈ L := hx
    simpa only [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff k).mpr hk,
      mul_one] using hx'

@[simp]
theorem isWedgeDecomposable_map_iff {G₁ G₂ : Type*} [CommGroup G₁] [Finite G₁]
    [CommGroup G₂] [Finite G₂] (e : G₁ ≃* G₂) (R : SchurRing G₁) :
    (R.map e).IsWedgeDecomposable ↔ R.IsWedgeDecomposable := by
  rw [isWedgeDecomposable_iff_supercharacter, isWedgeDecomposable_iff_supercharacter,
    schurRingEquivSupercharacterTheory_map,
    SupercharacterTheory.isNontrivialDeltaProduct_map_iff]

/-- **Fundamental Theorem of Schur Rings over Cyclic Groups** (Leung and Man): every Schur ring
`S` over a nontrivial finite cyclic group `G` distinct from `SchurRing.trivial G` is either
automorphic, a nontrivial direct product, or wedge-decomposable. -/
theorem cyclic_classification_of_ne_trivial [IsCyclic G] [Nontrivial G] (S : SchurRing G)
    (hS : S ≠ SchurRing.trivial G) :
    S.IsAutomorphismOrbit ∨ S.IsNontrivialDirectProduct ∨ S.IsWedgeDecomposable := by
  have h𝒯 : schurRingEquivSupercharacterTheory G S ≠
      SupercharacterTheory.maximal G := by
    intro hEq
    apply hS
    apply (schurRingEquivSupercharacterTheory G).injective
    rw [schurRingEquivSupercharacterTheory_trivial,
      SupercharacterTheory.coarsest_eq_maximal]
    exact hEq
  rw [isAutomorphismOrbit_iff_supercharacter, isNontrivialDirectProduct_iff_supercharacter,
    isWedgeDecomposable_iff_supercharacter]
  exact SupercharacterTheory.leungMan_hendrickson_cyclic_classification _ h𝒯

end SchurRing

end WedgeDecomposability

end Papers.arxiv_2005_06373
