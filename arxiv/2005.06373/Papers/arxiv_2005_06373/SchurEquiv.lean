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

public import PaperLib.RepresentationTheory.Rep.Supercharacter.CyclicClassification
public import Papers.arxiv_2005_06373.SchurProducts

import Papers.arxiv_2005_06373.SubgroupCounting

/-!
# Equivalence with Abelian Supercharacter Theories and Prime-Order Enumeration

This module establishes the canonical bijection between Schur rings `SchurRing G` and
Diaconis--Isaacs supercharacter theories `SupercharacterTheory G` over any finite
commutative group `G`, together with compatibility for all basic operations and the prime-order
enumeration $\Omega(p) = d(p - 1)$ from Section 2 of Keller, Misseldine, and Sullivan,
*Counting Schur Rings over Cyclic Groups of Semi-prime Order* (`arXiv:2005.06373`).

## Main declarations

* `SchurRing.ofSupercharacterTheory`, `SchurRing.ofSupercharacterTheory_classes`: canonical
  Schur ring induced by any `SupercharacterTheory G` on a finite group `G`.
* `schurRingEquivSupercharacterTheory`, `schurRingEquivSupercharacterTheory_superclasses`,
  `schurRingEquivSupercharacterTheory_symm_classes`: canonical equivalence
  `SchurRing G ≃ SupercharacterTheory G` for finite commutative groups `G`.
* Compatibility lemmas: `schurRingEquivSupercharacterTheory_trivial`,
  `schurRingEquivSupercharacterTheory_discrete`, `schurRingEquivSupercharacterTheory_automorphic`,
  `schurRingEquivSupercharacterTheory_prod`, `isSubgroup_iff_isSupernormal`,
  `schurRingEquivSupercharacterTheory_subring`, `schurRingEquivSupercharacterTheory_quotient`,
  `schurRingEquivSupercharacterTheory_map`.
* Cyclic structure & prime order: `SchurRing.IsAutomorphismOrbit`,
  `SchurRing.IsNontrivialDirectProduct`, `SchurRing.automorphic_injective_of_isCyclic`,
  `schurRingCount_prime`.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 1 & Section 2: correspondence between Schur rings and
    supercharacter theories over finite abelian groups, injectivity of
    $\mathcal{H} \mapsto \mathcal{Z}_n^{\mathcal{H}}$, and prime-order enumeration
    $\Omega(p) = d(p - 1)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (SupercharacterTheory setSum
  setSum_singleton supercharacter conj_supercharacter
  existsUnique_supercharacterTheory_iff_isCentralSubalgebra isCentralSubalgebra_iff
  mem_autSuperclasses_iff mem_span_setSum_iff)

section SupercharacterBridge

private lemma superclasses_invSet_mem {G : Type*} [Group G] [Finite G]
    (𝒯 : SupercharacterTheory G) {C : Set G} (hC : C ∈ 𝒯.superclasses) :
    invSet C ∈ 𝒯.superclasses := by
  classical
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  obtain ⟨g₀, hg₀⟩ := 𝒯.nonempty_of_mem_superclasses hC
  obtain ⟨D, ⟨hD, hg₀D⟩, _⟩ := 𝒯.isPartition_superclasses.2 g₀⁻¹
  have hchar_eq : ∀ (g : G), g ∈ C →
      ∀ X ∈ 𝒯.supercharBlocks, supercharacter X g⁻¹ = supercharacter X g₀⁻¹ := by
    intro g hg X hX
    rw [← conj_supercharacter, ← conj_supercharacter,
      𝒯.constant_on_superclasses X hX C hC g hg g₀ hg₀]
  have hind_mem : ∀ K ∈ 𝒯.superclasses, K.indicator (fun _ ↦ (1 : ℂ)) ∈ 𝒯.superclassFunctions := by
    intro K hK
    rw [𝒯.mem_superclassFunctions_iff]
    intro E hE x hx y hy
    by_cases hxK : x ∈ K
    · have hEK := Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hE hx hK hxK
      subst hEK
      simp [hx, hy]
    · have hyK : y ∉ K := fun hyK ↦
        hxK (Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hK hyK hE hy ▸ hx)
      simp [hxK, hyK]
  have hmem_D : ∀ g ∈ C, g⁻¹ ∈ D := by
    intro g hg
    obtain ⟨c, hc, -⟩ := 𝒯.existsUnique_supercharacter_expansion (hind_mem D hD)
    have hind : D.indicator (fun _ ↦ (1 : ℂ)) g⁻¹ = D.indicator (fun _ ↦ (1 : ℂ)) g₀⁻¹ := by
      rw [hc g⁻¹, hc g₀⁻¹]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [hchar_eq g hg X X.2]
    rw [Set.indicator_of_mem hg₀D] at hind
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hind
    exact zero_ne_one hind
  have hsub_C : ∀ y ∈ D, y⁻¹ ∈ C := by
    intro y hy
    obtain ⟨c, hc, -⟩ := 𝒯.existsUnique_supercharacter_expansion (hind_mem C hC)
    have hind : C.indicator (fun _ ↦ (1 : ℂ)) y⁻¹ = C.indicator (fun _ ↦ (1 : ℂ)) (g₀⁻¹)⁻¹ := by
      rw [hc y⁻¹, hc (g₀⁻¹)⁻¹]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [← conj_supercharacter, ← conj_supercharacter,
        𝒯.constant_on_superclasses X X.2 D hD y hy g₀⁻¹ hg₀D]
    rw [inv_inv, Set.indicator_of_mem hg₀] at hind
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hind
    exact zero_ne_one hind
  have hEq : invSet C = D := by
    ext y
    rw [mem_invSet]
    exact ⟨fun hy ↦ inv_inv y ▸ hmem_D y⁻¹ hy, fun hy ↦ hsub_C y hy⟩
  rwa [hEq]

/-- The canonical Schur ring over a finite group `G` induced by a Diaconis--Isaacs supercharacter
theory `𝒯 : SupercharacterTheory G`. -/
def SchurRing.ofSupercharacterTheory {G : Type*} [Group G] [Finite G]
    (𝒯 : SupercharacterTheory G) : SchurRing G where
  classes := 𝒯.superclasses
  isPartition_classes := 𝒯.isPartition_superclasses
  singleton_one_mem_classes := 𝒯.singleton_one_mem_superclasses
  inv_mem_classes _ hC := superclasses_invSet_mem 𝒯 hC
  mul_mem_span I hI J hJ := by
    refine mul_mem_span_of_const 𝒯.isPartition_superclasses ?_ hI hJ
    intro A hA B hB K hK z₁ hz₁ z₂ hz₂
    have hspan : setSum ℂ A * setSum ℂ B ∈
        Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
      (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2
        _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (Submodule.subset_span ⟨B, hB, rfl⟩)
    have hcoeff := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp
      hspan K hK z₁ hz₁ z₂ hz₂
    rw [coeff_setSum_mul_eq, coeff_setSum_mul_eq] at hcoeff
    exact Nat.cast_injective hcoeff

@[simp, grind =]
theorem SchurRing.ofSupercharacterTheory_classes {G : Type*} [Group G] [Finite G]
    (𝒯 : SupercharacterTheory G) :
    (SchurRing.ofSupercharacterTheory 𝒯).classes = 𝒯.superclasses :=
  (rfl)

private lemma existsUnique_supercharacterTheory_of_comm {G : Type*} [CommGroup G] [Finite G]
    (S : SchurRing G) :
    ∃! 𝒯 : SupercharacterTheory G, 𝒯.superclasses = S.classes := by
  rw [existsUnique_supercharacterTheory_iff_isCentralSubalgebra S.isPartition_classes,
    isCentralSubalgebra_iff (V := Submodule.span ℂ (setSum ℂ '' S.classes))]
  refine ⟨fun x _ ↦ (Subalgebra.mem_center_iff (R := ℂ)).mpr fun y ↦ mul_comm y x, ?_, ?_⟩
  · have h1 : (1 : MonoidAlgebra ℂ G) = setSum ℂ ({1} : Set G) := by
      rw [setSum_singleton, map_one (MonoidAlgebra.of ℂ G)]
    rw [h1]
    exact Submodule.subset_span ⟨{1}, S.singleton_one_mem_classes, rfl⟩
  · intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨I, hI, rfl⟩ := hu
      induction hy using Submodule.span_induction with
      | mem _ hv =>
        obtain ⟨J, hJ, rfl⟩ := hv
        obtain ⟨lam, hlam⟩ := S.mul_setSum_eq_sum ℂ hI hJ
        rw [hlam]
        exact Submodule.sum_mem _ fun K hK ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨K, (Set.toFinite S.classes).mem_toFinset.mp hK, rfl⟩)
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hy₁ hy₂ => rw [mul_add]; exact Submodule.add_mem _ hy₁ hy₂
      | smul c _ _ hy₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy₁
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hx₁ hx₂ => rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂
    | smul c _ _ hx₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx₁

/-- Canonical bijection `SchurRing G ≃ SupercharacterTheory G` for any finite commutative
group `G`, identifying Schur-ring partitions with superclass partitions. -/
noncomputable def schurRingEquivSupercharacterTheory (G : Type*) [CommGroup G] [Finite G] :
    SchurRing G ≃ SupercharacterTheory G where
  toFun S := (existsUnique_supercharacterTheory_of_comm S).choose
  invFun 𝒯 := SchurRing.ofSupercharacterTheory 𝒯
  left_inv S := SchurRing.ext_classes (existsUnique_supercharacterTheory_of_comm S).choose_spec.1
  right_inv 𝒯 := SupercharacterTheory.ext_superclasses
    (existsUnique_supercharacterTheory_of_comm (SchurRing.ofSupercharacterTheory 𝒯)).choose_spec.1

@[simp, grind =]
theorem schurRingEquivSupercharacterTheory_superclasses {G : Type*} [CommGroup G] [Finite G]
    (S : SchurRing G) :
    (schurRingEquivSupercharacterTheory G S).superclasses = S.classes :=
  (existsUnique_supercharacterTheory_of_comm S).choose_spec.1

@[simp, grind =]
theorem schurRingEquivSupercharacterTheory_symm_classes {G : Type*} [CommGroup G] [Finite G]
    (𝒯 : SupercharacterTheory G) :
    ((schurRingEquivSupercharacterTheory G).symm 𝒯).classes = 𝒯.superclasses :=
  (rfl)

section Compatibility

variable {G G₁ G₂ : Type*} [CommGroup G] [Finite G] [CommGroup G₁] [Finite G₁]
  [CommGroup G₂] [Finite G₂]

@[simp]
theorem schurRingEquivSupercharacterTheory_trivial :
    schurRingEquivSupercharacterTheory G (SchurRing.trivial G) =
      SupercharacterTheory.coarsest G := by
  apply SupercharacterTheory.ext_superclasses
  rw [schurRingEquivSupercharacterTheory_superclasses]
  by_cases hnt : Nontrivial G
  · rw [SchurRing.trivial_classes_of_nontrivial,
      SupercharacterTheory.coarsest_eq_maximal,
      SupercharacterTheory.maximal_superclasses]
  · have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
    rw [SchurRing.trivial_classes_of_subsingleton,
      SupercharacterTheory.coarsest_eq_minimal,
      SupercharacterTheory.minimal_superclasses]
    ext C
    simp only [Set.mem_singleton_iff, Set.mem_range]
    refine ⟨fun hC ↦ ⟨ConjClasses.mk 1, ?_⟩, ?_⟩
    · subst hC; ext x
      simp [Subsingleton.elim x 1]
    · rintro ⟨D, rfl⟩
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep D
      ext x
      simp [Subsingleton.elim x 1, Subsingleton.elim g 1]

@[simp]
theorem schurRingEquivSupercharacterTheory_discrete :
    schurRingEquivSupercharacterTheory G (SchurRing.discrete G) =
      SupercharacterTheory.minimal G := by
  apply SupercharacterTheory.ext_superclasses
  rw [schurRingEquivSupercharacterTheory_superclasses, SchurRing.discrete_classes,
    SupercharacterTheory.minimal_superclasses]
  ext C
  simp only [Set.mem_range]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨ConjClasses.mk g, ?_⟩, fun ⟨D, hD⟩ ↦ ?_⟩
  · subst hg; ext x
    simp [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, eq_comm]
  · obtain ⟨g, rfl⟩ := ConjClasses.exists_rep D
    refine ⟨g, ?_⟩; subst hD; ext x
    simp [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, eq_comm]

@[simp]
theorem schurRingEquivSupercharacterTheory_automorphic (H : Subgroup (MulAut G)) :
    schurRingEquivSupercharacterTheory G (SchurRing.automorphic H) =
      SupercharacterTheory.ofSubgroupAut H := by
  apply SupercharacterTheory.ext_superclasses
  rw [schurRingEquivSupercharacterTheory_superclasses, SchurRing.automorphic_classes,
    SupercharacterTheory.ofSubgroupAut_superclasses]
  ext C
  rw [mem_autSuperclasses_iff]
  simp only [Set.mem_range]
  refine exists_congr fun g ↦ ?_
  constructor
  · rintro rfl; ext y; simp [IsConj, eq_comm]
  · rintro rfl; ext y; simp [IsConj, eq_comm]

@[simp]
theorem schurRingEquivSupercharacterTheory_prod (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) :
    schurRingEquivSupercharacterTheory (G₁ × G₂) (S₁.prod S₂) =
      (schurRingEquivSupercharacterTheory G₁ S₁).prod
        (schurRingEquivSupercharacterTheory G₂ S₂) := by
  apply SupercharacterTheory.ext_superclasses
  ext C
  rw [schurRingEquivSupercharacterTheory_superclasses, SchurRing.mem_prod_classes_iff,
    SupercharacterTheory.mem_prod_superclasses_iff,
    schurRingEquivSupercharacterTheory_superclasses,
    schurRingEquivSupercharacterTheory_superclasses]

theorem isSubgroup_iff_isSupernormal (S : SchurRing G) (H : Subgroup G) :
    S.IsSubgroup H ↔ (schurRingEquivSupercharacterTheory G S).IsSupernormal H := by
  rw [SchurRing.isSubgroup_def, SupercharacterTheory.isSupernormal_iff,
    schurRingEquivSupercharacterTheory_superclasses]

@[simp]
theorem schurRingEquivSupercharacterTheory_subring (S : SchurRing G) (H : Subgroup G)
    (hH : S.IsSubgroup H) :
    schurRingEquivSupercharacterTheory H (S.subring H hH) =
      (schurRingEquivSupercharacterTheory G S).restrict H
        ((isSubgroup_iff_isSupernormal S H).mp hH) := by
  apply SupercharacterTheory.ext_superclasses
  rw [schurRingEquivSupercharacterTheory_superclasses, SchurRing.subring_classes,
    SupercharacterTheory.restrict_superclasses,
    schurRingEquivSupercharacterTheory_superclasses]

@[simp]
theorem schurRingEquivSupercharacterTheory_quotient (S : SchurRing G) (N : Subgroup G)
    [N.Normal] (hN : S.IsSubgroup N) :
    schurRingEquivSupercharacterTheory (G ⧸ N) (S.quotient N hN) =
      (schurRingEquivSupercharacterTheory G S).deflate N
        ((isSubgroup_iff_isSupernormal S N).mp hN) := by
  apply SupercharacterTheory.ext_superclasses
  rw [schurRingEquivSupercharacterTheory_superclasses, SchurRing.quotient_classes,
    SupercharacterTheory.deflate_superclasses,
    schurRingEquivSupercharacterTheory_superclasses]

@[simp]
theorem schurRingEquivSupercharacterTheory_map (e : G₁ ≃* G₂) (S : SchurRing G₁) :
    schurRingEquivSupercharacterTheory G₂ (S.map e) =
      (schurRingEquivSupercharacterTheory G₁ S).map e := by
  apply SupercharacterTheory.ext_superclasses
  rw [schurRingEquivSupercharacterTheory_superclasses, SchurRing.map_classes,
    SupercharacterTheory.map_superclasses,
    schurRingEquivSupercharacterTheory_superclasses]

end Compatibility

end SupercharacterBridge

section CyclicPredicatesAndPrimeOrder

/-- A Schur ring `S` over `G` is **automorphic** if `S = SchurRing.automorphic H` for some
subgroup `H ≤ MulAut G`. -/
def SchurRing.IsAutomorphismOrbit {G : Type*} [Group G] [Finite G] (S : SchurRing G) : Prop :=
  ∃ H : Subgroup (MulAut G), S = SchurRing.automorphic H

theorem SchurRing.isAutomorphismOrbit_iff {G : Type*} [Group G] [Finite G] (S : SchurRing G) :
    S.IsAutomorphismOrbit ↔ ∃ H : Subgroup (MulAut G), S = SchurRing.automorphic H :=
  Iff.rfl

@[simp]
theorem SchurRing.isAutomorphismOrbit_automorphic {G : Type*} [Group G] [Finite G]
    (H : Subgroup (MulAut G)) : (SchurRing.automorphic H).IsAutomorphismOrbit :=
  ⟨H, rfl⟩

/-- A Schur ring `S` over `G` is a **nontrivial direct product** if `S = (S₁.prod S₂).map e` for
nontrivial subgroups `H₁, H₂ ≤ G`, an isomorphism `e : H₁ × H₂ ≃* G`, and Schur rings `S₁, S₂`. -/
def SchurRing.IsNontrivialDirectProduct {G : Type*} [Group G] [Finite G] (S : SchurRing G) : Prop :=
  ∃ (H₁ H₂ : Subgroup G) (_ : Nontrivial H₁) (_ : Nontrivial H₂)
    (e : H₁ × H₂ ≃* G) (S₁ : SchurRing H₁) (S₂ : SchurRing H₂),
    S = (S₁.prod S₂).map e

theorem SchurRing.isNontrivialDirectProduct_iff {G : Type*} [Group G] [Finite G]
    (S : SchurRing G) :
    S.IsNontrivialDirectProduct ↔
      ∃ (H₁ H₂ : Subgroup G) (_ : Nontrivial H₁) (_ : Nontrivial H₂)
        (e : H₁ × H₂ ≃* G) (S₁ : SchurRing H₁) (S₂ : SchurRing H₂),
        S = (S₁.prod S₂).map e :=
  Iff.rfl

theorem SchurRing.isAutomorphismOrbit_iff_supercharacter {G : Type*} [CommGroup G] [Finite G]
    (S : SchurRing G) :
    S.IsAutomorphismOrbit ↔ (schurRingEquivSupercharacterTheory G S).IsAutomorphismOrbit := by
  rw [SchurRing.isAutomorphismOrbit_iff, SupercharacterTheory.isAutomorphismOrbit_iff]
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨H, schurRingEquivSupercharacterTheory_automorphic H⟩
  · rintro ⟨H, hH⟩
    refine ⟨H, (schurRingEquivSupercharacterTheory G).injective ?_⟩
    rwa [schurRingEquivSupercharacterTheory_automorphic]

theorem SchurRing.isNontrivialDirectProduct_iff_supercharacter {G : Type*} [CommGroup G] [Finite G]
    (S : SchurRing G) :
    S.IsNontrivialDirectProduct ↔
      (schurRingEquivSupercharacterTheory G S).IsNontrivialDirectProduct := by
  rw [SchurRing.isNontrivialDirectProduct_iff,
    SupercharacterTheory.isNontrivialDirectProduct_iff]
  constructor
  · rintro ⟨H₁, H₂, h₁, h₂, e, S₁, S₂, rfl⟩
    refine ⟨H₁, H₂, h₁, h₂, e, schurRingEquivSupercharacterTheory H₁ S₁,
      schurRingEquivSupercharacterTheory H₂ S₂, ?_⟩
    rw [schurRingEquivSupercharacterTheory_map, schurRingEquivSupercharacterTheory_prod]
  · rintro ⟨H₁, H₂, h₁, h₂, e, 𝒯₁, 𝒯₂, hEq⟩
    refine ⟨H₁, H₂, h₁, h₂, e, (schurRingEquivSupercharacterTheory H₁).symm 𝒯₁,
      (schurRingEquivSupercharacterTheory H₂).symm 𝒯₂,
      (schurRingEquivSupercharacterTheory G).injective ?_⟩
    rw [schurRingEquivSupercharacterTheory_map, schurRingEquivSupercharacterTheory_prod,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hEq]

/-- Over a finite cyclic group `G`, the map `H ↦ SchurRing.automorphic H` is injective: distinct
subgroups of `MulAut G` produce distinct automorphic Schur rings. -/
theorem SchurRing.automorphic_injective_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Function.Injective (SchurRing.automorphic (G := G)) := by
  intro H₁ H₂ hEq
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G)
  have hle : ∀ {A B : Subgroup (MulAut G)},
      SchurRing.automorphic A = SchurRing.automorphic B → A ≤ B := by
    intro A B hAB φ hφA
    have hsame : ∃ C ∈ (SchurRing.automorphic B).classes, g₀ ∈ C ∧ φ g₀ ∈ C := by
      rw [← hAB]
      exact (SchurRing.same_automorphic_class_iff A).mpr ⟨φ, hφA, rfl⟩
    obtain ⟨ψ, hψB, hψg₀⟩ := (SchurRing.same_automorphic_class_iff B).mp hsame
    have hφψ : φ = ψ := by
      ext x
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ x)
      rw [map_zpow, map_zpow, hψg₀]
    rwa [hφψ]
  exact le_antisymm (hle hEq) (hle hEq.symm)

/-- Over a finite cyclic group `G`, the number of automorphic Schur rings equals
`Nat.card (Subgroup (MulAut G))`. -/
theorem natCard_automorphic_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card {S : SchurRing G // S.IsAutomorphismOrbit} = Nat.card (Subgroup (MulAut G)) := by
  have hbij : Function.Bijective
      (fun H : Subgroup (MulAut G) ↦ (⟨SchurRing.automorphic H, ⟨H, rfl⟩⟩ :
        {S : SchurRing G // S.IsAutomorphismOrbit})) :=
    ⟨fun _ _ h ↦ SchurRing.automorphic_injective_of_isCyclic G (Subtype.ext_iff.mp h),
     fun ⟨_, H, rfl⟩ ↦ ⟨H, rfl⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

/-- Over a cyclic group of prime order `p`, every Schur ring is automorphic and
$\Omega(p) = d(p - 1)$. -/
theorem schurRingCount_prime (p : ℕ) (hp : p.Prime) :
    schurRingCount p = (p - 1).divisors.card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hp_card : (Nat.card (Multiplicative (ZMod p))).Prime := by
    rw [hcard]
    exact hp
  have hall : ∀ S : SchurRing (Multiplicative (ZMod p)), S.IsAutomorphismOrbit := by
    intro S
    rw [SchurRing.isAutomorphismOrbit_iff_supercharacter]
    exact SupercharacterTheory.isAutomorphismOrbit_of_prime_card hp_card _
  have hbij : Function.Bijective
      (SchurRing.automorphic (G := Multiplicative (ZMod p))) :=
    ⟨SchurRing.automorphic_injective_of_isCyclic _, fun S ↦
      let ⟨H, hH⟩ := hall S
      ⟨H, hH.symm⟩⟩
  rw [schurRingCount_def p, ← Nat.card_congr (Equiv.ofBijective _ hbij),
    natCard_subgroup_mulAut_prime p hp]

end CyclicPredicatesAndPrimeOrder

end Papers.arxiv_2005_06373
