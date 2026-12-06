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

public import PaperLib.RepresentationTheory.Rep.Supercharacter.CentralSubalgebra
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Schur Rings over Finite Groups

This module formalizes the foundational definitions and basic constructions for Schur rings over
finite groups from Sections 1 and 2 of Keller, Misseldine, and Sullivan,
*Counting Schur Rings over Cyclic Groups of Semi-prime Order* (`arXiv:2005.06373`):

1. **Pointwise inversion and Schur rings**: `invSet` defines $C^* = \{x^{-1} \mid x \in C\}$, and
   `SchurRing G` models a Schur ring $\mathfrak{S}$ over a finite group `G` via its partition
   `classes` ($\mathcal{D}(\mathfrak{S})$) containing $\{1\}$, closed under `invSet`, and whose
   rational subset sums `setSum ℚ C` multiply with nonnegative integer structure constants.
2. **Enumeration and functorial transport**: `schurRingCount n` defines $\Omega(n)$ over
   `Multiplicative (ZMod n)`, and `SchurRing.map` / `SchurRing.mapEquiv` transport Schur rings
   along `e : G₁ ≃* G₂`, yielding `natCard_schurRing_of_isCyclic` for finite cyclic groups.
3. **Subgroups, Schur subrings, and primitivity**: `SchurRing.IsSubgroup`, `SchurRing.subring`
   ($\mathfrak{S}_H$), and `SchurRing.IsPrimitive`.
4. **Canonical Schur rings**: `SchurRing.trivial` ($G^0$), `SchurRing.discrete` ($G^1$),
   `SchurRing.automorphic` ($G^{\mathcal{H}}$), and `SchurRing.conjugateInverse` ($G^\pm$).

## Main declarations

* `invSet`, `invSet_def`, `mem_invSet`, `invSet_invSet`, `invSet_singleton_one`, `invSet_empty`.
* `SchurRing`, `SchurRing.ext_classes`, `SchurRing.nonempty_of_mem_classes`,
  `SchurRing.card_class_pos`, `SchurRing.eq_of_mem_classes_of_mem`, `coeff_setSum_mul_eq`,
  `SchurRing.superclassFactorCount_eq_of_mem`, `SchurRing.mul_setSum_eq_sum`,
  `SchurRing.mul_setSum_mem_span`, `SchurRing.instFiniteSchurRing`.
* `schurRingCount`, `schurRingCount_def`, `schurRingCount_zero`, `SchurRing.map`,
  `SchurRing.mapEquiv`, `SchurRing.map_classes`, `SchurRing.mapEquiv_apply`,
  `SchurRing.mapEquiv_symm_apply`, `SchurRing.map_refl`, `SchurRing.map_trans`,
  `natCard_schurRing_eq_of_mulEquiv`, `natCard_schurRing_of_isCyclic`.
* `SchurRing.IsSubgroup`, `SchurRing.isSubgroup_def`,
  `SchurRing.isSubgroup_iff_forall_inter_nonempty_subset`,
  `SchurRing.subset_or_disjoint_of_isSubgroup`, `SchurRing.isSubgroup_bot`,
  `SchurRing.isSubgroup_top`, `SchurRing.isSubgroup_map_iff`, `SchurRing.subring`,
  `SchurRing.subring_classes`, `SchurRing.subring_classes_eq_preimage`, `SchurRing.IsPrimitive`,
  `SchurRing.isPrimitive_iff`.
* `SchurRing.trivial`, `SchurRing.trivial_classes_of_nontrivial`,
  `SchurRing.trivial_classes_of_subsingleton`, `SchurRing.isPrimitive_trivial`,
  `SchurRing.discrete`, `SchurRing.discrete_classes`, `SchurRing.automorphic`,
  `SchurRing.automorphic_classes`, `SchurRing.same_automorphic_class_iff`,
  `SchurRing.automorphic_bot_eq_discrete`, `SchurRing.conjugateInverse`,
  `SchurRing.conjugateInverse_def`, `SchurRing.conjugateInverse_classes`.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 1: `invSet`, `SchurRing`, `schurRingCount`.
  - Section 2: `SchurRing.IsSubgroup`, `SchurRing.subring`,
    `SchurRing.IsPrimitive`, `SchurRing.automorphic`, `SchurRing.discrete`,
    `SchurRing.conjugateInverse`, `SchurRing.trivial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (setSum setSum_def setSum_singleton
  coeff_setSum superclassFactorCount superclassFactorCount_def)

section InvSet

/-- The pointwise inverse set $C^* = \{x^{-1} \mid x \in C\}$ of a subset `C ⊆ G`. -/
def invSet {G : Type*} [Inv G] (C : Set G) : Set G := Inv.inv '' C

/-- Definitional formula for `invSet`. -/
theorem invSet_def {G : Type*} [Inv G] (C : Set G) : invSet C = Inv.inv '' C := (rfl)

@[simp, grind =]
theorem mem_invSet {G : Type*} [InvolutiveInv G] (C : Set G) (x : G) : x ∈ invSet C ↔ x⁻¹ ∈ C :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ (hyx ▸ inv_inv y) ▸ hy, fun hx ↦ ⟨x⁻¹, hx, inv_inv x⟩⟩

@[simp]
theorem invSet_invSet {G : Type*} [InvolutiveInv G] (C : Set G) : invSet (invSet C) = C := by
  ext x; simp

@[simp]
theorem invSet_singleton_one {G : Type*} [InvOneClass G] : invSet ({1} : Set G) = {1} := by
  simp [invSet_def]

@[simp]
theorem invSet_empty {G : Type*} [Inv G] : invSet (∅ : Set G) = ∅ := Set.image_empty _

end InvSet

section PartitionHelpers

private lemma eq_of_mem_partition_of_mem {α : Type*} {P : Set (Set α)}
    (hP : Setoid.IsPartition P) {A B : Set α} (hA : A ∈ P) (hB : B ∈ P) {x : α}
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B :=
  Setoid.eq_of_mem_eqv_class hP.2 hA hxA hB hxB

private lemma isPartition_image_equiv {α β : Type*} (e : α ≃ β) {P : Set (Set α)}
    (hP : Setoid.IsPartition P) : Setoid.IsPartition ((fun S : Set α ↦ e '' S) '' P) := by
  refine ⟨fun ⟨S, hS, hempty⟩ ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Setoid.nonempty_of_mem_partition hP hS
    exact Set.notMem_empty (e a) (hempty ▸ ⟨a, ha, rfl⟩)
  · obtain ⟨S, ⟨hS, hb⟩, huniq⟩ := hP.2 (e.symm b)
    refine ⟨e '' S, ⟨⟨S, hS, rfl⟩, ⟨e.symm b, hb, e.apply_symm_apply b⟩⟩, ?_⟩
    rintro _ ⟨⟨T, hT, rfl⟩, ⟨a, ha, hab⟩⟩
    rw [huniq T ⟨hT, (show a = e.symm b by rw [← hab, e.symm_apply_apply]) ▸ ha⟩]

private lemma coeff_sum_classes_eq {G : Type*} [Group G] [Finite G]
    (k : Type*) [Semiring k] {P : Set (Set G)} (hP : Setoid.IsPartition P)
    (lam : Set G → k) {K₀ : Set G} (hK₀ : K₀ ∈ P) {z : G} (hz : z ∈ K₀) :
    (∑ K ∈ (Set.toFinite P).toFinset, lam K • setSum k K).coeff z = lam K₀ := by
  classical
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single K₀]
  · rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_setSum, ite_eq_left hz, mul_one]
  · intro K hK hKK₀
    have hzK : z ∉ K := fun hzK ↦
      hKK₀ (eq_of_mem_partition_of_mem hP ((Set.toFinite P).mem_toFinset.mp hK) hK₀ hzK hz)
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_setSum,
      ite_eq_right hzK, mul_zero]
  · exact fun h ↦ absurd ((Set.toFinite P).mem_toFinset.mpr hK₀) h

end PartitionHelpers

section SchurRingDef

/-- A **Schur ring** over a finite group `G`, represented by its partition `classes`
($\mathcal{D}(\mathfrak{S})$) of $\mathfrak{S}$-classes containing $\{1\}$, closed under
`invSet`, and whose rational class sums multiply with nonnegative integer structure constants. -/
@[ext]
structure SchurRing (G : Type*) [Group G] [Finite G] where
  /-- The partition $\mathcal{D}(\mathfrak{S})$ of $\mathfrak{S}$-classes. -/
  classes : Set (Set G)
  /-- `classes` is a partition of `G`. -/
  isPartition_classes : Setoid.IsPartition classes
  /-- The identity singleton `{1}` is a class. -/
  singleton_one_mem_classes : ({1} : Set G) ∈ classes
  /-- `classes` is closed under pointwise inversion `invSet`. -/
  inv_mem_classes : ∀ C ∈ classes, invSet C ∈ classes
  /-- Every product of two class sums is an `ℕ`-linear combination of class sums. -/
  mul_mem_span : ∀ I ∈ classes, ∀ J ∈ classes,
    ∃ lam : Set G → ℕ,
      setSum ℚ I * setSum ℚ J =
        ∑ K ∈ (Set.toFinite classes).toFinset, (lam K : ℚ) • setSum ℚ K

/-- The coefficient of `z : G` in `setSum k I * setSum k J` equals
`superclassFactorCount I J z` cast to `k`. -/
theorem coeff_setSum_mul_eq {G : Type*} [Group G] [Finite G]
    (k : Type*) [Semiring k] (I J : Set G) (z : G) :
    (setSum k I * setSum k J).coeff z =
      (superclassFactorCount I J z : k) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : Fintype J := Fintype.ofFinite J
  rw [setSum_def, setSum_def, superclassFactorCount_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simpa only [Finset.sum_product] using
    (Finset.sum_boole (R := k) (fun p : G × G ↦ p.1 * p.2 = z) (I.toFinset ×ˢ J.toFinset))

private lemma mul_mem_span_of_const {G : Type*} [Group G] [Finite G]
    {P : Set (Set G)} (hP : Setoid.IsPartition P)
    (hconst : ∀ I ∈ P, ∀ J ∈ P, ∀ K ∈ P, ∀ z₁ ∈ K, ∀ z₂ ∈ K,
      superclassFactorCount I J z₁ = superclassFactorCount I J z₂)
    {I J : Set G} (hI : I ∈ P) (hJ : J ∈ P) :
    ∃ lam : Set G → ℕ,
      setSum ℚ I * setSum ℚ J =
        ∑ K ∈ (Set.toFinite P).toFinset, (lam K : ℚ) • setSum ℚ K := by
  classical
  let lam : Set G → ℕ := fun K ↦ if hK : K ∈ P then
    superclassFactorCount I J (Setoid.nonempty_of_mem_partition hP hK).some else 0
  refine ⟨lam, ?_⟩; ext z
  obtain ⟨K₀, ⟨hK₀, hzK₀⟩, _⟩ := hP.2 z
  rw [coeff_setSum_mul_eq, coeff_sum_classes_eq ℚ hP (fun K ↦ (lam K : ℚ)) hK₀ hzK₀]
  simp only [lam, dite_eq_left hK₀]
  rw [hconst I hI J hJ K₀ hK₀ z hzK₀ _ (Setoid.nonempty_of_mem_partition hP hK₀).some_mem]

namespace SchurRing

variable {G : Type*} [Group G] [Finite G]

/-- Extensionality of Schur rings by their partitions of classes. -/
theorem ext_classes {S₁ S₂ : SchurRing G} (h : S₁.classes = S₂.classes) : S₁ = S₂ :=
  SchurRing.ext h

/-- Every class of a Schur ring is nonempty. -/
theorem nonempty_of_mem_classes (S : SchurRing G) {C : Set G} (hC : C ∈ S.classes) : C.Nonempty :=
  Setoid.nonempty_of_mem_partition S.isPartition_classes hC

/-- Every class of a Schur ring has strictly positive cardinality. -/
theorem card_class_pos (S : SchurRing G) {C : Set G} (hC : C ∈ S.classes) : 0 < Nat.card C := by
  have : Nonempty C := (S.nonempty_of_mem_classes hC).to_subtype
  exact Nat.card_pos

/-- Two classes of a Schur ring that share an element are equal. -/
theorem eq_of_mem_classes_of_mem (S : SchurRing G) {C D : Set G}
    (hC : C ∈ S.classes) (hD : D ∈ S.classes) {g : G} (hgC : g ∈ C) (hgD : g ∈ D) : C = D :=
  eq_of_mem_partition_of_mem S.isPartition_classes hC hD hgC hgD

/-- `superclassFactorCount I J z` is constant across elements `z` of each `S`-class. -/
theorem superclassFactorCount_eq_of_mem (S : SchurRing G) {I J K : Set G}
    (hI : I ∈ S.classes) (hJ : J ∈ S.classes) (hK : K ∈ S.classes)
    {z₁ z₂ : G} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K) :
    superclassFactorCount I J z₁ = superclassFactorCount I J z₂ := by
  obtain ⟨lam, hlam⟩ := S.mul_mem_span I hI J hJ
  have eval_z : ∀ z ∈ K, superclassFactorCount I J z = lam K := fun z hz ↦ by
    have hcoeff := congrArg (fun x : MonoidAlgebra ℚ G ↦ x.coeff z) hlam
    rw [coeff_setSum_mul_eq, coeff_sum_classes_eq ℚ S.isPartition_classes
      (fun C ↦ (lam C : ℚ)) hK hz] at hcoeff
    exact Nat.cast_injective hcoeff
  exact (eval_z z₁ hz₁).trans (eval_z z₂ hz₂).symm

/-- Over any semiring `k`, the product of two class sums of `S` is an `ℕ`-linear combination of
class sums of `S`. -/
theorem mul_setSum_eq_sum (S : SchurRing G) (k : Type*) [Semiring k]
    {I J : Set G} (hI : I ∈ S.classes) (hJ : J ∈ S.classes) :
    ∃ lam : Set G → ℕ,
      setSum k I * setSum k J =
        ∑ K ∈ (Set.toFinite S.classes).toFinset, (lam K : k) • setSum k K := by
  obtain ⟨lam, hlam⟩ := S.mul_mem_span I hI J hJ
  refine ⟨lam, ?_⟩; ext z
  obtain ⟨K₀, ⟨hK₀, hzK₀⟩, _⟩ := S.isPartition_classes.2 z
  have hq := congrArg (fun x : MonoidAlgebra ℚ G ↦ x.coeff z) hlam
  rw [coeff_setSum_mul_eq, coeff_sum_classes_eq ℚ S.isPartition_classes
    (fun C ↦ (lam C : ℚ)) hK₀ hzK₀] at hq
  rw [coeff_setSum_mul_eq, coeff_sum_classes_eq k S.isPartition_classes
    (fun C ↦ (lam C : k)) hK₀ hzK₀, (Nat.cast_injective hq : _ = lam K₀)]

/-- The product of two class sums of `S` lies in the `ℚ`-span of the class sums of `S`. -/
theorem mul_setSum_mem_span (S : SchurRing G) {I J : Set G}
    (hI : I ∈ S.classes) (hJ : J ∈ S.classes) :
    setSum ℚ I * setSum ℚ J ∈
      Submodule.span ℚ (setSum ℚ '' S.classes) := by
  obtain ⟨lam, hlam⟩ := S.mul_mem_span I hI J hJ
  rw [hlam]; exact Submodule.sum_mem _ fun K hK ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨K, (Set.toFinite S.classes).mem_toFinset.mp hK, rfl⟩)

/-- There are only finitely many Schur rings over a finite group `G`. -/
instance instFiniteSchurRing : Finite (SchurRing G) :=
  Finite.of_injective SchurRing.classes (fun _ _ h ↦ SchurRing.ext h)

end SchurRing

end SchurRingDef

section SchurRingCount

/-- The number $\Omega(n)$ of Schur rings over `Multiplicative (ZMod n)`
(totalized to `0` at `n = 0`). -/
noncomputable def schurRingCount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else
    let _ : NeZero n := ⟨h⟩
    Nat.card (SchurRing (Multiplicative (ZMod n)))

/-- Definitional formula for `schurRingCount` when `n ≠ 0`. -/
theorem schurRingCount_def (n : ℕ) [NeZero n] :
    schurRingCount n = Nat.card (SchurRing (Multiplicative (ZMod n))) := by
  unfold schurRingCount; rw [dite_eq_right (NeZero.ne n)]

@[simp]
theorem schurRingCount_zero : schurRingCount 0 = 0 := dite_eq_left rfl

end SchurRingCount

section SchurRingMap

private lemma invSet_image_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (C : Set G₁) : invSet (e '' C) = e '' invSet C := by
  ext y
  simp only [mem_invSet, Set.mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩; exact ⟨x⁻¹, by simpa using hx, by rw [map_inv, hxy, inv_inv]⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x⁻¹, hx, map_inv e x⟩

private lemma domCongr_setSum_rat {G₁ G₂ : Type*} [Group G₁] [Finite G₁]
    [Group G₂] [Finite G₂] (e : G₁ ≃* G₂) (C : Set G₁) :
    MonoidAlgebra.domCongr ℚ ℚ e (setSum ℚ C) = setSum ℚ (e '' C) := by
  classical
  ext g₂
  rw [MonoidAlgebra.coeff_domCongr, coeff_setSum, coeff_setSum]
  have hiff : e.symm g₂ ∈ C ↔ g₂ ∈ e '' C :=
    ⟨fun h ↦ ⟨e.symm g₂, h, e.apply_symm_apply g₂⟩,
     fun ⟨x, hx, heq⟩ ↦ heq ▸ (e.symm_apply_apply x).symm ▸ hx⟩
  by_cases hm : e.symm g₂ ∈ C
  · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt hiff.mpr hm)]

namespace SchurRing

variable {G₁ G₂ G₃ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂] [Group G₃] [Finite G₃]

/-- Transport of a Schur ring along a group isomorphism `e : G₁ ≃* G₂`. -/
def map (e : G₁ ≃* G₂) (S : SchurRing G₁) : SchurRing G₂ where
  classes := (fun C : Set G₁ ↦ e '' C) '' S.classes
  isPartition_classes := isPartition_image_equiv e.toEquiv S.isPartition_classes
  singleton_one_mem_classes := ⟨{1}, S.singleton_one_mem_classes, by simp⟩
  inv_mem_classes := by
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨invSet C, S.inv_mem_classes C hC, (invSet_image_mulEquiv e C).symm⟩
  mul_mem_span := by
    classical
    rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
    obtain ⟨lam, hlam⟩ := S.mul_mem_span I hI J hJ
    refine ⟨fun L ↦ lam (e.symm '' L), ?_⟩
    have hmap := congrArg (MonoidAlgebra.domCongr ℚ ℚ e) hlam
    rw [map_mul, domCongr_setSum_rat, domCongr_setSum_rat, map_sum] at hmap
    simp_rw [map_smul, domCongr_setSum_rat] at hmap
    rw [show (Set.toFinite ((fun C : Set G₁ ↦ e '' C) '' S.classes)).toFinset =
        (Set.toFinite S.classes).toFinset.image (fun C : Set G₁ ↦ e '' C) from by ext L; simp,
      Finset.sum_image (fun C₁ _ C₂ _ h ↦ Set.image_injective.mpr e.injective h), hmap]
    refine Finset.sum_congr rfl fun K _ ↦ by
      dsimp only; rw [Set.image_image]; simp [e.symm_apply_apply]

@[simp, grind =]
theorem map_classes (e : G₁ ≃* G₂) (S : SchurRing G₁) :
    (S.map e).classes = (fun C : Set G₁ ↦ e '' C) '' S.classes := (rfl)

theorem mem_map_classes_iff (e : G₁ ≃* G₂) (S : SchurRing G₁) {L : Set G₂} :
    L ∈ (S.map e).classes ↔ ∃ C ∈ S.classes, e '' C = L := Iff.rfl

@[simp]
theorem map_refl (S : SchurRing G₁) : S.map (MulEquiv.refl G₁) = S := by
  apply SchurRing.ext; simp

@[simp]
theorem map_trans (e₁ : G₁ ≃* G₂) (e₂ : G₂ ≃* G₃) (S : SchurRing G₁) :
    S.map (e₁.trans e₂) = (S.map e₁).map e₂ := by
  apply SchurRing.ext; ext L; simp [Set.image_image]

@[simp]
theorem map_symm_map (e : G₁ ≃* G₂) (S : SchurRing G₁) : (S.map e).map e.symm = S := by
  rw [← map_trans, MulEquiv.self_trans_symm, map_refl]

@[simp]
theorem map_map_symm (e : G₁ ≃* G₂) (S : SchurRing G₂) : (S.map e.symm).map e = S := by
  rw [← map_trans, MulEquiv.symm_trans_self, map_refl]

/-- The bijection `SchurRing G₁ ≃ SchurRing G₂` induced by a group isomorphism `e : G₁ ≃* G₂`. -/
def mapEquiv (e : G₁ ≃* G₂) : SchurRing G₁ ≃ SchurRing G₂ where
  toFun := map e
  invFun := map e.symm
  left_inv := map_symm_map e
  right_inv := map_map_symm e

@[simp]
theorem mapEquiv_apply (e : G₁ ≃* G₂) (S : SchurRing G₁) : mapEquiv e S = S.map e := (rfl)

@[simp]
theorem mapEquiv_symm_apply (e : G₁ ≃* G₂) (S : SchurRing G₂) :
    (mapEquiv e).symm S = S.map e.symm := (rfl)

end SchurRing

/-- Isomorphic finite groups have equally many Schur rings. -/
theorem natCard_schurRing_eq_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Finite G₁]
    [Group G₂] [Finite G₂] (e : G₁ ≃* G₂) :
    Nat.card (SchurRing G₁) = Nat.card (SchurRing G₂) :=
  Nat.card_congr (SchurRing.mapEquiv e)

/-- The number of Schur rings over any finite cyclic group `G` equals
`schurRingCount (Nat.card G)`. -/
theorem natCard_schurRing_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (SchurRing G) = schurRingCount (Nat.card G) := by
  have : NeZero (Nat.card G) := inferInstance
  rw [schurRingCount_def]
  exact natCard_schurRing_eq_of_mulEquiv (zmodCyclicMulEquiv ‹IsCyclic G›).symm

end SchurRingMap

section SchurRingSubgroup

namespace SchurRing

section BasicSubgroup

variable {G : Type*} [Group G] [Finite G]

/-- A subgroup `H ≤ G` is an **`S`-subgroup** if `(H : Set G)` is a union of classes of `S`. -/
def IsSubgroup (S : SchurRing G) (H : Subgroup G) : Prop :=
  ∃ T ⊆ S.classes, (H : Set G) = ⋃₀ T

theorem isSubgroup_def (S : SchurRing G) (H : Subgroup G) :
    S.IsSubgroup H ↔ ∃ T ⊆ S.classes, (H : Set G) = ⋃₀ T := Iff.rfl

/-- `H` is an `S`-subgroup if and only if every `S`-class meeting `H` is contained in `H`. -/
theorem isSubgroup_iff_forall_inter_nonempty_subset {S : SchurRing G} {H : Subgroup G} :
    S.IsSubgroup H ↔ ∀ C ∈ S.classes, (C ∩ (H : Set G)).Nonempty → C ⊆ (H : Set G) :=
  ⟨fun ⟨T, hT, hH⟩ C hC ⟨g, hgC, hgH⟩ ↦ by
    obtain ⟨C', hC'T, hgC'⟩ := Set.mem_sUnion.mp (hH ▸ hgH)
    exact S.eq_of_mem_classes_of_mem hC (hT hC'T) hgC hgC' ▸ hH ▸ Set.subset_sUnion_of_mem hC'T,
   fun h ↦ ⟨{C ∈ S.classes | C ⊆ (H : Set G)}, fun _ hC ↦ hC.1, le_antisymm (fun g hg ↦ by
    obtain ⟨C, ⟨hC, hgC⟩, -⟩ := S.isPartition_classes.2 g
    exact ⟨C, ⟨hC, h C hC ⟨g, hgC, hg⟩⟩, hgC⟩) (Set.sUnion_subset fun _ hC ↦ hC.2)⟩⟩

/-- Every class of `S` is either contained in an `S`-subgroup `H` or disjoint from `H`. -/
theorem subset_or_disjoint_of_isSubgroup {S : SchurRing G} {H : Subgroup G}
    (hH : S.IsSubgroup H) {C : Set G} (hC : C ∈ S.classes) :
    C ⊆ (H : Set G) ∨ Disjoint C (H : Set G) :=
  (em (Disjoint C (H : Set G))).symm.imp_left fun hd ↦
    isSubgroup_iff_forall_inter_nonempty_subset.mp hH C hC
      (Set.not_disjoint_iff_nonempty_inter.mp hd)

@[simp]
theorem isSubgroup_bot (S : SchurRing G) : S.IsSubgroup ⊥ :=
  ⟨{{1}}, Set.singleton_subset_iff.mpr S.singleton_one_mem_classes, by simp⟩

@[simp]
theorem isSubgroup_top (S : SchurRing G) : S.IsSubgroup ⊤ :=
  isSubgroup_iff_forall_inter_nonempty_subset.mpr fun _ _ _ g _ ↦ Subgroup.mem_top g

private lemma isPartition_subring_classes (S : SchurRing G) (H : Subgroup G)
    (hH : S.IsSubgroup H) :
    Setoid.IsPartition {K : Set H | ((Subtype.val : H → G) '' K) ∈ S.classes} := by
  refine ⟨fun hempty ↦ S.isPartition_classes.1 (by simpa using hempty), fun h ↦ ?_⟩
  obtain ⟨C, ⟨hC, hhC⟩, huniq⟩ := S.isPartition_classes.2 (h : G)
  have hCH := isSubgroup_iff_forall_inter_nonempty_subset.mp hH C hC ⟨h, hhC, h.2⟩
  have himg : (Subtype.val : H → G) '' (Subtype.val ⁻¹' C) = C :=
    Set.image_preimage_eq_iff.mpr fun g hg ↦ ⟨⟨g, hCH hg⟩, rfl⟩
  refine ⟨Subtype.val ⁻¹' C, ⟨by simpa [Set.mem_ofPred_eq, himg] using hC, hhC⟩,
    fun K ⟨hK, hhK⟩ ↦ ?_⟩
  rw [← huniq _ ⟨hK, ⟨h, hhK, rfl⟩⟩, Set.preimage_image_eq K Subtype.val_injective]

private lemma superclassFactorCount_subtype_image (H : Subgroup G) (I J : Set H) (z : H) :
    superclassFactorCount I J z =
      superclassFactorCount ((Subtype.val : H → G) '' I)
        ((Subtype.val : H → G) '' J) (z : G) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : Fintype J := Fintype.ofFinite J
  have : Fintype ((Subtype.val : H → G) '' I) := Fintype.ofFinite _
  have : Fintype ((Subtype.val : H → G) '' J) := Fintype.ofFinite _
  rw [superclassFactorCount_def, superclassFactorCount_def]
  refine Finset.card_bij (fun p _ ↦ ((p.1 : G), (p.2 : G)))
    (fun ⟨x, y⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset] at hp ⊢
      exact ⟨⟨⟨x, hp.1.1, rfl⟩, ⟨y, hp.1.2, rfl⟩⟩, hp.2 ▸ rfl⟩)
    (fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1)
      (Subtype.ext (Prod.mk.inj h).2))
    (fun ⟨gx, gy⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_image] at hp
      obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ := hp.1
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Set.mem_toFinset.mpr hx, Set.mem_toFinset.mpr hy⟩, Subtype.ext hp.2⟩, rfl⟩)

/-- The **Schur subring** $\mathfrak{S}_H$ induced by restricting `S : SchurRing G` to an
`S`-subgroup `H ≤ G`. -/
def subring (S : SchurRing G) (H : Subgroup G) (hH : S.IsSubgroup H) : SchurRing H where
  classes := {K : Set H | ((Subtype.val : H → G) '' K) ∈ S.classes}
  isPartition_classes := isPartition_subring_classes S H hH
  singleton_one_mem_classes := by
    change (Subtype.val : H → G) '' ({1} : Set H) ∈ S.classes
    rw [Set.image_singleton, OneMemClass.coe_one]; exact S.singleton_one_mem_classes
  inv_mem_classes := by
    intro K hK
    have himg : (Subtype.val : H → G) '' invSet K = invSet ((Subtype.val : H → G) '' K) := by
      ext g; simp only [Set.mem_image, mem_invSet]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x⁻¹, hx, by simp [h]⟩,
        fun ⟨x, hx, hxg⟩ ↦ ⟨x⁻¹, by simpa using hx, by simp [hxg]⟩⟩
    change (Subtype.val : H → G) '' invSet K ∈ S.classes
    rw [himg]; exact S.inv_mem_classes _ hK
  mul_mem_span := by
    intro I hI J hJ
    refine mul_mem_span_of_const (isPartition_subring_classes S H hH)
      (fun I hI J hJ K hK z₁ hz₁ z₂ hz₂ ↦ ?_) hI hJ
    rw [superclassFactorCount_subtype_image, superclassFactorCount_subtype_image]
    exact S.superclassFactorCount_eq_of_mem hI hJ hK ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩

@[simp, grind =]
theorem subring_classes (S : SchurRing G) (H : Subgroup G) (hH : S.IsSubgroup H) :
    (S.subring H hH).classes = {K : Set H | ((Subtype.val : H → G) '' K) ∈ S.classes} := (rfl)

/-- Preimage characterization of the classes of `S.subring H hH`. -/
theorem subring_classes_eq_preimage (S : SchurRing G) (H : Subgroup G) (hH : S.IsSubgroup H) :
    (S.subring H hH).classes =
      (fun C : Set G ↦ (Subtype.val : H → G) ⁻¹' C) '' {C ∈ S.classes | C ⊆ (H : Set G)} := by
  rw [subring_classes]; ext K; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hK ↦ ⟨Subtype.val '' K, ⟨hK, ?_⟩, Set.preimage_image_eq K Subtype.val_injective⟩,
    fun ⟨C, ⟨hC, hCH⟩, hEq⟩ ↦ hEq ▸ by
      rwa [Set.image_preimage_eq_iff.mpr fun g hg ↦ ⟨⟨g, hCH hg⟩, rfl⟩]⟩
  rintro _ ⟨h, _, rfl⟩; exact h.2

/-- A Schur ring `S` over `G` is **primitive** if its only `S`-subgroups are `⊥` and `⊤`. -/
def IsPrimitive (S : SchurRing G) : Prop :=
  ∀ H : Subgroup G, S.IsSubgroup H → H = ⊥ ∨ H = ⊤

theorem isPrimitive_iff (S : SchurRing G) :
    S.IsPrimitive ↔ ∀ H : Subgroup G, S.IsSubgroup H → H = ⊥ ∨ H = ⊤ := Iff.rfl

end BasicSubgroup

@[simp]
theorem isSubgroup_map_iff {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (S : SchurRing G₁) (H : Subgroup G₁) :
    (S.map e).IsSubgroup (H.map (e : G₁ →* G₂)) ↔ S.IsSubgroup H := by
  rw [isSubgroup_iff_forall_inter_nonempty_subset, isSubgroup_iff_forall_inter_nonempty_subset,
    map_classes]
  constructor
  · intro h C hC ⟨x, hxC, hxH⟩ y hyC
    obtain ⟨z, hzH, hze⟩ := h (e '' C) ⟨C, hC, rfl⟩ ⟨e x, ⟨x, hxC, rfl⟩, ⟨x, hxH, rfl⟩⟩
      ⟨y, hyC, rfl⟩
    exact e.injective hze ▸ hzH
  · rintro h _ ⟨C, hC, rfl⟩ ⟨_, ⟨x, hxC, rfl⟩, ⟨z, hzH, hze⟩⟩ _ ⟨y, hyC, rfl⟩
    exact ⟨y, h C hC ⟨x, hxC, e.injective hze ▸ hzH⟩ hyC, rfl⟩

end SchurRing

end SchurRingSubgroup

section CanonicalSchurRings

namespace SchurRing

section GeneralCanonical

variable (G : Type*) [Group G] [Finite G]

private noncomputable abbrev trivialClasses : Set (Set G) :=
  @ite (Set (Set G)) (Nontrivial G) (Classical.propDecidable _) {{1}, ({1} : Set G)ᶜ} {{1}}

private lemma isPartition_pair_compl {α : Type*} {s : Set α}
    (hs : s.Nonempty) (hsc : sᶜ.Nonempty) : Setoid.IsPartition ({s, sᶜ} : Set (Set α)) := by
  refine ⟨fun h ↦ h.elim (fun h' ↦ hs.ne_empty h'.symm) (fun h' ↦ hsc.ne_empty h'.symm),
    fun a ↦ ?_⟩
  by_cases ha : a ∈ s
  · exact ⟨s, ⟨Set.mem_insert _ _, ha⟩, fun t ⟨ht, hat⟩ ↦ by
      rcases ht with rfl | rfl <;> first | rfl | exact absurd ha hat⟩
  · exact ⟨sᶜ, ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), ha⟩, fun t ⟨ht, hat⟩ ↦ by
      rcases ht with rfl | rfl <;> first | exact absurd hat ha | rfl⟩

omit [Finite G] in
private lemma isPartition_trivial_classes : Setoid.IsPartition (trivialClasses G) := by
  by_cases hnt : Nontrivial G
  · rw [trivialClasses, ite_eq_left hnt]
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact isPartition_pair_compl (Set.singleton_nonempty 1) ⟨g, hg⟩
  · rw [trivialClasses, ite_eq_right hnt]
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨fun h ↦ Set.singleton_ne_empty (1 : G) (Set.mem_singleton_iff.mp h).symm, fun g ↦
      ⟨{1}, ⟨Set.mem_singleton _, Set.mem_singleton_iff.mpr (Subsingleton.elim g 1)⟩,
        fun C ⟨hC, _⟩ ↦ Set.mem_singleton_iff.mp hC⟩⟩

private lemma setSum_univ_mul_setSum_univ :
    setSum ℚ (Set.univ : Set G) * setSum ℚ (Set.univ : Set G) =
      (Nat.card G : ℚ) • setSum ℚ (Set.univ : Set G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  ext g
  rw [coeff_setSum_mul_eq, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_setSum,
    ite_eq_left (Set.mem_univ g), mul_one, superclassFactorCount_def,
    Set.toFinset_univ, Nat.card_eq_fintype_card]
  congr 1
  refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ h12 ↦ Prod.ext h12 (mul_left_cancel
      ((Finset.mem_filter.mp hp₁).2.trans (h12 ▸ (Finset.mem_filter.mp hp₂).2).symm)))
    (fun x _ ↦ ⟨(x, x⁻¹ * g), by simp, rfl⟩)

private lemma setSum_compl_singleton_one :
    setSum ℚ ({1} : Set G)ᶜ = setSum ℚ (Set.univ : Set G) - 1 := by
  classical
  ext g
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_setSum,
    coeff_setSum, ite_eq_left (Set.mem_univ g)]
  by_cases hg : g = 1 <;> simp [hg, eq_comm]

/-- The **trivial Schur ring** $G^0$ over `G`, with classes `{1}` and `{1}ᶜ` when `G` is
nontrivial (and `{{1}}` when `G` is a subsingleton). -/
noncomputable def trivial : SchurRing G where
  classes := trivialClasses G
  isPartition_classes := isPartition_trivial_classes G
  singleton_one_mem_classes := by
    by_cases hnt : Nontrivial G
    · rw [trivialClasses, ite_eq_left hnt]; exact Set.mem_insert _ _
    · rw [trivialClasses, ite_eq_right hnt]; exact Set.mem_singleton _
  inv_mem_classes := by
    intro C hC; by_cases hnt : Nontrivial G
    · rw [trivialClasses, ite_eq_left hnt] at hC ⊢
      rcases hC with rfl | hC'
      · rw [invSet_singleton_one]; exact Set.mem_insert _ _
      · rw [Set.mem_singleton_iff.mp hC', show invSet ({1} : Set G)ᶜ = ({1} : Set G)ᶜ from by
          ext x; simp]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rw [trivialClasses, ite_eq_right hnt] at hC ⊢
      rw [Set.mem_singleton_iff.mp hC, invSet_singleton_one]; exact Set.mem_singleton _
  mul_mem_span := by
    classical
    intro I hI J hJ; by_cases hnt : Nontrivial G
    · let K₂ : Set G := ({1} : Set G)ᶜ
      have hne : ({1} : Set G) ≠ K₂ := fun h ↦ (h ▸ Set.mem_singleton (1 : G) : (1 : G) ∈ K₂) rfl
      have hsub : ∀ f : Set G → ℚ,
          ∑ K ∈ (Set.toFinite (trivialClasses G)).toFinset, f K • setSum ℚ K =
            f {1} • setSum ℚ {1} + f K₂ • setSum ℚ K₂ := fun f ↦ by
        rw [show (Set.toFinite (trivialClasses G)).toFinset = {{1}, K₂} from by
          ext C; simp [trivialClasses, ite_eq_left hnt, K₂], Finset.sum_pair hne]
      have h1 : setSum ℚ ({1} : Set G) = 1 := by rw [setSum_singleton, map_one]
      rw [trivialClasses, ite_eq_left hnt] at hI hJ
      rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl
      · exact ⟨fun K ↦ if K = {1} then 1 else 0, by rw [hsub]; simp [hne.symm, h1]⟩
      · exact ⟨fun K ↦ if K = K₂ then 1 else 0, by rw [hsub]; simp [hne, h1, K₂]⟩
      · exact ⟨fun K ↦ if K = K₂ then 1 else 0, by rw [hsub]; simp [hne, h1, K₂]⟩
      · have h2le : 2 ≤ Nat.card G := Finite.one_lt_card
        refine ⟨fun K ↦ if K = {1} then Nat.card G - 1 else if K = K₂ then Nat.card G - 2 else 0,
          ?_⟩
        rw [hsub]
        simp only [ite_true, hne.symm, ite_false, Nat.cast_sub (by omega : 1 ≤ Nat.card G),
          Nat.cast_sub h2le, Nat.cast_one, Nat.cast_ofNat]
        dsimp only [K₂]
        rw [setSum_compl_singleton_one G, h1, sub_mul, mul_sub, one_mul, mul_one,
          setSum_univ_mul_setSum_univ G]; module
    · rw [trivialClasses, ite_eq_right hnt] at hI hJ
      obtain rfl : I = {1} := hI; obtain rfl : J = {1} := hJ
      refine ⟨fun _ ↦ 1, ?_⟩
      rw [show (Set.toFinite (trivialClasses G)).toFinset = {{1}} from by
        ext C; simp [trivialClasses, ite_eq_right hnt], Finset.sum_singleton]; simp

@[simp]
theorem trivial_classes_of_nontrivial [Nontrivial G] :
    (SchurRing.trivial G).classes = {{1}, ({1} : Set G)ᶜ} := by
  change trivialClasses G = _; rw [trivialClasses, ite_eq_left ‹Nontrivial G›]

@[simp]
theorem trivial_classes_of_subsingleton [Subsingleton G] :
    (SchurRing.trivial G).classes = {{1}} := by
  change trivialClasses G = _; rw [trivialClasses, ite_eq_right (not_nontrivial G)]

/-- The trivial Schur ring `SchurRing.trivial G` is primitive. -/
theorem isPrimitive_trivial : (SchurRing.trivial G).IsPrimitive := by
  intro H hH; by_cases hnt : Nontrivial G
  · have hcompl : ({1} : Set G)ᶜ ∈ (SchurRing.trivial G).classes := by
      rw [trivial_classes_of_nontrivial]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases (SchurRing.trivial G).subset_or_disjoint_of_isSubgroup hH hcompl with hsub | hdisj
    · exact Or.inr (eq_top_iff.mpr fun x _ ↦ by
        by_cases hx : x = 1; exacts [hx ▸ H.one_mem, hsub hx])
    · exact Or.inl (eq_bot_iff.mpr fun x hxH ↦ by
        by_contra hx1; exact Set.disjoint_left.mp hdisj hx1 hxH)
  · have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
    exact Or.inr (eq_top_iff.mpr fun x _ ↦ Subsingleton.elim x (1 : G) ▸ H.one_mem)

/-- The **discrete Schur ring** $G^1$ over `G`, whose classes are the singletons `{g}` for
`g : G`. -/
def discrete : SchurRing G where
  classes := Set.range fun g : G ↦ ({g} : Set G)
  isPartition_classes := ⟨fun ⟨g, hg⟩ ↦ Set.singleton_ne_empty g hg, fun g ↦
    ⟨{g}, ⟨⟨g, rfl⟩, Set.mem_singleton g⟩, fun C ⟨⟨x, hx⟩, hgx⟩ ↦ by
      subst hx; rw [Set.mem_singleton_iff.mp hgx]⟩⟩
  singleton_one_mem_classes := ⟨1, rfl⟩
  inv_mem_classes := by
    rintro _ ⟨g, rfl⟩; exact ⟨g⁻¹, Set.ext fun x ↦ by simp [inv_eq_iff_eq_inv]⟩
  mul_mem_span := by
    classical
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine ⟨fun K ↦ if K = {a * b} then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ({a * b} : Set G)]
    · simp [setSum_singleton, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    · intro K _ hK; simp [hK]
    · exact fun h ↦ False.elim (h ((Set.toFinite _).mem_toFinset.mpr ⟨a * b, rfl⟩))

@[simp]
theorem discrete_classes :
    (SchurRing.discrete G).classes = Set.range (fun g : G ↦ ({g} : Set G)) := (rfl)

end GeneralCanonical

section Automorphic

variable {G : Type*} [Group G] [Finite G]

private def autOrbitSetoid (H : Subgroup (MulAut G)) : Setoid G where
  r g g' := ∃ φ ∈ H, φ g = g'
  iseqv :=
    { refl := fun g ↦ ⟨1, H.one_mem, rfl⟩
      symm := fun ⟨φ, hφ, h⟩ ↦ ⟨φ⁻¹, H.inv_mem hφ, by simp [← h]⟩
      trans := fun ⟨φ, hφ, h1⟩ ⟨ψ, hψ, h2⟩ ↦ ⟨ψ * φ, H.mul_mem hψ hφ, by simp [h1, h2]⟩ }

omit [Finite G] in
private lemma mem_autOrbit_of_mem {H : Subgroup (MulAut G)} {C : Set G}
    (hC : C ∈ Set.range fun g : G ↦ {y : G | ∃ φ ∈ H, φ g = y})
    {φ : MulAut G} (hφ : φ ∈ H) {g : G} (hg : g ∈ C) : φ g ∈ C := by
  obtain ⟨x, rfl⟩ := hC; obtain ⟨ψ, hψ, rfl⟩ := hg
  exact ⟨φ * ψ, H.mul_mem hφ hψ, rfl⟩

omit [Finite G] in
private lemma isPartition_autOrbit (H : Subgroup (MulAut G)) :
    Setoid.IsPartition (Set.range fun g : G ↦ {y : G | ∃ φ ∈ H, φ g = y}) :=
  ⟨fun ⟨g, hg⟩ ↦ Set.notMem_empty g (hg ▸ ⟨1, H.one_mem, rfl⟩), fun g ↦
    ⟨{y | ∃ φ ∈ H, φ g = y}, ⟨⟨g, rfl⟩, ⟨1, H.one_mem, rfl⟩⟩, fun C ⟨⟨x, hx⟩, hgx⟩ ↦ by
      subst hx; exact Set.ext fun y ↦
        ⟨fun hxy ↦ (autOrbitSetoid H).trans ((autOrbitSetoid H).symm hgx) hxy,
         fun hgy ↦ (autOrbitSetoid H).trans hgx hgy⟩⟩⟩

/-- The **automorphic Schur ring** $G^{\mathcal{H}}$ associated to a subgroup
`H : Subgroup (MulAut G)`, whose classes are the `H`-orbits `{y | ∃ φ ∈ H, φ g = y}` in `G`. -/
def automorphic (H : Subgroup (MulAut G)) : SchurRing G where
  classes := Set.range fun g : G ↦ {y : G | ∃ φ ∈ H, φ g = y}
  isPartition_classes := isPartition_autOrbit H
  singleton_one_mem_classes := ⟨1, Set.ext fun y ↦
    ⟨fun ⟨φ, _, h⟩ ↦ h.symm.trans (map_one φ), fun h ↦ ⟨1, H.one_mem, h.symm⟩⟩⟩
  inv_mem_classes := by
    rintro _ ⟨g, rfl⟩; refine ⟨g⁻¹, ?_⟩; ext y; simp only [mem_invSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, by rw [← h, ← map_inv, inv_inv]⟩,
      fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, by rw [map_inv, h, inv_inv]⟩⟩
  mul_mem_span := by
    intro I hI J hJ
    refine mul_mem_span_of_const (isPartition_autOrbit H)
      (fun I hI J hJ K hK z₁ hz₁ z₂ hz₂ ↦ ?_) hI hJ
    classical
    have : Fintype I := Fintype.ofFinite I
    have : Fintype J := Fintype.ofFinite J
    obtain ⟨x₀, rfl⟩ := hK
    obtain ⟨φ, hφ, hφeq⟩ := (autOrbitSetoid H).trans ((autOrbitSetoid H).symm hz₁) hz₂
    rw [superclassFactorCount_def, superclassFactorCount_def]
    refine Finset.card_bij (fun p _ ↦ (φ p.1, φ p.2))
      (fun ⟨x, y⟩ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset] at hp ⊢
        exact ⟨⟨mem_autOrbit_of_mem hI hφ hp.1.1, mem_autOrbit_of_mem hJ hφ hp.1.2⟩,
          by rw [← map_mul, hp.2, hφeq]⟩)
      (fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h ↦ Prod.ext (φ.injective (Prod.mk.inj h).1)
        (φ.injective (Prod.mk.inj h).2))
      (fun ⟨x', y'⟩ hp' ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset] at hp'
        refine ⟨(φ⁻¹ x', φ⁻¹ y'), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset]
        exact ⟨⟨mem_autOrbit_of_mem hI (H.inv_mem hφ) hp'.1.1,
          mem_autOrbit_of_mem hJ (H.inv_mem hφ) hp'.1.2⟩,
          φ.injective (by rw [map_mul]; simp [hp'.2, hφeq])⟩)

@[simp]
theorem automorphic_classes (H : Subgroup (MulAut G)) :
    (SchurRing.automorphic H).classes = Set.range (fun g : G ↦ {y : G | ∃ φ ∈ H, φ g = y}) :=
  (rfl)

/-- Two elements `g, g' : G` lie in the same class of `SchurRing.automorphic H` if and only if
some `φ ∈ H` maps `g` to `g'`. -/
theorem same_automorphic_class_iff (H : Subgroup (MulAut G)) {g g' : G} :
    (∃ C ∈ (SchurRing.automorphic H).classes, g ∈ C ∧ g' ∈ C) ↔ ∃ φ ∈ H, φ g = g' :=
  ⟨fun ⟨_, ⟨x, rfl⟩, hg, hg'⟩ ↦ (autOrbitSetoid H).trans ((autOrbitSetoid H).symm hg) hg',
   fun h ↦ ⟨{y | ∃ φ ∈ H, φ g = y}, ⟨g, rfl⟩, (autOrbitSetoid H).refl g, h⟩⟩

/-- The automorphic Schur ring of the trivial subgroup `⊥ ≤ MulAut G` is `SchurRing.discrete G`. -/
theorem automorphic_bot_eq_discrete :
    SchurRing.automorphic (⊥ : Subgroup (MulAut G)) = SchurRing.discrete G := by
  apply SchurRing.ext; ext C; simp only [automorphic_classes, discrete_classes, Set.mem_range]
  refine exists_congr fun g ↦ ?_
  rw [show {y : G | ∃ φ ∈ (⊥ : Subgroup (MulAut G)), φ g = y} = {g} from by
    ext y; simp [Subgroup.mem_bot, eq_comm]]

end Automorphic

section ConjugateInverse

variable (G : Type*) [CommGroup G] [Finite G]

/-- The **conjugate-inverse Schur ring** $G^{\pm}$ over a finite commutative group `G`, defined as
the automorphic Schur ring of the subgroup generated by group inversion `MulEquiv.inv G`. -/
def conjugateInverse : SchurRing G :=
  SchurRing.automorphic (Subgroup.zpowers (MulEquiv.inv G))

/-- Definitional formula for `SchurRing.conjugateInverse`. -/
theorem conjugateInverse_def :
    SchurRing.conjugateInverse G =
      SchurRing.automorphic (Subgroup.zpowers (MulEquiv.inv G)) := (rfl)

@[simp]
theorem conjugateInverse_classes :
    (SchurRing.conjugateInverse G).classes = Set.range (fun g : G ↦ ({g, g⁻¹} : Set G)) := by
  rw [conjugateInverse_def, automorphic_classes]
  ext C; simp only [Set.mem_range]
  refine exists_congr fun g ↦ ?_
  have hset : {y : G | ∃ φ ∈ Subgroup.zpowers (MulEquiv.inv G : MulAut G), φ g = y} =
      ({g, g⁻¹} : Set G) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨φ, hφ, hφy⟩ ↦ ?_,
      fun hy ↦ hy.elim (fun h ↦ ⟨1, Subgroup.one_mem _, h.symm⟩)
        (fun h ↦ ⟨MulEquiv.inv G, Subgroup.mem_zpowers _, h.symm⟩)⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hφ
    have hsq : (MulEquiv.inv G : MulAut G) ^ (2 : ℤ) = 1 := by
      ext x; rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq, MulAut.mul_apply]; simp
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← hφy, ← two_mul, zpow_mul, hsq, one_zpow, MulAut.one_apply]
    · right; rw [← hφy, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]; rfl
  rw [hset]

end ConjugateInverse

end SchurRing

end CanonicalSchurRings

end Papers.arxiv_2005_06373
