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

public import PaperLib.RepresentationTheory.Rep.Supercharacter.Product
public import Papers.arxiv_2005_06373.SchurRing

/-!
# Direct Products, Sections, and Quotients of Schur Rings

This module formalizes direct products, sections, and quotient Schur rings from Section 2 of
Keller, Misseldine, and Sullivan, *Counting Schur Rings over Cyclic Groups of Semi-prime Order*
(`arXiv:2005.06373`):

1. **Direct products** (`SchurRing.prod`): $\mathfrak{S} \times \mathfrak{T}$ over $G_1 \times G_2$,
   including factor subgroup embeddings (`isSubgroup_range_inl_prod`, `isSubgroup_range_inr_prod`),
   restriction back to the factors (`subring_range_inl_prod`, `subring_range_inr_prod`), and
   compatibility with automorphic Schur rings (`automorphic_subgroupAutProd`).
2. **Sections and quotients** (`SchurSection`, `SchurRing.quotient`): sections $U = [K, H]$ with
   $1 \le K \le H \le G$ and $K \trianglelefteq G$, proper and trivial sections, and quotient Schur
   rings $\pi(\mathfrak{S})$ modulo an $\mathfrak{S}$-subgroup $N \trianglelefteq G$.

## Main declarations

* `mul_mem_span_of_const`, `invSet_preimage_monoidHom`, `invSet_image_monoidHom`,
  `superclassFactorCount_union_partition`, `superclassFactorCount_preimage_mk'`.
* `SchurRing.prod`, `SchurRing.prod_classes`, `SchurRing.mem_prod_classes_iff`,
  `SchurRing.isSubgroup_range_inl_prod`, `SchurRing.isSubgroup_range_inr_prod`,
  `SchurRing.subring_range_inl_prod`, `SchurRing.subring_range_inr_prod`,
  `SchurRing.map_prodCongr_prod`, `SchurRing.automorphic_subgroupAutProd`.
* `SchurSection`, `SchurSection.IsProper`, `SchurSection.isProper_iff`, `SchurSection.IsTrivial`,
  `SchurSection.isTrivial_iff`, `SchurSection.trivial`, `SchurSection.isTrivial_trivial`.
* `SchurRing.quotient`, `SchurRing.quotient_classes`, `SchurRing.mem_quotient_classes_iff`,
  `SchurRing.exists_sUnion_preimage_image_mk'_of_isSubgroup`.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 2: direct product, section, proper/trivial section, and
    quotient Schur rings.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (setSum coeff_setSum superclassFactorCount
  superclassFactorCount_def mulAutProdHom mulAutProdHom_apply subgroupAutProd
  mem_subgroupAutProd_iff)

section PartitionAndInversionHelpers

private lemma eq_of_partition_mem {α : Type*} {P : Set (Set α)} (hP : Setoid.IsPartition P)
    {A B : Set α} (hA : A ∈ P) (hB : B ∈ P) {x : α} (hxA : x ∈ A) (hxB : x ∈ B) : A = B :=
  Setoid.eq_of_mem_eqv_class hP.2 hA hxA hB hxB

private lemma coeff_sum_partition {G : Type*} [Group G] [Finite G] {P : Set (Set G)}
    (hP : Setoid.IsPartition P) (lam : Set G → ℚ) {K₀ : Set G} (hK₀ : K₀ ∈ P) {z : G}
    (hz : z ∈ K₀) :
    (∑ K ∈ (Set.toFinite P).toFinset, lam K • setSum ℚ K).coeff z = lam K₀ := by
  classical
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single K₀]
  · rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_setSum, ite_eq_left hz, mul_one]
  · intro K hK hKK₀
    have hzK : z ∉ K := fun hzK ↦
      hKK₀ (eq_of_partition_mem hP ((Set.toFinite P).mem_toFinset.mp hK) hK₀ hzK hz)
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_setSum,
      ite_eq_right hzK, mul_zero]
  · exact fun h ↦ absurd ((Set.toFinite P).mem_toFinset.mpr hK₀) h

/-- If `superclassFactorCount I J` is constant across elements of each part `K ∈ P` of a
partition `P` of `G`, then `setSum ℚ I * setSum ℚ J` is an `ℕ`-linear combination of part sums. -/
theorem mul_mem_span_of_const {G : Type*} [Group G] [Finite G] {P : Set (Set G)}
    (hP : Setoid.IsPartition P)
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
  rw [coeff_setSum_mul_eq, coeff_sum_partition hP (fun K ↦ (lam K : ℚ)) hK₀ hzK₀]
  simp only [lam, dite_eq_left hK₀]
  rw [hconst I hI J hJ K₀ hK₀ z hzK₀ _ (Setoid.nonempty_of_mem_partition hP hK₀).some_mem]

@[simp]
theorem invSet_preimage_monoidHom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (L : Set G₂) : invSet (f ⁻¹' L) = f ⁻¹' invSet L := by
  ext x; simp [mem_invSet]

@[simp]
theorem invSet_image_monoidHom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (C : Set G₁) : invSet (f '' C) = f '' invSet C := by
  ext y; simp only [mem_invSet, Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x⁻¹, by simpa using hx, by rw [map_inv, h, inv_inv]⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x⁻¹, hx, by rw [← h, map_inv]⟩⟩

end PartitionAndInversionHelpers

section DirectProduct

namespace SchurRing

variable {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
  [Group H₁] [Finite H₁] [Group H₂] [Finite H₂]

private lemma isPartition_prod_classes (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) :
    Setoid.IsPartition
      ((fun p : Set G₁ × Set G₂ ↦ p.1 ×ˢ p.2) '' (S₁.classes ×ˢ S₂.classes)) := by
  refine ⟨?_, fun ⟨a₁, a₂⟩ ↦ ?_⟩
  · rintro ⟨⟨K₁, K₂⟩, ⟨hK₁, hK₂⟩, hempty⟩
    obtain ⟨x₁, hx₁⟩ := S₁.nonempty_of_mem_classes hK₁
    obtain ⟨x₂, hx₂⟩ := S₂.nonempty_of_mem_classes hK₂
    exact Set.notMem_empty (x₁, x₂) (hempty ▸ ⟨hx₁, hx₂⟩)
  · obtain ⟨K₁, ⟨hK₁, ha₁⟩, huniq₁⟩ := S₁.isPartition_classes.2 a₁
    obtain ⟨K₂, ⟨hK₂, ha₂⟩, huniq₂⟩ := S₂.isPartition_classes.2 a₂
    refine ⟨K₁ ×ˢ K₂, ⟨⟨(K₁, K₂), ⟨hK₁, hK₂⟩, rfl⟩, ⟨ha₁, ha₂⟩⟩, ?_⟩
    rintro _ ⟨⟨⟨L₁, L₂⟩, ⟨hL₁, hL₂⟩, rfl⟩, ⟨haL₁, haL₂⟩⟩
    rw [huniq₁ L₁ ⟨hL₁, haL₁⟩, huniq₂ L₂ ⟨hL₂, haL₂⟩]

private lemma superclassFactorCount_prod (I₁ J₁ : Set G₁) (I₂ J₂ : Set G₂) (z : G₁ × G₂) :
    superclassFactorCount (I₁ ×ˢ I₂) (J₁ ×ˢ J₂) z =
      superclassFactorCount I₁ J₁ z.1 * superclassFactorCount I₂ J₂ z.2 := by
  classical
  have : Fintype I₁ := Fintype.ofFinite I₁
  have : Fintype J₁ := Fintype.ofFinite J₁
  have : Fintype I₂ := Fintype.ofFinite I₂
  have : Fintype J₂ := Fintype.ofFinite J₂
  have : Fintype (I₁ ×ˢ I₂) := Fintype.ofFinite _
  have : Fintype (J₁ ×ˢ J₂) := Fintype.ofFinite _
  rw [superclassFactorCount_def, superclassFactorCount_def,
    superclassFactorCount_def, ← Finset.card_product]
  refine Finset.card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_prod,
      Prod.mul_def, Prod.ext_iff] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2.1⟩, ⟨⟨hp.1.1.2, hp.1.2.2⟩, hp.2.2⟩⟩
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ _ ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ _ h
    simp only [Prod.ext_iff] at h
    exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2)
  · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Set.mem_toFinset] at hp
    refine ⟨((x₁, x₂), (y₁, y₂)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Set.mem_toFinset.mpr ⟨hp.1.1.1, hp.2.1.1⟩, Set.mem_toFinset.mpr ⟨hp.1.1.2, hp.2.1.2⟩⟩,
      Prod.ext hp.1.2 hp.2.2⟩, rfl⟩

/-- The **direct product** $\mathfrak{S}_1 \times \mathfrak{S}_2$ of two Schur rings
`S₁ : SchurRing G₁` and `S₂ : SchurRing G₂`, whose classes are `C₁ ×ˢ C₂` for `C₁ ∈ S₁.classes`
and `C₂ ∈ S₂.classes`. -/
def prod (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) : SchurRing (G₁ × G₂) where
  classes := (fun p : Set G₁ × Set G₂ ↦ p.1 ×ˢ p.2) '' (S₁.classes ×ˢ S₂.classes)
  isPartition_classes := isPartition_prod_classes S₁ S₂
  singleton_one_mem_classes := ⟨({1}, {1}), ⟨S₁.singleton_one_mem_classes,
    S₂.singleton_one_mem_classes⟩, by ext ⟨x, y⟩; simp [Prod.ext_iff]⟩
  inv_mem_classes := by
    rintro _ ⟨⟨C₁, C₂⟩, ⟨hC₁, hC₂⟩, rfl⟩
    refine ⟨(invSet C₁, invSet C₂), ⟨S₁.inv_mem_classes C₁ hC₁, S₂.inv_mem_classes C₂ hC₂⟩, ?_⟩
    ext ⟨x, y⟩; simp
  mul_mem_span := by
    rintro I ⟨⟨I₁, I₂⟩, ⟨hI₁, hI₂⟩, rfl⟩ J ⟨⟨J₁, J₂⟩, ⟨hJ₁, hJ₂⟩, rfl⟩
    refine mul_mem_span_of_const (isPartition_prod_classes S₁ S₂) ?_
      ⟨(I₁, I₂), ⟨hI₁, hI₂⟩, rfl⟩ ⟨(J₁, J₂), ⟨hJ₁, hJ₂⟩, rfl⟩
    rintro _ ⟨⟨A₁, A₂⟩, ⟨hA₁, hA₂⟩, rfl⟩ _ ⟨⟨B₁, B₂⟩, ⟨hB₁, hB₂⟩, rfl⟩
      _ ⟨⟨C₁, C₂⟩, ⟨hC₁, hC₂⟩, rfl⟩ ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    rw [superclassFactorCount_prod, superclassFactorCount_prod,
      S₁.superclassFactorCount_eq_of_mem hA₁ hB₁ hC₁ hx₁ hy₁,
      S₂.superclassFactorCount_eq_of_mem hA₂ hB₂ hC₂ hx₂ hy₂]

@[simp, grind =]
theorem prod_classes (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) :
    (S₁.prod S₂).classes = (fun p : Set G₁ × Set G₂ ↦ p.1 ×ˢ p.2) '' (S₁.classes ×ˢ S₂.classes) :=
  (rfl)

/-- Membership characterization for the classes of `S₁.prod S₂`. -/
theorem mem_prod_classes_iff (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) {C : Set (G₁ × G₂)} :
    C ∈ (S₁.prod S₂).classes ↔ ∃ C₁ ∈ S₁.classes, ∃ C₂ ∈ S₂.classes, C = C₁ ×ˢ C₂ := by
  rw [prod_classes]
  exact ⟨fun ⟨⟨C₁, C₂⟩, ⟨h₁, h₂⟩, h⟩ ↦ ⟨C₁, h₁, C₂, h₂, h.symm⟩,
    fun ⟨C₁, h₁, C₂, h₂, h⟩ ↦ ⟨(C₁, C₂), ⟨h₁, h₂⟩, h.symm⟩⟩

/-- The embedded left factor `MonoidHom.range (MonoidHom.inl G₁ G₂)` is an
`(S₁.prod S₂)`-subgroup. -/
@[simp]
theorem isSubgroup_range_inl_prod (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) :
    (S₁.prod S₂).IsSubgroup (MonoidHom.range (MonoidHom.inl G₁ G₂)) := by
  rw [isSubgroup_iff_forall_inter_nonempty_subset]
  rintro _ hC ⟨⟨x, y⟩, hxC, ⟨x', hx'⟩⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := (mem_prod_classes_iff S₁ S₂).mp hC
  have hy1 : y = 1 := (Prod.ext_iff.mp hx').2.symm
  have hC₂1 : C₂ = {1} := S₂.eq_of_mem_classes_of_mem hC₂ S₂.singleton_one_mem_classes hxC.2 hy1
  rintro ⟨a, b⟩ ⟨_, hbC₂⟩
  exact ⟨a, Prod.ext rfl (Set.mem_singleton_iff.mp (hC₂1 ▸ hbC₂)).symm⟩

/-- The embedded right factor `MonoidHom.range (MonoidHom.inr G₁ G₂)` is an
`(S₁.prod S₂)`-subgroup. -/
@[simp]
theorem isSubgroup_range_inr_prod (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) :
    (S₁.prod S₂).IsSubgroup (MonoidHom.range (MonoidHom.inr G₁ G₂)) := by
  rw [isSubgroup_iff_forall_inter_nonempty_subset]
  rintro _ hC ⟨⟨x, y⟩, hxC, ⟨y', hy'⟩⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := (mem_prod_classes_iff S₁ S₂).mp hC
  have hx1 : x = 1 := (Prod.ext_iff.mp hy').1.symm
  have hC₁1 : C₁ = {1} := S₁.eq_of_mem_classes_of_mem hC₁ S₁.singleton_one_mem_classes hxC.1 hx1
  rintro ⟨a, b⟩ ⟨haC₁, _⟩
  exact ⟨b, Prod.ext (Set.mem_singleton_iff.mp (hC₁1 ▸ haC₁)).symm rfl⟩

/-- Restricting `S₁.prod S₂` to the left factor `MonoidHom.range (MonoidHom.inl G₁ G₂)` recovers
`S₁` up to `G₁ ≃* MonoidHom.range (MonoidHom.inl G₁ G₂)`. -/
@[simp]
theorem subring_range_inl_prod (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) :
    (S₁.prod S₂).subring (MonoidHom.range (MonoidHom.inl G₁ G₂))
        (isSubgroup_range_inl_prod S₁ S₂) =
      S₁.map (MulEquiv.ofBijective (MonoidHom.inl G₁ G₂).rangeRestrict
        ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).1,
          fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩) := by
  apply ext_classes; ext K; constructor
  · intro hK
    obtain ⟨m, hmK⟩ := ((S₁.prod S₂).subring _
      (isSubgroup_range_inl_prod S₁ S₂)).nonempty_of_mem_classes hK
    rw [subring_classes, Set.mem_ofPred_eq, mem_prod_classes_iff] at hK
    obtain ⟨C₁, hC₁, C₂, hC₂, hEq⟩ := hK
    obtain ⟨g, hg⟩ := m.2
    have hmem : (g, (1 : G₂)) ∈ C₁ ×ˢ C₂ := hEq ▸ ⟨m, hmK, hg.symm⟩
    have hC₂1 : C₂ = {1} := S₂.eq_of_mem_classes_of_mem hC₂ S₂.singleton_one_mem_classes hmem.2 rfl
    rw [map_classes]; refine ⟨C₁, hC₁, Set.ext fun ⟨z, hz⟩ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hz
    constructor
    · rintro ⟨x, hx, heq⟩
      have hxa : x = a := (Prod.ext_iff.mp (congrArg Subtype.val heq)).1
      have hin : ((a, (1 : G₂)) : G₁ × G₂) ∈ Subtype.val '' K := by
        rw [hEq, hC₂1]; exact ⟨hxa ▸ hx, rfl⟩
      obtain ⟨y, hyK, hy⟩ := hin
      exact (Subtype.ext hy : y = ⟨(a, (1 : G₂)), ⟨a, rfl⟩⟩) ▸ hyK
    · intro haK
      have hmemP : ((a, (1 : G₂)) : G₁ × G₂) ∈ C₁ ×ˢ C₂ :=
        hEq ▸ ⟨⟨(a, 1), ⟨a, rfl⟩⟩, haK, rfl⟩
      exact ⟨a, hmemP.1, rfl⟩
  · intro hK; rw [map_classes] at hK; obtain ⟨C₁, hC₁, rfl⟩ := hK
    rw [subring_classes, Set.mem_ofPred_eq, mem_prod_classes_iff]
    refine ⟨C₁, hC₁, {1}, S₂.singleton_one_mem_classes, ?_⟩
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨_, _, ⟨x, hx, rfl⟩, h⟩ ↦ by
        change (x, (1 : G₂)) = (a, b) at h
        have hxa : x = a := (Prod.ext_iff.mp h).1
        have h1b : (1 : G₂) = b := (Prod.ext_iff.mp h).2
        exact ⟨hxa ▸ hx, h1b.symm⟩,
      fun ⟨ha, hb⟩ ↦ ⟨(a, 1), ⟨a, rfl⟩, ⟨a, ha, rfl⟩, Prod.ext rfl hb.symm⟩⟩

/-- Restricting `S₁.prod S₂` to the right factor `MonoidHom.range (MonoidHom.inr G₁ G₂)` recovers
`S₂` up to `G₂ ≃* MonoidHom.range (MonoidHom.inr G₁ G₂)`. -/
@[simp]
theorem subring_range_inr_prod (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) :
    (S₁.prod S₂).subring (MonoidHom.range (MonoidHom.inr G₁ G₂))
        (isSubgroup_range_inr_prod S₁ S₂) =
      S₂.map (MulEquiv.ofBijective (MonoidHom.inr G₁ G₂).rangeRestrict
        ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).2,
          fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩) := by
  apply ext_classes; ext K; constructor
  · intro hK
    obtain ⟨m, hmK⟩ := ((S₁.prod S₂).subring _
      (isSubgroup_range_inr_prod S₁ S₂)).nonempty_of_mem_classes hK
    rw [subring_classes, Set.mem_ofPred_eq, mem_prod_classes_iff] at hK
    obtain ⟨C₁, hC₁, C₂, hC₂, hEq⟩ := hK
    obtain ⟨g, hg⟩ := m.2
    have hmem : ((1 : G₁), g) ∈ C₁ ×ˢ C₂ := hEq ▸ ⟨m, hmK, hg.symm⟩
    have hC₁1 : C₁ = {1} := S₁.eq_of_mem_classes_of_mem hC₁ S₁.singleton_one_mem_classes hmem.1 rfl
    rw [map_classes]; refine ⟨C₂, hC₂, Set.ext fun ⟨z, hz⟩ ↦ ?_⟩
    obtain ⟨b, rfl⟩ := hz
    constructor
    · rintro ⟨y, hy, heq⟩
      have hyb : y = b := (Prod.ext_iff.mp (congrArg Subtype.val heq)).2
      have hin : (((1 : G₁), b) : G₁ × G₂) ∈ Subtype.val '' K := by
        rw [hEq, hC₁1]; exact ⟨rfl, hyb ▸ hy⟩
      obtain ⟨x, hxK, hx⟩ := hin
      exact (Subtype.ext hx : x = ⟨((1 : G₁), b), ⟨b, rfl⟩⟩) ▸ hxK
    · intro hbK
      have hmemP : (((1 : G₁), b) : G₁ × G₂) ∈ C₁ ×ˢ C₂ :=
        hEq ▸ ⟨⟨(1, b), ⟨b, rfl⟩⟩, hbK, rfl⟩
      exact ⟨b, hmemP.2, rfl⟩
  · intro hK; rw [map_classes] at hK; obtain ⟨C₂, hC₂, rfl⟩ := hK
    rw [subring_classes, Set.mem_ofPred_eq, mem_prod_classes_iff]
    refine ⟨{1}, S₁.singleton_one_mem_classes, C₂, hC₂, ?_⟩
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨_, _, ⟨y, hy, rfl⟩, h⟩ ↦ by
        change ((1 : G₁), y) = (a, b) at h
        have h1a : (1 : G₁) = a := (Prod.ext_iff.mp h).1
        have hyb : y = b := (Prod.ext_iff.mp h).2
        exact ⟨h1a.symm, hyb ▸ hy⟩,
      fun ⟨ha, hb⟩ ↦ ⟨(1, b), ⟨b, rfl⟩, ⟨b, hb, rfl⟩, Prod.ext ha.symm rfl⟩⟩

/-- Transporting `S₁.prod S₂` along `MulEquiv.prodCongr e₁ e₂` agrees with
`(S₁.map e₁).prod (S₂.map e₂)`. -/
@[simp]
theorem map_prodCongr_prod (e₁ : G₁ ≃* H₁) (e₂ : G₂ ≃* H₂) (S₁ : SchurRing G₁) (S₂ : SchurRing G₂) :
    (S₁.prod S₂).map (MulEquiv.prodCongr e₁ e₂) = (S₁.map e₁).prod (S₂.map e₂) := by
  apply ext_classes; ext L
  rw [map_classes, Set.mem_image, mem_prod_classes_iff]
  simp_rw [mem_prod_classes_iff, map_classes, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, rfl⟩
    refine ⟨e₁ '' C₁, ⟨C₁, hC₁, rfl⟩, e₂ '' C₂, ⟨C₂, hC₂, rfl⟩, ?_⟩
    ext ⟨y₁, y₂⟩; simp only [Set.mem_image, Set.mem_prod, Prod.exists, Prod.ext_iff]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h₁, h₂⟩ ↦ ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩,
      fun ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h₁, h₂⟩⟩
  · rintro ⟨_, ⟨C₁, hC₁, rfl⟩, _, ⟨C₂, hC₂, rfl⟩, rfl⟩
    refine ⟨C₁ ×ˢ C₂, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, ?_⟩
    ext ⟨y₁, y₂⟩; simp only [Set.mem_image, Set.mem_prod, Prod.exists, Prod.ext_iff]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h₁, h₂⟩ ↦ ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩,
      fun ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h₁, h₂⟩⟩

/-- Automorphic Schur rings commute with direct products:
`SchurRing.automorphic (subgroupAutProd H₁ H₂) = (automorphic H₁).prod (automorphic H₂)`. -/
@[simp]
theorem automorphic_subgroupAutProd (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂)) :
    SchurRing.automorphic (subgroupAutProd H₁ H₂) =
      (SchurRing.automorphic H₁).prod (SchurRing.automorphic H₂) := by
  have horb : ∀ (g₁ : G₁) (g₂ : G₂),
      {y : G₁ × G₂ | ∃ φ ∈ subgroupAutProd H₁ H₂, φ (g₁, g₂) = y} =
        {y₁ | ∃ φ₁ ∈ H₁, φ₁ g₁ = y₁} ×ˢ {y₂ | ∃ φ₂ ∈ H₂, φ₂ g₂ = y₂} := fun g₁ g₂ ↦ by
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, mem_subgroupAutProd_iff]
    exact ⟨fun ⟨φ, ⟨φ₁, hφ₁, φ₂, hφ₂, hφ⟩, h⟩ ↦ by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        rw [← hφ, mulAutProdHom_apply] at h1 h2
        exact ⟨⟨φ₁, hφ₁, h1⟩, ⟨φ₂, hφ₂, h2⟩⟩,
      fun ⟨⟨φ₁, hφ₁, h₁⟩, ⟨φ₂, hφ₂, h₂⟩⟩ ↦
        ⟨mulAutProdHom (φ₁, φ₂), ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩,
          by rw [mulAutProdHom_apply, h₁, h₂]⟩⟩
  apply ext_classes; ext C
  rw [automorphic_classes, mem_prod_classes_iff]
  simp only [Set.mem_range, automorphic_classes]
  exact ⟨fun ⟨⟨g₁, g₂⟩, h⟩ ↦ ⟨_, ⟨g₁, rfl⟩, _, ⟨g₂, rfl⟩, h.symm.trans (horb g₁ g₂)⟩,
    fun ⟨_, ⟨g₁, rfl⟩, _, ⟨g₂, rfl⟩, h⟩ ↦ ⟨(g₁, g₂), (horb g₁ g₂).trans h.symm⟩⟩

end SchurRing

end DirectProduct

section SectionsAndQuotient

/-- A **section** $U = [K, H]$ of a group `G`, consisting of subgroups `lower ≤ upper` with
`lower` normal in `G`. -/
@[ext]
structure SchurSection (G : Type*) [Group G] where
  /-- The lower normal subgroup `K ◁ G`. -/
  lower : Subgroup G
  /-- The upper subgroup `H ≤ G`. -/
  upper : Subgroup G
  /-- Inclusion `K ≤ H`. -/
  le : lower ≤ upper
  /-- Normality of `K` in `G`. -/
  normal_lower : lower.Normal

namespace SchurSection

variable {G : Type*} [Group G]

/-- A section `U = [K, H]` is **proper** if `⊥ < K` (`K ≠ ⊥`) and `H < ⊤` (`H ≠ ⊤`). -/
def IsProper (U : SchurSection G) : Prop :=
  U.lower ≠ ⊥ ∧ U.upper ≠ ⊤

theorem isProper_iff (U : SchurSection G) : U.IsProper ↔ U.lower ≠ ⊥ ∧ U.upper ≠ ⊤ := Iff.rfl

/-- A section `U = [K, H]` is **trivial** if `K = H`. -/
def IsTrivial (U : SchurSection G) : Prop :=
  U.lower = U.upper

theorem isTrivial_iff (U : SchurSection G) : U.IsTrivial ↔ U.lower = U.upper := Iff.rfl

/-- The trivial section `[H, H]` associated to a normal subgroup `H ◁ G`. -/
def trivial (H : Subgroup G) [H.Normal] : SchurSection G where
  lower := H
  upper := H
  le := le_rfl
  normal_lower := inferInstance

@[simp]
theorem isTrivial_trivial (H : Subgroup G) [H.Normal] : (SchurSection.trivial H).IsTrivial :=
  (isTrivial_iff _).mpr rfl

end SchurSection

section Quotient

variable {G : Type*} [Group G] [Finite G]

private lemma setSum_subgroup_eq_sum {S : SchurRing G} {N : Subgroup G} (hN : S.IsSubgroup N) :
    setSum ℚ (N : Set G) =
      ∑ D ∈ (Set.toFinite {D ∈ S.classes | D ⊆ (N : Set G)}).toFinset, setSum ℚ D := by
  classical
  let T := {D ∈ S.classes | D ⊆ (N : Set G)}
  have hU : (N : Set G) = ⋃₀ T := by
    refine le_antisymm (fun g hg ↦ ?_) (Set.sUnion_subset fun _ hD ↦ hD.2)
    obtain ⟨D, ⟨hD, hgD⟩, -⟩ := S.isPartition_classes.2 g
    exact ⟨D, ⟨hD, SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hN D hD ⟨g, hgD, hg⟩⟩,
      hgD⟩
  ext g
  rw [coeff_setSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hg : g ∈ (N : Set G)
  · obtain ⟨D₀, hD₀T, hgD₀⟩ := Set.mem_sUnion.mp (hU ▸ hg)
    rw [ite_eq_left hg, Finset.sum_eq_single D₀]
    · rw [coeff_setSum, ite_eq_left hgD₀]
    · intro D hD hDD₀
      have hDT := (Set.toFinite T).mem_toFinset.mp hD
      have hgD : g ∉ D := fun hm ↦
        hDD₀ (S.eq_of_mem_classes_of_mem hDT.1 hD₀T.1 hm hgD₀)
      rw [coeff_setSum, ite_eq_right hgD]
    · exact fun h ↦ absurd ((Set.toFinite T).mem_toFinset.mpr hD₀T) h
  · rw [ite_eq_right hg]
    exact (Finset.sum_eq_zero fun D hD ↦ by
      have hDT := (Set.toFinite T).mem_toFinset.mp hD
      rw [coeff_setSum, ite_eq_right fun hm ↦ hg (hDT.2 hm)]).symm

/-- **Coset-union lemma for `S`-subgroups**: if `N ◁ G` is an `S`-subgroup, then for every class
`C ∈ S.classes`, `(QuotientGroup.mk' N) ⁻¹' ((QuotientGroup.mk' N) '' C)` is a union of classes of
`S`. -/
theorem SchurRing.exists_sUnion_preimage_image_mk'_of_isSubgroup (S : SchurRing G) (N : Subgroup G)
    [N.Normal] (hN : S.IsSubgroup N) {C : Set G} (hC : C ∈ S.classes) :
    ∃ T ⊆ S.classes,
      (QuotientGroup.mk' N) ⁻¹' ((QuotientGroup.mk' N) '' C) = ⋃₀ T := by
  let U : Set G := (QuotientGroup.mk' N) ⁻¹' ((QuotientGroup.mk' N) '' C)
  let S_N := {D ∈ S.classes | D ⊆ (N : Set G)}
  have hmem_U : ∀ g : G, g ∈ U ↔
      (setSum ℚ C * setSum ℚ (N : Set G)).coeff g ≠ 0 := fun g ↦ by
    rw [coeff_setSum_mul_eq, ne_eq, Nat.cast_eq_zero]
    classical
    have : Fintype C := Fintype.ofFinite C
    have : Fintype (N : Set G) := Fintype.ofFinite _
    rw [superclassFactorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [U, Set.mem_preimage, Set.mem_image, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Finset.mem_product, Set.mem_toFinset, Prod.forall, not_forall, not_not]
    exact ⟨fun ⟨x, hxC, hxg⟩ ↦ ⟨x, x⁻¹ * g, ⟨hxC, hxg⟩, mul_inv_cancel_left x g⟩,
      fun ⟨x, n, ⟨hxC, hn⟩, hxn⟩ ↦ ⟨x, hxC, by simpa [← hxn] using hn⟩⟩
  have hconst_prod : ∀ A ∈ S.classes, ∀ x ∈ A, ∀ y ∈ A,
      (setSum ℚ C * setSum ℚ (N : Set G)).coeff x =
        (setSum ℚ C * setSum ℚ (N : Set G)).coeff y := fun A hA x hx y hy ↦ by
    rw [setSum_subgroup_eq_sum hN, Finset.mul_sum, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hDA := ((Set.toFinite S_N).mem_toFinset.mp hD).1
    rw [coeff_setSum_mul_eq, coeff_setSum_mul_eq,
      S.superclassFactorCount_eq_of_mem hC hDA hA hx hy]
  refine ⟨{A ∈ S.classes | A ⊆ U}, fun _ hA ↦ hA.1,
    le_antisymm (fun g hg ↦ ?_) (Set.sUnion_subset fun _ hA ↦ hA.2)⟩
  obtain ⟨A, ⟨hA, hgA⟩, -⟩ := S.isPartition_classes.2 g
  refine ⟨A, ⟨hA, fun y hyA ↦ ?_⟩, hgA⟩
  rw [hmem_U, hconst_prod A hA y hyA g hgA]
  exact (hmem_U g).mp hg

private lemma isPartition_quotient_classes (S : SchurRing G) (N : Subgroup G) [N.Normal]
    (hN : S.IsSubgroup N) :
    Setoid.IsPartition ((fun C : Set G ↦ (QuotientGroup.mk' N) '' C) '' S.classes) := by
  let π := QuotientGroup.mk' N
  refine ⟨fun ⟨C, hC, hempty⟩ ↦ S.isPartition_classes.1 (Set.image_eq_empty.mp hempty ▸ hC),
    fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨C, ⟨hC, hgC⟩, -⟩ := S.isPartition_classes.2 g
  refine ⟨π '' C, ⟨⟨C, hC, rfl⟩, ⟨g, hgC, rfl⟩⟩, ?_⟩
  rintro _ ⟨⟨C', hC', rfl⟩, hqC'⟩
  have hsub : ∀ A₁ ∈ S.classes, ∀ A₂ ∈ S.classes,
      (π '' A₁ ∩ π '' A₂).Nonempty → π '' A₁ ⊆ π '' A₂ := by
    rintro A₁ hA₁ A₂ hA₂ ⟨_, ⟨x₁, hx₁, rfl⟩, hx₂⟩ _ ⟨y₁, hy₁, rfl⟩
    obtain ⟨T, hT, hU⟩ := SchurRing.exists_sUnion_preimage_image_mk'_of_isSubgroup S N hN hA₂
    have hxU : x₁ ∈ ⋃₀ T := hU ▸ (hx₂ : x₁ ∈ π ⁻¹' (π '' A₂))
    obtain ⟨A', hA'T, hxA'⟩ := Set.mem_sUnion.mp hxU
    have hEq := S.eq_of_mem_classes_of_mem hA₁ (hT hA'T) hx₁ hxA'
    have hyU : y₁ ∈ π ⁻¹' (π '' A₂) := hU.symm ▸ Set.subset_sUnion_of_mem hA'T (hEq ▸ hy₁)
    exact hyU
  exact le_antisymm (hsub C' hC' C hC ⟨π g, hqC', ⟨g, hgC, rfl⟩⟩)
    (hsub C hC C' hC' ⟨π g, ⟨g, hgC, rfl⟩, hqC'⟩)

/-- Decomposition of `superclassFactorCount` over pairwise-disjoint finite partitions of
the two factors. -/
theorem superclassFactorCount_union_partition (T₁ T₂ : Set (Set G))
    (h1 : T₁.Pairwise Disjoint) (h2 : T₂.Pairwise Disjoint) (g : G) :
    superclassFactorCount (⋃₀ T₁) (⋃₀ T₂) g =
      ∑ A ∈ (Set.toFinite T₁).toFinset, ∑ B ∈ (Set.toFinite T₂).toFinset,
        superclassFactorCount A B g := by
  classical
  have : Fintype (⋃₀ T₁) := Fintype.ofFinite _
  have : Fintype (⋃₀ T₂) := Fintype.ofFinite _
  have hmul : ∀ A B : Set G, (superclassFactorCount A B g : ℚ) =
      (setSum ℚ A * setSum ℚ B).coeff g := fun A B ↦
    (coeff_setSum_mul_eq ℚ A B g).symm
  have hdecomp : ∀ (T : Set (Set G)), T.Pairwise Disjoint →
      setSum ℚ (⋃₀ T) = ∑ A ∈ (Set.toFinite T).toFinset, setSum ℚ A :=
    fun T hT ↦ by
    ext x
    rw [coeff_setSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hx : x ∈ ⋃₀ T
    · obtain ⟨A₀, hA₀T, hxA₀⟩ := Set.mem_sUnion.mp hx
      rw [ite_eq_left hx, Finset.sum_eq_single A₀]
      · rw [coeff_setSum, ite_eq_left hxA₀]
      · intro A hA hAA₀
        have hxA : x ∉ A := fun hm ↦
          Set.disjoint_left.mp (hT ((Set.toFinite T).mem_toFinset.mp hA) hA₀T hAA₀) hm hxA₀
        rw [coeff_setSum, ite_eq_right hxA]
      · exact fun h ↦ absurd ((Set.toFinite T).mem_toFinset.mpr hA₀T) h
    · rw [ite_eq_right hx]
      exact (Finset.sum_eq_zero fun A hA ↦ by
        have hnot : x ∉ A := fun hm ↦ hx ⟨A, (Set.toFinite T).mem_toFinset.mp hA, hm⟩
        rw [coeff_setSum, ite_eq_right hnot]).symm
  apply Nat.cast_injective (R := ℚ)
  rw [hmul, hdecomp T₁ h1, hdecomp T₂ h2, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  push_cast
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ (hmul A B).symm

/-- Quotient pullback formula for `superclassFactorCount` along `QuotientGroup.mk' N`. -/
theorem superclassFactorCount_preimage_mk' (N : Subgroup G) [N.Normal]
    (L₁ L₂ : Set (G ⧸ N)) (g : G) :
    superclassFactorCount ((QuotientGroup.mk' N) ⁻¹' L₁)
        ((QuotientGroup.mk' N) ⁻¹' L₂) g =
      Nat.card N * superclassFactorCount L₁ L₂ (QuotientGroup.mk' N g) := by
  classical
  let π := QuotientGroup.mk' N
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  have : Fintype (π ⁻¹' L₁) := Fintype.ofFinite _
  have : Fintype (π ⁻¹' L₂) := Fintype.ofFinite _
  have : Fintype L₁ := Fintype.ofFinite _
  have : Fintype L₂ := Fintype.ofFinite _
  have : Fintype N := Fintype.ofFinite _
  rw [superclassFactorCount_def, superclassFactorCount_def]
  let sG := (Finset.univ : Finset G).filter fun x ↦ π x ∈ L₁ ∧ (π x)⁻¹ * π g ∈ L₂
  let sQ := (Finset.univ : Finset (G ⧸ N)).filter fun q ↦ q ∈ L₁ ∧ q⁻¹ * π g ∈ L₂
  have h1 : ((π ⁻¹' L₁).toFinset ×ˢ (π ⁻¹' L₂).toFinset |>.filter
      fun p : G × G ↦ p.1 * p.2 = g).card = sG.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_preimage] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.1, by
        have hy : y = x⁻¹ * g := eq_inv_mul_of_mul_eq hp.2
        have hq : π (x⁻¹ * g) = (π x)⁻¹ * π g := by rw [map_mul, map_inv]
        exact hq ▸ hy ▸ hp.1.2⟩
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
      dsimp only at h; subst h
      exact Prod.ext rfl (mul_left_cancel
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
    · intro x hx
      obtain ⟨_, hx₁, hxg⟩ := Finset.mem_filter.mp hx
      refine ⟨(x, x⁻¹ * g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Set.mem_toFinset.mpr hx₁, Set.mem_toFinset.mpr (by
          change π (x⁻¹ * g) ∈ L₂; rwa [map_mul, map_inv])⟩, mul_inv_cancel_left x g⟩, rfl⟩
  have h2 : (L₁.toFinset ×ˢ L₂.toFinset |>.filter
      fun p : (G ⧸ N) × (G ⧸ N) ↦ p.1 * p.2 = π g).card = sQ.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨q, r⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.1,
        (eq_inv_mul_of_mul_eq hp.2) ▸ hp.1.2⟩
    · rintro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ h
      dsimp only at h; subst h
      exact Prod.ext rfl (mul_left_cancel
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
    · intro q hq
      obtain ⟨_, hq₁, hqg⟩ := Finset.mem_filter.mp hq
      exact ⟨(q, q⁻¹ * π g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Set.mem_toFinset.mpr hq₁, Set.mem_toFinset.mpr hqg⟩, mul_inv_cancel_left q (π g)⟩, rfl⟩
  rw [h1, h2, Nat.card_eq_fintype_card, mul_comm, ← Finset.card_univ (α := N),
    ← Finset.card_product]
  refine (Finset.card_bij (fun (p : (G ⧸ N) × N) _ ↦ p.1.out * (p.2 : G)) ?_ ?_ ?_).symm
  · rintro ⟨q, n⟩ hp
    obtain ⟨hq, _⟩ := Finset.mem_product.mp hp
    obtain ⟨_, hq₁, hqg⟩ := Finset.mem_filter.mp hq
    have hpi : π (q.out * (n : G)) = q := by
      simp [π, map_mul, (QuotientGroup.eq_one_iff (n : G)).mpr n.2]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rwa [hpi]
    · rwa [hpi]
  · rintro ⟨q₁, n₁⟩ _ ⟨q₂, n₂⟩ _ h
    have hq : q₁ = q₂ := by
      have hmap := congrArg π h
      simp only [π, map_mul, QuotientGroup.mk'_apply, QuotientGroup.out_eq',
        (QuotientGroup.eq_one_iff (n₁ : G)).mpr n₁.2,
        (QuotientGroup.eq_one_iff (n₂ : G)).mpr n₂.2, mul_one] at hmap
      exact hmap
    subst hq
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  · intro x hx
    obtain ⟨_, hx₁, hxg⟩ := Finset.mem_filter.mp hx
    have hn : (π x).out⁻¹ * x ∈ N := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      rfl
    exact ⟨(π x, ⟨(π x).out⁻¹ * x, hn⟩),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁, hxg⟩,
        Finset.mem_univ _⟩, mul_inv_cancel_left (π x).out x⟩

namespace SchurRing

/-- The **quotient Schur ring** $\pi(\mathfrak{S})$ over `G ⧸ N` induced by a normal
`S`-subgroup `N ◁ G`. -/
def quotient (S : SchurRing G) (N : Subgroup G) [N.Normal] (hN : S.IsSubgroup N) :
    SchurRing (G ⧸ N) where
  classes := (fun C : Set G ↦ (QuotientGroup.mk' N) '' C) '' S.classes
  isPartition_classes := isPartition_quotient_classes S N hN
  singleton_one_mem_classes := ⟨{1}, S.singleton_one_mem_classes, by simp⟩
  inv_mem_classes := by
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨invSet C, S.inv_mem_classes C hC, (invSet_image_monoidHom (QuotientGroup.mk' N) C).symm⟩
  mul_mem_span := by
    let π := QuotientGroup.mk' N
    rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
    refine mul_mem_span_of_const (isPartition_quotient_classes S N hN) ?_
      ⟨I, hI, rfl⟩ ⟨J, hJ, rfl⟩
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _ ⟨K, hK, rfl⟩ q₁ hq₁ q₂ hq₂
    obtain ⟨x₁, hx₁, rfl⟩ := hq₁
    obtain ⟨x₂, hx₂, rfl⟩ := hq₂
    obtain ⟨T₁, hT₁, hU₁⟩ := exists_sUnion_preimage_image_mk'_of_isSubgroup S N hN hA
    obtain ⟨T₂, hT₂, hU₂⟩ := exists_sUnion_preimage_image_mk'_of_isSubgroup S N hN hB
    have hdisj₁ : T₁.Pairwise Disjoint := S.isPartition_classes.pairwiseDisjoint.subset hT₁
    have hdisj₂ : T₂.Pairwise Disjoint := S.isPartition_classes.pairwiseDisjoint.subset hT₂
    have hcount : superclassFactorCount (π ⁻¹' (π '' A)) (π ⁻¹' (π '' B)) x₁ =
        superclassFactorCount (π ⁻¹' (π '' A)) (π ⁻¹' (π '' B)) x₂ := by
      rw [hU₁, hU₂, superclassFactorCount_union_partition T₁ T₂ hdisj₁ hdisj₂ x₁,
        superclassFactorCount_union_partition T₁ T₂ hdisj₁ hdisj₂ x₂]
      refine Finset.sum_congr rfl fun C₁ hC₁ ↦ Finset.sum_congr rfl fun C₂ hC₂ ↦ ?_
      exact S.superclassFactorCount_eq_of_mem
        (hT₁ ((Set.toFinite T₁).mem_toFinset.mp hC₁))
        (hT₂ ((Set.toFinite T₂).mem_toFinset.mp hC₂)) hK hx₁ hx₂
    rw [superclassFactorCount_preimage_mk', superclassFactorCount_preimage_mk'] at hcount
    exact Nat.mul_left_cancel Nat.card_pos hcount

@[simp, grind =]
theorem quotient_classes (S : SchurRing G) (N : Subgroup G) [N.Normal] (hN : S.IsSubgroup N) :
    (S.quotient N hN).classes = (fun C : Set G ↦ (QuotientGroup.mk' N) '' C) '' S.classes :=
  (rfl)

/-- Membership characterization for the classes of `S.quotient N hN`. -/
theorem mem_quotient_classes_iff (S : SchurRing G) (N : Subgroup G) [N.Normal]
    (hN : S.IsSubgroup N) {L : Set (G ⧸ N)} :
    L ∈ (S.quotient N hN).classes ↔ ∃ C ∈ S.classes, (QuotientGroup.mk' N) '' C = L := Iff.rfl

end SchurRing

end Quotient

end SectionsAndQuotient

end Papers.arxiv_2005_06373
