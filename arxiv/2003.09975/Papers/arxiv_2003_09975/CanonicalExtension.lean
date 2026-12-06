module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rogozin, "The Distributive Full
   Lambek Calculus with Modal Operators", arXiv:2003.09975, https://arxiv.org/abs/2003.09975.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09975.PriestleyDuality

/-!
# Canonical Extensions of Bounded Distributive Lattices and Map Extensions

This module develops canonical extensions of bounded distributive lattices and lower/upper
canonical extensions of maps from the Appendix of `arXiv:2003.09975`:
1. `IsCanonicalExtension`, filter elements `filterElements`, and ideal elements `idealElements`.
2. Concrete construction `CanonicalExt L := UpperSet (PrimeSpectrumBDL L)`, proof that it is a
   canonical extension (`CanonicalExt.isCanonicalExtension`) and a perfect distributive lattice
   (`CanonicalExt.instIsPerfectDistribLattice`), and uniqueness of canonical extensions up to
   order isomorphism fixing `L` (`IsCanonicalExtension.uniqueOrderIso`).
3. Lower and upper extensions `lowerExtension` ($f^\sigma$) and `upperExtension` ($f^\pi$),
   simplified formulas for monotone maps (`lowerExtension_eq_of_monotone`,
   `upperExtension_eq_of_monotone`), coincidence on filter and ideal elements, and smoothness
   ($f^\sigma = f^\pi$) for normal $\Diamond$-operators (join hemimorphisms) and normal
   $\Box$-operators (meet hemimorphisms).

## Main declarations

- `IsCanonicalExtension`, `filterElements`, `idealElements`: abstract canonical extensions and
  filter/ideal elements.
- `CanonicalExt`, `CanonicalExt.embed`, `CanonicalExt.isCanonicalExtension`,
  `CanonicalExt.instIsPerfectDistribLattice`: concrete canonical extension via prime filters.
- `IsCanonicalExtension.uniqueOrderIso`, `IsCanonicalExtension.uniqueOrderIso_apply_embed`:
  uniqueness of canonical extensions up to isomorphism fixing `L`.
- `lowerExtension`, `upperExtension`, `lowerExtension_le_upperExtension`,
  `lowerExtension_eq_of_monotone`, `upperExtension_eq_of_monotone`,
  `lowerExtension_eq_upperExtension_of_diamond`, `lowerExtension_eq_upperExtension_of_box`:
  canonical extensions of maps and smoothness of modal operators.

## Source correspondence

From `Rogozin.tex` (Appendix):

- Definition .4 & Definition .5 / Appendix A.4–A.5 (`Rogozin.tex:785-803`):
  `IsCanonicalExtension`, `filterElements`, `idealElements`, `IsCanonicalExtension.uniqueOrderIso`.
- Proposition .6 / Appendix A.6 (`Rogozin.tex:806-810`): `CanonicalExt`,
  `CanonicalExt.isCanonicalExtension`, `CanonicalExt.instIsPerfectDistribLattice`.
- Proposition .7 / Appendix A.7 (`Rogozin.tex:815-839`): `lowerExtension`, `upperExtension`,
  `lowerExtension_eq_of_monotone`, `upperExtension_eq_of_monotone`,
  `lowerExtension_eq_upperExtension_on_filter`, `lowerExtension_eq_upperExtension_on_ideal`,
  `lowerExtension_eq_sSup_filter`, `lowerExtension_eq_upperExtension_of_diamond`,
  `lowerExtension_eq_upperExtension_of_box`.
-/

@[expose] public section

namespace Papers.arxiv_2003_09975

open OrderDual Set

/-! ### Canonical Extensions of Bounded Distributive Lattices -/

/-- A bounded lattice embedding `e : L →+*o C` into a complete lattice `C` is a **canonical
extension** of `L` if:
1. (Density) Every element of `C` is a join of meets of elements from `e '' Set.univ` and a meet
   of joins of elements from `e '' Set.univ`.
2. (Compactness) Whenever `sInf (e '' S) ≤ sSup (e '' T)` in `C` for subsets `S, T ⊆ L`, there
   exist finite subsets `S' ⊆ S` and `T' ⊆ T` such that `S'.inf id ≤ T'.sup id` in `L`. -/
structure IsCanonicalExtension {L C : Type*} [DistribLattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Prop where
  /-- Order-embedding property of `e`. -/
  le_iff_le : ∀ a b : L, e a ≤ e b ↔ a ≤ b
  /-- Every element is a join of filter elements (meets of `e '' Set.univ`). -/
  supDense_filter :
    IsSupDense {x : C | ∃ S : Set L, x = sInf (e '' S)}
  /-- Every element is a meet of ideal elements (joins of `e '' Set.univ`). -/
  infDense_ideal :
    IsInfDense {y : C | ∃ T : Set L, y = sSup (e '' T)}
  /-- Compactness: `sInf (e '' S) ≤ sSup (e '' T)` reduces to finite subcollections in `L`. -/
  compact : ∀ S T : Set L, sInf (e '' S) ≤ sSup (e '' T) →
    ∃ (S' T' : Finset L), (↑S' : Set L) ⊆ S ∧ (↑T' : Set L) ⊆ T ∧ S'.inf id ≤ T'.sup id

/-- The set $\mathcal{F}(C)$ of filter (closed) elements of `e : BoundedLatticeHom L C`,
consisting of arbitrary infima of images of elements of `L`. -/
def filterElements {L C : Type*} [DistribLattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Set C :=
  {x : C | ∃ S : Set L, x = sInf (e '' S)}

/-- The set $\mathcal{I}(C)$ of ideal (open) elements of `e : BoundedLatticeHom L C`,
consisting of arbitrary suprema of images of elements of `L`. -/
def idealElements {L C : Type*} [DistribLattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Set C :=
  {y : C | ∃ T : Set L, y = sSup (e '' T)}

/-- Every embedded element `e a` is a filter element. -/
lemma mem_filterElements_apply {L C : Type*} [DistribLattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (a : L) : e a ∈ filterElements e :=
  ⟨{a}, by simp⟩

/-- Every embedded element `e a` is an ideal element. -/
lemma mem_idealElements_apply {L C : Type*} [DistribLattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (a : L) : e a ∈ idealElements e :=
  ⟨{a}, by simp⟩

/-- Dualize a bounded lattice homomorphism `e : BoundedLatticeHom L C` to
`BoundedLatticeHom Lᵒᵈ Cᵒᵈ`. -/
def dualBoundedLatticeHom {L C : Type*} [Lattice L] [BoundedOrder L] [Lattice C] [BoundedOrder C]
    (e : BoundedLatticeHom L C) : BoundedLatticeHom Lᵒᵈ Cᵒᵈ where
  toFun a := toDual (e (ofDual a))
  map_sup' a b := congrArg toDual (map_inf e (ofDual a) (ofDual b))
  map_inf' a b := congrArg toDual (map_sup e (ofDual a) (ofDual b))
  map_top' := congrArg toDual (map_bot e)
  map_bot' := congrArg toDual (map_top e)

private lemma preimage_dualBoundedLatticeHom_image {L C : Type*} [Lattice L] [BoundedOrder L]
    [Lattice C] [BoundedOrder C] (e : BoundedLatticeHom L C) (T : Set L) :
    toDual ⁻¹' (dualBoundedLatticeHom e '' (toDual '' T)) = e '' T := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, toDual.injective h⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨toDual a, ⟨a, ha, rfl⟩, rfl⟩

/-- The order-dual of a canonical extension is a canonical extension of `Lᵒᵈ`. -/
theorem IsCanonicalExtension.dual {L C : Type*} [DistribLattice L] [BoundedOrder L]
    [CompleteLattice C] {e : BoundedLatticeHom L C} (he : IsCanonicalExtension e) :
    IsCanonicalExtension (dualBoundedLatticeHom e) where
  le_iff_le a b := he.le_iff_le (ofDual b) (ofDual a)
  supDense_filter u := by
    obtain ⟨M, hM, hu⟩ := he.infDense_ideal (ofDual u)
    refine ⟨toDual '' M, ?_, ?_⟩
    · rintro _ ⟨y, hyM, rfl⟩
      obtain ⟨T, rfl⟩ := hM hyM
      refine ⟨toDual '' T, ofDual.injective ?_⟩
      rw [ofDual_sInf, ofDual_toDual, preimage_dualBoundedLatticeHom_image]
    · apply ofDual.injective
      rw [hu, ofDual_sSup, Set.preimage_image_eq M toDual.injective]
  infDense_ideal u := by
    obtain ⟨J, hJ, hu⟩ := he.supDense_filter (ofDual u)
    refine ⟨toDual '' J, ?_, ?_⟩
    · rintro _ ⟨x, hxJ, rfl⟩
      obtain ⟨S, rfl⟩ := hJ hxJ
      refine ⟨toDual '' S, ofDual.injective ?_⟩
      rw [ofDual_sSup, ofDual_toDual, preimage_dualBoundedLatticeHom_image]
    · apply ofDual.injective
      rw [hu, ofDual_sInf, Set.preimage_image_eq J toDual.injective]
  compact S T hST := by
    have h1 : sSup (dualBoundedLatticeHom e '' T) = toDual (sInf (e '' (toDual ⁻¹' T))) := by
      apply ofDual.injective
      rw [ofDual_sSup, ofDual_toDual]
      congr 1
    have h2 : sInf (dualBoundedLatticeHom e '' S) = toDual (sSup (e '' (toDual ⁻¹' S))) := by
      apply ofDual.injective
      rw [ofDual_sInf, ofDual_toDual]
      congr 1
    have hST' : sInf (e '' (toDual ⁻¹' T)) ≤ sSup (e '' (toDual ⁻¹' S)) := by
      rw [h1, h2] at hST
      exact hST
    obtain ⟨T', S', hT'T, hS'S, hfin⟩ := he.compact (toDual ⁻¹' T) (toDual ⁻¹' S) hST'
    have hsup : ∀ F : Finset L,
        ofDual ((F.map ⟨toDual, toDual.injective⟩).sup id) = F.inf id := by
      classical
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.map_insert, Finset.sup_insert, Finset.inf_insert, ofDual_sup, ih]
        rfl
    have hinf : ∀ F : Finset L,
        ofDual ((F.map ⟨toDual, toDual.injective⟩).inf id) = F.sup id := by
      classical
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.map_insert, Finset.inf_insert, Finset.sup_insert, ofDual_inf, ih]
        rfl
    refine ⟨S'.map ⟨toDual, toDual.injective⟩, T'.map ⟨toDual, toDual.injective⟩, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_coe.mp hx with hx'
      obtain ⟨a, haS', rfl⟩ := Finset.mem_map.mp hx'
      exact hS'S haS'
    · intro x hx
      rcases Finset.mem_coe.mp hx with hx'
      obtain ⟨b, hbT', rfl⟩ := Finset.mem_map.mp hx'
      exact hT'T hbT'
    · change ofDual ((T'.map ⟨toDual, toDual.injective⟩).sup id) ≤
        ofDual ((S'.map ⟨toDual, toDual.injective⟩).inf id)
      rw [hsup T', hinf S']
      exact hfin

/-- The canonical extension $L^\sigma$ of a bounded distributive lattice `L`, realized concretely
as the lattice of upward-closed subsets of its prime filter spectrum ordered by inclusion. -/
structure CanonicalExt (L : Type*) [DistribLattice L] [BoundedOrder L] where
  /-- The underlying set of prime filters. -/
  carrier : Set (PrimeSpectrumBDL L)
  /-- Upward closure with respect to filter inclusion. -/
  isUpperSet' : IsUpperSet carrier

namespace CanonicalExt

section Structure

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

instance instSetLike : SetLike (CanonicalExt L) (PrimeSpectrumBDL L) where
  coe U := U.carrier
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Upward closure of membership in `U : CanonicalExt L`. -/
lemma isUpperSet (U : CanonicalExt L) : IsUpperSet (U : Set (PrimeSpectrumBDL L)) :=
  U.isUpperSet'

/-- Extensionality for `CanonicalExt L`. -/
@[ext] theorem ext {U V : CanonicalExt L} (h : ∀ P : PrimeSpectrumBDL L, P ∈ U ↔ P ∈ V) :
    U = V := SetLike.ext h

instance instCompleteLattice : CompleteLattice (CanonicalExt L) where
  le U V := (U : Set (PrimeSpectrumBDL L)) ⊆ (V : Set (PrimeSpectrumBDL L))
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
  sup U V := ⟨(U : Set _) ∪ (V : Set _), U.isUpperSet.union V.isUpperSet⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  inf U V := ⟨(U : Set _) ∩ (V : Set _), U.isUpperSet.inter V.isUpperSet⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  sSup S := ⟨{P | ∃ U ∈ S, P ∈ U}, fun _ _ hPQ ⟨U, hUS, hPU⟩ ↦ ⟨U, hUS, U.isUpperSet hPQ hPU⟩⟩
  isLUB_sSup _ := ⟨fun U hU _ hPU ↦ ⟨U, hU, hPU⟩, fun _ h _ ⟨U, hUS, hPU⟩ ↦ h hUS hPU⟩
  sInf S := ⟨{P | ∀ U ∈ S, P ∈ U}, fun _ _ hPQ hP U hUS ↦ U.isUpperSet hPQ (hP U hUS)⟩
  isGLB_sInf _ := ⟨fun U hU _ hP ↦ hP U hU, fun _ h _ hP U hUS ↦ h hUS hP⟩
  top := ⟨Set.univ, isUpperSet_univ⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, isUpperSet_empty⟩
  bot_le _ _ := False.elim

@[simp, grind =] lemma mem_mk_iff {s : Set (PrimeSpectrumBDL L)} {hs : IsUpperSet s}
    {P : PrimeSpectrumBDL L} : P ∈ (⟨s, hs⟩ : CanonicalExt L) ↔ P ∈ s := Iff.rfl

@[simp, grind =] lemma mem_sup_iff {U V : CanonicalExt L} {P : PrimeSpectrumBDL L} :
    P ∈ U ⊔ V ↔ P ∈ U ∨ P ∈ V := Iff.rfl

@[simp, grind =] lemma mem_inf_iff {U V : CanonicalExt L} {P : PrimeSpectrumBDL L} :
    P ∈ U ⊓ V ↔ P ∈ U ∧ P ∈ V := Iff.rfl

@[simp] lemma mem_top {P : PrimeSpectrumBDL L} : P ∈ (⊤ : CanonicalExt L) := trivial

@[simp] lemma not_mem_bot {P : PrimeSpectrumBDL L} : P ∉ (⊥ : CanonicalExt L) := id

lemma mem_sSup_iff {S : Set (CanonicalExt L)} {P : PrimeSpectrumBDL L} :
    P ∈ sSup S ↔ ∃ U ∈ S, P ∈ U := Iff.rfl

lemma mem_sInf_iff {S : Set (CanonicalExt L)} {P : PrimeSpectrumBDL L} :
    P ∈ sInf S ↔ ∀ U ∈ S, P ∈ U := Iff.rfl

/-- Principal upper set $\uparrow P$ in `CanonicalExt L`, which is completely join-prime and
completely join-irreducible. -/
def principalUpper (P : PrimeSpectrumBDL L) : CanonicalExt L :=
  ⟨Set.Ici P, IsUpperSet.Ici P⟩

/-- Membership in `principalUpper P`. -/
@[simp, grind =] lemma mem_principalUpper_iff {P Q : PrimeSpectrumBDL L} :
    Q ∈ principalUpper P ↔ P ≤ Q := Iff.rfl

/-- Every `principalUpper P` is completely join-prime in `CanonicalExt L`. -/
theorem completeSupPrime_principalUpper (P : PrimeSpectrumBDL L) :
    CompleteSupPrime (principalUpper P) := by
  intro S hS
  have hmem : P ∈ sSup S := hS (le_rfl : P ≤ P)
  rw [mem_sSup_iff] at hmem
  obtain ⟨U, hUS, hPU⟩ := hmem
  exact ⟨U, hUS, fun Q hPQ ↦ U.isUpperSet hPQ hPU⟩

/-- Every `principalUpper P` is completely join-irreducible in `CanonicalExt L`. -/
theorem completeSupIrred_principalUpper (P : PrimeSpectrumBDL L) :
    CompleteSupIrred (principalUpper P) := by
  intro S hS
  obtain ⟨U, hUS, hPU⟩ := completeSupPrime_principalUpper P S (hS ▸ le_rfl)
  exact le_antisymm hPU (hS ▸ le_sSup hUS) ▸ hUS

/-- Complement of principal lower set $(\downarrow P)^c$ in `CanonicalExt L`, which is completely
meet-irreducible. -/
def complPrincipalLower (P : PrimeSpectrumBDL L) : CanonicalExt L :=
  ⟨{Q : PrimeSpectrumBDL L | ¬ Q ≤ P}, fun _ _ hQR hQ hRP ↦ hQ (hQR.trans hRP)⟩

/-- Membership in `complPrincipalLower P`. -/
@[simp, grind =] lemma mem_complPrincipalLower_iff {P Q : PrimeSpectrumBDL L} :
    Q ∈ complPrincipalLower P ↔ ¬ Q ≤ P := Iff.rfl

/-- Every `complPrincipalLower P` is completely meet-irreducible in `CanonicalExt L`. -/
theorem completeInfIrred_complPrincipalLower (P : PrimeSpectrumBDL L) :
    CompleteInfIrred (complPrincipalLower P) := by
  intro S hS
  have hnot : P ∉ sInf S := by
    intro hP
    rw [← hS] at hP
    exact (mem_complPrincipalLower_iff.mp hP) le_rfl
  rw [mem_sInf_iff] at hnot
  push Not at hnot
  obtain ⟨U, hUS, hPU⟩ := hnot
  have hge : U ≤ complPrincipalLower P := fun Q hQU hQP ↦ hPU (U.isUpperSet hQP hQU)
  have hle : complPrincipalLower P ≤ U := hS ▸ sInf_le hUS
  exact le_antisymm hle hge ▸ hUS

/-- `CanonicalExt L` is completely distributive. -/
noncomputable instance instCompletelyDistribLattice :
    CompletelyDistribLattice (CanonicalExt L) :=
  Order.completelyDistribLatticeOfIsSupDenseCompleteSupPrime fun U ↦ by
    refine ⟨principalUpper '' (U : Set (PrimeSpectrumBDL L)), ?_, ?_⟩
    · rintro _ ⟨P, _, rfl⟩; exact completeSupPrime_principalUpper P
    · ext Q
      rw [mem_sSup_iff]
      refine ⟨fun hQU ↦ ⟨principalUpper Q, ⟨Q, hQU, rfl⟩, (le_rfl : Q ≤ Q)⟩, ?_⟩
      rintro ⟨_, ⟨P, hPU, rfl⟩, hPQ⟩
      exact U.isUpperSet hPQ hPU

/-- `CanonicalExt L` is a perfect distributive lattice. -/
noncomputable instance instIsPerfectDistribLattice :
    IsPerfectDistribLattice (CanonicalExt L) where
  supDense_completeSupIrred U := by
    refine ⟨principalUpper '' (U : Set (PrimeSpectrumBDL L)), ?_, ?_⟩
    · rintro _ ⟨P, _, rfl⟩; exact completeSupIrred_principalUpper P
    · ext Q
      rw [mem_sSup_iff]
      refine ⟨fun hQU ↦ ⟨principalUpper Q, ⟨Q, hQU, rfl⟩, (le_rfl : Q ≤ Q)⟩, ?_⟩
      rintro ⟨_, ⟨P, hPU, rfl⟩, hPQ⟩
      exact U.isUpperSet hPQ hPU
  infDense_completeInfIrred U := by
    refine ⟨complPrincipalLower '' (U : Set (PrimeSpectrumBDL L))ᶜ, ?_, ?_⟩
    · rintro _ ⟨P, _, rfl⟩; exact completeInfIrred_complPrincipalLower P
    · ext Q
      rw [mem_sInf_iff]
      refine ⟨?_, fun h ↦ Classical.not_not.mp fun hQU ↦
        (mem_complPrincipalLower_iff.mp (h (complPrincipalLower Q) ⟨Q, hQU, rfl⟩)) le_rfl⟩
      rintro hQU _ ⟨P, hPU, rfl⟩ hQP
      exact hPU (U.isUpperSet hQP hQU)

variable (L) in
/-- The canonical embedding $\eta_L : L \hookrightarrow L^\sigma$ sending $a \in L$ to
$\{P \in \mathrm{PF}(L) \mid a \in P\}$. -/
def embed : BoundedLatticeHom L (CanonicalExt L) where
  toFun a := ⟨PrimeSpectrumBDL.basicOpen a, PrimeSpectrumBDL.isUpperSet_basicOpen a⟩
  map_sup' a b := by
    ext P
    exact PrimeSpectrumBDL.sup_mem_iff
  map_inf' a b := by
    ext P
    exact PrimeSpectrumBDL.inf_mem_iff
  map_top' := by
    ext P
    exact iff_of_true (PrimeSpectrumBDL.top_mem P) trivial
  map_bot' := by
    ext P
    exact iff_of_false (PrimeSpectrumBDL.bot_notMem P) id

/-- Membership characterization for `CanonicalExt.embed L a`. -/
@[simp, grind =] lemma mem_embed_iff {a : L} {P : PrimeSpectrumBDL L} :
    P ∈ embed L a ↔ a ∈ P := Iff.rfl

/-- `CanonicalExt.embed L` preserves and reflects the lattice order. -/
@[simp, grind =] theorem embed_le_iff {a b : L} :
    embed L a ≤ embed L b ↔ a ≤ b :=
  ⟨fun h ↦ PrimeSpectrumBDL.le_iff_forall_mem.mpr fun _ ha ↦ h ha,
    fun hab _ ha ↦ PrimeSpectrumBDL.mem_of_le hab ha⟩

/-- Every principal upper set $\uparrow P$ in `CanonicalExt L` equals `sInf (embed L '' P)`,
hence is a filter element. -/
theorem principalUpper_eq_sInf_embed (P : PrimeSpectrumBDL L) :
    principalUpper P = sInf (embed L '' (P : Set L)) := by
  ext Q
  rw [mem_principalUpper_iff, mem_sInf_iff]
  refine ⟨?_, fun h a haP ↦ h (embed L a) ⟨a, haP, rfl⟩⟩
  rintro hPQ _ ⟨a, haP, rfl⟩
  exact hPQ haP

/-- Every complement of a principal lower set $(\downarrow P)^c$ in `CanonicalExt L` equals
`sSup (embed L '' (P : Set L)ᶜ)`, hence is an ideal element. -/
theorem complPrincipalLower_eq_sSup_embed (P : PrimeSpectrumBDL L) :
    complPrincipalLower P = sSup (embed L '' (P : Set L)ᶜ) := by
  ext Q
  rw [mem_complPrincipalLower_iff, mem_sSup_iff]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra hall; push Not at hall
    exact hnot fun a haQ ↦ Classical.not_not.mp fun haP ↦ hall (embed L a) ⟨a, haP, rfl⟩ haQ
  · rintro ⟨_, ⟨a, haP, rfl⟩, haQ⟩ hQP
    exact haP (hQP haQ)

/-- `CanonicalExt.embed L : L →+*o CanonicalExt L` is a canonical extension of `L`. -/
theorem isCanonicalExtension : IsCanonicalExtension (embed L) where
  le_iff_le _ _ := embed_le_iff
  supDense_filter U := by
    refine ⟨principalUpper '' (U : Set (PrimeSpectrumBDL L)), ?_, ?_⟩
    · rintro _ ⟨P, _, rfl⟩; exact ⟨(P : Set L), principalUpper_eq_sInf_embed P⟩
    · ext Q
      rw [mem_sSup_iff]
      refine ⟨fun hQU ↦ ⟨principalUpper Q, ⟨Q, hQU, rfl⟩, (le_rfl : Q ≤ Q)⟩, ?_⟩
      rintro ⟨_, ⟨P, hPU, rfl⟩, hPQ⟩
      exact U.isUpperSet hPQ hPU
  infDense_ideal U := by
    refine ⟨complPrincipalLower '' (U : Set (PrimeSpectrumBDL L))ᶜ, ?_, ?_⟩
    · rintro _ ⟨P, _, rfl⟩; exact ⟨(P : Set L)ᶜ, complPrincipalLower_eq_sSup_embed P⟩
    · ext Q
      rw [mem_sInf_iff]
      refine ⟨?_, fun h ↦ Classical.not_not.mp fun hQU ↦
        (mem_complPrincipalLower_iff.mp (h (complPrincipalLower Q) ⟨Q, hQU, rfl⟩)) le_rfl⟩
      rintro hQU _ ⟨P, hPU, rfl⟩ hQP
      exact hPU (U.isUpperSet hQP hQU)
  compact S T hST := by
    classical
    let cover : S ⊕ T → Set (PrimeSpectrumBDL L) :=
      Sum.elim (fun a ↦ (PrimeSpectrumBDL.basicOpen a.1)ᶜ)
        (fun b ↦ PrimeSpectrumBDL.basicOpen b.1)
    have hopen : ∀ i : S ⊕ T, IsOpen (cover i) := by
      rintro (a | b)
      exacts [(PrimeSpectrumBDL.isClopen_basicOpen a.1).compl.isOpen,
        (PrimeSpectrumBDL.isClopen_basicOpen b.1).isOpen]
    have hcov : (Set.univ : Set (PrimeSpectrumBDL L)) ⊆ ⋃ i : S ⊕ T, cover i := fun P _ ↦ by
      by_cases hS : ∀ a ∈ S, a ∈ P
      · have hPin : P ∈ sInf (embed L '' S) := by
          rw [mem_sInf_iff]
          rintro _ ⟨a, haS, rfl⟩
          exact hS a haS
        have hPout : P ∈ sSup (embed L '' T) := hST hPin
        rw [mem_sSup_iff] at hPout
        obtain ⟨_, ⟨b, hbT, rfl⟩, hbP⟩ := hPout
        exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨b, hbT⟩, hbP⟩
      · push Not at hS
        obtain ⟨a, haS, haP⟩ := hS
        exact Set.mem_iUnion.mpr ⟨Sum.inl ⟨a, haS⟩, haP⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover cover hopen hcov
    let S' : Finset L := (t.preimage Sum.inl Sum.inl_injective.injOn).image Subtype.val
    let T' : Finset L := (t.preimage Sum.inr Sum.inr_injective.injOn).image Subtype.val
    refine ⟨S', T', ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.2
    · intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      exact b.2
    · rw [PrimeSpectrumBDL.le_iff_forall_mem]
      intro P hPS'
      have hP_all : ∀ a : S, Sum.inl a ∈ t → a.1 ∈ P := fun a hat ↦
        (PrimeSpectrumBDL.finsetInf_mem_iff.mp hPS') a.1
          (Finset.mem_image.mpr ⟨a, Finset.mem_preimage.mpr hat, rfl⟩)
      obtain ⟨i, hit, hPi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ P))
      rcases i with a | b
      · exact False.elim (hPi (hP_all a hit))
      · exact PrimeSpectrumBDL.finsetSup_mem_iff.mpr
          ⟨b.1, Finset.mem_image.mpr ⟨b, Finset.mem_preimage.mpr hit, rfl⟩, hPi⟩

end Structure

end CanonicalExt

section Uniqueness

variable {L C₁ C₂ : Type*} [DistribLattice L] [BoundedOrder L] [CompleteLattice C₁]
  [CompleteLattice C₂]

private lemma finset_inf_embed {e : BoundedLatticeHom L C₁} (S' : Finset L) :
    sInf (e '' (S' : Set L)) = e (S'.inf id) := by
  classical
  induction S' using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, sInf_insert, Finset.inf_insert, map_inf, ih]
    rfl

private lemma finset_sup_embed {e : BoundedLatticeHom L C₁} (T' : Finset L) :
    sSup (e '' (T' : Set L)) = e (T'.sup id) := by
  classical
  induction T' using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, sSup_insert, Finset.sup_insert, map_sup, ih]
    rfl

private lemma sInf_le_sSup_half {A B : Type*}
    [CompleteLattice A] [CompleteLattice B] {f₁ : BoundedLatticeHom L A}
    {f₂ : BoundedLatticeHom L B} (hf₁ : IsCanonicalExtension f₁) (_hf₂ : IsCanonicalExtension f₂)
    {S T : Set L} (hle : sInf (f₁ '' S) ≤ sSup (f₁ '' T)) :
    sInf (f₂ '' S) ≤ sSup (f₂ '' T) := by
  obtain ⟨S', T', hS'S, hT'T, hfin⟩ := hf₁.compact S T hle
  refine (sInf_le_sInf (Set.image_mono hS'S)).trans ?_
  rw [finset_inf_embed S']
  refine (OrderHomClass.mono f₂ hfin).trans ?_
  rw [← finset_sup_embed T']
  exact sSup_le_sSup (Set.image_mono hT'T)

private lemma sInf_le_sInf_half {A B : Type*}
    [CompleteLattice A] [CompleteLattice B] {f₁ : BoundedLatticeHom L A}
    {f₂ : BoundedLatticeHom L B} (hf₁ : IsCanonicalExtension f₁) (_hf₂ : IsCanonicalExtension f₂)
    {S T : Set L} (hle : sInf (f₁ '' S) ≤ sInf (f₁ '' T)) :
    sInf (f₂ '' S) ≤ sInf (f₂ '' T) := by
  refine le_sInf ?_
  rintro _ ⟨t, htT, rfl⟩
  have h1 : sInf (f₁ '' S) ≤ sSup (f₁ '' {t}) := by
    rw [Set.image_singleton, sSup_singleton]
    exact hle.trans (sInf_le ⟨t, htT, rfl⟩)
  obtain ⟨S', T', hS'S, hT'T, hfin⟩ := hf₁.compact S {t} h1
  have h2 : S'.inf id ≤ t :=
    hfin.trans (Finset.sup_le fun x hx ↦ Set.mem_singleton_iff.mp (hT'T hx) ▸ le_rfl)
  refine (sInf_le_sInf (Set.image_mono hS'S)).trans ?_
  rw [finset_inf_embed S']
  exact OrderHomClass.mono f₂ h2

/-- Order-preservation of filter elements between two canonical extensions of `L`:
`sInf (e₁ '' S) ≤ sInf (e₁ '' T) ↔ sInf (e₂ '' S) ≤ sInf (e₂ '' T)`. -/
theorem IsCanonicalExtension.sInf_le_sInf_iff {e₁ : BoundedLatticeHom L C₁}
    {e₂ : BoundedLatticeHom L C₂} (he₁ : IsCanonicalExtension e₁)
    (he₂ : IsCanonicalExtension e₂) (S T : Set L) :
    sInf (e₁ '' S) ≤ sInf (e₁ '' T) ↔ sInf (e₂ '' S) ≤ sInf (e₂ '' T) :=
  ⟨sInf_le_sInf_half he₁ he₂, sInf_le_sInf_half he₂ he₁⟩

/-- Filter-to-ideal comparison invariance between two canonical extensions of `L`:
`sInf (e₁ '' S) ≤ sSup (e₁ '' T) ↔ sInf (e₂ '' S) ≤ sSup (e₂ '' T)`. -/
theorem IsCanonicalExtension.sInf_le_sSup_iff {e₁ : BoundedLatticeHom L C₁}
    {e₂ : BoundedLatticeHom L C₂} (he₁ : IsCanonicalExtension e₁)
    (he₂ : IsCanonicalExtension e₂) (S T : Set L) :
    sInf (e₁ '' S) ≤ sSup (e₁ '' T) ↔ sInf (e₂ '' S) ≤ sSup (e₂ '' T) :=
  ⟨sInf_le_sSup_half he₁ he₂, sInf_le_sSup_half he₂ he₁⟩

/-- Uniqueness of canonical extensions up to isomorphism fixing `L`: any two canonical
extensions `e₁ : L →+*o C₁` and `e₂ : L →+*o C₂` admit an order isomorphism `C₁ ≃o C₂`
compatible with `e₁` and `e₂`. -/
noncomputable def IsCanonicalExtension.uniqueOrderIso {e₁ : BoundedLatticeHom L C₁}
    {e₂ : BoundedLatticeHom L C₂} (he₁ : IsCanonicalExtension e₁)
    (he₂ : IsCanonicalExtension e₂) : C₁ ≃o C₂ where
  toFun u := sSup {y : C₂ | ∃ S : Set L, sInf (e₁ '' S) ≤ u ∧ y = sInf (e₂ '' S)}
  invFun v := sSup {x : C₁ | ∃ S : Set L, sInf (e₂ '' S) ≤ v ∧ x = sInf (e₁ '' S)}
  left_inv u := by
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨S, hS, rfl⟩
      rw [he₁.infDense_ideal.eq_sInf u]
      refine le_sInf ?_
      rintro y ⟨⟨T, rfl⟩, huy⟩
      rw [he₁.sInf_le_sSup_iff he₂ S T]
      refine hS.trans (sSup_le ?_)
      rintro _ ⟨S', hS'u, rfl⟩
      exact (he₁.sInf_le_sSup_iff he₂ S' T).mp (hS'u.trans huy)
    · rw (occs := .pos [1]) [he₁.supDense_filter.eq_sSup u]
      refine sSup_le ?_
      rintro x ⟨⟨S, rfl⟩, hxu⟩
      refine le_sSup ?_
      exact ⟨S, le_sSup ⟨S, hxu, rfl⟩, rfl⟩
  right_inv v := by
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨S, hS, rfl⟩
      rw [he₂.infDense_ideal.eq_sInf v]
      refine le_sInf ?_
      rintro y ⟨⟨T, rfl⟩, hvy⟩
      rw [he₂.sInf_le_sSup_iff he₁ S T]
      refine hS.trans (sSup_le ?_)
      rintro _ ⟨S', hS'v, rfl⟩
      exact (he₂.sInf_le_sSup_iff he₁ S' T).mp (hS'v.trans hvy)
    · rw (occs := .pos [1]) [he₂.supDense_filter.eq_sSup v]
      refine sSup_le ?_
      rintro x ⟨⟨S, rfl⟩, hxv⟩
      refine le_sSup ?_
      exact ⟨S, le_sSup ⟨S, hxv, rfl⟩, rfl⟩
  map_rel_iff' {u₁ u₂} := by
    refine ⟨fun h ↦ ?_, fun hle ↦ sSup_le_sSup fun y ⟨S, hS, hy⟩ ↦ ⟨S, hS.trans hle, hy⟩⟩
    rw [he₁.supDense_filter.eq_sSup u₁]
    refine sSup_le ?_
    rintro x ⟨⟨S, rfl⟩, hxu₁⟩
    have hm₁ : sInf (e₂ '' S) ∈
        {y : C₂ | ∃ S : Set L, sInf (e₁ '' S) ≤ u₁ ∧ y = sInf (e₂ '' S)} := ⟨S, hxu₁, rfl⟩
    have hS2 : sInf (e₂ '' S) ≤
        sSup {y : C₂ | ∃ T : Set L, sInf (e₁ '' T) ≤ u₂ ∧ y = sInf (e₂ '' T)} :=
      (le_sSup hm₁).trans h
    rw [he₁.infDense_ideal.eq_sInf u₂]
    refine le_sInf ?_
    rintro y ⟨⟨T, rfl⟩, hu₂y⟩
    rw [he₁.sInf_le_sSup_iff he₂ S T]
    refine hS2.trans (sSup_le ?_)
    rintro _ ⟨S', hS'u₂, rfl⟩
    exact (he₁.sInf_le_sSup_iff he₂ S' T).mp (hS'u₂.trans hu₂y)

/-- Compatibility of `IsCanonicalExtension.uniqueOrderIso` with the embeddings `e₁` and `e₂`. -/
theorem IsCanonicalExtension.uniqueOrderIso_apply_embed {e₁ : BoundedLatticeHom L C₁}
    {e₂ : BoundedLatticeHom L C₂} (he₁ : IsCanonicalExtension e₁)
    (he₂ : IsCanonicalExtension e₂) (a : L) :
    he₁.uniqueOrderIso he₂ (e₁ a) = e₂ a := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨S, hS, rfl⟩
    have h1 : sInf (e₁ '' S) ≤ sInf (e₁ '' {a}) := by simpa using hS
    have h2 := (he₁.sInf_le_sInf_iff he₂ S {a}).mp h1
    simpa using h2
  · refine le_sSup ?_; exact ⟨{a}, by simp, by simp⟩

end Uniqueness

/-! ### Lower and Upper Canonical Extensions of Maps (`f^σ` and `f^π`) -/

section MapExtensions

variable {K L C₁ C₂ : Type*} [DistribLattice K] [BoundedOrder K]
  [DistribLattice L] [BoundedOrder L] [CompleteLattice C₁] [CompleteLattice C₂]

/-- The **lower canonical extension** $f^\sigma : C_1 \to C_2$ of a map $f : K \to L$ along
canonical extensions `e₁ : K →+*o C₁` and `e₂ : L →+*o C₂`. -/
def lowerExtension (e₁ : BoundedLatticeHom K C₁) (e₂ : BoundedLatticeHom L C₂)
    (f : K → L) (u : C₁) : C₂ :=
  sSup {z : C₂ | ∃ (x y : C₁), x ∈ filterElements e₁ ∧ y ∈ idealElements e₁ ∧
    x ≤ u ∧ u ≤ y ∧ z = sInf {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ e₁ a ≤ y ∧ w = e₂ (f a)}}

/-- The **upper canonical extension** $f^\pi : C_1 \to C_2$ of a map $f : K \to L$ along
canonical extensions `e₁ : K →+*o C₁` and `e₂ : L →+*o C₂`. -/
def upperExtension (e₁ : BoundedLatticeHom K C₁) (e₂ : BoundedLatticeHom L C₂)
    (f : K → L) (u : C₁) : C₂ :=
  sInf {z : C₂ | ∃ (x y : C₁), x ∈ filterElements e₁ ∧ y ∈ idealElements e₁ ∧
    x ≤ u ∧ u ≤ y ∧ z = sSup {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ e₁ a ≤ y ∧ w = e₂ (f a)}}

/-- `lowerExtension` is bounded above by `upperExtension` in the pointwise order. -/
theorem lowerExtension_le_upperExtension {e₁ : BoundedLatticeHom K C₁}
    (he₁ : IsCanonicalExtension e₁) (e₂ : BoundedLatticeHom L C₂) (f : K → L) (u : C₁) :
    lowerExtension e₁ e₂ f u ≤ upperExtension e₁ e₂ f u := by
  refine sSup_le ?_
  intro z₁ hz₁
  obtain ⟨x₁, y₁, hx₁, hy₁, hx₁u, huy₁, rfl⟩ := hz₁
  refine le_sInf ?_
  intro z₂ hz₂
  obtain ⟨x₂, y₂, hx₂, hy₂, hx₂u, huy₂, rfl⟩ := hz₂
  have hxy : x₁ ⊔ x₂ ≤ y₁ ⊓ y₂ :=
    sup_le (le_inf (hx₁u.trans huy₁) (hx₁u.trans huy₂))
      (le_inf (hx₂u.trans huy₁) (hx₂u.trans huy₂))
  obtain ⟨S₁, hS₁⟩ := hx₁
  obtain ⟨S₂, hS₂⟩ := hx₂
  obtain ⟨T₁, hT₁⟩ := hy₁
  obtain ⟨T₂, hT₂⟩ := hy₂
  subst hS₁ hS₂ hT₁ hT₂
  let S₁₂ : Set K := {s : K | ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, s = s₁ ⊔ s₂}
  let T₁₂ : Set K := {t : K | ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, t = t₁ ⊓ t₂}
  have hST_can : sInf (CanonicalExt.embed K '' S₁₂) ≤ sSup (CanonicalExt.embed K '' T₁₂) := by
    intro P hPS₁₂
    rw [SetLike.mem_coe, CanonicalExt.mem_sInf_iff] at hPS₁₂
    rw [SetLike.mem_coe, CanonicalExt.mem_sSup_iff]
    have hP_or : (∀ s₁ ∈ S₁, s₁ ∈ P) ∨ (∀ s₂ ∈ S₂, s₂ ∈ P) := by
      by_cases h1 : ∀ s₁ ∈ S₁, s₁ ∈ P
      · exact Or.inl h1
      · push Not at h1
        obtain ⟨s₁₀, hs₁₀, hs₁₀P⟩ := h1
        refine Or.inr fun s₂ hs₂ ↦ ?_
        have hsup : s₁₀ ⊔ s₂ ∈ P :=
          hPS₁₂ (CanonicalExt.embed K (s₁₀ ⊔ s₂)) ⟨s₁₀ ⊔ s₂, ⟨s₁₀, hs₁₀, s₂, hs₂, rfl⟩, rfl⟩
        exact (PrimeSpectrumBDL.sup_mem_iff.mp hsup).resolve_left hs₁₀P
    have hP_in_xy : P ∈ sInf (CanonicalExt.embed K '' S₁) ⊔ sInf (CanonicalExt.embed K '' S₂) := by
      rcases hP_or with h1 | h2
      · left
        rw [SetLike.mem_coe, CanonicalExt.mem_sInf_iff]
        rintro _ ⟨s₁, hs₁, rfl⟩
        exact h1 s₁ hs₁
      · right
        rw [SetLike.mem_coe, CanonicalExt.mem_sInf_iff]
        rintro _ ⟨s₂, hs₂, rfl⟩
        exact h2 s₂ hs₂
    have hxy_can : sInf (CanonicalExt.embed K '' S₁) ⊔ sInf (CanonicalExt.embed K '' S₂) ≤
        sSup (CanonicalExt.embed K '' T₁) ⊓ sSup (CanonicalExt.embed K '' T₂) := by
      have h11 : sInf (CanonicalExt.embed K '' S₁) ≤ sSup (CanonicalExt.embed K '' T₁) :=
        ((CanonicalExt.isCanonicalExtension (L := K)).sInf_le_sSup_iff he₁ S₁ T₁).mpr
          (hx₁u.trans huy₁)
      have h12 : sInf (CanonicalExt.embed K '' S₁) ≤ sSup (CanonicalExt.embed K '' T₂) :=
        ((CanonicalExt.isCanonicalExtension (L := K)).sInf_le_sSup_iff he₁ S₁ T₂).mpr
          (hx₁u.trans huy₂)
      have h21 : sInf (CanonicalExt.embed K '' S₂) ≤ sSup (CanonicalExt.embed K '' T₁) :=
        ((CanonicalExt.isCanonicalExtension (L := K)).sInf_le_sSup_iff he₁ S₂ T₁).mpr
          (hx₂u.trans huy₁)
      have h22 : sInf (CanonicalExt.embed K '' S₂) ≤ sSup (CanonicalExt.embed K '' T₂) :=
        ((CanonicalExt.isCanonicalExtension (L := K)).sInf_le_sSup_iff he₁ S₂ T₂).mpr
          (hx₂u.trans huy₂)
      exact sup_le (le_inf h11 h12) (le_inf h21 h22)
    have hP_meet := hxy_can hP_in_xy
    have hPT₁ : P ∈ sSup (CanonicalExt.embed K '' T₁) := hP_meet.1
    have hPT₂ : P ∈ sSup (CanonicalExt.embed K '' T₂) := hP_meet.2
    rw [CanonicalExt.mem_sSup_iff] at hPT₁ hPT₂
    obtain ⟨_, ⟨t₁, ht₁, rfl⟩, ht₁P⟩ := hPT₁
    obtain ⟨_, ⟨t₂, ht₂, rfl⟩, ht₂P⟩ := hPT₂
    exact ⟨CanonicalExt.embed K (t₁ ⊓ t₂), ⟨t₁ ⊓ t₂, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩,
      PrimeSpectrumBDL.inf_mem_iff.mpr ⟨ht₁P, ht₂P⟩⟩
  have hST : sInf (e₁ '' S₁₂) ≤ sSup (e₁ '' T₁₂) :=
    ((CanonicalExt.isCanonicalExtension (L := K)).sInf_le_sSup_iff he₁ S₁₂ T₁₂).mp hST_can
  obtain ⟨S', T', hS'sub, hT'sub, hfin⟩ := he₁.compact S₁₂ T₁₂ hST
  let a₀ : K := S'.inf id
  have hx₁a₀ : sInf (e₁ '' S₁) ≤ e₁ a₀ := by
    rw [← finset_inf_embed S']
    refine le_sInf ?_
    intro y hy
    obtain ⟨s, hs, rfl⟩ := hy
    have hs' : s ∈ {s : K | ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, s = s₁ ⊔ s₂} := hS'sub hs
    obtain ⟨s₁, hs₁, s₂, hs₂, hseq⟩ := hs'
    subst hseq
    exact (sInf_le (⟨s₁, hs₁, rfl⟩ : e₁ s₁ ∈ e₁ '' S₁)).trans (OrderHomClass.mono e₁ le_sup_left)
  have hx₂a₀ : sInf (e₁ '' S₂) ≤ e₁ a₀ := by
    rw [← finset_inf_embed S']
    refine le_sInf ?_
    intro y hy
    obtain ⟨s, hs, rfl⟩ := hy
    have hs' : s ∈ {s : K | ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, s = s₁ ⊔ s₂} := hS'sub hs
    obtain ⟨s₁, hs₁, s₂, hs₂, hseq⟩ := hs'
    subst hseq
    exact (sInf_le (⟨s₂, hs₂, rfl⟩ : e₁ s₂ ∈ e₁ '' S₂)).trans (OrderHomClass.mono e₁ le_sup_right)
  have ha₀y₁ : e₁ a₀ ≤ sSup (e₁ '' T₁) := by
    refine (OrderHomClass.mono e₁ hfin).trans ?_
    rw [← finset_sup_embed T']
    refine sSup_le ?_
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hy
    have ht' : t ∈ {t : K | ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, t = t₁ ⊓ t₂} := hT'sub ht
    obtain ⟨t₁, ht₁, t₂, ht₂, hteq⟩ := ht'
    subst hteq
    exact (OrderHomClass.mono e₁ inf_le_left).trans (le_sSup (⟨t₁, ht₁, rfl⟩ : e₁ t₁ ∈ e₁ '' T₁))
  have ha₀y₂ : e₁ a₀ ≤ sSup (e₁ '' T₂) := by
    refine (OrderHomClass.mono e₁ hfin).trans ?_
    rw [← finset_sup_embed T']
    refine sSup_le ?_
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hy
    have ht' : t ∈ {t : K | ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, t = t₁ ⊓ t₂} := hT'sub ht
    obtain ⟨t₁, ht₁, t₂, ht₂, hteq⟩ := ht'
    subst hteq
    exact (OrderHomClass.mono e₁ inf_le_right).trans (le_sSup (⟨t₂, ht₂, rfl⟩ : e₁ t₂ ∈ e₁ '' T₂))
  have hm₁ : e₂ (f a₀) ∈
      {w : C₂ | ∃ a : K, sInf (e₁ '' S₁) ≤ e₁ a ∧ e₁ a ≤ sSup (e₁ '' T₁) ∧ w = e₂ (f a)} :=
    ⟨a₀, hx₁a₀, ha₀y₁, rfl⟩
  have hm₂ : e₂ (f a₀) ∈
      {w : C₂ | ∃ a : K, sInf (e₁ '' S₂) ≤ e₁ a ∧ e₁ a ≤ sSup (e₁ '' T₂) ∧ w = e₂ (f a)} :=
    ⟨a₀, hx₂a₀, ha₀y₂, rfl⟩
  exact le_trans (sInf_le hm₁) (le_sSup hm₂)

/-- `lowerExtension` extends `f` on `e₁ '' Set.univ`. -/
theorem lowerExtension_apply_embed {e₁ : BoundedLatticeHom K C₁} (he₁ : IsCanonicalExtension e₁)
    (e₂ : BoundedLatticeHom L C₂) (f : K → L) (a : K) :
    lowerExtension e₁ e₂ f (e₁ a) = e₂ (f a) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    intro z hz
    obtain ⟨x, y, _, _, hxa, hay, rfl⟩ := hz
    refine sInf_le ?_; exact ⟨a, hxa, hay, rfl⟩
  · have hmem : e₂ (f a) ∈
        {w : C₂ | ∃ b : K, e₁ a ≤ e₁ b ∧ e₁ b ≤ e₁ a ∧ w = e₂ (f b)} :=
      ⟨a, le_rfl, le_rfl, rfl⟩
    refine le_sSup ?_
    refine ⟨e₁ a, e₁ a, mem_filterElements_apply e₁ a, mem_idealElements_apply e₁ a,
      le_rfl, le_rfl, le_antisymm (le_sInf ?_) (sInf_le hmem)⟩
    intro w hw
    obtain ⟨b, h1, h2, rfl⟩ := hw
    have hab : b = a := le_antisymm ((he₁.le_iff_le b a).mp h2) ((he₁.le_iff_le a b).mp h1)
    rw [hab]

/-- `upperExtension` extends `f` on `e₁ '' Set.univ`. -/
theorem upperExtension_apply_embed {e₁ : BoundedLatticeHom K C₁} (he₁ : IsCanonicalExtension e₁)
    (e₂ : BoundedLatticeHom L C₂) (f : K → L) (a : K) :
    upperExtension e₁ e₂ f (e₁ a) = e₂ (f a) := by
  refine le_antisymm ?_ ?_
  · have hmem : e₂ (f a) ∈
        {w : C₂ | ∃ b : K, e₁ a ≤ e₁ b ∧ e₁ b ≤ e₁ a ∧ w = e₂ (f b)} :=
      ⟨a, le_rfl, le_rfl, rfl⟩
    refine sInf_le ?_
    refine ⟨e₁ a, e₁ a, mem_filterElements_apply e₁ a, mem_idealElements_apply e₁ a,
      le_rfl, le_rfl, le_antisymm (le_sSup hmem) (sSup_le ?_)⟩
    intro w hw
    obtain ⟨b, h1, h2, rfl⟩ := hw
    have hab : b = a := le_antisymm ((he₁.le_iff_le b a).mp h2) ((he₁.le_iff_le a b).mp h1)
    rw [hab]
  · refine le_sInf ?_
    intro z hz
    obtain ⟨x, y, _, _, hxa, hay, rfl⟩ := hz
    refine le_sSup ?_; exact ⟨a, hxa, hay, rfl⟩

/-- Simplified formula for `lowerExtension` of a monotone map `f : K → L`. -/
theorem lowerExtension_eq_of_monotone {e₁ : BoundedLatticeHom K C₁} (he₁ : IsCanonicalExtension e₁)
    (e₂ : BoundedLatticeHom L C₂) {f : K → L} (hf : Monotone f) (u : C₁) :
    lowerExtension e₁ e₂ f u =
      sSup {z : C₂ | ∃ x ∈ filterElements e₁, x ≤ u ∧
        z = sInf {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ w = e₂ (f a)}} := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    intro z hz
    obtain ⟨x, y, hx, hy, hxu, huy, rfl⟩ := hz
    have hmem : sInf {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ w = e₂ (f a)} ∈
        {z : C₂ | ∃ x ∈ filterElements e₁, x ≤ u ∧
          z = sInf {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ w = e₂ (f a)}} := ⟨x, hx, hxu, rfl⟩
    refine le_trans ?_ (le_sSup hmem)
    refine le_sInf ?_
    intro w hw
    obtain ⟨b, hxb, rfl⟩ := hw
    obtain ⟨S, hxS⟩ := hx
    obtain ⟨T, hyT⟩ := hy
    have hST : sInf (e₁ '' S) ≤ sSup (e₁ '' T) := hxS ▸ hyT ▸ (hxu.trans huy)
    obtain ⟨S', T', hS'S, hT'T, hfin⟩ := he₁.compact S T hST
    let a : K := S'.inf id ⊓ b
    have hxa : x ≤ e₁ a := by
      rw [map_inf, le_inf_iff]
      refine ⟨?_, hxb⟩
      rw [hxS, ← finset_inf_embed S']
      exact sInf_le_sInf (Set.image_mono hS'S)
    have hay : e₁ a ≤ y := by
      refine (OrderHomClass.mono e₁ (inf_le_left.trans hfin)).trans ?_
      rw [hyT, ← finset_sup_embed T']
      exact sSup_le_sSup (Set.image_mono hT'T)
    have hfa : e₂ (f a) ≤ e₂ (f b) := OrderHomClass.mono e₂ (hf inf_le_right)
    refine (sInf_le ?_).trans hfa
    exact ⟨a, hxa, hay, rfl⟩
  · refine sSup_le ?_
    intro z hz
    obtain ⟨x, hx, hxu, rfl⟩ := hz
    have htop_ideal : (⊤ : C₁) ∈ idealElements e₁ := ⟨({⊤} : Set K), by simp⟩
    have hm : sInf {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ w = e₂ (f a)} ∈
        {z : C₂ | ∃ (x y : C₁), x ∈ filterElements e₁ ∧ y ∈ idealElements e₁ ∧
          x ≤ u ∧ u ≤ y ∧ z = sInf {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ e₁ a ≤ y ∧ w = e₂ (f a)}} := by
      refine ⟨x, ⊤, hx, htop_ideal, hxu, le_top, ?_⟩
      congr 1; ext w; simp
    exact le_sSup hm

/-- Simplified formula for `upperExtension` of a monotone map `f : K → L`. -/
theorem upperExtension_eq_of_monotone {e₁ : BoundedLatticeHom K C₁}
    (he₁ : IsCanonicalExtension e₁) (e₂ : BoundedLatticeHom L C₂) {f : K → L} (hf : Monotone f)
    (u : C₁) :
    upperExtension e₁ e₂ f u =
      sInf {z : C₂ | ∃ y ∈ idealElements e₁, u ≤ y ∧
        z = sSup {w : C₂ | ∃ a : K, e₁ a ≤ y ∧ w = e₂ (f a)}} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    intro z hz
    rcases hz with ⟨y, hy, huy, rfl⟩
    have hbot_filt : (⊥ : C₁) ∈ filterElements e₁ := ⟨({⊥} : Set K), by simp⟩
    have hmem : sSup {w : C₂ | ∃ a : K, ⊥ ≤ e₁ a ∧ e₁ a ≤ y ∧ w = e₂ (f a)} ∈
        {z : C₂ | ∃ (x y : C₁), x ∈ filterElements e₁ ∧ y ∈ idealElements e₁ ∧
          x ≤ u ∧ u ≤ y ∧ z = sSup {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ e₁ a ≤ y ∧ w = e₂ (f a)}} :=
      ⟨⊥, y, hbot_filt, hy, bot_le, huy, rfl⟩
    refine (sInf_le hmem).trans ?_
    refine sSup_le ?_
    intro w hw
    rcases hw with ⟨a, _, hay, rfl⟩
    exact le_sSup ⟨a, hay, rfl⟩
  · refine le_sInf ?_
    intro z hz
    rcases hz with ⟨x, y, hx, hy, hxu, huy, rfl⟩
    have hxy : x ≤ y := hxu.trans huy
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    rw [hS, hT] at hxy
    obtain ⟨S', T', hS'S, hT'T, hfin⟩ := he₁.compact S T hxy
    let b : K := T'.sup id
    have hxb : x ≤ e₁ b := by
      rw [hS]
      refine (sInf_le_sInf (Set.image_mono hS'S)).trans ?_
      rw [finset_inf_embed S']
      exact OrderHomClass.mono e₁ hfin
    have hby : e₁ b ≤ y := by
      rw [hT, ← finset_sup_embed T']
      exact sSup_le_sSup (Set.image_mono hT'T)
    have hmem : sSup {w : C₂ | ∃ a : K, e₁ a ≤ y ∧ w = e₂ (f a)} ∈
        {z : C₂ | ∃ y ∈ idealElements e₁, u ≤ y ∧
          z = sSup {w : C₂ | ∃ a : K, e₁ a ≤ y ∧ w = e₂ (f a)}} := ⟨y, ⟨T, hT⟩, huy, rfl⟩
    refine (sInf_le hmem).trans ?_
    refine sSup_le ?_
    intro w hw
    rcases hw with ⟨a, hay, rfl⟩
    have hfb : e₂ (f a) ≤ e₂ (f (a ⊔ b)) := OrderHomClass.mono e₂ (hf le_sup_left)
    refine hfb.trans (le_sSup ?_)
    refine ⟨a ⊔ b, ?_, ?_, rfl⟩
    · refine hxb.trans ?_
      rw [map_sup]
      exact le_sup_right
    · rw [map_sup]
      exact sup_le hay hby

/-- On filter elements $x \in \mathcal{F}(C_1)$, `lowerExtension` and `upperExtension` of a
monotone map `f` coincide and equal $\bigwedge \{ e_2(f(a)) \mid a \in K,\; x \le e_1(a) \}$. -/
theorem lowerExtension_eq_upperExtension_on_filter {e₁ : BoundedLatticeHom K C₁}
    (he₁ : IsCanonicalExtension e₁) (e₂ : BoundedLatticeHom L C₂) {f : K → L} (hf : Monotone f)
    {x : C₁} (hx : x ∈ filterElements e₁) :
    lowerExtension e₁ e₂ f x = sInf {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ w = e₂ (f a)} ∧
      upperExtension e₁ e₂ f x = sInf {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ w = e₂ (f a)} := by
  have h1 : lowerExtension e₁ e₂ f x = sInf {w : C₂ | ∃ a : K, x ≤ e₁ a ∧ w = e₂ (f a)} := by
    rw [lowerExtension_eq_of_monotone he₁ e₂ hf x]
    refine le_antisymm ?_ (le_sSup ⟨x, hx, le_rfl, rfl⟩)
    refine sSup_le ?_
    intro z hz
    rcases hz with ⟨x', _, hx'x, rfl⟩
    exact sInf_le_sInf fun w ⟨a, hxa, hw⟩ ↦ ⟨a, hx'x.trans hxa, hw⟩
  refine ⟨h1, le_antisymm ?_ (h1 ▸ lowerExtension_le_upperExtension he₁ e₂ f x)⟩
  rw [upperExtension_eq_of_monotone he₁ e₂ hf x]
  refine le_sInf ?_
  intro w hw
  rcases hw with ⟨a, hxa, rfl⟩
  have hy_ideal : e₁ a ∈ idealElements e₁ := ⟨({a} : Set K), by simp⟩
  have hmem : sSup {w : C₂ | ∃ a' : K, e₁ a' ≤ e₁ a ∧ w = e₂ (f a')} ∈
      {z : C₂ | ∃ y ∈ idealElements e₁, x ≤ y ∧
        z = sSup {w : C₂ | ∃ a' : K, e₁ a' ≤ y ∧ w = e₂ (f a')}} :=
    ⟨e₁ a, hy_ideal, hxa, rfl⟩
  refine (sInf_le hmem).trans (sSup_le ?_)
  rintro w ⟨a', ha'a, rfl⟩
  exact OrderHomClass.mono e₂ (hf ((he₁.le_iff_le a' a).mp ha'a))

/-- On ideal elements $y \in \mathcal{I}(C_1)$, `lowerExtension` and `upperExtension` of a
monotone map `f` coincide and equal $\bigvee \{ e_2(f(a)) \mid a \in K,\; e_1(a) \le y \}$. -/
theorem lowerExtension_eq_upperExtension_on_ideal {e₁ : BoundedLatticeHom K C₁}
    (he₁ : IsCanonicalExtension e₁) (e₂ : BoundedLatticeHom L C₂) {f : K → L} (hf : Monotone f)
    {y : C₁} (hy : y ∈ idealElements e₁) :
    lowerExtension e₁ e₂ f y = sSup {w : C₂ | ∃ a : K, e₁ a ≤ y ∧ w = e₂ (f a)} ∧
      upperExtension e₁ e₂ f y = sSup {w : C₂ | ∃ a : K, e₁ a ≤ y ∧ w = e₂ (f a)} := by
  have h2 : upperExtension e₁ e₂ f y = sSup {w : C₂ | ∃ a : K, e₁ a ≤ y ∧ w = e₂ (f a)} := by
    rw [upperExtension_eq_of_monotone he₁ e₂ hf y]
    refine le_antisymm (sInf_le ⟨y, hy, le_rfl, rfl⟩) (le_sInf ?_)
    intro z hz
    rcases hz with ⟨y', _, hyy', rfl⟩
    exact sSup_le_sSup fun w ⟨a, hay, hw⟩ ↦ ⟨a, hay.trans hyy', hw⟩
  refine ⟨le_antisymm (h2 ▸ lowerExtension_le_upperExtension he₁ e₂ f y) ?_, h2⟩
  rw [lowerExtension_eq_of_monotone he₁ e₂ hf y]
  refine sSup_le ?_
  intro w hw
  rcases hw with ⟨a, hay, rfl⟩
  have hx_filt : e₁ a ∈ filterElements e₁ := ⟨({a} : Set K), by simp⟩
  have hmem : sInf {w : C₂ | ∃ a' : K, e₁ a ≤ e₁ a' ∧ w = e₂ (f a')} ∈
      {z : C₂ | ∃ x ∈ filterElements e₁, x ≤ y ∧
        z = sInf {w : C₂ | ∃ a' : K, x ≤ e₁ a' ∧ w = e₂ (f a')}} :=
    ⟨e₁ a, hx_filt, hay, rfl⟩
  refine (le_sInf ?_).trans (le_sSup hmem)
  rintro w ⟨a', haa', rfl⟩
  exact OrderHomClass.mono e₂ (hf ((he₁.le_iff_le a a').mp haa'))

/-- `lowerExtension` of a monotone map simplifies to a supremum over filter elements below `u`. -/
theorem lowerExtension_eq_sSup_filter {e₁ : BoundedLatticeHom K C₁} (he₁ : IsCanonicalExtension e₁)
    (e₂ : BoundedLatticeHom L C₂) {f : K → L} (hf : Monotone f) (u : C₁) :
    lowerExtension e₁ e₂ f u =
      sSup {z : C₂ | ∃ x ∈ filterElements e₁, x ≤ u ∧ z = lowerExtension e₁ e₂ f x} := by
  rw [lowerExtension_eq_of_monotone he₁ e₂ hf u]
  congr 1; ext z
  constructor
  · rintro ⟨x, hx, hxu, rfl⟩
    exact ⟨x, hx, hxu, (lowerExtension_eq_upperExtension_on_filter he₁ e₂ hf hx).1.symm⟩
  · rintro ⟨x, hx, hxu, rfl⟩
    exact ⟨x, hx, hxu, (lowerExtension_eq_upperExtension_on_filter he₁ e₂ hf hx).1⟩

/-- `upperExtension` of a monotone map simplifies to an infimum over ideal elements above `u`. -/
theorem upperExtension_eq_sInf_ideal {e₁ : BoundedLatticeHom K C₁} (he₁ : IsCanonicalExtension e₁)
    (e₂ : BoundedLatticeHom L C₂) {f : K → L} (hf : Monotone f) (u : C₁) :
    upperExtension e₁ e₂ f u =
      sInf {z : C₂ | ∃ y ∈ idealElements e₁, u ≤ y ∧ z = upperExtension e₁ e₂ f y} := by
  rw [upperExtension_eq_of_monotone he₁ e₂ hf u]
  congr 1; ext z
  constructor
  · rintro ⟨y, hy, huy, rfl⟩
    exact ⟨y, hy, huy, (lowerExtension_eq_upperExtension_on_ideal he₁ e₂ hf hy).2.symm⟩
  · rintro ⟨y, hy, huy, rfl⟩
    exact ⟨y, hy, huy, (lowerExtension_eq_upperExtension_on_ideal he₁ e₂ hf hy).2⟩

/-- **Smoothness of normal diamond operators**: if `f : K → L` preserves `⊥` and binary joins
(`⊔`), then `lowerExtension e₁ e₂ f = upperExtension e₁ e₂ f`. -/
theorem lowerExtension_eq_upperExtension_of_diamond {e₁ : BoundedLatticeHom K C₁}
    {e₂ : BoundedLatticeHom L C₂} (he₁ : IsCanonicalExtension e₁)
    (he₂ : IsCanonicalExtension e₂) {f : K → L} (hbot : f ⊥ = ⊥)
    (hsup : ∀ a b : K, f (a ⊔ b) = f a ⊔ f b) :
    lowerExtension e₁ e₂ f = upperExtension e₁ e₂ f := by
  have hf_mono : Monotone f := fun a b hab ↦ by
    have h := hsup a b; rw [sup_eq_right.mpr hab] at h; exact sup_eq_right.mp h.symm
  funext u
  refine le_antisymm (lowerExtension_le_upperExtension he₁ e₂ f u) ?_
  set v : C₂ := lowerExtension e₁ e₂ f u
  rw [he₂.infDense_ideal.eq_sInf v]
  refine le_sInf ?_
  rintro y' ⟨⟨T', rfl⟩, hvy'⟩
  have hvy'_sup : sSup {z : C₂ | ∃ x ∈ filterElements e₁, x ≤ u ∧
      z = lowerExtension e₁ e₂ f x} ≤ sSup (e₂ '' T') := by
    rw [← lowerExtension_eq_sSup_filter he₁ e₂ hf_mono u]
    exact hvy'
  let T : Set K := {a : K | e₂ (f a) ≤ sSup (e₂ '' T')}
  let y : C₁ := sSup (e₁ '' T)
  have hy_ideal : y ∈ idealElements e₁ := ⟨T, rfl⟩
  have huy : u ≤ y := by
    rw [he₁.supDense_filter.eq_sSup u]
    refine sSup_le ?_
    rintro x ⟨⟨S, rfl⟩, hxu⟩
    have hS_filt : sInf (e₁ '' S) ∈ filterElements e₁ := ⟨S, rfl⟩
    have hm_low : lowerExtension e₁ e₂ f (sInf (e₁ '' S)) ∈
        {z : C₂ | ∃ x ∈ filterElements e₁, x ≤ u ∧ z = lowerExtension e₁ e₂ f x} :=
      ⟨sInf (e₁ '' S), hS_filt, hxu, rfl⟩
    have hfx : lowerExtension e₁ e₂ f (sInf (e₁ '' S)) ≤ sSup (e₂ '' T') :=
      (le_sSup hm_low).trans hvy'_sup
    rw [(lowerExtension_eq_upperExtension_on_filter he₁ e₂ hf_mono hS_filt).1] at hfx
    let S_ext : Set L := {b : L | ∃ a : K, sInf (e₁ '' S) ≤ e₁ a ∧ b = f a}
    have hS' : sInf (e₂ '' S_ext) ≤ sSup (e₂ '' T') := by
      convert hfx using 2
      ext w
      constructor
      · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨f a, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨F', T₀, hF'sub, hT₀sub, hfin⟩ := he₂.compact S_ext T' hS'
    have hex : ∀ b ∈ F', ∃ a : K, sInf (e₁ '' S) ≤ e₁ a ∧ f a = b := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := hF'sub (Finset.mem_coe.mpr hb)
      exact ⟨a, ha, rfl⟩
    choose a_of ha_ge ha_eq using hex
    classical
    let a₀ : K := F'.attach.inf fun b ↦ a_of b.1 b.2
    have hSa₀ : sInf (e₁ '' S) ≤ e₁ a₀ := by
      have heq : e₁ a₀ = F'.attach.inf fun b ↦ e₁ (a_of b.1 b.2) := by
        dsimp [a₀]
        induction F'.attach using Finset.induction_on with
        | empty => simp
        | insert b s hb ih =>
          rw [Finset.inf_insert, Finset.inf_insert, map_inf, ih]
      rw [heq]
      exact Finset.le_inf fun b _ ↦ ha_ge b.1 b.2
    have ha₀T : a₀ ∈ T := by
      change e₂ (f a₀) ≤ sSup (e₂ '' T')
      have hfa₀ : f a₀ ≤ F'.inf id := by
        refine Finset.le_inf fun b hb ↦ ?_
        have hle : a₀ ≤ a_of b hb := Finset.inf_le (Finset.mem_attach F' ⟨b, hb⟩)
        exact (hf_mono hle).trans_eq (ha_eq b hb)
      refine (OrderHomClass.mono e₂ (hfa₀.trans hfin)).trans ?_
      rw [← finset_sup_embed T₀]
      exact sSup_le_sSup (Set.image_mono hT₀sub)
    refine hSa₀.trans (le_sSup ?_)
    exact ⟨a₀, ha₀T, rfl⟩
  have hu_le_y : upperExtension e₁ e₂ f u ≤ upperExtension e₁ e₂ f y := by
    rw [upperExtension_eq_sInf_ideal he₁ e₂ hf_mono u]
    refine sInf_le ?_
    exact ⟨y, hy_ideal, huy, rfl⟩
  refine hu_le_y.trans ?_
  rw [(lowerExtension_eq_upperExtension_on_ideal he₁ e₂ hf_mono hy_ideal).2]
  refine sSup_le ?_
  intro w hw
  obtain ⟨a, hay, rfl⟩ := hw
  have ha_le : sInf (e₁ '' {a}) ≤ sSup (e₁ '' T) := by
    rw [Set.image_singleton, sInf_singleton]
    exact hay
  obtain ⟨S₀, T₀, hS₀sub, hT₀sub, hfin⟩ := he₁.compact {a} T ha_le
  have ha_le_sup : a ≤ T₀.sup id :=
    (Finset.le_inf fun x hx ↦ Set.mem_singleton_iff.mp (hS₀sub hx) ▸ le_rfl).trans hfin
  have hsup_f : ∀ F : Finset K, f (F.sup id) ≤ F.sup f := by
    classical
    intro F
    induction F using Finset.induction_on with
    | empty => simp [hbot]
    | insert b t hb ih =>
      rw [Finset.sup_insert, Finset.sup_insert, hsup]
      exact sup_le_sup_left ih (f b)
  have heq : ∀ F : Finset K, e₂ (F.sup f) = F.sup fun b ↦ e₂ (f b) := by
    classical
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert b t hb ih =>
      rw [Finset.sup_insert, Finset.sup_insert, map_sup, ih]
  refine (OrderHomClass.mono e₂ ((hf_mono ha_le_sup).trans (hsup_f T₀))).trans ?_
  rw [heq T₀]
  exact Finset.sup_le fun b hb ↦ hT₀sub hb

private lemma sSup_dualBoundedLatticeHom_image {C : Type*}
    [CompleteLattice C] (e : BoundedLatticeHom L C) (T : Set Lᵒᵈ) :
    sSup (dualBoundedLatticeHom e '' T) = toDual (sInf (e '' (toDual ⁻¹' T))) := by
  apply ofDual.injective
  rw [ofDual_sSup, ofDual_toDual]
  congr 1

private lemma sInf_dualBoundedLatticeHom_image {C : Type*}
    [CompleteLattice C] (e : BoundedLatticeHom L C) (S : Set Lᵒᵈ) :
    sInf (dualBoundedLatticeHom e '' S) = toDual (sSup (e '' (toDual ⁻¹' S))) := by
  apply ofDual.injective
  rw [ofDual_sInf, ofDual_toDual]
  congr 1

private lemma ofDual_lowerExtension_dual (e₁ : BoundedLatticeHom K C₁)
    (e₂ : BoundedLatticeHom L C₂) (f : K → L) (u : C₁) :
    ofDual (lowerExtension (dualBoundedLatticeHom e₁) (dualBoundedLatticeHom e₂)
      (fun a : Kᵒᵈ ↦ toDual (f (ofDual a))) (toDual u)) = upperExtension e₁ e₂ f u := by
  dsimp only [lowerExtension, upperExtension]
  rw [ofDual_sSup (α := C₂)]
  congr 1; ext z
  refine ⟨?_, ?_⟩
  · intro hw
    obtain ⟨x, y, hx, hy, hxu, huy, hweq⟩ := hw
    obtain ⟨T, hyT⟩ := hx
    obtain ⟨S, hxS⟩ := hy
    refine ⟨ofDual y, ofDual x, ⟨toDual ⁻¹' S, ?_⟩, ⟨toDual ⁻¹' T, ?_⟩, huy, hxu, ?_⟩
    · rw [hxS, sSup_dualBoundedLatticeHom_image, ofDual_toDual]
    · rw [hyT, sInf_dualBoundedLatticeHom_image, ofDual_toDual]
    · rw [← toDual_inj, hweq, toDual_sSup (α := C₂)]
      congr 1; ext q
      refine ⟨?_, ?_⟩
      · rintro ⟨a, hxa, hay, hq⟩
        exact ⟨ofDual a, hay, hxa, toDual.injective hq⟩
      · rintro ⟨a, hxa, hay, rfl⟩
        exact ⟨toDual a, hay, hxa, rfl⟩
  · rintro ⟨x, y, ⟨S, hS⟩, ⟨T, hT⟩, hxu, huy, rfl⟩
    subst hS hT
    have hT_filt : toDual (sSup (e₁ '' T)) ∈ filterElements (dualBoundedLatticeHom e₁) := by
      refine ⟨toDual '' T, ofDual.injective ?_⟩
      rw [ofDual_toDual, ofDual_sInf, preimage_dualBoundedLatticeHom_image]
    have hS_ideal : toDual (sInf (e₁ '' S)) ∈ idealElements (dualBoundedLatticeHom e₁) := by
      refine ⟨toDual '' S, ofDual.injective ?_⟩
      rw [ofDual_toDual, ofDual_sSup, preimage_dualBoundedLatticeHom_image]
    let w₀ : C₂ᵒᵈ := toDual (sSup {w : C₂ | ∃ a : K, sInf (e₁ '' S) ≤ e₁ a ∧
      e₁ a ≤ sSup (e₁ '' T) ∧ w = e₂ (f a)})
    have hw₀ : w₀ ∈ {w : C₂ᵒᵈ | ∃ (x y : C₁ᵒᵈ), x ∈ filterElements (dualBoundedLatticeHom e₁) ∧
        y ∈ idealElements (dualBoundedLatticeHom e₁) ∧ x ≤ toDual u ∧ toDual u ≤ y ∧
        w = sInf {w' : C₂ᵒᵈ | ∃ a : Kᵒᵈ, x ≤ dualBoundedLatticeHom e₁ a ∧
          dualBoundedLatticeHom e₁ a ≤ y ∧
          w' = dualBoundedLatticeHom e₂ (toDual (f (ofDual a)))}} := by
      refine ⟨toDual (sSup (e₁ '' T)), toDual (sInf (e₁ '' S)),
        hT_filt, hS_ideal, huy, hxu, ?_⟩
      apply ofDual.injective
      rw [ofDual_sInf (α := C₂)]
      simp only [w₀, dualBoundedLatticeHom, ofDual_toDual]
      congr 1; ext q
      refine ⟨?_, ?_⟩
      · rintro ⟨a, h1, h2, hq⟩
        exact ⟨toDual a, h2, h1, toDual.injective hq⟩
      · rintro ⟨a, h1, h2, rfl⟩
        exact ⟨a, h2, h1, rfl⟩
    exact hw₀

private lemma ofDual_upperExtension_dual (e₁ : BoundedLatticeHom K C₁)
    (e₂ : BoundedLatticeHom L C₂) (f : K → L) (u : C₁) :
    ofDual (upperExtension (dualBoundedLatticeHom e₁) (dualBoundedLatticeHom e₂)
      (fun a : Kᵒᵈ ↦ toDual (f (ofDual a))) (toDual u)) = lowerExtension e₁ e₂ f u := by
  dsimp only [lowerExtension, upperExtension]
  rw [ofDual_sInf (α := C₂)]
  congr 1; ext z
  refine ⟨?_, ?_⟩
  · intro hw
    obtain ⟨x, y, hx, hy, hxu, huy, hweq⟩ := hw
    obtain ⟨T, hyT⟩ := hx
    obtain ⟨S, hxS⟩ := hy
    refine ⟨ofDual y, ofDual x, ⟨toDual ⁻¹' S, ?_⟩, ⟨toDual ⁻¹' T, ?_⟩, huy, hxu, ?_⟩
    · rw [hxS, sSup_dualBoundedLatticeHom_image, ofDual_toDual]
    · rw [hyT, sInf_dualBoundedLatticeHom_image, ofDual_toDual]
    · rw [← toDual_inj, hweq, toDual_sInf (α := C₂)]
      congr 1; ext q
      refine ⟨?_, ?_⟩
      · rintro ⟨a, hxa, hay, hq⟩
        exact ⟨ofDual a, hay, hxa, toDual.injective hq⟩
      · rintro ⟨a, hxa, hay, rfl⟩
        exact ⟨toDual a, hay, hxa, rfl⟩
  · rintro ⟨x, y, ⟨S, hS⟩, ⟨T, hT⟩, hxu, huy, rfl⟩
    subst hS hT
    have hT_filt : toDual (sSup (e₁ '' T)) ∈ filterElements (dualBoundedLatticeHom e₁) := by
      refine ⟨toDual '' T, ofDual.injective ?_⟩
      rw [ofDual_toDual, ofDual_sInf, preimage_dualBoundedLatticeHom_image]
    have hS_ideal : toDual (sInf (e₁ '' S)) ∈ idealElements (dualBoundedLatticeHom e₁) := by
      refine ⟨toDual '' S, ofDual.injective ?_⟩
      rw [ofDual_toDual, ofDual_sSup, preimage_dualBoundedLatticeHom_image]
    let w₀ : C₂ᵒᵈ := toDual (sInf {w : C₂ | ∃ a : K, sInf (e₁ '' S) ≤ e₁ a ∧
      e₁ a ≤ sSup (e₁ '' T) ∧ w = e₂ (f a)})
    have hw₀ : w₀ ∈ {w : C₂ᵒᵈ | ∃ (x y : C₁ᵒᵈ), x ∈ filterElements (dualBoundedLatticeHom e₁) ∧
        y ∈ idealElements (dualBoundedLatticeHom e₁) ∧ x ≤ toDual u ∧ toDual u ≤ y ∧
        w = sSup {w' : C₂ᵒᵈ | ∃ a : Kᵒᵈ, x ≤ dualBoundedLatticeHom e₁ a ∧
          dualBoundedLatticeHom e₁ a ≤ y ∧
          w' = dualBoundedLatticeHom e₂ (toDual (f (ofDual a)))}} := by
      refine ⟨toDual (sSup (e₁ '' T)), toDual (sInf (e₁ '' S)),
        hT_filt, hS_ideal, huy, hxu, ?_⟩
      apply ofDual.injective
      rw [ofDual_sSup (α := C₂)]
      simp only [w₀, dualBoundedLatticeHom, ofDual_toDual]
      congr 1; ext q
      refine ⟨?_, ?_⟩
      · rintro ⟨a, h1, h2, hq⟩
        exact ⟨toDual a, h2, h1, toDual.injective hq⟩
      · rintro ⟨a, h1, h2, rfl⟩
        exact ⟨a, h2, h1, rfl⟩
    exact hw₀

/-- **Smoothness of normal box operators**: if `f : K → L` preserves `⊤` and binary meets (`⊓`),
then `lowerExtension e₁ e₂ f = upperExtension e₁ e₂ f`. -/
theorem lowerExtension_eq_upperExtension_of_box {e₁ : BoundedLatticeHom K C₁}
    {e₂ : BoundedLatticeHom L C₂} (he₁ : IsCanonicalExtension e₁)
    (he₂ : IsCanonicalExtension e₂) {f : K → L} (htop : f ⊤ = ⊤)
    (hinf : ∀ a b : K, f (a ⊓ b) = f a ⊓ f b) :
    lowerExtension e₁ e₂ f = upperExtension e₁ e₂ f := by
  have hsmooth := lowerExtension_eq_upperExtension_of_diamond he₁.dual he₂.dual
    (f := fun a : Kᵒᵈ ↦ toDual (f (ofDual a)))
    (congrArg toDual htop) (fun a b ↦ congrArg toDual (hinf (ofDual a) (ofDual b)))
  funext u
  apply ofDual.injective
  rw [← ofDual_lowerExtension_dual, ← ofDual_upperExtension_dual]
  exact congrArg ofDual (congrFun hsmooth (toDual u)).symm

end MapExtensions

end Papers.arxiv_2003_09975
