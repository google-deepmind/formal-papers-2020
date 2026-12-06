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

public import PaperLib.Logic.NonClassical.EsakiaDuality
public import PaperLib.Order.CompleteLattice.CompletePrime
public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites

import Mathlib.Order.Bounds.OrderIso

/-!
# Priestley Duality and Perfect Distributive Lattices

This module formalizes the Priestley duality and perfect distributive lattice foundations from
the Appendix of `arXiv:2003.09975`:
1. The prime filter spectrum `PrimeSpectrumBDL L` of a bounded distributive lattice `L`, its
   Priestley topology, algebraic representation `L ≃o ClopenUpperSet (PrimeSpectrumBDL L)`,
   spatial Priestley duality `X ≃ₜ PrimeSpectrumBDL (ClopenUpperSet X)` and
   `X ≃o PrimeSpectrumBDL (ClopenUpperSet X)`, and the categorical dual equivalence
   `priestleyDualityEquiv : BDistrCatᵒᵖ ≌ PriestCat`.
2. Completely join- and meet-irreducible elements, the canonical order isomorphism
   `kappaIso : {u : L // CompleteSupIrred u} ≃o {m : L // CompleteInfIrred m}`,
   `IsPerfectDistribLattice`, and Raney's representation
   `raneyOrderIso : L ≃o UpperSet {u : L // CompleteSupIrred u}ᵒᵈ`.

## Main declarations

- `PrimeSpectrumBDL`, `PrimeSpectrumBDL.clopenUpperSetOrderIso`: prime filter spectrum and
  algebraic Priestley representation.
- `evalPrimeSpectrum`, `evalPrimeSpectrumOrderIso`, `evalPrimeSpectrumHomeomorph`,
  `priestleyDualityEquiv`: spatial Priestley duality and categorical dual equivalence.
- `IsPerfectDistribLattice`, `kappaIso`, `raneyOrderIso`: perfect distributive lattices,
  irreducible correspondence, and Raney representation.

## Source correspondence

From `Rogozin.tex` (Appendix):

- Definition .1 / Appendix A.1 (`Rogozin.tex:738-748`): `PriestleySpace`, `ContinuousOrderHom`.
- Theorem .2 / Appendix A.2 (`Rogozin.tex:750-760`): `PrimeSpectrumBDL`,
  `PrimeSpectrumBDL.basicOpen`, `PrimeSpectrumBDL.clopenUpperSetOrderIso`,
  `evalPrimeSpectrumOrderIso`, `evalPrimeSpectrumHomeomorph`, `priestleyDualityEquiv`.
- Definition .3 / Appendix A.3 (`Rogozin.tex:767-780`): `kappaIso`, `IsPerfectDistribLattice`,
  `raneyOrderIso`.
-/

@[expose] public section

namespace Papers.arxiv_2003_09975

open OrderDual Set

private lemma isOpen_preimage_bool {α : Type*} [TopologicalSpace α] {φ : α → Bool}
    (ht : IsOpen {x | φ x = true}) (hf : IsOpen {x | φ x = false}) (u : Set Bool) :
    IsOpen (φ ⁻¹' u) := by
  classical
  have hu : φ ⁻¹' u = (if true ∈ u then {x | φ x = true} else ∅) ∪
      (if false ∈ u then {x | φ x = false} else ∅) := by
    ext x; cases h : φ x <;> simp [h]
  rw [hu]
  exact IsOpen.union (by split_ifs; exacts [ht, isOpen_empty])
    (by split_ifs; exacts [hf, isOpen_empty])

/-! ### Prime Filter Spectrum and Priestley Duality for Bounded Distributive Lattices -/

/-- The prime filter spectrum of a bounded distributive lattice `L`, ordered by inclusion. -/
structure PrimeSpectrumBDL (L : Type*) [DistribLattice L] [BoundedOrder L] where
  /-- The underlying order filter on `L`. -/
  toPFilter : Order.PFilter L
  /-- Primality of `toPFilter`. -/
  isPrime' : toPFilter.IsPrime

namespace PrimeSpectrumBDL

section Basic

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

/-- Automatic `Order.PFilter.IsPrime` instance for `P.toPFilter`. -/
instance instIsPrimeToPFilter (P : PrimeSpectrumBDL L) : P.toPFilter.IsPrime := P.isPrime'

/-- `SetLike` membership of lattice elements in points of `PrimeSpectrumBDL L`. -/
instance instSetLike : SetLike (PrimeSpectrumBDL L) L where
  coe P := P.toPFilter
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `PrimeSpectrumBDL L`. -/
instance instPartialOrder : PartialOrder (PrimeSpectrumBDL L) :=
  PartialOrder.ofSetLike (PrimeSpectrumBDL L)

/-- Two points of `PrimeSpectrumBDL L` are equal iff they contain the same elements of `L`. -/
@[ext] theorem ext {P Q : PrimeSpectrumBDL L} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q :=
  SetLike.ext h

/-- Membership in `⟨F, hF⟩ : PrimeSpectrumBDL L` coincides with membership in `F`. -/
@[simp, grind =] lemma mem_mk_iff {F : Order.PFilter L} {hF : F.IsPrime} {a : L} :
    a ∈ (⟨F, hF⟩ : PrimeSpectrumBDL L) ↔ a ∈ F := Iff.rfl

/-- Membership in `P.toPFilter` coincides with membership in `P`. -/
@[simp, grind =] lemma mem_toPFilter_iff {P : PrimeSpectrumBDL L} {a : L} :
    a ∈ P.toPFilter ↔ a ∈ P := Iff.rfl

/-- Every point of `PrimeSpectrumBDL L` contains `⊤`. -/
@[simp] lemma top_mem (P : PrimeSpectrumBDL L) : (⊤ : L) ∈ P := P.toPFilter.top_mem

/-- No point of `PrimeSpectrumBDL L` contains `⊥`. -/
@[simp] lemma bot_notMem (P : PrimeSpectrumBDL L) : (⊥ : L) ∉ P := P.toPFilter.bot_notMem

/-- A point of `PrimeSpectrumBDL L` contains `a ⊓ b` iff it contains both `a` and `b`. -/
@[simp, grind =] lemma inf_mem_iff {P : PrimeSpectrumBDL L} {a b : L} :
    a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P := P.toPFilter.inf_mem_iff

/-- A point of `PrimeSpectrumBDL L` contains `a ⊔ b` iff it contains `a` or `b`. -/
@[simp, grind =] lemma sup_mem_iff {P : PrimeSpectrumBDL L} {a b : L} :
    a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P := Order.PFilter.sup_mem_iff

/-- Upward closure of membership in a point of `PrimeSpectrumBDL L`. -/
lemma mem_of_le {P : PrimeSpectrumBDL L} {a b : L} (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.toPFilter.mem_of_le hab ha

/-- A point of `PrimeSpectrumBDL L` contains `s.inf f` iff it contains `f i` for all `i ∈ s`. -/
@[simp, grind =] lemma finsetInf_mem_iff {ι : Type*} {s : Finset ι} {f : ι → L}
    {P : PrimeSpectrumBDL L} : s.inf f ∈ P ↔ ∀ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ h => simp [h]

/-- A point of `PrimeSpectrumBDL L` contains `s.sup f` iff it contains `f i` for some `i ∈ s`. -/
@[simp, grind =] lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → L}
    {P : PrimeSpectrumBDL L} : s.sup f ∈ P ↔ ∃ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ h => simp [h]

/-- Prime-filter order reflection on bounded distributive lattices: `a ≤ b` iff every prime
filter containing `a` also contains `b`. -/
theorem le_iff_forall_mem {a b : L} :
    a ≤ b ↔ ∀ P : PrimeSpectrumBDL L, a ∈ P → b ∈ P := by
  refine ⟨fun hab P ha ↦ P.mem_of_le hab ha, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨F, hF, ha, hb⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  exact hb (h ⟨F, hF⟩ ha)

/-- Characteristic indicator map embedding `PrimeSpectrumBDL L` into `L → Bool`. -/
noncomputable def indicator (P : PrimeSpectrumBDL L) (a : L) : Bool := by
  classical exact decide (a ∈ P)

/-- `P.indicator a = true` iff `a ∈ P`. -/
@[simp, grind =] lemma indicator_eq_true_iff {P : PrimeSpectrumBDL L} {a : L} :
    P.indicator a = true ↔ a ∈ P := by classical simp [indicator]

/-- `P.indicator a = false` iff `a ∉ P`. -/
@[simp, grind =] lemma indicator_eq_false_iff {P : PrimeSpectrumBDL L} {a : L} :
    P.indicator a = false ↔ a ∉ P := by classical simp [indicator]

/-- `PrimeSpectrumBDL.indicator` is injective. -/
theorem indicator_injective : Function.Injective (indicator (L := L)) := fun _ _ h ↦
  ext fun a ↦ by rw [← indicator_eq_true_iff, ← indicator_eq_true_iff, h]

/-- The Priestley topology on `PrimeSpectrumBDL L`, induced from `L → Bool` along `indicator`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (PrimeSpectrumBDL L) :=
  TopologicalSpace.induced indicator Pi.topologicalSpace

/-- Subbasic clopen upper set $\varphi(a) = \{P \in \mathrm{PF}(L) \mid a \in P\}$. -/
def basicOpen (a : L) : Set (PrimeSpectrumBDL L) := {P | a ∈ P}

/-- Definitional unfolding of `PrimeSpectrumBDL.basicOpen`. -/
lemma basicOpen_def (a : L) : basicOpen a = {P : PrimeSpectrumBDL L | a ∈ P} := rfl

/-- Membership in `basicOpen a` is equivalent to `a ∈ P`. -/
@[simp, grind =] lemma mem_basicOpen_iff {a : L} {P : PrimeSpectrumBDL L} :
    P ∈ basicOpen a ↔ a ∈ P := Iff.rfl

/-- `basicOpen ⊤` is the whole spectrum. -/
@[simp, grind =] lemma basicOpen_top : basicOpen (⊤ : L) = Set.univ := by ext P; simp

/-- `basicOpen ⊥` is the empty set. -/
@[simp, grind =] lemma basicOpen_bot : basicOpen (⊥ : L) = ∅ := by ext P; simp

/-- `basicOpen` converts binary meets into intersections. -/
@[simp, grind =] lemma basicOpen_inf (a b : L) : basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by
  ext P; simp

/-- `basicOpen` converts binary joins into unions. -/
@[simp, grind =] lemma basicOpen_sup (a b : L) : basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b := by
  ext P; simp

/-- Continuity of `PrimeSpectrumBDL.indicator` with respect to the Priestley topology. -/
theorem continuous_indicator : Continuous (indicator (L := L)) := continuous_induced_dom

/-- Every basic set `basicOpen a` is clopen in `PrimeSpectrumBDL L`. -/
theorem isClopen_basicOpen (a : L) : IsClopen (basicOpen a) := by
  have heq : basicOpen a = indicator ⁻¹' ((fun g : L → Bool ↦ g a) ⁻¹' {true}) := by ext P; simp
  exact heq ▸ (isClopen_discrete {true}).preimage ((continuous_apply a).comp continuous_indicator)

/-- Every basic set `basicOpen a` is upward closed in `PrimeSpectrumBDL L`. -/
theorem isUpperSet_basicOpen (a : L) : IsUpperSet (basicOpen a) := fun _ _ hPQ haP ↦ hPQ haP

/-- The Priestley topology on `PrimeSpectrumBDL L` coincides with the topology generated by the
subbasis $\{\varphi(a), \mathrm{PF}(L) \setminus \varphi(a) \mid a \in L\}$. -/
theorem priestleyTopology_eq_generateFrom :
    (instTopologicalSpace : TopologicalSpace (PrimeSpectrumBDL L)) =
      TopologicalSpace.generateFrom
        ({s | ∃ a : L, s = basicOpen a} ∪ {s | ∃ a : L, s = (basicOpen a)ᶜ}) := by
  let sub : Set (Set (PrimeSpectrumBDL L)) :=
    {s | ∃ a : L, s = basicOpen a} ∪ {s | ∃ a : L, s = (basicOpen a)ᶜ}
  refine le_antisymm (TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_) ?_
  · rintro s (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (isClopen_basicOpen a).isOpen
    · exact (isClopen_basicOpen a).compl.isOpen
  · change TopologicalSpace.generateFrom sub ≤ TopologicalSpace.induced indicator
      (⨅ a : L, TopologicalSpace.induced (fun g : L → Bool ↦ g a) instTopologicalSpaceBool)
    rw [induced_iInf, le_iInf_iff]
    intro a
    rw [induced_compose, TopologicalSpace.le_def]
    intro s hs
    obtain ⟨u, -, rfl⟩ := isOpen_induced_iff.mp hs
    have ht : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : PrimeSpectrumBDL L | ((fun g : L → Bool ↦ g a) ∘ indicator) P = true} := by
      have heq : {P : PrimeSpectrumBDL L | ((fun g : L → Bool ↦ g a) ∘ indicator) P = true} =
          basicOpen a := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)
    have hf : @IsOpen _ (TopologicalSpace.generateFrom sub)
        {P : PrimeSpectrumBDL L | ((fun g : L → Bool ↦ g a) ∘ indicator) P = false} := by
      have heq : {P : PrimeSpectrumBDL L | ((fun g : L → Bool ↦ g a) ∘ indicator) P = false} =
          (basicOpen a)ᶜ := by ext P; simp
      exact heq.symm ▸ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)
    exact @isOpen_preimage_bool _ (TopologicalSpace.generateFrom sub) _ ht hf u

private def indicatorConstraintSet : Set (L → Bool) :=
  {g | g ⊤ = true} ∩ {g | g ⊥ = false} ∩
    (⋂ (a : L) (b : L), {g | g (a ⊓ b) = (g a && g b)}) ∩
    (⋂ (a : L) (b : L), {g | g (a ⊔ b) = (g a || g b)})

private lemma isClosed_indicatorConstraintSet :
    IsClosed (indicatorConstraintSet (L := L)) := by
  have hand : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
  have hor : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
  refine (((isClosed_eq (continuous_apply (⊤ : L)) continuous_const).inter
    (isClosed_eq (continuous_apply (⊥ : L)) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : L → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hand.comp hpair)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : L → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hor.comp hpair)

private lemma range_indicator_eq :
    Set.range (indicator (L := L)) = indicatorConstraintSet (L := L) := by
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    exact ⟨⟨⟨by simp, by simp⟩, Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩,
      Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩
  · rintro ⟨⟨⟨htop, hbot⟩, hinf⟩, hsup⟩
    have hinf' : ∀ a b : L, g (a ⊓ b) = (g a && g b) := fun a b ↦ Set.mem_iInter₂.mp hinf a b
    have hsup' : ∀ a b : L, g (a ⊔ b) = (g a || g b) := fun a b ↦ Set.mem_iInter₂.mp hsup a b
    let F : Order.PFilter L := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : L | g a = true}) ⟨⊤, htop⟩
        (fun a ha b hb ↦ ⟨a ⊓ b, show g (a ⊓ b) = true by rw [hinf', ha, hb]; rfl,
          inf_le_left, inf_le_right⟩)
        (fun {a b} hab ha ↦ show g b = true by
          rw [← congrArg g (sup_eq_right.mpr hab), hsup', ha, Bool.true_or])
    have hPrime : F.IsPrime := ⟨{
      IsLowerSet := fun a b hba ha hb ↦ ha (show g a = true by
        rw [← congrArg g (sup_eq_right.mpr hba), hsup', show g b = true from hb, Bool.true_or])
      Nonempty := ⟨⊥, fun h ↦ Bool.false_ne_true (hbot.symm.trans h)⟩
      Directed := fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦
        ((Bool.or_eq_true (g a) (g b)).mp ((hsup' a b).symm.trans hab)).elim ha hb,
        le_sup_left, le_sup_right⟩ }⟩
    exact ⟨⟨F, hPrime⟩, funext fun a ↦
      Bool.eq_iff_iff.mpr (indicator_eq_true_iff (P := ⟨F, hPrime⟩) (a := a))⟩

/-- `PrimeSpectrumBDL.indicator` is a closed topological embedding into `L → Bool`. -/
theorem isClosedEmbedding_indicator : Topology.IsClosedEmbedding (indicator (L := L)) where
  eq_induced := rfl
  injective := indicator_injective
  isClosed_range := (range_indicator_eq (L := L)) ▸ isClosed_indicatorConstraintSet (L := L)

/-- Tychonoff compactness of `PrimeSpectrumBDL L`. -/
instance instCompactSpace : CompactSpace (PrimeSpectrumBDL L) :=
  isClosedEmbedding_indicator.compactSpace

/-- Hausdorff separation of `PrimeSpectrumBDL L`. -/
instance instT2Space : T2Space (PrimeSpectrumBDL L) := isClosedEmbedding_indicator.t2Space

/-- Priestley separation on `PrimeSpectrumBDL L`. -/
instance instPriestleySpace : PriestleySpace (PrimeSpectrumBDL L) where
  priestley {P Q} hnot := by
    have hex : ∃ a ∈ P, a ∉ Q := by by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨a, haP, haQ⟩ := hex
    exact ⟨basicOpen a, isClopen_basicOpen a, isUpperSet_basicOpen a, haP, haQ⟩

/-- Spectral clopen upper set $\varphi(a) \in \mathrm{ClUp}(\mathrm{PF}(L))$. -/
noncomputable def toClopenUpperSet (a : L) : ClopenUpperSet (PrimeSpectrumBDL L) :=
  ClopenUpperSet.ofIsClopen (basicOpen a) (isClopen_basicOpen a) (isUpperSet_basicOpen a)

/-- Underlying set of `toClopenUpperSet a` is `basicOpen a`. -/
@[simp, grind =] lemma coe_toClopenUpperSet (a : L) :
    (toClopenUpperSet a : Set (PrimeSpectrumBDL L)) = basicOpen a := rfl

/-- Membership characterization for `PrimeSpectrumBDL.toClopenUpperSet a`. -/
@[simp, grind =] lemma mem_toClopenUpperSet_iff {a : L} {P : PrimeSpectrumBDL L} :
    P ∈ toClopenUpperSet a ↔ a ∈ P := Iff.rfl

/-- `PrimeSpectrumBDL.toClopenUpperSet` preserves and reflects the lattice order. -/
@[simp, grind =] theorem toClopenUpperSet_le_iff {a b : L} :
    toClopenUpperSet a ≤ toClopenUpperSet b ↔ a ≤ b :=
  ⟨fun h ↦ le_iff_forall_mem.mpr fun P ha ↦ @h P ha, fun hab _ ha ↦ mem_of_le hab ha⟩

/-- `PrimeSpectrumBDL.toClopenUpperSet` is injective. -/
theorem toClopenUpperSet_injective : Function.Injective (toClopenUpperSet (L := L)) :=
  fun _ _ h ↦ le_antisymm (toClopenUpperSet_le_iff.mp h.le) (toClopenUpperSet_le_iff.mp h.ge)

/-- Surjectivity of `PrimeSpectrumBDL.toClopenUpperSet` onto all clopen upper sets. -/
theorem toClopenUpperSet_surjective : Function.Surjective (toClopenUpperSet (L := L)) := by
  intro U
  let Uc : Set (PrimeSpectrumBDL L) := (U : Set (PrimeSpectrumBDL L))ᶜ
  have hpoint : ∀ p : U, ∃ c : L, p.1 ∈ basicOpen c ∧ basicOpen c ⊆ U := fun p ↦ by
    have hsep : ∀ q : Uc, ∃ a : L, a ∈ p.1 ∧ a ∉ q.1 := fun q ↦ by
      have hnotle : ¬ p.1 ≤ q.1 := fun hpq ↦ q.2 (U.upper hpq p.2)
      by_contra hall; push Not at hall; exact hnotle hall
    choose a ha_mem ha_notMem using hsep
    obtain ⟨s, hs⟩ := U.isClopen.compl.isClosed.isCompact.elim_finite_subcover
      (fun q : Uc ↦ (basicOpen (a q))ᶜ) (fun q ↦ (isClopen_basicOpen (a q)).compl.isOpen)
      (fun Q hQ ↦ Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, ha_notMem ⟨Q, hQ⟩⟩)
    refine ⟨s.inf a, finsetInf_mem_iff.mpr fun q _ ↦ ha_mem q, fun Q hQ ↦ ?_⟩
    by_contra hQU
    obtain ⟨q, hqs, hQa⟩ := Set.mem_iUnion₂.mp (hs hQU)
    exact hQa (finsetInf_mem_iff.mp hQ q hqs)
  choose c hc_mem hc_sub using hpoint
  obtain ⟨t, ht⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun p : U ↦ basicOpen (c p)) (fun p ↦ (isClopen_basicOpen (c p)).isOpen)
    (fun P hP ↦ Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hc_mem ⟨P, hP⟩⟩)
  refine ⟨t.sup c, ?_⟩
  ext P
  simp only [coe_toClopenUpperSet, mem_basicOpen_iff, finsetSup_mem_iff, SetLike.mem_coe]
  exact ⟨fun ⟨p, _, hPc⟩ ↦ hc_sub p hPc, fun hPU ↦ by
    obtain ⟨p, hpt, hPc⟩ := Set.mem_iUnion₂.mp (ht hPU); exact ⟨p, hpt, hPc⟩⟩

variable (L) in
/-- Algebraic Priestley representation: every bounded distributive lattice `L` is order-isomorphic
to `ClopenUpperSet (PrimeSpectrumBDL L)`. -/
noncomputable def clopenUpperSetOrderIso : L ≃o ClopenUpperSet (PrimeSpectrumBDL L) where
  toEquiv := Equiv.ofBijective toClopenUpperSet
    ⟨toClopenUpperSet_injective, toClopenUpperSet_surjective⟩
  map_rel_iff' := toClopenUpperSet_le_iff

/-- Evaluation of `PrimeSpectrumBDL.clopenUpperSetOrderIso L`. -/
@[simp, grind =] lemma clopenUpperSetOrderIso_apply (a : L) :
    clopenUpperSetOrderIso L a = toClopenUpperSet a := rfl

/-- Underlying set of `clopenUpperSetOrderIso L a` is `basicOpen a`. -/
@[simp, grind =] lemma coe_clopenUpperSetOrderIso_apply (a : L) :
    (clopenUpperSetOrderIso L a : Set (PrimeSpectrumBDL L)) = basicOpen a := rfl

end Basic

section Functoriality

variable {L₁ L₂ : Type*} [DistribLattice L₁] [BoundedOrder L₁]
  [DistribLattice L₂] [BoundedOrder L₂]

/-- Contravariant pullback of prime filters along a bounded lattice homomorphism. -/
def comap (f : BoundedLatticeHom L₁ L₂) (P : PrimeSpectrumBDL L₂) : PrimeSpectrumBDL L₁ where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := f ⁻¹' P) ⟨⊤, by simp⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, by
        change f (a ⊓ b) ∈ P
        rw [map_inf, inf_mem_iff]
        exact ⟨ha, hb⟩, inf_le_left, inf_le_right⟩)
      (fun {a b} hab ha ↦ P.mem_of_le (OrderHomClass.mono f hab) ha)
  isPrime' := ⟨{
    IsLowerSet := fun a b hba ha hb ↦ ha (P.mem_of_le (OrderHomClass.mono f hba) hb)
    Nonempty := ⟨⊥, by
      change f ⊥ ∉ P
      rw [map_bot]
      exact P.bot_notMem⟩
    Directed := fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦ by
      change f (a ⊔ b) ∈ P at hab
      rw [map_sup, sup_mem_iff] at hab
      exact hab.elim ha hb, le_sup_left, le_sup_right⟩ }⟩

/-- Membership characterization for `PrimeSpectrumBDL.comap`. -/
@[simp, grind =] lemma mem_comap_iff {f : BoundedLatticeHom L₁ L₂} {P : PrimeSpectrumBDL L₂}
    {a : L₁} : a ∈ comap f P ↔ f a ∈ P := Iff.rfl

/-- Pullback `PrimeSpectrumBDL.comap f` is monotone. -/
theorem monotone_comap (f : BoundedLatticeHom L₁ L₂) : Monotone (comap f) :=
  fun _ _ hPQ _ ha ↦ hPQ ha

/-- Pullback `PrimeSpectrumBDL.comap f` is continuous in the Priestley topologies. -/
theorem continuous_comap (f : BoundedLatticeHom L₁ L₂) : Continuous (comap f) := by
  refine continuous_induced_rng.mpr (continuous_pi fun a : L₁ ↦ ?_)
  have heq : (fun P : PrimeSpectrumBDL L₂ ↦ (comap f P).indicator a) =
      fun P ↦ P.indicator (f a) := by
    ext P
    exact Bool.eq_iff_iff.mpr (by simp)
  change Continuous fun P : PrimeSpectrumBDL L₂ ↦ (comap f P).indicator a
  rw [heq]
  exact (continuous_apply (f a)).comp continuous_indicator

end Functoriality

end PrimeSpectrumBDL

section SpatialPriestley

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [PriestleySpace X]

/-- Point evaluation $\varepsilon_X(x) = \{U \in \mathrm{ClUp}(X) \mid x \in U\}$ sending a point
of a Priestley space to the prime filter of clopen upper sets containing it. -/
def evalPrimeSpectrum (x : X) : PrimeSpectrumBDL (ClopenUpperSet X) where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {U : ClopenUpperSet X | x ∈ U}) ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩) (fun hUV hU ↦ hUV hU)
  isPrime' := ⟨⟨fun _ _ hUV hV hU ↦ hV (hUV hU), ⟨⊥, id⟩,
    fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩⟩⟩

omit [PriestleySpace X] in
/-- Membership characterization for `evalPrimeSpectrum x`. -/
@[simp, grind =] lemma mem_evalPrimeSpectrum_iff {x : X} {U : ClopenUpperSet X} :
    U ∈ evalPrimeSpectrum x ↔ x ∈ U := Iff.rfl

/-- `evalPrimeSpectrum` preserves and reflects the partial order. -/
@[simp, grind =] theorem evalPrimeSpectrum_le_iff {x y : X} :
    evalPrimeSpectrum x ≤ evalPrimeSpectrum y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun hxy _ hxU ↦ ClopenUpperSet.upper _ hxy hxU⟩
  by_contra hnot
  obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le hnot
  exact hyU (@h (ClopenUpperSet.ofIsClopen U hUcl hUup) hxU)

/-- Point evaluation `evalPrimeSpectrum` is injective on any partially ordered Priestley space. -/
theorem evalPrimeSpectrum_injective : Function.Injective (evalPrimeSpectrum (X := X)) :=
  fun _ _ h ↦ le_antisymm (evalPrimeSpectrum_le_iff.mp h.le) (evalPrimeSpectrum_le_iff.mp h.ge)

omit [PriestleySpace X] in
/-- Point evaluation `evalPrimeSpectrum` is continuous into the Priestley topology. -/
theorem continuous_evalPrimeSpectrum : Continuous (evalPrimeSpectrum (X := X)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun U : ClopenUpperSet X ↦ ?_)
  have ht : IsOpen {x : X | (PrimeSpectrumBDL.indicator ∘ evalPrimeSpectrum) x U = true} := by
    convert U.isClopen.isOpen using 1; ext x; simp
  have hf : IsOpen {x : X | (PrimeSpectrumBDL.indicator ∘ evalPrimeSpectrum) x U = false} := by
    convert U.isClopen.compl.isOpen using 1; ext x; simp
  exact continuous_def.mpr fun u _ ↦ isOpen_preimage_bool ht hf u

variable [CompactSpace X]

omit [PriestleySpace X] in
/-- Compactness surjectivity: every prime filter of `ClopenUpperSet X` is realized by point
evaluation `evalPrimeSpectrum x`. -/
theorem evalPrimeSpectrum_surjective : Function.Surjective (evalPrimeSpectrum (X := X)) := by
  intro P
  by_contra hno; push Not at hno
  let Pos := {U : ClopenUpperSet X // U ∈ P}
  let Neg := {V : ClopenUpperSet X // V ∉ P}
  let cover : Pos ⊕ Neg → Set X := Sum.elim (fun u ↦ (u.1 : Set X)ᶜ) (fun v ↦ (v.1 : Set X))
  have hopen : ∀ i : Pos ⊕ Neg, IsOpen (cover i) := by
    rintro (u | v); exacts [u.1.isClopen.compl.isOpen, v.1.isClopen.isOpen]
  have hcov : (Set.univ : Set X) ⊆ ⋃ i : Pos ⊕ Neg, cover i := fun x _ ↦ by
    have hdiff : ∃ W : ClopenUpperSet X, ¬ (x ∈ W ↔ W ∈ P) := by
      by_contra hall; push Not at hall; exact hno x (PrimeSpectrumBDL.ext hall)
    obtain ⟨W, hW⟩ := hdiff
    by_cases hWP : W ∈ P
    · exact Set.mem_iUnion.mpr ⟨Sum.inl ⟨W, hWP⟩, fun hx ↦ hW ⟨fun _ ↦ hWP, fun _ ↦ hx⟩⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨W, hWP⟩,
        Classical.not_not.mp fun hx ↦ hW ⟨fun h ↦ absurd h hx, fun h ↦ absurd h hWP⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover cover hopen hcov
  classical
  let sPos : Finset Pos := t.preimage Sum.inl Sum.inl_injective.injOn
  let sNeg : Finset Neg := t.preimage Sum.inr Sum.inr_injective.injOn
  let U₀ : ClopenUpperSet X := sPos.inf Subtype.val
  let V₀ : ClopenUpperSet X := sNeg.sup Subtype.val
  have hU₀P : U₀ ∈ P := PrimeSpectrumBDL.finsetInf_mem_iff.mpr fun u _ ↦ u.2
  have hV₀P : V₀ ∉ P := fun h ↦ by
    obtain ⟨v, -, hvP⟩ := PrimeSpectrumBDL.finsetSup_mem_iff.mp h; exact v.2 hvP
  have hUV : U₀ ≤ V₀ := fun x hxU₀ ↦ by
    obtain ⟨u | v, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    · exact False.elim (hxi (ClopenUpperSet.mem_finsetInf_iff.mp hxU₀ u
        (Finset.mem_preimage.mpr hit)))
    · exact ClopenUpperSet.mem_finsetSup_iff.mpr ⟨v, Finset.mem_preimage.mpr hit, hxi⟩
  exact hV₀P (P.mem_of_le hUV hU₀P)

variable (X) in
/-- Spatial Priestley duality (order component): every compact partially ordered Priestley space
`X` is order-isomorphic to `PrimeSpectrumBDL (ClopenUpperSet X)`. -/
noncomputable def evalPrimeSpectrumOrderIso : X ≃o PrimeSpectrumBDL (ClopenUpperSet X) where
  toEquiv := Equiv.ofBijective evalPrimeSpectrum
    ⟨evalPrimeSpectrum_injective, evalPrimeSpectrum_surjective⟩
  map_rel_iff' := evalPrimeSpectrum_le_iff

variable (X) in
/-- Spatial Priestley duality (topological component): `evalPrimeSpectrum` is a homeomorphism
from any compact partially ordered Priestley space `X` onto
`PrimeSpectrumBDL (ClopenUpperSet X)`. -/
noncomputable def evalPrimeSpectrumHomeomorph : X ≃ₜ PrimeSpectrumBDL (ClopenUpperSet X) where
  toEquiv := (evalPrimeSpectrumOrderIso X).toEquiv
  continuous_toFun := continuous_evalPrimeSpectrum
  continuous_invFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (evalPrimeSpectrumOrderIso X).toEquiv) continuous_evalPrimeSpectrum

/-- Evaluation of `evalPrimeSpectrumOrderIso X`. -/
@[simp, grind =] lemma evalPrimeSpectrumOrderIso_apply (x : X) :
    evalPrimeSpectrumOrderIso X x = evalPrimeSpectrum x := rfl

/-- Evaluation of `evalPrimeSpectrumHomeomorph X`. -/
@[simp, grind =] lemma evalPrimeSpectrumHomeomorph_apply (x : X) :
    evalPrimeSpectrumHomeomorph X x = evalPrimeSpectrum x := rfl

end SpatialPriestley

/-! ### Category-Level Priestley Duality -/

open CategoryTheory

universe u

/-- Bundled object in the category of bounded distributive lattices. -/
structure BDistrCat : Type (u + 1) where
  /-- Carrier type. -/
  carrier : Type u
  /-- Distributive lattice structure. -/
  [dist : DistribLattice carrier]
  /-- Bounded order structure. -/
  [bnd : BoundedOrder carrier]

instance BDistrCat.instDistribLattice (A : BDistrCat.{u}) : DistribLattice A.carrier := A.dist
instance BDistrCat.instBoundedOrder (A : BDistrCat.{u}) : BoundedOrder A.carrier := A.bnd

instance : Category.{u, u + 1} BDistrCat.{u} where
  Hom A B := BoundedLatticeHom A.carrier B.carrier
  id A := BoundedLatticeHom.id A.carrier
  comp f g := g.comp f

/-- Bundled object in the category of compact partially ordered Priestley spaces. -/
structure PriestCat : Type (u + 1) where
  /-- Carrier type. -/
  carrier : Type u
  /-- Partial order structure. -/
  [ord : PartialOrder carrier]
  /-- Topology structure. -/
  [top : TopologicalSpace carrier]
  /-- Compactness hypothesis. -/
  [comp : CompactSpace carrier]
  /-- Priestley separation hypothesis. -/
  [priest : PriestleySpace carrier]

instance PriestCat.instPartialOrder (X : PriestCat.{u}) : PartialOrder X.carrier := X.ord
instance PriestCat.instTopologicalSpace (X : PriestCat.{u}) : TopologicalSpace X.carrier := X.top
instance PriestCat.instCompactSpace (X : PriestCat.{u}) : CompactSpace X.carrier := X.comp
instance PriestCat.instPriestleySpace (X : PriestCat.{u}) : PriestleySpace X.carrier := X.priest

instance : Category.{u, u + 1} PriestCat.{u} where
  Hom X Y := X.carrier →Co Y.carrier
  id X := ContinuousOrderHom.id X.carrier
  comp f g := g.comp f

/-- Contravariant prime-filter functor `BDistrCatᵒᵖ ⥤ PriestCat`. -/
noncomputable def primeFilterFunctor : BDistrCat.{u}ᵒᵖ ⥤ PriestCat.{u} where
  obj A := ⟨PrimeSpectrumBDL A.unop.carrier⟩
  map f :=
    { toFun := PrimeSpectrumBDL.comap f.unop
      monotone' := PrimeSpectrumBDL.monotone_comap f.unop
      continuous_toFun := PrimeSpectrumBDL.continuous_comap f.unop }

/-- Contravariant clopen-upper-set functor `PriestCat ⥤ BDistrCatᵒᵖ`. -/
def clopenUpperSetFunctor : PriestCat.{u} ⥤ BDistrCat.{u}ᵒᵖ where
  obj X := Opposite.op ⟨ClopenUpperSet X.carrier⟩
  map {X Y} f :=
    let f' : X.carrier →Co Y.carrier := f
    Opposite.op (ClopenUpperSet.comap f')

/-- Bundled lattice isomorphism viewed as a `BoundedLatticeHom`. -/
def orderIsoToBoundedLatticeHom {A B : Type*} [Lattice A] [BoundedOrder A]
    [Lattice B] [BoundedOrder B] (e : A ≃o B) : BoundedLatticeHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e

/-- Priestley duality: contravariant dual equivalence `BDistrCatᵒᵖ ≌ PriestCat` between bounded
distributive lattices and compact partially ordered Priestley spaces. -/
noncomputable def priestleyDualityEquiv : BDistrCat.{u}ᵒᵖ ≌ PriestCat.{u} where
  functor := primeFilterFunctor
  inverse := clopenUpperSetFunctor
  unitIso := NatIso.ofComponents
    (fun A ↦ Iso.op
      { hom := orderIsoToBoundedLatticeHom
          (PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier).symm
        inv := orderIsoToBoundedLatticeHom (PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier)
        hom_inv_id := BoundedLatticeHom.ext fun U ↦
          (PrimeSpectrumBDL.clopenUpperSetOrderIso _).apply_symm_apply U
        inv_hom_id := BoundedLatticeHom.ext fun a ↦
          (PrimeSpectrumBDL.clopenUpperSetOrderIso _).symm_apply_apply a })
    (fun {A B} f ↦ by
      apply Quiver.Hom.unop_inj
      let g : BoundedLatticeHom B.unop.carrier A.unop.carrier := f.unop
      let h : PrimeSpectrumBDL A.unop.carrier →Co PrimeSpectrumBDL B.unop.carrier :=
        primeFilterFunctor.map f
      refine BoundedLatticeHom.ext
        fun (U : ClopenUpperSet (PrimeSpectrumBDL B.unop.carrier)) ↦ ?_
      apply (PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier).injective
      change PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier
        (g ((PrimeSpectrumBDL.clopenUpperSetOrderIso B.unop.carrier).symm U)) =
        PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier
          ((PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier).symm
            (ClopenUpperSet.comap h U))
      rw [(PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier).apply_symm_apply]
      ext P
      change g ((PrimeSpectrumBDL.clopenUpperSetOrderIso B.unop.carrier).symm U) ∈ P ↔
        (PrimeSpectrumBDL.comap g P) ∈ U
      rw [← PrimeSpectrumBDL.mem_comap_iff, ← PrimeSpectrumBDL.mem_toClopenUpperSet_iff,
        ← PrimeSpectrumBDL.clopenUpperSetOrderIso_apply,
        (PrimeSpectrumBDL.clopenUpperSetOrderIso B.unop.carrier).apply_symm_apply])
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom :=
          { toFun := (evalPrimeSpectrumOrderIso X.carrier).symm
            monotone' := (evalPrimeSpectrumOrderIso X.carrier).symm.monotone
            continuous_toFun := (evalPrimeSpectrumHomeomorph X.carrier).symm.continuous }
        inv :=
          { toFun := evalPrimeSpectrum
            monotone' := fun _ _ h ↦ evalPrimeSpectrum_le_iff.mpr h
            continuous_toFun := continuous_evalPrimeSpectrum }
        hom_inv_id := ContinuousOrderHom.ext fun P ↦
          (evalPrimeSpectrumOrderIso X.carrier).apply_symm_apply P
        inv_hom_id := ContinuousOrderHom.ext fun x ↦
          (evalPrimeSpectrumOrderIso X.carrier).symm_apply_apply x })
    (fun {X Y} f ↦ by
      dsimp [primeFilterFunctor, clopenUpperSetFunctor]
      let f' : X.carrier →Co Y.carrier := f
      refine ContinuousOrderHom.ext fun P ↦ ?_
      apply (evalPrimeSpectrumOrderIso Y.carrier).injective
      change (evalPrimeSpectrumOrderIso Y.carrier)
        ((evalPrimeSpectrumOrderIso Y.carrier).symm
          (PrimeSpectrumBDL.comap (ClopenUpperSet.comap f') P)) =
        evalPrimeSpectrum (f' ((evalPrimeSpectrumOrderIso X.carrier).symm P))
      rw [(evalPrimeSpectrumOrderIso Y.carrier).apply_symm_apply]
      ext U
      rw [PrimeSpectrumBDL.mem_comap_iff]
      have hP : (ClopenUpperSet.comap f') U ∈ P ↔
          (ClopenUpperSet.comap f') U ∈
            evalPrimeSpectrum ((evalPrimeSpectrumOrderIso X.carrier).symm P) := by
        rw [← evalPrimeSpectrumOrderIso_apply,
          (evalPrimeSpectrumOrderIso X.carrier).apply_symm_apply]
      exact hP)
  functor_unitIso_comp A := by
    simp only [NatIso.ofComponents_hom_app, primeFilterFunctor, clopenUpperSetFunctor]
    refine ContinuousOrderHom.ext fun (P : PrimeSpectrumBDL A.unop.carrier) ↦ ?_
    apply (evalPrimeSpectrumOrderIso (PrimeSpectrumBDL A.unop.carrier)).injective
    change (evalPrimeSpectrumOrderIso (PrimeSpectrumBDL A.unop.carrier))
      ((evalPrimeSpectrumOrderIso (PrimeSpectrumBDL A.unop.carrier)).symm
        (PrimeSpectrumBDL.comap
          (orderIsoToBoundedLatticeHom
            (PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier).symm) P)) =
      evalPrimeSpectrum P
    rw [(evalPrimeSpectrumOrderIso (PrimeSpectrumBDL A.unop.carrier)).apply_symm_apply]
    ext U
    rw [PrimeSpectrumBDL.mem_comap_iff]
    change (PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier).symm U ∈ P ↔ P ∈ U
    rw [← PrimeSpectrumBDL.mem_toClopenUpperSet_iff,
      ← PrimeSpectrumBDL.clopenUpperSetOrderIso_apply,
      (PrimeSpectrumBDL.clopenUpperSetOrderIso A.unop.carrier).apply_symm_apply]

/-! ### Perfect Distributive Lattices, `κ` Correspondence, and Raney Representation -/

/-- A complete lattice `L` is a **perfect distributive lattice** if it is completely distributive
and its sets of completely join-irreducible and completely meet-irreducible elements are
join-dense and meet-dense respectively. -/
class IsPerfectDistribLattice (L : Type*) extends CompletelyDistribLattice L where
  /-- Completely join-irreducible elements are join-dense in `L`. -/
  supDense_completeSupIrred : IsSupDense {x : L | CompleteSupIrred x}
  /-- Completely meet-irreducible elements are meet-dense in `L`. -/
  infDense_completeInfIrred : IsInfDense {x : L | CompleteInfIrred x}

section PerfectLattice

variable {L : Type*} [IsPerfectDistribLattice L]

/-- Every element `a` of a perfect distributive lattice is the supremum of all completely
join-irreducible elements below `a`. -/
theorem eq_sSup_completeSupIrred (a : L) :
    a = sSup {j : L | CompleteSupIrred j ∧ j ≤ a} := by
  have h := IsPerfectDistribLattice.supDense_completeSupIrred.eq_sSup a
  convert h using 2

/-- Every element `a` of a perfect distributive lattice is the infimum of all completely
meet-irreducible elements above `a`. -/
theorem eq_sInf_completeInfIrred (a : L) :
    a = sInf {m : L | CompleteInfIrred m ∧ a ≤ m} := by
  have h := IsPerfectDistribLattice.infDense_completeInfIrred.eq_sInf a
  convert h using 2

/-- In a perfect distributive lattice, every completely join-irreducible element is completely
join-prime (via Balachandran's theorem). -/
theorem completeSupPrime_of_completeSupIrred {x : L} (hx : CompleteSupIrred x) :
    CompleteSupPrime x :=
  CompleteSupPrime.of_completeSupIrred hx

/-- In a perfect distributive lattice, every completely meet-irreducible element is completely
meet-prime (dual of Balachandran's theorem). -/
theorem completeInfPrime_of_completeInfIrred {m : L} (hm : CompleteInfIrred m) :
    CompleteInfPrime m := by
  intro S hS
  have hEq : m = sInf ((fun s ↦ m ⊔ s) '' S) := by
    calc
      m = m ⊔ sInf S := (sup_eq_left.mpr hS).symm
      _ = ⨅ s ∈ S, m ⊔ s := sup_sInf_eq
      _ = sInf ((fun s ↦ m ⊔ s) '' S) := sInf_image.symm
  obtain ⟨s, hsS, hms⟩ := hm ((fun s ↦ m ⊔ s) '' S) hEq
  exact ⟨s, hsS, sup_eq_left.mp hms⟩

/-- The canonical map $\kappa(u) = \bigvee \{v \in L \mid u \not\le v\}$ sending completely
join-irreducible elements to completely meet-irreducible elements. -/
def kappaFun (u : L) : L := sSup {v : L | ¬ u ≤ v}

/-- Key separation equivalence for `kappaFun`: when `u` is completely join-irreducible,
`a ≤ kappaFun u` holds iff `¬ u ≤ a`. -/
theorem le_kappaFun_iff {u : L} (hu : CompleteSupIrred u) (a : L) :
    a ≤ kappaFun u ↔ ¬ u ≤ a := by
  refine ⟨fun ha hua ↦ ?_, fun hna ↦ le_sSup hna⟩
  have hu_le : u ≤ sSup {v : L | ¬ u ≤ v} := hua.trans ha
  obtain ⟨v, hv, huv⟩ := (completeSupPrime_of_completeSupIrred hu) {v : L | ¬ u ≤ v} hu_le
  exact hv huv

/-- `kappaFun u` is completely meet-irreducible whenever `u` is completely join-irreducible. -/
theorem completeInfIrred_kappaFun {u : L} (hu : CompleteSupIrred u) :
    CompleteInfIrred (kappaFun u) := by
  rw [completeInfIrred_iff_lt_sInf]
  refine lt_of_le_of_ne (le_sInf fun y hy ↦ hy.le) fun heq ↦ ?_
  have hu_not_le : ¬ u ≤ kappaFun u := (le_kappaFun_iff hu (kappaFun u)).mp le_rfl
  have hu_le_sInf : u ≤ sInf {y : L | kappaFun u < y} := by
    refine le_sInf fun y hy ↦ ?_
    by_contra hny
    have hy_le : y ≤ kappaFun u := (le_kappaFun_iff hu y).mpr hny
    exact not_lt_of_ge hy_le hy
  rw [← heq] at hu_le_sInf
  exact hu_not_le hu_le_sInf

/-- Dual map $\kappa^{-1}(m) = \bigwedge \{v \in L \mid v \not\le m\}$ recovering a completely
join-irreducible element from a completely meet-irreducible element. -/
def kappaInvFun (m : L) : L := sInf {v : L | ¬ v ≤ m}

/-- Separation equivalence for `kappaInvFun` on completely meet-irreducible elements. -/
theorem kappaInvFun_le_iff {m : L} (hm : CompleteInfIrred m) (a : L) :
    kappaInvFun m ≤ a ↔ ¬ a ≤ m := by
  refine ⟨fun ha ham ↦ ?_, fun hna ↦ sInf_le hna⟩
  have hle_m : sInf {v : L | ¬ v ≤ m} ≤ m := ha.trans ham
  obtain ⟨v, hv, hvm⟩ := (completeInfPrime_of_completeInfIrred hm) {v : L | ¬ v ≤ m} hle_m
  exact hv hvm

/-- `kappaInvFun m` is completely join-irreducible whenever `m` is completely meet-irreducible. -/
theorem completeSupIrred_kappaInvFun {m : L} (hm : CompleteInfIrred m) :
    CompleteSupIrred (kappaInvFun m) := by
  rw [completeSupIrred_iff_sSup_lt]
  refine lt_of_le_of_ne (sSup_le fun y hy ↦ hy.le) fun heq ↦ ?_
  have hm_not_le : ¬ kappaInvFun m ≤ m := (kappaInvFun_le_iff hm (kappaInvFun m)).mp le_rfl
  have hsSup_le_m : sSup {y : L | y < kappaInvFun m} ≤ m := by
    refine sSup_le fun y hy ↦ ?_
    by_contra hnm
    have hle_y : kappaInvFun m ≤ y := (kappaInvFun_le_iff hm y).mpr hnm
    exact not_lt_of_ge hle_y hy
  rw [heq] at hsSup_le_m
  exact hm_not_le hsSup_le_m

variable (L) in
/-- The canonical order isomorphism $\kappa : J^\infty(L) \simeqo M^\infty(L)$ between
completely join-irreducible and completely meet-irreducible elements of a perfect distributive
lattice. -/
def kappaIso : {u : L // CompleteSupIrred u} ≃o {m : L // CompleteInfIrred m} where
  toFun u := ⟨kappaFun u.1, completeInfIrred_kappaFun u.2⟩
  invFun m := ⟨kappaInvFun m.1, completeSupIrred_kappaInvFun m.2⟩
  left_inv u := by
    ext
    refine le_antisymm ?_ ?_
    · refine sInf_le ?_
      change ¬ u.1 ≤ kappaFun u.1
      exact (le_kappaFun_iff u.2 (kappaFun u.1)).mp le_rfl
    · refine le_sInf fun v hv ↦ ?_
      by_contra huv
      exact hv ((le_kappaFun_iff u.2 v).mpr huv)
  right_inv m := by
    ext
    refine le_antisymm ?_ ?_
    · refine sSup_le fun v hv ↦ ?_
      by_contra hvm
      exact hv ((kappaInvFun_le_iff m.2 v).mpr hvm)
    · refine le_sSup ?_
      change ¬ kappaInvFun m.1 ≤ m.1
      exact (kappaInvFun_le_iff m.2 (kappaInvFun m.1)).mp le_rfl
  map_rel_iff' {u v} := by
    change kappaFun u.1 ≤ kappaFun v.1 ↔ u.1 ≤ v.1
    rw [le_kappaFun_iff v.2, le_kappaFun_iff u.2, Classical.not_not]

/-- Evaluation of `kappaIso`. -/
@[simp, grind =] lemma coe_kappaIso_apply (u : {u : L // CompleteSupIrred u}) :
    (kappaIso L u : L) = kappaFun u.1 := rfl

variable (L) in
/-- Raney representation: every perfect distributive lattice `L` is order-isomorphic to the
lattice of downsets `LowerSet {u : L // CompleteSupIrred u}` of its completely join-irreducible
elements. -/
noncomputable def raneyOrderIso : L ≃o LowerSet {u : L // CompleteSupIrred u} :=
  let e1 : L ≃o LowerSet {p : L | CompleteSupPrime p} :=
    Order.orderIsoLowerSetOfIsSupDenseCompleteSupPrime
      (by
        have hset : {p : L | CompleteSupPrime p} = {j : L | CompleteSupIrred j} := by
          ext p; exact ⟨fun hp ↦ hp.completeSupIrred, completeSupPrime_of_completeSupIrred⟩
        rw [hset]
        exact IsPerfectDistribLattice.supDense_completeSupIrred)
  let e2 : LowerSet {p : L | CompleteSupPrime p} ≃o
      LowerSet {u : L // CompleteSupIrred u} :=
    { toFun := fun I ↦
        ⟨{u : {u : L // CompleteSupIrred u} |
            ⟨u.1, completeSupPrime_of_completeSupIrred u.2⟩ ∈ I},
          fun _ _ hle hu ↦ I.lower hle hu⟩
      invFun := fun J ↦
        ⟨{p : {p : L | CompleteSupPrime p} | ⟨p.1, p.2.completeSupIrred⟩ ∈ J},
          fun _ _ hle hp ↦ J.lower hle hp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := ⟨fun h p hp ↦ @h ⟨p.1, p.2.completeSupIrred⟩ hp,
        fun h u hu ↦ @h ⟨u.1, completeSupPrime_of_completeSupIrred u.2⟩ hu⟩ }
  e1.trans e2

/-- Membership characterization for `raneyOrderIso L a`. -/
@[simp, grind =] lemma mem_raneyOrderIso_iff {a : L}
    {u : {u : L // CompleteSupIrred u}} :
    u ∈ raneyOrderIso L a ↔ u.1 ≤ a := by
  dsimp [raneyOrderIso]
  rfl

end PerfectLattice

end Papers.arxiv_2003_09975
