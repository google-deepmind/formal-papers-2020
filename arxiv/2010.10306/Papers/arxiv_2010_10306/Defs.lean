module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Combined Algebraic
   Properties in Gaussian and Quaternion Ring", arXiv:2010.10306,
   https://arxiv.org/abs/2010.10306v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2010_10306/README.md.
-/

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.CSet
public import PaperLib.Combinatorics.CentralSet.KernelTransport
public import PaperLib.Combinatorics.CentralSet.StoneCech
public import PaperLib.Combinatorics.IPSet.Basic
public import PaperLib.Combinatorics.Ramsey.CombinatoriallyRich
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup

/-!
# Shared Definitions for Combined Algebraic Properties in Gaussian and Quaternion Rings

This module defines the paper-specific combinatorial and Stone--Čech notions used throughout
Aninda Chakraborty, *Combined Algebraic Properties in Gaussian and Quaternion Ring*
(`arXiv:2010.10306`), stated directly on canonical `Mathlib` and `PaperLib` carriers (`ℕ+`,
`ℤ`, `GaussianInt`, `QuadraticAlgebra ℚ (-1) 0`, `Quaternion ℤ`, `Ultrafilter`,
`Set.IsAddCentralSet`, `Set.IsAddCentralStarSet`, `Set.IsAddJSet`, `Set.IsAddCSet`,
`Set.IsAddCStarSet`, `Set.IsIPStar`).

## Main declarations

- `finiteSums`, `finiteSumsPrefix`, `finiteProducts`, `finiteProductsPrefix`: finite-sum (`FS`)
  and finite-product (`FP`) sets of sequences indexed by `ℕ+`.
- `pairwiseSums`, `pairwiseProducts`: pairwise-sum (`PS`) and pairwise-product (`PP`) sets.
- `IsSumSubsystem`, `IsUnionSubsystem`: sum subsystems and union subsystems of sequences.
- `IsMinimalSeq`, `IsAlmostMinimalSeq`: minimal and almost minimal sequences in discrete
  commutative semigroups.
- `nonemptyListProd`, `allProductsPrefix`, `allProducts`: all products (`AP`) of distinct terms
  in any order for a sequence in a (possibly noncommutative) semigroup.
- `rightMulPreimage`, `twoSidedMulPreimage`: right and two-sided multiplicative preimages
  $A b^{-1}$ and $a^{-1} A b^{-1}$ (complementing `Set.leftPreimageSet` for $a^{-1} A$).
- `gaussianIntToRat`: canonical ring embedding $\mathbb{Z}[i] \hookrightarrow \mathbb{Q}[i]$
  into `QuadraticAlgebra ℚ (-1) 0`.

## Source correspondence

- `main.tex` (`arXiv:2010.10306`):
  - Section 1 (lines 61, 72–76): `finiteSums`, `pairwiseSums`, `pairwiseProducts`.
  - Section 2, Definition 2.1 (lines 137–146): `IsSumSubsystem`.
  - Section 2, Definition 2.3 (lines 160–167): `IsMinimalSeq`.
  - Section 2, Definition 2.10 (lines 260–267): `IsAlmostMinimalSeq`.
  - Section 2, Lemma 2.15 (line 376): `IsUnionSubsystem`.
  - Section 3, Definition 3.3 (lines 648–656): `allProductsPrefix`, `allProducts`.

## Formalization Notes

None in this definitions module. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2010_10306

open scoped PaperLib.UltrafilterSemigroup

/-! ### 1. Finite Sums, Finite Products, and Pairwise Sums/Products -/

section FiniteSumsProducts

/-- The set $FS(\langle x_n \rangle_{n=1}^\infty)$ of all nonempty finite sums of a sequence
`x : ℕ+ → S` in a commutative additive semigroup `S`. -/
def finiteSums {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) : Set S :=
  Set.tailFinsetSums x 1

/-- Definitional unfolding of `finiteSums`. -/
theorem finiteSums_def {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) :
    finiteSums x = Set.tailFinsetSums x 1 := rfl

/-- Membership characterization of `finiteSums` via nonempty finite sums. -/
@[simp, grind =]
theorem mem_finiteSums_iff {S : Type*} [AddCommSemigroup S] {x : ℕ+ → S} {s : S} :
    s ∈ finiteSums x ↔ ∃ (H : Finset ℕ+) (hH : H.Nonempty), H.nonemptyAddSum hH x = s := by
  rw [finiteSums_def, Set.mem_tailFinsetSums_iff]
  exact ⟨fun ⟨H, hH, _, hs⟩ ↦ ⟨H, hH, hs⟩, fun ⟨H, hH, hs⟩ ↦ ⟨H, hH, fun _ _ ↦ one_le, hs⟩⟩

/-- In an `AddCommMonoid`, `s ∈ finiteSums x` iff `s = ∑ t ∈ H, x t` for some nonempty `H`. -/
theorem mem_finiteSums_iff_sum {S : Type*} [AddCommMonoid S] {x : ℕ+ → S} {s : S} :
    s ∈ finiteSums x ↔ ∃ H : Finset ℕ+, H.Nonempty ∧ ∑ t ∈ H, x t = s := by
  rw [mem_finiteSums_iff]
  exact ⟨fun ⟨H, hH, hs⟩ ↦ ⟨H, hH, (Finset.nonemptyAddSum_eq_sum H hH x).symm.trans hs⟩,
    fun ⟨H, hH, hs⟩ ↦ ⟨H, hH, (Finset.nonemptyAddSum_eq_sum H hH x).trans hs⟩⟩

/-- In an `AddCommMonoid`, `s ∈ Set.tailFinsetSums x m` iff `s = ∑ t ∈ H, x t` for some nonempty
`H` whose elements are all at least `m`. -/
theorem mem_tailFinsetSums_iff_sum {S : Type*} [AddCommMonoid S] {x : ℕ+ → S} {m : ℕ+} {s : S} :
    s ∈ Set.tailFinsetSums x m ↔ ∃ H : Finset ℕ+, H.Nonempty ∧ (∀ t ∈ H, m ≤ t) ∧
      ∑ t ∈ H, x t = s := by
  rw [Set.mem_tailFinsetSums_iff]
  exact ⟨fun ⟨H, hH, hm, hs⟩ ↦ ⟨H, hH, hm, (Finset.nonemptyAddSum_eq_sum H hH x).symm.trans hs⟩,
    fun ⟨H, hH, hm, hs⟩ ↦ ⟨H, hH, hm, (Finset.nonemptyAddSum_eq_sum H hH x).trans hs⟩⟩

/-- Every term `x n` belongs to `finiteSums x`. -/
theorem apply_mem_finiteSums {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) (n : ℕ+) :
    x n ∈ finiteSums x :=
  Set.apply_mem_tailFinsetSums x (one_le : 1 ≤ n)

/-- Tail finite sums are contained in `finiteSums x`. -/
theorem tailFinsetSums_subset_finiteSums {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) (m : ℕ+) :
    Set.tailFinsetSums x m ⊆ finiteSums x :=
  Set.tailFinsetSums_anti x (one_le : 1 ≤ m)

/-- The set $FS(\langle x_n \rangle_{n=1}^m)$ of nonempty finite sums using indices at most `m`. -/
def finiteSumsPrefix {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) (m : ℕ+) : Set S :=
  {s : S | ∃ (H : Finset ℕ+) (hH : H.Nonempty), (∀ t ∈ H, t ≤ m) ∧ H.nonemptyAddSum hH x = s}

/-- Definitional unfolding of `finiteSumsPrefix`. -/
theorem finiteSumsPrefix_def {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) (m : ℕ+) :
    finiteSumsPrefix x m =
      {s : S | ∃ (H : Finset ℕ+) (hH : H.Nonempty), (∀ t ∈ H, t ≤ m) ∧
        H.nonemptyAddSum hH x = s} := rfl

/-- Membership characterization of `finiteSumsPrefix`. -/
@[simp, grind =]
theorem mem_finiteSumsPrefix_iff {S : Type*} [AddCommSemigroup S] {x : ℕ+ → S} {m : ℕ+} {s : S} :
    s ∈ finiteSumsPrefix x m ↔
      ∃ (H : Finset ℕ+) (hH : H.Nonempty), (∀ t ∈ H, t ≤ m) ∧ H.nonemptyAddSum hH x = s :=
  Iff.rfl

/-- In an `AddCommMonoid`, `s ∈ finiteSumsPrefix x m` iff `s = ∑ t ∈ H, x t` with `H ⊆ Iic m`. -/
theorem mem_finiteSumsPrefix_iff_sum {S : Type*} [AddCommMonoid S] {x : ℕ+ → S} {m : ℕ+} {s : S} :
    s ∈ finiteSumsPrefix x m ↔
      ∃ H : Finset ℕ+, H.Nonempty ∧ (∀ t ∈ H, t ≤ m) ∧ ∑ t ∈ H, x t = s := by
  rw [mem_finiteSumsPrefix_iff]
  exact ⟨fun ⟨H, hH, hm, hs⟩ ↦ ⟨H, hH, hm, (Finset.nonemptyAddSum_eq_sum H hH x).symm.trans hs⟩,
    fun ⟨H, hH, hm, hs⟩ ↦ ⟨H, hH, hm, (Finset.nonemptyAddSum_eq_sum H hH x).trans hs⟩⟩

private def pnatIicFinset (m : ℕ+) : Finset ℕ+ :=
  (Finset.Icc 1 (m : ℕ)).attach.image fun ⟨n, hn⟩ ↦
    ⟨n, Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hn).1; omega)⟩

private lemma mem_pnatIicFinset {m t : ℕ+} : t ∈ pnatIicFinset m ↔ t ≤ m := by
  constructor
  · intro ht
    rcases Finset.mem_image.mp ht with ⟨⟨n, hn⟩, _, rfl⟩
    exact Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hn).2
  · intro ht
    refine Finset.mem_image.mpr ⟨⟨(t : ℕ), Finset.mem_Icc.mpr ⟨t.pos, ht⟩⟩,
      Finset.mem_attach _ _, PNat.eq rfl⟩

/-- For every `m : ℕ+`, `finiteSumsPrefix x m` is finite. -/
theorem finite_finiteSumsPrefix {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) (m : ℕ+) :
    (finiteSumsPrefix x m).Finite := by
  classical
  let dom : Finset (Finset ℕ+) := (pnatIicFinset m).powerset.filter Finset.Nonempty
  have hne : ∀ H : {H : Finset ℕ+ // H ∈ dom}, H.1.Nonempty := fun H ↦
    (Finset.mem_filter.mp H.2).2
  refine (Set.Finite.image (fun H : {H : Finset ℕ+ // H ∈ dom} ↦
    H.1.nonemptyAddSum (hne H) x) (Set.toFinite Set.univ)).subset ?_
  rintro s ⟨H, hH, hm, rfl⟩
  have hmem : H ∈ dom :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun t ht ↦ mem_pnatIicFinset.mpr (hm t ht), hH⟩
  exact ⟨⟨H, hmem⟩, Set.mem_univ _, rfl⟩

/-- Decomposition of `finiteSums x` at a cutoff `m : ℕ+` into prefix sums, tail sums starting at
`m + 1`, and translates of tail sums by prefix sums. -/
theorem finiteSums_eq_prefix_union_tail {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) (m : ℕ+) :
    finiteSums x = finiteSumsPrefix x m ∪ Set.tailFinsetSums x (m + 1) ∪
      ⋃ t ∈ finiteSumsPrefix x m, (t + ·) '' Set.tailFinsetSums x (m + 1) := by
  classical
  ext s
  constructor
  · intro hs
    rcases mem_finiteSums_iff.mp hs with ⟨H, hH, rfl⟩
    let H₁ := H.filter (· ≤ m)
    let H₂ := H.filter (fun t : ℕ+ ↦ ¬ t ≤ m)
    have hdisj : Disjoint H₁ H₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : H₁ ∪ H₂ = H := Finset.filter_union_filter_not_eq (· ≤ m) H
    have hH₂_ge : ∀ t ∈ H₂, m + 1 ≤ t := fun t ht ↦ by
      have hnot : ¬ t ≤ m := (Finset.mem_filter.mp ht).2
      have hlt : (m : ℕ) < (t : ℕ) := lt_of_not_ge hnot
      exact Subtype.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)
    by_cases h1 : H₁.Nonempty <;> by_cases h2 : H₂.Nonempty
    · right
      refine Set.mem_iUnion₂.mpr ⟨H₁.nonemptyAddSum h1 x,
        ⟨H₁, h1, fun t ht ↦ (Finset.mem_filter.mp ht).2, rfl⟩,
        H₂.nonemptyAddSum h2 x, ⟨H₂, h2, hH₂_ge, rfl⟩, ?_⟩
      dsimp only
      rw [← Finset.nonemptyAddSum_union hdisj h1 h2 (hunion ▸ hH)]
      exact Finset.nonemptyAddSum_congr hunion (fun _ _ ↦ rfl)
    · left; left
      have hH₂_empty : H₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
      have hH₁_eq : H₁ = H := by rw [← hunion, hH₂_empty, Finset.union_empty]
      exact ⟨H₁, h1, fun t ht ↦ (Finset.mem_filter.mp ht).2,
        Finset.nonemptyAddSum_congr hH₁_eq (fun _ _ ↦ rfl)⟩
    · left; right
      have hH₁_empty : H₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
      have hH₂_eq : H₂ = H := by rw [← hunion, hH₁_empty, Finset.empty_union]
      exact ⟨H₂, h2, hH₂_ge, Finset.nonemptyAddSum_congr hH₂_eq (fun _ _ ↦ rfl)⟩
    · exfalso
      obtain ⟨t, ht⟩ := hH
      rw [← hunion, Finset.mem_union] at ht
      rcases ht with ht | ht
      · exact h1 ⟨t, ht⟩
      · exact h2 ⟨t, ht⟩
  · rintro ((⟨H, hH, _, rfl⟩ | ⟨H, hH, _, rfl⟩) | hs)
    · exact mem_finiteSums_iff.mpr ⟨H, hH, rfl⟩
    · exact mem_finiteSums_iff.mpr ⟨H, hH, rfl⟩
    · rcases Set.mem_iUnion₂.mp hs with ⟨t, ⟨H₁, h1, hm1, rfl⟩, r, ⟨H₂, h2, hm2, rfl⟩, rfl⟩
      have hdisj : Disjoint H₁ H₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        have hle : (u : ℕ) ≤ (m : ℕ) := hm1 u hu1
        have hge : (m : ℕ) + 1 ≤ (u : ℕ) := hm2 u hu2
        omega
      refine mem_finiteSums_iff.mpr ⟨H₁ ∪ H₂, h1.mono Finset.subset_union_left, ?_⟩
      exact Finset.nonemptyAddSum_union hdisj h1 h2 _ x

/-- Equivalence between `finiteSums x` and `Hindman.FS` on the shifted `Stream'` `n ↦ x n.succPNat`
in an `AddCommMonoid`. -/
theorem mem_finiteSums_iff_hindman_fs {S : Type*} [AddCommMonoid S] {x : ℕ+ → S} {s : S} :
    s ∈ finiteSums x ↔
      Hindman.FS (show Stream' S from fun n ↦ x n.succPNat) s := by
  rw [mem_finiteSums_iff_sum, Hindman.fs_iff_exists_finsetSum]
  constructor
  · rintro ⟨H, hH, rfl⟩
    let e : ℕ+ ↪ ℕ := ⟨fun n ↦ (n : ℕ) - 1, fun a b h ↦ by
      dsimp only at h; apply PNat.eq; have ha := a.pos; have hb := b.pos; omega⟩
    refine ⟨H.map e, hH.map, ?_⟩
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change x (e n).succPNat = x n
    congr 1; apply PNat.eq; have hn := n.pos; change (n : ℕ) - 1 + 1 = (n : ℕ); omega
  · rintro ⟨H, hH, rfl⟩
    let e : ℕ ↪ ℕ+ := ⟨Nat.succPNat, fun a b h ↦ by
      have : a + 1 = b + 1 := congrArg PNat.val h; omega⟩
    refine ⟨H.map e, hH.map, ?_⟩
    rw [Finset.sum_map]
    rfl

/-- The set $FP(\langle x_n \rangle_{n=1}^\infty)$ of all nonempty finite products of a sequence
`x : ℕ+ → S` in a commutative monoid `S`. -/
def finiteProducts {S : Type*} [CommMonoid S] (x : ℕ+ → S) : Set S :=
  {s : S | ∃ H : Finset ℕ+, H.Nonempty ∧ ∏ t ∈ H, x t = s}

/-- Definitional unfolding of `finiteProducts`. -/
theorem finiteProducts_def {S : Type*} [CommMonoid S] (x : ℕ+ → S) :
    finiteProducts x = {s : S | ∃ H : Finset ℕ+, H.Nonempty ∧ ∏ t ∈ H, x t = s} := rfl

/-- Membership characterization of `finiteProducts`. -/
@[simp, grind =]
theorem mem_finiteProducts_iff {S : Type*} [CommMonoid S] {x : ℕ+ → S} {s : S} :
    s ∈ finiteProducts x ↔ ∃ H : Finset ℕ+, H.Nonempty ∧ ∏ t ∈ H, x t = s := Iff.rfl

/-- The set $FP(\langle x_n \rangle_{n=1}^m)$ of nonempty finite products using indices at most `m`.
-/
def finiteProductsPrefix {S : Type*} [CommMonoid S] (x : ℕ+ → S) (m : ℕ+) : Set S :=
  {s : S | ∃ H : Finset ℕ+, H.Nonempty ∧ (∀ t ∈ H, t ≤ m) ∧ ∏ t ∈ H, x t = s}

/-- Definitional unfolding of `finiteProductsPrefix`. -/
theorem finiteProductsPrefix_def {S : Type*} [CommMonoid S] (x : ℕ+ → S) (m : ℕ+) :
    finiteProductsPrefix x m =
      {s : S | ∃ H : Finset ℕ+, H.Nonempty ∧ (∀ t ∈ H, t ≤ m) ∧ ∏ t ∈ H, x t = s} := rfl

/-- Membership characterization of `finiteProductsPrefix`. -/
@[simp, grind =]
theorem mem_finiteProductsPrefix_iff {S : Type*} [CommMonoid S] {x : ℕ+ → S} {m : ℕ+} {s : S} :
    s ∈ finiteProductsPrefix x m ↔
      ∃ H : Finset ℕ+, H.Nonempty ∧ (∀ t ∈ H, t ≤ m) ∧ ∏ t ∈ H, x t = s := Iff.rfl

/-- For every `m : ℕ+`, `finiteProductsPrefix x m` is finite. -/
theorem finite_finiteProductsPrefix {S : Type*} [CommMonoid S] (x : ℕ+ → S) (m : ℕ+) :
    (finiteProductsPrefix x m).Finite := by
  classical
  let dom : Finset (Finset ℕ+) := (pnatIicFinset m).powerset.filter Finset.Nonempty
  refine (Set.Finite.image (fun H : Finset ℕ+ ↦ ∏ t ∈ H, x t) dom.finite_toSet).subset ?_
  rintro s ⟨H, hH, hm, rfl⟩
  have hmem : H ∈ dom := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun t ht ↦ mem_pnatIicFinset.mpr (hm t ht), hH⟩
  exact ⟨H, Finset.mem_coe.mpr hmem, rfl⟩

/-- The set $PS(\langle x_n \rangle_{n=1}^\infty)$ of pairwise sums `x m + x n` with `m ≠ n`. -/
def pairwiseSums {S : Type*} [Add S] (x : ℕ+ → S) : Set S :=
  {s : S | ∃ m n : ℕ+, m ≠ n ∧ x m + x n = s}

/-- Definitional unfolding of `pairwiseSums`. -/
theorem pairwiseSums_def {S : Type*} [Add S] (x : ℕ+ → S) :
    pairwiseSums x = {s : S | ∃ m n : ℕ+, m ≠ n ∧ x m + x n = s} := rfl

/-- Membership characterization of `pairwiseSums`. -/
@[simp, grind =]
theorem mem_pairwiseSums_iff {S : Type*} [Add S] {x : ℕ+ → S} {s : S} :
    s ∈ pairwiseSums x ↔ ∃ m n : ℕ+, m ≠ n ∧ x m + x n = s := Iff.rfl

/-- The set $PP(\langle x_n \rangle_{n=1}^\infty)$ of pairwise products `x m * x n` with `m ≠ n`. -/
def pairwiseProducts {S : Type*} [Mul S] (x : ℕ+ → S) : Set S :=
  {s : S | ∃ m n : ℕ+, m ≠ n ∧ x m * x n = s}

/-- Definitional unfolding of `pairwiseProducts`. -/
theorem pairwiseProducts_def {S : Type*} [Mul S] (x : ℕ+ → S) :
    pairwiseProducts x = {s : S | ∃ m n : ℕ+, m ≠ n ∧ x m * x n = s} := rfl

/-- Membership characterization of `pairwiseProducts`. -/
@[simp, grind =]
theorem mem_pairwiseProducts_iff {S : Type*} [Mul S] {x : ℕ+ → S} {s : S} :
    s ∈ pairwiseProducts x ↔ ∃ m n : ℕ+, m ≠ n ∧ x m * x n = s := Iff.rfl

end FiniteSumsProducts

/-! ### 2. Sum Subsystems, Union Subsystems, and Minimal / Almost Minimal Sequences -/

section SubsystemsAndMinimalSeqs

/-- A sequence `y : ℕ+ → S` is a *sum subsystem* of `x : ℕ+ → S` if there exists a sequence of
nonempty finite sets `H : ℕ+ → Finset ℕ+` with `max (H n) < min (H (n + 1))` and
`y n = ∑ t ∈ H n, x t` for all `n : ℕ+`. -/
def IsSumSubsystem {S : Type*} [AddCommSemigroup S] (y x : ℕ+ → S) : Prop :=
  ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
    (∀ n, (H n).max' (hH n) < (H (n + 1)).min' (hH (n + 1))) ∧
    ∀ n, y n = (H n).nonemptyAddSum (hH n) x

/-- Definitional unfolding of `IsSumSubsystem`. -/
theorem isSumSubsystem_def {S : Type*} [AddCommSemigroup S] (y x : ℕ+ → S) :
    IsSumSubsystem y x =
      (∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
        (∀ n, (H n).max' (hH n) < (H (n + 1)).min' (hH (n + 1))) ∧
        ∀ n, y n = (H n).nonemptyAddSum (hH n) x) := rfl

/-- Characterization of `IsSumSubsystem` using `∑` in an `AddCommMonoid`. -/
theorem isSumSubsystem_iff_sum {S : Type*} [AddCommMonoid S] {y x : ℕ+ → S} :
    IsSumSubsystem y x ↔
      ∃ (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty),
        (∀ n, (H n).max' (hH n) < (H (n + 1)).min' (hH (n + 1))) ∧
        ∀ n, y n = ∑ t ∈ H n, x t := by
  rw [isSumSubsystem_def]
  refine ⟨fun ⟨H, hH, hlt, hy⟩ ↦ ⟨H, hH, hlt, fun n ↦
      (hy n).trans (Finset.nonemptyAddSum_eq_sum (H n) (hH n) x)⟩,
    fun ⟨H, hH, hlt, hy⟩ ↦ ⟨H, hH, hlt, fun n ↦
      (hy n).trans (Finset.nonemptyAddSum_eq_sum (H n) (hH n) x).symm⟩⟩

/-- If `max (H n) < min (H (n + 1))` for all `n : ℕ+`, then `m < n` implies every element of
`H m` is strictly smaller than every element of `H n`. -/
theorem lt_of_mem_strictlyOrdered_blocks {H : ℕ+ → Finset ℕ+} (hH : ∀ n, (H n).Nonempty)
    (hlt : ∀ n, (H n).max' (hH n) < (H (n + 1)).min' (hH (n + 1)))
    {m n : ℕ+} (hmn : m < n) {a b : ℕ+} (ha : a ∈ H m) (hb : b ∈ H n) : a < b := by
  have hstep : ∀ k : ℕ, ∀ m : ℕ+,
      (H m).max' (hH m) < (H (m + ⟨k + 1, Nat.succ_pos k⟩)).min' (hH _) := by
    intro k
    induction k with
    | zero => exact fun m ↦ hlt m
    | succ k ih =>
      intro m
      have h1 := ih m
      have h2 := Finset.min'_le (H (m + ⟨k + 1, Nat.succ_pos k⟩)) _
        (Finset.max'_mem _ (hH (m + ⟨k + 1, Nat.succ_pos k⟩)))
      have h3 := hlt (m + ⟨k + 1, Nat.succ_pos k⟩)
      have heq : m + ⟨k + 1, Nat.succ_pos k⟩ + 1 = m + ⟨k + 2, Nat.succ_pos _⟩ := by
        apply PNat.eq; change (m : ℕ) + (k + 1) + 1 = (m : ℕ) + (k + 2); omega
      rw [heq] at h3
      exact lt_of_le_of_lt (le_trans (le_of_lt h1) h2) h3
  have hne : m + ⟨(n : ℕ) - (m : ℕ) - 1 + 1, Nat.succ_pos _⟩ = n := by
    apply PNat.eq
    have hlt' : (m : ℕ) < (n : ℕ) := hmn
    change (m : ℕ) + ((n : ℕ) - (m : ℕ) - 1 + 1) = (n : ℕ)
    omega
  have hmax_min := hstep ((n : ℕ) - (m : ℕ) - 1) m
  rw [hne] at hmax_min
  exact lt_of_le_of_lt (Finset.le_max' (H m) a ha) (lt_of_lt_of_le hmax_min (Finset.min'_le _ b hb))

/-- Strictly ordered nonempty blocks are pairwise disjoint. -/
theorem pairwise_disjoint_of_strictlyOrdered_blocks {H : ℕ+ → Finset ℕ+} (hH : ∀ n, (H n).Nonempty)
    (hlt : ∀ n, (H n).max' (hH n) < (H (n + 1)).min' (hH (n + 1))) :
    Pairwise (Function.onFun Disjoint H) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt' | hgt'
  · exact Finset.disjoint_left.mpr fun a ham han ↦
      lt_irrefl a (lt_of_mem_strictlyOrdered_blocks hH hlt hlt' ham han)
  · exact Finset.disjoint_left.mpr fun a ham han ↦
      lt_irrefl a (lt_of_mem_strictlyOrdered_blocks hH hlt hgt' han ham)

/-- A sequence `G : ℕ+ → Finset ℕ+` is a *union subsystem* of `H : ℕ+ → Finset ℕ+` if there exists
a sequence of nonempty finite sets `K : ℕ+ → Finset ℕ+` with `max (K n) < min (K (n + 1))` and
`G n = ⋃ t ∈ K n, H t` for all `n : ℕ+`. -/
def IsUnionSubsystem (G H : ℕ+ → Finset ℕ+) : Prop :=
  ∃ (K : ℕ+ → Finset ℕ+) (hK : ∀ n, (K n).Nonempty),
    (∀ n, (K n).max' (hK n) < (K (n + 1)).min' (hK (n + 1))) ∧
    ∀ n, G n = (K n).biUnion H

/-- Definitional unfolding of `IsUnionSubsystem`. -/
theorem isUnionSubsystem_def (G H : ℕ+ → Finset ℕ+) :
    IsUnionSubsystem G H =
      (∃ (K : ℕ+ → Finset ℕ+) (hK : ∀ n, (K n).Nonempty),
        (∀ n, (K n).max' (hK n) < (K (n + 1)).min' (hK (n + 1))) ∧
        ∀ n, G n = (K n).biUnion H) := rfl

/-- Every block of a union subsystem of nonempty blocks is nonempty. -/
theorem IsUnionSubsystem.nonempty {G H : ℕ+ → Finset ℕ+} (hGH : IsUnionSubsystem G H)
    (hH : ∀ n, (H n).Nonempty) (n : ℕ+) : (G n).Nonempty := by
  obtain ⟨K, hK, _, hG⟩ := hGH
  rw [hG n]
  obtain ⟨t, ht⟩ := hK n
  obtain ⟨u, hu⟩ := hH t
  exact ⟨u, Finset.mem_biUnion.mpr ⟨t, ht, hu⟩⟩

/-- A union subsystem of strictly ordered blocks is again strictly ordered. -/
theorem IsUnionSubsystem.max'_lt_min' {G H : ℕ+ → Finset ℕ+} (hGH : IsUnionSubsystem G H)
    (hH : ∀ n, (H n).Nonempty) (hlt : ∀ n, (H n).max' (hH n) < (H (n + 1)).min' (hH (n + 1)))
    (n : ℕ+) :
    (G n).max' (IsUnionSubsystem.nonempty hGH hH n) <
      (G (n + 1)).min' (IsUnionSubsystem.nonempty hGH hH (n + 1)) := by
  rcases hGH with ⟨K, hK, hKlt, hG⟩
  have hmax_mem : (G n).max' (IsUnionSubsystem.nonempty ⟨K, hK, hKlt, hG⟩ hH n) ∈
      (K n).biUnion H := by
    rw [← hG n]; exact Finset.max'_mem _ _
  have hmin_mem :
      (G (n + 1)).min' (IsUnionSubsystem.nonempty ⟨K, hK, hKlt, hG⟩ hH (n + 1)) ∈
        (K (n + 1)).biUnion H := by
    rw [← hG (n + 1)]; exact Finset.min'_mem _ _
  obtain ⟨t₁, ht₁, ha⟩ := Finset.mem_biUnion.mp hmax_mem
  obtain ⟨t₂, ht₂, hb⟩ := Finset.mem_biUnion.mp hmin_mem
  have ht₁₂ : t₁ < t₂ :=
    lt_of_le_of_lt (Finset.le_max' (K n) t₁ ht₁)
      (lt_of_lt_of_le (hKlt n) (Finset.min'_le (K (n + 1)) t₂ ht₂))
  exact lt_of_mem_strictlyOrdered_blocks hH hlt ht₁₂ ha hb

/-- A sequence `x : ℕ+ → S` in a discrete commutative semigroup `(S, +)` is a *minimal sequence* if
`⋂_{m=1}^∞ cl(FS(⟨x_n⟩_{n=m}^∞)) ∩ K(β S) ≠ ∅`. -/
def IsMinimalSeq {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) : Prop :=
  (Ultrafilter.tailFinsetSumsClosure x ∩ AddSemigroup.minimalIdeal (Ultrafilter S)).Nonempty

/-- Definitional unfolding of `IsMinimalSeq`. -/
theorem isMinimalSeq_def {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) :
    IsMinimalSeq x =
      (Ultrafilter.tailFinsetSumsClosure x ∩
        AddSemigroup.minimalIdeal (Ultrafilter S)).Nonempty := rfl

/-- Characterization of `IsMinimalSeq` via existence of a minimal additive idempotent ultrafilter
containing every tail finite-sum set `Set.tailFinsetSums x m`. -/
theorem isMinimalSeq_iff_exists_minimalIdempotent {S : Type*} [AddCommSemigroup S] {x : ℕ+ → S} :
    IsMinimalSeq x ↔
      ∃ p ∈ Ultrafilter.tailFinsetSumsClosure x, AddSemigroup.IsMinimalIdempotentElem p := by
  refine ⟨fun h ↦ Ultrafilter.exists_minimalIdempotent_mem_tailFinsetSumsClosure x h,
    fun ⟨p, hp, hmin⟩ ↦ ⟨p, hp, (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp
      hmin).1⟩⟩

/-- A sequence `x : ℕ+ → S` in a discrete commutative semigroup `(S, +)` is an *almost minimal
sequence* if `⋂_{m=1}^∞ cl(FS(⟨x_n⟩_{n=m}^∞)) ∩ J(S) ≠ ∅`. -/
def IsAlmostMinimalSeq {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) : Prop :=
  (Ultrafilter.tailFinsetSumsClosure x ∩ Ultrafilter.addJUltrafilters S).Nonempty

/-- Definitional unfolding of `IsAlmostMinimalSeq`. -/
theorem isAlmostMinimalSeq_def {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) :
    IsAlmostMinimalSeq x =
      (Ultrafilter.tailFinsetSumsClosure x ∩ Ultrafilter.addJUltrafilters S).Nonempty := rfl

/-- Every minimal sequence is an almost minimal sequence (since `K(β S) ⊆ J(S)`). -/
theorem IsMinimalSeq.isAlmostMinimalSeq {S : Type*} [AddCommSemigroup S] {x : ℕ+ → S}
    (hx : IsMinimalSeq x) : IsAlmostMinimalSeq x := by
  have : Nonempty S := ⟨x 1⟩
  obtain ⟨p, hpx, hpK⟩ := hx
  exact ⟨p, hpx, Ultrafilter.addMinimalIdeal_subset_addJUltrafilters S hpK⟩

end SubsystemsAndMinimalSeqs

/-! ### 3. All-Order Products `AP` and Multiplicative Preimages -/

section AllProductsAndPreimages

/-- Left-associated product of a nonempty list in an arbitrary semigroup. -/
def nonemptyListProd {S : Type*} [Semigroup S] : (l : List S) → l ≠ [] → S
  | [a], _ => a
  | a :: b :: t, _ => a * nonemptyListProd (b :: t) (List.cons_ne_nil b t)

/-- `nonemptyListProd` on a singleton list. -/
@[simp, grind =]
theorem nonemptyListProd_singleton {S : Type*} [Semigroup S] (a : S) :
    nonemptyListProd [a] (List.cons_ne_nil a []) = a := rfl

/-- `nonemptyListProd` on a list with at least two elements. -/
@[simp, grind =]
theorem nonemptyListProd_cons_cons {S : Type*} [Semigroup S] (a b : S) (t : List S) :
    nonemptyListProd (a :: b :: t) (List.cons_ne_nil a _) =
      a * nonemptyListProd (b :: t) (List.cons_ne_nil b t) := rfl

/-- `nonemptyListProd` respects list concatenation. -/
theorem nonemptyListProd_append {S : Type*} [Semigroup S] :
    ∀ (l₁ : List S) (h₁ : l₁ ≠ []) (l₂ : List S) (h₂ : l₂ ≠ []),
      nonemptyListProd (l₁ ++ l₂) (by simp [h₁]) =
        nonemptyListProd l₁ h₁ * nonemptyListProd l₂ h₂
  | [], h₁, _, _ => absurd rfl h₁
  | [a], _, [], h₂ => absurd rfl h₂
  | [a], _, b :: t, _ => rfl
  | a :: b :: t, _, l₂, h₂ => by
    change a * nonemptyListProd ((b :: t) ++ l₂) _ =
      a * nonemptyListProd (b :: t) (List.cons_ne_nil b t) * nonemptyListProd l₂ h₂
    rw [nonemptyListProd_append (b :: t) (List.cons_ne_nil b t) l₂ h₂, mul_assoc]

/-- In a `Monoid`, `nonemptyListProd l hl` coincides with `l.prod`. -/
theorem nonemptyListProd_eq_prod {S : Type*} [Monoid S] :
    ∀ (l : List S) (hl : l ≠ []), nonemptyListProd l hl = l.prod
  | [], hl => absurd rfl hl
  | [a], _ => by simp
  | a :: b :: t, _ => by
    rw [nonemptyListProd_cons_cons, nonemptyListProd_eq_prod (b :: t) (List.cons_ne_nil b t),
      List.prod_cons]
    rfl

/-- The set $AP(\langle x_n \rangle_{n=1}^k)$ of all products of distinct terms of
`x 1, ..., x k` in any order (without repetitions). -/
def allProductsPrefix {S : Type*} [Semigroup S] (x : ℕ+ → S) (k : ℕ+) : Set S :=
  {s : S | ∃ (l : List ℕ+) (hl : l ≠ []), l.Nodup ∧ (∀ t ∈ l, t ≤ k) ∧
    nonemptyListProd (l.map x) (by simpa using hl) = s}

/-- Definitional unfolding of `allProductsPrefix`. -/
theorem allProductsPrefix_def {S : Type*} [Semigroup S] (x : ℕ+ → S) (k : ℕ+) :
    allProductsPrefix x k =
      {s : S | ∃ (l : List ℕ+) (hl : l ≠ []), l.Nodup ∧ (∀ t ∈ l, t ≤ k) ∧
        nonemptyListProd (l.map x) (by simpa using hl) = s} := rfl

/-- Membership characterization of `allProductsPrefix`. -/
@[simp, grind =]
theorem mem_allProductsPrefix_iff {S : Type*} [Semigroup S] {x : ℕ+ → S} {k : ℕ+} {s : S} :
    s ∈ allProductsPrefix x k ↔
      ∃ (l : List ℕ+) (hl : l ≠ []), l.Nodup ∧ (∀ t ∈ l, t ≤ k) ∧
        nonemptyListProd (l.map x) (by simpa using hl) = s := Iff.rfl

/-- The set $AP(\langle x_n \rangle_{n=1}^\infty)$ of all products of finite nonempty lists of
distinct terms of `x` in any order (without repetitions). -/
def allProducts {S : Type*} [Semigroup S] (x : ℕ+ → S) : Set S :=
  {s : S | ∃ (l : List ℕ+) (hl : l ≠ []), l.Nodup ∧
    nonemptyListProd (l.map x) (by simpa using hl) = s}

/-- Definitional unfolding of `allProducts`. -/
theorem allProducts_def {S : Type*} [Semigroup S] (x : ℕ+ → S) :
    allProducts x =
      {s : S | ∃ (l : List ℕ+) (hl : l ≠ []), l.Nodup ∧
        nonemptyListProd (l.map x) (by simpa using hl) = s} := rfl

/-- Membership characterization of `allProducts`. -/
@[simp, grind =]
theorem mem_allProducts_iff {S : Type*} [Semigroup S] {x : ℕ+ → S} {s : S} :
    s ∈ allProducts x ↔
      ∃ (l : List ℕ+) (hl : l ≠ []), l.Nodup ∧
        nonemptyListProd (l.map x) (by simpa using hl) = s := Iff.rfl

/-- Monotonicity of `allProductsPrefix` in the prefix cutoff `k`. -/
theorem allProductsPrefix_mono {S : Type*} [Semigroup S] (x : ℕ+ → S) {k₁ k₂ : ℕ+}
    (hk : k₁ ≤ k₂) : allProductsPrefix x k₁ ⊆ allProductsPrefix x k₂ := by
  rintro s ⟨l, hl, hnd, hle, rfl⟩
  exact ⟨l, hl, hnd, fun t ht ↦ le_trans (hle t ht) hk, rfl⟩

/-- `allProductsPrefix x k` is contained in `allProducts x`. -/
theorem allProductsPrefix_subset_allProducts {S : Type*} [Semigroup S] (x : ℕ+ → S) (k : ℕ+) :
    allProductsPrefix x k ⊆ allProducts x := by
  rintro s ⟨l, hl, hnd, _, rfl⟩
  exact ⟨l, hl, hnd, rfl⟩

/-- Every single term `x n` with `n ≤ k` lies in `allProductsPrefix x k`. -/
theorem apply_mem_allProductsPrefix {S : Type*} [Semigroup S] (x : ℕ+ → S) {n k : ℕ+}
    (hnk : n ≤ k) : x n ∈ allProductsPrefix x k :=
  ⟨[n], List.cons_ne_nil n [], List.nodup_singleton n,
    fun _ ht ↦ (List.mem_singleton.mp ht) ▸ hnk, rfl⟩

/-- Every single term `x n` lies in `allProducts x`. -/
theorem apply_mem_allProducts {S : Type*} [Semigroup S] (x : ℕ+ → S) (n : ℕ+) :
    x n ∈ allProducts x :=
  allProductsPrefix_subset_allProducts x n (apply_mem_allProductsPrefix x le_rfl)

/-- For every `k : ℕ+`, `allProductsPrefix x k` is finite. -/
theorem finite_allProductsPrefix {S : Type*} [Semigroup S] (x : ℕ+ → S) (k : ℕ+) :
    (allProductsPrefix x k).Finite := by
  classical
  let α := {n : ℕ+ // n ∈ pnatIicFinset k}
  let dom : Set {l : {l : List α // l.Nodup} // l.1 ≠ []} := Set.univ
  have hfin : dom.Finite := Set.toFinite dom
  refine (hfin.image (fun l : {l : {l : List α // l.Nodup} // l.1 ≠ []} ↦
    nonemptyListProd (l.1.1.map (fun a ↦ x a.1)) (by simpa using l.2))).subset ?_
  rintro s ⟨l, hl, hnd, hle, rfl⟩
  let l' : List α := l.attach.map fun ⟨n, hn⟩ ↦ ⟨n, mem_pnatIicFinset.mpr (hle n hn)⟩
  have hl'_map : l'.map Subtype.val = l := by
    simp [l', List.map_map, Function.comp_def]
  have hl'_ne : l' ≠ [] := fun h ↦ hl (by rw [← hl'_map, h]; rfl)
  have hl'_nd : l'.Nodup := List.Nodup.of_map Subtype.val (hl'_map ▸ hnd)
  refine ⟨⟨⟨l', hl'_nd⟩, hl'_ne⟩, Set.mem_univ _, ?_⟩
  have hmap_eq : l'.map (fun a ↦ x a.1) = l.map x := by
    calc l'.map (fun a ↦ x a.1) = (l'.map Subtype.val).map x := (List.map_map).symm
      _ = l.map x := by rw [hl'_map]
  simp [hmap_eq]

private lemma split_at_max {l : List ℕ+} (hl : l ≠ []) (hnd : l.Nodup) :
    ∃ (r : ℕ+) (l₁ l₂ : List ℕ+),
      l = l₁ ++ r :: l₂ ∧ l₁.Nodup ∧ l₂.Nodup ∧
      (∀ t ∈ l₁, t < r) ∧ (∀ t ∈ l₂, t < r) := by
  classical
  have hne : l.toFinset.Nonempty := by
    obtain ⟨a, l', hcons⟩ := List.exists_cons_of_ne_nil hl
    exact ⟨a, List.mem_toFinset.mpr (hcons ▸ List.mem_cons_self)⟩
  let r : ℕ+ := l.toFinset.max' hne
  have hr_mem : r ∈ l := List.mem_toFinset.mp (Finset.max'_mem _ hne)
  have hr_ge : ∀ t ∈ l, t ≤ r := fun t ht ↦ Finset.le_max' _ t (List.mem_toFinset.mpr ht)
  obtain ⟨l₁, l₂, hEq⟩ := List.append_of_mem hr_mem
  have hnd' : (l₁ ++ r :: l₂).Nodup := hEq ▸ hnd
  have hnd_split := List.nodup_append.mp hnd'
  have hr_not_l₁ : r ∉ l₁ := fun h ↦ hnd_split.2.2 r h r List.mem_cons_self rfl
  have hr_not_l₂ : r ∉ l₂ := (List.nodup_cons.mp hnd_split.2.1).1
  refine ⟨r, l₁, l₂, hEq, hnd_split.1, (List.nodup_cons.mp hnd_split.2.1).2, ?_, ?_⟩
  · intro t ht
    exact lt_of_le_of_ne (hr_ge t (hEq.symm ▸ List.mem_append_left _ ht))
      (fun h ↦ hr_not_l₁ (h ▸ ht))
  · intro t ht
    exact lt_of_le_of_ne (hr_ge t (hEq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem r ht)))
      (fun h ↦ hr_not_l₂ (h ▸ ht))

/-- Splitting any element of `allProducts x` at its unique largest index `r`: either `s = x r`, or
`r ≥ 2` and `s` equals `x r * b`, `a * x r`, or `a * x r * b` with `a, b ∈ allProductsPrefix x`
for the predecessor of `r`. -/
theorem mem_allProducts_decomp {S : Type*} [Semigroup S] {x : ℕ+ → S} {s : S}
    (hs : s ∈ allProducts x) :
    (∃ r : ℕ+, s = x r) ∨
    (∃ (r : ℕ+) (hr : 1 < r) (b : S),
      b ∈ allProductsPrefix x ⟨(r : ℕ) - 1, Nat.sub_pos_of_lt hr⟩ ∧ s = x r * b) ∨
    (∃ (r : ℕ+) (hr : 1 < r) (a : S),
      a ∈ allProductsPrefix x ⟨(r : ℕ) - 1, Nat.sub_pos_of_lt hr⟩ ∧ s = a * x r) ∨
    (∃ (r : ℕ+) (hr : 1 < r) (a b : S),
      a ∈ allProductsPrefix x ⟨(r : ℕ) - 1, Nat.sub_pos_of_lt hr⟩ ∧
      b ∈ allProductsPrefix x ⟨(r : ℕ) - 1, Nat.sub_pos_of_lt hr⟩ ∧ s = a * x r * b) := by
  obtain ⟨l, hl, hnd, rfl⟩ := hs
  obtain ⟨r, l₁, l₂, rfl, hnd₁, hnd₂, hlt₁, hlt₂⟩ := split_at_max hl hnd
  have hpred : ∀ t : ℕ+, t < r → 1 < r := fun t ht ↦ lt_of_le_of_lt (one_le : 1 ≤ t) ht
  have hle_pred : ∀ (hr : 1 < r) (t : ℕ+), t < r → t ≤ ⟨(r : ℕ) - 1, Nat.sub_pos_of_lt hr⟩ := by
    intro hr t ht
    have h1 : (t : ℕ) < (r : ℕ) := ht
    exact Subtype.mk_le_mk.mpr (Nat.le_sub_one_of_lt h1)
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => left; exact ⟨r, rfl⟩
    | cons c cs =>
      have hr : 1 < r := hpred c (hlt₂ c List.mem_cons_self)
      right; left
      refine ⟨r, hr, nonemptyListProd ((c :: cs).map x) (by simp),
        ⟨c :: cs, List.cons_ne_nil c cs, hnd₂, fun t ht ↦ hle_pred hr t (hlt₂ t ht), rfl⟩, ?_⟩
      simp [nonemptyListProd_cons_cons]
  | cons a as =>
    have hr : 1 < r := hpred a (hlt₁ a List.mem_cons_self)
    cases l₂ with
    | nil =>
      right; right; left
      refine ⟨r, hr, nonemptyListProd ((a :: as).map x) (by simp),
        ⟨a :: as, List.cons_ne_nil a as, hnd₁, fun t ht ↦ hle_pred hr t (hlt₁ t ht), rfl⟩, ?_⟩
      have hmap : ((a :: as) ++ [r]).map x = (a :: as).map x ++ [x r] := by simp
      simpa [hmap] using
        nonemptyListProd_append ((a :: as).map x) (by simp) [x r] (List.cons_ne_nil (x r) [])
    | cons c cs =>
      right; right; right
      refine ⟨r, hr, nonemptyListProd ((a :: as).map x) (by simp),
        nonemptyListProd ((c :: cs).map x) (by simp),
        ⟨a :: as, List.cons_ne_nil a as, hnd₁, fun t ht ↦ hle_pred hr t (hlt₁ t ht), rfl⟩,
        ⟨c :: cs, List.cons_ne_nil c cs, hnd₂, fun t ht ↦ hle_pred hr t (hlt₂ t ht), rfl⟩, ?_⟩
      have hmap : ((a :: as) ++ r :: c :: cs).map x =
          (a :: as).map x ++ (x r :: (c :: cs).map x) := by simp
      have happ := nonemptyListProd_append ((a :: as).map x) (by simp)
        (x r :: (c :: cs).map x) (List.cons_ne_nil _ _)
      have hcons : nonemptyListProd (x r :: (c :: cs).map x) (List.cons_ne_nil _ _) =
          x r * nonemptyListProd ((c :: cs).map x) (by simp) := rfl
      simpa [hmap, hcons, mul_assoc] using happ

/-- Right multiplicative preimage $A b^{-1} = \{x \in S \mid x b \in A\}$. -/
def rightMulPreimage {S : Type*} [Mul S] (A : Set S) (b : S) : Set S :=
  {x : S | x * b ∈ A}

/-- Definitional unfolding of `rightMulPreimage`. -/
theorem rightMulPreimage_def {S : Type*} [Mul S] (A : Set S) (b : S) :
    rightMulPreimage A b = {x : S | x * b ∈ A} := rfl

/-- Membership characterization of `rightMulPreimage`. -/
@[simp, grind =]
theorem mem_rightMulPreimage_iff {S : Type*} [Mul S] {A : Set S} {b x : S} :
    x ∈ rightMulPreimage A b ↔ x * b ∈ A := Iff.rfl

/-- Two-sided multiplicative preimage $a^{-1} A b^{-1} = \{x \in S \mid a x b \in A\}$. -/
def twoSidedMulPreimage {S : Type*} [Mul S] (a : S) (A : Set S) (b : S) : Set S :=
  {x : S | a * x * b ∈ A}

/-- Definitional unfolding of `twoSidedMulPreimage`. -/
theorem twoSidedMulPreimage_def {S : Type*} [Mul S] (a : S) (A : Set S) (b : S) :
    twoSidedMulPreimage a A b = {x : S | a * x * b ∈ A} := rfl

/-- Membership characterization of `twoSidedMulPreimage`. -/
@[simp, grind =]
theorem mem_twoSidedMulPreimage_iff {S : Type*} [Mul S] {a b x : S} {A : Set S} :
    x ∈ twoSidedMulPreimage a A b ↔ a * x * b ∈ A := Iff.rfl

end AllProductsAndPreimages

/-! ### 4. Canonical Embedding of Gaussian Integers into Gaussian Rationals -/

section GaussianRatEmbedding

/-- Canonical injective ring homomorphism $\mathbb{Z}[i] \hookrightarrow \mathbb{Q}[i]$ into the
canonical `Mathlib` carrier `QuadraticAlgebra ℚ (-1) 0`. -/
def gaussianIntToRat : GaussianInt →+* QuadraticAlgebra ℚ (-1) 0 where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := rfl
  map_mul' z w := by
    ext
    · simp only [Zsqrtd.re_mul, QuadraticAlgebra.re_mul]
      push_cast; ring
    · simp only [Zsqrtd.im_mul, QuadraticAlgebra.im_mul]
      push_cast; ring
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

/-- Definitional unfolding of `gaussianIntToRat`. -/
theorem gaussianIntToRat_def (z : GaussianInt) :
    gaussianIntToRat z = ⟨(z.re : ℚ), (z.im : ℚ)⟩ := rfl

/-- Real part of `gaussianIntToRat z`. -/
@[simp, grind =]
theorem gaussianIntToRat_re (z : GaussianInt) : (gaussianIntToRat z).re = (z.re : ℚ) := rfl

/-- Imaginary part of `gaussianIntToRat z`. -/
@[simp, grind =]
theorem gaussianIntToRat_im (z : GaussianInt) : (gaussianIntToRat z).im = (z.im : ℚ) := rfl

/-- `gaussianIntToRat` is injective. -/
theorem gaussianIntToRat_injective : Function.Injective gaussianIntToRat := by
  intro z w h
  have hre : (z.re : ℚ) = (w.re : ℚ) := congrArg QuadraticAlgebra.re h
  have him : (z.im : ℚ) = (w.im : ℚ) := congrArg QuadraticAlgebra.im h
  exact Zsqrtd.ext (Int.cast_injective hre) (Int.cast_injective him)

/-- Every Gaussian rational $\alpha \in \mathbb{Q}[i]$ admits a nonzero denominator
$z_2 \in \mathbb{Z}[i]$ and numerator $z_1 \in \mathbb{Z}[i]$ with
`gaussianIntToRat z₂ * α = gaussianIntToRat z₁`. -/
theorem exists_gaussianInt_mul_eq (α : QuadraticAlgebra ℚ (-1) 0) :
    ∃ z₁ z₂ : GaussianInt, z₂ ≠ 0 ∧
      gaussianIntToRat z₂ * α = gaussianIntToRat z₁ := by
  let d : ℕ := α.re.den * α.im.den
  have hd_pos : 0 < d := Nat.mul_pos α.re.pos α.im.pos
  let z₂ : GaussianInt := ⟨(d : ℤ), 0⟩
  let z₁ : GaussianInt := ⟨α.re.num * (α.im.den : ℤ), α.im.num * (α.re.den : ℤ)⟩
  refine ⟨z₁, z₂, ?_, ?_⟩
  · intro h
    have hre : (d : ℤ) = 0 := congrArg Zsqrtd.re h
    omega
  · ext
    · simp only [QuadraticAlgebra.re_mul, gaussianIntToRat_re, gaussianIntToRat_im,
        Int.cast_zero, zero_mul, mul_zero, add_zero, z₁, z₂, d]
      push_cast
      rw [← Rat.mul_den_eq_num α.re]
      ring
    · simp only [QuadraticAlgebra.im_mul, gaussianIntToRat_re, gaussianIntToRat_im,
        Int.cast_zero, zero_mul, mul_zero, add_zero, z₁, z₂, d]
      push_cast
      rw [← Rat.mul_den_eq_num α.im]
      ring

end GaussianRatEmbedding

end Papers.arxiv_2010_10306
