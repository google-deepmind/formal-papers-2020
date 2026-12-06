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

public import Papers.arxiv_2010_10306.Defs
public import Mathlib.Data.List.TFAE

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combined Additive and Multiplicative Ramsey Properties in Gaussian Integers

This module formalizes Section 2 (from Fact 2.12 through Theorem 2.20) of Aninda Chakraborty,
*Combined Algebraic Properties in Gaussian and Quaternion Ring* (`arXiv:2010.10306`), working on
canonical `Mathlib` and `PaperLib` carriers (`GaussianInt`, `QuadraticAlgebra ℚ (-1) 0`,
`Ultrafilter`, `Set.IsAddCentralSet`, `Set.IsAddCentralStarSet`, `Set.IsAddJSet`, `Set.IsAddCSet`,
`Set.IsAddCStarSet`, `Set.IsIPStar`).

## Main declarations

- `interleaveGaussianInt`, `interleaveGaussianInt_prod_subset_tailFinsetSums`,
  `isAddJSet_prod_gaussianInt_of_isAlmostMinimalSeq`, `isAlmostMinimalSeq_interleaveGaussianInt`,
  `not_isMinimalSeq_interleaveGaussianInt`, `isMinimalSeq_interleaveGaussianInt`: interleaving
  constructions from `ℤ` into `GaussianInt` preserving almost-minimal and minimal sequences.
- `almostMinimalSeq_tfae_gaussianInt`: equivalence between almost minimality, `finiteSums x` being
  an additive `J`-set, and containing an additive idempotent in
  `Ultrafilter.tailFinsetSumsClosure x ∩ Ultrafilter.addJUltrafilters GaussianInt`.
- `isAddSyndeticSet_mul_univ_gaussianInt`, `exists_finset_sum_dvd_gaussianInt`,
  `isIPStar_mul_univ_gaussianInt`: pigeonhole divisibility in finite sums and `IP*` property of
  nonzero principal ideals in `GaussianInt`.
- `exists_unionSubsystem_sum_mem_mul_gaussianInt`,
  `not_exists_unionSubsystem_sum_mem_mul_gaussianInt_of_non_disjoint`,
  `exists_disjoint_finsets_sum_mem_mul_gaussianInt`: repaired union-subsystem divisibility under
  pairwise block disjointness, counterexample without disjointness, and simultaneous block
  extraction for finite families of sequences.
- `mulGaussianRatAddHom`, `gaussianRat_mul_ultrafilter_idempotent`,
  `isAddCentralSet_mul_gaussianInt`, `isAddCentralSet_leftMulPreimage_gaussianInt`,
  `isAddCSet_mul_gaussianInt`, `isAddCSet_leftMulPreimage_gaussianInt`,
  `isAddCentralStarSet_leftMulPreimage_gaussianInt`, `isAddCStarSet_leftMulPreimage_gaussianInt`:
  Gaussian rational scaling of idempotents and scaling invariance of central, `C`, `central*`, and
  `C*` sets in `GaussianInt`.
- `centralStar_minimalSeq_gaussianInt`, `cStar_almostMinimalSeq_gaussianInt`: combined
  `FS ∪ FP ⊆ A` sum-subsystem theorems in `GaussianInt`.
- `exists_nontrivial_gaussianInt_main_witnesses`: intended-domain joint non-vacuity witness
  inhabiting both main theorems simultaneously on `GaussianInt` with a proper `C*` set.

## Source correspondence

- `main.tex` (`arXiv:2010.10306`, Section 2, lines 281–583):
  - Fact 2.12 (lines 281–308): `interleaveGaussianInt`, `interleaveGaussianInt_def`,
    `interleaveGaussianInt_odd`, `interleaveGaussianInt_even`,
    `interleaveGaussianInt_prod_subset_tailFinsetSums`,
    `interleaveGaussianInt_prod_subset_finiteSums`,
    `isAddJSet_prod_gaussianInt_of_isAlmostMinimalSeq`,
    `isAlmostMinimalSeq_interleaveGaussianInt`, `not_isMinimalSeq_interleaveGaussianInt`,
    `isMinimalSeq_interleaveGaussianInt`.
  - Theorem 2.13 (lines 310–349): `almostMinimalSeq_tfae_gaussianInt`.
  - Lemma 2.14 (lines 350–369): `isAddSyndeticSet_mul_univ_gaussianInt`,
    `exists_finset_sum_dvd_gaussianInt`, `isIPStar_mul_univ_gaussianInt`.
  - Lemma 2.15 (lines 372–394, repaired): `exists_unionSubsystem_sum_mem_mul_gaussianInt` and
    counterexample `not_exists_unionSubsystem_sum_mem_mul_gaussianInt_of_non_disjoint`.
  - Lemma 2.16 (lines 395–418): `exists_disjoint_finsets_sum_mem_mul_gaussianInt`.
  - Lemma 2.17 (lines 419–435): `mulGaussianRatAddHom`, `gaussianRat_mul_ultrafilter_idempotent`.
  - Lemma 2.18 (lines 436–483): `isAddCentralSet_mul_gaussianInt`,
    `isAddCentralSet_leftMulPreimage_gaussianInt`, `isAddCSet_mul_gaussianInt`,
    `isAddCSet_leftMulPreimage_gaussianInt`.
  - Lemma 2.19 (lines 484–501): `isAddCentralStarSet_leftMulPreimage_gaussianInt`,
    `isAddCStarSet_leftMulPreimage_gaussianInt`.
  - Theorem 2.20 (lines 502–583): `centralStar_minimalSeq_gaussianInt`,
    `cStar_almostMinimalSeq_gaussianInt`.

## Formalization Notes

- Lemma 2.15 (`main.tex:372-394`) omits pairwise disjointness on the block sequence
  $\langle H_n \rangle_{n=1}^\infty$; `exists_unionSubsystem_sum_mem_mul_gaussianInt` adds
  `Pairwise (Function.onFun Disjoint H)` and
  `not_exists_unionSubsystem_sum_mem_mul_gaussianInt_of_non_disjoint` exhibits a counterexample
  without disjointness. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2010_10306

open scoped PaperLib.UltrafilterSemigroup

/-! ### 1. Interleaving Sequences and Almost Minimal / Minimal Equivalence -/

section InterleaveAndAlmostMinimal

private lemma two_mul_sub_one_coe (k : ℕ+) : ((2 * k - 1 : ℕ+) : ℕ) = 2 * (k : ℕ) - 1 := by
  have hk := k.pos
  have hlt : (1 : ℕ+) < 2 * k := by change 1 < 2 * (k : ℕ); omega
  rw [PNat.sub_coe, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  rfl

private def gaussianIntAddEquiv : ℤ × ℤ ≃+ GaussianInt where
  toFun p := ⟨p.1, p.2⟩
  invFun z := (z.re, z.im)
  left_inv p := by cases p; rfl
  right_inv z := by cases z; rfl
  map_add' p q := rfl

private lemma gaussianIntReHom_sum (H : Finset ℕ+) (f : ℕ+ → GaussianInt) :
    (∑ t ∈ H, f t).re = ∑ t ∈ H, (f t).re :=
  map_sum ({ toFun := Zsqrtd.re, map_zero' := rfl, map_add' := Zsqrtd.re_add } :
    GaussianInt →+ ℤ) f H

private lemma gaussianIntImHom_sum (H : Finset ℕ+) (f : ℕ+ → GaussianInt) :
    (∑ t ∈ H, f t).im = ∑ t ∈ H, (f t).im :=
  map_sum ({ toFun := Zsqrtd.im, map_zero' := rfl, map_add' := Zsqrtd.im_add } :
    GaussianInt →+ ℤ) f H

private lemma isAddJSet_image_addEquiv {S T : Type*} [AddCommSemigroup S] [AddCommSemigroup T]
    (e : S ≃+ T) {A : Set S} (hA : Set.IsAddJSet A) : Set.IsAddJSet (e '' A) := by
  classical
  intro F hF
  let pull : (ℕ+ → T) → (ℕ+ → S) := fun f n ↦ e.symm (f n)
  obtain ⟨a, H, hH, hmem⟩ := hA (F.image pull) (hF.image pull)
  refine ⟨e a, H, hH, fun f hf ↦ ?_⟩
  have hfa : a + H.nonemptyAddSum hH (pull f) ∈ A :=
    hmem (pull f) (Finset.mem_image_of_mem pull hf)
  refine ⟨a + H.nonemptyAddSum hH (pull f), hfa, ?_⟩
  let eHom : S →ₙ+ T := ⟨fun x ↦ e x, fun x y ↦ map_add e x y⟩
  have hmap : e (H.nonemptyAddSum hH (pull f)) = H.nonemptyAddSum hH f := by
    change eHom (H.nonemptyAddSum hH (pull f)) = _
    rw [Finset.map_nonemptyAddSum eHom H hH (pull f)]
    exact Finset.nonemptyAddSum_congr rfl fun t _ ↦ e.apply_symm_apply (f t)
  rw [map_add, hmap]

/-- Interleaving a sequence `x : ℕ+ → ℤ` into `GaussianInt` along odd indices (`x k`) and even
indices (`i * x k`). -/
def interleaveGaussianInt (x : ℕ+ → ℤ) (m : ℕ+) : GaussianInt :=
  if _ : Odd (m : ℕ) then
    ⟨x ⟨((m : ℕ) + 1) / 2, Nat.div_pos (by have := m.pos; omega) (by decide)⟩, 0⟩
  else
    ⟨0, x ⟨(m : ℕ) / 2, by
      have hm := m.pos
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ‹¬ Odd (m : ℕ)›
      omega⟩⟩

/-- Definitional unfolding of `interleaveGaussianInt`. -/
theorem interleaveGaussianInt_def (x : ℕ+ → ℤ) (m : ℕ+) :
    interleaveGaussianInt x m =
      if h : Odd (m : ℕ) then
        ⟨x ⟨((m : ℕ) + 1) / 2, Nat.div_pos (by have := m.pos; omega) (by decide)⟩, 0⟩
      else
        ⟨0, x ⟨(m : ℕ) / 2, by
          have hm := m.pos
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
          omega⟩⟩ := rfl

/-- Evaluation of `interleaveGaussianInt` at odd index `2 * k - 1`. -/
theorem interleaveGaussianInt_odd (x : ℕ+ → ℤ) (k : ℕ+) :
    interleaveGaussianInt x (2 * k - 1) = ⟨x k, 0⟩ := by
  have hodd : Odd ((2 * k - 1 : ℕ+) : ℕ) := by
    rw [two_mul_sub_one_coe]
    refine ⟨(k : ℕ) - 1, ?_⟩
    have hk := k.pos
    omega
  rw [interleaveGaussianInt_def]
  split_ifs
  · congr 2
    apply PNat.eq
    change (((2 * k - 1 : ℕ+) : ℕ) + 1) / 2 = (k : ℕ)
    rw [two_mul_sub_one_coe]
    have hk := k.pos
    omega

/-- Evaluation of `interleaveGaussianInt` at even index `2 * k`. -/
theorem interleaveGaussianInt_even (x : ℕ+ → ℤ) (k : ℕ+) :
    interleaveGaussianInt x (2 * k) = ⟨0, x k⟩ := by
  have hnot : ¬ Odd ((2 * k : ℕ+) : ℕ) := by
    rw [Nat.not_odd_iff_even]
    exact ⟨(k : ℕ), by change 2 * (k : ℕ) = (k : ℕ) + (k : ℕ); omega⟩
  rw [interleaveGaussianInt_def]
  split_ifs
  · congr 2
    apply PNat.eq
    change ((2 * k : ℕ+) : ℕ) / 2 = (k : ℕ)
    rw [PNat.mul_coe]
    change 2 * (k : ℕ) / 2 = (k : ℕ)
    omega

/-- For every threshold `m : ℕ+`, any Gaussian integer whose real and imaginary parts both lie in
`Set.tailFinsetSums x m` belongs to `Set.tailFinsetSums (interleaveGaussianInt x) (2 * m - 1)`. -/
theorem interleaveGaussianInt_prod_subset_tailFinsetSums (x : ℕ+ → ℤ) (m : ℕ+) :
    {z : GaussianInt | z.re ∈ Set.tailFinsetSums x m ∧ z.im ∈ Set.tailFinsetSums x m} ⊆
      Set.tailFinsetSums (interleaveGaussianInt x) (2 * m - 1) := by
  classical
  rintro z ⟨hzre, hzim⟩
  rcases mem_tailFinsetSums_iff_sum.mp hzre with ⟨H₁, hH₁, hm₁, hsum₁⟩
  rcases mem_tailFinsetSums_iff_sum.mp hzim with ⟨H₂, hH₂, hm₂, hsum₂⟩
  let e₁ : ℕ+ ↪ ℕ+ := ⟨fun k ↦ 2 * k - 1, fun {a b} h ↦ PNat.eq <| by
    have hval := congrArg PNat.val h
    change ((2 * a - 1 : ℕ+) : ℕ) = ((2 * b - 1 : ℕ+) : ℕ) at hval
    rw [two_mul_sub_one_coe, two_mul_sub_one_coe] at hval
    have ha := a.pos
    have hb := b.pos
    omega⟩
  let e₂ : ℕ+ ↪ ℕ+ := ⟨fun k ↦ 2 * k, fun {a b} h ↦ PNat.eq <| by
    have hval := congrArg PNat.val h
    change 2 * (a : ℕ) = 2 * (b : ℕ) at hval
    omega⟩
  let K : Finset ℕ+ := H₁.map e₁ ∪ H₂.map e₂
  have hK : K.Nonempty := hH₁.map.mono Finset.subset_union_left
  have hdisj : Disjoint (H₁.map e₁) (H₂.map e₂) := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_map.mp ht₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp ht₂ with ⟨b, _, hab⟩
    have hval := congrArg PNat.val hab
    change 2 * (b : ℕ) = ((2 * a - 1 : ℕ+) : ℕ) at hval
    rw [two_mul_sub_one_coe] at hval
    have ha := a.pos
    omega
  refine mem_tailFinsetSums_iff_sum.mpr ⟨K, hK, fun t ht ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp ht with ht₁ | ht₂
    · rcases Finset.mem_map.mp ht₁ with ⟨k, hk, rfl⟩
      have hmk : (m : ℕ) ≤ (k : ℕ) := hm₁ k hk
      change ((2 * m - 1 : ℕ+) : ℕ) ≤ ((2 * k - 1 : ℕ+) : ℕ)
      rw [two_mul_sub_one_coe, two_mul_sub_one_coe]
      omega
    · rcases Finset.mem_map.mp ht₂ with ⟨k, hk, rfl⟩
      have hmk : (m : ℕ) ≤ (k : ℕ) := hm₂ k hk
      change ((2 * m - 1 : ℕ+) : ℕ) ≤ 2 * (k : ℕ)
      rw [two_mul_sub_one_coe]
      omega
  · rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    have hs₁ : ∑ k ∈ H₁, interleaveGaussianInt x (e₁ k) = ⟨z.re, 0⟩ := by
      ext
      · rw [gaussianIntReHom_sum, ← hsum₁]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (interleaveGaussianInt x (2 * k - 1)).re = x k
        rw [interleaveGaussianInt_odd]
      · rw [gaussianIntImHom_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        change (interleaveGaussianInt x (2 * k - 1)).im = 0
        rw [interleaveGaussianInt_odd]
    have hs₂ : ∑ k ∈ H₂, interleaveGaussianInt x (e₂ k) = ⟨0, z.im⟩ := by
      ext
      · rw [gaussianIntReHom_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        change (interleaveGaussianInt x (2 * k)).re = 0
        rw [interleaveGaussianInt_even]
      · rw [gaussianIntImHom_sum, ← hsum₂]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (interleaveGaussianInt x (2 * k)).im = x k
        rw [interleaveGaussianInt_even]
    rw [hs₁, hs₂]
    ext <;> simp

/-- Specialization of `interleaveGaussianInt_prod_subset_tailFinsetSums` at `m = 1`:
`finiteSums x × finiteSums x` is contained in `finiteSums (interleaveGaussianInt x)`. -/
theorem interleaveGaussianInt_prod_subset_finiteSums (x : ℕ+ → ℤ) :
    {z : GaussianInt | z.re ∈ finiteSums x ∧ z.im ∈ finiteSums x} ⊆
      finiteSums (interleaveGaussianInt x) := by
  have hsub : (2 * (1 : ℕ+) - 1 : ℕ+) = 1 := PNat.eq (by rw [two_mul_sub_one_coe]; simp)
  simpa only [finiteSums_def, hsub] using interleaveGaussianInt_prod_subset_tailFinsetSums x 1

/-- If `x : ℕ+ → ℤ` is almost minimal, then `finiteSums x × finiteSums x` viewed inside
`GaussianInt` is an additive `J`-set. -/
theorem isAddJSet_prod_gaussianInt_of_isAlmostMinimalSeq {x : ℕ+ → ℤ}
    (hx : IsAlmostMinimalSeq x) :
    Set.IsAddJSet {z : GaussianInt | z.re ∈ finiteSums x ∧ z.im ∈ finiteSums x} := by
  obtain ⟨p, hpx, hpJ⟩ := hx
  have hfs_j : Set.IsAddJSet (finiteSums x) :=
    hpJ (finiteSums x) (Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hpx 1)
  have himg : gaussianIntAddEquiv '' (finiteSums x ×ˢ finiteSums x) =
      {z : GaussianInt | z.re ∈ finiteSums x ∧ z.im ∈ finiteSums x} := by
    ext z
    simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, gaussianIntAddEquiv,
      Equiv.coe_fn_mk, AddEquiv.coe_mk]
    exact ⟨fun ⟨p, hp, hpz⟩ ↦ hpz ▸ hp, fun hz ↦ ⟨(z.re, z.im), hz, by cases z; rfl⟩⟩
  rw [← himg]
  exact isAddJSet_image_addEquiv gaussianIntAddEquiv (hfs_j.prod hfs_j)

private lemma isAlmostMinimalSeq_of_isAddJSet_finiteSums_gaussianInt (x : ℕ+ → GaussianInt)
    (hx : Set.IsAddJSet (finiteSums x)) :
    ∃ p ∈ Ultrafilter.tailFinsetSumsClosure x ∩ Ultrafilter.addJUltrafilters GaussianInt,
      p + p = p := by
  obtain ⟨p₀, hp₀J, hp₀_fs⟩ := Set.isAddJSet_iff_exists_mem_addJUltrafilters.mp hx
  have hx₀ : ∃ x₀ : GaussianInt, ∀ n : ℕ+, (n : ℕ) • x₀ ≠ 0 := ⟨1, fun n h ↦ by
    have hre := congrArg Zsqrtd.re h
    simp only [Zsqrtd.re_zero] at hre
    have hns : ((n : ℕ) • (1 : GaussianInt)).re = (n : ℤ) := by
      simp [nsmul_eq_mul]
    rw [hns] at hre
    exact n.ne_zero (Int.natCast_eq_zero.mp hre)⟩
  have hp₀_rem : p₀ ∈ Ultrafilter.remainderSet GaussianInt :=
    Ultrafilter.addJUltrafilters_subset_remainderSet hx₀ hp₀J
  have htail_j : ∀ m : ℕ+, Set.IsAddJSet (Set.tailFinsetSums x m) := by
    intro m
    by_cases hm1 : m = 1
    · subst hm1; exact hx
    · obtain ⟨m₀, rfl⟩ := PNat.exists_eq_succ_of_ne_one hm1
      have hdecomp := finiteSums_eq_prefix_union_tail x m₀
      rw [hdecomp] at hp₀_fs
      rcases Ultrafilter.union_mem_iff.mp hp₀_fs with hpref_tail | htrans
      · rcases Ultrafilter.union_mem_iff.mp hpref_tail with hpref | htail
        · exact False.elim
            (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp₀_rem _
              (finite_finiteSumsPrefix x m₀) hpref)
        · exact hp₀J _ htail
      · obtain ⟨t, _, hmem_img⟩ :=
          (Ultrafilter.finite_biUnion_mem_iff (finite_finiteSumsPrefix x m₀)).mp htrans
        exact (Set.isAddJSet_image_add_left_iff t).mp (hp₀J _ hmem_img)
  let C : ℕ → Set (Ultrafilter GaussianInt) := fun n ↦
    {q : Ultrafilter GaussianInt | Set.tailFinsetSums x ⟨n + 1, Nat.succ_pos n⟩ ∈ q} ∩
      Ultrafilter.addJUltrafilters GaussianInt
  have hC_anti : ∀ n : ℕ, C (n + 1) ⊆ C n := fun n q hq ↦
    ⟨Filter.mem_of_superset hq.1 (Set.tailFinsetSums_anti x (Nat.le_succ _)), hq.2⟩
  have hC_ne : ∀ n : ℕ, (C n).Nonempty := fun n ↦
    Set.isAddJSet_iff_inter_addJUltrafilters_nonempty.mp (htail_j ⟨n + 1, Nat.succ_pos n⟩)
  have hC_closed : ∀ n : ℕ, IsClosed (C n) := fun n ↦
    (ultrafilter_isClosed_basic (Set.tailFinsetSums x ⟨n + 1, Nat.succ_pos n⟩)).inter
      (Ultrafilter.isClosed_addJUltrafilters GaussianInt)
  have hInter_ne : (⋂ n : ℕ, C n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hC_anti hC_ne
      (hC_closed 0).isCompact hC_closed
  let T : Set (Ultrafilter GaussianInt) :=
    Ultrafilter.tailFinsetSumsClosure x ∩ Ultrafilter.addJUltrafilters GaussianInt
  have hInter_eq : (⋂ n : ℕ, C n) = T := by
    ext q
    simp only [Set.mem_iInter, C, T, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Ultrafilter.mem_tailFinsetSumsClosure_iff]
    refine ⟨fun h ↦ ⟨fun m ↦ ?_, (h 0).2⟩, fun ⟨hq_tail, hqJ⟩ n ↦ ⟨hq_tail _, hqJ⟩⟩
    have hm_eq : m = ⟨((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ := PNat.eq <| by
      change (m : ℕ) = ((m : ℕ) - 1) + 1
      have := m.pos
      omega
    exact hm_eq ▸ (h ((m : ℕ) - 1)).1
  have hT_ne : T.Nonempty := hInter_eq ▸ hInter_ne
  have hT_closed : IsClosed T :=
    (Ultrafilter.isClosed_tailFinsetSumsClosure x).inter
      (Ultrafilter.isClosed_addJUltrafilters GaussianInt)
  have hT_add : ∀ p ∈ T, ∀ q ∈ T, p + q ∈ T := fun p hp q hq ↦
    ⟨Ultrafilter.tailFinsetSumsClosure_add_mem x hp.1 hq.1,
      (Ultrafilter.isAddTwoSidedIdeal_addJUltrafilters GaussianInt).add_right hp.2 q⟩
  let T' : Subsemigroup (Multiplicative (Ultrafilter GaussianInt)) :=
    { carrier := Multiplicative.toAdd ⁻¹' T
      mul_mem' := fun ha hb ↦ hT_add _ ha _ hb }
  have hcont : Continuous
      (Multiplicative.toAdd :
        Multiplicative (Ultrafilter GaussianInt) → Ultrafilter GaussianInt) :=
    (Homeomorph.ofAdd (X := Ultrafilter GaussianInt)).symm.continuous
  have hcl : IsClosed (T' : Set (Multiplicative (Ultrafilter GaussianInt))) := by
    change IsClosed (Multiplicative.toAdd ⁻¹' T)
    exact hT_closed.preimage hcont
  obtain ⟨p₀, hp₀⟩ := hT_ne
  have : Nonempty T' := ⟨⟨Multiplicative.ofAdd p₀, by change p₀ ∈ T; exact hp₀⟩⟩
  have : CompactSpace T' := isCompact_iff_compactSpace.mp hcl.isCompact
  have : T2Space (Multiplicative (Ultrafilter GaussianInt)) :=
    (Homeomorph.ofAdd (X := Ultrafilter GaussianInt)).symm.isEmbedding.t2Space
  obtain ⟨e, he⟩ := Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := T')
  have heT : e.1.toAdd ∈ Ultrafilter.tailFinsetSumsClosure x ∩
      Ultrafilter.addJUltrafilters GaussianInt := by
    change e.1.toAdd ∈ T
    exact e.2
  refine ⟨e.1.toAdd, heT, ?_⟩
  have hEq : e.1 * e.1 = e.1 := congrArg Subtype.val he.eq
  exact congrArg Multiplicative.toAdd hEq

/-- Interleaving an almost minimal sequence `x : ℕ+ → ℤ` yields an almost minimal sequence in
`GaussianInt`. -/
theorem isAlmostMinimalSeq_interleaveGaussianInt {x : ℕ+ → ℤ} (hx : IsAlmostMinimalSeq x) :
    IsAlmostMinimalSeq (interleaveGaussianInt x) := by
  have hJ : Set.IsAddJSet (finiteSums (interleaveGaussianInt x)) :=
    (isAddJSet_prod_gaussianInt_of_isAlmostMinimalSeq hx).mono
      (interleaveGaussianInt_prod_subset_finiteSums x)
  obtain ⟨p, hp, _⟩ := isAlmostMinimalSeq_of_isAddJSet_finiteSums_gaussianInt _ hJ
  exact ⟨p, hp⟩

/-- If `x : ℕ+ → ℤ` is not minimal, then `interleaveGaussianInt x` is not minimal in
`GaussianInt`. -/
theorem not_isMinimalSeq_interleaveGaussianInt {x : ℕ+ → ℤ} (hx : ¬ IsMinimalSeq x) :
    ¬ IsMinimalSeq (interleaveGaussianInt x) := by
  rintro ⟨p, hp_tail, hpK⟩
  let reHom : GaussianInt →ₙ+ ℤ := ⟨Zsqrtd.re, Zsqrtd.re_add⟩
  have hre_surj : Function.Surjective reHom := fun a ↦ ⟨⟨a, 0⟩, rfl⟩
  let mapReHom : Ultrafilter GaussianInt →ₙ+ Ultrafilter ℤ := Ultrafilter.mapAddHom reHom
  have hmap_surj : Function.Surjective mapReHom := Ultrafilter.map_surjective_of_surjective hre_surj
  have hp_img : p.map reHom ∈ AddSemigroup.minimalIdeal (Ultrafilter ℤ) :=
    (AddSemigroup.image_minimalIdeal_of_surjective mapReHom hmap_surj) ▸ ⟨p, hpK, rfl⟩
  have hp_rem : p.map reHom ∈ Ultrafilter.remainderSet ℤ :=
    Ultrafilter.addMinimalIdeal_subset_remainderSet_of_isCancelAdd hp_img
  have h0_notMem : ({(0 : ℤ)} : Set ℤ) ∉ p.map reHom :=
    Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp_rem {0} (Set.finite_singleton 0)
  refine hx ⟨p.map reHom, Ultrafilter.mem_tailFinsetSumsClosure_iff.mpr fun m ↦ ?_, hp_img⟩
  have hp_tail_m : Set.tailFinsetSums (interleaveGaussianInt x) (2 * m - 1) ∈ p :=
    Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hp_tail (2 * m - 1)
  have hsub : Set.tailFinsetSums (interleaveGaussianInt x) (2 * m - 1) ⊆
      reHom ⁻¹' ({(0 : ℤ)} ∪ Set.tailFinsetSums x m) := by
    classical
    rintro w hw
    rcases mem_tailFinsetSums_iff_sum.mp hw with ⟨H, _, hmH, rfl⟩
    let Hodd := H.filter fun t : ℕ+ ↦ Odd (t : ℕ)
    let Heven := H.filter fun t : ℕ+ ↦ ¬ Odd (t : ℕ)
    have hdisj : Disjoint Hodd Heven := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : Hodd ∪ Heven = H := Finset.filter_union_filter_not_eq (fun t : ℕ+ ↦ Odd (t : ℕ)) H
    have hre_even : ∑ t ∈ Heven, (interleaveGaussianInt x t).re = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have hnot : ¬ Odd (t : ℕ) := (Finset.mem_filter.mp ht).2
        rw [interleaveGaussianInt_def]
        split_ifs
        rfl
    have hre_eq : reHom (∑ t ∈ H, interleaveGaussianInt x t) =
        ∑ t ∈ Hodd, (interleaveGaussianInt x t).re := by
      change (∑ t ∈ H, interleaveGaussianInt x t).re = _
      rw [gaussianIntReHom_sum, ← hunion, Finset.sum_union hdisj, hre_even, add_zero]
    rw [Set.mem_preimage, hre_eq]
    rcases Hodd.eq_empty_or_nonempty with hempty | hHodd
    · left; simp [hempty]
    · right
      let half : ℕ+ → ℕ+ := fun t ↦
        ⟨((t : ℕ) + 1) / 2, Nat.div_pos (by have := t.pos; omega) (by decide)⟩
      have hinj : Set.InjOn half (Hodd : Set ℕ+) := by
        rintro a ha b hb hab
        obtain ⟨ka, hka⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨kb, hkb⟩ := (Finset.mem_filter.mp hb).2
        have hval := congrArg PNat.val hab
        change ((a : ℕ) + 1) / 2 = ((b : ℕ) + 1) / 2 at hval
        apply PNat.eq
        omega
      let K : Finset ℕ+ := Hodd.image half
      refine mem_tailFinsetSums_iff_sum.mpr ⟨K, hHodd.image half, fun k hk ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
        have htm : 2 * m - 1 ≤ t := hmH t (Finset.mem_filter.mp ht).1
        have htm_nat : 2 * (m : ℕ) - 1 ≤ (t : ℕ) := by
          rw [← two_mul_sub_one_coe m]
          exact htm
        change (m : ℕ) ≤ ((t : ℕ) + 1) / 2
        omega
      · rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htodd : Odd (t : ℕ) := (Finset.mem_filter.mp ht).2
        rw [interleaveGaussianInt_def]
        split_ifs
        rfl
  have hunion_mem : ({(0 : ℤ)} ∪ Set.tailFinsetSums x m) ∈ p.map reHom :=
    Ultrafilter.mem_map.mpr (Filter.mem_of_superset hp_tail_m hsub)
  exact (Ultrafilter.union_mem_iff.mp hunion_mem).resolve_left h0_notMem

/-- Interleaving a minimal sequence `x : ℕ+ → ℤ` yields a minimal sequence in `GaussianInt`. -/
theorem isMinimalSeq_interleaveGaussianInt {x : ℕ+ → ℤ} (hx : IsMinimalSeq x) :
    IsMinimalSeq (interleaveGaussianInt x) := by
  obtain ⟨p, hp_tail, hpK⟩ := hx
  obtain ⟨q, hqK, hq_fst, hq_snd⟩ := Ultrafilter.exists_mem_minimalIdeal_prod_map hpK hpK
  let e : ℤ × ℤ →ₙ+ GaussianInt := gaussianIntAddEquiv.toAddHom
  let mapE : Ultrafilter (ℤ × ℤ) →ₙ+ Ultrafilter GaussianInt := Ultrafilter.mapAddHom e
  have hmap_surj : Function.Surjective mapE :=
    Ultrafilter.map_surjective_of_surjective gaussianIntAddEquiv.surjective
  have hq'_K : q.map e ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt) :=
    (AddSemigroup.image_minimalIdeal_of_surjective mapE hmap_surj) ▸ ⟨q, hqK, rfl⟩
  refine ⟨q.map e, Ultrafilter.mem_tailFinsetSumsClosure_iff.mpr fun k ↦ ?_, hq'_K⟩
  have hk_le : k ≤ 2 * k - 1 := by
    change (k : ℕ) ≤ ((2 * k - 1 : ℕ+) : ℕ)
    rw [two_mul_sub_one_coe]
    have hk := k.pos
    omega
  have hq_prod : Set.tailFinsetSums x k ×ˢ Set.tailFinsetSums x k ∈ q :=
    Ultrafilter.prod_mem_of_map_fst_snd
      (hq_fst.symm ▸ Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hp_tail k)
      (hq_snd.symm ▸ Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hp_tail k)
  have hsub : e '' (Set.tailFinsetSums x k ×ˢ Set.tailFinsetSums x k) ⊆
      Set.tailFinsetSums (interleaveGaussianInt x) k := by
    refine Set.Subset.trans ?_ (Set.tailFinsetSums_anti (interleaveGaussianInt x) hk_le)
    refine Set.Subset.trans ?_ (interleaveGaussianInt_prod_subset_tailFinsetSums x k)
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨ha, hb⟩
  exact Filter.mem_of_superset
    (Ultrafilter.mem_map.mpr (Filter.mem_of_superset hq_prod
      (Set.subset_preimage_image e _))) hsub

/-- Characterization of almost minimal sequences in `(GaussianInt, +)`: a sequence `x` is almost
minimal iff `finiteSums x` is an additive `J`-set iff `Ultrafilter.tailFinsetSumsClosure x` meets
`Ultrafilter.addJUltrafilters GaussianInt` at an additive idempotent ultrafilter. -/
theorem almostMinimalSeq_tfae_gaussianInt (x : ℕ+ → GaussianInt) :
    List.TFAE
      [IsAlmostMinimalSeq x,
       Set.IsAddJSet (finiteSums x),
       ∃ p ∈ Ultrafilter.tailFinsetSumsClosure x ∩ Ultrafilter.addJUltrafilters GaussianInt,
         p + p = p] := by
  have h12 : IsAlmostMinimalSeq x → Set.IsAddJSet (finiteSums x) := fun ⟨p, hpx, hpJ⟩ ↦
    hpJ (finiteSums x) (Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hpx 1)
  have h23 := isAlmostMinimalSeq_of_isAddJSet_finiteSums_gaussianInt x
  have h31 :
      (∃ p ∈ Ultrafilter.tailFinsetSumsClosure x ∩ Ultrafilter.addJUltrafilters GaussianInt,
        p + p = p) → IsAlmostMinimalSeq x := fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨⟨h12, fun h ↦ h31 (h23 h)⟩, ⟨h23, fun h ↦ h12 (h31 h)⟩, List.tfae_singleton _⟩

end InterleaveAndAlmostMinimal

/-! ### 2. Divisibility in Finite Sums, `IP*` Multiples, and Union Subsystems -/

section DivisibilityAndSubsystems

private lemma exists_finset_mod_mem_gaussianInt {z : GaussianInt} (hz : z ≠ 0) :
    ∃ R : Finset GaussianInt, ∀ w : GaussianInt, w % z ∈ R := by
  let N : ℕ := z.norm.natAbs
  let I : Finset ℤ := (Finset.range (2 * N + 1)).image fun k : ℕ ↦ (k : ℤ) - (N : ℤ)
  let R : Finset GaussianInt := (I ×ˢ I).image fun p ↦ ⟨p.1, p.2⟩
  refine ⟨R, fun w ↦ ?_⟩
  have hlt : (w % z).norm < z.norm := GaussianInt.norm_mod_lt w hz
  have hz_norm : (N : ℤ) = z.norm := GaussianInt.abs_natCast_norm z
  have hnorm_eq : (w % z).norm = (w % z).re * (w % z).re + (w % z).im * (w % z).im := by
    rw [Zsqrtd.norm_def]; ring
  have hre_le : -(N : ℤ) ≤ (w % z).re ∧ (w % z).re ≤ (N : ℤ) := by
    have hN : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    have him_sq : 0 ≤ (w % z).im * (w % z).im := mul_self_nonneg _
    have hre_sq : (w % z).re * (w % z).re < (N : ℤ) := by omega
    constructor <;> nlinarith
  have him_le : -(N : ℤ) ≤ (w % z).im ∧ (w % z).im ≤ (N : ℤ) := by
    have hN : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    have hre_sq : 0 ≤ (w % z).re * (w % z).re := mul_self_nonneg _
    have him_sq : (w % z).im * (w % z).im < (N : ℤ) := by omega
    constructor <;> nlinarith
  have mem_I : ∀ a : ℤ, -(N : ℤ) ≤ a → a ≤ (N : ℤ) → a ∈ I := fun a ha₁ ha₂ ↦ by
    refine Finset.mem_image.mpr ⟨(a + (N : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  refine Finset.mem_image.mpr ⟨((w % z).re, (w % z).im),
    Finset.mem_product.mpr ⟨mem_I _ hre_le.1 hre_le.2, mem_I _ him_le.1 him_le.2⟩, ?_⟩
  cases w % z; rfl

/-- For every nonzero `z : GaussianInt`, the principal ideal `(z * ·) '' Set.univ` is additively
syndetic in `GaussianInt`. -/
theorem isAddSyndeticSet_mul_univ_gaussianInt {z : GaussianInt} (hz : z ≠ 0) :
    Set.IsAddSyndeticSet ((z * ·) '' (Set.univ : Set GaussianInt)) := by
  classical
  obtain ⟨R, hR⟩ := exists_finset_mod_mem_gaussianInt hz
  refine Set.isAddSyndeticSet_iff.mpr ⟨R.image Neg.neg, fun s ↦ ?_⟩
  refine ⟨-(s % z), Finset.mem_image_of_mem Neg.neg (hR s), s / z, Set.mem_univ _, ?_⟩
  have hdiv : z * (s / z) + s % z = s := EuclideanDomain.div_add_mod s z
  calc
    z * (s / z) = s - s % z := eq_sub_of_add_eq hdiv
    _ = -(s % z) + s := by ring

/-- For any sequence `x : ℕ+ → GaussianInt`, nonzero `z : GaussianInt`, and threshold `m : ℕ+`,
there exists a nonempty `H : Finset ℕ+` with all elements strictly above `m` such that `z` divides
`∑ n ∈ H, x n`. -/
theorem exists_finset_sum_dvd_gaussianInt (x : ℕ+ → GaussianInt) {z : GaussianInt} (hz : z ≠ 0)
    (m : ℕ+) :
    ∃ H : Finset ℕ+, H.Nonempty ∧ (∀ n ∈ H, m < n) ∧ z ∣ ∑ n ∈ H, x n := by
  classical
  obtain ⟨R, hR⟩ := exists_finset_mod_mem_gaussianInt hz
  let N : ℕ := z.norm.natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr hz).ne'
  let shift : ℕ ↪ ℕ+ := ⟨fun k ↦ m + ⟨k + 1, Nat.succ_pos k⟩, fun {a b} h ↦ by
    have hval := congrArg PNat.val h
    change (m : ℕ) + (a + 1) = (m : ℕ) + (b + 1) at hval
    omega⟩
  let S : Finset ℕ+ := (Finset.range (R.card * N + 1)).map shift
  have hS_card : S.card = R.card * N + 1 := by
    rw [Finset.card_map, Finset.card_range]
  have hcard_lt : R.card * N < S.card := by omega
  obtain ⟨r, _, hr_card⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun n ↦ x n % z) (fun n _ ↦ hR (x n)) hcard_lt
  obtain ⟨H, hHsub, hHcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hr_card)
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨H, hH_ne, fun n hn ↦ ?_, ?_⟩
  · have hnS : n ∈ S := (Finset.mem_filter.mp (hHsub hn)).1
    rcases Finset.mem_map.mp hnS with ⟨k, _, rfl⟩
    exact PNat.lt_add_right m ⟨k + 1, Nat.succ_pos k⟩
  · have hmod : ∀ n ∈ H, x n = z * (x n / z) + r := fun n hn ↦ by
      have hnr : x n % z = r := (Finset.mem_filter.mp (hHsub hn)).2
      rw [← hnr, EuclideanDomain.div_add_mod]
    have hsum : ∑ n ∈ H, x n = z * (∑ n ∈ H, x n / z) + ((H.card : ℕ) : GaussianInt) * r := by
      calc
        ∑ n ∈ H, x n = ∑ n ∈ H, (z * (x n / z) + r) := Finset.sum_congr rfl hmod
        _ = (∑ n ∈ H, z * (x n / z)) + ∑ _n ∈ H, r := Finset.sum_add_distrib
        _ = z * (∑ n ∈ H, x n / z) + ((H.card : ℕ) : GaussianInt) * r := by
          rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hz_card : z ∣ ((H.card : ℕ) : GaussianInt) := by
      refine ⟨star z, ?_⟩
      have hcast : ((H.card : ℕ) : GaussianInt) = ((z.norm : ℤ) : GaussianInt) := by
        rw [hHcard, ← Int.cast_natCast (R := GaussianInt), GaussianInt.abs_natCast_norm]
      rw [hcast, Zsqrtd.norm_eq_mul_conj]
    rw [hsum]
    exact dvd_add (dvd_mul_right z _) (dvd_mul_of_dvd_left hz_card r)

/-- For every nonzero `z : GaussianInt`, the set `{w : GaussianInt | z ∣ w}` is an `IP*`-set
in `(GaussianInt, +)`. -/
theorem isIPStar_mul_univ_gaussianInt {z : GaussianInt} (hz : z ≠ 0) :
    ({w : GaussianInt | z ∣ w} : Set GaussianInt).IsIPStar := by
  rintro B ⟨y, hy⟩
  let x : ℕ+ → GaussianInt := fun n ↦ y.get ((n : ℕ) - 1)
  obtain ⟨H, hH, _, hdvd⟩ := exists_finset_sum_dvd_gaussianInt x hz 1
  have hfs : ∑ n ∈ H, x n ∈ finiteSums x := mem_finiteSums_iff_sum.mpr ⟨H, hH, rfl⟩
  have hfs_stream : Hindman.FS y (∑ n ∈ H, x n) := by
    have hseq : (fun n : ℕ ↦ x n.succPNat) = y := by
      funext n
      dsimp only [x]
      rw [Nat.succPNat_coe]
      simp [Stream'.get]
    simpa only [hseq] using mem_finiteSums_iff_hindman_fs.mp hfs
  exact ⟨∑ n ∈ H, x n, hdvd, hy _ hfs_stream⟩

/-- Repaired union-subsystem divisibility: given `f : ℕ+ → GaussianInt`, a pairwise disjoint
sequence of nonempty finite blocks `H : ℕ+ → Finset ℕ+`, and `z ≠ 0`, there exists a union
subsystem `G` of `H` such that `z ∣ ∑ t ∈ G n, f t` for every `n : ℕ+`. -/
theorem exists_unionSubsystem_sum_mem_mul_gaussianInt (f : ℕ+ → GaussianInt)
    (H : ℕ+ → Finset ℕ+) (hH : ∀ n, (H n).Nonempty)
    (hdisj : Pairwise (Function.onFun Disjoint H))
    {z : GaussianInt} (hz : z ≠ 0) :
    ∃ G : ℕ+ → Finset ℕ+, IsUnionSubsystem G H ∧ (∀ n, (G n).Nonempty) ∧
      ∀ n : ℕ+, z ∣ ∑ t ∈ G n, f t := by
  let x : ℕ+ → GaussianInt := fun n ↦ ∑ t ∈ H n, f t
  let seq : ℕ → Σ K : Finset ℕ+, {hK : K.Nonempty // z ∣ ∑ t ∈ K, x t} :=
    Nat.rec
      (let hex := exists_finset_sum_dvd_gaussianInt x hz 1
       ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.2⟩)
      (fun _ prev ↦
        let hex := exists_finset_sum_dvd_gaussianInt x hz (prev.1.max' prev.2.1)
        ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.2⟩)
  let K : ℕ+ → Finset ℕ+ := fun n ↦ (seq ((n : ℕ) - 1)).1
  have hK : ∀ n, (K n).Nonempty := fun n ↦ (seq ((n : ℕ) - 1)).2.1
  have hKlt : ∀ n, (K n).max' (hK n) < (K (n + 1)).min' (hK (n + 1)) := fun n ↦ by
    have hn : ((n + 1 : ℕ+) : ℕ) - 1 = ((n : ℕ) - 1) + 1 := by
      have := n.pos; rw [PNat.add_coe, PNat.one_coe]; omega
    let prev := seq ((n : ℕ) - 1)
    let hex := exists_finset_sum_dvd_gaussianInt x hz (prev.1.max' prev.2.1)
    have hmin_mem : (K (n + 1)).min' (hK (n + 1)) ∈ K (n + 1) := Finset.min'_mem _ _
    have hmin_eq : K (n + 1) = hex.choose := by dsimp only [K]; rw [hn]
    exact hex.choose_spec.2.1 ((K (n + 1)).min' (hK (n + 1))) (hmin_eq ▸ hmin_mem)
  let G : ℕ+ → Finset ℕ+ := fun n ↦ (K n).biUnion H
  have hGH : IsUnionSubsystem G H := ⟨K, hK, hKlt, fun _ ↦ rfl⟩
  refine ⟨G, hGH, IsUnionSubsystem.nonempty hGH hH, fun n ↦ ?_⟩
  have hdisj_n : Set.PairwiseDisjoint (K n : Set ℕ+) H := fun i _ j _ hij ↦ hdisj hij
  change z ∣ ∑ t ∈ (K n).biUnion H, f t
  rw [Finset.sum_biUnion hdisj_n]
  exact (seq ((n : ℕ) - 1)).2.2

/-- Counterexample showing pairwise disjointness is necessary in
`exists_unionSubsystem_sum_mem_mul_gaussianInt`: for `f = 1`, constant `H n = {1}`, and `z = 2`,
every `H n` is nonempty, yet no union subsystem `G` satisfies `∀ n, 2 ∣ ∑ t ∈ G n, f t`. -/
theorem not_exists_unionSubsystem_sum_mem_mul_gaussianInt_of_non_disjoint :
    ∃ (f : ℕ+ → GaussianInt) (H : ℕ+ → Finset ℕ+) (z : GaussianInt),
      (∀ n, (H n).Nonempty) ∧ z ≠ 0 ∧
      ¬ ∃ G : ℕ+ → Finset ℕ+, IsUnionSubsystem G H ∧ ∀ n : ℕ+, z ∣ ∑ t ∈ G n, f t := by
  refine ⟨fun _ ↦ 1, fun _ ↦ {1}, 2, fun _ ↦ Finset.singleton_nonempty 1, by decide, ?_⟩
  rintro ⟨G, ⟨K, hK, _, hG⟩, hdvd⟩
  have hG1 : G 1 = {1} := by
    rw [hG 1]
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, ht⟩ ↦ ht, fun ht ↦ let ⟨i, hi⟩ := hK 1; ⟨i, hi, ht⟩⟩
  have hd := hdvd 1
  rw [hG1, Finset.sum_singleton] at hd
  obtain ⟨q, hq⟩ := hd
  have hre : (2 : ℤ) * q.re = 1 := by
    have := congrArg Zsqrtd.re hq
    simpa using this.symm
  omega

/-- Simultaneous block extraction: for any finite set `F` of sequences `ℕ+ → GaussianInt` and
nonzero `z : GaussianInt`, there exists a strictly ordered sequence of nonempty finite blocks
`K : ℕ+ → Finset ℕ+` such that `z ∣ ∑ t ∈ K n, f t` for all `f ∈ F` and `n : ℕ+`. -/
theorem exists_disjoint_finsets_sum_mem_mul_gaussianInt (F : Finset (ℕ+ → GaussianInt))
    {z : GaussianInt} (hz : z ≠ 0) :
    ∃ (K : ℕ+ → Finset ℕ+) (hK : ∀ n, (K n).Nonempty),
      (∀ n, (K n).max' (hK n) < (K (n + 1)).min' (hK (n + 1))) ∧
      ∀ f ∈ F, ∀ n : ℕ+, z ∣ ∑ t ∈ K n, f t := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨fun n ↦ {n}, fun n ↦ Finset.singleton_nonempty n, fun n ↦ ?_, fun _ hf ↦ ?_⟩
    · simp only [Finset.max'_singleton, Finset.min'_singleton]
      exact PNat.lt_add_right n 1
    · exact absurd hf (Finset.notMem_empty _)
  | @insert f s _ ih =>
    obtain ⟨H, hH, hlt, hs⟩ := ih
    have hdisj := pairwise_disjoint_of_strictlyOrdered_blocks hH hlt
    obtain ⟨G, hGH, hG, hGf⟩ := exists_unionSubsystem_sum_mem_mul_gaussianInt f H hH hdisj hz
    refine ⟨G, hG, fun n ↦ IsUnionSubsystem.max'_lt_min' hGH hH hlt n, fun g hg n ↦ ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hgs
    · exact hGf n
    · obtain ⟨K', _, _, hGeq⟩ := hGH
      rw [hGeq n, Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
      exact Finset.dvd_sum fun i _ ↦ hs g hgs i

end DivisibilityAndSubsystems

/-! ### 3. Scaling Idempotents, Central Sets, `C`-Sets, `central*`-Sets, and `C*`-Sets -/

section ScalingInvariance

private def mulGaussianIntAddHom (z : GaussianInt) : GaussianInt →ₙ+ GaussianInt where
  toFun w := z * w
  map_add' a b := mul_add z a b

/-- Additive homomorphism `GaussianInt →ₙ+ QuadraticAlgebra ℚ (-1) 0` given by left multiplication
by `α ∈ ℚ[i]`. -/
def mulGaussianRatAddHom (α : QuadraticAlgebra ℚ (-1) 0) :
    GaussianInt →ₙ+ QuadraticAlgebra ℚ (-1) 0 where
  toFun z := α * gaussianIntToRat z
  map_add' z w := by rw [map_add, mul_add]

/-- Definitional unfolding of `mulGaussianRatAddHom`. -/
theorem mulGaussianRatAddHom_def (α : QuadraticAlgebra ℚ (-1) 0) :
    (mulGaussianRatAddHom α : GaussianInt → QuadraticAlgebra ℚ (-1) 0) =
      fun z ↦ α * gaussianIntToRat z := rfl

/-- Evaluation formula for `mulGaussianRatAddHom`. -/
@[simp, grind =]
theorem mulGaussianRatAddHom_apply (α : QuadraticAlgebra ℚ (-1) 0) (z : GaussianInt) :
    mulGaussianRatAddHom α z = α * gaussianIntToRat z := rfl

/-- Scaling an additive idempotent ultrafilter `p ∈ β ℤ[i]` by any `α ∈ ℚ[i]` produces an
additive idempotent ultrafilter `q ∈ β ℤ[i]` whose pushforward to `β ℚ[i]` equals
`p.map (mulGaussianRatAddHom α)`. -/
theorem gaussianRat_mul_ultrafilter_idempotent {p : Ultrafilter GaussianInt} (hp : p + p = p)
    (α : QuadraticAlgebra ℚ (-1) 0) :
    ∃ q : Ultrafilter GaussianInt,
      q + q = q ∧ q.map gaussianIntToRat = p.map (mulGaussianRatAddHom α) := by
  let r : Ultrafilter (QuadraticAlgebra ℚ (-1) 0) := p.map (mulGaussianRatAddHom α)
  have hrr : r + r = r := by
    change p.map (mulGaussianRatAddHom α) + p.map (mulGaussianRatAddHom α) =
      p.map (mulGaussianRatAddHom α)
    rw [← Ultrafilter.map_add_hom (mulGaussianRatAddHom α) p p, hp]
  obtain ⟨z₁, z₂, hz₂, hz⟩ := exists_gaussianInt_mul_eq α
  have hz₂_mem : {w : GaussianInt | z₂ ∣ w} ∈ p :=
    (isIPStar_mul_univ_gaussianInt hz₂).mem_of_add_self hp
  have hsub : {w : GaussianInt | z₂ ∣ w} ⊆
      mulGaussianRatAddHom α ⁻¹' Set.range gaussianIntToRat := by
    rintro w ⟨k, rfl⟩
    refine ⟨z₁ * k, ?_⟩
    simp only [mulGaussianRatAddHom_apply, map_mul]
    rw [← mul_assoc, mul_comm α (gaussianIntToRat z₂), hz]
  have hr_rng : Set.range gaussianIntToRat ∈ r :=
    Ultrafilter.mem_map.mpr (Filter.mem_of_superset hz₂_mem hsub)
  obtain ⟨q, hq⟩ : ∃ q : Ultrafilter GaussianInt, q.map gaussianIntToRat = r := by
    change r ∈ Set.range (Ultrafilter.map gaussianIntToRat)
    rw [Ultrafilter.range_map_eq_mem_range]
    exact hr_rng
  have hinj : Function.Injective (Ultrafilter.map gaussianIntToRat) :=
    Ultrafilter.map_injective_of_injective gaussianIntToRat_injective
  let embHom : GaussianInt →ₙ+ QuadraticAlgebra ℚ (-1) 0 :=
    gaussianIntToRat.toAddMonoidHom.toAddHom
  have hqq : q + q = q := hinj <| by
    have hmap := Ultrafilter.map_add_hom embHom q q
    change (q + q).map gaussianIntToRat = q.map gaussianIntToRat + q.map gaussianIntToRat at hmap
    rw [hmap, hq, hrr]
  exact ⟨q, hqq, hq⟩

/-- For any nonzero `z : GaussianInt`, left multiplication preserves additively central subsets of
`GaussianInt`. -/
theorem isAddCentralSet_mul_gaussianInt {A : Set GaussianInt} (hA : Set.IsAddCentralSet A)
    {z : GaussianInt} (hz : z ≠ 0) : Set.IsAddCentralSet ((z * ·) '' A) := by
  have hps : Set.IsAddPiecewiseSyndeticSet (Set.range (mulGaussianIntAddHom z)) :=
    (isAddSyndeticSet_mul_univ_gaussianInt hz).isAddPiecewiseSyndeticSet.mono <| by
      rintro _ ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
  exact hA.image_of_isAddPiecewiseSyndeticSet (mulGaussianIntAddHom z) hps

/-- For any nonzero `z : GaussianInt`, left multiplicative preimages preserve additively central
subsets of `GaussianInt`. -/
theorem isAddCentralSet_leftMulPreimage_gaussianInt {A : Set GaussianInt}
    (hA : Set.IsAddCentralSet A) {z : GaussianInt} (hz : z ≠ 0) :
    Set.IsAddCentralSet (Set.leftPreimageSet z A) := by
  have hinj : Function.Injective (mulGaussianIntAddHom z) := fun _ _ hab ↦
    mul_left_cancel₀ hz hab
  have hrng : (Set.range (mulGaussianIntAddHom z)).IsIPStar :=
    (isIPStar_mul_univ_gaussianInt hz).mono fun _ ⟨k, hk⟩ ↦
      ⟨k, show z * k = _ from hk.symm⟩
  exact hA.preimage_of_injective_of_isIPStar hinj hrng

/-- For any nonzero `z : GaussianInt`, left multiplication preserves additive `C`-sets in
`GaussianInt`. -/
theorem isAddCSet_mul_gaussianInt {A : Set GaussianInt} (hA : Set.IsAddCSet A) {z : GaussianInt}
    (hz : z ≠ 0) : Set.IsAddCSet ((z * ·) '' A) := by
  classical
  obtain ⟨p, hpJ, hpp, hAp⟩ := Set.isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mp hA
  let φ := mulGaussianIntAddHom z
  let q : Ultrafilter GaussianInt := p.map φ
  have hqq : q + q = q := by
    rw [← Ultrafilter.map_add_hom φ p p, hpp]
  have hqA : (z * ·) '' A ∈ q :=
    Ultrafilter.mem_map.mpr (Filter.mem_of_superset hAp (Set.subset_preimage_image φ A))
  have hqJ : q ∈ Ultrafilter.addJUltrafilters GaussianInt := by
    intro B hBq
    have hpreB : Set.leftPreimageSet z B ∈ p := Ultrafilter.mem_map.mp hBq
    have hpreJ : Set.IsAddJSet (Set.leftPreimageSet z B) := hpJ _ hpreB
    intro F hF
    obtain ⟨K, hK, hKlt, hdvd⟩ := exists_disjoint_finsets_sum_mem_mul_gaussianInt F hz
    let g : (ℕ+ → GaussianInt) → (ℕ+ → GaussianInt) := fun f n ↦
      if h : z ∣ ∑ t ∈ K n, f t then h.choose else 0
    have hg : ∀ f ∈ F, ∀ n : ℕ+, z * g f n = ∑ t ∈ K n, f t := fun f hf n ↦ by
      have hdv : z ∣ ∑ t ∈ K n, f t := hdvd f hf n
      dsimp only [g]
      split_ifs
      exact hdv.choose_spec.symm
    obtain ⟨a, G, hG, hmem⟩ := hpreJ (F.image g) (hF.image g)
    have ⟨n₀, hn₀⟩ := hG
    obtain ⟨t₀, ht₀⟩ := hK n₀
    let H : Finset ℕ+ := G.biUnion K
    have hH : H.Nonempty := ⟨t₀, Finset.mem_biUnion.mpr ⟨n₀, hn₀, ht₀⟩⟩
    have hdisj := pairwise_disjoint_of_strictlyOrdered_blocks hK hKlt
    refine ⟨z * a, H, hH, fun f hf ↦ ?_⟩
    have ha_mem : a + ∑ n ∈ G, g f n ∈ Set.leftPreimageSet z B := by
      rw [← Finset.nonemptyAddSum_eq_sum G hG (g f)]
      exact hmem (g f) (Finset.mem_image_of_mem g hf)
    rw [Set.mem_leftPreimageSet_iff] at ha_mem
    have hsum_eq : H.nonemptyAddSum hH f = z * ∑ n ∈ G, g f n := by
      rw [Finset.nonemptyAddSum_eq_sum]
      change ∑ t ∈ G.biUnion K, f t = z * ∑ n ∈ G, g f n
      rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij), Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ (hg f hf n).symm
    rw [hsum_eq, ← mul_add]
    exact ha_mem
  exact Set.isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mpr ⟨q, hqJ, hqq, hqA⟩

/-- For any nonzero `z : GaussianInt`, left multiplicative preimages preserve additive `C`-sets in
`GaussianInt`. -/
theorem isAddCSet_leftMulPreimage_gaussianInt {A : Set GaussianInt} (hA : Set.IsAddCSet A)
    {z : GaussianInt} (hz : z ≠ 0) : Set.IsAddCSet (Set.leftPreimageSet z A) := by
  classical
  obtain ⟨p, hpJ, hpp, hAp⟩ := Set.isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mp hA
  let φ := mulGaussianIntAddHom z
  have hinj : Function.Injective φ := fun _ _ hab ↦ mul_left_cancel₀ hz hab
  have hrng : (Set.range φ).IsIPStar :=
    (isIPStar_mul_univ_gaussianInt hz).mono fun _ ⟨k, hk⟩ ↦
      ⟨k, show φ k = _ from hk.symm⟩
  have hrng_mem : Set.range φ ∈ p := hrng.mem_of_add_self hpp
  obtain ⟨q, hqp⟩ : ∃ q : Ultrafilter GaussianInt, q.map φ = p := by
    change p ∈ Set.range (Ultrafilter.map φ)
    rw [Ultrafilter.range_map_eq_mem_range]
    exact hrng_mem
  have hqq : q + q = q := Ultrafilter.map_injective_of_injective hinj <| by
    rw [Ultrafilter.map_add_hom φ q q, hqp, hpp]
  have hqA : Set.leftPreimageSet z A ∈ q := Ultrafilter.mem_map.mp (hqp.symm ▸ hAp)
  have hqJ : q ∈ Ultrafilter.addJUltrafilters GaussianInt := by
    intro B hBq
    have hBimg : φ '' B ∈ p := by
      rw [← hqp, Ultrafilter.mem_map, Set.preimage_image_eq B hinj]
      exact hBq
    have hBJ : Set.IsAddJSet (φ '' B) := hpJ _ hBimg
    intro F hF
    let scale : (ℕ+ → GaussianInt) → (ℕ+ → GaussianInt) := fun f n ↦ z * f n
    obtain ⟨a, H, hH, hmem⟩ := hBJ (F.image scale) (hF.image scale)
    obtain ⟨f₀, hf₀⟩ := hF
    have hf₀_mem : a + ∑ t ∈ H, z * f₀ t ∈ φ '' B := by
      rw [← Finset.nonemptyAddSum_eq_sum H hH (scale f₀)]
      exact hmem (scale f₀) (Finset.mem_image_of_mem scale hf₀)
    obtain ⟨b₀, _, hb₀⟩ := hf₀_mem
    let a' : GaussianInt := b₀ - ∑ t ∈ H, f₀ t
    have ha' : z * a' = a := by
      change z * (b₀ - ∑ t ∈ H, f₀ t) = a
      rw [mul_sub, Finset.mul_sum]
      change z * b₀ - ∑ t ∈ H, z * f₀ t = a
      rw [show z * b₀ = φ b₀ from rfl, hb₀]
      ring
    refine ⟨a', H, hH, fun f hf ↦ ?_⟩
    have hf_mem : a + ∑ t ∈ H, z * f t ∈ φ '' B := by
      rw [← Finset.nonemptyAddSum_eq_sum H hH (scale f)]
      exact hmem (scale f) (Finset.mem_image_of_mem scale hf)
    obtain ⟨b, hbB, hb⟩ := hf_mem
    have hmul : z * (a' + H.nonemptyAddSum hH f) = z * b := by
      rw [mul_add, ha', Finset.nonemptyAddSum_eq_sum, Finset.mul_sum]
      exact hb.symm
    exact mul_left_cancel₀ hz hmul ▸ hbB
  exact Set.isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mpr ⟨q, hqJ, hqq, hqA⟩

/-- For any nonzero `z : GaussianInt`, left multiplicative preimages preserve additively `central*`
subsets of `GaussianInt`. -/
theorem isAddCentralStarSet_leftMulPreimage_gaussianInt {A : Set GaussianInt}
    (hA : Set.IsAddCentralStarSet A) {z : GaussianInt} (hz : z ≠ 0) :
    Set.IsAddCentralStarSet (Set.leftPreimageSet z A) := by
  rw [Set.isAddCentralStarSet_iff_forall_inter_isAddCentralSet_nonempty] at hA ⊢
  intro C hC
  obtain ⟨w, hwA, k, hkC, rfl⟩ := hA ((z * ·) '' C) (isAddCentralSet_mul_gaussianInt hC hz)
  exact ⟨k, hwA, hkC⟩

/-- For any nonzero `z : GaussianInt`, left multiplicative preimages preserve additive `C*`-sets in
`GaussianInt`. -/
theorem isAddCStarSet_leftMulPreimage_gaussianInt {A : Set GaussianInt}
    (hA : Set.IsAddCStarSet A) {z : GaussianInt} (hz : z ≠ 0) :
    Set.IsAddCStarSet (Set.leftPreimageSet z A) := by
  rw [Set.isAddCStarSet_iff_forall_inter_isAddCSet_nonempty] at hA ⊢
  intro C hC
  obtain ⟨w, hwA, k, hkC, rfl⟩ := hA ((z * ·) '' C) (isAddCSet_mul_gaussianInt hC hz)
  exact ⟨k, hwA, hkC⟩

end ScalingInvariance

/-! ### 4. Combined Finite-Sum and Finite-Product Subsystems in `GaussianInt` -/

section CombinedSubsystems

private lemma infinite_gaussianInt : Infinite GaussianInt :=
  Infinite.of_injective (fun n : ℤ ↦ (⟨n, 0⟩ : GaussianInt)) fun _ _ h ↦ congrArg Zsqrtd.re h

private structure SubsystemState (x : ℕ+ → GaussianInt) (p : Ultrafilter GaussianInt)
    (A : Set GaussianInt) (n : ℕ) where
  H : ℕ → Finset ℕ+
  hH : ∀ i ≤ n, (H i).Nonempty
  hlt : ∀ i, ∀ hi : i + 1 ≤ n,
    (H i).max' (hH i (by omega)) < (H (i + 1)).min' (hH (i + 1) hi)
  y : ℕ → GaussianInt
  hy : ∀ i ≤ n, y i = ∑ t ∈ H i, x t
  hy_ne : ∀ i ≤ n, y i ≠ 0
  hFS : ∀ S : Finset ℕ, S.Nonempty → (∀ i ∈ S, i ≤ n) →
    (∑ i ∈ S, y i) ∈ Ultrafilter.betaAddStar p A
  hFP : ∀ S : Finset ℕ, S.Nonempty → (∀ i ∈ S, i ≤ n) → (∏ i ∈ S, y i) ∈ A

private lemma subsystemState_base {x : ℕ+ → GaussianInt} {p : Ultrafilter GaussianInt}
    {A : Set GaussianInt} (hp_tail : p ∈ Ultrafilter.tailFinsetSumsClosure x)
    (hp_idem : p + p = p) (hp_rem : p ∈ Ultrafilter.remainderSet GaussianInt) (hp_A : A ∈ p) :
    Nonempty (SubsystemState x p A 0) := by
  have hAstar : Ultrafilter.betaAddStar p A ∈ p :=
    Ultrafilter.betaAddStar_mem_of_add_self hp_idem hp_A
  have hnez : ({(0 : GaussianInt)}ᶜ : Set GaussianInt) ∈ p :=
    Ultrafilter.compl_mem_iff_notMem.mpr
      (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp_rem {0} (Set.finite_singleton 0))
  have hD₀ : (Set.tailFinsetSums x 1 ∩ Ultrafilter.betaAddStar p A ∩
      {(0 : GaussianInt)}ᶜ) ∈ p :=
    Filter.inter_mem (Filter.inter_mem (Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hp_tail 1)
      hAstar) hnez
  obtain ⟨y₀, ⟨hy₀_fs, hy₀_star⟩, hy₀_ne⟩ := Ultrafilter.nonempty_of_mem hD₀
  obtain ⟨H₀, hH₀, _, hy₀_sum⟩ := mem_tailFinsetSums_iff_sum.mp hy₀_fs
  have hS_eq : ∀ S : Finset ℕ, S.Nonempty → (∀ i ∈ S, i ≤ 0) → S = {0} := fun S hS hS0 ↦
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨by obtain ⟨i, hi⟩ := hS; have hi0 : i = 0 := (by have := hS0 i hi; omega); rwa [← hi0],
       fun i hi ↦ by have := hS0 i hi; omega⟩
  refine ⟨⟨fun _ ↦ H₀, fun _ _ ↦ hH₀, fun i hi ↦ absurd hi (by omega), fun _ ↦ y₀,
    fun _ _ ↦ hy₀_sum.symm, fun _ _ ↦ hy₀_ne, fun S hS hS0 ↦ ?_, fun S hS hS0 ↦ ?_⟩⟩
  · rw [hS_eq S hS hS0, Finset.sum_singleton]
    exact hy₀_star
  · rw [hS_eq S hS hS0, Finset.prod_singleton]
    exact Ultrafilter.betaAddStar_subset p A hy₀_star

private lemma subsystemState_step {x : ℕ+ → GaussianInt} {p : Ultrafilter GaussianInt}
    {A : Set GaussianInt} (hp_tail : p ∈ Ultrafilter.tailFinsetSumsClosure x)
    (hp_idem : p + p = p) (hp_rem : p ∈ Ultrafilter.remainderSet GaussianInt) (hp_A : A ∈ p)
    (hp_pre : ∀ z : GaussianInt, z ≠ 0 → Set.leftPreimageSet z A ∈ p)
    {n : ℕ} (st : SubsystemState x p A n) :
    ∃ st' : SubsystemState x p A (n + 1),
      ∀ i ≤ n, st'.H i = st.H i ∧ st'.y i = st.y i := by
  classical
  let m : ℕ+ := (st.H n).max' (st.hH n le_rfl) + 1
  let nonEmptySubs := (Finset.range (n + 1)).powerset.filter Finset.Nonempty
  let E₁ : Finset GaussianInt := nonEmptySubs.image fun S ↦ ∑ i ∈ S, st.y i
  let E₂ : Finset GaussianInt := nonEmptySubs.image fun S ↦ ∏ i ∈ S, st.y i
  have hE₁_mem : (⋂ s ∈ E₁, Set.leftAddPreimageSet s (Ultrafilter.betaAddStar p A)) ∈ p :=
    (Filter.biInter_finset_mem E₁).mpr fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨S, hS, rfl⟩
      have hS_sub : ∀ i ∈ S, i ≤ n := fun i hi ↦ Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hi))
      exact Ultrafilter.leftAddPreimageSet_betaAddStar_mem hp_idem
        (st.hFS S (Finset.mem_filter.mp hS).2 hS_sub)
  have hE₂_mem : (⋂ s ∈ E₂, Set.leftPreimageSet s A) ∈ p :=
    (Filter.biInter_finset_mem E₂).mpr fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨S, hS, rfl⟩
      have hS_sub : ∀ i ∈ S, i ≤ n := fun i hi ↦ Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hi))
      have hne : (∏ i ∈ S, st.y i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi ↦ st.hy_ne i (hS_sub i hi)
      exact hp_pre _ hne
  have hAstar : Ultrafilter.betaAddStar p A ∈ p :=
    Ultrafilter.betaAddStar_mem_of_add_self hp_idem hp_A
  have hnez : ({(0 : GaussianInt)}ᶜ : Set GaussianInt) ∈ p :=
    Ultrafilter.compl_mem_iff_notMem.mpr
      (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp_rem {0} (Set.finite_singleton 0))
  have hD : (Set.tailFinsetSums x m ∩ Ultrafilter.betaAddStar p A ∩ {(0 : GaussianInt)}ᶜ ∩
      (⋂ s ∈ E₁, Set.leftAddPreimageSet s (Ultrafilter.betaAddStar p A)) ∩
      (⋂ s ∈ E₂, Set.leftPreimageSet s A)) ∈ p :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hp_tail m) hAstar) hnez) hE₁_mem) hE₂_mem
  obtain ⟨y_next, ⟨⟨⟨⟨hy_fs, hy_star⟩, hy_ne⟩, hy_E₁⟩, hy_E₂⟩⟩ := Ultrafilter.nonempty_of_mem hD
  obtain ⟨H_next, hH_next, hm_le, hy_sum⟩ := mem_tailFinsetSums_iff_sum.mp hy_fs
  let H' : ℕ → Finset ℕ+ := fun i ↦ if i = n + 1 then H_next else st.H i
  let y' : ℕ → GaussianInt := fun i ↦ if i = n + 1 then y_next else st.y i
  have hH_old : ∀ i ≤ n, H' i = st.H i := fun i hi ↦ by
    dsimp only [H']; split_ifs <;> [omega; rfl]
  have hy_old : ∀ i ≤ n, y' i = st.y i := fun i hi ↦ by
    dsimp only [y']; split_ifs <;> [omega; rfl]
  have hH_new : H' (n + 1) = H_next := by simp [H']
  have hy_new : y' (n + 1) = y_next := by simp [y']
  have hH' : ∀ i ≤ n + 1, (H' i).Nonempty := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [hH_new]; exact hH_next
    · rw [hH_old i (Nat.lt_succ_iff.mp hlt)]; exact st.hH i (Nat.lt_succ_iff.mp hlt)
  have hlt' : ∀ i, ∀ hi : i + 1 ≤ n + 1,
      (H' i).max' (hH' i (by omega)) < (H' (i + 1)).min' (hH' (i + 1) hi) := by
    intro i hi
    rw [Finset.lt_min'_iff]
    intro y hy
    rw [Finset.max'_lt_iff]
    intro a ha
    rcases eq_or_lt_of_le hi with heq | hlt
    · have hin : i = n := by omega
      rw [hin] at ha hy
      rw [hH_old n le_rfl] at ha
      rw [hH_new] at hy
      exact lt_of_le_of_lt (Finset.le_max' _ _ ha)
        (lt_of_lt_of_le (PNat.lt_add_right _ 1) (hm_le y hy))
    · rw [hH_old i (by omega)] at ha
      rw [hH_old (i + 1) (by omega)] at hy
      exact lt_of_le_of_lt (Finset.le_max' _ _ ha)
        (lt_of_lt_of_le (st.hlt i (by omega)) (Finset.min'_le _ _ hy))
  have hy' : ∀ i ≤ n + 1, y' i = ∑ t ∈ H' i, x t := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [hy_new, hH_new]; exact hy_sum.symm
    · rw [hy_old i (by omega), hH_old i (by omega)]; exact st.hy i (by omega)
  have hy_ne' : ∀ i ≤ n + 1, y' i ≠ 0 := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [hy_new]; exact hy_ne
    · rw [hy_old i (by omega)]; exact st.hy_ne i (by omega)
  have hFS' : ∀ S : Finset ℕ, S.Nonempty → (∀ i ∈ S, i ≤ n + 1) →
      (∑ i ∈ S, y' i) ∈ Ultrafilter.betaAddStar p A := fun S hS hSn ↦ by
    let S₀ := S.erase (n + 1)
    have hS₀_le : ∀ i ∈ S₀, i ≤ n := fun i hi ↦ by
      have := hSn i (Finset.mem_of_mem_erase hi)
      have := Finset.ne_of_mem_erase hi
      omega
    have hsum_old : ∑ i ∈ S₀, y' i = ∑ i ∈ S₀, st.y i :=
      Finset.sum_congr rfl fun i hi ↦ hy_old i (hS₀_le i hi)
    by_cases hlast : n + 1 ∈ S
    · rw [← Finset.insert_erase hlast, Finset.sum_insert (Finset.notMem_erase _ _),
        hy_new, hsum_old]
      rcases S₀.eq_empty_or_nonempty with hempty | hS₀
      · simp [hempty, hy_star]
      · have hsE₁ : (∑ i ∈ S₀, st.y i) ∈ E₁ := Finset.mem_image.mpr ⟨S₀, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr fun i hi ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hS₀_le i hi)), hS₀⟩, rfl⟩
        rw [add_comm]
        exact Set.mem_leftAddPreimageSet_iff.mp (Set.mem_iInter₂.mp hy_E₁ _ hsE₁)
    · have hSeq : S = S₀ := (Finset.erase_eq_of_notMem hlast).symm
      rw [hSeq, hsum_old]
      exact st.hFS S₀ (hSeq ▸ hS) hS₀_le
  have hFP' : ∀ S : Finset ℕ, S.Nonempty → (∀ i ∈ S, i ≤ n + 1) → (∏ i ∈ S, y' i) ∈ A :=
    fun S hS hSn ↦ by
      let S₀ := S.erase (n + 1)
      have hS₀_le : ∀ i ∈ S₀, i ≤ n := fun i hi ↦ by
        have := hSn i (Finset.mem_of_mem_erase hi)
        have := Finset.ne_of_mem_erase hi
        omega
      have hprod_old : ∏ i ∈ S₀, y' i = ∏ i ∈ S₀, st.y i :=
        Finset.prod_congr rfl fun i hi ↦ hy_old i (hS₀_le i hi)
      by_cases hlast : n + 1 ∈ S
      · rw [← Finset.insert_erase hlast, Finset.prod_insert (Finset.notMem_erase _ _),
          hy_new, hprod_old]
        rcases S₀.eq_empty_or_nonempty with hempty | hS₀
        · simpa [hempty] using Ultrafilter.betaAddStar_subset p A hy_star
        · have hsE₂ : (∏ i ∈ S₀, st.y i) ∈ E₂ := Finset.mem_image.mpr ⟨S₀, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr fun i hi ↦
              Finset.mem_range.mpr (Nat.lt_succ_of_le (hS₀_le i hi)), hS₀⟩, rfl⟩
          rw [mul_comm]
          exact Set.mem_leftPreimageSet_iff.mp (Set.mem_iInter₂.mp hy_E₂ _ hsE₂)
      · have hSeq : S = S₀ := (Finset.erase_eq_of_notMem hlast).symm
        rw [hSeq, hprod_old]
        exact st.hFP S₀ (hSeq ▸ hS) hS₀_le
  exact ⟨⟨H', hH', hlt', y', hy', hy_ne', hFS', hFP'⟩, fun i hi ↦ ⟨hH_old i hi, hy_old i hi⟩⟩

private lemma exists_sumSubsystem_of_idempotent_tailFinsetSums
    {x : ℕ+ → GaussianInt} {A : Set GaussianInt} {p : Ultrafilter GaussianInt}
    (hp_tail : p ∈ Ultrafilter.tailFinsetSumsClosure x) (hp_idem : p + p = p)
    (hp_rem : p ∈ Ultrafilter.remainderSet GaussianInt) (hp_A : A ∈ p)
    (hp_pre : ∀ z : GaussianInt, z ≠ 0 → Set.leftPreimageSet z A ∈ p) :
    ∃ y : ℕ+ → GaussianInt, IsSumSubsystem y x ∧ finiteSums y ∪ finiteProducts y ⊆ A := by
  classical
  have hbase := (subsystemState_base hp_tail hp_idem hp_rem hp_A).some
  let tower : (n : ℕ) → SubsystemState x p A n :=
    Nat.rec hbase fun _ st ↦ (subsystemState_step hp_tail hp_idem hp_rem hp_A hp_pre st).choose
  have hstep_coh : ∀ (n i : ℕ), i ≤ n →
      (tower (n + 1)).H i = (tower n).H i ∧ (tower (n + 1)).y i = (tower n).y i := fun n i hi ↦
    (subsystemState_step hp_tail hp_idem hp_rem hp_A hp_pre (tower n)).choose_spec i hi
  have hcoh : ∀ {n m : ℕ}, n ≤ m → ∀ i ≤ n,
      (tower m).H i = (tower n).H i ∧ (tower m).y i = (tower n).y i := by
    intro n m hnm
    induction hnm with
    | refl => intro _ _; exact ⟨rfl, rfl⟩
    | @step k hk ih =>
      intro i hi
      have h1 := hstep_coh k i (le_trans hi hk)
      have h2 := ih i hi
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  let H : ℕ+ → Finset ℕ+ := fun k ↦ (tower ((k : ℕ) - 1)).H ((k : ℕ) - 1)
  let y : ℕ+ → GaussianInt := fun k ↦ (tower ((k : ℕ) - 1)).y ((k : ℕ) - 1)
  have hH_at : ∀ {N : ℕ} (k : ℕ+), (k : ℕ) - 1 ≤ N →
      H k = (tower N).H ((k : ℕ) - 1) ∧ y k = (tower N).y ((k : ℕ) - 1) := fun k hk ↦ by
    have hc := hcoh hk ((k : ℕ) - 1) le_rfl
    exact ⟨hc.1.symm, hc.2.symm⟩
  have hH_ne : ∀ k : ℕ+, (H k).Nonempty := fun k ↦ (tower ((k : ℕ) - 1)).hH _ le_rfl
  have hH_lt : ∀ k : ℕ+, (H k).max' (hH_ne k) < (H (k + 1)).min' (hH_ne (k + 1)) := fun k ↦ by
    have hk_pos := k.pos
    have hn1 : (k : ℕ) - 1 ≤ (k : ℕ) := Nat.sub_le _ _
    have hn2 : ((k + 1 : ℕ+) : ℕ) - 1 = (k : ℕ) := by rw [PNat.add_coe, PNat.one_coe]; omega
    have h1 := (hH_at k hn1).1
    have hk_add : (k : ℕ) - 1 + 1 = (k : ℕ) := by omega
    have h2 : H (k + 1) = (tower (k : ℕ)).H ((k : ℕ) - 1 + 1) := by
      dsimp only [H]; rw [hn2, hk_add]
    have hlt := (tower (k : ℕ)).hlt ((k : ℕ) - 1) (by omega)
    rw [Finset.lt_min'_iff]
    intro y hy
    rw [Finset.max'_lt_iff]
    intro a ha
    rw [h1] at ha
    rw [h2] at hy
    exact lt_of_le_of_lt (Finset.le_max' _ _ ha) (lt_of_lt_of_le hlt (Finset.min'_le _ _ hy))
  refine ⟨y, isSumSubsystem_iff_sum.mpr
    ⟨H, hH_ne, hH_lt, fun k ↦ (tower ((k : ℕ) - 1)).hy _ le_rfl⟩, ?_⟩
  let e : ℕ+ ↪ ℕ := ⟨fun k ↦ (k : ℕ) - 1, fun {a b} h ↦
    PNat.eq (by dsimp at h; have := a.pos; have := b.pos; omega)⟩
  rintro s (hs | hs)
  · rcases mem_finiteSums_iff_sum.mp hs with ⟨K, hK, rfl⟩
    let S : Finset ℕ := K.map e
    have hS : S.Nonempty := hK.map
    let N : ℕ := S.max' hS
    have hSN : ∀ i ∈ S, i ≤ N := fun i hi ↦ Finset.le_max' S i hi
    have hsum_eq : ∑ k ∈ K, y k = ∑ i ∈ S, (tower N).y i := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun k hk ↦
        (hH_at k (hSN (e k) (Finset.mem_map_of_mem e hk))).2
    rw [hsum_eq]
    exact Ultrafilter.betaAddStar_subset p A ((tower N).hFS S hS hSN)
  · rcases mem_finiteProducts_iff.mp hs with ⟨K, hK, rfl⟩
    let S : Finset ℕ := K.map e
    have hS : S.Nonempty := hK.map
    let N : ℕ := S.max' hS
    have hSN : ∀ i ∈ S, i ≤ N := fun i hi ↦ Finset.le_max' S i hi
    have hprod_eq : ∏ k ∈ K, y k = ∏ i ∈ S, (tower N).y i := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun k hk ↦
        (hH_at k (hSN (e k) (Finset.mem_map_of_mem e hk))).2
    rw [hprod_eq]
    exact (tower N).hFP S hS hSN

/-- If `x : ℕ+ → GaussianInt` is a minimal sequence and `A ⊆ GaussianInt` is additively
`central*`, then there exists a sum subsystem `y` of `x` with `finiteSums y ∪ finiteProducts y ⊆ A`.
-/
theorem centralStar_minimalSeq_gaussianInt {x : ℕ+ → GaussianInt} (hx : IsMinimalSeq x)
    {A : Set GaussianInt} (hA : Set.IsAddCentralStarSet A) :
    ∃ y : ℕ+ → GaussianInt, IsSumSubsystem y x ∧ finiteSums y ∪ finiteProducts y ⊆ A := by
  have : Infinite GaussianInt := infinite_gaussianInt
  obtain ⟨p, hp_tail, hp_min⟩ := isMinimalSeq_iff_exists_minimalIdempotent.mp hx
  have hpK : p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt) :=
    (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp_min).1
  have hp_rem : p ∈ Ultrafilter.remainderSet GaussianInt :=
    Ultrafilter.addMinimalIdeal_subset_remainderSet_of_isCancelAdd hpK
  have hp_pre : ∀ z : GaussianInt, z ≠ 0 → Set.leftPreimageSet z A ∈ p := fun z hz ↦
    isAddCentralStarSet_leftMulPreimage_gaussianInt hA hz p hp_min
  exact exists_sumSubsystem_of_idempotent_tailFinsetSums hp_tail hp_min.add_self hp_rem
    (hA p hp_min) hp_pre

/-- If `x : ℕ+ → GaussianInt` is an almost minimal sequence and `A ⊆ GaussianInt` is an additive
`C*`-set, then there exists a sum subsystem `y` of `x` with
`finiteSums y ∪ finiteProducts y ⊆ A`. -/
theorem cStar_almostMinimalSeq_gaussianInt {x : ℕ+ → GaussianInt} (hx : IsAlmostMinimalSeq x)
    {A : Set GaussianInt} (hA : Set.IsAddCStarSet A) :
    ∃ y : ℕ+ → GaussianInt, IsSumSubsystem y x ∧ finiteSums y ∪ finiteProducts y ⊆ A := by
  have htfae := (almostMinimalSeq_tfae_gaussianInt x).out 1 3
  obtain ⟨p, ⟨hp_tail, hpJ⟩, hp_idem⟩ := htfae.mp hx
  have hx₀ : ∃ x₀ : GaussianInt, ∀ n : ℕ+, (n : ℕ) • x₀ ≠ 0 := ⟨1, fun n h ↦ by
    have hre := congrArg Zsqrtd.re h
    simp only [Zsqrtd.re_zero] at hre
    have hns : ((n : ℕ) • (1 : GaussianInt)).re = (n : ℤ) := by simp [nsmul_eq_mul]
    rw [hns] at hre
    exact n.ne_zero (Int.natCast_eq_zero.mp hre)⟩
  have hp_rem : p ∈ Ultrafilter.remainderSet GaussianInt :=
    Ultrafilter.addJUltrafilters_subset_remainderSet hx₀ hpJ
  have hp_pre : ∀ z : GaussianInt, z ≠ 0 → Set.leftPreimageSet z A ∈ p := fun z hz ↦
    isAddCStarSet_leftMulPreimage_gaussianInt hA hz p hpJ hp_idem
  exact exists_sumSubsystem_of_idempotent_tailFinsetSums hp_tail hp_idem hp_rem
    (hA p hpJ hp_idem) hp_pre

/-- Intended-domain joint non-vacuity witness for the combined `FS ∪ FP` subsystem theorems in
`GaussianInt`: `interleaveGaussianInt (fun n ↦ (n : ℤ))` is minimal (hence almost minimal) and
`{w : GaussianInt | (1 + Zsqrtd.sqrtd) ∣ w}` is a proper additive `C*`-set (hence `central*`),
jointly inhabiting both main Gaussian integer theorems. -/
theorem exists_nontrivial_gaussianInt_main_witnesses :
    ∃ (x : ℕ+ → GaussianInt) (A : Set GaussianInt),
      IsMinimalSeq x ∧ IsAlmostMinimalSeq x ∧
      Set.IsAddCStarSet A ∧ Set.IsAddCentralStarSet A ∧
      A ≠ Set.univ ∧
      (∃ y : ℕ+ → GaussianInt, IsSumSubsystem y x ∧ finiteSums y ∪ finiteProducts y ⊆ A) := by
  have hthick : Set.IsAddThickSet {z : ℤ | (0 : ℤ) < z} := by
    intro F
    refine ⟨(∑ t ∈ F, |t|) + 1, fun t ht ↦ ?_⟩
    have hle : |t| ≤ ∑ u ∈ F, |u| :=
      Finset.single_le_sum (f := fun u : ℤ ↦ |u|) (fun _ _ ↦ abs_nonneg _) ht
    have hneg : -|t| ≤ t := neg_abs_le t
    change 0 < t + ((∑ u ∈ F, |u|) + 1)
    omega
  obtain ⟨p, hpK, hp_pos⟩ :=
    Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hthick.isAddPiecewiseSyndeticSet
  have hp_rem : p ∈ Ultrafilter.remainderSet ℤ :=
    Ultrafilter.addMinimalIdeal_subset_remainderSet_of_isCancelAdd hpK
  have hx_min_int : IsMinimalSeq (fun n : ℕ+ ↦ (n : ℤ)) := by
    refine ⟨p, Ultrafilter.mem_tailFinsetSumsClosure_iff.mpr fun m ↦ ?_, hpK⟩
    have hfin : (((Finset.range (m : ℕ)).image fun k : ℕ ↦ (k : ℤ) : Finset ℤ) : Set ℤ).Finite :=
      Finset.finite_toSet _
    have hnot : (((Finset.range (m : ℕ)).image fun k : ℕ ↦ (k : ℤ) : Finset ℤ) : Set ℤ) ∉ p :=
      Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp_rem _ hfin
    have hsub : {z : ℤ | (0 : ℤ) < z} ⊆
        (((Finset.range (m : ℕ)).image fun k : ℕ ↦ (k : ℤ) : Finset ℤ) : Set ℤ) ∪
          Set.tailFinsetSums (fun n : ℕ+ ↦ (n : ℤ)) m := by
      intro z hz
      change (0 : ℤ) < z at hz
      by_cases hzm : z < (m : ℤ)
      · left
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z.toNat, Finset.mem_range.mpr ?_, ?_⟩) <;>
          omega
      · right
        have hge : (m : ℤ) ≤ z := le_of_not_gt hzm
        let k : ℕ+ := ⟨z.toNat, by have := m.pos; omega⟩
        refine mem_tailFinsetSums_iff_sum.mpr ⟨{k}, Finset.singleton_nonempty k, fun t ht ↦ ?_, ?_⟩
        · rw [Finset.mem_singleton.mp ht]
          change (m : ℕ) ≤ z.toNat
          omega
        · rw [Finset.sum_singleton]
          change (z.toNat : ℤ) = z
          omega
    exact (Ultrafilter.union_mem_iff.mp (Filter.mem_of_superset hp_pos hsub)).resolve_left hnot
  let x : ℕ+ → GaussianInt := interleaveGaussianInt (fun n : ℕ+ ↦ (n : ℤ))
  have hx_min : IsMinimalSeq x := isMinimalSeq_interleaveGaussianInt hx_min_int
  have hx_amin : IsAlmostMinimalSeq x := hx_min.isAlmostMinimalSeq
  let z₀ : GaussianInt := 1 + Zsqrtd.sqrtd
  have hz₀ : z₀ ≠ 0 := fun h ↦ by
    have hre := congrArg Zsqrtd.re h
    simp [z₀] at hre
  let A : Set GaussianInt := {w : GaussianInt | z₀ ∣ w}
  have hA_ip : A.IsIPStar := isIPStar_mul_univ_gaussianInt hz₀
  have hA_cstar : Set.IsAddCStarSet A := hA_ip.isAddCStarSet
  have hA_cent : Set.IsAddCentralStarSet A := hA_cstar.isAddCentralStarSet
  have hA_ne : A ≠ Set.univ := fun h ↦ by
    have h1 : (1 : GaussianInt) ∈ A := h ▸ Set.mem_univ 1
    rcases h1 with ⟨q, hq⟩
    have hnorm := congrArg Zsqrtd.norm hq
    rw [Zsqrtd.norm_one, Zsqrtd.norm_mul] at hnorm
    have hz₀_norm : z₀.norm = 2 := by
      simp [z₀, Zsqrtd.norm_def]
    rw [hz₀_norm] at hnorm
    omega
  exact ⟨x, A, hx_min, hx_amin, hA_cstar, hA_cent, hA_ne,
    centralStar_minimalSeq_gaussianInt hx_min hA_cent⟩

end CombinedSubsystems

end Papers.arxiv_2010_10306
