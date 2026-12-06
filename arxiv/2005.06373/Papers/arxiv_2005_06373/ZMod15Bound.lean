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

public import Papers.arxiv_2005_06373.SchurRing

import Mathlib.Data.ZMod.Basic

/-!
# Unconditional Upper Bound on $\Omega(15)$ for `arXiv:2005.06373`

This module proves the upper bound `schurRingCount 15 ≤ 21` purely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), without invoking the Leung--Man--Hendrickson cyclic
classification megatheorem. Every Schur ring over $\mathcal{Z}_{15}$ induces a symmetric partition
of the $7$ inverse pairs $\{\pm 1\}, \dots, \{\pm 7\}$ satisfying the Schur-ring structure-constant
condition; exhaustive kernel-verified enumeration over all $B_7 = 877$ restricted-growth partitions
leaves $8$ symmetric partitions and $21$ total valid refinements.

## Main declarations

* `schurRingCount_fifteen_le`: $\Omega(15) \le 21$, proved solely under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Supports the standard-Lean-axioms counterexample `cor_main_two_pow_j_counterexample` to
    Corollary 1.2 at $(p, q) = (3, 5)$ in `SemiprimeCorollaries.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (setSum coeff_setSum superclassFactorCount
  superclassFactorCount_def)

section ZMod15Enumeration

private abbrev Z15 := Multiplicative (ZMod 15)

private def toZ15 (n : ℕ) : Z15 := Multiplicative.ofAdd (n : ZMod 15)

private lemma toZ15_zero : toZ15 0 = 1 := rfl

private lemma toZ15_mul (a b : ℕ) : toZ15 a * toZ15 b = toZ15 ((a + b) % 15) := by
  change Multiplicative.ofAdd ((a : ZMod 15) + (b : ZMod 15)) =
    Multiplicative.ofAdd (((a + b) % 15 : ℕ) : ZMod 15)
  congr 1
  rw [← Nat.cast_add, ZMod.natCast_mod]

private lemma toZ15_inv_pos {a : ℕ} (ha1 : 1 ≤ a) (ha15 : a < 15) :
    (toZ15 a)⁻¹ = toZ15 (15 - a) := by
  change Multiplicative.ofAdd (-(a : ZMod 15)) = Multiplicative.ofAdd (((15 - a : ℕ) : ZMod 15))
  congr 1
  rw [Nat.cast_sub (by omega : a ≤ 15), show ((15 : ℕ) : ZMod 15) = 0 from rfl, zero_sub]

private lemma toZ15_inj {a b : ℕ} (ha : a < 15) (hb : b < 15) (h : toZ15 a = toZ15 b) :
    a = b := by
  have h1 : (a : ZMod 15) = (b : ZMod 15) := Multiplicative.ofAdd.injective h
  have h2 := congrArg ZMod.val h1
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h2

private lemma exists_lt15_toZ15 (x : Z15) : ∃ n < 15, toZ15 n = x := by
  refine ⟨(Multiplicative.toAdd x).val, ZMod.val_lt _, ?_⟩
  change Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod 15) = x
  rw [ZMod.natCast_zmod_val]
  rfl

private lemma getD_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_of_ge {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private def countMod15Aux (B : List ℕ) (a z : ℕ) : ℕ :=
  B.foldl (fun acc b ↦ if a + b == z || a + b == z + 15 then acc + 1 else acc) 0

private def countMod15 (A B : List ℕ) (z : ℕ) : ℕ :=
  A.foldl (fun acc a ↦ acc + countMod15Aux B a z) 0

private lemma mod15_beq_iff {a b z : ℕ} (ha : a < 15) (hb : b < 15) (hz : z < 15) :
    (a + b == z || a + b == z + 15) = true ↔ (a + b) % 15 = z := by
  simp only [Bool.or_eq_true, beq_iff_eq]
  omega

private lemma foldl_add_init {α : Type*} (f : α → ℕ) (l : List α) (n : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) n = n + l.foldl (fun acc x ↦ acc + f x) 0 := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (n + f x), ih (f x), Nat.add_assoc]

private lemma foldl_count_init (B : List ℕ) (a z n : ℕ) :
    B.foldl (fun acc b ↦ if a + b == z || a + b == z + 15 then acc + 1 else acc) n =
      n + countMod15Aux B a z := by
  unfold countMod15Aux
  induction B generalizing n with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons]
    by_cases h : (a + b == z || a + b == z + 15) = true
    · simp only [h, ↓reduceIte]
      rw [ih (n + 1), ih 1]
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih n

private lemma countMod15Aux_eq_card (B : List ℕ) (hB : B.Nodup) (hBlt : ∀ b ∈ B, b < 15)
    {a z : ℕ} (ha : a < 15) (hz : z < 15) :
    countMod15Aux B a z = (B.toFinset.filter (fun b ↦ (a + b) % 15 = z)).card := by
  induction B with
  | nil => simp [countMod15Aux]
  | cons b bs ih =>
    rw [List.nodup_cons] at hB
    have hb15 : b < 15 := hBlt b List.mem_cons_self
    have hbs15 : ∀ x ∈ bs, x < 15 := fun x hx ↦ hBlt x (List.mem_cons_of_mem b hx)
    have hstep : countMod15Aux (b :: bs) a z =
        (if (a + b == z || a + b == z + 15) = true then 1 else 0) + countMod15Aux bs a z := by
      unfold countMod15Aux
      rw [List.foldl_cons]
      split_ifs
      · exact foldl_count_init bs a z 1
      · simp
    rw [hstep, ih hB.2 hbs15, List.toFinset_cons, Finset.filter_insert]
    have hnot : b ∉ bs.toFinset.filter (fun x ↦ (a + x) % 15 = z) := fun h ↦
      hB.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
    by_cases h : (a + b) % 15 = z
    · have hbool : (a + b == z || a + b == z + 15) = true := (mod15_beq_iff ha hb15 hz).mpr h
      simp only [hbool, ↓reduceIte, h, Finset.card_insert_of_notMem hnot]
      omega
    · have hbool : (a + b == z || a + b == z + 15) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ h ((mod15_beq_iff ha hb15 hz).mp ht)
      simp only [hbool, Bool.false_eq_true, ↓reduceIte, h, zero_add]

private lemma countMod15_eq_card (A B : List ℕ) (hA : A.Nodup) (hB : B.Nodup)
    (hAlt : ∀ a ∈ A, a < 15) (hBlt : ∀ b ∈ B, b < 15) {z : ℕ} (hz : z < 15) :
    countMod15 A B z =
      ((A.toFinset ×ˢ B.toFinset).filter (fun p ↦ (p.1 + p.2) % 15 = z)).card := by
  induction A with
  | nil => simp [countMod15]
  | cons a as ih =>
    rw [List.nodup_cons] at hA
    have ha15 : a < 15 := hAlt a List.mem_cons_self
    have has15 : ∀ x ∈ as, x < 15 := fun x hx ↦ hAlt x (List.mem_cons_of_mem a hx)
    have hstep : countMod15 (a :: as) B z = countMod15Aux B a z + countMod15 as B z := by
      unfold countMod15
      rw [List.foldl_cons, zero_add, foldl_add_init]
    rw [hstep, ih hA.2 has15, countMod15Aux_eq_card B hB hBlt ha15 hz]
    let mkA : ℕ ↪ ℕ × ℕ := ⟨Prod.mk a, fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hprod : (a :: as).toFinset ×ˢ B.toFinset =
        (B.toFinset.map mkA) ∪ (as.toFinset ×ˢ B.toFinset) := by
      ext ⟨x, y⟩
      simp only [List.toFinset_cons, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_map]
      change (x = a ∨ x ∈ as.toFinset) ∧ y ∈ B.toFinset ↔
        (∃ y' ∈ B.toFinset, (a, y') = (x, y)) ∨ x ∈ as.toFinset ∧ y ∈ B.toFinset
      constructor
      · rintro ⟨rfl | hxa, hy⟩
        · exact Or.inl ⟨y, hy, rfl⟩
        · exact Or.inr ⟨hxa, hy⟩
      · rintro (⟨y', hy', hEq⟩ | ⟨hxa, hy⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
          exact ⟨Or.inl rfl, hy'⟩
        · exact ⟨Or.inr hxa, hy⟩
    rw [hprod, Finset.filter_union]
    have hdisj : Disjoint
        ((B.toFinset.map mkA).filter (fun p ↦ (p.1 + p.2) % 15 = z))
        ((as.toFinset ×ˢ B.toFinset).filter (fun p ↦ (p.1 + p.2) % 15 = z)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter, Finset.mem_map] at hp1
      rw [Finset.mem_filter, Finset.mem_product] at hp2
      obtain ⟨⟨b, _, rfl⟩, _⟩ := hp1
      exact hA.1 (List.mem_toFinset.mp hp2.1.1)
    rw [Finset.card_union_of_disjoint hdisj]
    congr 1
    refine Finset.card_bij (fun b _ ↦ (a, b)) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_map.mpr ⟨b, hb.1, rfl⟩, hb.2⟩
    · intro b₁ _ b₂ _ h; exact (Prod.ext_iff.mp h).2
    · rintro ⟨x, b⟩ h
      rw [Finset.mem_filter, Finset.mem_map] at h
      obtain ⟨⟨b', hb', hEq⟩, hmod⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
      exact ⟨b', Finset.mem_filter.mpr ⟨hb', hmod⟩, rfl⟩

private lemma countMod15_eq_superclassFactorCount {A B : List ℕ} (hA : A.Nodup) (hB : B.Nodup)
    (hAlt : ∀ a ∈ A, a < 15) (hBlt : ∀ b ∈ B, b < 15)
    {I J : Set Z15} (hI : ∀ a < 15, toZ15 a ∈ I ↔ a ∈ A) (hJ : ∀ b < 15, toZ15 b ∈ J ↔ b ∈ B)
    {z : ℕ} (hz : z < 15) :
    countMod15 A B z = superclassFactorCount I J (toZ15 z) := by
  classical
  rw [countMod15_eq_card A B hA hB hAlt hBlt hz, superclassFactorCount_def]
  refine Finset.card_bij (fun p _ ↦ (toZ15 p.1, toZ15 p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_toFinset] at hp
    rw [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset]
    refine ⟨⟨(hI a (hAlt a hp.1.1)).mpr hp.1.1, (hJ b (hBlt b hp.1.2)).mpr hp.1.2⟩, ?_⟩
    rw [toZ15_mul, hp.2]
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
    rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_toFinset] at hp₁ hp₂
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hEq
    exact Prod.ext (toZ15_inj (hAlt a₁ hp₁.1.1) (hAlt a₂ hp₂.1.1) h1)
      (toZ15_inj (hBlt b₁ hp₁.1.2) (hBlt b₂ hp₂.1.2) h2)
  · rintro ⟨x, y⟩ hxy
    rw [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset] at hxy
    obtain ⟨a, ha, rfl⟩ := exists_lt15_toZ15 x
    obtain ⟨b, hb, rfl⟩ := exists_lt15_toZ15 y
    refine ⟨(a, b), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_toFinset]
    refine ⟨⟨(hI a ha).mp hxy.1.1, (hJ b hb).mp hxy.1.2⟩, ?_⟩
    have hmul : toZ15 ((a + b) % 15) = toZ15 z := by rw [← toZ15_mul]; exact hxy.2
    exact toZ15_inj (Nat.mod_lt _ (by omega)) hz hmul

private def symBlockElems (rgf : List ℕ) (b : ℕ) : List ℕ :=
  (List.range 7).flatMap fun i ↦
    if rgf.getD i 99 == b then [i + 1, 14 - i] else []

private def isSymSchur15 (rgf : List ℕ) : Bool :=
  let m := rgf.foldl max 0
  let blocks := (List.range (m + 1)).map (symBlockElems rgf)
  blocks.all fun A ↦
    blocks.all fun B ↦
      (List.range (m + 1)).all fun b3 ↦
        match (List.range 7).filter (fun i ↦ rgf.getD i 99 == b3) with
        | [] => true
        | i0 :: rest =>
          let c0 := countMod15 A B (i0 + 1)
          rest.all fun i ↦ countMod15 A B (i + 1) == c0

private def stepRGF (acc : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  acc.flatMap fun (xs, m) ↦
    (List.range (m + 2)).map fun v ↦ (xs ++ [v], max m v)

private def iterRGF : ℕ → List (List ℕ × ℕ)
  | 0 => [([0], 0)]
  | n + 1 => stepRGF (iterRGF n)

private def allRGF7 : List (List ℕ) := (iterRGF 6).map Prod.fst

private def validSym15 : List (List ℕ) := allRGF7.filter isSymSchur15

private def branchSym (p : List ℕ × ℕ) (k : ℕ) : List (List ℕ) :=
  let rec go : ℕ → List (List ℕ × ℕ) → List (List ℕ × ℕ)
    | 0, acc => acc
    | n + 1, acc => go n (stepRGF acc)
  ((go k [p]).map Prod.fst).filter isSymSchur15

private lemma stepRGF_append (l₁ l₂ : List (List ℕ × ℕ)) :
    stepRGF (l₁ ++ l₂) = stepRGF l₁ ++ stepRGF l₂ :=
  List.flatMap_append

private lemma validSym15_b1 :
    branchSym ([0, 0, 0], 0) 4 = [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0]] := by decide

private lemma validSym15_b2 :
    branchSym ([0, 0, 1], 1) 4 =
      [[0, 0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 2, 0], [0, 0, 1, 0, 2, 1, 0]] := by decide

private lemma validSym15_b3 : branchSym ([0, 1, 0], 1) 4 = [] := by decide

private lemma validSym15_b4 : branchSym ([0, 1, 1], 1) 4 = [[0, 1, 1, 0, 2, 0, 1]] := by decide

private lemma validSym15_b5a :
    branchSym ([0, 1, 2, 0], 2) 3 = [[0, 1, 2, 0, 3, 4, 1]] := by decide

private lemma validSym15_b5b : branchSym ([0, 1, 2, 1], 2) 3 = [] := by decide

private lemma validSym15_b5c : branchSym ([0, 1, 2, 2], 2) 3 = [] := by decide

private lemma validSym15_b5d :
    branchSym ([0, 1, 2, 3], 3) 3 = [[0, 1, 2, 3, 4, 5, 6]] := by decide

private lemma validSym15_eq :
    validSym15 =
      [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0],
       [0, 0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 2, 0], [0, 0, 1, 0, 2, 1, 0],
       [0, 1, 1, 0, 2, 0, 1], [0, 1, 2, 0, 3, 4, 1], [0, 1, 2, 3, 4, 5, 6]] := by
  have hiter2 : iterRGF 2 =
      [([0, 0, 0], 0), ([0, 0, 1], 1), ([0, 1, 0], 1), ([0, 1, 1], 1), ([0, 1, 2], 2)] := by
    decide
  have hstep5 : stepRGF [([0, 1, 2], 2)] =
      [([0, 1, 2, 0], 2), ([0, 1, 2, 1], 2), ([0, 1, 2, 2], 2), ([0, 1, 2, 3], 3)] := by
    decide
  have hgo4 : ∀ p,
      ((stepRGF (stepRGF (stepRGF (stepRGF [p])))).map Prod.fst).filter isSymSchur15 =
        branchSym p 4 := fun _ ↦ rfl
  have hgo3 : ∀ p,
      ((stepRGF (stepRGF (stepRGF [p]))).map Prod.fst).filter isSymSchur15 =
        branchSym p 3 := fun _ ↦ rfl
  unfold validSym15 allRGF7
  change ((stepRGF (stepRGF (stepRGF (stepRGF (iterRGF 2))))).map Prod.fst).filter isSymSchur15 = _
  rw [hiter2]
  have hsplit : ∀ (a b c d e : List ℕ × ℕ),
      [a, b, c, d, e] = [a] ++ ([b] ++ ([c] ++ ([d] ++ [e]))) := fun _ _ _ _ _ ↦ rfl
  rw [hsplit]
  simp only [stepRGF_append, List.map_append, List.filter_append]
  rw [hgo4 ([0, 0, 0], 0), hgo4 ([0, 0, 1], 1), hgo4 ([0, 1, 0], 1), hgo4 ([0, 1, 1], 1),
    validSym15_b1, validSym15_b2, validSym15_b3, validSym15_b4, hstep5]
  have hsplit4 : ∀ (a b c d : List ℕ × ℕ),
      [a, b, c, d] = [a] ++ ([b] ++ ([c] ++ [d])) := fun _ _ _ _ ↦ rfl
  rw [hsplit4]
  simp only [stepRGF_append, List.map_append, List.filter_append]
  rw [hgo3, hgo3, hgo3, hgo3, validSym15_b5a, validSym15_b5b, validSym15_b5c, validSym15_b5d]
  rfl

private def firstIdxOf (sym : List ℕ) (b : ℕ) : ℕ :=
  match (List.range 7).find? (fun j ↦ sym.getD j 99 == b) with
  | some j => j
  | none => 99

private def stepRef (sym : List ℕ) (i : ℕ) (acc : List (List (ℕ × ℕ))) :
    List (List (ℕ × ℕ)) :=
  let b := sym.getD i 99
  let j0 := firstIdxOf sym b
  acc.flatMap fun xs ↦
    if j0 == i then
      [xs ++ [(2 * b, 2 * b)], xs ++ [(2 * b, 2 * b + 1)]]
    else
      if xs.getD j0 (99, 99) == (2 * b, 2 * b) then
        [xs ++ [(2 * b, 2 * b)]]
      else
        [xs ++ [(2 * b, 2 * b + 1)], xs ++ [(2 * b + 1, 2 * b)]]

private def iterRef (sym : List ℕ) : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | n + 1 => stepRef sym n (iterRef sym n)

private def allRefinements (sym : List ℕ) : List (List (ℕ × ℕ)) := iterRef sym 7

private def getFullId (code : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  if x ≤ 7 then (code.getD (x - 1) (99, 99)).1 else (code.getD (14 - x) (99, 99)).2

private def fullBlockElems (code : List (ℕ × ℕ)) (c : ℕ) : List ℕ :=
  (List.range 14).filterMap fun k ↦
    if getFullId code (k + 1) == c then some (k + 1) else none

private def isFullSchur15 (code : List (ℕ × ℕ)) : Bool :=
  let blocks := ((List.range 14).map (fullBlockElems code)).filter (fun l ↦ !l.isEmpty)
  blocks.all fun A ↦
    blocks.all fun B ↦
      blocks.all fun C ↦
        match C with
        | [] => true
        | x0 :: rest =>
          let c0 := countMod15 A B x0
          rest.all fun x ↦ countMod15 A B x == c0

private def validFull15 : List (List (ℕ × ℕ)) :=
  (validSym15.flatMap allRefinements).filter isFullSchur15

private lemma ref_len_1 :
    ((allRefinements [0, 0, 0, 0, 0, 0, 0]).filter isFullSchur15).length = 1 := by decide

private lemma ref_len_2 :
    ((allRefinements [0, 0, 0, 0, 1, 0, 0]).filter isFullSchur15).length = 2 := by decide

private lemma ref_len_3 :
    ((allRefinements [0, 0, 1, 0, 0, 1, 0]).filter isFullSchur15).length = 2 := by decide

private lemma ref_len_4 :
    ((allRefinements [0, 0, 1, 0, 0, 2, 0]).filter isFullSchur15).length = 4 := by decide

private lemma ref_len_5 :
    ((allRefinements [0, 0, 1, 0, 2, 1, 0]).filter isFullSchur15).length = 3 := by decide

private lemma ref_len_6 :
    ((allRefinements [0, 1, 1, 0, 2, 0, 1]).filter isFullSchur15).length = 4 := by decide

private lemma ref_len_7 :
    ((allRefinements [0, 1, 2, 0, 3, 4, 1]).filter isFullSchur15).length = 3 := by decide

private lemma ref_len_8 :
    ((allRefinements [0, 1, 2, 3, 4, 5, 6]).filter isFullSchur15).length = 2 := by decide

private lemma validFull15_length : validFull15.length = 21 := by
  unfold validFull15
  rw [validSym15_eq]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
    List.length_append, ref_len_1, ref_len_2, ref_len_3, ref_len_4, ref_len_5, ref_len_6,
    ref_len_7, ref_len_8]

section Bridge

private noncomputable def cls (S : SchurRing Z15) (x : Z15) : Set Z15 :=
  (S.isPartition_classes.2 x).choose

private lemma cls_mem (S : SchurRing Z15) (x : Z15) : cls S x ∈ S.classes :=
  (S.isPartition_classes.2 x).choose_spec.1.1

private lemma mem_cls_self (S : SchurRing Z15) (x : Z15) : x ∈ cls S x :=
  (S.isPartition_classes.2 x).choose_spec.1.2

private lemma cls_eq_of_mem (S : SchurRing Z15) {x y : Z15} (hy : y ∈ cls S x) :
    cls S y = cls S x :=
  S.eq_of_mem_classes_of_mem (cls_mem S y) (cls_mem S x) (mem_cls_self S y) hy

private lemma cls_eq_iff (S : SchurRing Z15) (x y : Z15) :
    cls S x = cls S y ↔ y ∈ cls S x :=
  ⟨fun h ↦ h ▸ mem_cls_self S y, fun hy ↦ (cls_eq_of_mem S hy).symm⟩

private lemma invSet_cls (S : SchurRing Z15) (x : Z15) :
    invSet (cls S x) = cls S x⁻¹ := by
  apply S.eq_of_mem_classes_of_mem (S.inv_mem_classes _ (cls_mem S x)) (cls_mem S x⁻¹)
  · rw [mem_invSet, inv_inv]; exact mem_cls_self S x
  · exact mem_cls_self S x⁻¹

private lemma cls_one (S : SchurRing Z15) : cls S 1 = {1} :=
  S.eq_of_mem_classes_of_mem (cls_mem S 1) S.singleton_one_mem_classes (mem_cls_self S 1) rfl

private noncomputable def symCls (S : SchurRing Z15) (i : Fin 7) : Set Z15 :=
  cls S (toZ15 (i.1 + 1)) ∪ cls S (toZ15 (14 - i.1))

private lemma symCls_eq_union_inv (S : SchurRing Z15) (i : Fin 7) :
    symCls S i = cls S (toZ15 (i.1 + 1)) ∪ invSet (cls S (toZ15 (i.1 + 1))) := by
  unfold symCls
  rw [invSet_cls, toZ15_inv_pos (by omega) (by omega), show 15 - (i.1 + 1) = 14 - i.1 by omega]

private lemma invSet_symCls (S : SchurRing Z15) (i : Fin 7) :
    invSet (symCls S i) = symCls S i := by
  rw [symCls_eq_union_inv]
  ext x
  simp only [mem_invSet, Set.mem_union, inv_inv]
  exact or_comm

private lemma mem_symCls_iff (S : SchurRing Z15) (i : Fin 7) (x : Z15) :
    x ∈ symCls S i ↔ cls S x = cls S (toZ15 (i.1 + 1)) ∨ cls S x = cls S (toZ15 (14 - i.1)) := by
  simp only [symCls, Set.mem_union, ← cls_eq_iff, eq_comm]

private lemma symCls_eq_iff (S : SchurRing Z15) (i j : Fin 7) :
    symCls S i = symCls S j ↔ toZ15 (j.1 + 1) ∈ symCls S i := by
  constructor
  · intro h; rw [h]; exact Or.inl (mem_cls_self S _)
  · intro hj
    rw [symCls_eq_union_inv S i] at hj ⊢
    rw [symCls_eq_union_inv S j]
    rcases hj with h1 | h2
    · have hEq : cls S (toZ15 (j.1 + 1)) = cls S (toZ15 (i.1 + 1)) := cls_eq_of_mem S h1
      rw [hEq]
    · have hEq : cls S (toZ15 (j.1 + 1)) = invSet (cls S (toZ15 (i.1 + 1))) := by
        rw [invSet_cls] at h2 ⊢
        exact cls_eq_of_mem S h2
      rw [hEq, invSet_invSet, Set.union_comm]

private lemma superclassFactorCount_inv_of_invSet {I J : Set Z15}
    (hI : invSet I = I) (hJ : invSet J = J) (z : Z15) :
    superclassFactorCount I J z⁻¹ = superclassFactorCount I J z := by
  classical
  rw [superclassFactorCount_def, superclassFactorCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1⁻¹, p.2⁻¹)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset] at hp ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hI, mem_invSet, inv_inv]; exact hp.1.1
    · rw [← hJ, mem_invSet, inv_inv]; exact hp.1.2
    · change a⁻¹ * b⁻¹ = z
      rw [← mul_inv, hp.2, inv_inv]
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    exact Prod.ext (inv_injective h1) (inv_injective h2)
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset] at hp
    refine ⟨(a⁻¹, b⁻¹), ?_, Prod.ext (inv_inv a) (inv_inv b)⟩
    rw [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hI, mem_invSet, inv_inv]; exact hp.1.1
    · rw [← hJ, mem_invSet, inv_inv]; exact hp.1.2
    · change a⁻¹ * b⁻¹ = z⁻¹
      rw [← mul_inv, hp.2]

private lemma superclassFactorCount_union_const (S : SchurRing Z15) {A B : Set Z15}
    (hA : A ∈ S.classes ∨ ∃ C ∈ S.classes, Disjoint C (invSet C) ∧ A = C ∪ invSet C)
    (hB : B ∈ S.classes ∨ ∃ D ∈ S.classes, Disjoint D (invSet D) ∧ B = D ∪ invSet D)
    {E : Set Z15} (hE : E ∈ S.classes) {z₁ z₂ : Z15} (hz₁ : z₁ ∈ E) (hz₂ : z₂ ∈ E) :
    superclassFactorCount A B z₁ = superclassFactorCount A B z₂ := by
  classical
  have hsum_disj : ∀ (X Y : Set Z15), Disjoint X Y →
      setSum ℚ (X ∪ Y) = setSum ℚ X + setSum ℚ Y := fun X Y hXY ↦ by
    ext g
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_setSum, coeff_setSum,
      coeff_setSum]
    by_cases hgX : g ∈ X
    · have hgY : g ∉ Y := Set.disjoint_left.mp hXY hgX
      simp [hgX, hgY]
    · by_cases hgY : g ∈ Y
      · simp [hgX, hgY]
      · simp [hgX, hgY]
  have hpair : ∀ (X Y : Set Z15), X ∈ S.classes → Y ∈ S.classes →
      (setSum ℚ X * setSum ℚ Y).coeff z₁ =
        (setSum ℚ X * setSum ℚ Y).coeff z₂ := fun X Y hX hY ↦ by
    rw [coeff_setSum_mul_eq, coeff_setSum_mul_eq,
      S.superclassFactorCount_eq_of_mem hX hY hE hz₁ hz₂]
  apply Nat.cast_injective (R := ℚ)
  rw [← coeff_setSum_mul_eq, ← coeff_setSum_mul_eq]
  rcases hA with hAm | ⟨C, hC, hCd, rfl⟩ <;> rcases hB with hBm | ⟨D, hD, hDd, rfl⟩
  · exact hpair A B hAm hBm
  · rw [hsum_disj D (invSet D) hDd, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hpair A D hAm hD, hpair A (invSet D) hAm (S.inv_mem_classes D hD)]
  · rw [hsum_disj C (invSet C) hCd, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hpair C B hC hBm, hpair (invSet C) B (S.inv_mem_classes C hC) hBm]
  · rw [hsum_disj C (invSet C) hCd, hsum_disj D (invSet D) hDd, add_mul, mul_add, mul_add]
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hpair C D hC hD, hpair C (invSet D) hC (S.inv_mem_classes D hD),
      hpair (invSet C) D (S.inv_mem_classes C hC) hD,
      hpair (invSet C) (invSet D) (S.inv_mem_classes C hC) (S.inv_mem_classes D hD)]

private lemma symCls_decomp (S : SchurRing Z15) (i : Fin 7) :
    symCls S i ∈ S.classes ∨
      ∃ C ∈ S.classes, Disjoint C (invSet C) ∧ symCls S i = C ∪ invSet C := by
  rw [symCls_eq_union_inv]
  set C := cls S (toZ15 (i.1 + 1))
  have hC : C ∈ S.classes := cls_mem S _
  by_cases hEq : C = invSet C
  · left; rw [← hEq, Set.union_self]; exact hC
  · right
    refine ⟨C, hC, ?_, rfl⟩
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hEq (S.eq_of_mem_classes_of_mem hC (S.inv_mem_classes C hC) hx1 hx2)

private lemma superclassFactorCount_symCls_const (S : SchurRing Z15) (i j k k' : Fin 7)
    (hk : symCls S k = symCls S k') :
    superclassFactorCount (symCls S i) (symCls S j) (toZ15 (k.1 + 1)) =
      superclassFactorCount (symCls S i) (symCls S j) (toZ15 (k'.1 + 1)) := by
  have hmem : toZ15 (k'.1 + 1) ∈ symCls S k := (symCls_eq_iff S k k').mp hk
  rw [symCls_eq_union_inv] at hmem
  rcases hmem with h1 | h2
  · exact superclassFactorCount_union_const S (symCls_decomp S i) (symCls_decomp S j)
      (cls_mem S _) (mem_cls_self S _) h1
  · rw [mem_invSet] at h2
    rw [← superclassFactorCount_inv_of_invSet (invSet_symCls S i) (invSet_symCls S j)
      (toZ15 (k'.1 + 1))]
    exact superclassFactorCount_union_const S (symCls_decomp S i) (symCls_decomp S j)
      (cls_mem S _) (mem_cls_self S _) h2

private noncomputable def buildRGF (S : SchurRing Z15) : ℕ → List ℕ × ℕ
  | 0 => ([0], 0)
  | n + 1 =>
    let (xs, m) := buildRGF S n
    if h : n + 1 < 7 then
      let i : Fin 7 := ⟨n + 1, h⟩
      match (List.range (n + 1)).find? (fun j ↦
          if hj : j < 7 then decide (symCls S ⟨j, hj⟩ = symCls S i) else false) with
      | some j => (xs ++ [xs.getD j 0], max m (xs.getD j 0))
      | none => (xs ++ [m + 1], m + 1)
    else (xs, m)

private lemma buildRGF_mem_iterRGF (S : SchurRing Z15) :
    ∀ n ≤ 6, buildRGF S n ∈ iterRGF n := by
  intro n hn
  induction n with
  | zero => simp [buildRGF, iterRGF]
  | succ k ih =>
    have hk6 : k ≤ 6 := by omega
    have hk7 : k + 1 < 7 := by omega
    have ihk := ih hk6
    unfold buildRGF iterRGF stepRGF
    simp only [hk7, ↓reduceDIte]
    rw [List.mem_flatMap]
    refine ⟨buildRGF S k, ihk, ?_⟩
    set p := buildRGF S k
    rw [List.mem_map]
    split
    · next j _ =>
      have hle : p.1.getD j 0 ≤ p.2 := by
        have hiter_bound : ∀ m, ∀ q ∈ iterRGF m, ∀ x ∈ q.1, x ≤ q.2 := by
          intro m
          induction m with
          | zero =>
            intro q hq x hx
            simp only [iterRGF, List.mem_singleton] at hq
            subst hq
            simp only [List.mem_singleton] at hx
            omega
          | succ r ihr =>
            intro q hq x hx
            simp only [iterRGF, stepRGF, List.mem_flatMap, List.mem_map, List.mem_range] at hq
            obtain ⟨q', hq', v, _, rfl⟩ := hq
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx' | rfl
            · exact le_trans (ihr q' hq' x hx') (le_max_left _ _)
            · exact le_max_right _ _
        by_cases hjlt : j < p.1.length
        · rw [getD_of_lt _ _ _ hjlt]
          exact hiter_bound k p ihk _ (List.getElem_mem hjlt)
        · rw [getD_of_ge _ _ _ (Nat.le_of_not_lt hjlt)]
          exact Nat.zero_le _
      exact ⟨p.1.getD j 0, List.mem_range.mpr (by omega), rfl⟩
    · exact ⟨p.2 + 1, List.mem_range.mpr (by omega), by simp⟩

private lemma buildRGF_spec (S : SchurRing Z15) :
    ∀ n, (hn : n ≤ 6) → (buildRGF S n).1.length = n + 1 ∧
      (∀ i j, (hi : i ≤ n) → (hj : j ≤ n) →
        (buildRGF S n).1.getD i 99 = (buildRGF S n).1.getD j 99 ↔
          symCls S ⟨i, by omega⟩ = symCls S ⟨j, by omega⟩) ∧
      (∀ v, (∃ i ≤ n, (buildRGF S n).1.getD i 99 = v) ↔ v ≤ (buildRGF S n).2) := by
  intro n hn
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i j hi hj
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; simp [buildRGF]
    · intro v
      simp only [buildRGF, Nat.le_zero]
      constructor
      · rintro ⟨i, hi, hv⟩
        have hi0 : i = 0 := by omega
        subst hi0; simpa using hv.symm
      · rintro rfl; exact ⟨0, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hlen, hiff, hrange⟩ := ih (by omega)
    have hk7 : k + 1 < 7 := by omega
    set p := buildRGF S k with hp_def
    have hget_prefix : ∀ (xs : List ℕ) (v i : ℕ), i < xs.length →
        (xs ++ [v]).getD i 99 = xs.getD i 99 := fun xs v i hi ↦ by
      rw [getD_of_lt _ _ _ (by simp; omega), getD_of_lt _ _ _ hi, List.getElem_append_left hi]
    have hget_last : ∀ (xs : List ℕ) (v : ℕ), (xs ++ [v]).getD xs.length 99 = v := fun xs v ↦ by
      rw [getD_of_lt _ _ _ (by simp), List.getElem_append_right (le_refl _)]
      simp
    unfold buildRGF
    rw [← hp_def]
    simp only [hk7, ↓reduceDIte]
    split
    · next j hj =>
      have hj_mem := List.mem_of_find?_eq_some hj
      have hj_sat := List.find?_some hj
      rw [List.mem_range] at hj_mem
      have hj7 : j < 7 := by omega
      simp only [hj7, ↓reduceDIte, decide_eq_true_eq] at hj_sat
      have hv_eq : p.1.getD j 0 = p.1.getD j 99 := by
        rw [getD_of_lt _ _ _ (by omega), getD_of_lt _ _ _ (by omega)]
      have hv_le : p.1.getD j 0 ≤ p.2 :=
        (hrange _).mp ⟨j, by omega, hv_eq.symm⟩
      have hlast : (p.1 ++ [p.1.getD j 0]).getD (k + 1) 99 = p.1.getD j 0 := by
        rw [← hlen]; exact hget_last p.1 _
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro a b ha hb
        rcases eq_or_lt_of_le ha with rfl | ha' <;> rcases eq_or_lt_of_le hb with rfl | hb'
        · simp
        · change (p.1 ++ [p.1.getD j 0]).getD (k + 1) 99 = (p.1 ++ [p.1.getD j 0]).getD b 99 ↔ _
          rw [hlast, hget_prefix _ _ _ (by omega), hv_eq, hiff j b (by omega) (by omega), hj_sat]
        · change (p.1 ++ [p.1.getD j 0]).getD a 99 = (p.1 ++ [p.1.getD j 0]).getD (k + 1) 99 ↔ _
          rw [hlast, hget_prefix _ _ _ (by omega), hv_eq, hiff a j (by omega) (by omega), hj_sat]
        · rw [hget_prefix _ _ _ (by omega), hget_prefix _ _ _ (by omega)]
          exact hiff a b (by omega) (by omega)
      · intro v
        rw [max_eq_left hv_le]
        constructor
        · rintro ⟨i, hi, hiv⟩
          rcases eq_or_lt_of_le hi with rfl | hi'
          · change (p.1 ++ [p.1.getD j 0]).getD (k + 1) 99 = v at hiv
            rw [hlast] at hiv; rw [← hiv]; exact hv_le
          · rw [hget_prefix _ _ _ (by omega)] at hiv
            exact (hrange v).mp ⟨i, by omega, hiv⟩
        · intro hv
          obtain ⟨i, hi, hiv⟩ := (hrange v).mpr hv
          exact ⟨i, by omega, by rwa [hget_prefix _ _ _ (by omega)]⟩
    · next hnone =>
      have hnot_eq : ∀ j, (hj : j ≤ k) → symCls S ⟨j, by omega⟩ ≠ symCls S ⟨k + 1, hk7⟩ :=
        fun j hj hEq ↦ by
          have hfalse := List.find?_eq_none.mp hnone j (List.mem_range.mpr (by omega))
          have hj7 : j < 7 := by omega
          simp [hj7, hEq] at hfalse
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro a b ha hb
        rcases eq_or_lt_of_le ha with rfl | ha' <;> rcases eq_or_lt_of_le hb with rfl | hb'
        · simp
        · have hne : symCls S ⟨k + 1, hk7⟩ ≠ symCls S ⟨b, by omega⟩ :=
            (hnot_eq b (by omega)).symm
          have hle : p.1.getD b 99 ≤ p.2 := (hrange _).mp ⟨b, by omega, rfl⟩
          have h1 : (p.1 ++ [p.2 + 1]).getD (k + 1) 99 = p.2 + 1 := by
            rw [← hlen]; exact hget_last p.1 (p.2 + 1)
          rw [h1, hget_prefix _ _ _ (by omega)]
          exact ⟨fun h ↦ by omega, fun h ↦ absurd h hne⟩
        · have hne : symCls S ⟨a, by omega⟩ ≠ symCls S ⟨k + 1, hk7⟩ := hnot_eq a (by omega)
          have hle : p.1.getD a 99 ≤ p.2 := (hrange _).mp ⟨a, by omega, rfl⟩
          have h1 : (p.1 ++ [p.2 + 1]).getD (k + 1) 99 = p.2 + 1 := by
            rw [← hlen]; exact hget_last p.1 (p.2 + 1)
          rw [h1, hget_prefix _ _ _ (by omega)]
          exact ⟨fun h ↦ by omega, fun h ↦ absurd h hne⟩
        · rw [hget_prefix _ _ _ (by omega), hget_prefix _ _ _ (by omega)]
          exact hiff a b (by omega) (by omega)
      · intro v
        constructor
        · rintro ⟨i, hi, hiv⟩
          rcases eq_or_lt_of_le hi with rfl | hi'
          · rw [← hlen, hget_last] at hiv; omega
          · rw [hget_prefix _ _ _ (by omega)] at hiv
            have := (hrange v).mp ⟨i, by omega, hiv⟩
            omega
        · intro hv
          rcases eq_or_lt_of_le hv with rfl | hv'
          · exact ⟨k + 1, le_rfl, by rw [← hlen, hget_last]⟩
          · obtain ⟨i, hi, hiv⟩ := (hrange v).mpr (by omega)
            exact ⟨i, by omega, by rwa [hget_prefix _ _ _ (by omega)]⟩

private noncomputable def symCode (S : SchurRing Z15) : List ℕ := (buildRGF S 6).1

private lemma symCode_mem_allRGF7 (S : SchurRing Z15) : symCode S ∈ allRGF7 :=
  List.mem_map.mpr ⟨buildRGF S 6, buildRGF_mem_iterRGF S 6 le_rfl, rfl⟩

private lemma symCode_getD_eq_iff (S : SchurRing Z15) (i j : Fin 7) :
    (symCode S).getD i.1 99 = (symCode S).getD j.1 99 ↔ symCls S i = symCls S j :=
  (buildRGF_spec S 6 le_rfl).2.1 i.1 j.1 (by omega) (by omega)

private lemma symBlockElems_nodup (rgf : List ℕ) (b : ℕ) : (symBlockElems rgf b).Nodup := by
  unfold symBlockElems
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · split_ifs
    · rw [List.nodup_cons, List.mem_singleton]
      exact ⟨by omega, List.nodup_singleton _⟩
    · exact List.nodup_nil
  · refine (List.nodup_range (n := 7)).pairwise_of_forall_ne fun i hi j hj hij ↦ ?_
    rw [List.mem_range] at hi hj
    intro x hx1 hx2
    dsimp only at hx1 hx2
    split_ifs at hx1 hx2 <;> simp at hx1 hx2
    omega

private lemma symBlockElems_lt15 (rgf : List ℕ) (b : ℕ) :
    ∀ a ∈ symBlockElems rgf b, a < 15 := by
  intro a ha
  unfold symBlockElems at ha
  rw [List.mem_flatMap] at ha
  obtain ⟨i, hi, ha'⟩ := ha
  rw [List.mem_range] at hi
  split_ifs at ha'
  · simp at ha'; omega
  · simp at ha'

private lemma mem_symBlockElems_iff_mem_symCls (S : SchurRing Z15) {b : ℕ} {i0 : Fin 7}
    (hi0 : (symCode S).getD i0.1 99 = b) {a : ℕ} (ha : a < 15) :
    toZ15 a ∈ symCls S i0 ↔ a ∈ symBlockElems (symCode S) b := by
  by_cases ha0 : a = 0
  · subst ha0
    constructor
    · intro hmem
      exfalso
      rw [symCls, Set.mem_union] at hmem
      rcases hmem with h1 | h2
      · have hEq : cls S (toZ15 (i0.1 + 1)) = {1} :=
          (cls_eq_of_mem S h1).symm.trans (toZ15_zero ▸ cls_one S)
        have h1' : toZ15 (i0.1 + 1) = toZ15 0 := by
          have := mem_cls_self S (toZ15 (i0.1 + 1))
          rw [hEq, Set.mem_singleton_iff] at this
          exact this
        have := toZ15_inj (by omega) (by omega) h1'; omega
      · have hEq : cls S (toZ15 (14 - i0.1)) = {1} :=
          (cls_eq_of_mem S h2).symm.trans (toZ15_zero ▸ cls_one S)
        have h2' : toZ15 (14 - i0.1) = toZ15 0 := by
          have := mem_cls_self S (toZ15 (14 - i0.1))
          rw [hEq, Set.mem_singleton_iff] at this
          exact this
        have := toZ15_inj (by omega) (by omega) h2'; omega
    · intro hmem
      unfold symBlockElems at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, hi, h'⟩ := hmem
      rw [List.mem_range] at hi
      split_ifs at h'
      · simp at h'; omega
      · simp at h'
  · by_cases ha7 : a ≤ 7
    · let j : Fin 7 := ⟨a - 1, by omega⟩
      have hjv : j.1 = a - 1 := rfl
      have haj : a = j.1 + 1 := by omega
      rw [haj, ← symCls_eq_iff, ← symCode_getD_eq_iff, hi0]
      unfold symBlockElems
      rw [List.mem_flatMap]
      constructor
      · intro hEq
        refine ⟨j.1, List.mem_range.mpr j.2, ?_⟩
        rw [ite_eq_left (beq_iff_eq.mpr hEq.symm)]
        simp
      · rintro ⟨i, hi, hmem⟩
        rw [List.mem_range] at hi
        split_ifs at hmem with hcond
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | h2
          · have hij : i = j.1 := by omega
            subst hij
            exact (beq_iff_eq.mp hcond).symm
          · omega
        · simp at hmem
    · let j : Fin 7 := ⟨14 - a, by omega⟩
      have hjv : j.1 = 14 - a := rfl
      have haj : a = 14 - j.1 := by omega
      have hinv : toZ15 a = (toZ15 (j.1 + 1))⁻¹ := by
        rw [toZ15_inv_pos (by omega) (by omega)]
        congr 1; omega
      have hmem_iff : toZ15 a ∈ symCls S i0 ↔ toZ15 (j.1 + 1) ∈ symCls S i0 := by
        rw [hinv, ← mem_invSet, invSet_symCls]
      rw [hmem_iff, ← symCls_eq_iff, ← symCode_getD_eq_iff, hi0]
      unfold symBlockElems
      rw [List.mem_flatMap]
      constructor
      · intro hEq
        refine ⟨j.1, List.mem_range.mpr j.2, ?_⟩
        rw [ite_eq_left (beq_iff_eq.mpr hEq.symm)]
        simp [haj]
      · rintro ⟨i, hi, hmem⟩
        rw [List.mem_range] at hi
        split_ifs at hmem with hcond
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | h2
          · omega
          · have hij : i = j.1 := by omega
            subst hij
            exact (beq_iff_eq.mp hcond).symm
        · simp at hmem

private lemma isSymSchur15_symCode (S : SchurRing Z15) : isSymSchur15 (symCode S) = true := by
  unfold isSymSchur15
  simp only [List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have hmax : (symCode S).foldl max 0 = (buildRGF S 6).2 := by
    have hfold : ∀ n, ∀ q ∈ iterRGF n, q.1.foldl max 0 = q.2 := by
      intro n
      induction n with
      | zero =>
        intro q hq
        simp only [iterRGF, List.mem_singleton] at hq; subst hq; rfl
      | succ k ihk =>
        intro q hq
        simp only [iterRGF, stepRGF, List.mem_flatMap, List.mem_map] at hq
        obtain ⟨q', hq', v, _, rfl⟩ := hq
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ihk q' hq']
    exact hfold 6 (buildRGF S 6) (buildRGF_mem_iterRGF S 6 le_rfl)
  intro b1 hb1 b2 hb2 b3 hb3
  rw [hmax] at hb1 hb2 hb3
  obtain ⟨i1, hi1le, hi1⟩ := ((buildRGF_spec S 6 le_rfl).2.2 b1).mpr (by omega)
  obtain ⟨i2, hi2le, hi2⟩ := ((buildRGF_spec S 6 le_rfl).2.2 b2).mpr (by omega)
  let f1 : Fin 7 := ⟨i1, by omega⟩
  let f2 : Fin 7 := ⟨i2, by omega⟩
  have hI1 : ∀ a < 15, toZ15 a ∈ symCls S f1 ↔ a ∈ symBlockElems (symCode S) b1 :=
    fun a ha ↦ mem_symBlockElems_iff_mem_symCls S (i0 := f1) hi1 ha
  have hI2 : ∀ a < 15, toZ15 a ∈ symCls S f2 ↔ a ∈ symBlockElems (symCode S) b2 :=
    fun a ha ↦ mem_symBlockElems_iff_mem_symCls S (i0 := f2) hi2 ha
  split
  · rfl
  · next i0 rest hfilt =>
    rw [List.all_eq_true]
    intro i hi
    have hi0_mem : i0 ∈ (List.range 7).filter (fun j ↦ (symCode S).getD j 99 == b3) := by
      rw [hfilt]; exact List.mem_cons_self
    have hi_mem : i ∈ (List.range 7).filter (fun j ↦ (symCode S).getD j 99 == b3) := by
      rw [hfilt]; exact List.mem_cons_of_mem i0 hi
    rw [List.mem_filter, List.mem_range, beq_iff_eq] at hi0_mem hi_mem
    have hsym_eq : symCls S ⟨i0, hi0_mem.1⟩ = symCls S ⟨i, hi_mem.1⟩ :=
      (symCode_getD_eq_iff S ⟨i0, hi0_mem.1⟩ ⟨i, hi_mem.1⟩).mp (hi0_mem.2.trans hi_mem.2.symm)
    rw [beq_iff_eq]
    rw [countMod15_eq_superclassFactorCount (symBlockElems_nodup _ _) (symBlockElems_nodup _ _)
      (symBlockElems_lt15 _ _) (symBlockElems_lt15 _ _) hI1 hI2 (by omega : i + 1 < 15)]
    rw [countMod15_eq_superclassFactorCount (symBlockElems_nodup _ _) (symBlockElems_nodup _ _)
      (symBlockElems_lt15 _ _) (symBlockElems_lt15 _ _) hI1 hI2 (by omega : i0 + 1 < 15)]
    exact (superclassFactorCount_symCls_const S f1 f2 ⟨i0, hi0_mem.1⟩ ⟨i, hi_mem.1⟩ hsym_eq).symm

private lemma symCode_mem_validSym15 (S : SchurRing Z15) : symCode S ∈ validSym15 :=
  List.mem_filter.mpr ⟨symCode_mem_allRGF7 S, isSymSchur15_symCode S⟩

private noncomputable def fullCodeEntry (S : SchurRing Z15) (i : ℕ) : ℕ × ℕ := by
  classical
  exact
    let b := (symCode S).getD i 99
    let j0 := firstIdxOf (symCode S) b
    if cls S (toZ15 (j0 + 1)) = cls S (toZ15 (14 - j0)) then
      (2 * b, 2 * b)
    else if toZ15 (i + 1) ∈ cls S (toZ15 (j0 + 1)) then
      (2 * b, 2 * b + 1)
    else
      (2 * b + 1, 2 * b)

private lemma fullCodeEntry_eq_of_cls_eq (S : SchurRing Z15) (i : ℕ)
    (h : cls S (toZ15 (firstIdxOf (symCode S) ((symCode S).getD i 99) + 1)) =
      cls S (toZ15 (14 - firstIdxOf (symCode S) ((symCode S).getD i 99)))) :
    fullCodeEntry S i = (2 * (symCode S).getD i 99, 2 * (symCode S).getD i 99) := by
  unfold fullCodeEntry
  simp only [h, ↓reduceIte]

private lemma fullCodeEntry_eq_of_mem (S : SchurRing Z15) (i : ℕ)
    (h1 : cls S (toZ15 (firstIdxOf (symCode S) ((symCode S).getD i 99) + 1)) ≠
      cls S (toZ15 (14 - firstIdxOf (symCode S) ((symCode S).getD i 99))))
    (h2 : toZ15 (i + 1) ∈ cls S (toZ15 (firstIdxOf (symCode S) ((symCode S).getD i 99) + 1))) :
    fullCodeEntry S i = (2 * (symCode S).getD i 99, 2 * (symCode S).getD i 99 + 1) := by
  unfold fullCodeEntry
  simp only [h1, h2, ↓reduceIte]

private lemma fullCodeEntry_eq_of_notMem (S : SchurRing Z15) (i : ℕ)
    (h1 : cls S (toZ15 (firstIdxOf (symCode S) ((symCode S).getD i 99) + 1)) ≠
      cls S (toZ15 (14 - firstIdxOf (symCode S) ((symCode S).getD i 99))))
    (h2 : toZ15 (i + 1) ∉ cls S (toZ15 (firstIdxOf (symCode S) ((symCode S).getD i 99) + 1))) :
    fullCodeEntry S i = (2 * (symCode S).getD i 99 + 1, 2 * (symCode S).getD i 99) := by
  unfold fullCodeEntry
  simp only [h1, h2, ↓reduceIte]

private noncomputable def fullCodePrefix (S : SchurRing Z15) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (fullCodeEntry S)

private noncomputable def fullCode (S : SchurRing Z15) : List (ℕ × ℕ) :=
  fullCodePrefix S 7

private lemma firstIdxOf_spec (S : SchurRing Z15) {i : ℕ} (hi : i < 7) :
    firstIdxOf (symCode S) ((symCode S).getD i 99) ≤ i ∧
      (symCode S).getD (firstIdxOf (symCode S) ((symCode S).getD i 99)) 99 =
        (symCode S).getD i 99 := by
  unfold firstIdxOf
  cases hfind : (List.range 7).find? (fun j ↦ (symCode S).getD j 99 == (symCode S).getD i 99) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
    simp at hnone
  | some j0 =>
    dsimp only
    have hj0_mem := List.mem_of_find?_eq_some hfind
    have hj0_sat_b := List.find?_some hfind
    have hj0_sat := beq_iff_eq.mp hj0_sat_b
    rw [List.mem_range] at hj0_mem
    refine ⟨?_, hj0_sat⟩
    by_contra hlt
    have hi_lt : i < j0 := by omega
    have hfirst := List.find?_eq_some_iff_append.mp hfind
    obtain ⟨_, l1, l2, hsplit, hnot⟩ := hfirst
    have hi_in_l1 : i ∈ l1 := by
      have hi_mem : i ∈ List.range 7 := List.mem_range.mpr hi
      rw [hsplit] at hi_mem
      simp only [List.mem_append, List.mem_cons] at hi_mem
      rcases hi_mem with h1 | rfl | h2
      · exact h1
      · omega
      · exfalso
        have hsorted : (List.range 7).Pairwise (· < ·) := List.pairwise_lt_range
        rw [hsplit, List.pairwise_append] at hsorted
        have hlt2 := (List.pairwise_cons.mp hsorted.2.1).1 i h2
        omega
    have hne := hnot i hi_in_l1
    simp at hne

private lemma fullCode_mem_allRefinements (S : SchurRing Z15) :
    fullCode S ∈ allRefinements (symCode S) := by
  suffices h : ∀ n ≤ 7, fullCodePrefix S n ∈ iterRef (symCode S) n from h 7 le_rfl
  intro n hn
  induction n with
  | zero => simp [fullCodePrefix, iterRef]
  | succ k ih =>
    have hk7 : k < 7 := by omega
    have hpref : fullCodePrefix S (k + 1) = fullCodePrefix S k ++ [fullCodeEntry S k] := by
      simp [fullCodePrefix, List.range_succ]
    rw [hpref]
    unfold iterRef stepRef
    rw [List.mem_flatMap]
    refine ⟨fullCodePrefix S k, ih (by omega), ?_⟩
    set b := (symCode S).getD k 99 with hb_def
    set j0 := firstIdxOf (symCode S) b with hj0_def
    obtain ⟨hj0_le, hj0_eq⟩ := firstIdxOf_spec S hk7
    rw [← hb_def, ← hj0_def] at hj0_le hj0_eq
    have hget_j0 : ∀ hj : j0 < k, (fullCodePrefix S k).getD j0 (99, 99) = fullCodeEntry S j0 := by
      intro hj
      rw [getD_of_lt _ _ _ (by simp [fullCodePrefix, hj])]
      simp [fullCodePrefix]
    by_cases hEq : j0 = k
    · simp only [hEq, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      by_cases hcls : cls S (toZ15 (j0 + 1)) = cls S (toZ15 (14 - j0))
      · left; rw [fullCodeEntry_eq_of_cls_eq S k (by rwa [← hb_def, ← hj0_def])]
      · right
        have hself : toZ15 (k + 1) ∈ cls S (toZ15 (j0 + 1)) := by
          rw [hEq]; exact mem_cls_self S _
        rw [fullCodeEntry_eq_of_mem S k (by rwa [← hb_def, ← hj0_def])
          (by rwa [← hb_def, ← hj0_def])]
    · have hj0_lt : j0 < k := by omega
      have hbeq : (j0 == k) = false := beq_false_of_ne hEq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hget_j0 hj0_lt]
      by_cases hcls : cls S (toZ15 (j0 + 1)) = cls S (toZ15 (14 - j0))
      · have he_j0 : fullCodeEntry S j0 = (2 * b, 2 * b) := by
          have := fullCodeEntry_eq_of_cls_eq S j0 (by rwa [hj0_eq, ← hj0_def])
          rwa [hj0_eq] at this
        have he_k : fullCodeEntry S k = (2 * b, 2 * b) :=
          fullCodeEntry_eq_of_cls_eq S k (by rwa [← hb_def, ← hj0_def])
        simp [he_j0, he_k]
      · have he_j0 : fullCodeEntry S j0 = (2 * b, 2 * b + 1) := by
          have := fullCodeEntry_eq_of_mem S j0 (by rwa [hj0_eq, ← hj0_def])
            (by rw [hj0_eq, ← hj0_def]; exact mem_cls_self S _)
          rwa [hj0_eq] at this
        have hne_pair : ((2 * b, 2 * b + 1) == (2 * b, 2 * b)) = false := by simp
        rw [he_j0, hne_pair]
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        by_cases hmem : toZ15 (k + 1) ∈ cls S (toZ15 (j0 + 1))
        · left
          rw [fullCodeEntry_eq_of_mem S k (by rwa [← hb_def, ← hj0_def])
            (by rwa [← hb_def, ← hj0_def])]
        · right
          rw [fullCodeEntry_eq_of_notMem S k (by rwa [← hb_def, ← hj0_def])
            (by rwa [← hb_def, ← hj0_def])]

private lemma getFullId_eq_iff (S : SchurRing Z15) {x y : ℕ}
    (hx1 : 1 ≤ x) (hx15 : x < 15) (hy1 : 1 ≤ y) (hy15 : y < 15) :
    getFullId (fullCode S) x = getFullId (fullCode S) y ↔
      cls S (toZ15 x) = cls S (toZ15 y) := by
  have hcode : ∀ z, 1 ≤ z → z < 15 →
      ∃ i : Fin 7,
        let b := (symCode S).getD i.1 99
        let j0 := firstIdxOf (symCode S) b
        symCls S i = symCls S ⟨j0, Nat.lt_of_le_of_lt (firstIdxOf_spec S i.2).1 i.2⟩ ∧
        toZ15 z ∈ symCls S i ∧
        (getFullId (fullCode S) z = 2 * b ↔
          cls S (toZ15 z) = cls S (toZ15 (j0 + 1))) ∧
        (getFullId (fullCode S) z = 2 * b ∨ getFullId (fullCode S) z = 2 * b + 1) ∧
        (getFullId (fullCode S) z = 2 * b + 1 ↔
          cls S (toZ15 (j0 + 1)) ≠ cls S (toZ15 (14 - j0)) ∧
          cls S (toZ15 z) = cls S (toZ15 (14 - j0))) := by
    intro z hz1 hz15
    by_cases hz7 : z ≤ 7
    · let i : Fin 7 := ⟨z - 1, by omega⟩
      have hiv : i.1 = z - 1 := rfl
      refine ⟨i, ?_⟩
      set b := (symCode S).getD i.1 99 with hb_def
      set j0 := firstIdxOf (symCode S) b with hj0_def
      obtain ⟨hj0_le, hj0_eq⟩ := firstIdxOf_spec S i.2
      rw [← hb_def, ← hj0_def] at hj0_le hj0_eq
      have hj0_7 : j0 < 7 := by omega
      have hsym_eq : symCls S i = symCls S ⟨j0, hj0_7⟩ :=
        (symCode_getD_eq_iff S i ⟨j0, hj0_7⟩).mp hj0_eq.symm
      have hz_eq : z = i.1 + 1 := by omega
      have hget : getFullId (fullCode S) z = (fullCodeEntry S i.1).1 := by
        unfold getFullId fullCode fullCodePrefix
        simp only [hz7, ↓reduceIte]
        rw [getD_of_lt _ _ _ (by simp; omega)]
        simp [i]
      have hz_mem_j0 : toZ15 z ∈ symCls S ⟨j0, hj0_7⟩ := by
        rw [← hsym_eq, hz_eq]; exact Or.inl (mem_cls_self S _)
      have hrc : toZ15 z ∈ cls S (toZ15 (j0 + 1)) ∨ toZ15 z ∈ cls S (toZ15 (14 - j0)) :=
        hz_mem_j0
      refine ⟨hsym_eq, by rw [hz_eq]; exact Or.inl (mem_cls_self S _), ?_, ?_, ?_⟩
      · rw [hget]
        by_cases hcls : cls S (toZ15 (j0 + 1)) = cls S (toZ15 (14 - j0))
        · rw [fullCodeEntry_eq_of_cls_eq S i.1 (by rwa [← hb_def, ← hj0_def])]
          simp only [true_iff]
          rcases hrc with h1 | h2
          · exact cls_eq_of_mem S h1
          · exact (cls_eq_of_mem S h2).trans hcls.symm
        · by_cases hmem : toZ15 (i.1 + 1) ∈ cls S (toZ15 (j0 + 1))
          · rw [fullCodeEntry_eq_of_mem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]
            simp only [true_iff]
            exact cls_eq_of_mem S (hz_eq ▸ hmem)
          · rw [fullCodeEntry_eq_of_notMem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]
            exact ⟨by simp, fun hEq ↦ absurd (hz_eq ▸ (cls_eq_iff S _ _).mp hEq.symm) hmem⟩
      · rw [hget]
        by_cases hcls : cls S (toZ15 (j0 + 1)) = cls S (toZ15 (14 - j0))
        · rw [fullCodeEntry_eq_of_cls_eq S i.1 (by rwa [← hb_def, ← hj0_def])]; exact Or.inl rfl
        · by_cases hmem : toZ15 (i.1 + 1) ∈ cls S (toZ15 (j0 + 1))
          · rw [fullCodeEntry_eq_of_mem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]; exact Or.inl rfl
          · rw [fullCodeEntry_eq_of_notMem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]; exact Or.inr rfl
      · rw [hget]
        by_cases hcls : cls S (toZ15 (j0 + 1)) = cls S (toZ15 (14 - j0))
        · rw [fullCodeEntry_eq_of_cls_eq S i.1 (by rwa [← hb_def, ← hj0_def])]
          exact ⟨by simp, fun ⟨hne, _⟩ ↦ absurd hcls hne⟩
        · by_cases hmem : toZ15 (i.1 + 1) ∈ cls S (toZ15 (j0 + 1))
          · rw [fullCodeEntry_eq_of_mem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]
            exact ⟨by simp, fun ⟨_, hEq⟩ ↦
              absurd ((cls_eq_of_mem S (hz_eq ▸ hmem)).symm.trans hEq) hcls⟩
          · rw [fullCodeEntry_eq_of_notMem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]
            simp only [true_iff]
            refine ⟨hcls, ?_⟩
            rcases hrc with h1 | h2
            · exact absurd (hz_eq ▸ h1) hmem
            · exact cls_eq_of_mem S h2
    · let i : Fin 7 := ⟨14 - z, by omega⟩
      have hiv : i.1 = 14 - z := rfl
      refine ⟨i, ?_⟩
      set b := (symCode S).getD i.1 99 with hb_def
      set j0 := firstIdxOf (symCode S) b with hj0_def
      obtain ⟨hj0_le, hj0_eq⟩ := firstIdxOf_spec S i.2
      rw [← hb_def, ← hj0_def] at hj0_le hj0_eq
      have hj0_7 : j0 < 7 := by omega
      have hsym_eq : symCls S i = symCls S ⟨j0, hj0_7⟩ :=
        (symCode_getD_eq_iff S i ⟨j0, hj0_7⟩).mp hj0_eq.symm
      have hz_eq : z = 14 - i.1 := by omega
      have hget : getFullId (fullCode S) z = (fullCodeEntry S i.1).2 := by
        unfold getFullId fullCode fullCodePrefix
        simp only [hz7, ↓reduceIte]
        rw [getD_of_lt _ _ _ (by simp; omega)]
        simp [i]
      have hz_mem_j0 : toZ15 z ∈ symCls S ⟨j0, hj0_7⟩ := by
        rw [← hsym_eq, hz_eq]; exact Or.inr (mem_cls_self S _)
      have hrc : toZ15 z ∈ cls S (toZ15 (j0 + 1)) ∨ toZ15 z ∈ cls S (toZ15 (14 - j0)) :=
        hz_mem_j0
      have hinv_z : (toZ15 z)⁻¹ = toZ15 (i.1 + 1) := by
        rw [toZ15_inv_pos hz1 hz15]; congr 1; omega
      have hinv_j0 : (toZ15 (j0 + 1))⁻¹ = toZ15 (14 - j0) := by
        rw [toZ15_inv_pos (by omega) (by omega)]; congr 1; omega
      refine ⟨hsym_eq, by rw [hz_eq]; exact Or.inr (mem_cls_self S _), ?_, ?_, ?_⟩
      · rw [hget]
        by_cases hcls : cls S (toZ15 (j0 + 1)) = cls S (toZ15 (14 - j0))
        · rw [fullCodeEntry_eq_of_cls_eq S i.1 (by rwa [← hb_def, ← hj0_def])]
          simp only [true_iff]
          rcases hrc with h1 | h2
          · exact cls_eq_of_mem S h1
          · exact (cls_eq_of_mem S h2).trans hcls.symm
        · by_cases hmem : toZ15 (i.1 + 1) ∈ cls S (toZ15 (j0 + 1))
          · rw [fullCodeEntry_eq_of_mem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]
            have hz_in_14 : cls S (toZ15 z) = cls S (toZ15 (14 - j0)) := by
              have h1 : cls S (toZ15 (i.1 + 1)) = cls S (toZ15 (j0 + 1)) := cls_eq_of_mem S hmem
              have h2 := congrArg invSet h1
              rw [invSet_cls, invSet_cls, ← hinv_z, inv_inv, hinv_j0] at h2
              exact h2
            exact ⟨by simp, fun hEq ↦ absurd (hEq.symm.trans hz_in_14) hcls⟩
          · rw [fullCodeEntry_eq_of_notMem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]
            simp only [true_iff]
            have hi_in_14 : toZ15 (i.1 + 1) ∈ cls S (toZ15 (14 - j0)) := by
              have hi_mem : toZ15 (i.1 + 1) ∈ symCls S ⟨j0, hj0_7⟩ := by
                rw [← hsym_eq]; exact Or.inl (mem_cls_self S _)
              rcases hi_mem with h1 | h2
              · exact absurd h1 hmem
              · exact h2
            have h1 : cls S (toZ15 (i.1 + 1)) = cls S (toZ15 (14 - j0)) := cls_eq_of_mem S hi_in_14
            have h2 := congrArg invSet h1
            rw [invSet_cls, invSet_cls, ← hinv_z, inv_inv, ← hinv_j0, inv_inv] at h2
            exact h2
      · rw [hget]
        by_cases hcls : cls S (toZ15 (j0 + 1)) = cls S (toZ15 (14 - j0))
        · rw [fullCodeEntry_eq_of_cls_eq S i.1 (by rwa [← hb_def, ← hj0_def])]; exact Or.inl rfl
        · by_cases hmem : toZ15 (i.1 + 1) ∈ cls S (toZ15 (j0 + 1))
          · rw [fullCodeEntry_eq_of_mem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]; exact Or.inr rfl
          · rw [fullCodeEntry_eq_of_notMem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]; exact Or.inl rfl
      · rw [hget]
        by_cases hcls : cls S (toZ15 (j0 + 1)) = cls S (toZ15 (14 - j0))
        · rw [fullCodeEntry_eq_of_cls_eq S i.1 (by rwa [← hb_def, ← hj0_def])]
          exact ⟨by simp, fun ⟨hne, _⟩ ↦ absurd hcls hne⟩
        · by_cases hmem : toZ15 (i.1 + 1) ∈ cls S (toZ15 (j0 + 1))
          · rw [fullCodeEntry_eq_of_mem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]
            simp only [true_iff]
            refine ⟨hcls, ?_⟩
            have h1 : cls S (toZ15 (i.1 + 1)) = cls S (toZ15 (j0 + 1)) := cls_eq_of_mem S hmem
            have h2 := congrArg invSet h1
            rw [invSet_cls, invSet_cls, ← hinv_z, inv_inv, hinv_j0] at h2
            exact h2
          · rw [fullCodeEntry_eq_of_notMem S i.1 (by rwa [← hb_def, ← hj0_def])
              (by rwa [← hb_def, ← hj0_def])]
            have hi_in_14 : toZ15 (i.1 + 1) ∈ cls S (toZ15 (14 - j0)) := by
              have hi_mem : toZ15 (i.1 + 1) ∈ symCls S ⟨j0, hj0_7⟩ := by
                rw [← hsym_eq]; exact Or.inl (mem_cls_self S _)
              rcases hi_mem with h1 | h2
              · exact absurd h1 hmem
              · exact h2
            have h1 : cls S (toZ15 (i.1 + 1)) = cls S (toZ15 (14 - j0)) := cls_eq_of_mem S hi_in_14
            have h2 := congrArg invSet h1
            rw [invSet_cls, invSet_cls, ← hinv_z, inv_inv, ← hinv_j0, inv_inv] at h2
            exact ⟨by simp, fun ⟨_, hEq⟩ ↦ absurd (h2.symm.trans hEq) hcls⟩
  obtain ⟨ix, hsymx, hmemx, hx_even, hx_or, hx_odd⟩ := hcode x hx1 hx15
  obtain ⟨iy, hsymy, hmemy, hy_even, hy_or, hy_odd⟩ := hcode y hy1 hy15
  set bx := (symCode S).getD ix.1 99
  set by_ := (symCode S).getD iy.1 99
  set jx := firstIdxOf (symCode S) bx
  set jy := firstIdxOf (symCode S) by_
  constructor
  · intro hEq
    have hbx : bx = by_ := by
      rcases hx_or with hx1' | hx2' <;> rcases hy_or with hy1' | hy2' <;> omega
    have hjx : jx = jy := by simp [jx, jy, hbx]
    rcases hx_or with hx1' | hx2'
    · have hy1' : getFullId (fullCode S) y = 2 * by_ := by omega
      rw [hx_even.mp hx1', hy_even.mp hy1', hjx]
    · have hy2' : getFullId (fullCode S) y = 2 * by_ + 1 := by omega
      rw [(hx_odd.mp hx2').2, (hy_odd.mp hy2').2, hjx]
  · intro hcls_eq
    have hunion_sym : ∀ (w : ℕ) (iw : Fin 7), toZ15 w ∈ symCls S iw →
        cls S (toZ15 w) ∪ invSet (cls S (toZ15 w)) = symCls S iw := by
      intro w iw hmemw
      rw [mem_symCls_iff] at hmemw
      rw [symCls_eq_union_inv]
      rcases hmemw with h1 | h2
      · rw [h1]
      · have hinv_iw : invSet (cls S (toZ15 (iw.1 + 1))) = cls S (toZ15 (14 - iw.1)) := by
          rw [invSet_cls, toZ15_inv_pos (by omega) (by omega)]
          congr 2; omega
        rw [h2, ← hinv_iw, invSet_invSet, Set.union_comm]
    have hsym_xy : symCls S ix = symCls S iy := by
      rw [← hunion_sym x ix hmemx, ← hunion_sym y iy hmemy, hcls_eq]
    have hbx : bx = by_ := (symCode_getD_eq_iff S ix iy).mpr hsym_xy
    have hjx : jx = jy := by simp [jx, jy, hbx]
    rcases hx_or with hx1' | hx2'
    · have hy1' : getFullId (fullCode S) y = 2 * by_ :=
        hy_even.mpr (hcls_eq.symm.trans ((hx_even.mp hx1').trans (by rw [hjx])))
      omega
    · obtain ⟨hne, hEq⟩ := hx_odd.mp hx2'
      have hy2' : getFullId (fullCode S) y = 2 * by_ + 1 :=
        hy_odd.mpr ⟨hjx ▸ hne, hcls_eq.symm.trans (hjx ▸ hEq)⟩
      omega

private lemma fullCode_injective : Function.Injective fullCode := by
  intro S₁ S₂ hEq
  have hcls_iff : ∀ x y : Z15, cls S₁ x = cls S₁ y ↔ cls S₂ x = cls S₂ y := by
    intro x y
    obtain ⟨a, ha, rfl⟩ := exists_lt15_toZ15 x
    obtain ⟨b, hb, rfl⟩ := exists_lt15_toZ15 y
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · subst ha0; subst hb0; simp
    · subst ha0
      have hne : toZ15 b ≠ 1 := fun h ↦ hb0 (toZ15_inj hb (by omega) h)
      have h1 : cls S₁ (toZ15 0) ≠ cls S₁ (toZ15 b) := fun h ↦ by
        have hm := (cls_eq_iff S₁ _ _).mp h
        rw [toZ15_zero, cls_one, Set.mem_singleton_iff] at hm
        exact hne hm
      have h2 : cls S₂ (toZ15 0) ≠ cls S₂ (toZ15 b) := fun h ↦ by
        have hm := (cls_eq_iff S₂ _ _).mp h
        rw [toZ15_zero, cls_one, Set.mem_singleton_iff] at hm
        exact hne hm
      exact iff_of_false h1 h2
    · subst hb0
      have hne : toZ15 a ≠ 1 := fun h ↦ ha0 (toZ15_inj ha (by omega) h)
      have h1 : cls S₁ (toZ15 a) ≠ cls S₁ (toZ15 0) := fun h ↦ by
        have hm := (cls_eq_iff S₁ _ _).mp h.symm
        rw [toZ15_zero, cls_one, Set.mem_singleton_iff] at hm
        exact hne hm
      have h2 : cls S₂ (toZ15 a) ≠ cls S₂ (toZ15 0) := fun h ↦ by
        have hm := (cls_eq_iff S₂ _ _).mp h.symm
        rw [toZ15_zero, cls_one, Set.mem_singleton_iff] at hm
        exact hne hm
      exact iff_of_false h1 h2
    · rw [← getFullId_eq_iff S₁ (by omega) ha (by omega) hb, hEq,
        getFullId_eq_iff S₂ (by omega) ha (by omega) hb]
  apply SchurRing.ext_classes
  ext C
  constructor
  · intro hC
    obtain ⟨x, hx⟩ := S₁.nonempty_of_mem_classes hC
    have hCeq : C = cls S₁ x := S₁.eq_of_mem_classes_of_mem hC (cls_mem S₁ x) hx (mem_cls_self S₁ x)
    have hset : cls S₁ x = cls S₂ x := by
      ext y; rw [← cls_eq_iff, ← cls_eq_iff, hcls_iff]
    rw [hCeq, hset]
    exact cls_mem S₂ x
  · intro hC
    obtain ⟨x, hx⟩ := S₂.nonempty_of_mem_classes hC
    have hCeq : C = cls S₂ x := S₂.eq_of_mem_classes_of_mem hC (cls_mem S₂ x) hx (mem_cls_self S₂ x)
    have hset : cls S₂ x = cls S₁ x := by
      ext y; rw [← cls_eq_iff, ← cls_eq_iff, hcls_iff]
    rw [hCeq, hset]
    exact cls_mem S₁ x

private lemma fullBlockElems_nodup (code : List (ℕ × ℕ)) (c : ℕ) :
    (fullBlockElems code c).Nodup := by
  unfold fullBlockElems
  refine (List.nodup_range (n := 14)).filterMap ?_
  intro a b x ha hb
  split_ifs at ha hb
  · simp only [Option.mem_def, Option.some.injEq] at ha hb
    omega
  · simp at hb
  · simp at ha
  · simp at ha

private lemma fullBlockElems_lt15 (code : List (ℕ × ℕ)) (c : ℕ) :
    ∀ a ∈ fullBlockElems code c, a < 15 := by
  intro a ha
  unfold fullBlockElems at ha
  rw [List.mem_filterMap] at ha
  obtain ⟨k, hk, h⟩ := ha
  rw [List.mem_range] at hk
  split_ifs at h
  simp only [Option.some.injEq] at h
  omega

private lemma mem_fullBlockElems_iff (code : List (ℕ × ℕ)) (c a : ℕ) :
    a ∈ fullBlockElems code c ↔ 1 ≤ a ∧ a < 15 ∧ getFullId code a = c := by
  unfold fullBlockElems
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [List.mem_range] at hk
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    exact ⟨by omega, by omega, by rw [← h]; exact beq_iff_eq.mp hcond⟩
  · rintro ⟨ha1, ha15, hEq⟩
    refine ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
    have ha_eq : a - 1 + 1 = a := by omega
    simp [ha_eq, hEq]

private lemma isFullSchur15_fullCode (S : SchurRing Z15) :
    isFullSchur15 (fullCode S) = true := by
  unfold isFullSchur15
  simp only [List.all_eq_true, List.mem_filter, List.mem_map, List.mem_range, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, forall_exists_index, and_imp]
  intro A c1 _ hA hAne B c2 _ hB hBne C c3 _ hC _
  subst hA; subst hB; subst hC
  obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hAne
  obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _ hBne
  obtain ⟨ha01, ha015, ha0id⟩ := (mem_fullBlockElems_iff _ _ _).mp ha0
  obtain ⟨hb01, hb015, hb0id⟩ := (mem_fullBlockElems_iff _ _ _).mp hb0
  have hI : ∀ a < 15, toZ15 a ∈ cls S (toZ15 a0) ↔ a ∈ fullBlockElems (fullCode S) c1 := by
    intro a ha
    rw [mem_fullBlockElems_iff]
    by_cases ha0' : a = 0
    · subst ha0'
      constructor
      · intro hmem
        exfalso
        have hEq := (cls_eq_of_mem S hmem).symm
        rw [toZ15_zero, cls_one] at hEq
        have ha0_eq : toZ15 a0 = toZ15 0 := by
          have := mem_cls_self S (toZ15 a0)
          rw [hEq, Set.mem_singleton_iff] at this
          exact this
        have := toZ15_inj ha015 (by omega) ha0_eq; omega
      · intro ⟨h1, _, _⟩; omega
    · rw [← cls_eq_iff, eq_comm, ← getFullId_eq_iff S (by omega) ha ha01 ha015, ha0id]
      exact ⟨fun h ↦ ⟨by omega, ha, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hJ : ∀ b < 15, toZ15 b ∈ cls S (toZ15 b0) ↔ b ∈ fullBlockElems (fullCode S) c2 := by
    intro b hb
    rw [mem_fullBlockElems_iff]
    by_cases hb0' : b = 0
    · subst hb0'
      constructor
      · intro hmem
        exfalso
        have hEq := (cls_eq_of_mem S hmem).symm
        rw [toZ15_zero, cls_one] at hEq
        have hb0_eq : toZ15 b0 = toZ15 0 := by
          have := mem_cls_self S (toZ15 b0)
          rw [hEq, Set.mem_singleton_iff] at this
          exact this
        have := toZ15_inj hb015 (by omega) hb0_eq; omega
      · intro ⟨h1, _, _⟩; omega
    · rw [← cls_eq_iff, eq_comm, ← getFullId_eq_iff S (by omega) hb hb01 hb015, hb0id]
      exact ⟨fun h ↦ ⟨by omega, hb, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  cases hCeq : fullBlockElems (fullCode S) c3 with
  | nil => rfl
  | cons x0 rest =>
    rw [List.all_eq_true]
    intro x hx
    have hx0_mem : x0 ∈ fullBlockElems (fullCode S) c3 := hCeq ▸ List.mem_cons_self
    have hx_mem : x ∈ fullBlockElems (fullCode S) c3 := hCeq ▸ List.mem_cons_of_mem x0 hx
    obtain ⟨hx01, hx015, hx0id⟩ := (mem_fullBlockElems_iff _ _ _).mp hx0_mem
    obtain ⟨hx1, hx15, hxid⟩ := (mem_fullBlockElems_iff _ _ _).mp hx_mem
    have hcls_x : cls S (toZ15 x) = cls S (toZ15 x0) :=
      (getFullId_eq_iff S hx1 hx15 hx01 hx015).mp (hxid.trans hx0id.symm)
    rw [beq_iff_eq]
    rw [countMod15_eq_superclassFactorCount (fullBlockElems_nodup _ _) (fullBlockElems_nodup _ _)
      (fullBlockElems_lt15 _ _) (fullBlockElems_lt15 _ _) hI hJ hx15]
    rw [countMod15_eq_superclassFactorCount (fullBlockElems_nodup _ _) (fullBlockElems_nodup _ _)
      (fullBlockElems_lt15 _ _) (fullBlockElems_lt15 _ _) hI hJ hx015]
    exact S.superclassFactorCount_eq_of_mem (cls_mem S _) (cls_mem S _) (cls_mem S (toZ15 x0))
      ((cls_eq_iff S _ _).mp hcls_x.symm) (mem_cls_self S _)

private lemma fullCode_mem_validFull15 (S : SchurRing Z15) : fullCode S ∈ validFull15 :=
  List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨symCode S, symCode_mem_validSym15 S, fullCode_mem_allRefinements S⟩,
      isFullSchur15_fullCode S⟩

end Bridge

/-- Unconditional upper bound $\Omega(15) \le 21$, proved solely under standard Lean axioms. -/
theorem schurRingCount_fifteen_le : schurRingCount 15 ≤ 21 := by
  rw [schurRingCount_def 15]
  have hinj : Function.Injective
      (fun S : SchurRing Z15 ↦ (⟨fullCode S, fullCode_mem_validFull15 S⟩ :
        {c : List (ℕ × ℕ) // c ∈ validFull15})) :=
    fun _ _ h ↦ fullCode_injective (Subtype.ext_iff.mp h)
  have hle : Nat.card (SchurRing (Multiplicative (ZMod 15))) ≤
      Nat.card {c : List (ℕ × ℕ) // c ∈ validFull15} :=
    Nat.card_le_card_of_injective _ hinj
  have hcard : Nat.card {c : List (ℕ × ℕ) // c ∈ validFull15} ≤ validFull15.length := by
    have heq : Nat.card {c : List (ℕ × ℕ) // c ∈ validFull15} =
        Fintype.card {c : List (ℕ × ℕ) // c ∈ validFull15.toFinset} := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun ⟨c, hc⟩ ↦ ⟨c, List.mem_toFinset.mpr hc⟩
          invFun := fun ⟨c, hc⟩ ↦ ⟨c, List.mem_toFinset.mp hc⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Fintype.card_coe]
    exact List.toFinset_card_le validFull15
  have hlen : validFull15.length = 21 := validFull15_length
  omega

end ZMod15Enumeration

end Papers.arxiv_2005_06373
