module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "An elementary approach to solve recursions relative to the
   enumeration of S-Motzkin paths", arXiv:2012.01178v2, https://arxiv.org/abs/2012.01178.
   Copyright © 2020 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin

/-!
# S-Motzkin, Partial S-Motzkin, and Reverse S-Motzkin Lattice Paths

Combinatorial formalization of S-Motzkin paths, left-to-right partial S-Motzkin paths, and
right-to-left partial reverse S-Motzkin paths on `Combinatorics.MotzkinPath`, together with the
coupled recurrences, support/divisibility vanishings, reversal bijection, and uniqueness principles
for `aSeq`, `bSeq`, `cSeq`, and `dSeq`.

## Main declarations

- `Papers.arxiv_2012_01178.nonDownSteps`, `Papers.arxiv_2012_01178.nonUpSteps`: filtered step lists
  ignoring down-steps or up-steps, with `nil`/`snoc`/`reverse` identities.
- `Papers.arxiv_2012_01178.IsPartialSMotzkin`, `Papers.arxiv_2012_01178.IsSMotzkin`,
  `Papers.arxiv_2012_01178.isSMotzkin_iff_counts`: alternating non-down step predicates, `snoc` and
  `getLast?` characterizations, step-count balance equations, and equality of up/level/down counts.
- `Papers.arxiv_2012_01178.PartialSMotzkinEven`, `Papers.arxiv_2012_01178.PartialSMotzkinOdd`,
  `Papers.arxiv_2012_01178.SMotzkinPath`, `Papers.arxiv_2012_01178.aSeq`,
  `Papers.arxiv_2012_01178.bSeq`: enumeration sequences, boundary values, recurrences, support and
  modulo-3 vanishings, `partialSMotzkinEvenThreeMulZeroEquiv`, and `eq_aSeq_bSeq_of_rec`.
- `Papers.arxiv_2012_01178.IsPartialRevSMotzkin`,
  `Papers.arxiv_2012_01178.PartialRevSMotzkinEven`, `Papers.arxiv_2012_01178.PartialRevSMotzkinOdd`,
  `Papers.arxiv_2012_01178.cSeq`, `Papers.arxiv_2012_01178.dSeq`: partial reverse S-Motzkin paths,
  recurrences, support and modulo-3 vanishings, `partialSMotzkinEvenZeroEquivRev`,
  `aSeq_zero_eq_cSeq_zero`, and `eq_cSeq_dSeq_of_rec`.

## Source correspondence

- `main.tex` (`arXiv:2012.01178v2`):
  - Section 1 (`Introduction`, L106–139): `IsSMotzkin`, `isSMotzkin_iff_counts`, `aSeq`, `bSeq`,
    `cSeq`, `dSeq`, and `aSeq_zero_eq_cSeq_zero`.
  - Section 2 (`The first pair of recursions`, L176–188): `IsPartialSMotzkin`,
    `PartialSMotzkinEven`, `PartialSMotzkinOdd`, `aSeq_zero_zero`, `aSeq_zero_succ`, `bSeq_zero`,
    `aSeq_succ_zero`, `aSeq_succ_succ`, `bSeq_succ`.
  - Section 3 (`The second pair of recursions`, L307–320, L366): `IsPartialRevSMotzkin`,
    `PartialRevSMotzkinEven`, `PartialRevSMotzkinOdd`, `cSeq_zero_zero`, `cSeq_zero_succ`,
    `dSeq_zero`, `cSeq_succ_zero`, `cSeq_succ_succ`, `dSeq_succ_zero`, `dSeq_succ_succ`, and
    `partialSMotzkinEvenZeroEquivRev`.
  - Section 4 (`Computing coefficients`, L448, L458): `aSeq_eq_zero_of_lt_two_mul`,
    `aSeq_eq_zero_of_not_dvd`, `bSeq_eq_zero_of_lt_two_mul_add_one`, `bSeq_eq_zero_of_not_dvd`,
    `cSeq_eq_zero_of_lt`, `cSeq_eq_zero_of_not_dvd`, `dSeq_eq_zero_of_lt_add_two`,
    `dSeq_eq_zero_of_not_dvd`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01178

open Combinatorics

/-! ### Step lists, `snoc`, and path reversal -/

private lemma ofFn_step_nil (j : ℕ) : List.ofFn (MotzkinPath.nil j).step = [] := by simp

private lemma ofFn_step_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    List.ofFn (MotzkinPath.cons s hs tail).step = s :: List.ofFn tail.step := by
  rw [List.ofFn_succ]; simp

private lemma ofFn_step_snoc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) :
    List.ofFn (ω.snoc s hs).step = List.ofFn ω.step ++ [s] := by
  induction ω with
  | nil j' => rw [MotzkinPath.snoc_nil, ofFn_step_cons, ofFn_step_nil]; simp
  | cons s₀ hs₀ tail ih =>
    rw [MotzkinPath.snoc_cons, ofFn_step_cons, ofFn_step_cons, ih, List.cons_append]

private lemma ofFn_step_reverse {p j l : ℕ} (ω : MotzkinPath p j l) :
    List.ofFn ω.reverse.step = (List.ofFn ω.step).reverse.map MotzkinStep.reverse := by
  induction ω with
  | nil j' => rw [MotzkinPath.reverse_nil, ofFn_step_nil, List.reverse_nil, List.map_nil]
  | cons s hs tail ih =>
    rw [MotzkinPath.reverse_cons, ofFn_step_snoc, ih, ofFn_step_cons, List.reverse_cons,
      List.map_append, List.map_singleton]

/-- Sublist of steps of a Motzkin path excluding down-steps. -/
def nonDownSteps {n j k : ℕ} (ω : MotzkinPath n j k) : List MotzkinStep :=
  (List.ofFn ω.step).filter (fun s ↦ decide (s ≠ .down))

theorem nonDownSteps_def {n j k : ℕ} (ω : MotzkinPath n j k) :
    nonDownSteps ω = (List.ofFn ω.step).filter (fun s ↦ decide (s ≠ .down)) := rfl

/-- Sublist of steps of a Motzkin path excluding up-steps. -/
def nonUpSteps {n j k : ℕ} (ω : MotzkinPath n j k) : List MotzkinStep :=
  (List.ofFn ω.step).filter (fun s ↦ decide (s ≠ .up))

theorem nonUpSteps_def {n j k : ℕ} (ω : MotzkinPath n j k) :
    nonUpSteps ω = (List.ofFn ω.step).filter (fun s ↦ decide (s ≠ .up)) := rfl

@[simp] theorem nonDownSteps_nil (j : ℕ) : nonDownSteps (MotzkinPath.nil j) = [] := by
  rw [nonDownSteps_def, ofFn_step_nil, List.filter_nil]

@[simp] theorem nonUpSteps_nil (j : ℕ) : nonUpSteps (MotzkinPath.nil j) = [] := by
  rw [nonUpSteps_def, ofFn_step_nil, List.filter_nil]

theorem nonDownSteps_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    nonDownSteps (MotzkinPath.cons s hs tail) =
      if s = .down then nonDownSteps tail else s :: nonDownSteps tail := by
  rw [nonDownSteps_def, ofFn_step_cons, nonDownSteps_def]; cases s <;> simp

theorem nonUpSteps_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    nonUpSteps (MotzkinPath.cons s hs tail) =
      if s = .up then nonUpSteps tail else s :: nonUpSteps tail := by
  rw [nonUpSteps_def, ofFn_step_cons, nonUpSteps_def]; cases s <;> simp

@[simp] theorem nonDownSteps_snoc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) :
    nonDownSteps (ω.snoc s hs) =
      if s = .down then nonDownSteps ω else nonDownSteps ω ++ [s] := by
  rw [nonDownSteps_def, ofFn_step_snoc, List.filter_append, nonDownSteps_def]; cases s <;> simp

@[simp] theorem nonUpSteps_snoc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) :
    nonUpSteps (ω.snoc s hs) =
      if s = .up then nonUpSteps ω else nonUpSteps ω ++ [s] := by
  rw [nonUpSteps_def, ofFn_step_snoc, List.filter_append, nonUpSteps_def]; cases s <;> simp

theorem nonDownSteps_snoc_up {p j k l : ℕ} (ω : MotzkinPath p j k)
    (hs : MotzkinStep.nextHeight? k .up = some l) :
    nonDownSteps (ω.snoc .up hs) = nonDownSteps ω ++ [.up] := by simp

theorem nonDownSteps_snoc_level {p j k l : ℕ} (ω : MotzkinPath p j k)
    (hs : MotzkinStep.nextHeight? k .level = some l) :
    nonDownSteps (ω.snoc .level hs) = nonDownSteps ω ++ [.level] := by simp

theorem nonDownSteps_snoc_down {p j k l : ℕ} (ω : MotzkinPath p j k)
    (hs : MotzkinStep.nextHeight? k .down = some l) :
    nonDownSteps (ω.snoc .down hs) = nonDownSteps ω := by simp

theorem nonUpSteps_snoc_up {p j k l : ℕ} (ω : MotzkinPath p j k)
    (hs : MotzkinStep.nextHeight? k .up = some l) :
    nonUpSteps (ω.snoc .up hs) = nonUpSteps ω := by simp

theorem nonUpSteps_snoc_level {p j k l : ℕ} (ω : MotzkinPath p j k)
    (hs : MotzkinStep.nextHeight? k .level = some l) :
    nonUpSteps (ω.snoc .level hs) = nonUpSteps ω ++ [.level] := by simp

theorem nonUpSteps_snoc_down {p j k l : ℕ} (ω : MotzkinPath p j k)
    (hs : MotzkinStep.nextHeight? k .down = some l) :
    nonUpSteps (ω.snoc .down hs) = nonUpSteps ω ++ [.down] := by simp

/-- Reversing a Motzkin path turns `nonDownSteps` into `nonUpSteps` with reversed steps. -/
theorem nonUpSteps_reverse {p j l : ℕ} (ω : MotzkinPath p j l) :
    nonUpSteps ω.reverse = (nonDownSteps ω).reverse.map MotzkinStep.reverse := by
  have hpred : ((fun s ↦ decide (s ≠ .up)) ∘ MotzkinStep.reverse) =
      (fun s ↦ decide (s ≠ .down)) := by funext s; cases s <;> rfl
  rw [nonUpSteps_def, nonDownSteps_def, ofFn_step_reverse, List.filter_map, hpred,
    List.filter_reverse, List.map_reverse]

/-- Reversing a Motzkin path turns `nonUpSteps` into `nonDownSteps` with reversed steps. -/
theorem nonDownSteps_reverse {p j l : ℕ} (ω : MotzkinPath p j l) :
    nonDownSteps ω.reverse = (nonUpSteps ω).reverse.map MotzkinStep.reverse := by
  have h := nonUpSteps_reverse ω.reverse
  rw [MotzkinPath.reverse_reverse] at h
  have hrev := congrArg (fun xs ↦ xs.reverse.map MotzkinStep.reverse) h
  simpa [List.map_reverse, List.reverse_reverse, Function.comp_def] using hrev.symm

@[simp] theorem length_nonUpSteps_reverse {p j l : ℕ} (ω : MotzkinPath p j l) :
    (nonUpSteps ω.reverse).length = (nonDownSteps ω).length := by
  rw [nonUpSteps_reverse, List.length_map, List.length_reverse]

@[simp] theorem length_nonDownSteps_reverse {p j l : ℕ} (ω : MotzkinPath p j l) :
    (nonDownSteps ω.reverse).length = (nonUpSteps ω).length := by
  rw [nonDownSteps_reverse, List.length_map, List.length_reverse]

/-! ### List alternation and step-counting helpers -/

private lemma forall_lt_append_singleton {α : Type*} (L : List α) (c : α) (p : ℕ → α) :
    (∀ (i : ℕ) (hi : i < (L ++ [c]).length), (L ++ [c])[i] = p i) ↔
      (∀ (i : ℕ) (hi : i < L.length), L[i] = p i) ∧ c = p L.length := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, by simpa using h L.length (by simp)⟩
    rw [← List.getElem_append_left hi (bs := [c])]
    exact h i (by simp; omega)
  · rintro ⟨hL, hc⟩ i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < L.length
    · simpa [List.getElem_append_left hilt] using hL i hilt
    · have hieq : i = L.length := by omega
      subst hieq; simpa using hc

private lemma altList_append_left {a b : MotzkinStep} (hab : a ≠ b) (L : List MotzkinStep) :
    (∀ (i : ℕ) (hi : i < (L ++ [a]).length), (L ++ [a])[i] = if Even i then a else b) ↔
      (∀ (i : ℕ) (hi : i < L.length), L[i] = if Even i then a else b) ∧ Even L.length := by
  rw [forall_lt_append_singleton]
  exact and_congr_right fun _ ↦ by by_cases he : Even L.length <;> simp [he, hab]

private lemma altList_append_right {a b : MotzkinStep} (hab : a ≠ b) (L : List MotzkinStep) :
    (∀ (i : ℕ) (hi : i < (L ++ [b]).length), (L ++ [b])[i] = if Even i then a else b) ↔
      (∀ (i : ℕ) (hi : i < L.length), L[i] = if Even i then a else b) ∧ Odd L.length := by
  rw [forall_lt_append_singleton]
  refine and_congr_right fun _ ↦ ?_
  by_cases he : Even L.length
  · simp [he, hab.symm, Nat.not_odd_iff_even.mpr he]
  · simp [he, Nat.not_even_iff_odd.mp he]

private lemma getLast?_iff_of_alt {a b : MotzkinStep} (hab : a ≠ b)
    {L : List MotzkinStep} (hL : L ≠ [])
    (halt : ∀ (i : ℕ) (hi : i < L.length), L[i] = if Even i then a else b) :
    (Even L.length ↔ L.getLast? = some b) ∧ (Odd L.length ↔ L.getLast? = some a) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hL).ne'
  have hlast : L.getLast? = some L[m] := by rw [List.getLast?_eq_getElem?]; simp [hm]
  have hval := halt m (by omega)
  rw [hm]
  by_cases he : Even m
  · simp [hlast, hval, he, Nat.even_add_one.not.mpr (not_not.mpr he), Even.add_one he, hab]
  · have he' : Even (m + 1) := Nat.even_add_one.mpr he
    simp [hlast, hval, he, he', Nat.not_odd_iff_even.mpr he', hab.symm]

private lemma count_altList {a b : MotzkinStep} (hab : a ≠ b) :
    ∀ (L : List MotzkinStep) (flag : Bool),
      (∀ (i : ℕ) (hi : i < L.length),
        L[i] = if (Even i ↔ flag = false) then a else b) →
      L.count a = (if flag then L.length / 2 else (L.length + 1) / 2) ∧
        L.count b = (if flag then (L.length + 1) / 2 else L.length / 2)
  | [], flag, _ => by cases flag <;> simp
  | x :: xs, flag, h => by
    have hx : x = if flag = false then a else b := by simpa using h 0 (Nat.zero_lt_succ _)
    have hxs : ∀ (i : ℕ) (hi : i < xs.length),
        xs[i] = if (Even i ↔ (!flag) = false) then a else b := fun i hi ↦ by
      cases flag <;> simpa [Nat.even_add_one] using h (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨ihA, ihB⟩ := count_altList hab xs (!flag) hxs
    cases flag with
    | false =>
      have hx' : x = a := by simpa using hx
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [hx', List.count_cons_self, List.count_cons_of_ne hab]
      simp only [Bool.not_false, ↓reduceIte] at ihA ihB; omega
    | true =>
      have hx' : x = b := by simpa using hx
      simp only [↓reduceIte, List.length_cons]
      rw [hx', List.count_cons_of_ne hab.symm, List.count_cons_self]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ihA ihB; omega

private lemma count_altList_zero {a b : MotzkinStep} (hab : a ≠ b) (L : List MotzkinStep)
    (h : ∀ (i : ℕ) (hi : i < L.length), L[i] = if Even i then a else b) :
    L.count a = (L.length + 1) / 2 ∧ L.count b = L.length / 2 :=
  by simpa using count_altList hab L false fun i hi ↦ by simpa using h i hi

private lemma count_filter_eq_of_pos (L : List MotzkinStep) {p : MotzkinStep → Bool}
    {a : MotzkinStep} (hp : p a = true) : (L.filter p).count a = L.count a := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hpx : p x = true
    · rw [List.filter_cons_of_pos hpx]
      by_cases hxa : x = a
      · subst hxa; simp [List.count_cons_self, ih]
      · simp [List.count_cons_of_ne hxa, ih]
    · have hpx' : p x = false := Bool.eq_false_iff.mpr hpx
      have hxa : x ≠ a := fun h ↦ by subst h; exact hpx hp
      rw [List.filter_cons_of_neg (by simp [hpx']), List.count_cons_of_ne hxa, ih]

private lemma altList_reverse_map {a b : MotzkinStep} (L : List MotzkinStep)
    (heven : Even L.length)
    (halt : ∀ (i : ℕ) (hi : i < L.length), L[i] = if Even i then a else b) :
    ∀ (i : ℕ) (hi : i < (L.reverse.map MotzkinStep.reverse).length),
      (L.reverse.map MotzkinStep.reverse)[i] = if Even i then b.reverse else a.reverse := by
  intro i hi
  rw [List.length_map, List.length_reverse] at hi
  rw [List.getElem_map, List.getElem_reverse, halt (L.length - 1 - i) (by omega)]
  have hpar : Even (L.length - 1 - i) ↔ ¬ Even i := by
    rcases heven with ⟨r, hr⟩
    have h2r : L.length = 2 * r := by omega
    rw [h2r]; simp only [Nat.even_iff]; omega
  by_cases hiE : Even i <;> simp [hpar, hiE]

private lemma count_cons_up (x : MotzkinStep) (xs : List MotzkinStep) :
    (x :: xs).count .up = xs.count .up + match x with | .up => 1 | _ => 0 := by cases x <;> simp

private lemma count_cons_level (x : MotzkinStep) (xs : List MotzkinStep) :
    (x :: xs).count .level = xs.count .level + match x with | .level => 1 | _ => 0 := by
  cases x <;> simp

private lemma count_cons_down (x : MotzkinStep) (xs : List MotzkinStep) :
    (x :: xs).count .down = xs.count .down + match x with | .down => 1 | _ => 0 := by
  cases x <;> simp

private lemma odd_succ_and_even_iff_false (P : Prop) (n : ℕ) (h : P → Odd n) :
    (P ∧ Odd (n + 1)) ↔ False := by
  simp only [Nat.odd_add_one, Nat.not_odd_iff_even, iff_false, not_and]
  intro hp he; exact Nat.not_even_iff_odd.mpr (h hp) he

/-! ### Step-count balance equations for Motzkin paths -/

/-- Total length of a Motzkin path equals the sum of its up, level, and down step counts. -/
theorem count_up_add_count_level_add_count_down {n j k : ℕ} (ω : MotzkinPath n j k) :
    (List.ofFn ω.step).count .up + (List.ofFn ω.step).count .level +
      (List.ofFn ω.step).count .down = n := by
  induction ω with
  | nil j' => rw [ofFn_step_nil]; simp
  | cons s hs tail ih =>
    rw [ofFn_step_cons, count_cons_up, count_cons_level, count_cons_down]
    cases s <;> dsimp only <;> omega

/-- Height balance equation for any Motzkin path from height `j` to height `k`:
`j + count .up = k + count .down`. -/
theorem height_add_count_up_eq {n j k : ℕ} (ω : MotzkinPath n j k) :
    j + (List.ofFn ω.step).count .up = k + (List.ofFn ω.step).count .down := by
  induction ω with
  | nil j' => rw [ofFn_step_nil]; simp
  | @cons p j' m l' s hs tail ih =>
    rw [ofFn_step_cons, count_cons_up, count_cons_down]
    cases s with
    | up => obtain rfl : j' + 1 = m := Option.some.inj hs; dsimp only; omega
    | level => obtain rfl : j' = m := Option.some.inj hs; dsimp only; omega
    | down =>
      cases j' with
      | zero => simp at hs
      | succ j'' => obtain rfl : j'' = m := Option.some.inj hs; dsimp only; omega

/-- Height balance equation starting from height `0`: `count .up = k + count .down`. -/
private lemma count_up_eq_add_count_down {n k : ℕ} (ω : MotzkinPath n 0 k) :
    (List.ofFn ω.step).count .up = k + (List.ofFn ω.step).count .down := by
  simpa using height_add_count_up_eq ω

/-! ### Partial S-Motzkin paths and S-Motzkin paths -/

/-- A Motzkin path starting at height `0` is a **partial S-Motzkin path** if its non-down steps
alternate starting with a level step: `.level, .up, .level, .up, ...`. -/
def IsPartialSMotzkin {n k : ℕ} (ω : MotzkinPath n 0 k) : Prop :=
  ∀ (i : ℕ) (hi : i < (nonDownSteps ω).length),
    (nonDownSteps ω)[i] = if Even i then .level else .up

theorem isPartialSMotzkin_iff {n k : ℕ} (ω : MotzkinPath n 0 k) :
    IsPartialSMotzkin ω ↔
      ∀ (i : ℕ) (hi : i < (nonDownSteps ω).length),
        (nonDownSteps ω)[i] = if Even i then .level else .up := Iff.rfl

/-- Decidability of `IsPartialSMotzkin`. -/
instance instDecidableIsPartialSMotzkin {n k : ℕ} (ω : MotzkinPath n 0 k) :
    Decidable (IsPartialSMotzkin ω) :=
  decidable_of_iff
    (∀ i : Fin (nonDownSteps ω).length, (nonDownSteps ω)[i.1] = if Even i.1 then .level else .up)
    ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

@[simp] theorem isPartialSMotzkin_nil : IsPartialSMotzkin (MotzkinPath.nil 0) := by
  intro i hi; simp at hi

@[simp] theorem isPartialSMotzkin_snoc_up {n j k : ℕ} (ω : MotzkinPath n 0 j)
    (hs : MotzkinStep.nextHeight? j .up = some k) :
    IsPartialSMotzkin (ω.snoc .up hs) ↔ IsPartialSMotzkin ω ∧ Odd (nonDownSteps ω).length := by
  rw [isPartialSMotzkin_iff, nonDownSteps_snoc_up]
  exact altList_append_right (by decide) (nonDownSteps ω)

@[simp] theorem isPartialSMotzkin_snoc_level {n j k : ℕ} (ω : MotzkinPath n 0 j)
    (hs : MotzkinStep.nextHeight? j .level = some k) :
    IsPartialSMotzkin (ω.snoc .level hs) ↔ IsPartialSMotzkin ω ∧ Even (nonDownSteps ω).length := by
  rw [isPartialSMotzkin_iff, nonDownSteps_snoc_level]
  exact altList_append_left (by decide) (nonDownSteps ω)

@[simp] theorem isPartialSMotzkin_snoc_down {n j k : ℕ} (ω : MotzkinPath n 0 j)
    (hs : MotzkinStep.nextHeight? j .down = some k) :
    IsPartialSMotzkin (ω.snoc .down hs) ↔ IsPartialSMotzkin ω := by
  rw [isPartialSMotzkin_iff, nonDownSteps_snoc_down, isPartialSMotzkin_iff]

/-- Every positive-length Motzkin path starting at height `0` has at least one non-down step. -/
theorem nonDownSteps_ne_nil {n k : ℕ} (hn : 1 ≤ n) (ω : MotzkinPath n 0 k) :
    nonDownSteps ω ≠ [] := by
  cases ω with
  | nil _ => omega
  | cons s hs tail =>
    cases s with
    | up => rw [nonDownSteps_cons]; simp
    | level => rw [nonDownSteps_cons]; simp
    | down => simp at hs

/-- For a positive-length partial S-Motzkin path, an even number of non-down steps is equivalent
to the last non-down step being an up step. -/
theorem even_length_nonDownSteps_iff_getLast? {n k : ℕ} (hn : 1 ≤ n)
    {ω : MotzkinPath n 0 k} (hω : IsPartialSMotzkin ω) :
    Even (nonDownSteps ω).length ↔ (nonDownSteps ω).getLast? = some .up :=
  (getLast?_iff_of_alt (by decide) (nonDownSteps_ne_nil hn ω) hω).1

/-- For a positive-length partial S-Motzkin path, an odd number of non-down steps is equivalent
to the last non-down step being a level step. -/
theorem odd_length_nonDownSteps_iff_getLast? {n k : ℕ} (hn : 1 ≤ n)
    {ω : MotzkinPath n 0 k} (hω : IsPartialSMotzkin ω) :
    Odd (nonDownSteps ω).length ↔ (nonDownSteps ω).getLast? = some .level :=
  (getLast?_iff_of_alt (by decide) (nonDownSteps_ne_nil hn ω) hω).2

/-- Level-step and up-step counts of a partial S-Motzkin path via `(nonDownSteps ω).length`. -/
theorem count_level_and_up_of_isPartialSMotzkin {n k : ℕ} {ω : MotzkinPath n 0 k}
    (hω : IsPartialSMotzkin ω) :
    (List.ofFn ω.step).count .level = ((nonDownSteps ω).length + 1) / 2 ∧
      (List.ofFn ω.step).count .up = (nonDownSteps ω).length / 2 := by
  have hc := count_altList_zero (a := .level) (b := .up) (by decide) (nonDownSteps ω) hω
  rw [nonDownSteps_def, count_filter_eq_of_pos _ (by decide),
    count_filter_eq_of_pos _ (by decide)] at hc
  exact hc

/-- When a partial S-Motzkin path has an even number of non-down steps, its level-step and
up-step counts are equal. -/
theorem count_level_eq_count_up_of_isPartialSMotzkin_even {n k : ℕ} {ω : MotzkinPath n 0 k}
    (hω : IsPartialSMotzkin ω) (heven : Even (nonDownSteps ω).length) :
    (List.ofFn ω.step).count .level = (List.ofFn ω.step).count .up := by
  obtain ⟨hl, hu⟩ := count_level_and_up_of_isPartialSMotzkin hω
  obtain ⟨r, hr⟩ := heven; rw [hl, hu]; omega

/-- When a partial S-Motzkin path has an odd number of non-down steps, it has one more level step
than up step. -/
theorem count_level_eq_count_up_add_one_of_isPartialSMotzkin_odd {n k : ℕ}
    {ω : MotzkinPath n 0 k} (hω : IsPartialSMotzkin ω) (hodd : Odd (nonDownSteps ω).length) :
    (List.ofFn ω.step).count .level = (List.ofFn ω.step).count .up + 1 := by
  obtain ⟨hl, hu⟩ := count_level_and_up_of_isPartialSMotzkin hω
  obtain ⟨r, hr⟩ := hodd; rw [hl, hu]; omega

/-- Length and modulo-`3` balance equations for an even-parity partial S-Motzkin path. -/
theorem balance_of_isPartialSMotzkin_even {n k : ℕ} {ω : MotzkinPath n 0 k}
    (hω : IsPartialSMotzkin ω) (heven : Even (nonDownSteps ω).length) :
    n = 2 * k + 3 * (List.ofFn ω.step).count .down ∧
      n + k = 3 * (List.ofFn ω.step).count .up := by
  have hlen := count_up_add_count_level_add_count_down ω
  have hht := count_up_eq_add_count_down ω
  have hlu := count_level_eq_count_up_of_isPartialSMotzkin_even hω heven
  omega

/-- Length and modulo-`3` balance equations for an odd-parity partial S-Motzkin path. -/
theorem balance_of_isPartialSMotzkin_odd {n k : ℕ} {ω : MotzkinPath n 0 k}
    (hω : IsPartialSMotzkin ω) (hodd : Odd (nonDownSteps ω).length) :
    n = 2 * k + 1 + 3 * (List.ofFn ω.step).count .down ∧
      n + k + 2 = 3 * ((List.ofFn ω.step).count .up + 1) := by
  have hlen := count_up_add_count_level_add_count_down ω
  have hht := count_up_eq_add_count_down ω
  have hlu := count_level_eq_count_up_add_one_of_isPartialSMotzkin_odd hω hodd
  omega

/-- A Motzkin path of length `3 * m` from height `0` to `0` is an **S-Motzkin path** if it is a
partial S-Motzkin path with an even number of non-down steps. -/
def IsSMotzkin {m : ℕ} (ω : MotzkinPath (3 * m) 0 0) : Prop :=
  IsPartialSMotzkin ω ∧ Even (nonDownSteps ω).length

theorem isSMotzkin_iff {m : ℕ} (ω : MotzkinPath (3 * m) 0 0) :
    IsSMotzkin ω ↔ IsPartialSMotzkin ω ∧ Even (nonDownSteps ω).length := Iff.rfl

/-- Decidability of `IsSMotzkin`. -/
instance instDecidableIsSMotzkin {m : ℕ} (ω : MotzkinPath (3 * m) 0 0) :
    Decidable (IsSMotzkin ω) :=
  inferInstanceAs (Decidable (IsPartialSMotzkin ω ∧ Even (nonDownSteps ω).length))

/-- Characterization of S-Motzkin paths by equal step counts `(m, m, m)` of up, level, and down
steps. -/
theorem isSMotzkin_iff_counts {m : ℕ} (ω : MotzkinPath (3 * m) 0 0) :
    IsSMotzkin ω ↔
      IsPartialSMotzkin ω ∧
        (List.ofFn ω.step).count .up = m ∧
        (List.ofFn ω.step).count .level = m ∧
        (List.ofFn ω.step).count .down = m := by
  constructor
  · rintro ⟨hω, heven⟩
    have hbal := balance_of_isPartialSMotzkin_even hω heven
    have hht := count_up_eq_add_count_down ω
    have hlu := count_level_eq_count_up_of_isPartialSMotzkin_even hω heven
    refine ⟨hω, by omega, by omega, by omega⟩
  · rintro ⟨hω, hup, hlv, _⟩
    refine ⟨hω, ?_⟩
    obtain ⟨hl, hu⟩ := count_level_and_up_of_isPartialSMotzkin hω
    have hlen : (nonDownSteps ω).length = 2 * m := by omega
    exact ⟨m, by omega⟩

/-! ### Last-step decomposition helpers for subtypes -/

private def motzkinPathSuccZeroEquiv (n : ℕ) :
    MotzkinPath (n + 1) 0 0 ≃ MotzkinPath n 0 0 ⊕ MotzkinPath n 0 1 where
  toFun ω :=
    match MotzkinPath.equivSuccRight n 0 0 ω with
    | Sum.inl y => y.elim
    | Sum.inr (Sum.inl t) => Sum.inl t
    | Sum.inr (Sum.inr t) => Sum.inr t
  invFun
    | Sum.inl t => t.snoc .level (MotzkinStep.nextHeight?_level 0)
    | Sum.inr t => t.snoc .down (MotzkinStep.nextHeight?_down_succ 0)
  left_inv ω := by
    have h := (MotzkinPath.equivSuccRight n 0 0).symm_apply_apply ω
    rcases he : MotzkinPath.equivSuccRight n 0 0 ω with y | t | t
    · exact y.elim
    · rw [he, MotzkinPath.equivSuccRight_symm_inr_inl] at h; dsimp only; rw [he]; exact h
    · rw [he, MotzkinPath.equivSuccRight_symm_inr_inr] at h; dsimp only; rw [he]; exact h
  right_inv x := by
    rcases x with t | t
    · have ht : MotzkinPath.equivSuccRight n 0 0
          (t.snoc .level (MotzkinStep.nextHeight?_level 0)) = Sum.inr (Sum.inl t) :=
        (MotzkinPath.equivSuccRight n 0 0).eq_symm_apply.mp rfl
      dsimp only; rw [ht]
    · have ht : MotzkinPath.equivSuccRight n 0 0
          (t.snoc .down (MotzkinStep.nextHeight?_down_succ 0)) = Sum.inr (Sum.inr t) :=
        (MotzkinPath.equivSuccRight n 0 0).eq_symm_apply.mp rfl
      dsimp only; rw [ht]

private def sumSubtypeEquiv {α β : Type*} (P : α → Prop) (Q : β → Prop) :
    {x : α ⊕ β // Sum.elim P Q x} ≃ {a // P a} ⊕ {b // Q b} where
  toFun | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩ | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
  invFun | Sum.inl ⟨a, h⟩ => ⟨Sum.inl a, h⟩ | Sum.inr ⟨b, h⟩ => ⟨Sum.inr b, h⟩
  left_inv x := by rcases x with ⟨a | b, h⟩ <;> rfl
  right_inv x := by rcases x with ⟨a, h⟩ | ⟨b, h⟩ <;> rfl

private lemma card_subtypeSuccZero (n : ℕ) (P : MotzkinPath (n + 1) 0 0 → Prop)
    (Q₀ : MotzkinPath n 0 0 → Prop) (Q₁ : MotzkinPath n 0 1 → Prop)
    (h₀ : ∀ t : MotzkinPath n 0 0, P (t.snoc .level (MotzkinStep.nextHeight?_level 0)) ↔ Q₀ t)
    (h₁ : ∀ t : MotzkinPath n 0 1, P (t.snoc .down (MotzkinStep.nextHeight?_down_succ 0)) ↔ Q₁ t)
    [Fintype {ω : MotzkinPath (n + 1) 0 0 // P ω}] [Fintype {t // Q₀ t}] [Fintype {t // Q₁ t}] :
    Fintype.card {ω : MotzkinPath (n + 1) 0 0 // P ω} =
      Fintype.card {t // Q₀ t} + Fintype.card {t // Q₁ t} := by
  let e : {ω : MotzkinPath (n + 1) 0 0 // P ω} ≃ {t // Q₀ t} ⊕ {t // Q₁ t} :=
    (Equiv.subtypeEquiv (motzkinPathSuccZeroEquiv n) (fun ω ↦ by
      have hs := ((motzkinPathSuccZeroEquiv n).symm_apply_apply ω).symm
      rcases he : motzkinPathSuccZeroEquiv n ω with t | t
      · rw [hs, he]; exact h₀ t
      · rw [hs, he]; exact h₁ t)).trans (sumSubtypeEquiv Q₀ Q₁)
  simpa [Fintype.card_sum] using Fintype.card_congr e

private lemma card_subtypeSuccSucc (n k : ℕ) (P : MotzkinPath (n + 1) 0 (k + 1) → Prop)
    (Q₀ : MotzkinPath n 0 k → Prop) (Q₁ : MotzkinPath n 0 (k + 1) → Prop)
    (Q₂ : MotzkinPath n 0 (k + 2) → Prop)
    (h₀ : ∀ t : MotzkinPath n 0 k, P (t.snoc .up (MotzkinStep.nextHeight?_up k)) ↔ Q₀ t)
    (h₁ : ∀ t : MotzkinPath n 0 (k + 1),
      P (t.snoc .level (MotzkinStep.nextHeight?_level (k + 1))) ↔ Q₁ t)
    (h₂ : ∀ t : MotzkinPath n 0 (k + 2),
      P (t.snoc .down (MotzkinStep.nextHeight?_down_succ (k + 1))) ↔ Q₂ t)
    [Fintype {ω : MotzkinPath (n + 1) 0 (k + 1) // P ω}]
    [Fintype {t // Q₀ t}] [Fintype {t // Q₁ t}] [Fintype {t // Q₂ t}] :
    Fintype.card {ω : MotzkinPath (n + 1) 0 (k + 1) // P ω} =
      Fintype.card {t // Q₀ t} + (Fintype.card {t // Q₁ t} + Fintype.card {t // Q₂ t}) := by
  let e : {ω : MotzkinPath (n + 1) 0 (k + 1) // P ω} ≃
      {t // Q₀ t} ⊕ {t // Q₁ t} ⊕ {t // Q₂ t} :=
    (Equiv.subtypeEquiv (MotzkinPath.equivSuccRight n 0 (k + 1)) (fun ω ↦ by
      have hs := ((MotzkinPath.equivSuccRight n 0 (k + 1)).symm_apply_apply ω).symm
      rcases he : MotzkinPath.equivSuccRight n 0 (k + 1) ω with t | t | t
      · rw [hs, he, MotzkinPath.equivSuccRight_symm_inl]; exact h₀ t
      · rw [hs, he, MotzkinPath.equivSuccRight_symm_inr_inl]; exact h₁ t
      · rw [hs, he, MotzkinPath.equivSuccRight_symm_inr_inr]; exact h₂ t)).trans
      ((sumSubtypeEquiv Q₀ (Sum.elim Q₁ Q₂)).trans
        (Equiv.sumCongr (Equiv.refl _) (sumSubtypeEquiv Q₁ Q₂)))
  simpa [Fintype.card_sum] using Fintype.card_congr e

/-! ### Enumeration sequences `aSeq`, `bSeq`, recurrences, and uniqueness -/

/-- Partial S-Motzkin paths of length `n` ending at height `k` with an even number of non-down
steps (equivalently, when `n ≥ 1`, ending in an up non-down step). -/
abbrev PartialSMotzkinEven (n k : ℕ) : Type :=
  {ω : MotzkinPath n 0 k // IsPartialSMotzkin ω ∧ Even (nonDownSteps ω).length}

/-- Partial S-Motzkin paths of length `n` ending at height `k` with an odd number of non-down
steps (equivalently, ending in a level non-down step). -/
abbrev PartialSMotzkinOdd (n k : ℕ) : Type :=
  {ω : MotzkinPath n 0 k // IsPartialSMotzkin ω ∧ Odd (nonDownSteps ω).length}

/-- S-Motzkin paths of length `3 * m`. -/
abbrev SMotzkinPath (m : ℕ) : Type :=
  {ω : MotzkinPath (3 * m) 0 0 // IsSMotzkin ω}

/-- Number of partial S-Motzkin paths of length `n` ending at height `k` with an even number of
non-down steps (`a_{n,k}`). -/
def aSeq (n k : ℕ) : ℕ :=
  Fintype.card (PartialSMotzkinEven n k)

theorem aSeq_def (n k : ℕ) : aSeq n k = Fintype.card (PartialSMotzkinEven n k) := rfl

/-- Number of partial S-Motzkin paths of length `n` ending at height `k` with an odd number of
non-down steps (`b_{n,k}`). -/
def bSeq (n k : ℕ) : ℕ :=
  Fintype.card (PartialSMotzkinOdd n k)

theorem bSeq_def (n k : ℕ) : bSeq n k = Fintype.card (PartialSMotzkinOdd n k) := rfl

@[simp] theorem aSeq_zero_zero : aSeq 0 0 = 1 := by
  rw [aSeq_def]
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨MotzkinPath.nil 0, isPartialSMotzkin_nil, by simp⟩, fun ⟨ω, _⟩ ↦ by cases ω; rfl⟩

@[simp] theorem aSeq_zero_succ (k : ℕ) : aSeq 0 (k + 1) = 0 := by
  rw [aSeq_def]
  exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨ω, _⟩ ↦ by cases ω⟩

@[simp] theorem bSeq_zero (k : ℕ) : bSeq 0 k = 0 := by
  rw [bSeq_def]
  exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨ω, _, hodd⟩ ↦ by cases ω; simp at hodd⟩

/-- Boundary recurrence `a_{n+1, 0} = a_{n, 1}`. -/
theorem aSeq_succ_zero (n : ℕ) : aSeq (n + 1) 0 = aSeq n 1 := by
  rw [aSeq_def, aSeq_def, card_subtypeSuccZero n
    (fun ω ↦ IsPartialSMotzkin ω ∧ Even (nonDownSteps ω).length)
    (fun _ ↦ False) (fun t ↦ IsPartialSMotzkin t ∧ Even (nonDownSteps t).length)
    (fun t ↦ by simp [Nat.even_add_one]) (fun t ↦ by simp)]
  simp

/-- Recurrence `a_{n+1, k+1} = b_{n, k} + a_{n, k+2}`. -/
theorem aSeq_succ_succ (n k : ℕ) : aSeq (n + 1) (k + 1) = bSeq n k + aSeq n (k + 2) := by
  rw [aSeq_def, bSeq_def, aSeq_def, card_subtypeSuccSucc n k
    (fun ω ↦ IsPartialSMotzkin ω ∧ Even (nonDownSteps ω).length)
    (fun t ↦ IsPartialSMotzkin t ∧ Odd (nonDownSteps t).length)
    (fun _ ↦ False) (fun t ↦ IsPartialSMotzkin t ∧ Even (nonDownSteps t).length)
    (fun t ↦ by simp [Nat.even_add_one, Nat.not_even_iff_odd])
    (fun t ↦ by simp [Nat.even_add_one]) (fun t ↦ by simp)]
  simp

/-- Recurrence `b_{n+1, k} = a_{n, k} + b_{n, k+1}`. -/
theorem bSeq_succ (n k : ℕ) : bSeq (n + 1) k = aSeq n k + bSeq n (k + 1) := by
  rw [bSeq_def, aSeq_def, bSeq_def]
  cases k with
  | zero =>
    rw [card_subtypeSuccZero n
      (fun ω ↦ IsPartialSMotzkin ω ∧ Odd (nonDownSteps ω).length)
      (fun t ↦ IsPartialSMotzkin t ∧ Even (nonDownSteps t).length)
      (fun t ↦ IsPartialSMotzkin t ∧ Odd (nonDownSteps t).length)
      (fun t ↦ by simp [Nat.odd_add_one, Nat.not_odd_iff_even]) (fun t ↦ by simp)]
  | succ k' =>
    rw [card_subtypeSuccSucc n k'
      (fun ω ↦ IsPartialSMotzkin ω ∧ Odd (nonDownSteps ω).length)
      (fun _ ↦ False) (fun t ↦ IsPartialSMotzkin t ∧ Even (nonDownSteps t).length)
      (fun t ↦ IsPartialSMotzkin t ∧ Odd (nonDownSteps t).length)
      (fun t ↦ by
        simp only [isPartialSMotzkin_snoc_up, nonDownSteps_snoc_up, List.length_append,
          List.length_singleton]
        exact odd_succ_and_even_iff_false _ _ (fun h ↦ h.2))
      (fun t ↦ by simp [Nat.odd_add_one, Nat.not_odd_iff_even]) (fun t ↦ by simp)]
    simp

/-- Vanishing of `a_{n,k}` when `n < 2 * k`. -/
theorem aSeq_eq_zero_of_lt_two_mul {n k : ℕ} (h : n < 2 * k) : aSeq n k = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hω, heven⟩ ↦ by
    have hbal := (balance_of_isPartialSMotzkin_even hω heven).1; omega⟩

/-- Modulo-`3` vanishing of `a_{n,k}` when `¬ 3 ∣ (n + k)`. -/
theorem aSeq_eq_zero_of_not_dvd {n k : ℕ} (h : ¬ 3 ∣ (n + k)) : aSeq n k = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hω, heven⟩ ↦
    h ⟨_, (balance_of_isPartialSMotzkin_even hω heven).2⟩⟩

/-- Vanishing of `b_{n,k}` when `n < 2 * k + 1`. -/
theorem bSeq_eq_zero_of_lt_two_mul_add_one {n k : ℕ} (h : n < 2 * k + 1) : bSeq n k = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hω, hodd⟩ ↦ by
    have hbal := (balance_of_isPartialSMotzkin_odd hω hodd).1; omega⟩

/-- Modulo-`3` vanishing of `b_{n,k}` when `¬ 3 ∣ (n + k + 2)`. -/
theorem bSeq_eq_zero_of_not_dvd {n k : ℕ} (h : ¬ 3 ∣ (n + k + 2)) : bSeq n k = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hω, hodd⟩ ↦
    h ⟨_, (balance_of_isPartialSMotzkin_odd hω hodd).2⟩⟩

/-- Equivalence between `PartialSMotzkinEven (3 * m) 0` and `SMotzkinPath m`. -/
def partialSMotzkinEvenThreeMulZeroEquiv (m : ℕ) :
    PartialSMotzkinEven (3 * m) 0 ≃ SMotzkinPath m where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem partialSMotzkinEvenThreeMulZeroEquiv_apply (m : ℕ)
    (x : PartialSMotzkinEven (3 * m) 0) :
    (partialSMotzkinEvenThreeMulZeroEquiv m x).1 = x.1 := rfl

@[simp] theorem partialSMotzkinEvenThreeMulZeroEquiv_symm_apply (m : ℕ)
    (x : SMotzkinPath m) :
    ((partialSMotzkinEvenThreeMulZeroEquiv m).symm x).1 = x.1 := rfl

/-- Uniqueness for `(aSeq, bSeq)` scaled by an element `u` in any additive commutative monoid. -/
theorem eq_aSeq_bSeq_nsmul_of_rec {R : Type*} [AddCommMonoid R] (u : R) (a' b' : ℕ → ℕ → R)
    (ha00 : a' 0 0 = u) (ha0s : ∀ k, a' 0 (k + 1) = 0) (hb0 : ∀ k, b' 0 k = 0)
    (has0 : ∀ n, a' (n + 1) 0 = a' n 1)
    (hass : ∀ n k, a' (n + 1) (k + 1) = b' n k + a' n (k + 2))
    (hbs : ∀ n k, b' (n + 1) k = a' n k + b' n (k + 1)) (n k : ℕ) :
    a' n k = aSeq n k • u ∧ b' n k = bSeq n k • u := by
  induction n generalizing k with
  | zero =>
    constructor
    · cases k with | zero => simp [ha00] | succ k' => simp [ha0s]
    · simp [hb0]
  | succ n ih =>
    constructor
    · cases k with
      | zero => rw [has0, aSeq_succ_zero]; exact (ih 1).1
      | succ k' => rw [hass, aSeq_succ_succ, add_smul, (ih k').2, (ih (k' + 2)).1]
    · rw [hbs, bSeq_succ, add_smul, (ih k).1, (ih (k + 1)).2]

/-- Uniqueness principle for `(aSeq, bSeq)` in `ℕ`. -/
theorem eq_aSeq_bSeq_of_rec (a' b' : ℕ → ℕ → ℕ)
    (ha00 : a' 0 0 = 1) (ha0s : ∀ k, a' 0 (k + 1) = 0) (hb0 : ∀ k, b' 0 k = 0)
    (has0 : ∀ n, a' (n + 1) 0 = a' n 1)
    (hass : ∀ n k, a' (n + 1) (k + 1) = b' n k + a' n (k + 2))
    (hbs : ∀ n k, b' (n + 1) k = a' n k + b' n (k + 1)) (n k : ℕ) :
    a' n k = aSeq n k ∧ b' n k = bSeq n k := by
  simpa using eq_aSeq_bSeq_nsmul_of_rec (1 : ℕ) a' b' ha00 ha0s hb0 has0 hass hbs n k

/-- Uniqueness principle for `(aSeq, bSeq)` cast into any `AddCommMonoidWithOne`. -/
theorem eq_aSeq_bSeq_cast_of_rec {R : Type*} [AddCommMonoidWithOne R] (a' b' : ℕ → ℕ → R)
    (ha00 : a' 0 0 = 1) (ha0s : ∀ k, a' 0 (k + 1) = 0) (hb0 : ∀ k, b' 0 k = 0)
    (has0 : ∀ n, a' (n + 1) 0 = a' n 1)
    (hass : ∀ n k, a' (n + 1) (k + 1) = b' n k + a' n (k + 2))
    (hbs : ∀ n k, b' (n + 1) k = a' n k + b' n (k + 1)) (n k : ℕ) :
    a' n k = (aSeq n k : R) ∧ b' n k = (bSeq n k : R) := by
  simpa only [nsmul_one] using
    eq_aSeq_bSeq_nsmul_of_rec (1 : R) a' b' ha00 ha0s hb0 has0 hass hbs n k

/-! ### Partial reverse S-Motzkin paths, `cSeq`, `dSeq`, and reversal symmetry -/

/-- A Motzkin path starting at height `0` is a **partial reverse S-Motzkin path** if its non-up
steps alternate starting with a down step: `.down, .level, .down, .level, ...`. -/
def IsPartialRevSMotzkin {n k : ℕ} (ω : MotzkinPath n 0 k) : Prop :=
  ∀ (i : ℕ) (hi : i < (nonUpSteps ω).length),
    (nonUpSteps ω)[i] = if Even i then .down else .level

theorem isPartialRevSMotzkin_iff {n k : ℕ} (ω : MotzkinPath n 0 k) :
    IsPartialRevSMotzkin ω ↔
      ∀ (i : ℕ) (hi : i < (nonUpSteps ω).length),
        (nonUpSteps ω)[i] = if Even i then .down else .level := Iff.rfl

/-- Decidability of `IsPartialRevSMotzkin`. -/
instance instDecidableIsPartialRevSMotzkin {n k : ℕ} (ω : MotzkinPath n 0 k) :
    Decidable (IsPartialRevSMotzkin ω) :=
  decidable_of_iff
    (∀ i : Fin (nonUpSteps ω).length, (nonUpSteps ω)[i.1] = if Even i.1 then .down else .level)
    ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

@[simp] theorem isPartialRevSMotzkin_nil : IsPartialRevSMotzkin (MotzkinPath.nil 0) := by
  intro i hi; simp at hi

@[simp] theorem isPartialRevSMotzkin_snoc_up {n j k : ℕ} (ω : MotzkinPath n 0 j)
    (hs : MotzkinStep.nextHeight? j .up = some k) :
    IsPartialRevSMotzkin (ω.snoc .up hs) ↔ IsPartialRevSMotzkin ω := by
  rw [isPartialRevSMotzkin_iff, nonUpSteps_snoc_up, isPartialRevSMotzkin_iff]

@[simp] theorem isPartialRevSMotzkin_snoc_level {n j k : ℕ} (ω : MotzkinPath n 0 j)
    (hs : MotzkinStep.nextHeight? j .level = some k) :
    IsPartialRevSMotzkin (ω.snoc .level hs) ↔
      IsPartialRevSMotzkin ω ∧ Odd (nonUpSteps ω).length := by
  rw [isPartialRevSMotzkin_iff, nonUpSteps_snoc_level]
  exact altList_append_right (by decide) (nonUpSteps ω)

@[simp] theorem isPartialRevSMotzkin_snoc_down {n j k : ℕ} (ω : MotzkinPath n 0 j)
    (hs : MotzkinStep.nextHeight? j .down = some k) :
    IsPartialRevSMotzkin (ω.snoc .down hs) ↔
      IsPartialRevSMotzkin ω ∧ Even (nonUpSteps ω).length := by
  rw [isPartialRevSMotzkin_iff, nonUpSteps_snoc_down]
  exact altList_append_left (by decide) (nonUpSteps ω)

/-- Every positive-length Motzkin path from height `0` to `0` has at least one non-up step. -/
theorem nonUpSteps_ne_nil_of_pos_zero {n : ℕ} (hn : 1 ≤ n) (ω : MotzkinPath n 0 0) :
    nonUpSteps ω ≠ [] := by
  intro hnil
  have hc (s : MotzkinStep) (hs : s ≠ .up) : (List.ofFn ω.step).count s = 0 := by
    rw [← count_filter_eq_of_pos (List.ofFn ω.step) (p := fun x ↦ decide (x ≠ .up))
      (by simp [hs]), ← nonUpSteps_def, hnil, List.count_nil]
  have hc_lv := hc .level (by decide)
  have hc_dn := hc .down (by decide)
  have hht := count_up_eq_add_count_down ω
  have hlen := count_up_add_count_level_add_count_down ω
  omega

/-- For a partial reverse S-Motzkin path, an odd number of non-up steps is equivalent to the last
non-up step being a down step. -/
theorem odd_length_nonUpSteps_iff_getLast? {n k : ℕ} {ω : MotzkinPath n 0 k}
    (hω : IsPartialRevSMotzkin ω) :
    Odd (nonUpSteps ω).length ↔ (nonUpSteps ω).getLast? = some .down := by
  constructor
  · intro hodd
    have hne : nonUpSteps ω ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hodd
      exact Nat.not_odd_iff_even.mpr (by simp) hodd
    exact (getLast?_iff_of_alt (by decide) hne hω).2.mp hodd
  · intro hlast
    have hne : nonUpSteps ω ≠ [] := by intro hnil; simp [hnil] at hlast
    exact (getLast?_iff_of_alt (by decide) hne hω).2.mpr hlast

/-- For a partial reverse S-Motzkin path with nonempty `nonUpSteps`, an even number of non-up
steps is equivalent to the last non-up step being a level step. -/
theorem even_length_nonUpSteps_iff_getLast? {n k : ℕ} {ω : MotzkinPath n 0 k}
    (hω : IsPartialRevSMotzkin ω) (hne : nonUpSteps ω ≠ []) :
    Even (nonUpSteps ω).length ↔ (nonUpSteps ω).getLast? = some .level :=
  (getLast?_iff_of_alt (by decide) hne hω).1

/-- Down-step and level-step counts of a partial reverse S-Motzkin path in terms of
`(nonUpSteps ω).length`. -/
theorem count_down_and_level_of_isPartialRevSMotzkin {n k : ℕ} {ω : MotzkinPath n 0 k}
    (hω : IsPartialRevSMotzkin ω) :
    (List.ofFn ω.step).count .down = ((nonUpSteps ω).length + 1) / 2 ∧
      (List.ofFn ω.step).count .level = (nonUpSteps ω).length / 2 := by
  have hc := count_altList_zero (a := .down) (b := .level) (by decide) (nonUpSteps ω) hω
  rw [nonUpSteps_def, count_filter_eq_of_pos _ (by decide),
    count_filter_eq_of_pos _ (by decide)] at hc
  exact hc

/-- Length and modulo-`3` balance equations for an even-parity partial reverse S-Motzkin path. -/
theorem balance_of_isPartialRevSMotzkin_even {n k : ℕ} {ω : MotzkinPath n 0 k}
    (hω : IsPartialRevSMotzkin ω) (heven : Even (nonUpSteps ω).length) :
    n = k + 3 * (List.ofFn ω.step).count .down ∧
      n + 2 * k = 3 * (k + (List.ofFn ω.step).count .down) := by
  obtain ⟨hd, hl⟩ := count_down_and_level_of_isPartialRevSMotzkin hω
  obtain ⟨r, hr⟩ := heven
  have hlen := count_up_add_count_level_add_count_down ω
  have hht := count_up_eq_add_count_down ω
  omega

/-- Length and modulo-`3` balance equations for an odd-parity partial reverse S-Motzkin path. -/
theorem balance_of_isPartialRevSMotzkin_odd {n k : ℕ} {ω : MotzkinPath n 0 k}
    (hω : IsPartialRevSMotzkin ω) (hodd : Odd (nonUpSteps ω).length) :
    n = k + 2 + 3 * (List.ofFn ω.step).count .level ∧
      n + 2 * k + 1 = 3 * (k + (List.ofFn ω.step).count .level + 1) := by
  obtain ⟨hd, hl⟩ := count_down_and_level_of_isPartialRevSMotzkin hω
  obtain ⟨r, hr⟩ := hodd
  have hlen := count_up_add_count_level_add_count_down ω
  have hht := count_up_eq_add_count_down ω
  omega

/-- Partial reverse S-Motzkin paths of length `n` ending at height `k` with an even number of
non-up steps (equivalently, when nonempty, ending in a level non-up step). -/
abbrev PartialRevSMotzkinEven (n k : ℕ) : Type :=
  {ω : MotzkinPath n 0 k // IsPartialRevSMotzkin ω ∧ Even (nonUpSteps ω).length}

/-- Partial reverse S-Motzkin paths of length `n` ending at height `k` with an odd number of
non-up steps (equivalently, ending in a down non-up step). -/
abbrev PartialRevSMotzkinOdd (n k : ℕ) : Type :=
  {ω : MotzkinPath n 0 k // IsPartialRevSMotzkin ω ∧ Odd (nonUpSteps ω).length}

/-- Number of partial reverse S-Motzkin paths of length `n` ending at height `k` with an even
number of non-up steps (`c_{n,k}`). -/
def cSeq (n k : ℕ) : ℕ :=
  Fintype.card (PartialRevSMotzkinEven n k)

theorem cSeq_def (n k : ℕ) : cSeq n k = Fintype.card (PartialRevSMotzkinEven n k) := rfl

/-- Number of partial reverse S-Motzkin paths of length `n` ending at height `k` with an odd
number of non-up steps (`d_{n,k}`). -/
def dSeq (n k : ℕ) : ℕ :=
  Fintype.card (PartialRevSMotzkinOdd n k)

theorem dSeq_def (n k : ℕ) : dSeq n k = Fintype.card (PartialRevSMotzkinOdd n k) := rfl

@[simp] theorem cSeq_zero_zero : cSeq 0 0 = 1 := by
  rw [cSeq_def]
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨MotzkinPath.nil 0, isPartialRevSMotzkin_nil, by simp⟩, fun ⟨ω, _⟩ ↦ by cases ω; rfl⟩

@[simp] theorem cSeq_zero_succ (k : ℕ) : cSeq 0 (k + 1) = 0 := by
  rw [cSeq_def]
  exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨ω, _⟩ ↦ by cases ω⟩

@[simp] theorem dSeq_zero (k : ℕ) : dSeq 0 k = 0 := by
  rw [dSeq_def]
  exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨ω, _, hodd⟩ ↦ by cases ω; simp at hodd⟩

/-- Boundary recurrence `c_{n+1, 0} = d_{n, 0}`. -/
theorem cSeq_succ_zero (n : ℕ) : cSeq (n + 1) 0 = dSeq n 0 := by
  rw [cSeq_def, dSeq_def, card_subtypeSuccZero n
    (fun ω ↦ IsPartialRevSMotzkin ω ∧ Even (nonUpSteps ω).length)
    (fun t ↦ IsPartialRevSMotzkin t ∧ Odd (nonUpSteps t).length) (fun _ ↦ False)
    (fun t ↦ by simp [Nat.even_add_one, Nat.not_even_iff_odd])
    (fun t ↦ by simp [Nat.even_add_one])]
  simp

/-- Recurrence `c_{n+1, k+1} = c_{n, k} + d_{n, k+1}`. -/
theorem cSeq_succ_succ (n k : ℕ) : cSeq (n + 1) (k + 1) = cSeq n k + dSeq n (k + 1) := by
  rw [cSeq_def, cSeq_def, dSeq_def, card_subtypeSuccSucc n k
    (fun ω ↦ IsPartialRevSMotzkin ω ∧ Even (nonUpSteps ω).length)
    (fun t ↦ IsPartialRevSMotzkin t ∧ Even (nonUpSteps t).length)
    (fun t ↦ IsPartialRevSMotzkin t ∧ Odd (nonUpSteps t).length) (fun _ ↦ False)
    (fun t ↦ by simp)
    (fun t ↦ by simp [Nat.even_add_one, Nat.not_even_iff_odd])
    (fun t ↦ by simp [Nat.even_add_one])]
  simp

/-- Boundary recurrence `d_{n+1, 0} = c_{n, 1}`. -/
theorem dSeq_succ_zero (n : ℕ) : dSeq (n + 1) 0 = cSeq n 1 := by
  rw [dSeq_def, cSeq_def, card_subtypeSuccZero n
    (fun ω ↦ IsPartialRevSMotzkin ω ∧ Odd (nonUpSteps ω).length)
    (fun _ ↦ False) (fun t ↦ IsPartialRevSMotzkin t ∧ Even (nonUpSteps t).length)
    (fun t ↦ by
      simp only [isPartialRevSMotzkin_snoc_level, nonUpSteps_snoc_level, List.length_append,
        List.length_singleton]
      exact odd_succ_and_even_iff_false _ _ (fun h ↦ h.2))
    (fun t ↦ by simp [Nat.odd_add_one, Nat.not_odd_iff_even])]
  simp

/-- Recurrence `d_{n+1, k+1} = d_{n, k} + c_{n, k+2}`. -/
theorem dSeq_succ_succ (n k : ℕ) : dSeq (n + 1) (k + 1) = dSeq n k + cSeq n (k + 2) := by
  rw [dSeq_def, dSeq_def, cSeq_def, card_subtypeSuccSucc n k
    (fun ω ↦ IsPartialRevSMotzkin ω ∧ Odd (nonUpSteps ω).length)
    (fun t ↦ IsPartialRevSMotzkin t ∧ Odd (nonUpSteps t).length)
    (fun _ ↦ False) (fun t ↦ IsPartialRevSMotzkin t ∧ Even (nonUpSteps t).length)
    (fun t ↦ by simp)
    (fun t ↦ by
      simp only [isPartialRevSMotzkin_snoc_level, nonUpSteps_snoc_level, List.length_append,
        List.length_singleton]
      exact odd_succ_and_even_iff_false _ _ (fun h ↦ h.2))
    (fun t ↦ by simp [Nat.odd_add_one, Nat.not_odd_iff_even])]
  simp

/-- Vanishing of `c_{n,k}` when `n < k`. -/
theorem cSeq_eq_zero_of_lt {n k : ℕ} (h : n < k) : cSeq n k = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hω, heven⟩ ↦ by
    have hbal := (balance_of_isPartialRevSMotzkin_even hω heven).1; omega⟩

/-- Modulo-`3` vanishing of `c_{n,k}` when `¬ 3 ∣ (n + 2 * k)`. -/
theorem cSeq_eq_zero_of_not_dvd {n k : ℕ} (h : ¬ 3 ∣ (n + 2 * k)) : cSeq n k = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hω, heven⟩ ↦
    h ⟨_, (balance_of_isPartialRevSMotzkin_even hω heven).2⟩⟩

/-- Vanishing of `d_{n,k}` when `n < k + 2`. -/
theorem dSeq_eq_zero_of_lt_add_two {n k : ℕ} (h : n < k + 2) : dSeq n k = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hω, hodd⟩ ↦ by
    have hbal := (balance_of_isPartialRevSMotzkin_odd hω hodd).1; omega⟩

/-- Modulo-`3` vanishing of `d_{n,k}` when `¬ 3 ∣ (n + 2 * k + 1)`. -/
theorem dSeq_eq_zero_of_not_dvd {n k : ℕ} (h : ¬ 3 ∣ (n + 2 * k + 1)) : dSeq n k = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hω, hodd⟩ ↦
    h ⟨_, (balance_of_isPartialRevSMotzkin_odd hω hodd).2⟩⟩

/-- Path reversal bijection between `PartialSMotzkinEven n 0` and `PartialRevSMotzkinEven n 0`. -/
def partialSMotzkinEvenZeroEquivRev (n : ℕ) :
    PartialSMotzkinEven n 0 ≃ PartialRevSMotzkinEven n 0 where
  toFun x :=
    ⟨x.1.reverse,
      fun i hi ↦ by
        simp only [nonUpSteps_reverse] at hi ⊢
        simpa using altList_reverse_map (nonDownSteps x.1) x.2.2 x.2.1 i hi,
      by simpa using x.2.2⟩
  invFun y :=
    ⟨y.1.reverse,
      fun i hi ↦ by
        simp only [nonDownSteps_reverse] at hi ⊢
        simpa using altList_reverse_map (nonUpSteps y.1) y.2.2 y.2.1 i hi,
      by simpa using y.2.2⟩
  left_inv x := Subtype.ext (MotzkinPath.reverse_reverse x.1)
  right_inv y := Subtype.ext (MotzkinPath.reverse_reverse y.1)

@[simp] theorem partialSMotzkinEvenZeroEquivRev_apply (n : ℕ) (x : PartialSMotzkinEven n 0) :
    (partialSMotzkinEvenZeroEquivRev n x).1 = x.1.reverse := rfl

@[simp] theorem partialSMotzkinEvenZeroEquivRev_symm_apply (n : ℕ)
    (y : PartialRevSMotzkinEven n 0) :
    ((partialSMotzkinEvenZeroEquivRev n).symm y).1 = y.1.reverse := rfl

/-- Equality of boundary counts `a_{n,0} = c_{n,0}` via path reversal. -/
theorem aSeq_zero_eq_cSeq_zero (n : ℕ) : aSeq n 0 = cSeq n 0 := by
  rw [aSeq_def, cSeq_def]
  exact Fintype.card_congr (partialSMotzkinEvenZeroEquivRev n)

/-- Uniqueness for `(cSeq, dSeq)` scaled by an element `u` in any additive commutative monoid. -/
theorem eq_cSeq_dSeq_nsmul_of_rec {R : Type*} [AddCommMonoid R] (u : R) (c' d' : ℕ → ℕ → R)
    (hc00 : c' 0 0 = u) (hc0s : ∀ k, c' 0 (k + 1) = 0) (hd0 : ∀ k, d' 0 k = 0)
    (hcs0 : ∀ n, c' (n + 1) 0 = d' n 0)
    (hcss : ∀ n k, c' (n + 1) (k + 1) = c' n k + d' n (k + 1))
    (hds0 : ∀ n, d' (n + 1) 0 = c' n 1)
    (hdss : ∀ n k, d' (n + 1) (k + 1) = d' n k + c' n (k + 2)) (n k : ℕ) :
    c' n k = cSeq n k • u ∧ d' n k = dSeq n k • u := by
  induction n generalizing k with
  | zero =>
    constructor
    · cases k with | zero => simp [hc00] | succ k' => simp [hc0s]
    · simp [hd0]
  | succ n ih =>
    constructor
    · cases k with
      | zero => rw [hcs0, cSeq_succ_zero]; exact (ih 0).2
      | succ k' => rw [hcss, cSeq_succ_succ, add_smul, (ih k').1, (ih (k' + 1)).2]
    · cases k with
      | zero => rw [hds0, dSeq_succ_zero]; exact (ih 1).1
      | succ k' => rw [hdss, dSeq_succ_succ, add_smul, (ih k').2, (ih (k' + 2)).1]

/-- Uniqueness principle for `(cSeq, dSeq)` in `ℕ`. -/
theorem eq_cSeq_dSeq_of_rec (c' d' : ℕ → ℕ → ℕ)
    (hc00 : c' 0 0 = 1) (hc0s : ∀ k, c' 0 (k + 1) = 0) (hd0 : ∀ k, d' 0 k = 0)
    (hcs0 : ∀ n, c' (n + 1) 0 = d' n 0)
    (hcss : ∀ n k, c' (n + 1) (k + 1) = c' n k + d' n (k + 1))
    (hds0 : ∀ n, d' (n + 1) 0 = c' n 1)
    (hdss : ∀ n k, d' (n + 1) (k + 1) = d' n k + c' n (k + 2)) (n k : ℕ) :
    c' n k = cSeq n k ∧ d' n k = dSeq n k := by
  simpa using eq_cSeq_dSeq_nsmul_of_rec (1 : ℕ) c' d' hc00 hc0s hd0 hcs0 hcss hds0 hdss n k

/-- Uniqueness principle for `(cSeq, dSeq)` cast into any `AddCommMonoidWithOne`. -/
theorem eq_cSeq_dSeq_cast_of_rec {R : Type*} [AddCommMonoidWithOne R] (c' d' : ℕ → ℕ → R)
    (hc00 : c' 0 0 = 1) (hc0s : ∀ k, c' 0 (k + 1) = 0) (hd0 : ∀ k, d' 0 k = 0)
    (hcs0 : ∀ n, c' (n + 1) 0 = d' n 0)
    (hcss : ∀ n k, c' (n + 1) (k + 1) = c' n k + d' n (k + 1))
    (hds0 : ∀ n, d' (n + 1) 0 = c' n 1)
    (hdss : ∀ n k, d' (n + 1) (k + 1) = d' n k + c' n (k + 2)) (n k : ℕ) :
    c' n k = (cSeq n k : R) ∧ d' n k = (dSeq n k : R) := by
  simpa only [nsmul_one] using
    eq_cSeq_dSeq_nsmul_of_rec (1 : R) c' d' hc00 hc0s hd0 hcs0 hcss hds0 hdss n k

end Papers.arxiv_2012_01178
