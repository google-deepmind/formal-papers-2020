module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Precise estimation on the
   order of local testability of deterministic finite automaton", arXiv:2011.06253v1,
   https://arxiv.org/abs/2011.06253. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06253.BetaBounds
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Order Computation for Strongly Connected DFAs (Theorem 3.13 / 3.12)

This module formalizes compiled **Theorem 3.13** (author-numbered Theorem 3.12,
`main.tex:652-662`) of A. N. Trahtman, *"Precise estimation on the order of local testability of
deterministic finite automaton"* (`arXiv:2011.06253v1`, LNCS 1436, 1998):

* For a strongly connected reduced deterministic finite automaton `A` represented by its transition
  table `table : List (List (Option ℕ))` (encoded in standard binary via `encTransitionTable`),
  the explicit Bellman-Ford / longest-path dynamic program `orderOfTable` computes `some k` when
  `A` is precisely `k`-testable and `none` when `A` is not locally testable (`orderOfTable_spec`).
* `computableInPolyTime_orderOfTable`: `orderOfTable` is computable in polynomial time on a
  multi-tape Turing machine (`Turing.MultiTapeTM.ComputableInPolyTime`).
* `TableOrder`: independent graph-theoretic characterization of the exact local-testability
  order determined by the 2-tuple graph `ΓΓ` of a transition table, equivalent to
  `PartialDFA.IsPreciselyKTestable` on strongly connected reduced DFAs
  (`tableOrder_iff_isPreciselyKTestable`) and matching `orderOfTable`
  (`orderOfTable_eq_some_iff_tableOrder`).
* `theorem_3_12`: function-problem polynomial-time theorem matching `main.tex:652-662`.
* `theorem_3_12_mem_P` and `theorem_3_12_exact_mem_P`: the associated decision problems ("exact
  order ≤ k" and "exact order = k" on `TableOrder`, with public unfolding lemmas
  `mem_strongConnOrderLeProblem_iff*` and `mem_strongConnExactOrderProblem_iff*`) belong to
  `Cslib.Complexity.P`.
-/

public section

namespace Papers.arxiv_2011_06253

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ## Transition-Table Encoding and Representation -/

/-- Binary encoding of a partial DFA transition table `List (List (Option ℕ))`: row `q` lists the
optional next state `step q a` (in binary) for each input letter `a`. -/
abbrev encTransitionTable : List (List (Option ℕ)) ↪ List Bool :=
  encList (encList (encOption encNat))

/-- Unary-entry transition table encoding used internally after capping indices at `n`. -/
private abbrev encUnaryTable : List (List (Option ℕ)) ↪ List Bool :=
  encList (encList (encOption encUnary))

/-- Predicate asserting that `table` encodes the transition function of `A : PartialDFA (Fin m)
(Fin n)`. -/
def RepresentsDFA {m n : ℕ} (table : List (List (Option ℕ)))
    (A : PartialDFA (Fin m) (Fin n)) : Prop :=
  table.length = n ∧ ∀ q : Fin n, (table.getD q.val []).length = m ∧
    ∀ a : Fin m, (table.getD q.val []).getD a.val none = (A.step q a).map Fin.val

/-- Public unfolding lemma for `RepresentsDFA`. -/
theorem representsDFA_iff {m n : ℕ} {table : List (List (Option ℕ))}
    {A : PartialDFA (Fin m) (Fin n)} :
    RepresentsDFA table A ↔ table.length = n ∧ ∀ q : Fin n, (table.getD q.val []).length = m ∧
      ∀ a : Fin m, (table.getD q.val []).getD a.val none = (A.step q a).map Fin.val := Iff.rfl

/-- Canonical transition table of a finite `PartialDFA (Fin m) (Fin n)`. -/
def PartialDFA.toTable {m n : ℕ} (A : PartialDFA (Fin m) (Fin n)) : List (List (Option ℕ)) :=
  (List.finRange n).map fun q => (List.finRange m).map fun a => (A.step q a).map Fin.val

theorem PartialDFA.representsDFA_toTable {m n : ℕ} (A : PartialDFA (Fin m) (Fin n)) :
    RepresentsDFA A.toTable A := by
  refine ⟨by simp [PartialDFA.toTable], fun q => ?_⟩
  have hrow : A.toTable.getD q.val [] =
      (List.finRange m).map (fun a => (A.step q a).map Fin.val) := by
    rw [List.getD_eq_getElem _ _ (by simp [PartialDFA.toTable])]; simp [PartialDFA.toTable]
  refine ⟨by rw [hrow]; simp, fun a => by rw [hrow, List.getD_eq_getElem _ _ (by simp)]; simp⟩

/-! ## Explicit Polynomial-Time Longest-Path Algorithm on `ΓΓ` -/

/-- Maximum element of a list of natural numbers (or `0` on the empty list). -/
def listMax (l : List ℕ) : ℕ :=
  l.foldl max 0

/-- Normalize a binary transition table into one whose `some y` entries all satisfy `y < n`
(encoded in unary). -/
def normalizeTable (table : List (List (Option ℕ))) : List (List (Option ℕ)) :=
  table.map fun row =>
    row.map fun o =>
      o.elim none fun x =>
        let y := min table.length x
        if decide (y < table.length) then some y else none

/-- Contribution of a single matched transition pair `(step p a, step q a)` to one Bellman-Ford
relaxation round on `ΓΓ`. -/
def edgeStep (T : List (List (Option ℕ))) (dp : List ℕ) (e : Option ℕ × Option ℕ) : ℕ :=
  e.1.elim 0 fun p' =>
    e.2.elim 0 fun q' =>
      if p' == q' then 0 else min (T.length * T.length) (dp.getD (p' * T.length + q') 0 + 1)

/-- Updated longest-path bound for ordered pair `(p, q)` after one relaxation round. -/
def pairRelax (T : List (List (Option ℕ))) (dp : List ℕ) (p q : ℕ) : ℕ :=
  if p == q then 0
  else listMax (((T.getD p []).zip (T.getD q [])).map (edgeStep T dp))

/-- One synchronous relaxation round updating all `n * n` entries `(p, q)`. -/
def dpStep (T : List (List (Option ℕ))) (dp : List ℕ) : List ℕ :=
  ((List.range T.length).map fun p =>
    (List.range T.length).map fun q => pairRelax T dp p q).flatten

/-- Run `n * n` synchronous relaxation rounds starting from all zeros. -/
def dpTable (T : List (List (Option ℕ))) : List ℕ :=
  (dpStep T)^[T.length * T.length] (List.replicate (T.length * T.length) 0)

/-- Extract the exact order of local testability (or `none` if `ΓΓ` has a cycle) from a normalized
transition table. -/
def orderFromNormalized (T : List (List (Option ℕ))) : Option ℕ :=
  if decide (T.length ≤ 1) then some 1
  else if (dpTable T).any (fun d => decide (T.length * T.length ≤ d)) then none
  else some (listMax (dpTable T) + 2)

/-- Polynomial-time algorithm computing the exact order of local testability of a strongly
connected reduced DFA given its transition table (`none` if not locally testable). -/
def orderOfTable (table : List (List (Option ℕ))) : Option ℕ :=
  orderFromNormalized (normalizeTable table)

/-- Boolean decider for "is locally testable with order `≤ k`". -/
def orderLeDecider (x : List (List (Option ℕ)) × ℕ) : Bool :=
  (orderOfTable x.1).elim false fun ord => decide (ord ≤ x.2)

/-- Boolean decider for "is precisely `k`-testable". -/
def exactOrderDecider (x : List (List (Option ℕ)) × ℕ) : Bool :=
  (orderOfTable x.1).elim false fun ord => ord == x.2

/-! ## Polynomial-Time Computability Proofs -/

private theorem foldl_max_le (l : List ℕ) (a M : ℕ) (ha : a ≤ M) (hl : ∀ x ∈ l, x ≤ M) :
    l.foldl max a ≤ M := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max a x) (max_le ha (hl x (List.mem_cons_self ..)))
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

private theorem le_foldl_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left a x) (ih (max a x))

private theorem le_foldl_max_of_mem (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right a x) (le_foldl_max_init ys (max a x))
    · exact ih (max a y) hmem

private theorem foldl_max_mem_or_eq (l : List ℕ) (a : ℕ) :
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max a x) with h | h
    · rw [h]
      rcases max_choice a x with hm | hm
      · left; exact hm
      · right; rw [hm]; exact List.mem_cons_self ..
    · right; exact List.mem_cons_of_mem _ h

private theorem listMax_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) : listMax l ≤ M :=
  foldl_max_le l 0 M (Nat.zero_le M) h

private theorem le_listMax_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ listMax l :=
  le_foldl_max_of_mem l 0 x hx

private theorem exists_mem_eq_listMax {l : List ℕ} (hl : l ≠ []) : ∃ x ∈ l, x = listMax l := by
  rcases foldl_max_mem_or_eq l 0 with h0 | hmem
  · cases l with
    | nil => exact absurd rfl hl
    | cons a t =>
      have ha : a ≤ 0 := h0 ▸ le_listMax_of_mem (List.mem_cons_self ..)
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
      exact ⟨a, List.mem_cons_self .., ha0.trans h0.symm⟩
  · exact ⟨listMax l, hmem, rfl⟩

private theorem dpStep_length (T : List (List (Option ℕ))) (dp : List ℕ) :
    (dpStep T dp).length = T.length * T.length := by
  unfold dpStep
  rw [List.length_flatten, List.map_map]
  have hmap :
      ((List.range T.length).map (List.length ∘ fun p =>
        (List.range T.length).map fun q => pairRelax T dp p q)) =
      List.replicate T.length T.length := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem edgeStep_le (T : List (List (Option ℕ))) (dp : List ℕ) (e : Option ℕ × Option ℕ) :
    edgeStep T dp e ≤ T.length * T.length := by
  unfold edgeStep
  cases e.1 with
  | none => exact Nat.zero_le _
  | some p' =>
    cases e.2 with
    | none => exact Nat.zero_le _
    | some q' =>
      dsimp only [Option.elim]
      by_cases hpq : (p' == q') = true
      · simp [hpq]
      · simp [hpq]

private theorem pairRelax_le (T : List (List (Option ℕ))) (dp : List ℕ) (p q : ℕ) :
    pairRelax T dp p q ≤ T.length * T.length := by
  unfold pairRelax
  by_cases hpq : (p == q) = true
  · simp [hpq]
  · simp only [hpq, Bool.false_eq_true, ↓reduceIte]
    refine listMax_le _ _ fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    exact edgeStep_le T dp e

private theorem dpStep_mem_le (T : List (List (Option ℕ))) (dp : List ℕ) {d : ℕ}
    (hd : d ∈ dpStep T dp) : d ≤ T.length * T.length := by
  unfold dpStep at hd
  rw [List.mem_flatten] at hd
  rcases hd with ⟨row, hrow, hdrow⟩
  rcases List.mem_map.mp hrow with ⟨p, _, rfl⟩
  rcases List.mem_map.mp hdrow with ⟨q, _, rfl⟩
  exact pairRelax_le T dp p q

private theorem dpStep_getD (T : List (List (Option ℕ))) (dp : List ℕ) {p q : ℕ}
    (hp : p < T.length) (hq : q < T.length) :
    (dpStep T dp).getD (p * T.length + q) 0 = pairRelax T dp p q := by
  set n := T.length
  have hget : ∀ (k : ℕ) (f : ℕ → List ℕ), (∀ i, (f i).length = n) →
      ∀ p < k, ∀ q < n,
        (((List.range k).map f).flatten).getD (p * n + q) 0 = (f p).getD q 0 := by
    intro k f hlen
    induction k with
    | zero => intro p hp; omega
    | succ k ih =>
      intro p hp q hq
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
      have hpre_len : (((List.range k).map f).flatten).length = k * n := by
        rw [List.length_flatten, List.map_map]
        have hrep : (List.range k).map (List.length ∘ f) = List.replicate k n := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp [hlen]
        rw [hrep, List.sum_replicate, smul_eq_mul]
      by_cases hpk : p < k
      · have hlt : p * n + q < (((List.range k).map f).flatten).length := by
          rw [hpre_len]
          have h1 : (p + 1) * n ≤ k * n := Nat.mul_le_mul_right n hpk
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
        exact ih p hpk q hq
      · have hpeq : p = k := by omega
        subst hpeq
        have hge : (((List.range p).map f).flatten).length ≤ p * n + q := by
          rw [hpre_len]; omega
        have hlt_tot : p * n + q < (((List.range p).map f).flatten ++ f p).length := by
          rw [List.length_append, hpre_len, hlen p]; omega
        rw [List.getD_eq_getElem _ _ hlt_tot, List.getElem_append_right hge]
        have hsub : p * n + q - (((List.range p).map f).flatten).length = q := by
          rw [hpre_len]; omega
        simp only [hsub, List.getD_eq_getElem _ _ (by rw [hlen p]; exact hq)]
  have h1 := hget n (fun p => (List.range n).map fun q => pairRelax T dp p q)
    (fun p => by simp) p hp q hq
  rw [dpStep, h1,
    List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hq)]
  simp

private theorem dpIter_length_and_bound (T : List (List (Option ℕ))) (i : ℕ) :
    ((dpStep T)^[i] (List.replicate (T.length * T.length) 0)).length = T.length * T.length ∧
    ∀ d ∈ (dpStep T)^[i] (List.replicate (T.length * T.length) 0), d ≤ T.length * T.length := by
  induction i with
  | zero =>
    refine ⟨List.length_replicate, fun d hd => ?_⟩
    rw [List.mem_replicate.mp hd |>.2]
    exact Nat.zero_le _
  | succ i _ =>
    rw [Function.iterate_succ_apply']
    exact ⟨dpStep_length T _, fun d hd => dpStep_mem_le T _ hd⟩

private theorem dpTable_diag_zero (T : List (List (Option ℕ))) {p : ℕ} (hp : p < T.length) :
    (dpTable T).getD (p * T.length + p) 0 = 0 := by
  have hpos : 0 < T.length * T.length := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le p) hp)
    (Nat.lt_of_le_of_lt (Nat.zero_le p) hp)
  have h1 : T.length * T.length = (T.length * T.length - 1) + 1 := by omega
  have hit : dpTable T = dpStep T ((dpStep T)^[T.length * T.length - 1]
      (List.replicate (T.length * T.length) 0)) := by
    calc dpTable T = (dpStep T)^[T.length * T.length] _ := rfl
      _ = (dpStep T)^[(T.length * T.length - 1) + 1] _ :=
        congrArg (fun k => (dpStep T)^[k] _) h1
      _ = _ := Function.iterate_succ_apply' (dpStep T) _ _
  rw [hit, dpStep_getD T _ hp hp]; simp [pairRelax]

private theorem computableInPolyTime_listMax :
    ComputableInPolyTime listMax (encList encUnary) encUnary := by
  refine (foldl_spec (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (list := id) (init := fun _ => 0) (step := max) id' (const 0) unary_max
    (invariant := fun l _ acc => acc ≤ (encList encUnary l).length)
    (hbase := fun _ => Nat.zero_le _)
    (hpreserve := fun l consumed acc x hpref hacc => ?_)
    (size := fun l => (encList encUnary l).length) .self
    (hbound := fun l _ acc _ hacc => by simpa [encUnary_apply] using hacc)).1
  have hxmem : x ∈ l := List.IsPrefix.mem (List.mem_append_right _ (List.mem_cons_self ..)) hpref
  have hxle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
    l x hxmem
  simp only [encUnary_apply, List.length_replicate] at hxle
  exact max_le hacc hxle

private theorem computableInPolyTime_normalizeTable :
    ComputableInPolyTime normalizeTable encTransitionTable encUnaryTable := by
  unfold normalizeTable
  have hinner : ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × Option ℕ =>
        p.2.elim none fun x =>
          let y := min p.1.length x
          if decide (y < p.1.length) then some y else none)
      (encPair encTransitionTable (encOption encNat)) (encOption encUnary) := by
    refine optionElimWithInput (snd _ _) (const none) ?_
    have hlen : ComputableInPolyTime
        (fun q : (List (List (Option ℕ)) × Option ℕ) × ℕ => q.1.1.length)
        (encPair (encPair encTransitionTable (encOption encNat)) encNat) encUnary := by
      fun_prop
    have hy : ComputableInPolyTime
        (fun q : (List (List (Option ℕ)) × Option ℕ) × ℕ => min q.1.1.length q.2)
        (encPair (encPair encTransitionTable (encOption encNat)) encNat) encUnary :=
      binary_min_unary' hlen (snd _ _)
    exact ite' (unary_lt' hy hlen) ((optionSome encUnary).comp hy) (const none)
  have hrow : ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × List (Option ℕ) =>
        p.2.map fun o =>
          o.elim none fun x =>
            let y := min p.1.length x
            if decide (y < p.1.length) then some y else none)
      (encPair encTransitionTable (encList (encOption encNat))) (encList (encOption encUnary)) :=
    mapWith hinner (fst _ _) (snd _ _)
  exact mapWith hrow id' id'

private theorem computableInPolyTime_edgeStep :
    ComputableInPolyTime
      (fun q : (List (List (Option ℕ)) × List ℕ) × (Option ℕ × Option ℕ) =>
        edgeStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnaryTable (encList encUnary))
        (encPair (encOption encUnary) (encOption encUnary)))
      encUnary := by
  unfold edgeStep
  let enc0 := encPair (encPair encUnaryTable (encList encUnary))
    (encPair (encOption encUnary) (encOption encUnary))
  let enc1 := encPair enc0 encUnary
  refine optionElimWithInput ((snd _ _).fst') (const 0) ?_
  refine optionElimWithInput (((fst _ _).snd').snd') (const 0) ?_
  have hT := (((fst enc1 encUnary).fst').fst').fst'
  have hdp := (((fst enc1 encUnary).fst').fst').snd'
  have hp' := (fst enc1 encUnary).snd'
  have hq' := snd enc1 encUnary
  have hTlen := (length_list (encList (encOption encUnary))).comp hT
  have hcap := unary_mul' hTlen hTlen
  have hidx := unary_add' (unary_mul' hp' hTlen) hq'
  have hval := unary_add' (listGetDWithInput hdp hidx 0) (const 1)
  exact ite' (unary_beq hp' hq') (const 0) (unary_min.comp (hcap.prod hval))

private theorem computableInPolyTime_pairRelax :
    ComputableInPolyTime
      (fun q : ((List (List (Option ℕ)) × List ℕ) × ℕ) × ℕ =>
        pairRelax q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnaryTable (encList encUnary)) encUnary) encUnary)
      encUnary := by
  unfold pairRelax
  have hlist : ComputableInPolyTime
      (fun q : ((List (List (Option ℕ)) × List ℕ) × ℕ) × ℕ =>
        ((q.1.1.1.getD q.1.2 []).zip (q.1.1.1.getD q.2 [])).map
          (edgeStep q.1.1.1 q.1.1.2))
      (encPair (encPair (encPair encUnaryTable (encList encUnary)) encUnary) encUnary)
      (encList encUnary) := by
    refine mapWith computableInPolyTime_edgeStep ((fst _ _).fst') ?_
    fun_prop
  have hmax : ComputableInPolyTime
      (fun q : ((List (List (Option ℕ)) × List ℕ) × ℕ) × ℕ =>
        listMax (((q.1.1.1.getD q.1.2 []).zip (q.1.1.1.getD q.2 [])).map
          (edgeStep q.1.1.1 q.1.1.2)))
      (encPair (encPair (encPair encUnaryTable (encList encUnary)) encUnary) encUnary)
      encUnary :=
    computableInPolyTime_listMax.comp hlist
  exact ite' (by fun_prop) (const 0) hmax

private theorem computableInPolyTime_dpStep :
    ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × List ℕ => dpStep p.1 p.2)
      (encPair encUnaryTable (encList encUnary)) (encList encUnary) := by
  unfold dpStep
  have hrow : ComputableInPolyTime
      (fun q : (List (List (Option ℕ)) × List ℕ) × ℕ =>
        (List.range q.1.1.length).map fun q' => pairRelax q.1.1 q.1.2 q.2 q')
      (encPair (encPair encUnaryTable (encList encUnary)) encUnary) (encList encUnary) :=
    mapWith computableInPolyTime_pairRelax id' (by fun_prop)
  have hmat : ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × List ℕ =>
        (List.range p.1.length).map fun p' =>
          (List.range p.1.length).map fun q' => pairRelax p.1 p.2 p' q')
      (encPair encUnaryTable (encList encUnary)) (encList (encList encUnary)) :=
    mapWith hrow id' (by fun_prop)
  exact (flatten encUnary).comp hmat

private theorem computableInPolyTime_dpTable :
    ComputableInPolyTime dpTable encUnaryTable (encList encUnary) := by
  unfold dpTable
  refine iterateWith (encPar := encUnaryTable) (encState := encList encUnary)
    (par := id) (count := fun T => T.length * T.length)
    (init := fun T => List.replicate (T.length * T.length) 0)
    (step := dpStep) id' (by fun_prop) (by fun_prop) computableInPolyTime_dpStep
    (bound := fun T =>
      ((encUnaryTable T).length * (encUnaryTable T).length) *
        (2 * ((encUnaryTable T).length * (encUnaryTable T).length) + 1))
    (((PolyBounded.self.mul .self).mul
      (((PolyBounded.const 2).mul (PolyBounded.self.mul .self)).add (.const 1))))
    (fun T i _ => ?_)
  obtain ⟨hlen, hbd⟩ := dpIter_length_and_bound T i
  have henc := length_encList_le encUnary
    ((dpStep T)^[i] (List.replicate (T.length * T.length) 0))
    (b := T.length * T.length) (fun d hd => by
      simpa only [encUnary_apply, List.length_replicate] using hbd d hd)
  rw [hlen] at henc
  have hTlen : T.length ≤ (encUnaryTable T).length :=
    length_le_length_encList (encList (encOption encUnary)) T
  have hsq : T.length * T.length ≤ (encUnaryTable T).length * (encUnaryTable T).length :=
    Nat.mul_le_mul hTlen hTlen
  exact henc.trans (Nat.mul_le_mul hsq (by omega))

private theorem computableInPolyTime_orderFromNormalized_unary :
    ComputableInPolyTime orderFromNormalized encUnaryTable (encOption encUnary) := by
  unfold orderFromNormalized
  have hdp := computableInPolyTime_dpTable
  have hany : ComputableInPolyTime
      (fun T => (dpTable T).any fun d => decide (T.length * T.length ≤ d))
      encUnaryTable encBool :=
    anyWithInput hdp (by fun_prop)
  have hmax : ComputableInPolyTime
      (fun T => listMax (dpTable T) + 2) encUnaryTable encUnary :=
    unary_add' (computableInPolyTime_listMax.comp hdp) (const 2)
  exact ite' (by fun_prop) (const (some 1))
    (ite' hany (const none) ((optionSome encUnary).comp hmax))

/-- `orderOfTable` is computable in polynomial time (with output encoded in unary). -/
private theorem computableInPolyTime_orderOfTable_unary :
    ComputableInPolyTime orderOfTable encTransitionTable (encOption encUnary) :=
  computableInPolyTime_orderFromNormalized_unary.comp computableInPolyTime_normalizeTable

/-- `orderOfTable` is computable in polynomial time (with output encoded in binary `encNat`). -/
theorem computableInPolyTime_orderOfTable :
    ComputableInPolyTime orderOfTable encTransitionTable (encOption encNat) := by
  have hconv : ComputableInPolyTime (fun o : Option ℕ => o) (encOption encUnary)
      (encOption encNat) := by
    have h := optionMapWithInput (value := id) (f := fun (_ : Option ℕ) (n : ℕ) => n)
      (id' (encIn := encOption encUnary)) (unary_to_binary.comp (snd (encOption encUnary) encUnary))
    convert h using 1
    funext o
    cases o <;> rfl
  exact hconv.comp computableInPolyTime_orderOfTable_unary

/-! ## Semantic Correctness of `orderOfTable` -/

private theorem representsDFA_normalizeTable {m n : ℕ} {table : List (List (Option ℕ))}
    {A : PartialDFA (Fin m) (Fin n)} (hrep : RepresentsDFA table A) :
    RepresentsDFA (normalizeTable table) A := by
  rcases hrep with ⟨hlen, hrows⟩
  refine ⟨by simp [normalizeTable, hlen], fun q => ?_⟩
  have hq : q.val < table.length := by rw [hlen]; exact q.isLt
  have hrow_eq : (normalizeTable table).getD q.val [] =
      (table.getD q.val []).map fun o =>
        o.elim none fun x =>
          let y := min table.length x
          if decide (y < table.length) then some y else none := by
    rw [List.getD_eq_getElem _ _ (by simp [normalizeTable, hq]),
      List.getD_eq_getElem _ _ hq]
    simp [normalizeTable]
  rw [hrow_eq]
  refine ⟨by rw [List.length_map]; exact (hrows q).1, fun a => ?_⟩
  have ha : a.val < (table.getD q.val []).length := by rw [(hrows q).1]; exact a.isLt
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ha), List.getElem_map,
    ← List.getD_eq_getElem _ _ ha, (hrows q).2 a]
  cases hstep : A.step q a with
  | none => rfl
  | some q' =>
    have hlt : q'.val < table.length := by rw [hlen]; exact q'.isLt
    simp [Nat.min_eq_right (Nat.le_of_lt hlt), hlt]

/-- Prepend a single step `(p, q) --a--> (p', q')` to a `TwoTuplePath` starting at `(p', q')`. -/
private def consTwoTuplePath {α : Type*} {Q : Type*} {A : PartialDFA α Q}
    {p q : Q} (hsr : A.StrictlyReaches p q) (a : α) (Ψ : PartialDFA.TwoTuplePath A)
    (hp : A.step p a = some Ψ.start.fst) (hq : A.step q a = some Ψ.start.snd) :
    PartialDFA.TwoTuplePath A where
  start := ⟨p, q, hsr⟩
  word := a :: Ψ.word
  valid i hi := by
    cases i with
    | zero => exact ⟨p, q, PartialDFA.evalFrom_nil _ _, PartialDFA.evalFrom_nil _ _, hsr⟩
    | succ i =>
      have hi' : i ≤ Ψ.word.length := by simp at hi; omega
      obtain ⟨u, v, hu, hv, huv⟩ := Ψ.valid i hi'
      refine ⟨u, v, ?_, ?_, huv⟩
      · simp only [List.take_succ_cons, PartialDFA.evalFrom_cons, hp, Option.bind_some, hu]
      · simp only [List.take_succ_cons, PartialDFA.evalFrom_cons, hq, Option.bind_some, hv]

/-- Exact soundness and completeness of `t` Bellman-Ford rounds on a strongly connected DFA. -/
private theorem dpIter_spec {m n : ℕ} {T : List (List (Option ℕ))}
    {A : PartialDFA (Fin m) (Fin n)} (hrep : RepresentsDFA T A)
    (hsc : A.IsStronglyConnected) :
    ∀ t : ℕ,
      (∀ (p q : Fin n), p ≠ q →
        ∃ Φ : PartialDFA.TwoTuplePath A,
          Φ.start.fst = p ∧ Φ.start.snd = q ∧
          Φ.length = ((dpStep T)^[t] (List.replicate (T.length * T.length) 0)).getD
            (p.val * T.length + q.val) 0) ∧
      (∀ Φ : PartialDFA.TwoTuplePath A, Φ.length ≤ t →
        min (T.length * T.length) Φ.length ≤
          ((dpStep T)^[t] (List.replicate (T.length * T.length) 0)).getD
            (Φ.start.fst.val * T.length + Φ.start.snd.val) 0) := by
  have hTlen : T.length = n := hrep.1
  have hsr_of_ne : ∀ p q : Fin n, p ≠ q → A.StrictlyReaches p q := fun p q hne =>
    (A.strictlyReaches_iff).mpr ⟨(A.isStronglyConnected_iff).mp hsc p q, hne⟩
  intro t
  induction t with
  | zero =>
    constructor
    · intro p q hne
      have hget0 :
          (List.replicate (T.length * T.length) 0).getD (p.val * T.length + q.val) 0 = 0 := by
        have hlt : p.val * T.length + q.val < T.length * T.length := by
          have hp : p.val < T.length := by rw [hTlen]; exact p.isLt
          have hq : q.val < T.length := by rw [hTlen]; exact q.isLt
          have h1 : (p.val + 1) * T.length ≤ T.length * T.length :=
            Nat.mul_le_mul_right _ hp
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact hlt),
          List.getElem_replicate]
      refine ⟨PartialDFA.TwoTuplePath.nil ⟨p, q, hsr_of_ne p q hne⟩,
        by simp [PartialDFA.TwoTuplePath.nil_start],
        by simp [PartialDFA.TwoTuplePath.nil_start], ?_⟩
      rw [Function.iterate_zero_apply, hget0, PartialDFA.TwoTuplePath.nil_length]
    · intro Φ hle
      have h0 : Φ.length = 0 := Nat.eq_zero_of_le_zero hle
      simp [h0]
  | succ t ih =>
    rcases ih with ⟨ih_sound, ih_comp⟩
    set dp := (dpStep T)^[t] (List.replicate (T.length * T.length) 0)
    have hstep_eq : (dpStep T)^[t + 1] (List.replicate (T.length * T.length) 0) = dpStep T dp :=
      Function.iterate_succ_apply' (dpStep T) t _
    rw [hstep_eq]
    constructor
    · intro p q hne
      have hp : p.val < T.length := by rw [hTlen]; exact p.isLt
      have hq : q.val < T.length := by rw [hTlen]; exact q.isLt
      rw [dpStep_getD T dp hp hq]
      have hne_val : (p.val == q.val) = false :=
        beq_eq_false_iff_ne.mpr (Fin.val_injective.ne hne)
      unfold pairRelax
      simp only [hne_val, Bool.false_eq_true, ↓reduceIte]
      set vals := ((T.getD p.val []).zip (T.getD q.val [])).map (edgeStep T dp)
      by_cases hval0 : listMax vals = 0
      · rw [hval0]
        exact ⟨PartialDFA.TwoTuplePath.nil ⟨p, q, hsr_of_ne p q hne⟩,
          by simp [PartialDFA.TwoTuplePath.nil_start],
          by simp [PartialDFA.TwoTuplePath.nil_start],
          by simp [PartialDFA.TwoTuplePath.nil_length]⟩
      · have hvals_ne : vals ≠ [] := by
          intro hempty
          apply hval0
          simp [listMax, hempty]
        obtain ⟨d, hd_mem, hd_eq⟩ := exists_mem_eq_listMax hvals_ne
        rw [← hd_eq]
        rcases List.mem_map.mp hd_mem with ⟨e, he_zip, rfl⟩
        obtain ⟨i, hi, he_get⟩ := List.mem_iff_getElem.mp he_zip
        have hrowp := (hrep.2 p).1
        have hrowq := (hrep.2 q).1
        have him : i < m := by
          simp only [List.length_zip, hrowp, hrowq, min_self] at hi
          exact hi
        let a : Fin m := ⟨i, him⟩
        have he1 : e.1 = (A.step p a).map Fin.val := by
          rw [← he_get, List.getElem_zip, ← List.getD_eq_getElem _ _ (by rw [hrowp]; exact him)]
          exact (hrep.2 p).2 a
        have he2 : e.2 = (A.step q a).map Fin.val := by
          rw [← he_get, List.getElem_zip]
          change (T.getD q.val [])[i]'(by rw [hrowq]; exact him) = _
          rw [← List.getD_eq_getElem _ _ (by rw [hrowq]; exact him)]
          exact (hrep.2 q).2 a
        have hpos : edgeStep T dp e ≠ 0 := by rw [hd_eq]; exact hval0
        cases hsp : A.step p a with
        | none =>
          exfalso; apply hpos
          simp [edgeStep, he1, hsp]
        | some p' =>
          cases hsq : A.step q a with
          | none =>
            exfalso; apply hpos
            simp [edgeStep, he1, he2, hsp, hsq]
          | some q' =>
            have hne' : p' ≠ q' := by
              intro heq; subst heq; apply hpos
              simp [edgeStep, he1, he2, hsp, hsq]
            have hne_val' : p'.val ≠ q'.val := Fin.val_injective.ne hne'
            have hedge_eq : edgeStep T dp e =
                min (T.length * T.length) (dp.getD (p'.val * T.length + q'.val) 0 + 1) := by
              simp [edgeStep, he1, he2, hsp, hsq, hne_val']
            obtain ⟨Ψ, hΨfst, hΨsnd, hΨlen⟩ := ih_sound p' q' hne'
            have hsp' : A.step p a = some Ψ.start.fst := by rw [hΨfst, hsp]
            have hsq' : A.step q a = some Ψ.start.snd := by rw [hΨsnd, hsq]
            let Φ' := consTwoTuplePath (hsr_of_ne p q hne) a Ψ hsp' hsq'
            have hΦ'_len : Φ'.length = Ψ.length + 1 := by
              rw [Φ'.length_eq, Ψ.length_eq]; rfl
            have hle : edgeStep T dp e ≤ Φ'.length := by
              rw [hedge_eq, hΦ'_len, hΨlen]; exact Nat.min_le_right _ _
            refine ⟨Φ'.take (edgeStep T dp e) hle,
              by simp [PartialDFA.TwoTuplePath.take_start, Φ', consTwoTuplePath],
              by simp [PartialDFA.TwoTuplePath.take_start, Φ', consTwoTuplePath], by simp⟩
    · intro Φ hle
      have hp : Φ.start.fst.val < T.length := by rw [hTlen]; exact Φ.start.fst.isLt
      have hq : Φ.start.snd.val < T.length := by rw [hTlen]; exact Φ.start.snd.isLt
      rw [dpStep_getD T dp hp hq]
      have hne : Φ.start.fst ≠ Φ.start.snd := ((A.strictlyReaches_iff).mp Φ.start.reaches).2
      have hne_val : (Φ.start.fst.val == Φ.start.snd.val) = false :=
        beq_eq_false_iff_ne.mpr (Fin.val_injective.ne hne)
      unfold pairRelax
      simp only [hne_val, Bool.false_eq_true, ↓reduceIte]
      cases hlen0 : Φ.length with
      | zero => simp
      | succ L =>
        have hpos : 0 < Φ.word.length := by rw [← Φ.length_eq]; omega
        let a : Fin m := Φ.word[0]'hpos
        have h1le : 1 ≤ Φ.length := by omega
        let Ψ := Φ.drop 1 h1le
        have hΨlen : Ψ.length = L := by simp [Ψ, hlen0]
        have htake1 : Φ.word.take 1 = [a] := by
          cases hw : Φ.word with
          | nil => simp [hw] at hpos
          | cons b bs =>
            have hab : a = b := by simp [a, hw]
            simp [hab]
        have hsp : A.step Φ.start.fst a = some Ψ.start.fst := by
          have h1 := Φ.nodeAt_fst_eq 1 h1le
          rw [htake1, A.evalFrom_singleton] at h1
          simpa [Ψ, PartialDFA.TwoTuplePath.drop_start] using h1
        have hsq : A.step Φ.start.snd a = some Ψ.start.snd := by
          have h1 := Φ.nodeAt_snd_eq 1 h1le
          rw [htake1, A.evalFrom_singleton] at h1
          simpa [Ψ, PartialDFA.TwoTuplePath.drop_start] using h1
        have hne' : Ψ.start.fst ≠ Ψ.start.snd := ((A.strictlyReaches_iff).mp Ψ.start.reaches).2
        have hne_val' : Ψ.start.fst.val ≠ Ψ.start.snd.val := Fin.val_injective.ne hne'
        have hih := ih_comp Ψ (by omega)
        rw [hΨlen] at hih
        have hrowp := (hrep.2 Φ.start.fst).1
        have hrowq := (hrep.2 Φ.start.snd).1
        have hzip_mem :
            ((A.step Φ.start.fst a).map Fin.val, (A.step Φ.start.snd a).map Fin.val) ∈
              (T.getD Φ.start.fst.val []).zip (T.getD Φ.start.snd.val []) := by
          refine List.mem_iff_getElem.mpr
            ⟨a.val, by rw [List.length_zip, hrowp, hrowq, min_self]; exact a.isLt, ?_⟩
          rw [List.getElem_zip, ← List.getD_eq_getElem _ _ (by rw [hrowp]; exact a.isLt),
            ← List.getD_eq_getElem _ _ (by rw [hrowq]; exact a.isLt),
            (hrep.2 Φ.start.fst).2 a, (hrep.2 Φ.start.snd).2 a]
        have hval_mem :
            min (T.length * T.length)
              (dp.getD (Ψ.start.fst.val * T.length + Ψ.start.snd.val) 0 + 1) ∈
              ((T.getD Φ.start.fst.val []).zip (T.getD Φ.start.snd.val [])).map
                (edgeStep T dp) := by
          refine List.mem_map.mpr ⟨_, hzip_mem, ?_⟩
          simp [edgeStep, hsp, hsq, hne_val']
        have hle_max := le_listMax_of_mem hval_mem
        omega

/-- Every partial DFA with at most 1 state is precisely 1-testable. -/
private theorem isPreciselyOneTestable_of_subsingleton {α : Type*} {Q : Type*}
    [Subsingleton Q] (A : PartialDFA α Q) :
    PartialDFA.IsPreciselyKTestable 1 A := by
  have hk1 : PartialDFA.IsKTestableAutomaton 1 A := by
    rw [PartialDFA.isKTestableAutomaton_iff, isKTestableLanguage_iff]
    refine ⟨le_rfl, fun u v hloc => ?_⟩
    have heval_iff : ∀ w : List α,
        A.evalFrom A.start w = some A.start ↔ ∀ a ∈ w, A.step A.start a = some A.start := by
      intro w
      induction w with
      | nil => simp
      | cons a t ih =>
        rw [PartialDFA.evalFrom_cons]
        cases h : A.step A.start a with
        | none =>
          simp only [Option.bind_none, reduceCtorEq, false_iff, not_forall]
          exact ⟨a, List.mem_cons_self .., by simp [h]⟩
        | some q' =>
          have hq' : q' = A.start := Subsingleton.elim q' A.start
          subst hq'
          simp only [Option.bind_some, ih, List.mem_cons, forall_eq_or_imp, h, true_and]
    have hmem_iff : ∀ w : List α,
        w ∈ A.accepts ↔ A.start ∈ A.accept ∧ ∀ a ∈ w, A.step A.start a = some A.start := by
      intro w
      rw [A.mem_accepts_iff, A.eval_eq_evalFrom]
      constructor
      · rintro ⟨q, hq, hev⟩
        have hqs : q = A.start := Subsingleton.elim q A.start
        subst hqs
        exact ⟨hq, (heval_iff w).mp hev⟩
      · rintro ⟨hs, hall⟩
        exact ⟨A.start, hs, (heval_iff w).mpr hall⟩
    have hmem_letters : ∀ a : α, a ∈ freeWordToList u ↔ a ∈ freeWordToList v := by
      have hfac := (locallyEquiv_iff.mp hloc).2.2
      intro a
      have h1 : ∀ l : List α, a ∈ l ↔ [a] ∈ wordFactors 1 l := by
        intro l
        rw [mem_wordFactors_iff]
        constructor
        · intro ha
          rcases List.append_of_mem ha with ⟨l₁, l₂, rfl⟩
          exact ⟨rfl, l₁, l₂, by simp⟩
        · rintro ⟨_, l₁, l₂, rfl⟩
          simp
      rw [h1, h1, hfac]
    rw [hmem_iff, hmem_iff]
    simp only [hmem_letters]
  rw [PartialDFA.isPreciselyKTestable_iff]
  exact ⟨hk1, fun m hm1 hm2 => by omega⟩

private theorem isPreciselyKTestable_unique {α : Type*} {Q : Type*} {A : PartialDFA α Q}
    {k₁ k₂ : ℕ} (h1 : PartialDFA.IsPreciselyKTestable k₁ A)
    (h2 : PartialDFA.IsPreciselyKTestable k₂ A) : k₁ = k₂ := by
  rw [PartialDFA.isPreciselyKTestable_iff] at h1 h2
  have hk1 : 1 ≤ k₁ := (isKTestableLanguage_iff.mp (PartialDFA.isKTestableAutomaton_iff.mp h1.1)).1
  have hk2 : 1 ≤ k₂ := (isKTestableLanguage_iff.mp (PartialDFA.isKTestableAutomaton_iff.mp h2.1)).1
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h1.1 (h2.2 k₁ hk1 hlt)
  · rfl
  · exact absurd h2.1 (h1.2 k₂ hk2 hgt)

/-- **Exact specification of `orderOfTable`**: for any strongly connected reduced partial DFA
`A : PartialDFA (Fin m) (Fin n)` represented by `table`, `orderOfTable table` returns `some k` iff
`A` is precisely `k`-testable, and returns `none` iff `A` is not locally testable. -/
theorem orderOfTable_spec {m n : ℕ} {table : List (List (Option ℕ))}
    {A : PartialDFA (Fin m) (Fin n)} (hrep : RepresentsDFA table A)
    (hsc : A.IsStronglyConnected) (hred : A.IsReduced) :
    (∀ k : ℕ, orderOfTable table = some k ↔ PartialDFA.IsPreciselyKTestable k A) ∧
    (orderOfTable table = none ↔ ¬ A.IsLocallyTestableAutomaton) := by
  have hnorm := representsDFA_normalizeTable hrep
  set T := normalizeTable table; have hTlen : T.length = n := hnorm.1
  have hsr_of_ne : ∀ p q : Fin n, p ≠ q → A.StrictlyReaches p q := fun p q hne =>
    (A.strictlyReaches_iff).mpr ⟨(A.isStronglyConnected_iff).mp hsc p q, hne⟩
  by_cases hn1 : n ≤ 1
  · have : Subsingleton (Fin n) := ⟨fun a b => by ext; omega⟩
    have hprec1 : PartialDFA.IsPreciselyKTestable 1 A := isPreciselyOneTestable_of_subsingleton A
    have hlt : A.IsLocallyTestableAutomaton :=
      A.isLocallyTestableAutomaton_iff.mpr ⟨1, (PartialDFA.isPreciselyKTestable_iff.mp hprec1).1⟩
    have hord : orderOfTable table = some 1 := by
      simp [orderOfTable, orderFromNormalized, T, hTlen, hn1]
    refine ⟨fun k => ?_, by rw [hord]; exact ⟨by simp, fun h => absurd hlt h⟩⟩
    rw [hord]
    exact ⟨fun h => by cases Option.some.inj h; exact hprec1,
      fun hpk => by rw [isPreciselyKTestable_unique hpk hprec1]⟩
  · have hn2 : 2 ≤ n := by omega
    have hnot1 : decide (T.length ≤ 1) = false := by simp [hTlen]; omega
    obtain ⟨hsound, hcomp⟩ := dpIter_spec hnorm hsc (T.length * T.length)
    set dp := dpTable T
    have hdp_len : dp.length = n * n := by
      have := (dpIter_length_and_bound T (T.length * T.length)).1
      simpa [dp, dpTable, hTlen] using this
    have hdiag_zero : ∀ p : Fin n, dp.getD (p.val * T.length + p.val) 0 = 0 := fun p =>
      dpTable_diag_zero T (by rw [hTlen]; exact p.isLt)
    -- Show `dp.any (fun d => decide (n * n ≤ d)) = true ↔ ¬ A.IsLocallyTestableAutomaton`.
    have hcycle_iff :
        dp.any (fun d => decide (T.length * T.length ≤ d)) = true ↔
          ¬ A.IsLocallyTestableAutomaton := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨d, hd_mem, hge⟩
        simp only [decide_eq_true_eq] at hge
        intro hlt
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd_mem
        have hidx_nn : idx < n * n := by rw [← hdp_len]; exact hidx
        let p : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by omega)⟩
        let q : Fin n := ⟨idx % n, Nat.mod_lt _ (by omega)⟩
        have hidx_eq : p.val * T.length + q.val = idx := by
          rw [hTlen]; change idx / n * n + idx % n = idx
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
        have hget : dp.getD (p.val * T.length + q.val) 0 = dp[idx]'hidx := by
          rw [hidx_eq, List.getD_eq_getElem _ _ hidx]
        have hpq : p ≠ q := by
          intro heq
          have h0 := hdiag_zero p
          rw [← heq] at hget
          rw [hget] at h0
          rw [hTlen] at hge
          have : 0 < n * n := by nlinarith
          omega
        obtain ⟨Φ, _, _, hΦlen⟩ := hsound p q hpq
        have hltS := (isLocallyTestableAutomaton_iff_semigroup hred).mp hlt
        have hacyc := (isLocallyTestable_iff_twoTuple_acyclic_of_stronglyConnected hsc).mp hltS
        have hsimp : Φ.IsSimplePath :=
          PartialDFA.TwoTuplePath.IsStronglySimplePath.isSimple
            ((PartialDFA.TwoTuplePath.isStronglySimplePath_iff).mpr (fun i hi => hacyc _))
        have hbound := lemma_5_1 hltS Φ hsimp
        have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
        rw [hcard] at hbound
        change Φ.length = dp.getD (p.val * T.length + q.val) 0 at hΦlen
        rw [hget] at hΦlen
        rw [hTlen] at hge
        have hsq : (n ^ 2 - n) / 2 < n * n := by
          have : n ^ 2 = n * n := Nat.pow_two n
          have : n * n - n ≤ n * n := Nat.sub_le _ _
          omega
        omega
      · intro hnotlt
        have hex : ∃ v : PartialDFA.TwoTupleNode A, A.InTwoTupleSCC v := by
          by_contra hall
          push Not at hall
          exact hnotlt
            ((isLocallyTestableAutomaton_iff_semigroup hred).mpr
              ((isLocallyTestable_iff_twoTuple_acyclic_of_stronglyConnected hsc).mpr hall))
        obtain ⟨v, hv⟩ := hex
        obtain ⟨s, hs1, hs2⟩ := (A.inTwoTupleSCC_iff).mp hv
        have hs1' : s.toFun v.fst = some v.fst := (A.hasRightUnit_iff).mp hs1
        have hs2' : s.toFun v.snd = some v.snd := (A.hasRightUnit_iff).mp hs2
        let w := semigpWord s
        have hw_pos : 1 ≤ w.length := List.length_pos_of_ne_nil (semigpWord_ne_nil s)
        have hrep_eval : ∀ (k : ℕ) (x : Fin n),
            s.toFun x = some x → A.evalFrom x (List.replicate k w).flatten = some x := by
          intro k x hx
          induction k with
          | zero => simp
          | succ k ih =>
            rw [List.replicate_succ, List.flatten_cons, A.evalFrom_append,
              evalFrom_semigpWord, hx, Option.bind_some, ih]
        let W := (List.replicate (n * n) w).flatten
        have hW_len : n * n ≤ W.length := by
          have hlen_rep : ∀ k : ℕ, (List.replicate k w).flatten.length = k * w.length := by
            intro k
            induction k with
            | zero => simp
            | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
          rw [hlen_rep (n * n)]
          exact Nat.le_mul_of_pos_right _ hw_pos
        have hW_fst : A.evalFrom v.fst W = some v.fst := hrep_eval (n * n) v.fst hs1'
        have hW_snd : A.evalFrom v.snd W = some v.snd := hrep_eval (n * n) v.snd hs2'
        have hvalid : ∀ i ≤ W.length, ∃ a b : Fin n,
            A.evalFrom v.fst (W.take i) = some a ∧
            A.evalFrom v.snd (W.take i) = some b ∧
            A.StrictlyReaches a b := by
          intro i _
          obtain ⟨a, ha, ha_drop⟩ := evalFrom_prefix_isSome hW_fst i
          obtain ⟨b, hb, hb_drop⟩ := evalFrom_prefix_isSome hW_snd i
          refine ⟨a, b, ha, hb, hsr_of_ne a b fun hab => ?_⟩
          subst hab
          rw [ha_drop] at hb_drop
          exact ((A.strictlyReaches_iff).mp v.reaches).2 (Option.some.inj hb_drop)
        let Φfull : PartialDFA.TwoTuplePath A := ⟨v, W, hvalid⟩
        have hle_full : T.length * T.length ≤ Φfull.length := by
          rw [Φfull.length_eq, hTlen]; exact hW_len
        let Φ := Φfull.take (T.length * T.length) hle_full
        have hΦlen : Φ.length = T.length * T.length := by simp [Φ]
        have hge := hcomp Φ (by rw [hΦlen])
        rw [hΦlen, min_self] at hge
        change T.length * T.length ≤ dp.getD (Φ.start.fst.val * T.length + Φ.start.snd.val) 0 at hge
        have hidx_lt : Φ.start.fst.val * T.length + Φ.start.snd.val < dp.length := by
          rw [hdp_len, hTlen]; have := Φ.start.snd.isLt
          have h1 : (Φ.start.fst.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n Φ.start.fst.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        refine ⟨dp.getD (Φ.start.fst.val * T.length + Φ.start.snd.val) 0, ?_, decide_eq_true hge⟩
        rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
    -- Deduce both conjuncts from `hcycle_iff` and `theorem_3_11`.
    have hnone_iff : orderOfTable table = none ↔ ¬ A.IsLocallyTestableAutomaton := by
      unfold orderOfTable orderFromNormalized
      change (if decide (T.length ≤ 1) then some 1
        else if dp.any (fun d => decide (T.length * T.length ≤ d)) then none
        else some (listMax dp + 2)) = none ↔ ¬ A.IsLocallyTestableAutomaton
      rw [hnot1]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcy : dp.any (fun d => decide (T.length * T.length ≤ d)) = true
      · simp [hcy, hcycle_iff.mp hcy]
      · simp only [hcy, ↓reduceIte, reduceCtorEq, false_iff]
        intro hnot; exact hcy (hcycle_iff.mpr hnot)
    refine ⟨fun k => ?_, hnone_iff⟩
    by_cases hlt : A.IsLocallyTestableAutomaton
    · have hnotcy : dp.any (fun d => decide (T.length * T.length ≤ d)) = false := by
        cases h : dp.any (fun d => decide (T.length * T.length ≤ d)) with
        | false => rfl
        | true => exact absurd hlt (hcycle_iff.mp h)
      have hord_eq : orderOfTable table = some (listMax dp + 2) := by
        unfold orderOfTable orderFromNormalized
        change (if decide (T.length ≤ 1) then some 1
          else if dp.any (fun d => decide (T.length * T.length ≤ d)) then none
          else some (listMax dp + 2)) = some (listMax dp + 2)
        rw [hnot1, hnotcy]; rfl
      have hltS := (isLocallyTestableAutomaton_iff_semigroup hred).mp hlt
      have hacyc := (isLocallyTestable_iff_twoTuple_acyclic_of_stronglyConnected hsc).mp hltS
      -- Prove `IsPreciselyKTestable (listMax dp + 2) A` via `theorem_3_11`.
      have hmax_bound : ∀ Φ : PartialDFA.TwoTuplePath A, Φ.length ≤ listMax dp := by
        intro Φ
        have hsimp : Φ.IsSimplePath :=
          PartialDFA.TwoTuplePath.IsStronglySimplePath.isSimple
            ((PartialDFA.TwoTuplePath.isStronglySimplePath_iff).mpr (fun i hi => hacyc _))
        have h51 := lemma_5_1 hltS Φ hsimp
        rw [Fintype.card_fin] at h51
        have hlt_nn : Φ.length < T.length * T.length := by
          rw [hTlen]; have : n ^ 2 = n * n := Nat.pow_two n
          have : n * n - n ≤ n * n := Nat.sub_le _ _; omega
        have hle1 := hcomp Φ (Nat.le_of_lt hlt_nn)
        rw [Nat.min_eq_right (Nat.le_of_lt hlt_nn)] at hle1
        have hidx_lt : Φ.start.fst.val * T.length + Φ.start.snd.val < dp.length := by
          rw [hdp_len, hTlen]; have := Φ.start.snd.isLt
          have h1 : (Φ.start.fst.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n Φ.start.fst.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hmem : dp.getD (Φ.start.fst.val * T.length + Φ.start.snd.val) 0 ∈ dp := by
          rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
        exact le_trans hle1 (le_listMax_of_mem hmem)
      have hmax_ex : ∃ Φ : PartialDFA.TwoTuplePath A,
          Φ.IsSimplePath ∧ Φ.length = listMax dp := by
        by_cases h0 : listMax dp = 0
        · let p0 : Fin n := ⟨0, by omega⟩
          let p1 : Fin n := ⟨1, by omega⟩
          have hne01 : p0 ≠ p1 := by intro h; simp [p0, p1] at h
          let Φ0 := PartialDFA.TwoTuplePath.nil ⟨p0, p1, hsr_of_ne p0 p1 hne01⟩
          refine ⟨Φ0, PartialDFA.TwoTuplePath.IsStronglySimplePath.isSimple
              ((PartialDFA.TwoTuplePath.isStronglySimplePath_iff).mpr (fun i hi => hacyc _)),
            ?_⟩
          simpa [Φ0] using h0.symm
        · have hdp_ne : dp ≠ [] := by
            intro hempty; rw [hempty] at hdp_len; simp at hdp_len; nlinarith
          obtain ⟨d, hd_mem, hd_eq⟩ := exists_mem_eq_listMax hdp_ne
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd_mem
          have hidx_nn : idx < n * n := by rw [← hdp_len]; exact hidx
          let p : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by omega)⟩
          let q : Fin n := ⟨idx % n, Nat.mod_lt _ (by omega)⟩
          have hidx_eq : p.val * T.length + q.val = idx := by
            rw [hTlen]; change idx / n * n + idx % n = idx
            rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
          have hget : dp.getD (p.val * T.length + q.val) 0 = dp[idx]'hidx := by
            rw [hidx_eq, List.getD_eq_getElem _ _ hidx]
          have hpq : p ≠ q := by
            intro heq
            have hz := hdiag_zero p
            rw [← heq] at hget
            rw [hget, hd_eq] at hz
            exact h0 hz
          obtain ⟨Φ, _, _, hΦlen⟩ := hsound p q hpq
          change Φ.length = dp.getD (p.val * T.length + q.val) 0 at hΦlen
          exact ⟨Φ, PartialDFA.TwoTuplePath.IsStronglySimplePath.isSimple
              ((PartialDFA.TwoTuplePath.isStronglySimplePath_iff).mpr (fun i hi => hacyc _)),
            by rw [hΦlen, hget, hd_eq]⟩
      have hprec : PartialDFA.IsPreciselyKTestable (listMax dp + 2) A :=
        theorem_3_11 hred hlt hsc (k := listMax dp + 2) (by omega)
          (by rcases hmax_ex with ⟨Φ, hsimp, hlen⟩; exact ⟨Φ, hsimp, by omega⟩)
          (fun Φ _ => by have := hmax_bound Φ; omega)
      rw [hord_eq]
      constructor
      · intro h; cases Option.some.inj h; exact hprec
      · intro hpk
        have hkeq := isPreciselyKTestable_unique hpk hprec
        rw [hkeq]
    · have hnone : orderOfTable table = none := hnone_iff.mpr hlt
      rw [hnone]
      constructor
      · intro h; cases h
      · intro hpk
        exact absurd
          (A.isLocallyTestableAutomaton_iff.mpr ⟨k, (PartialDFA.isPreciselyKTestable_iff.mp hpk).1⟩)
          hlt

/-! ## Independent Table-Graph Order Semantics -/

/-- One step `(p, q) → (p', q')` in the distinct-pair 2-tuple graph `ΓΓ` induced by a transition
table `table`: `p, q, p', q'` are valid state indices `< table.length` with `p ≠ q`, `p' ≠ q'`,
and there exists an input column `a` mapping `p ↦ some p'` and `q ↦ some q'`. -/
def TableTwoTupleStep (table : List (List (Option ℕ))) (p q p' q' : ℕ) : Prop :=
  p < table.length ∧ q < table.length ∧ p ≠ q ∧
  p' < table.length ∧ q' < table.length ∧ p' ≠ q' ∧
  ∃ a : ℕ,
    (table.getD p []).getD a none = some p' ∧
    (table.getD q []).getD a none = some q'

/-- Existence of a valid path of length `L` starting at distinct state pair `(p, q)` in the
2-tuple graph `ΓΓ` induced by `table`. -/
def HasTableTwoTuplePath (table : List (List (Option ℕ))) : ℕ → ℕ → ℕ → Prop
  | p, q, 0 => p < table.length ∧ q < table.length ∧ p ≠ q
  | p, q, L + 1 =>
    ∃ p' q', TableTwoTupleStep table p q p' q' ∧ HasTableTwoTuplePath table p' q' L

/-- Independent semantic predicate characterizing the exact local-testability order `ord`
determined by the 2-tuple graph `ΓΓ` of a transition table `table`:
* If `table.length ≤ 1`, then `ord = 1`.
* If `2 ≤ table.length`, then `2 ≤ ord` and `ord - 2` is the exact maximum length of a path in
  the distinct-pair graph `ΓΓ` induced by `table`.

On every table representing a strongly connected reduced DFA `A`, `TableOrder table ord` holds
iff `PartialDFA.IsPreciselyKTestable ord A` (`tableOrder_iff_isPreciselyKTestable`). -/
def TableOrder (table : List (List (Option ℕ))) (ord : ℕ) : Prop :=
  if table.length ≤ 1 then ord = 1
  else 2 ≤ ord ∧
    (∃ p q, HasTableTwoTuplePath table p q (ord - 2)) ∧
    (∀ p q L, HasTableTwoTuplePath table p q L → L ≤ ord - 2)

/-- Public unfolding lemma for `TableTwoTupleStep`. -/
theorem tableTwoTupleStep_iff {table : List (List (Option ℕ))} {p q p' q' : ℕ} :
    TableTwoTupleStep table p q p' q' ↔
      p < table.length ∧ q < table.length ∧ p ≠ q ∧ p' < table.length ∧ q' < table.length ∧
      p' ≠ q' ∧ ∃ a : ℕ, (table.getD p []).getD a none = some p' ∧
        (table.getD q []).getD a none = some q' := Iff.rfl

/-- Public unfolding lemma for `HasTableTwoTuplePath` at length `0`. -/
theorem hasTableTwoTuplePath_zero_iff {table : List (List (Option ℕ))} {p q : ℕ} :
    HasTableTwoTuplePath table p q 0 ↔ p < table.length ∧ q < table.length ∧ p ≠ q := Iff.rfl

/-- Public unfolding lemma for `HasTableTwoTuplePath` at successor length `L + 1`. -/
theorem hasTableTwoTuplePath_succ_iff {table : List (List (Option ℕ))} {p q L : ℕ} :
    HasTableTwoTuplePath table p q (L + 1) ↔
      ∃ p' q', TableTwoTupleStep table p q p' q' ∧ HasTableTwoTuplePath table p' q' L := Iff.rfl

/-- Public unfolding lemma for `TableOrder`. -/
theorem tableOrder_iff {table : List (List (Option ℕ))} {ord : ℕ} :
    TableOrder table ord ↔
      if table.length ≤ 1 then ord = 1
      else 2 ≤ ord ∧ (∃ p q, HasTableTwoTuplePath table p q (ord - 2)) ∧
        (∀ p q L, HasTableTwoTuplePath table p q L → L ≤ ord - 2) := Iff.rfl

private theorem hasTableTwoTuplePath_bounds {table : List (List (Option ℕ))} {p q L : ℕ}
    (h : HasTableTwoTuplePath table p q L) :
    p < table.length ∧ q < table.length ∧ p ≠ q := by
  cases L with
  | zero => exact h
  | succ L => rcases h with ⟨_, _, hs, _⟩; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

private theorem hasTableTwoTuplePath_mono {table : List (List (Option ℕ))} {p q L L' : ℕ}
    (h : HasTableTwoTuplePath table p q L) (hle : L' ≤ L) :
    HasTableTwoTuplePath table p q L' := by
  induction L' generalizing p q L with
  | zero => exact hasTableTwoTuplePath_bounds h
  | succ L' ih =>
    cases L with
    | zero => omega
    | succ L => rcases h with ⟨p', q', hs, hr⟩; exact ⟨p', q', hs, ih hr (by omega)⟩

private theorem hasTableTwoTuplePath_iff_exists_seq {table : List (List (Option ℕ))}
    {p q L : ℕ} :
    HasTableTwoTuplePath table p q L ↔
      ∃ f : ℕ → ℕ × ℕ,
        f 0 = (p, q) ∧
        (∀ i ≤ L, (f i).1 < table.length ∧ (f i).2 < table.length ∧ (f i).1 ≠ (f i).2) ∧
        (∀ i < L, TableTwoTupleStep table (f i).1 (f i).2 (f (i + 1)).1 (f (i + 1)).2) := by
  constructor
  · intro h
    induction L generalizing p q with
    | zero => exact ⟨fun _ => (p, q), rfl, fun _ _ => h, fun _ hi => by omega⟩
    | succ L ih =>
      rcases h with ⟨p', q', hs, hr⟩; obtain ⟨f, hf0, hfb, hfs⟩ := ih hr
      refine ⟨fun i => if i = 0 then (p, q) else f (i - 1), rfl, ?_, ?_⟩
      · intro i hi; cases i with
        | zero => exact ⟨hs.1, hs.2.1, hs.2.2.1⟩ | succ i => exact hfb i (by omega)
      · intro i hi; cases i with
        | zero => change TableTwoTupleStep table p q (f 0).1 (f 0).2; rw [hf0]; exact hs
        | succ i => exact hfs i (by omega)
  · rintro ⟨f, hf0, hfb, hfs⟩
    induction L generalizing p q f with
    | zero => have := hfb 0 (le_refl 0); rw [hf0] at this; exact this
    | succ L ih =>
      refine ⟨(f 1).1, (f 1).2, ?_, ih (f := fun i => f (i + 1)) rfl
        (fun i hi => hfb (i + 1) (by omega)) (fun i hi => hfs (i + 1) (by omega))⟩
      have h0 := hfs 0 (Nat.zero_lt_succ L); rw [hf0] at h0; exact h0

private theorem hasTableTwoTuplePath_pump_of_sq {table : List (List (Option ℕ))}
    {p q : ℕ} (h : HasTableTwoTuplePath table p q (table.length * table.length)) (M : ℕ) :
    ∃ u v, HasTableTwoTuplePath table u v M := by
  set n := table.length
  obtain ⟨f, _, hfb, hfs⟩ := hasTableTwoTuplePath_iff_exists_seq.mp h
  let g : Fin (n * n + 1) → Fin n × Fin n := fun i =>
    ⟨⟨(f i.val).1, (hfb i.val (Nat.lt_succ_iff.mp i.isLt)).1⟩,
     ⟨(f i.val).2, (hfb i.val (Nat.lt_succ_iff.mp i.isLt)).2.1⟩⟩
  have hcard : Fintype.card (Fin n × Fin n) < Fintype.card (Fin (n * n + 1)) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  wlog hlt : i.val < j.val generalizing i j with H
  · exact H j i hne.symm heq.symm (by omega)
  have hfab : f i.val = f j.val :=
    Prod.ext (congrArg (fun z => z.1.val) heq) (congrArg (fun z => z.2.val) heq)
  set a := i.val; set b := j.val; set d := b - a
  have hd : 0 < d := by omega
  have hb_le : b ≤ n * n := Nat.lt_succ_iff.mp j.isLt
  let cyc : ℕ → ℕ × ℕ := fun t => f (a + t % d)
  refine ⟨(cyc 0).1, (cyc 0).2, hasTableTwoTuplePath_iff_exists_seq.mpr ⟨cyc, rfl, ?_, ?_⟩⟩
  · intro t _; have hmod : t % d < d := Nat.mod_lt t hd; exact hfb (a + t % d) (by omega)
  · intro t _; have hmod : t % d < d := Nat.mod_lt t hd; have hstep := hfs (a + t % d) (by omega)
    change TableTwoTupleStep table (f (a + t % d)).1 (f (a + t % d)).2
      (f (a + (t + 1) % d)).1 (f (a + (t + 1) % d)).2
    by_cases hwrap : t % d + 1 < d
    · have hnext : (t + 1) % d = t % d + 1 := by
        conv_lhs => rw [← Nat.div_add_mod t d, add_assoc]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      rw [hnext, ← add_assoc]; exact hstep
    · have htop : t % d + 1 = d := by omega
      have hmul : t + 1 = d * (t / d + 1) := by
        have := Nat.div_add_mod t d; rw [Nat.mul_succ]; omega
      have hnext : (t + 1) % d = 0 := by rw [hmul, Nat.mul_mod_right]
      have hlt' : a < b := hlt; have hsum : a + t % d + 1 = b := by omega
      rw [hnext, add_zero, hfab]; rw [hsum] at hstep; exact hstep

private theorem normalizeTable_getD_eq_some_iff (table : List (List (Option ℕ))) (p a y : ℕ) :
    ((normalizeTable table).getD p []).getD a none = some y ↔
    (table.getD p []).getD a none = some y ∧ y < table.length := by
  by_cases hp : p < table.length
  · have hrow : (normalizeTable table).getD p [] = (table.getD p []).map fun o =>
        o.elim none fun x => let z := min table.length x;
          if decide (z < table.length) then some z else none := by
      rw [List.getD_eq_getElem _ _ (by simp [normalizeTable, hp]), List.getD_eq_getElem _ _ hp]
      simp [normalizeTable]
    rw [hrow]
    by_cases ha : a < (table.getD p []).length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ha), List.getElem_map,
        ← List.getD_eq_getElem _ _ ha]
      cases (table.getD p []).getD a none with
      | none => simp
      | some x =>
        dsimp only [Option.elim]
        by_cases hxn : x < table.length
        · simp only [Nat.min_eq_right (Nat.le_of_lt hxn), hxn, decide_true, ↓reduceIte,
            Option.some.injEq]
          exact ⟨fun h => ⟨h, h ▸ hxn⟩, fun h => h.1⟩
        · simp only [Nat.min_eq_left (Nat.le_of_not_lt hxn), lt_irrefl, decide_false,
            Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
          intro h hy; exact hxn (Option.some.inj h ▸ hy)
    · have ha1 : (table.getD p []).length ≤ a := Nat.le_of_not_lt ha
      rw [List.getD_eq_default _ _ (by simpa using ha1), List.getD_eq_default _ _ ha1]; simp
  · have hp1 : table.length ≤ p := Nat.le_of_not_lt hp
    have hp2 : (normalizeTable table).length ≤ p := by simpa [normalizeTable] using hp1
    rw [List.getD_eq_default _ _ hp2, List.getD_eq_default _ _ hp1]; simp

private theorem dpIter_table_spec (table : List (List (Option ℕ))) :
    let T := normalizeTable table
    ∀ t : ℕ,
      (∀ p q : ℕ, p < table.length → q < table.length → p ≠ q →
        HasTableTwoTuplePath table p q
          (((dpStep T)^[t] (List.replicate (T.length * T.length) 0)).getD
            (p * T.length + q) 0)) ∧
      (∀ p q L : ℕ, HasTableTwoTuplePath table p q L → L ≤ t →
        min (T.length * T.length) L ≤
          ((dpStep T)^[t] (List.replicate (T.length * T.length) 0)).getD
            (p * T.length + q) 0) := by
  intro T t
  have hTlen : T.length = table.length := by simp [T, normalizeTable]
  induction t with
  | zero =>
    constructor
    · intro p q hp hq hne
      have h1 : (p + 1) * T.length ≤ T.length * T.length :=
        Nat.mul_le_mul_right _ (hTlen ▸ hp)
      have hlt : p * T.length + q < T.length * T.length := by
        have hq' : q < T.length := hTlen ▸ hq; rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rw [Function.iterate_zero_apply,
        List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact hlt),
        List.getElem_replicate]
      exact ⟨hp, hq, hne⟩
    · intro p q L _ hL0; have h0 : L = 0 := Nat.eq_zero_of_le_zero hL0; simp [h0]
  | succ t ih =>
    rcases ih with ⟨ih_sound, ih_comp⟩
    set dp := (dpStep T)^[t] (List.replicate (T.length * T.length) 0)
    rw [Function.iterate_succ_apply' (dpStep T) t _]
    constructor
    · intro p q hp hq hne
      rw [dpStep_getD T dp (by rw [hTlen]; exact hp) (by rw [hTlen]; exact hq)]
      have hne_val : (p == q) = false := beq_eq_false_iff_ne.mpr hne
      unfold pairRelax; simp only [hne_val, Bool.false_eq_true, ↓reduceIte]
      set vals := ((T.getD p []).zip (T.getD q [])).map (edgeStep T dp)
      by_cases hval0 : listMax vals = 0
      · rw [hval0]; exact ⟨hp, hq, hne⟩
      · obtain ⟨d, hd_mem, hd_eq⟩ := exists_mem_eq_listMax (l := vals)
          (fun hempty => by apply hval0; simp [listMax, hempty])
        rw [← hd_eq]; rcases List.mem_map.mp hd_mem with ⟨e, he_zip, rfl⟩
        obtain ⟨a, ha_zip, he_get⟩ := List.mem_iff_getElem.mp he_zip
        have hap : a < (T.getD p []).length :=
          lt_of_lt_of_le (by simpa [List.length_zip] using ha_zip) (Nat.min_le_left _ _)
        have haq : a < (T.getD q []).length :=
          lt_of_lt_of_le (by simpa [List.length_zip] using ha_zip) (Nat.min_le_right _ _)
        have he1 : e.1 = (T.getD p []).getD a none := by
          rw [← he_get, List.getElem_zip, List.getD_eq_getElem _ _ hap]
        have he2 : e.2 = (T.getD q []).getD a none := by
          rw [← he_get, List.getElem_zip, List.getD_eq_getElem _ _ haq]
        have hpos : edgeStep T dp e ≠ 0 := by rw [hd_eq]; exact hval0
        cases hsp : (T.getD p []).getD a none with
        | none => exfalso; apply hpos; rw [edgeStep, he1, hsp]; rfl
        | some p' =>
          cases hsq : (T.getD q []).getD a none with
          | none => exfalso; apply hpos; rw [edgeStep, he1, he2, hsp, hsq]; rfl
          | some q' =>
            have hne' : p' ≠ q' := fun heq => by
              subst heq; apply hpos; rw [edgeStep, he1, he2, hsp, hsq]; simp
            have hsp_orig := (normalizeTable_getD_eq_some_iff table p a p').mp hsp
            have hsq_orig := (normalizeTable_getD_eq_some_iff table q a q').mp hsq
            have hedge_eq : edgeStep T dp e =
                min (T.length * T.length) (dp.getD (p' * T.length + q') 0 + 1) := by
              rw [edgeStep, he1, he2, hsp, hsq]; simp [hne']
            have hle_dp : edgeStep T dp e - 1 ≤ dp.getD (p' * T.length + q') 0 := by
              rw [hedge_eq]
              have := Nat.min_le_right (T.length * T.length) (dp.getD (p' * T.length + q') 0 + 1)
              omega
            have hsub := hasTableTwoTuplePath_mono
              (ih_sound p' q' hsp_orig.2 hsq_orig.2 hne') hle_dp
            have hsucc : edgeStep T dp e = (edgeStep T dp e - 1) + 1 := by
              have := Nat.pos_of_ne_zero hpos; omega
            rw [hsucc]
            exact ⟨p', q', ⟨hp, hq, hne, hsp_orig.2, hsq_orig.2, hne', a, hsp_orig.1, hsq_orig.1⟩,
              hsub⟩
    · intro p q L hpath hle
      obtain ⟨hp, hq, hne⟩ := hasTableTwoTuplePath_bounds hpath
      rw [dpStep_getD T dp (by rw [hTlen]; exact hp) (by rw [hTlen]; exact hq)]
      have hne_val : (p == q) = false := beq_eq_false_iff_ne.mpr hne
      unfold pairRelax; simp only [hne_val, Bool.false_eq_true, ↓reduceIte]
      cases L with
      | zero => simp
      | succ L' =>
        rcases hpath with ⟨p', q', ⟨_, _, _, hp', hq', hne', a, hap, haq⟩, hrest⟩
        have hih := ih_comp p' q' L' hrest (by omega)
        have hTp := (normalizeTable_getD_eq_some_iff table p a p').mpr ⟨hap, hp'⟩
        have hTq := (normalizeTable_getD_eq_some_iff table q a q').mpr ⟨haq, hq'⟩
        have haTp : a < (T.getD p []).length := by
          by_contra hn; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hn)] at hTp; cases hTp
        have haTq : a < (T.getD q []).length := by
          by_contra hn; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hn)] at hTq; cases hTq
        have hzip_mem : (some p', some q') ∈ (T.getD p []).zip (T.getD q []) := by
          refine List.mem_iff_getElem.mpr
            ⟨a, by simp only [List.length_zip, lt_min_iff]; exact ⟨haTp, haTq⟩, ?_⟩
          rw [List.getElem_zip, ← List.getD_eq_getElem _ _ haTp,
            ← List.getD_eq_getElem _ _ haTq, hTp, hTq]
        have hval_mem : min (T.length * T.length) (dp.getD (p' * T.length + q') 0 + 1) ∈
            ((T.getD p []).zip (T.getD q [])).map (edgeStep T dp) :=
          List.mem_map.mpr ⟨(some p', some q'), hzip_mem, by simp [edgeStep, hne']⟩
        have := le_listMax_of_mem hval_mem; omega

private theorem tableOrder_unique {table : List (List (Option ℕ))} {k₁ k₂ : ℕ}
    (h1 : TableOrder table k₁) (h2 : TableOrder table k₂) : k₁ = k₂ := by
  by_cases hn1 : table.length ≤ 1
  · simp only [TableOrder, hn1, ↓reduceIte] at h1 h2; exact h1.trans h2.symm
  · simp only [TableOrder, hn1, ↓reduceIte] at h1 h2
    rcases h1 with ⟨_, ⟨p1, q1, hp1⟩, hmax1⟩; rcases h2 with ⟨_, ⟨p2, q2, hp2⟩, hmax2⟩
    have h12 := hmax2 p1 q1 (k₁ - 2) hp1; have h21 := hmax1 p2 q2 (k₂ - 2) hp2; omega

/-- Exact equivalence between `orderOfTable` and the independent graph-theoretic predicate
`TableOrder` on every transition table `table`. -/
theorem orderOfTable_eq_some_iff_tableOrder (table : List (List (Option ℕ))) (ord : ℕ) :
    orderOfTable table = some ord ↔ TableOrder table ord := by
  set T := normalizeTable table
  have hTlen : T.length = table.length := by simp [T, normalizeTable]
  by_cases hn1 : table.length ≤ 1
  · have hT1 : T.length ≤ 1 := by rw [hTlen]; exact hn1
    have hord : orderOfTable table = some 1 := by simp [orderOfTable, orderFromNormalized, T, hT1]
    rw [hord]; simp [TableOrder, hn1, eq_comm]
  · have hn2 : 2 ≤ table.length := by omega
    have hnot1 : decide (T.length ≤ 1) = false := by simp [hTlen]; omega
    set dp := dpTable T
    have hdp_len : dp.length = table.length * table.length := by
      simpa [dp, dpTable, hTlen] using (dpIter_length_and_bound T (T.length * T.length)).1
    obtain ⟨hsound, hcomp⟩ := dpIter_table_spec table (T.length * T.length)
    have hdiag_zero : ∀ p : ℕ, p < table.length → dp.getD (p * T.length + p) 0 = 0 :=
      fun p hp => dpTable_diag_zero T (by rw [hTlen]; exact hp)
    have hidx_lt_dp : ∀ {p q : ℕ}, p < table.length → q < table.length →
        p * T.length + q < dp.length := fun {p q} hp hq => by
      rw [hdp_len, hTlen]
      have h1 : (p + 1) * table.length ≤ table.length * table.length := Nat.mul_le_mul_right _ hp
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hidx_decode : ∀ idx (hidx : idx < dp.length), 0 < dp[idx]'hidx →
        HasTableTwoTuplePath table (idx / table.length) (idx % table.length) (dp[idx]'hidx) := by
      intro idx hidx _
      have hidx_nn : idx < table.length * table.length := by rw [← hdp_len]; exact hidx
      let p := idx / table.length; let q := idx % table.length
      have hp : p < table.length := Nat.div_lt_of_lt_mul (by omega)
      have hq : q < table.length := Nat.mod_lt _ (by omega)
      have hget : dp.getD (p * T.length + q) 0 = dp[idx]'hidx := by
        have : p * T.length + q = idx := by
          rw [hTlen]; change idx / table.length * table.length + idx % table.length = idx
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx table.length
        rw [this, List.getD_eq_getElem _ _ hidx]
      have hpq : p ≠ q := fun heq => by
        have hz := hdiag_zero p hp; rw [← heq] at hget; rw [hget] at hz; omega
      have hpath : HasTableTwoTuplePath table p q (dp.getD (p * T.length + q) 0) :=
        hsound p q hp hq hpq
      rwa [hget] at hpath
    have hcycle_iff : dp.any (fun d => decide (T.length * T.length ≤ d)) = true ↔
        ∃ p q, HasTableTwoTuplePath table p q (table.length * table.length) := by
      rw [List.any_eq_true]; constructor
      · rintro ⟨d, hd_mem, hge⟩; simp only [decide_eq_true_eq] at hge
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd_mem
        have hpos_d : 0 < dp[idx]'hidx := by
          rw [hTlen] at hge; have hpos : 0 < table.length * table.length := by nlinarith
          omega
        exact ⟨idx / table.length, idx % table.length,
          hasTableTwoTuplePath_mono (hidx_decode idx hidx hpos_d) (by rw [← hTlen]; exact hge)⟩
      · rintro ⟨p, q, hpath⟩; obtain ⟨hp, hq, _⟩ := hasTableTwoTuplePath_bounds hpath
        have hle : T.length * T.length ≤ dp.getD (p * T.length + q) 0 := by
          have h := hcomp p q (T.length * T.length) (by rw [hTlen]; exact hpath) le_rfl
          rwa [min_self] at h
        refine ⟨dp.getD (p * T.length + q) 0, ?_, decide_eq_true hle⟩
        rw [List.getD_eq_getElem _ _ (hidx_lt_dp hp hq)]; exact List.getElem_mem _
    have hforward : ∀ k, orderOfTable table = some k → TableOrder table k := by
      intro k hk; unfold orderOfTable orderFromNormalized at hk
      change (if decide (T.length ≤ 1) then some 1
        else if dp.any (fun d => decide (T.length * T.length ≤ d)) then none
        else some (listMax dp + 2)) = some k at hk
      rw [hnot1] at hk; simp only [Bool.false_eq_true, ↓reduceIte] at hk
      have hnotcy : dp.any (fun d => decide (T.length * T.length ≤ d)) = false := by
        cases hcy : dp.any (fun d => decide (T.length * T.length ≤ d)) with
        | false => rfl | true => simp [hcy] at hk
      rw [hnotcy] at hk; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hk
      subst hk; simp only [TableOrder, hn1, ↓reduceIte]; refine ⟨by omega, ?_, ?_⟩
      · by_cases h0 : listMax dp = 0
        · exact ⟨0, 1, by simp only [Nat.add_sub_cancel, h0]; exact ⟨by omega, by omega, by omega⟩⟩
        · obtain ⟨d, hd_mem, hd_eq⟩ := exists_mem_eq_listMax (l := dp) (fun he => by
            have h0len : table.length * table.length = 0 := by simpa [he] using hdp_len.symm
            have h4 : 4 ≤ table.length * table.length := by nlinarith
            omega)
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd_mem
          have hpath := hidx_decode idx hidx (by rw [hd_eq]; omega)
          rw [hd_eq] at hpath; exact ⟨idx / table.length, idx % table.length, by simpa using hpath⟩
      · intro p q L hpath
        have hL_lt : L < table.length * table.length := by
          by_contra hge
          have hcy := hcycle_iff.mpr ⟨p, q, hasTableTwoTuplePath_mono hpath (Nat.le_of_not_lt hge)⟩
          rw [hcy] at hnotcy; cases hnotcy
        have hle : L ≤ dp.getD (p * T.length + q) 0 := by
          have h := hcomp p q L hpath (by rw [hTlen]; exact Nat.le_of_lt hL_lt)
          rwa [Nat.min_eq_right (by rw [hTlen]; exact Nat.le_of_lt hL_lt)] at h
        obtain ⟨hp, hq, _⟩ := hasTableTwoTuplePath_bounds hpath
        have hmem : dp.getD (p * T.length + q) 0 ∈ dp := by
          rw [List.getD_eq_getElem _ _ (hidx_lt_dp hp hq)]; exact List.getElem_mem _
        have := le_trans hle (le_listMax_of_mem hmem); omega
    constructor
    · exact hforward ord
    · intro htab
      have hnotcy : dp.any (fun d => decide (T.length * T.length ≤ d)) = false := by
        cases hcy : dp.any (fun d => decide (T.length * T.length ≤ d)) with
        | false => rfl
        | true =>
          obtain ⟨p, q, hsq⟩ := hcycle_iff.mp hcy
          obtain ⟨u, v, hpump⟩ := hasTableTwoTuplePath_pump_of_sq hsq (ord - 1)
          simp only [TableOrder, hn1, ↓reduceIte] at htab
          have hle := htab.2.2 u v (ord - 1) hpump; have h2 : 2 ≤ ord := htab.1; omega
      have hord_eq : orderOfTable table = some (listMax dp + 2) := by
        unfold orderOfTable orderFromNormalized
        change (if decide (T.length ≤ 1) then some 1
          else if dp.any (fun d => decide (T.length * T.length ≤ d)) then none
          else some (listMax dp + 2)) = some (listMax dp + 2)
        rw [hnot1, hnotcy]; rfl
      rw [hord_eq, tableOrder_unique (hforward (listMax dp + 2) hord_eq) htab]

/-- On every transition table representing a strongly connected reduced DFA `A`, `TableOrder`
coincides with exact `k`-testability `PartialDFA.IsPreciselyKTestable`. -/
theorem tableOrder_iff_isPreciselyKTestable {m n : ℕ} {table : List (List (Option ℕ))}
    {A : PartialDFA (Fin m) (Fin n)} (hrep : RepresentsDFA table A)
    (hsc : A.IsStronglyConnected) (hred : A.IsReduced) (ord : ℕ) :
    TableOrder table ord ↔ PartialDFA.IsPreciselyKTestable ord A :=
  (orderOfTable_eq_some_iff_tableOrder table ord).symm.trans
    ((orderOfTable_spec hrep hsc hred).1 ord)

/-! ## Compiled Theorem 3.13 (Author-Numbered Theorem 3.12, `main.tex:652-662`) -/

/-- **Compiled Theorem 3.13** (author-numbered Theorem 3.12, `main.tex:652-662`, function-problem
form): there exists a polynomial-time computable algorithm `f : List (List (Option ℕ)) → Option ℕ`
(with respect to the standard binary encodings `encTransitionTable` and `encOption encNat`) such
that for every strongly connected reduced deterministic finite automaton `A` represented by `table`,
`f table = some k` iff `A` is precisely `k`-testable and `f table = none` iff `A` is not locally
testable. -/
theorem theorem_3_12 :
    ∃ f : List (List (Option ℕ)) → Option ℕ,
      ComputableInPolyTime f encTransitionTable (encOption encNat) ∧
      ∀ {m n : ℕ} (table : List (List (Option ℕ))) (A : PartialDFA (Fin m) (Fin n)),
        RepresentsDFA table A → A.IsStronglyConnected → A.IsReduced →
          (∀ k : ℕ, f table = some k ↔ PartialDFA.IsPreciselyKTestable k A) ∧
          (f table = none ↔ ¬ A.IsLocallyTestableAutomaton) :=
  ⟨orderOfTable, computableInPolyTime_orderOfTable,
    fun _ _ hrep hsc hred => orderOfTable_spec hrep hsc hred⟩

/-- Decision problem associated with **compiled Theorem 3.13** (author-numbered Theorem 3.12):
pairs `(table, k)` whose 2-tuple graph order (`TableOrder`) is `≤ k`. On every table representing
a strongly connected reduced DFA `A`, `(table, k) ∈ strongConnOrderLeProblem` iff `A` is
`k`-testable (`mem_strongConnOrderLeProblem_iff_isKTestable_of_representsDFA`). -/
def strongConnOrderLeProblem : Set (List (List (Option ℕ)) × ℕ) :=
  { x | ∃ ord, TableOrder x.1 ord ∧ ord ≤ x.2 }

/-- Decision problem associated with **compiled Theorem 3.13** (author-numbered Theorem 3.12):
pairs `(table, k)` whose 2-tuple graph order (`TableOrder`) equals `k`. On every table
representing a strongly connected reduced DFA `A`, `(table, k) ∈ strongConnExactOrderProblem`
iff `A` is precisely `k`-testable (`mem_strongConnExactOrderProblem_iff_of_representsDFA`). -/
def strongConnExactOrderProblem : Set (List (List (Option ℕ)) × ℕ) :=
  { x | TableOrder x.1 x.2 }

/-- Public unfolding lemma for `strongConnOrderLeProblem`. -/
theorem mem_strongConnOrderLeProblem_iff {x : List (List (Option ℕ)) × ℕ} :
    x ∈ strongConnOrderLeProblem ↔ ∃ ord, TableOrder x.1 ord ∧ ord ≤ x.2 := Iff.rfl

/-- Public unfolding lemma for `strongConnExactOrderProblem`. -/
theorem mem_strongConnExactOrderProblem_iff {x : List (List (Option ℕ)) × ℕ} :
    x ∈ strongConnExactOrderProblem ↔ TableOrder x.1 x.2 := Iff.rfl

/-- Semantic characterization of `strongConnOrderLeProblem` on strongly connected reduced DFAs
in terms of exact order `≤ x.2`. -/
theorem mem_strongConnOrderLeProblem_iff_of_representsDFA {m n : ℕ}
    {x : List (List (Option ℕ)) × ℕ} {A : PartialDFA (Fin m) (Fin n)}
    (hrep : RepresentsDFA x.1 A) (hsc : A.IsStronglyConnected) (hred : A.IsReduced) :
    x ∈ strongConnOrderLeProblem ↔
      ∃ ord, PartialDFA.IsPreciselyKTestable ord A ∧ ord ≤ x.2 := by
  rw [mem_strongConnOrderLeProblem_iff]
  simp only [tableOrder_iff_isPreciselyKTestable hrep hsc hred]

/-- Semantic characterization of `strongConnOrderLeProblem` on strongly connected reduced DFAs
in terms of `PartialDFA.IsKTestableAutomaton`. -/
theorem mem_strongConnOrderLeProblem_iff_isKTestable_of_representsDFA {m n : ℕ}
    {x : List (List (Option ℕ)) × ℕ} {A : PartialDFA (Fin m) (Fin n)}
    (hrep : RepresentsDFA x.1 A) (hsc : A.IsStronglyConnected) (hred : A.IsReduced) :
    x ∈ strongConnOrderLeProblem ↔ PartialDFA.IsKTestableAutomaton x.2 A := by
  rw [mem_strongConnOrderLeProblem_iff_of_representsDFA hrep hsc hred]
  constructor
  · rintro ⟨ord, hprec, hle⟩; exact ((PartialDFA.isPreciselyKTestable_iff.mp hprec).1).mono hle
  · intro hk; classical
    have hex : ∃ j, 1 ≤ j ∧ PartialDFA.IsKTestableAutomaton j A := ⟨x.2, hk.one_le, hk⟩
    refine ⟨Nat.find hex, ?_, Nat.find_min' hex ⟨hk.one_le, hk⟩⟩
    rw [PartialDFA.isPreciselyKTestable_iff]
    exact ⟨(Nat.find_spec hex).2, fun j hj hlt hkj => Nat.find_min hex hlt ⟨hj, hkj⟩⟩

/-- Semantic characterization of `strongConnExactOrderProblem` on strongly connected reduced DFAs
in terms of `PartialDFA.IsPreciselyKTestable`. -/
theorem mem_strongConnExactOrderProblem_iff_of_representsDFA {m n : ℕ}
    {x : List (List (Option ℕ)) × ℕ} {A : PartialDFA (Fin m) (Fin n)}
    (hrep : RepresentsDFA x.1 A) (hsc : A.IsStronglyConnected) (hred : A.IsReduced) :
    x ∈ strongConnExactOrderProblem ↔ PartialDFA.IsPreciselyKTestable x.2 A := by
  rw [mem_strongConnExactOrderProblem_iff]
  exact tableOrder_iff_isPreciselyKTestable hrep hsc hred x.2

/-- **Compiled Theorem 3.13** (author-numbered Theorem 3.12, `Cslib.Complexity.P` form, `≤ k`):
the order-bound decision problem belongs to `P` under standard binary encoding
`encPair encTransitionTable encNat`. -/
theorem theorem_3_12_mem_P :
    strongConnOrderLeProblem ∈ P (encPair encTransitionTable encNat) := by
  refine ⟨orderLeDecider, ?_, fun x => ?_⟩
  · unfold orderLeDecider
    refine optionElimWithInput
      (computableInPolyTime_orderOfTable.comp (fst encTransitionTable encNat)) (const false) ?_
    exact binary_le' (snd (encPair encTransitionTable encNat) encNat)
      (fst (encPair encTransitionTable encNat) encNat).snd'
  · rw [mem_strongConnOrderLeProblem_iff]; simp only [orderLeDecider]
    cases hord : orderOfTable x.1 with
    | none =>
      simp only [Option.elim_none, Bool.false_eq_true, iff_false, not_exists, not_and]
      intro ord htab _
      have hsome := (orderOfTable_eq_some_iff_tableOrder x.1 ord).mpr htab
      rw [hord] at hsome; cases hsome
    | some ord₀ =>
      simp only [Option.elim_some, decide_eq_true_eq]
      refine ⟨fun ⟨ord, htab, hle⟩ => ?_,
        fun hle => ⟨ord₀, (orderOfTable_eq_some_iff_tableOrder x.1 ord₀).mp hord, hle⟩⟩
      have hsome := (orderOfTable_eq_some_iff_tableOrder x.1 ord).mpr htab
      rw [hord] at hsome; cases Option.some.inj hsome; exact hle

/-- **Compiled Theorem 3.13** (author-numbered Theorem 3.12, `Cslib.Complexity.P` form, exact
`= k`): the exact-order decision problem belongs to `P` under standard binary encoding
`encPair encTransitionTable encNat`. -/
theorem theorem_3_12_exact_mem_P :
    strongConnExactOrderProblem ∈ P (encPair encTransitionTable encNat) := by
  refine ⟨exactOrderDecider, ?_, fun x => ?_⟩
  · unfold exactOrderDecider
    refine optionElimWithInput
      (computableInPolyTime_orderOfTable.comp (fst encTransitionTable encNat)) (const false) ?_
    exact ComputableInPolyTime.beq (snd (encPair encTransitionTable encNat) encNat)
      (fst (encPair encTransitionTable encNat) encNat).snd'
  · rw [mem_strongConnExactOrderProblem_iff, ← orderOfTable_eq_some_iff_tableOrder x.1 x.2]
    simp only [exactOrderDecider]
    cases hord : orderOfTable x.1 with
    | none => simp
    | some ord => simp only [Option.elim_some, beq_iff_eq, Option.some.injEq]

end Papers.arxiv_2011_06253
