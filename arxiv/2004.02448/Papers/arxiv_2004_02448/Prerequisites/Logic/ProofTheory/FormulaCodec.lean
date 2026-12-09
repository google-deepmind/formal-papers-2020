module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "A limitation on the KPT
   interpolation", arXiv:2004.02448, https://arxiv.org/abs/2004.02448, DOI:
   https://doi.org/10.23638/lmcs-16(3:9)2020. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.Tseitin
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2004_02448.Prerequisites.Logic.ProofTheory.BitListCodec

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Sort

/-!
# Bounded-Depth De Morgan Formula Helpers and Prefix-Free $4$-Bit Polish Codec

Structural formula helpers (`unDisjList`, `substPrefix`, `varOccCount`, `formulaVarOccCount`,
`yVarsList`, `envOfList`, `combinedEnv`, `IsDepth32`) and a prefix-free $4$-bit Prefix Polish
binary codec for `BooleanCircuit.Formula ℕ` (`encodeFormula`, `decodeVarBits`,
`decodeFormulaPrefix`, `decodeFormula`, `isWellFormedFormulaBits`), together with injectivity,
size bounds, and a polynomial-time well-formedness recognizer.

## Main declarations

- **Formula helpers (`BooleanCircuit.Formula`)**: `unDisjList`, `substPrefix`, `varOccCount`,
  `formulaVarOccCount`, `yVarsList`, `envOfList`, `combinedEnv`, `IsDepth32`,
  `exists_isDepth32_and_not_isDepth32`.
- **Formula codec (`BooleanCircuit.Formula`)**: `encodeFormula`, `decodeVarBits`,
  `decodeFormulaPrefix`, `decodeFormula`, `decodeFormula_encodeFormula`, `encodeFormula_injective`,
  `length_encodeFormula_le`, `isWellFormedFormulaBits`, `isWellFormedFormulaBits_iff`,
  `computableInPolyTime_isWellFormedFormulaBits`.
-/

public section

namespace BooleanCircuit.Formula

section FormulaHelpers

variable {α β : Type*}

/-- Unpacks a right-associated disjunction spine `φ₀ ∨ (φ₁ ∨ ... ∨ ⊥)` into its disjuncts. -/
def unDisjList : Formula α → List (Formula α)
  | .sup φ ψ => φ :: unDisjList ψ | _ => []

/-- Definitional unfolding of `Formula.unDisjList`. -/
lemma unDisjList_def (φ : Formula α) :
    φ.unDisjList = match φ with | .sup φ₁ ψ => φ₁ :: ψ.unDisjList | _ => [] := by cases φ <;> rfl

/-- `Formula.unDisjList` maps `.bot` to `[]`. -/
@[simp, grind =] lemma unDisjList_bot : (Formula.bot : Formula α).unDisjList = [] := by rfl

/-- `Formula.unDisjList` maps `.top` to `[]`. -/
@[simp, grind =] lemma unDisjList_top : (Formula.top : Formula α).unDisjList = [] := by rfl

/-- `Formula.unDisjList` maps `.var x` to `[]`. -/
@[simp, grind =] lemma unDisjList_var (x : α) : (Formula.var x).unDisjList = [] := by rfl

/-- `Formula.unDisjList` maps `.compl φ` to `[]`. -/
@[simp, grind =] lemma unDisjList_compl (φ : Formula α) : φ.compl.unDisjList = [] := by rfl

/-- `Formula.unDisjList` maps `.inf φ₁ φ₂` to `[]`. -/
@[simp, grind =] lemma unDisjList_inf (φ₁ φ₂ : Formula α) : (φ₁.inf φ₂).unDisjList = [] := by rfl

/-- `Formula.unDisjList` unpacks `.sup φ₁ φ₂` into `φ₁ :: φ₂.unDisjList`. -/
@[simp, grind =] lemma unDisjList_sup (φ₁ φ₂ : Formula α) :
    (φ₁.sup φ₂).unDisjList = φ₁ :: φ₂.unDisjList := by rfl

/-- `unDisjList` is a left inverse to `disjList`. -/
@[simp, grind =] lemma unDisjList_disjList (L : List (Formula α)) :
    (disjList L).unDisjList = L := by induction L <;> simp [*]

/-- If `φ = disjList L`, then `disjList φ.unDisjList = φ`. -/
theorem disjList_unDisjList_of_eq {L : List (Formula α)} {φ : Formula α}
    (h : φ = disjList L) : disjList φ.unDisjList = φ := by subst h; simp

/-- If `φ ∈ Set.range disjList`, then `disjList φ.unDisjList = φ`. -/
theorem disjList_unDisjList_of_mem {φ : Formula α} (h : φ ∈ Set.range (@disjList α)) :
    disjList φ.unDisjList = φ := by rcases h with ⟨_, rfl⟩; simp

/-- Any formula `φ` evaluates to `true` whenever some element of `φ.unDisjList` does. -/
theorem eval_of_mem_unDisjList {φ ψ : Formula α} {v : α → Bool}
    (hmem : ψ ∈ φ.unDisjList) (hψ : ψ.eval v = true) : φ.eval v = true := by
  induction φ with
  | sup _ _ _ ih₂ => rcases List.mem_cons.mp (by simpa using hmem) with rfl | h₂ <;> simp [*]
  | _ => simp at hmem

/-- Evaluation equivalence for `unDisjList` on any formal disjunction `disjList L`. -/
theorem eval_unDisjList {L : List (Formula α)} (v : α → Bool) :
    (disjList L).eval v = true ↔ ∃ ψ ∈ (disjList L).unDisjList, ψ.eval v = true := by
  rw [unDisjList_disjList, eval_disjList_bool]

/-- Evaluation equivalence for `unDisjList` whenever `φ ∈ Set.range disjList`. -/
theorem eval_disjList_unDisjList_of_mem {φ : Formula α} (h : φ ∈ Set.range (@disjList α))
    (v : α → Bool) : φ.eval v = true ↔ ∃ ψ ∈ φ.unDisjList, ψ.eval v = true := by
  rcases h with ⟨_, rfl⟩; exact eval_unDisjList v

/-- Any tautological formal disjunction `disjList L` has at least one disjunct. -/
theorem length_unDisjList_pos_of_isTautology {L : List (Formula α)}
    (h : (disjList L).IsTautology) : 0 < (disjList L).unDisjList.length := by
  rw [unDisjList_disjList]
  cases L with | nil => exact (not_isTautology_bot h).elim | cons _ _ => simp

/-- Substitutes the prefix assignment `a : List Bool` into variables `v < a.length`. -/
def substPrefix (a : List Bool) (φ : Formula ℕ) : Formula ℕ :=
  φ.substBool (fun v ↦ if h : v < a.length then some a[v] else none)

/-- Definitional unfolding of `Formula.substPrefix`. -/
lemma substPrefix_def (a : List Bool) (φ : Formula ℕ) :
    φ.substPrefix a = φ.substBool (fun v ↦ if h : v < a.length then some a[v] else none) := by rfl

/-- Substituting the empty prefix `[]` leaves `φ` unchanged. -/
@[simp, grind =] theorem substPrefix_nil (φ : Formula ℕ) : φ.substPrefix [] = φ := by
  rw [substPrefix_def]; simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
  induction φ <;> rw [substBool_def] <;> simp [*]

/-- Evaluating `φ.substPrefix a` at `v` equals evaluating `φ` with `a` below `a.length`. -/
@[simp, grind =] theorem eval_substPrefix (a : List Bool) (φ : Formula ℕ) (v : ℕ → Bool) :
    (φ.substPrefix a).eval v = φ.eval (fun x ↦ if h : x < a.length then a[x] else v x) := by
  rw [substPrefix_def, eval_substBool]; congr 1; funext x; split_ifs <;> rfl

/-- `Formula.substPrefix` preserves internal gate count. -/
@[simp, grind =] theorem gateSize_substPrefix (a : List Bool) (φ : Formula ℕ) :
    (φ.substPrefix a).gateSize = φ.gateSize := by rw [substPrefix_def, gateSize_substBool]

/-- Variable support of `φ.substPrefix a` consists of `x ∈ φ.vars` with `a.length ≤ x`. -/
@[simp, grind =] theorem mem_vars_substPrefix {a : List Bool} {φ : Formula ℕ} {x : ℕ} :
    x ∈ (φ.substPrefix a).vars ↔ x ∈ φ.vars ∧ a.length ≤ x := by
  rw [substPrefix_def, mem_vars_substBool]
  by_cases h : x < a.length <;> simp [h, Nat.not_lt.mp]

/-- Number of `.var` leaf occurrences in `φ : Formula α`. -/
def varOccCount : Formula α → ℕ
  | .bot | .top => 0 | .var _ => 1 | .compl φ₁ => φ₁.varOccCount
  | .inf φ₁ φ₂ | .sup φ₁ φ₂ => φ₁.varOccCount + φ₂.varOccCount

/-- Definitional unfolding of `Formula.varOccCount`. -/
lemma varOccCount_def (φ : Formula α) : φ.varOccCount = match φ with
    | .bot | .top => 0 | .var _ => 1 | .compl φ₁ => φ₁.varOccCount
    | .inf φ₁ φ₂ | .sup φ₁ φ₂ => φ₁.varOccCount + φ₂.varOccCount := by cases φ <;> rfl

/-- `varOccCount` of `.bot` is `0`. -/
@[simp, grind =] lemma varOccCount_bot : (Formula.bot : Formula α).varOccCount = 0 := by rfl

/-- `varOccCount` of `.top` is `0`. -/
@[simp, grind =] lemma varOccCount_top : (Formula.top : Formula α).varOccCount = 0 := by rfl

/-- `varOccCount` of `.var x` is `1`. -/
@[simp, grind =] lemma varOccCount_var (x : α) : (Formula.var x).varOccCount = 1 := by rfl

/-- `varOccCount` is preserved by `.compl`. -/
@[simp, grind =] lemma varOccCount_compl (φ : Formula α) :
    φ.compl.varOccCount = φ.varOccCount := by rfl

/-- `varOccCount` adds across `.inf`. -/
@[simp, grind =] lemma varOccCount_inf (φ₁ φ₂ : Formula α) :
    (φ₁.inf φ₂).varOccCount = φ₁.varOccCount + φ₂.varOccCount := by rfl

/-- `varOccCount` adds across `.sup`. -/
@[simp, grind =] lemma varOccCount_sup (φ₁ φ₂ : Formula α) :
    (φ₁.sup φ₂).varOccCount = φ₁.varOccCount + φ₂.varOccCount := by rfl

/-- Variable occurrence count specialized to `Formula ℕ`. -/
def formulaVarOccCount (φ : Formula ℕ) : ℕ := φ.varOccCount

/-- Definitional unfolding of `Formula.formulaVarOccCount`. -/
lemma formulaVarOccCount_def (φ : Formula ℕ) : formulaVarOccCount φ = φ.varOccCount := by rfl

/-- `formulaVarOccCount` simplifies directly to `Formula.varOccCount`. -/
@[simp, grind =] lemma formulaVarOccCount_apply (φ : Formula ℕ) :
    formulaVarOccCount φ = φ.varOccCount := by rfl

/-- Number of variable occurrences never exceeds syntactic leaf count. -/
theorem varOccCount_le_leafSize (φ : Formula α) : φ.varOccCount ≤ φ.leafSize := by
  induction φ <;> simp [*] <;> omega

/-- Number of distinct variables in `φ.vars` never exceeds `φ.varOccCount`. -/
theorem card_vars_le_varOccCount [DecidableEq α] (φ : Formula α) :
    φ.vars.card ≤ φ.varOccCount := by
  induction φ with
  | compl _ ih => simpa using ih
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ =>
    simpa [vars_inf, vars_sup] using (Finset.card_union_le _ _).trans (Nat.add_le_add ih₁ ih₂)
  | _ => simp

/-- Sorted list of variables occurring in `φ` with index at least `n`. -/
def yVarsList (n : ℕ) (φ : Formula ℕ) : List ℕ := (φ.vars.filter (fun v ↦ n ≤ v)).sort (· ≤ ·)

/-- Definitional unfolding of `Formula.yVarsList`. -/
lemma yVarsList_def (n : ℕ) (φ : Formula ℕ) :
    yVarsList n φ = (φ.vars.filter (fun v ↦ n ≤ v)).sort (· ≤ ·) := by rfl

/-- Membership characterization for `Formula.yVarsList`. -/
@[simp, grind =] theorem mem_yVarsList {n : ℕ} {φ : Formula ℕ} {v : ℕ} :
    v ∈ yVarsList n φ ↔ v ∈ φ.vars ∧ n ≤ v := by simp [yVarsList]

/-- `yVarsList n φ` is duplicate-free. -/
theorem nodup_yVarsList (n : ℕ) (φ : Formula ℕ) : (yVarsList n φ).Nodup :=
  Finset.sort_nodup _ _

/-- `yVarsList n φ` is sorted in strictly increasing order (`<`). -/
theorem pairwise_lt_yVarsList (n : ℕ) (φ : Formula ℕ) : (yVarsList n φ).Pairwise (· < ·) :=
  ((Finset.pairwise_sort (φ.vars.filter (fun v ↦ n ≤ v)) (· ≤ ·)).and
    (nodup_yVarsList n φ)).imp fun h ↦ Nat.lt_of_le_of_ne h.1 h.2

/-- Length of `yVarsList n φ` is at most `φ.varOccCount`. -/
theorem length_yVarsList_le_varOccCount (n : ℕ) (φ : Formula ℕ) :
    (yVarsList n φ).length ≤ φ.varOccCount := by
  rw [yVarsList_def, Finset.length_sort]
  exact (Finset.card_filter_le _ _).trans (card_vars_le_varOccCount φ)

/-- Truth assignment pairing `vars` with `vals`, defaulting to `false` outside `vars`. -/
def envOfList : List ℕ → List Bool → ℕ → Bool
  | [], _, _ | _, [], _ => false | x :: xs, b :: bs, v => if v = x then b else envOfList xs bs v

/-- Definitional unfolding of `Formula.envOfList`. -/
lemma envOfList_def (vars : List ℕ) (vals : List Bool) (v : ℕ) :
    envOfList vars vals v = match vars, vals with
      | [], _ | _, [] => false | x :: xs, b :: bs => if v = x then b else envOfList xs bs v := by
  cases vars <;> cases vals <;> rfl

/-- On an empty variable list, `envOfList` returns `false`. -/
@[simp, grind =] lemma envOfList_nil_left (vals : List Bool) (v : ℕ) :
    envOfList [] vals v = false := by rfl

/-- On an empty value list, `envOfList` returns `false`. -/
@[simp, grind =] lemma envOfList_nil_right (vars : List ℕ) (v : ℕ) :
    envOfList vars [] v = false := by cases vars <;> rfl

/-- Recursive step for `Formula.envOfList`. -/
@[simp, grind =] lemma envOfList_cons (x : ℕ) (xs : List ℕ) (b : Bool) (bs : List Bool) (v : ℕ) :
    envOfList (x :: xs) (b :: bs) v = if v = x then b else envOfList xs bs v := by rfl

/-- Evaluating `envOfList vars (vars.map σ)` at any `v ∈ vars` recovers `σ v`. -/
theorem envOfList_map_eq (vars : List ℕ) (σ : ℕ → Bool) {v : ℕ} (hv : v ∈ vars) :
    envOfList vars (vars.map σ) v = σ v := by
  induction vars with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [List.map_cons, envOfList_cons]; split_ifs with h
    · exact h ▸ rfl
    · exact ih ((List.mem_cons.mp hv).resolve_left h)

/-- Evaluating `envOfList vars vals` on the `i`-th distinct variable recovers `vals[i]`. -/
theorem envOfList_getElem_of_nodup {vars : List ℕ} {vals : List Bool}
    (hnd : vars.Nodup) (hlen : vals.length = vars.length) {i : ℕ} (hi : i < vars.length) :
    envOfList vars vals vars[i] = vals[i] := by
  induction vars generalizing vals i with
  | nil => simp at hi
  | cons x xs ih =>
    cases vals with
    | nil => simp at hlen
    | cons b bs =>
      cases i with
      | zero => simp
      | succ i' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hnd' := List.nodup_cons.mp hnd
        have hne : xs[i'] ≠ x := fun h ↦ hnd'.1 (h ▸ List.getElem_mem hi')
        simp [hne, ih hnd'.2 (Nat.succ.inj (by simpa using hlen)) hi']

/-- Combined assignment using `a` below `a.length` and `envOfList yVars b` at or above it. -/
def combinedEnv (a : List Bool) (yVars : List ℕ) (b : List Bool) (v : ℕ) : Bool :=
  if h : v < a.length then a[v] else envOfList yVars b v

/-- Definitional unfolding of `Formula.combinedEnv`. -/
lemma combinedEnv_def (a : List Bool) (yVars : List ℕ) (b : List Bool) (v : ℕ) :
    combinedEnv a yVars b v = if h : v < a.length then a[v] else envOfList yVars b v := by rfl

/-- Evaluation of `combinedEnv` below `a.length`. -/
@[simp, grind =] lemma combinedEnv_of_lt {a : List Bool} (yVars : List ℕ) (b : List Bool)
    {v : ℕ} (hv : v < a.length) : combinedEnv a yVars b v = a[v] := by simp [combinedEnv_def, hv]

/-- Evaluation of `combinedEnv` at or above `a.length`. -/
@[simp, grind =] lemma combinedEnv_of_le {a : List Bool} (yVars : List ℕ) (b : List Bool)
    {v : ℕ} (hv : a.length ≤ v) : combinedEnv a yVars b v = envOfList yVars b v := by
  simp [combinedEnv_def, Nat.not_lt_of_ge hv]

/-- Evaluating `φ.substPrefix a` under `envOfList yVars b` equals `φ.eval (combinedEnv ...)`. -/
theorem eval_substPrefix_envOfList (a : List Bool) (yVars : List ℕ) (b : List Bool)
    (φ : Formula ℕ) :
    (φ.substPrefix a).eval (envOfList yVars b) = φ.eval (combinedEnv a yVars b) := by
  rw [eval_substPrefix]; rfl

/-- `φ.substPrefix a` is a tautology iff it holds on every `b` matching `yVarsList`. -/
theorem isTautology_substPrefix_iff_forall_envOfList (a : List Bool) (φ : Formula ℕ) :
    (φ.substPrefix a).IsTautology ↔
      ∀ b : List Bool, b.length = (yVarsList a.length φ).length →
        (φ.substPrefix a).eval (envOfList (yVarsList a.length φ) b) = true := by
  rw [isTautology_iff]; refine ⟨fun h b _ ↦ h _, fun h v ↦ ?_⟩
  rw [← h ((yVarsList a.length φ).map v) (by simp)]
  exact eval_congr_vars _ fun _ hx ↦
    (envOfList_map_eq _ v (mem_yVarsList.mpr (mem_vars_substPrefix.mp hx))).symm

/-- `φ.substPrefix a` is a tautology iff `φ` evaluates to `true` under `combinedEnv` for `b`. -/
theorem isTautology_substPrefix_iff_forall_combinedEnv (a : List Bool) (φ : Formula ℕ) :
    (φ.substPrefix a).IsTautology ↔
      ∀ b : List Bool, b.length = (yVarsList a.length φ).length →
        φ.eval (combinedEnv a (yVarsList a.length φ) b) = true := by
  rw [isTautology_substPrefix_iff_forall_envOfList]; simp only [eval_substPrefix_envOfList]

/-- Depth-$3/2$ formulas: union of $\Sigma$-depth-$1$ and $\Pi$-depth-$1$ formulas. -/
def IsDepth32 (φ : Formula α) : Prop := φ.IsSigmaDepthOne ∨ φ.IsPiDepthOne

/-- Definitional unfolding of `Formula.IsDepth32`. -/
lemma isDepth32_def (φ : Formula α) : φ.IsDepth32 = (φ.IsSigmaDepthOne ∨ φ.IsPiDepthOne) := by rfl

/-- Equivalence characterization of `Formula.IsDepth32`. -/
@[simp, grind =] lemma isDepth32_iff {φ : Formula α} :
    φ.IsDepth32 ↔ φ.IsSigmaDepthOne ∨ φ.IsPiDepthOne := Iff.rfl

/-- Every $\Sigma$-depth-$1$ formula belongs to `IsDepth32`. -/
theorem IsSigmaDepthOne.isDepth32 {φ : Formula α} (h : φ.IsSigmaDepthOne) : φ.IsDepth32 :=
  Or.inl h

/-- Every $\Pi$-depth-$1$ formula belongs to `IsDepth32`. -/
theorem IsPiDepthOne.isDepth32 {φ : Formula α} (h : φ.IsPiDepthOne) : φ.IsDepth32 := Or.inr h

/-- `IsDepth32` is preserved under `Formula.mapInput`. -/
theorem IsDepth32.mapInput (f : α → β) {φ : Formula α} (h : φ.IsDepth32) :
    (φ.mapInput f).IsDepth32 :=
  h.elim (fun s ↦ Or.inl (s.mapInput f)) fun p ↦ Or.inr (p.mapInput f)

/-- `IsLiteral` is preserved under partial Boolean substitution `substBool`. -/
theorem IsLiteral.substBool (p : α → Option Bool) {φ : Formula α} (h : φ.IsLiteral) :
    (φ.substBool p).IsLiteral := by
  cases h with
  | bot => exact .bot | top => exact .top
  | compl_bot => exact .compl_bot | compl_top => exact .compl_top
  | var x =>
    rw [substBool_def]; dsimp only
    cases p x with | none => exact .var x | some b => cases b <;> [exact .bot; exact .top]
  | compl_var x =>
    rw [substBool_def]; dsimp only; rw [substBool_def]; dsimp only
    cases p x with
    | none => exact .compl_var x | some b => cases b <;> [exact .compl_bot; exact .compl_top]

/-- `IsWidth3Clause` is preserved under `substBool`. -/
theorem IsWidth3Clause.substBool (p : α → Option Bool) {φ : Formula α}
    (h : φ.IsWidth3Clause) : (φ.substBool p).IsWidth3Clause := by
  cases h with
  | lit h₁ => exact .lit (h₁.substBool p)
  | sup₂ h₁ h₂ => exact .sup₂ (h₁.substBool p) (h₂.substBool p)
  | sup₃ h₁ h₂ h₃ => exact .sup₃ (h₁.substBool p) (h₂.substBool p) (h₃.substBool p)

/-- `IsWidth3Term` is preserved under `substBool`. -/
theorem IsWidth3Term.substBool (p : α → Option Bool) {φ : Formula α} (h : φ.IsWidth3Term) :
    (φ.substBool p).IsWidth3Term := by
  cases h with
  | lit h₁ => exact .lit (h₁.substBool p)
  | inf₂ h₁ h₂ => exact .inf₂ (h₁.substBool p) (h₂.substBool p)
  | inf₃ h₁ h₂ h₃ => exact .inf₃ (h₁.substBool p) (h₂.substBool p) (h₃.substBool p)

/-- `IsPiDepthOne` is preserved under `substBool`. -/
theorem IsPiDepthOne.substBool (p : α → Option Bool) {φ : Formula α} (h : φ.IsPiDepthOne) :
    (φ.substBool p).IsPiDepthOne := by
  induction h with
  | bot => exact .bot | top => exact .top
  | clause hc => exact .clause (hc.substBool p) | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

/-- `IsSigmaDepthOne` is preserved under `substBool`. -/
theorem IsSigmaDepthOne.substBool (p : α → Option Bool) {φ : Formula α}
    (h : φ.IsSigmaDepthOne) : (φ.substBool p).IsSigmaDepthOne := by
  induction h with
  | bot => exact .bot | top => exact .top | term ht => exact .term (ht.substBool p)
  | compl_pi hp => exact .compl_pi (hp.substBool p) | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂

/-- `IsDepth32` is preserved under `substBool`. -/
theorem IsDepth32.substBool (p : α → Option Bool) {φ : Formula α} (h : φ.IsDepth32) :
    (φ.substBool p).IsDepth32 :=
  h.elim (fun s ↦ Or.inl (s.substBool p)) (fun p' ↦ Or.inr (p'.substBool p))

/-- `IsDepth32` is preserved under `Formula.substPrefix`. -/
theorem IsDepth32.substPrefix (a : List Bool) {φ : Formula ℕ} (h : φ.IsDepth32) :
    (φ.substPrefix a).IsDepth32 := h.substBool _

/-- Non-vacuity witness: `Formula ℕ` contains elements inside and outside `IsDepth32`. -/
theorem exists_isDepth32_and_not_isDepth32 :
    ∃ φ₁ φ₂ : Formula ℕ, φ₁.IsDepth32 ∧ ¬ φ₂.IsDepth32 := by
  refine ⟨.var 0, .compl (.compl (.compl (.var 0))), Or.inl (.term (.lit (.var 0))), fun h ↦ ?_⟩
  rcases h with hs | hp
  · cases hs with
    | term ht => cases ht with | lit hl => cases hl
    | compl_pi hp => cases hp with | clause hc => cases hc with | lit hl => cases hl
  · cases hp with | clause hc => cases hc with | lit hl => cases hl

end FormulaHelpers

section PrefixPolishCodec

open Computability

section CodecPolyHelpers
private abbrev idB : List Bool → List Bool := id

private abbrev PT {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ

private lemma ptId {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : PT ea ea id :=
  computableInPolyTime_id ea

private lemma ptK {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ)
    (b : β) : PT ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma ptFst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : PT (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma ptSnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : PT (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma ptLen {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} (hf : PT ea idB f) :
    PT ea unaryUnit (fun x ↦ (f x).length) := hf.comp (computableInPolyTime_length idB)

private lemma ptAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma ptSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma ptMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ptDiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea unaryUnit (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ptMod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea unaryUnit (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ptLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma ptEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PT ea unaryUnit f) (hg : PT ea unaryUnit g) :
    PT ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma ptGetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : PT ea idB f) (hg : PT ea unaryUnit g) :
    PT ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma ptTail {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} (hf : PT ea idB f) :
    PT ea idB (fun x ↦ (f x).tail) := hf.comp computableInPolyTime_list_tail

private lemma ptApp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : PT ea idB f) (hg : PT ea idB g) : PT ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private abbrev ptIte := @ComputableInPolyTime.ite

private def nibbleEq (w : List Bool) (k : ℕ) (c0 c1 c2 c3 : Bool) : Bool :=
  (w.getD (4 * k) false == c0) && (w.getD (4 * k + 1) false == c1) &&
  (w.getD (4 * k + 2) false == c2) && (w.getD (4 * k + 3) false == c3)

private lemma ptNibbleBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {w : α → List Bool}
    {k : α → ℕ} (r : ℕ) (hw : PT ea idB w) (hk : PT ea unaryUnit k) :
    PT ea encodeBool (fun x ↦ (w x).getD (4 * k x + r) false) :=
  ptGetD hw (ptAdd (ptMul (ptK ea unaryUnit 4) hk) (ptK ea unaryUnit r))

private lemma ptNibbleEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {w : α → List Bool}
    {k : α → ℕ} (c0 c1 c2 c3 : Bool) (hw : PT ea idB w) (hk : PT ea unaryUnit k) :
    PT ea encodeBool (fun x ↦ nibbleEq (w x) (k x) c0 c1 c2 c3) :=
  ((((ptNibbleBit 0 hw hk).beq_bool (ptK ea encodeBool c0)).and
    ((ptNibbleBit 1 hw hk).beq_bool (ptK ea encodeBool c1))).and
    ((ptNibbleBit 2 hw hk).beq_bool (ptK ea encodeBool c2))).and
    ((ptNibbleBit 3 hw hk).beq_bool (ptK ea encodeBool c3))
end CodecPolyHelpers

private lemma nibbleEq_append_mid (pre mid suf : List Bool) (hpre : pre.length % 4 = 0)
    {k : ℕ} (hk : 4 * k + 3 < mid.length) (c0 c1 c2 c3 : Bool) :
    nibbleEq (pre ++ mid ++ suf) (pre.length / 4 + k) c0 c1 c2 c3 =
      nibbleEq mid k c0 c1 c2 c3 := by
  have hr : ∀ r ≤ 3, (pre ++ mid ++ suf).getD (4 * (pre.length / 4 + k) + r) false =
      mid.getD (4 * k + r) false := fun r hr ↦ by
    simp only [show 4 * (pre.length / 4 + k) + r = pre.length + (4 * k + r) by omega,
      List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (by omega : pre.length ≤ pre.length + (4 * k + r)),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by omega : 4 * k + r < mid.length)]
  have h0 := hr 0 (by omega); simp only [Nat.add_zero] at h0
  simp only [nibbleEq, h0, hr 1 (by omega), hr 2 (by omega), hr 3 (by omega)]

private lemma iterUnary_range {α : Type} {s₁ s₂ : (α × ℕ) × List Bool → List Bool}
    {i₁ : α → List Bool} {x₁ x₂ : α} {st₀ : List Bool} (j₀ m : ℕ)
    (h0 : iterUnary s₁ i₁ x₁ j₀ = st₀)
    (hstep : ∀ t < m, ∀ st, s₁ ((x₁, j₀ + t), st) = s₂ ((x₂, t), st)) :
    iterUnary s₁ i₁ x₁ (j₀ + m) = iterUnary s₂ (fun _ ↦ st₀) x₂ m := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [← Nat.add_assoc, iterUnary_succ, ih fun t ht ↦ hstep t (by omega), iterUnary_succ,
      hstep m (Nat.lt_succ_self m)]

private lemma iterUnary_r2l_mid {s : (List Bool × ℕ) × List Bool → List Bool}
    {i : List Bool → List Bool}
    (hs : ∀ pre mid suf t st, pre.length % 4 = 0 → suf.length % 4 = 0 → t < mid.length / 4 →
      s ((pre ++ mid ++ suf, suf.length / 4 + t), st) = s ((mid, t), st))
    (pre mid suf : List Bool) (hp : pre.length % 4 = 0) (hsuf : suf.length % 4 = 0) :
    iterUnary s i (pre ++ mid ++ suf) (suf.length / 4 + mid.length / 4) =
      iterUnary s (fun _ ↦ iterUnary s i (pre ++ mid ++ suf) (suf.length / 4))
        mid (mid.length / 4) :=
  iterUnary_range (suf.length / 4) (mid.length / 4) rfl fun t ht st ↦ hs pre mid suf t st hp hsuf ht

private lemma iterUnary_r2l_nil {s : (List Bool × ℕ) × List Bool → List Bool} {st₀ : List Bool}
    (hs : ∀ pre mid suf t st, pre.length % 4 = 0 → suf.length % 4 = 0 → t < mid.length / 4 →
      s ((pre ++ mid ++ suf, suf.length / 4 + t), st) = s ((mid, t), st))
    (pre mid : List Bool) (hp : pre.length % 4 = 0) :
    iterUnary s (fun _ ↦ st₀) (pre ++ mid) (mid.length / 4) =
      iterUnary s (fun _ ↦ st₀) mid (mid.length / 4) := by
  simpa using iterUnary_r2l_mid hs pre mid [] hp rfl (i := fun _ ↦ st₀)

/-- Prefix-free $4$-bit Prefix Polish encoding of `φ : Formula ℕ`. -/
def encodeFormula : Formula ℕ → List Bool
  | .bot => [false, false, false, false] | .top => [false, false, false, true]
  | .var x => [false, true, false, true] ++
      ((natToBitsLSB x).flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false]
  | .compl φ => [false, false, true, false] ++ encodeFormula φ
  | .inf φ₁ φ₂ => [false, false, true, true] ++ encodeFormula φ₁ ++ encodeFormula φ₂
  | .sup φ₁ φ₂ => [false, true, false, false] ++ encodeFormula φ₁ ++ encodeFormula φ₂

/-- Definitional unfolding of `Formula.encodeFormula`. -/
lemma encodeFormula_def (φ : Formula ℕ) : encodeFormula φ = match φ with
    | .bot => [false, false, false, false] | .top => [false, false, false, true]
    | .var x => [false, true, false, true] ++
        ((natToBitsLSB x).flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false]
    | .compl φ₁ => [false, false, true, false] ++ encodeFormula φ₁
    | .inf φ₁ φ₂ => [false, false, true, true] ++ encodeFormula φ₁ ++ encodeFormula φ₂
    | .sup φ₁ φ₂ => [false, true, false, false] ++ encodeFormula φ₁ ++ encodeFormula φ₂ := by
  cases φ <;> rfl

/-- `encodeFormula` of `.bot`. -/
@[simp, grind =] lemma encodeFormula_bot :
    encodeFormula .bot = [false, false, false, false] := by rfl

/-- `encodeFormula` of `.top`. -/
@[simp, grind =] lemma encodeFormula_top :
    encodeFormula .top = [false, false, false, true] := by rfl

/-- `encodeFormula` of `.var x`. -/
@[simp, grind =] lemma encodeFormula_var (x : ℕ) : encodeFormula (.var x) =
    [false, true, false, true] ++ ((natToBitsLSB x).flatMap fun b ↦ [false, true, true, b]) ++
      [true, false, false, false] := by rfl

/-- `encodeFormula` of `.compl φ`. -/
@[simp, grind =] lemma encodeFormula_compl (φ : Formula ℕ) :
    encodeFormula φ.compl = [false, false, true, false] ++ encodeFormula φ := by rfl

/-- `encodeFormula` of `.inf φ₁ φ₂`. -/
@[simp, grind =] lemma encodeFormula_inf (φ₁ φ₂ : Formula ℕ) : encodeFormula (φ₁.inf φ₂) =
    [false, false, true, true] ++ encodeFormula φ₁ ++ encodeFormula φ₂ := by rfl

/-- `encodeFormula` of `.sup φ₁ φ₂`. -/
@[simp, grind =] lemma encodeFormula_sup (φ₁ φ₂ : Formula ℕ) : encodeFormula (φ₁.sup φ₂) =
    [false, true, false, false] ++ encodeFormula φ₁ ++ encodeFormula φ₂ := by rfl

/-- Every `encodeFormula φ` has bit length divisible by `4`. -/
@[simp, grind =] theorem length_encodeFormula_mod_four (φ : Formula ℕ) :
    (encodeFormula φ).length % 4 = 0 := by induction φ <;> simp [*] <;> omega

/-- Every `encodeFormula φ` has bit length at least `4`. -/
theorem four_le_length_encodeFormula (φ : Formula ℕ) : 4 ≤ (encodeFormula φ).length := by
  cases φ <;> simp

/-- Length of `encodeFormula φ` is bounded linearly by `φ.gateSize`, `φ.leafSize`, and `B`. -/
theorem length_encodeFormula_le (φ : Formula ℕ) {B : ℕ}
    (hB : ∀ x ∈ φ.vars, (natToBitsLSB x).length ≤ B) :
    (encodeFormula φ).length ≤ 4 * φ.gateSize + (8 + 4 * B) * φ.leafSize := by
  induction φ with
  | bot | top => simp; omega
  | var x => have := hB x (by simp); simp; omega
  | compl _ ih => have := ih fun x hx ↦ hB x (by simpa using hx); simp; omega
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ =>
    have := ih₁ fun x hx ↦ hB x (by simp [hx]); have := ih₂ fun x hx ↦ hB x (by simp [hx])
    simp only [encodeFormula_inf, encodeFormula_sup, List.length_append, List.length_cons,
      List.length_nil, gateSize_inf, gateSize_sup, leafSize_inf, leafSize_sup]
    rw [Nat.mul_add (8 + 4 * B)]; omega

/-- Prefix decoder for canonical variable bit-frames in `encodeFormula (.var x)`. -/
def decodeVarBits : List Bool → Option (List Bool × List Bool)
  | true :: false :: false :: false :: tl => some ([], tl)
  | false :: true :: true :: b :: tl =>
    (decodeVarBits tl).bind fun p ↦ if !p.1.isEmpty || b then some (b :: p.1, p.2) else none
  | _ => none

/-- Definitional unfolding of `Formula.decodeVarBits`. -/
lemma decodeVarBits_def (L : List Bool) : decodeVarBits L = match L with
    | true :: false :: false :: false :: tl => some ([], tl)
    | false :: true :: true :: b :: tl =>
      (decodeVarBits tl).bind fun p ↦ if !p.1.isEmpty || b then some (b :: p.1, p.2) else none
    | _ => none := by rcases L with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, tl⟩⟩⟩⟩ <;> rfl

/-- Bounded-fuel prefix decoder for the $4$-bit Prefix Polish formula encoding. -/
def decodeFormulaPrefix : ℕ → List Bool → Option (Formula ℕ × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: false :: false :: tl => some (.bot, tl)
  | _ + 1, false :: false :: false :: true :: tl => some (.top, tl)
  | k + 1, false :: false :: true :: false :: tl =>
    (decodeFormulaPrefix k tl).map fun p ↦ (.compl p.1, p.2)
  | k + 1, false :: false :: true :: true :: tl => (decodeFormulaPrefix k tl).bind fun p₁ ↦
      (decodeFormulaPrefix k p₁.2).map fun p₂ ↦ (.inf p₁.1 p₂.1, p₂.2)
  | k + 1, false :: true :: false :: false :: tl => (decodeFormulaPrefix k tl).bind fun p₁ ↦
      (decodeFormulaPrefix k p₁.2).map fun p₂ ↦ (.sup p₁.1 p₂.1, p₂.2)
  | _ + 1, false :: true :: false :: true :: tl =>
    (decodeVarBits tl).map fun p ↦ (.var (bitsToNat p.1), p.2)
  | _ + 1, _ => none

/-- Definitional unfolding of `Formula.decodeFormulaPrefix`. -/
lemma decodeFormulaPrefix_def (k : ℕ) (L : List Bool) : decodeFormulaPrefix k L = match k, L with
    | 0, _ => none
    | _ + 1, false :: false :: false :: false :: tl => some (.bot, tl)
    | _ + 1, false :: false :: false :: true :: tl => some (.top, tl)
    | k' + 1, false :: false :: true :: false :: tl =>
      (decodeFormulaPrefix k' tl).map fun p ↦ (.compl p.1, p.2)
    | k' + 1, false :: false :: true :: true :: tl => (decodeFormulaPrefix k' tl).bind fun p₁ ↦
        (decodeFormulaPrefix k' p₁.2).map fun p₂ ↦ (.inf p₁.1 p₂.1, p₂.2)
    | k' + 1, false :: true :: false :: false :: tl => (decodeFormulaPrefix k' tl).bind fun p₁ ↦
        (decodeFormulaPrefix k' p₁.2).map fun p₂ ↦ (.sup p₁.1 p₂.1, p₂.2)
    | _ + 1, false :: true :: false :: true :: tl =>
      (decodeVarBits tl).map fun p ↦ (.var (bitsToNat p.1), p.2)
    | _ + 1, _ => none := by
  cases k with
  | zero => rfl
  | succ _ => rcases L with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, tl⟩⟩⟩⟩ <;> rfl

/-- Left-inverse decoder for the $4$-bit Prefix Polish encoding `encodeFormula`. -/
def decodeFormula (L : List Bool) : Option (Formula ℕ) :=
  match decodeFormulaPrefix L.length L with | some (φ, []) => some φ | _ => none

/-- Definitional unfolding of `Formula.decodeFormula`. -/
lemma decodeFormula_def (L : List Bool) : decodeFormula L =
    match decodeFormulaPrefix L.length L with | some (φ, []) => some φ | _ => none := by rfl

private lemma decodeVarBits_complete (bs rem : List Bool)
    (hbs : bs = [] ∨ bs.getLast? = some true) :
    decodeVarBits ((bs.flatMap fun b ↦ [false, true, true, b]) ++
      (true :: false :: false :: false :: rem)) = some (bs, rem) := by
  induction bs with
  | nil => rfl
  | cons b bs' ih =>
    obtain ⟨hcan, hnil⟩ := canonical_cons hbs
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [decodeVarBits, ih hcan, Option.bind_some]
    cases bs' with | cons _ _ => simp | nil => simp [hnil rfl]

private lemma decodeVarBits_sound (rest bs rem : List Bool)
    (h : decodeVarBits rest = some (bs, rem)) :
    (bs = [] ∨ bs.getLast? = some true) ∧ rest =
      (bs.flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false] ++ rem := by
  induction hlen : rest.length using Nat.strongRecOn generalizing rest bs rem with
  | ind _ ih =>
    rcases rest with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, tl⟩⟩⟩⟩
    · rw [decodeVarBits_def] at h; simp at h
    · rw [decodeVarBits_def] at h; simp at h
    · rw [decodeVarBits_def] at h; simp at h
    · rw [decodeVarBits_def] at h; simp at h
    rw [decodeVarBits_def] at h
    cases a0 <;> cases a1 <;> cases a2
    case false.true.true =>
      simp only [Option.bind_eq_some_iff] at h
      rcases h with ⟨p, hdv, hite⟩; split_ifs at hite
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hite)
      obtain ⟨hp1, hp2⟩ := ih tl.length (by simp [← hlen]; omega) tl p.1 p.2 hdv rfl
      refine ⟨Or.inr ?_, by simp [hp2]⟩
      cases hp : p.1 with
      | nil => cases a3 <;> simp_all
      | cons _ _ =>
        rw [List.getLast?_cons_of_ne_nil (by simp)]
        rcases hp1 with h0 | hl <;> [cases hp ▸ h0; exact hp ▸ hl]
    case true.false.false =>
      cases a3 with
      | true => simp at h
      | false => obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h); exact ⟨Or.inl rfl, rfl⟩
    all_goals simp at h

private lemma decodeFormulaPrefix_complete (φ : Formula ℕ) (rem : List Bool) (k : ℕ)
    (hk : (encodeFormula φ).length ≤ k) :
    decodeFormulaPrefix k (encodeFormula φ ++ rem) = some (φ, rem) := by
  induction φ generalizing rem k with
  | bot => cases k with | zero => simp at hk | succ _ => rfl
  | top => cases k with | zero => simp at hk | succ _ => rfl
  | var x =>
    cases k with
    | zero => simp at hk
    | succ _ =>
      simp [encodeFormula_var, List.append_assoc, decodeFormulaPrefix,
        decodeVarBits_complete (natToBitsLSB x) rem (natToBitsLSB_canonical x)]
  | compl _ ih =>
    cases k with
    | zero => simp at hk
    | succ k' => simp [encodeFormula_compl, decodeFormulaPrefix, ih rem k' (by simp at hk; omega)]
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp [encodeFormula_inf, encodeFormula_sup, List.append_assoc, decodeFormulaPrefix,
        ih₁ (encodeFormula _ ++ rem) k' (by simp at hk; omega), ih₂ rem k' (by simp at hk; omega)]

private lemma decodeFormulaPrefix_sound (k : ℕ) (rest : List Bool) (φ : Formula ℕ)
    (rem : List Bool) (h : decodeFormulaPrefix k rest = some (φ, rem)) :
    rest = encodeFormula φ ++ rem := by
  induction k generalizing rest φ rem with
  | zero => cases h
  | succ k ih =>
    rcases rest with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, tl⟩⟩⟩⟩
    any_goals (rw [decodeFormulaPrefix_def] at h; simp at h)
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3
    case false.false.false.false | false.false.false.true =>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h); rfl
    case false.false.true.false =>
      simp only [decodeFormulaPrefix, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨φ₁, r₁⟩, hdp, hpair⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
      rw [ih tl φ₁ r₁ hdp]; rfl
    case false.false.true.true | false.true.false.false =>
      simp only [decodeFormulaPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨φ₁, r₁⟩, h₁, ⟨φ₂, r₂⟩, h₂, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
      rw [ih tl φ₁ r₁ h₁, ih r₁ φ₂ r₂ h₂]; simp [List.append_assoc]
    case false.true.false.true =>
      simp only [decodeFormulaPrefix, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨bs, r⟩, hdv, hpair⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
      obtain ⟨hcan, htl⟩ := decodeVarBits_sound tl bs r hdv
      rw [htl, encodeFormula_var, natToBitsLSB_bitsToNat_of_canonical hcan]
      simp [List.append_assoc]
    all_goals (rw [decodeFormulaPrefix_def] at h; simp at h)

/-- `decodeFormula` is a left inverse to `encodeFormula`. -/
@[simp, grind =] theorem decodeFormula_encodeFormula (φ : Formula ℕ) :
    decodeFormula (encodeFormula φ) = some φ := by
  rw [decodeFormula_def]
  have h := decodeFormulaPrefix_complete φ [] (encodeFormula φ).length le_rfl
  rw [List.append_nil] at h; rw [h]

/-- `decodeFormula L = some φ` holds if and only if `L = encodeFormula φ`. -/
theorem decodeFormula_eq_some_iff {L : List Bool} {φ : Formula ℕ} :
    decodeFormula L = some φ ↔ L = encodeFormula φ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact decodeFormula_encodeFormula φ⟩
  rw [decodeFormula_def] at h; cases hdp : decodeFormulaPrefix L.length L with
  | none => simp [hdp] at h
  | some p =>
    rcases p with ⟨ψ, tl⟩; cases tl with
    | nil =>
      simp only [hdp, Option.some.injEq] at h; subst h
      simpa using decodeFormulaPrefix_sound L.length L ψ [] hdp
    | cons _ _ => simp [hdp] at h

/-- `encodeFormula` is injective. -/
theorem encodeFormula_injective : Function.Injective encodeFormula := fun _ _ h ↦ by
  have := congrArg decodeFormula h; simpa using this

/-- `encodeFormula` is prefix-free: equal appended strings imply equal formulas and suffixes. -/
theorem encodeFormula_append_inj {φ ψ : Formula ℕ} {r₁ r₂ : List Bool}
    (h : encodeFormula φ ++ r₁ = encodeFormula ψ ++ r₂) : φ = ψ ∧ r₁ = r₂ := by
  have h1 := decodeFormulaPrefix_complete φ r₁ (encodeFormula φ ++ r₁).length (by simp)
  have h2 := decodeFormulaPrefix_complete ψ r₂ (encodeFormula φ ++ r₁).length (by rw [h]; simp)
  rw [← h, h1] at h2; exact Prod.ext_iff.mp (Option.some.inj h2)

private def wfStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let k := p.1.1.length / 4 - 1 - p.1.2; let s := p.2; let F := [false, false, false]
  if !(s.getD 0 false) then F else if s.getD 1 false then
    if nibbleEq p.1.1 k false true true false then
      if s.getD 2 false then F else [true, true, false] ++ s.drop 3
    else if nibbleEq p.1.1 k false true true true then [true, true, false] ++ s.drop 3
    else if nibbleEq p.1.1 k false true false true then [true, false, false, true] ++ s.drop 3
    else F
  else if nibbleEq p.1.1 k false false false false || nibbleEq p.1.1 k false false false true then
    [true, false, false, true] ++ s.drop 3
  else if nibbleEq p.1.1 k false false true false then if decide (4 ≤ s.length) then s else F
  else if nibbleEq p.1.1 k false false true true || nibbleEq p.1.1 k false true false false then
    if decide (5 ≤ s.length) then [true, false, false] ++ s.drop 4 else F
  else if nibbleEq p.1.1 k true false false false then [true, true, true] ++ s.drop 3 else F

/-- Recognizes valid $4$-bit Prefix Polish encodings `encodeFormula φ`. -/
def isWellFormedFormulaBits (w : List Bool) : Bool :=
  let r := iterUnary wfStep (fun _ ↦ [true, false, false]) w (w.length / 4)
  decide (w.length % 4 = 0) && r.getD 0 false && !(r.getD 1 false) && decide (r.length = 4)

/-- Definitional unfolding of `Formula.isWellFormedFormulaBits`. -/
lemma isWellFormedFormulaBits_def (w : List Bool) :
    isWellFormedFormulaBits w =
      let step : (List Bool × ℕ) × List Bool → List Bool := fun p ↦
        let k := p.1.1.length / 4 - 1 - p.1.2; let s := p.2; let F := [false, false, false]
        let n a b c d := (p.1.1.getD (4 * k) false == a) &&
          (p.1.1.getD (4 * k + 1) false == b) && (p.1.1.getD (4 * k + 2) false == c) &&
          (p.1.1.getD (4 * k + 3) false == d)
        if !(s.getD 0 false) then F else if s.getD 1 false then
          if n false true true false then
            if s.getD 2 false then F else [true, true, false] ++ s.drop 3
          else if n false true true true then [true, true, false] ++ s.drop 3
          else if n false true false true then [true, false, false, true] ++ s.drop 3 else F
        else if n false false false false || n false false false true then
          [true, false, false, true] ++ s.drop 3
        else if n false false true false then if decide (4 ≤ s.length) then s else F
        else if n false false true true || n false true false false then
          if decide (5 ≤ s.length) then [true, false, false] ++ s.drop 4 else F
        else if n true false false false then [true, true, true] ++ s.drop 3 else F
      let r := iterUnary step (fun _ ↦ [true, false, false]) w (w.length / 4)
      decide (w.length % 4 = 0) && r.getD 0 false && !(r.getD 1 false) &&
        decide (r.length = 4) := by rfl

private lemma drop_four_mul {w : List Bool} {m : ℕ} (hm : m + 4 ≤ w.length) :
    w.drop m = [w.getD m false, w.getD (m + 1) false, w.getD (m + 2) false,
      w.getD (m + 3) false] ++ w.drop (m + 4) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp [List.getD_eq_getElem?_getD, show m < w.length by omega, show m + 1 < w.length by omega,
    show m + 2 < w.length by omega, show m + 3 < w.length by omega]

private lemma wfStep_local (pre mid suf : List Bool) (t : ℕ) (st : List Bool)
    (hp : pre.length % 4 = 0) (hs : suf.length % 4 = 0) (ht : t < mid.length / 4) :
    wfStep ((pre ++ mid ++ suf, suf.length / 4 + t), st) = wfStep ((mid, t), st) := by
  have hk : (pre ++ mid ++ suf).length / 4 - 1 - (suf.length / 4 + t) =
      pre.length / 4 + (mid.length / 4 - 1 - t) := by simp only [List.length_append]; omega
  have hlt : 4 * (mid.length / 4 - 1 - t) + 3 < mid.length := by omega
  dsimp only [wfStep]; rw [hk, nibbleEq_append_mid pre mid suf hp hlt]
  simp only [nibbleEq_append_mid pre mid suf hp hlt]

private lemma wfStep_head (fr suf st : List Bool) (hfr : fr.length = 4) (hs : suf.length % 4 = 0) :
    wfStep ((fr ++ suf, suf.length / 4), st) = wfStep ((fr, 0), st) := by
  simpa using wfStep_local [] fr suf 0 st rfl hs (by simp [hfr])

private lemma wfStep_varBits (bs stk : List Bool) (hbs : bs = [] ∨ bs.getLast? = some true) :
    iterUnary wfStep (fun _ ↦ [true, false, false] ++ stk)
      ((bs.flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false])
      (1 + bs.length) = [true, true, bs.isEmpty] ++ stk := by
  induction bs with
  | nil => simp [wfStep, nibbleEq]
  | cons b bs' ih =>
    obtain ⟨hcan, hnil⟩ := canonical_cons hbs
    let fr := [false, true, true, b]
    let mid := (bs'.flatMap fun c ↦ [false, true, true, c]) ++ [true, false, false, false]
    have h1 : iterUnary wfStep (fun _ ↦ [true, false, false] ++ stk) (fr ++ mid)
        (mid.length / 4) = [true, true, bs'.isEmpty] ++ stk := by
      rw [iterUnary_r2l_nil wfStep_local fr mid (by simp [fr]),
        show mid.length / 4 = 1 + bs'.length by simp [mid]; omega]; exact ih hcan
    rw [show ((b :: bs').flatMap fun c ↦ [false, true, true, c]) ++ [true, false, false, false] =
        fr ++ mid by simp [fr, mid],
      List.length_cons, show 1 + (bs'.length + 1) = mid.length / 4 + 1 by simp [mid]; omega,
      iterUnary_succ, h1, wfStep_head fr mid _ rfl (by simp [mid])]
    cases bs' <;> [simp [hnil rfl, wfStep, nibbleEq, fr]; cases b <;> simp [wfStep, nibbleEq, fr]]

private lemma wfStep_formula (φ : Formula ℕ) (stk : List Bool) :
    iterUnary wfStep (fun _ ↦ [true, false, false] ++ stk) (encodeFormula φ)
      ((encodeFormula φ).length / 4) = [true, false, false, true] ++ stk := by
  induction φ generalizing stk with
  | bot => simp [encodeFormula_bot, wfStep, nibbleEq]
  | top => simp [encodeFormula_top, wfStep, nibbleEq]
  | var x =>
    let bs := natToBitsLSB x
    let mid := (bs.flatMap fun b ↦ [false, true, true, b]) ++ [true, false, false, false]
    have h1 : iterUnary wfStep (fun _ ↦ [true, false, false] ++ stk)
        ([false, true, false, true] ++ mid) (mid.length / 4) =
        [true, true, bs.isEmpty] ++ stk := by
      rw [iterUnary_r2l_nil wfStep_local _ mid rfl,
        show mid.length / 4 = 1 + bs.length by simp [mid]; omega]
      exact wfStep_varBits bs stk (natToBitsLSB_canonical x)
    rw [encodeFormula_var, show [false, true, false, true] ++ (bs.flatMap fun b ↦
        [false, true, true, b]) ++ [true, false, false, false] = [false, true, false, true] ++ mid
        by simp [mid, bs],
      show ([false, true, false, true] ++ mid).length / 4 = mid.length / 4 + 1 by simp; omega,
      iterUnary_succ, h1, wfStep_head [false, true, false, true] mid _ rfl (by simp [mid])]
    cases bs.isEmpty <;> simp [wfStep, nibbleEq]
  | compl φ₁ ih =>
    have h1 : iterUnary wfStep (fun _ ↦ [true, false, false] ++ stk)
        ([false, false, true, false] ++ encodeFormula φ₁) ((encodeFormula φ₁).length / 4) =
        [true, false, false, true] ++ stk := by
      rw [iterUnary_r2l_nil wfStep_local _ (encodeFormula φ₁) rfl]; exact ih stk
    rw [encodeFormula_compl, show ([false, false, true, false] ++ encodeFormula φ₁).length / 4 =
        (encodeFormula φ₁).length / 4 + 1 by simp; omega, iterUnary_succ, h1,
      wfStep_head [false, false, true, false] _ _ rfl (length_encodeFormula_mod_four φ₁)]
    simp [wfStep, nibbleEq]
  | inf φ₁ φ₂ ih₁ ih₂ | sup φ₁ φ₂ ih₁ ih₂ =>
    have hbin : ∀ op : List Bool, op.length = 4 →
        wfStep ((op, 0), [true, false, false, true, true] ++ stk) =
          [true, false, false, true] ++ stk →
        iterUnary wfStep (fun _ ↦ [true, false, false] ++ stk)
          (op ++ encodeFormula φ₁ ++ encodeFormula φ₂)
          ((op ++ encodeFormula φ₁ ++ encodeFormula φ₂).length / 4) =
          [true, false, false, true] ++ stk := fun op hop hstep ↦ by
      have hm₁ := length_encodeFormula_mod_four φ₁; have hm₂ := length_encodeFormula_mod_four φ₂
      have h2 : iterUnary wfStep (fun _ ↦ [true, false, false] ++ stk)
          (op ++ encodeFormula φ₁ ++ encodeFormula φ₂) ((encodeFormula φ₂).length / 4) =
          [true, false, false, true] ++ stk := by
        rw [iterUnary_r2l_nil wfStep_local (op ++ encodeFormula φ₁) _ (by simp [hop])]
        exact ih₂ stk
      have h1 := iterUnary_r2l_mid wfStep_local op (encodeFormula φ₁) (encodeFormula φ₂)
        (by simp [hop]) hm₂ (i := fun _ ↦ [true, false, false] ++ stk)
      rw [h2] at h1
      rw [show (op ++ encodeFormula φ₁ ++ encodeFormula φ₂).length / 4 =
          (encodeFormula φ₂).length / 4 + (encodeFormula φ₁).length / 4 + 1 by simp [hop]; omega,
        iterUnary_succ, h1.trans (ih₁ (true :: stk)), List.append_assoc,
        show (encodeFormula φ₂).length / 4 + (encodeFormula φ₁).length / 4 =
          (encodeFormula φ₁ ++ encodeFormula φ₂).length / 4 by simp; omega,
        wfStep_head op _ _ hop (by simp; omega)]
      exact hstep
    first
    | exact encodeFormula_inf φ₁ φ₂ ▸ hbin [false, false, true, true] rfl
        (by simp [wfStep, nibbleEq])
    | exact encodeFormula_sup φ₁ φ₂ ▸ hbin [false, true, false, false] rfl
        (by simp [wfStep, nibbleEq])

/-- Every `encodeFormula φ` satisfies `isWellFormedFormulaBits`. -/
@[simp, grind =] theorem isWellFormedFormulaBits_encodeFormula (φ : Formula ℕ) :
    isWellFormedFormulaBits (encodeFormula φ) = true := by
  have h := wfStep_formula φ []; simp only [List.append_nil] at h
  simp [isWellFormedFormulaBits, length_encodeFormula_mod_four, h]

private lemma wfStep_sound (w : List Bool) (hw : w.length % 4 = 0) (j : ℕ) (hj : j ≤ w.length / 4)
    (hok : (iterUnary wfStep (fun _ ↦ [true, false, false]) w j).getD 0 false = true) :
    ∃ Fs : List (Formula ℕ),
      (iterUnary wfStep (fun _ ↦ [true, false, false]) w j =
          [true, false, false] ++ List.replicate Fs.length true ∧
        w.drop (4 * (w.length / 4 - j)) = Fs.flatMap encodeFormula) ∨
      (∃ (bs : List Bool) (fstV : Bool), (if fstV then bs = [] else bs.getLast? = some true) ∧
        iterUnary wfStep (fun _ ↦ [true, false, false]) w j =
          [true, true, fstV] ++ List.replicate Fs.length true ∧
        w.drop (4 * (w.length / 4 - j)) = (bs.flatMap fun b ↦ [false, true, true, b]) ++
          [true, false, false, false] ++ Fs.flatMap encodeFormula) := by
  induction j with
  | zero =>
    exact ⟨[], Or.inl ⟨by rw [iterUnary_zero]; rfl,
      by simp [show w.length ≤ 4 * (w.length / 4) by omega]⟩⟩
  | succ j ih =>
    rw [iterUnary_succ] at hok ⊢
    have hokPrev : (iterUnary wfStep (fun _ ↦ [true, false, false]) w j).getD 0 false = true := by
      by_contra h0
      simp [wfStep, show (iterUnary wfStep (fun _ ↦ [true, false, false]) w j)[0]?.getD false =
        false from by simpa [List.getD_eq_getElem?_getD] using h0] at hok
    let k := w.length / 4 - 1 - j
    have hdrop : w.drop (4 * (w.length / 4 - (j + 1))) = [w[4 * k]?.getD false,
        w[4 * k + 1]?.getD false, w[4 * k + 2]?.getD false, w[4 * k + 3]?.getD false] ++
        w.drop (4 * (w.length / 4 - j)) := by
      rw [show 4 * (w.length / 4 - (j + 1)) = 4 * k by omega,
        show 4 * (w.length / 4 - j) = 4 * k + 4 by omega]
      simpa only [List.getD_eq_getElem?_getD] using drop_four_mul (w := w) (m := 4 * k) (by omega)
    dsimp only [k] at hdrop
    rcases ih (by omega) hokPrev with ⟨Fs, ⟨hL, hsuf⟩ | ⟨bs, fstV, hcan, hL, hsuf⟩⟩
    · cases b0 : w[4 * (w.length / 4 - 1 - j)]?.getD false <;>
        cases b1 : w[4 * (w.length / 4 - 1 - j) + 1]?.getD false <;>
        cases b2 : w[4 * (w.length / 4 - 1 - j) + 2]?.getD false <;>
        cases b3 : w[4 * (w.length / 4 - 1 - j) + 3]?.getD false
      case false.false.false.false =>
        exact ⟨.bot :: Fs, Or.inl ⟨by simp [wfStep, hL, nibbleEq,
          b0, b1, b2, b3, List.replicate_succ], by rw [hdrop, hsuf, b0, b1, b2, b3]; rfl⟩⟩
      case false.false.false.true =>
        exact ⟨.top :: Fs, Or.inl ⟨by simp [wfStep, hL, nibbleEq,
          b0, b1, b2, b3, List.replicate_succ], by rw [hdrop, hsuf, b0, b1, b2, b3]; rfl⟩⟩
      case false.false.true.false =>
        cases Fs with
        | nil => simp [wfStep, hL, nibbleEq, b0, b1, b2, b3] at hok
        | cons φ Fs' =>
          exact ⟨φ.compl :: Fs', Or.inl ⟨by simp [wfStep, hL, nibbleEq, b0, b1,
            b2, b3, List.replicate_succ], by rw [hdrop, hsuf, b0, b1, b2, b3]; rfl⟩⟩
      case false.false.true.true =>
        rcases Fs with _ | ⟨φ₁, _ | ⟨φ₂, Fs''⟩⟩
        · simp [wfStep, hL, nibbleEq, b0, b1, b2, b3] at hok
        · simp [wfStep, hL, nibbleEq, b0, b1, b2, b3] at hok
        · exact ⟨φ₁.inf φ₂ :: Fs'', Or.inl ⟨by
            simp [wfStep, hL, nibbleEq, b0, b1, b2, b3, List.replicate_succ],
            by rw [hdrop, hsuf, b0, b1, b2, b3]; simp [List.append_assoc]⟩⟩
      case false.true.false.false =>
        rcases Fs with _ | ⟨φ₁, _ | ⟨φ₂, Fs''⟩⟩
        · simp [wfStep, hL, nibbleEq, b0, b1, b2, b3] at hok
        · simp [wfStep, hL, nibbleEq, b0, b1, b2, b3] at hok
        · exact ⟨φ₁.sup φ₂ :: Fs'', Or.inl ⟨by
            simp [wfStep, hL, nibbleEq, b0, b1, b2, b3, List.replicate_succ],
            by rw [hdrop, hsuf, b0, b1, b2, b3]; simp [List.append_assoc]⟩⟩
      case true.false.false.false =>
        exact ⟨Fs, Or.inr ⟨[], true, rfl, by simp [wfStep, hL,
          nibbleEq, b0, b1, b2, b3], by rw [hdrop, hsuf, b0, b1, b2, b3]; rfl⟩⟩
      all_goals (simp [wfStep, hL, nibbleEq] at hok; simp_all)
    · cases b0 : w[4 * (w.length / 4 - 1 - j)]?.getD false <;>
        cases b1 : w[4 * (w.length / 4 - 1 - j) + 1]?.getD false <;>
        cases b2 : w[4 * (w.length / 4 - 1 - j) + 2]?.getD false <;>
        cases b3 : w[4 * (w.length / 4 - 1 - j) + 3]?.getD false
      case false.true.true.false =>
        obtain rfl : fstV = false := by
          cases fstV <;> [rfl; simp [wfStep, hL, nibbleEq, b0, b1, b2, b3] at hok]
        have hgl : (false :: bs).getLast? = some true := by
          cases bs with
          | nil => simp at hcan
          | cons _ _ => rwa [List.getLast?_cons_of_ne_nil (by simp)]
        exact ⟨Fs, Or.inr ⟨false :: bs, false, hgl, by simp [wfStep, hL, nibbleEq, b0, b1, b2,
          b3], by rw [hdrop, hsuf, b0, b1, b2, b3]; simp [List.append_assoc]⟩⟩
      case false.true.true.true =>
        have hgl : (true :: bs).getLast? = some true := by
          cases fstV with
          | true => subst hcan; rfl
          | false =>
            cases bs with
            | nil => simp at hcan
            | cons _ _ => rwa [List.getLast?_cons_of_ne_nil (by simp)]
        exact ⟨Fs, Or.inr ⟨true :: bs, false, hgl, by simp [wfStep, hL, nibbleEq, b0, b1, b2,
          b3], by rw [hdrop, hsuf, b0, b1, b2, b3]; simp [List.append_assoc]⟩⟩
      case false.true.false.true =>
        have hcan' : bs = [] ∨ bs.getLast? = some true := by
          cases fstV <;> [exact Or.inr hcan; exact Or.inl hcan]
        exact ⟨.var (bitsToNat bs) :: Fs, Or.inl ⟨by simp [wfStep, hL, nibbleEq, b0, b1, b2,
          b3, List.replicate_succ], by rw [hdrop, hsuf, b0, b1, b2, b3]; simp [encodeFormula_var,
          natToBitsLSB_bitsToNat_of_canonical hcan', List.append_assoc]⟩⟩
      all_goals (simp [wfStep, hL, nibbleEq] at hok; simp_all)

/-- `isWellFormedFormulaBits w = true` iff `w = encodeFormula φ` for some `φ : Formula ℕ`. -/
theorem isWellFormedFormulaBits_iff {w : List Bool} :
    isWellFormedFormulaBits w = true ↔ ∃ φ : Formula ℕ, w = encodeFormula φ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨φ, rfl⟩; exact isWellFormedFormulaBits_encodeFormula φ⟩
  rw [isWellFormedFormulaBits] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hw4, hok⟩, hinV⟩, hlen⟩ := h
  rcases wfStep_sound w hw4 (w.length / 4) le_rfl hok with ⟨Fs, ⟨hL, hsuf⟩ | ⟨_, _, _, hL, _⟩⟩
  · have hFlen : Fs.length = 1 := by
      have := congrArg List.length hL; rw [hlen] at this; simp at this; omega
    rcases Fs with _ | ⟨φ, _ | _⟩ <;> simp at hFlen
    exact ⟨φ, by simpa [show w.length / 4 - w.length / 4 = 0 by omega] using hsuf⟩
  · rw [hL] at hinV; simp at hinV

/-- `isWellFormedFormulaBits` is computable in polynomial time. -/
theorem computableInPolyTime_isWellFormedFormulaBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isWellFormedFormulaBits := by
  let encS := encodeProdList (encodeProdList idB unaryUnit) idB
  have hw : PT encS idB (fun p ↦ p.1.1) := ptFst.comp ptFst
  have hk : PT encS unaryUnit (fun p ↦ p.1.1.length / 4 - 1 - p.1.2) :=
    ptSub (ptSub (ptDiv (ptLen hw) (ptK encS unaryUnit 4)) (ptK encS unaryUnit 1))
      (ptFst.comp ptSnd)
  have hok := ptGetD ptSnd (ptK encS unaryUnit 0)
  have hinV := ptGetD ptSnd (ptK encS unaryUnit 1)
  have hfstV := ptGetD ptSnd (ptK encS unaryUnit 2)
  have hstk : PT encS idB (fun p ↦ p.2.drop 3) :=
    (ptTail (ptTail (ptTail ptSnd))).of_eq fun p ↦ by simp [← List.drop_one]
  have hF := ptK encS idB [false, false, false]
  have hPush := ptApp (ptK encS idB [true, false, false, true]) hstk
  have hInVTrue := ptApp (ptK encS idB [true, true, false]) hstk
  have hV := ptIte (ptNibbleEq false true true false hw hk) (ptIte hfstV hF hInVTrue)
    (ptIte (ptNibbleEq false true true true hw hk) hInVTrue
      (ptIte (ptNibbleEq false true false true hw hk) hPush hF))
  have hBin := (ptNibbleEq false false true true hw hk).or (ptNibbleEq false true false false hw hk)
  have hNotV := ptIte
    ((ptNibbleEq false false false false hw hk).or (ptNibbleEq false false false true hw hk))
    hPush (ptIte (ptNibbleEq false false true false hw hk)
      (ptIte (ptLe (ptK encS unaryUnit 4) (ptLen ptSnd)) ptSnd hF)
      (ptIte hBin (ptIte (ptLe (ptK encS unaryUnit 5) (ptLen ptSnd))
        (ptApp (ptK encS idB [true, false, false]) (ptTail hstk)) hF)
        (ptIte (ptNibbleEq true false false false hw hk)
          (ptApp (ptK encS idB [true, true, true]) hstk) hF)))
  have hstep : PT encS idB wfStep :=
    (ptIte hok.not hF (ptIte hinV hV hNotV)).of_eq fun p ↦ by simp [wfStep, List.tail_drop]
  have hres := (ptDiv (ptLen (ptId idB)) (ptK idB unaryUnit 4)).iterate_unary
    (ptK idB idB [true, false, false]) hstep (Polynomial.X + Polynomial.C 3) fun w j hj ↦ by
      have hb : (iterUnary wfStep (fun _ ↦ [true, false, false]) w j).length ≤ j + 3 := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [iterUnary_succ]; dsimp only [wfStep]; split_ifs <;> (try simp) <;> omega
      exact hb.trans (by simp only [id_eq, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C] at hj ⊢; omega)
  exact ((ptEq (ptMod (ptLen (ptId idB)) (ptK idB unaryUnit 4)) (ptK idB unaryUnit 0)).and
    ((ptGetD hres (ptK idB unaryUnit 0)).and ((ptGetD hres (ptK idB unaryUnit 1)).not.and
      (ptEq (ptLen hres) (ptK idB unaryUnit 4))))).of_eq fun w ↦ by
    simp [isWellFormedFormulaBits, Bool.and_assoc]

end PrefixPolishCodec

end BooleanCircuit.Formula
