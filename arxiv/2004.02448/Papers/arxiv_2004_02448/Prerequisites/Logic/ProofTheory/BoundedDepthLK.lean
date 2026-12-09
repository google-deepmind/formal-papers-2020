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

public import Papers.arxiv_2004_02448.Prerequisites.Logic.ProofTheory.FormulaCodec

/-!
# Bounded-Depth Propositional Sequent Calculus (`LK` and `LK_{3/2}`)

Semantic sequent validity (`BooleanCircuit.Formula.SequentValid`), explicit propositional sequent
derivation trees (`BooleanCircuit.Formula.SeqLKTree`) parameterized by premise sets, cut-formula
admissibility (`IsCutFreeDeriv`, `IsCut32DerivFrom`, `IsLK32DerivFrom`, `IsLKDerivFrom`),
soundness, cut-free completeness for all `BooleanCircuit.Formula α`, variable renaming
(`SeqLKTree.mapInput`), bit-size accounting (`SeqLKTree.formulaBitSum`), and non-vacuity witnesses.

## Main declarations

- `BooleanCircuit.Formula.SequentValid`, `BooleanCircuit.Formula.sequentValid_nil_singleton_iff`,
  `BooleanCircuit.Formula.moveFront`: semantic sequents and list front-extraction.
- `BooleanCircuit.Formula.SeqLKTree`, `BooleanCircuit.Formula.SeqLKTree.IsDerivFrom`,
  `BooleanCircuit.Formula.SeqLKTree.IsCutFreeDeriv`,
  `BooleanCircuit.Formula.SeqLKTree.IsCut32DerivFrom`,
  `BooleanCircuit.Formula.SeqLKTree.IsLK32DerivFrom`,
  `BooleanCircuit.Formula.SeqLKTree.IsLKDerivFrom`: explicit sequent derivation trees and
  depth-$3/2$ cut restrictions.
- `BooleanCircuit.Formula.SeqLKTree.IsDerivFrom.sound`,
  `BooleanCircuit.Formula.SeqLKTree.IsDerivFrom.mapInput`,
  `BooleanCircuit.Formula.exists_seqLKTree_cutFree_of_sequentValid`,
  `BooleanCircuit.Formula.exists_seqLKTree_cutFree_of_isTautology`,
  `BooleanCircuit.Formula.exists_seqLKTree_cutFree_witness`: soundness, renaming, cut-free
  completeness, and non-vacuity.
-/

public section

namespace BooleanCircuit.Formula

section SequentsAndMoveFront

variable {α β : Type*}

/-- Moves element at index `k` (when `k < L.length`) to the front of `L`, preserving the order of
remaining elements. -/
def moveFront (k : ℕ) (L : List α) : List α :=
  if h : k < L.length then L[k] :: (L.take k ++ L.drop (k + 1)) else L

/-- Definitional unfolding of `Formula.moveFront`. -/
lemma moveFront_def (k : ℕ) (L : List α) :
    moveFront k L = if h : k < L.length then L[k] :: (L.take k ++ L.drop (k + 1)) else L := by rfl

/-- Length is preserved by `Formula.moveFront`. -/
@[simp, grind =] theorem length_moveFront (k : ℕ) (L : List α) :
    (moveFront k L).length = L.length := by
  rw [moveFront_def]; split_ifs with hk
  · simp only [List.length_cons, List.length_append, List.length_take, List.length_drop]; omega
  · rfl

/-- `Formula.moveFront` commutes with `List.map`. -/
@[simp, grind =] theorem map_moveFront (f : α → β) (k : ℕ) (L : List α) :
    (moveFront k L).map f = moveFront k (L.map f) := by
  rw [moveFront_def, moveFront_def]; simp only [List.length_map]
  split_ifs with hk
  · simp [List.map_take, List.map_drop]
  · rfl

/-- Membership characterization for `Formula.moveFront`. -/
@[simp, grind =] theorem mem_moveFront_iff {k : ℕ} {L : List α} {x : α} :
    x ∈ moveFront k L ↔ x ∈ L := by
  rw [moveFront_def]; split_ifs with hk
  · simp only [List.mem_cons, List.mem_append]
    constructor
    · rintro (rfl | ht | hd)
      · exact List.getElem_mem hk
      · exact List.mem_of_mem_take ht
      · exact List.mem_of_mem_drop hd
    · intro hx
      have hsplit : L = L.take k ++ L[k] :: L.drop (k + 1) := by
        rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
      rw [hsplit] at hx
      rcases List.mem_append.mp hx with ht | hcons
      · exact Or.inr (Or.inl ht)
      · rcases List.mem_cons.mp hcons with rfl | hd
        exacts [Or.inl rfl, Or.inr (Or.inr hd)]
  · rfl

/-- Semantic validity of sequent `Γ ⊢ Δ`: every Boolean valuation satisfying all formulas in `Γ`
satisfies at least one formula in `Δ`. -/
def SequentValid (Γ Δ : List (Formula α)) : Prop :=
  ∀ v : α → Bool, (∀ φ ∈ Γ, φ.eval v = true) → ∃ ψ ∈ Δ, ψ.eval v = true

/-- Definitional unfolding of `Formula.SequentValid`. -/
lemma sequentValid_def (Γ Δ : List (Formula α)) :
    SequentValid Γ Δ =
      ∀ v : α → Bool, (∀ φ ∈ Γ, φ.eval v = true) → ∃ ψ ∈ Δ, ψ.eval v = true := by rfl

/-- Equivalence characterization of `Formula.SequentValid`. -/
@[simp, grind =] lemma sequentValid_iff {Γ Δ : List (Formula α)} :
    SequentValid Γ Δ ↔
      ∀ v : α → Bool, (∀ φ ∈ Γ, φ.eval v = true) → ∃ ψ ∈ Δ, ψ.eval v = true := Iff.rfl

/-- `SequentValid [] [φ]` is equivalent to `φ.IsTautology`. -/
theorem sequentValid_nil_singleton_iff {φ : Formula α} :
    SequentValid [] [φ] ↔ φ.IsTautology := by
  simp [sequentValid_iff, isTautology_iff]

/-- Left front-extraction preserves `SequentValid`. -/
theorem sequentValid_moveFront_left_iff {k : ℕ} {Γ Δ : List (Formula α)} :
    SequentValid (moveFront k Γ) Δ ↔ SequentValid Γ Δ := by
  simp [sequentValid_iff, mem_moveFront_iff]

/-- Right front-extraction preserves `SequentValid`. -/
theorem sequentValid_moveFront_right_iff {k : ℕ} {Γ Δ : List (Formula α)} :
    SequentValid Γ (moveFront k Δ) ↔ SequentValid Γ Δ := by
  simp [sequentValid_iff, mem_moveFront_iff]

end SequentsAndMoveFront

section DerivationTrees

/-- Explicit propositional sequent calculus derivation tree over `Formula α`.
`focusL`/`focusR` extract index `k` to position `0` going upward (deriving `Γ ⊢ Δ` from
`moveFront k Γ ⊢ Δ`), while `moveFrontL`/`moveFrontR` move index `k` to position `0` going
downward (deriving `moveFront k Γ ⊢ Δ` from `Γ ⊢ Δ`). -/
inductive SeqLKTree (α : Type*) : Type _
  /-- Premise introduction `[] ⊢ [φ]` from an external premise list/set. -/
  | premise (φ : Formula α)
  /-- Axiom `[φ] ⊢ [φ]`. -/
  | init (φ : Formula α)
  /-- Bottom-left `[.bot] ⊢ []`. -/
  | botL
  /-- Top-right `[] ⊢ [.top]`. -/
  | topR
  /-- Left weakening `φ :: Γ ⊢ Δ` from `Γ ⊢ Δ`. -/
  | weakL (φ : Formula α) (t : SeqLKTree α)
  /-- Right weakening `Γ ⊢ φ :: Δ` from `Γ ⊢ Δ`. -/
  | weakR (φ : Formula α) (t : SeqLKTree α)
  /-- Left contraction `φ :: Γ ⊢ Δ` from `φ :: φ :: Γ ⊢ Δ`. -/
  | contractL (t : SeqLKTree α)
  /-- Right contraction `Γ ⊢ φ :: Δ` from `Γ ⊢ φ :: φ :: Δ`. -/
  | contractR (t : SeqLKTree α)
  /-- Left focus `Γ ⊢ Δ` from `moveFront k Γ ⊢ Δ`. -/
  | focusL (k : ℕ) (t : SeqLKTree α)
  /-- Right focus `Γ ⊢ Δ` from `Γ ⊢ moveFront k Δ`. -/
  | focusR (k : ℕ) (t : SeqLKTree α)
  /-- Left front-move `moveFront k Γ ⊢ Δ` from `Γ ⊢ Δ`. -/
  | moveFrontL (k : ℕ) (t : SeqLKTree α)
  /-- Right front-move `Γ ⊢ moveFront k Δ` from `Γ ⊢ Δ`. -/
  | moveFrontR (k : ℕ) (t : SeqLKTree α)
  /-- Negation-left `φ.compl :: Γ ⊢ Δ` from `Γ ⊢ φ :: Δ`. -/
  | complL (t : SeqLKTree α)
  /-- Negation-right `Γ ⊢ φ.compl :: Δ` from `φ :: Γ ⊢ Δ`. -/
  | complR (t : SeqLKTree α)
  /-- Conjunction-left `φ.inf ψ :: Γ ⊢ Δ` from `φ :: ψ :: Γ ⊢ Δ`. -/
  | infL (t : SeqLKTree α)
  /-- Conjunction-right `Γ ⊢ φ.inf ψ :: Δ` from `Γ ⊢ φ :: Δ` and `Γ ⊢ ψ :: Δ`. -/
  | infR (t₁ t₂ : SeqLKTree α)
  /-- Disjunction-left `φ.sup ψ :: Γ ⊢ Δ` from `φ :: Γ ⊢ Δ` and `ψ :: Γ ⊢ Δ`. -/
  | supL (t₁ t₂ : SeqLKTree α)
  /-- Disjunction-right `Γ ⊢ φ.sup ψ :: Δ` from `Γ ⊢ φ :: ψ :: Δ`. -/
  | supR (t : SeqLKTree α)
  /-- Multiplicative cut `Γ₁ ++ Γ₂ ⊢ Δ₁ ++ Δ₂` from `Γ₁ ⊢ φ :: Δ₁` and `φ :: Γ₂ ⊢ Δ₂`. -/
  | cut (φ : Formula α) (t₁ t₂ : SeqLKTree α)

/-- Applies variable renaming `f : α → β` to every formula appearing in a `SeqLKTree α`. -/
def SeqLKTree.mapInput {α β : Type*} (f : α → β) : SeqLKTree α → SeqLKTree β
  | .premise φ => .premise (φ.mapInput f)
  | .init φ => .init (φ.mapInput f)
  | .botL => .botL
  | .topR => .topR
  | .weakL φ t => .weakL (φ.mapInput f) (t.mapInput f)
  | .weakR φ t => .weakR (φ.mapInput f) (t.mapInput f)
  | .contractL t => .contractL (t.mapInput f)
  | .contractR t => .contractR (t.mapInput f)
  | .focusL k t => .focusL k (t.mapInput f)
  | .focusR k t => .focusR k (t.mapInput f)
  | .moveFrontL k t => .moveFrontL k (t.mapInput f)
  | .moveFrontR k t => .moveFrontR k (t.mapInput f)
  | .complL t => .complL (t.mapInput f)
  | .complR t => .complR (t.mapInput f)
  | .infL t => .infL (t.mapInput f)
  | .infR t₁ t₂ => .infR (t₁.mapInput f) (t₂.mapInput f)
  | .supL t₁ t₂ => .supL (t₁.mapInput f) (t₂.mapInput f)
  | .supR t => .supR (t.mapInput f)
  | .cut φ t₁ t₂ => .cut (φ.mapInput f) (t₁.mapInput f) (t₂.mapInput f)

/-- Total node count of a `SeqLKTree α`. -/
def SeqLKTree.nodeCount {α : Type*} : SeqLKTree α → ℕ
  | .premise _ | .init _ | .botL | .topR => 1
  | .weakL _ t | .weakR _ t | .contractL t | .contractR t
  | .focusL _ t | .focusR _ t | .moveFrontL _ t | .moveFrontR _ t
  | .complL t | .complR t | .infL t | .supR t => 1 + t.nodeCount
  | .infR t₁ t₂ | .supL t₁ t₂ | .cut _ t₁ t₂ => 1 + t₁.nodeCount + t₂.nodeCount

/-- Bit-size measure of a `SeqLKTree ℕ` combining node count and encoded formula lengths. -/
def SeqLKTree.formulaBitSum : SeqLKTree ℕ → ℕ
  | .premise φ | .init φ => (encodeFormula φ).length + 1
  | .botL | .topR => 1
  | .weakL φ t | .weakR φ t => (encodeFormula φ).length + 1 + t.formulaBitSum
  | .contractL t | .contractR t | .focusL _ t | .focusR _ t
  | .moveFrontL _ t | .moveFrontR _ t | .complL t | .complR t | .infL t | .supR t =>
    1 + t.formulaBitSum
  | .infR t₁ t₂ | .supL t₁ t₂ => 1 + t₁.formulaBitSum + t₂.formulaBitSum
  | .cut φ t₁ t₂ => (encodeFormula φ).length + 1 + t₁.formulaBitSum + t₂.formulaBitSum

/-- Definitional unfolding of `SeqLKTree.nodeCount`. -/
lemma SeqLKTree.nodeCount_def {α : Type*} (t : SeqLKTree α) : t.nodeCount = match t with
    | .premise _ | .init _ | .botL | .topR => 1
    | .weakL _ t | .weakR _ t | .contractL t | .contractR t
    | .focusL _ t | .focusR _ t | .moveFrontL _ t | .moveFrontR _ t
    | .complL t | .complR t | .infL t | .supR t => 1 + t.nodeCount
    | .infR t₁ t₂ | .supL t₁ t₂ | .cut _ t₁ t₂ => 1 + t₁.nodeCount + t₂.nodeCount := by
  cases t <;> rfl

/-- Definitional unfolding of `SeqLKTree.formulaBitSum`. -/
lemma SeqLKTree.formulaBitSum_def (t : SeqLKTree ℕ) : t.formulaBitSum = match t with
    | .premise φ | .init φ => (encodeFormula φ).length + 1
    | .botL | .topR => 1
    | .weakL φ t | .weakR φ t => (encodeFormula φ).length + 1 + t.formulaBitSum
    | .contractL t | .contractR t | .focusL _ t | .focusR _ t
    | .moveFrontL _ t | .moveFrontR _ t | .complL t | .complR t | .infL t | .supR t =>
      1 + t.formulaBitSum
    | .infR t₁ t₂ | .supL t₁ t₂ => 1 + t₁.formulaBitSum + t₂.formulaBitSum
    | .cut φ t₁ t₂ => (encodeFormula φ).length + 1 + t₁.formulaBitSum + t₂.formulaBitSum := by
  cases t <;> rfl

@[simp, grind =] lemma SeqLKTree.nodeCount_premise {α : Type*} (φ : Formula α) :
    (SeqLKTree.premise φ).nodeCount = 1 := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_init {α : Type*} (φ : Formula α) :
    (SeqLKTree.init φ).nodeCount = 1 := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_botL {α : Type*} :
    (SeqLKTree.botL : SeqLKTree α).nodeCount = 1 := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_topR {α : Type*} :
    (SeqLKTree.topR : SeqLKTree α).nodeCount = 1 := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_weakL {α : Type*} (φ : Formula α) (t : SeqLKTree α) :
    (SeqLKTree.weakL φ t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_weakR {α : Type*} (φ : Formula α) (t : SeqLKTree α) :
    (SeqLKTree.weakR φ t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_contractL {α : Type*} (t : SeqLKTree α) :
    (SeqLKTree.contractL t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_contractR {α : Type*} (t : SeqLKTree α) :
    (SeqLKTree.contractR t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_focusL {α : Type*} (k : ℕ) (t : SeqLKTree α) :
    (SeqLKTree.focusL k t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_focusR {α : Type*} (k : ℕ) (t : SeqLKTree α) :
    (SeqLKTree.focusR k t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_moveFrontL {α : Type*} (k : ℕ) (t : SeqLKTree α) :
    (SeqLKTree.moveFrontL k t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_moveFrontR {α : Type*} (k : ℕ) (t : SeqLKTree α) :
    (SeqLKTree.moveFrontR k t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_complL {α : Type*} (t : SeqLKTree α) :
    (SeqLKTree.complL t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_complR {α : Type*} (t : SeqLKTree α) :
    (SeqLKTree.complR t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_infL {α : Type*} (t : SeqLKTree α) :
    (SeqLKTree.infL t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_infR {α : Type*} (t₁ t₂ : SeqLKTree α) :
    (SeqLKTree.infR t₁ t₂).nodeCount = 1 + t₁.nodeCount + t₂.nodeCount := by
  rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_supL {α : Type*} (t₁ t₂ : SeqLKTree α) :
    (SeqLKTree.supL t₁ t₂).nodeCount = 1 + t₁.nodeCount + t₂.nodeCount := by
  rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_supR {α : Type*} (t : SeqLKTree α) :
    (SeqLKTree.supR t).nodeCount = 1 + t.nodeCount := by rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.nodeCount_cut {α : Type*} (φ : Formula α) (t₁ t₂ : SeqLKTree α) :
    (SeqLKTree.cut φ t₁ t₂).nodeCount = 1 + t₁.nodeCount + t₂.nodeCount := by
  rw [SeqLKTree.nodeCount_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_premise (φ : Formula ℕ) :
    (SeqLKTree.premise φ).formulaBitSum = (encodeFormula φ).length + 1 := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_init (φ : Formula ℕ) :
    (SeqLKTree.init φ).formulaBitSum = (encodeFormula φ).length + 1 := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_botL :
    (SeqLKTree.botL : SeqLKTree ℕ).formulaBitSum = 1 := by rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_topR :
    (SeqLKTree.topR : SeqLKTree ℕ).formulaBitSum = 1 := by rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_weakL (φ : Formula ℕ) (t : SeqLKTree ℕ) :
    (SeqLKTree.weakL φ t).formulaBitSum = (encodeFormula φ).length + 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_weakR (φ : Formula ℕ) (t : SeqLKTree ℕ) :
    (SeqLKTree.weakR φ t).formulaBitSum = (encodeFormula φ).length + 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_contractL (t : SeqLKTree ℕ) :
    (SeqLKTree.contractL t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_contractR (t : SeqLKTree ℕ) :
    (SeqLKTree.contractR t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_focusL (k : ℕ) (t : SeqLKTree ℕ) :
    (SeqLKTree.focusL k t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_focusR (k : ℕ) (t : SeqLKTree ℕ) :
    (SeqLKTree.focusR k t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_moveFrontL (k : ℕ) (t : SeqLKTree ℕ) :
    (SeqLKTree.moveFrontL k t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_moveFrontR (k : ℕ) (t : SeqLKTree ℕ) :
    (SeqLKTree.moveFrontR k t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_complL (t : SeqLKTree ℕ) :
    (SeqLKTree.complL t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_complR (t : SeqLKTree ℕ) :
    (SeqLKTree.complR t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_infL (t : SeqLKTree ℕ) :
    (SeqLKTree.infL t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_infR (t₁ t₂ : SeqLKTree ℕ) :
    (SeqLKTree.infR t₁ t₂).formulaBitSum = 1 + t₁.formulaBitSum + t₂.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_supL (t₁ t₂ : SeqLKTree ℕ) :
    (SeqLKTree.supL t₁ t₂).formulaBitSum = 1 + t₁.formulaBitSum + t₂.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_supR (t : SeqLKTree ℕ) :
    (SeqLKTree.supR t).formulaBitSum = 1 + t.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

@[simp, grind =] lemma SeqLKTree.formulaBitSum_cut (φ : Formula ℕ) (t₁ t₂ : SeqLKTree ℕ) :
    (SeqLKTree.cut φ t₁ t₂).formulaBitSum =
      (encodeFormula φ).length + 1 + t₁.formulaBitSum + t₂.formulaBitSum := by
  rw [SeqLKTree.formulaBitSum_def]

/-- `SeqLKTree.nodeCount` never exceeds `SeqLKTree.formulaBitSum`. -/
theorem SeqLKTree.nodeCount_le_formulaBitSum (t : SeqLKTree ℕ) :
    t.nodeCount ≤ t.formulaBitSum := by
  induction t <;> simp [SeqLKTree.nodeCount, SeqLKTree.formulaBitSum] <;> omega

/-- Every `SeqLKTree α` has at least `1` node. -/
theorem SeqLKTree.one_le_nodeCount {α : Type*} (t : SeqLKTree α) : 1 ≤ t.nodeCount := by
  cases t <;> simp [SeqLKTree.nodeCount] <;> omega

/-- Inductive typing/derivation predicate for `SeqLKTree α` with premise set `Γ₀`, admissible
cut predicate `cutOk`, and sequent-formula predicate `seqOk`. -/
inductive SeqLKTree.IsDerivFrom {α : Type*} (Γ₀ : Set (Formula α))
    (cutOk seqOk : Formula α → Prop) :
    SeqLKTree α → List (Formula α) → List (Formula α) → Prop
  | premise {φ} : φ ∈ Γ₀ → seqOk φ → IsDerivFrom Γ₀ cutOk seqOk (.premise φ) [] [φ]
  | init {φ} : seqOk φ → IsDerivFrom Γ₀ cutOk seqOk (.init φ) [φ] [φ]
  | botL : seqOk .bot → IsDerivFrom Γ₀ cutOk seqOk .botL [.bot] []
  | topR : seqOk .top → IsDerivFrom Γ₀ cutOk seqOk .topR [] [.top]
  | weakL {φ t Γ Δ} : seqOk φ → IsDerivFrom Γ₀ cutOk seqOk t Γ Δ →
      IsDerivFrom Γ₀ cutOk seqOk (.weakL φ t) (φ :: Γ) Δ
  | weakR {φ t Γ Δ} : seqOk φ → IsDerivFrom Γ₀ cutOk seqOk t Γ Δ →
      IsDerivFrom Γ₀ cutOk seqOk (.weakR φ t) Γ (φ :: Δ)
  | contractL {φ t Γ Δ} : IsDerivFrom Γ₀ cutOk seqOk t (φ :: φ :: Γ) Δ →
      IsDerivFrom Γ₀ cutOk seqOk (.contractL t) (φ :: Γ) Δ
  | contractR {φ t Γ Δ} : IsDerivFrom Γ₀ cutOk seqOk t Γ (φ :: φ :: Δ) →
      IsDerivFrom Γ₀ cutOk seqOk (.contractR t) Γ (φ :: Δ)
  | focusL {k t Γ Δ} : k < Γ.length → IsDerivFrom Γ₀ cutOk seqOk t (moveFront k Γ) Δ →
      IsDerivFrom Γ₀ cutOk seqOk (.focusL k t) Γ Δ
  | focusR {k t Γ Δ} : k < Δ.length → IsDerivFrom Γ₀ cutOk seqOk t Γ (moveFront k Δ) →
      IsDerivFrom Γ₀ cutOk seqOk (.focusR k t) Γ Δ
  | moveFrontL {k t Γ Δ} : k < Γ.length → IsDerivFrom Γ₀ cutOk seqOk t Γ Δ →
      IsDerivFrom Γ₀ cutOk seqOk (.moveFrontL k t) (moveFront k Γ) Δ
  | moveFrontR {k t Γ Δ} : k < Δ.length → IsDerivFrom Γ₀ cutOk seqOk t Γ Δ →
      IsDerivFrom Γ₀ cutOk seqOk (.moveFrontR k t) Γ (moveFront k Δ)
  | complL {φ t Γ Δ} : seqOk φ.compl → IsDerivFrom Γ₀ cutOk seqOk t Γ (φ :: Δ) →
      IsDerivFrom Γ₀ cutOk seqOk (.complL t) (φ.compl :: Γ) Δ
  | complR {φ t Γ Δ} : seqOk φ.compl → IsDerivFrom Γ₀ cutOk seqOk t (φ :: Γ) Δ →
      IsDerivFrom Γ₀ cutOk seqOk (.complR t) Γ (φ.compl :: Δ)
  | infL {φ ψ t Γ Δ} : seqOk (φ.inf ψ) → IsDerivFrom Γ₀ cutOk seqOk t (φ :: ψ :: Γ) Δ →
      IsDerivFrom Γ₀ cutOk seqOk (.infL t) (φ.inf ψ :: Γ) Δ
  | infR {φ ψ t₁ t₂ Γ Δ} : seqOk (φ.inf ψ) →
      IsDerivFrom Γ₀ cutOk seqOk t₁ Γ (φ :: Δ) →
      IsDerivFrom Γ₀ cutOk seqOk t₂ Γ (ψ :: Δ) →
      IsDerivFrom Γ₀ cutOk seqOk (.infR t₁ t₂) Γ (φ.inf ψ :: Δ)
  | supL {φ ψ t₁ t₂ Γ Δ} : seqOk (φ.sup ψ) →
      IsDerivFrom Γ₀ cutOk seqOk t₁ (φ :: Γ) Δ →
      IsDerivFrom Γ₀ cutOk seqOk t₂ (ψ :: Γ) Δ →
      IsDerivFrom Γ₀ cutOk seqOk (.supL t₁ t₂) (φ.sup ψ :: Γ) Δ
  | supR {φ ψ t Γ Δ} : seqOk (φ.sup ψ) → IsDerivFrom Γ₀ cutOk seqOk t Γ (φ :: ψ :: Δ) →
      IsDerivFrom Γ₀ cutOk seqOk (.supR t) Γ (φ.sup ψ :: Δ)
  | cut {φ t₁ t₂ Γ₁ Γ₂ Δ₁ Δ₂} : cutOk φ → seqOk φ →
      IsDerivFrom Γ₀ cutOk seqOk t₁ Γ₁ (φ :: Δ₁) →
      IsDerivFrom Γ₀ cutOk seqOk t₂ (φ :: Γ₂) Δ₂ →
      IsDerivFrom Γ₀ cutOk seqOk (.cut φ t₁ t₂) (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)

/-- Cut-free `LK` derivation without premises. -/
def SeqLKTree.IsCutFreeDeriv {α : Type*} (t : SeqLKTree α) (Γ Δ : List (Formula α)) : Prop :=
  t.IsDerivFrom ∅ (fun _ ↦ False) (fun _ ↦ True) Γ Δ

/-- `LK` derivation from premise set `Γ₀` where every cut formula satisfies `IsDepth32`. -/
def SeqLKTree.IsCut32DerivFrom {α : Type*} (Γ₀ : Set (Formula α))
    (t : SeqLKTree α) (Γ Δ : List (Formula α)) : Prop :=
  t.IsDerivFrom Γ₀ Formula.IsDepth32 (fun _ ↦ True) Γ Δ

/-- Pure `LK_{3/2}` derivation from premise set `Γ₀` where all cut and sequent formulas satisfy
`IsDepth32`. -/
def SeqLKTree.IsLK32DerivFrom {α : Type*} (Γ₀ : Set (Formula α))
    (t : SeqLKTree α) (Γ Δ : List (Formula α)) : Prop :=
  t.IsDerivFrom Γ₀ Formula.IsDepth32 Formula.IsDepth32 Γ Δ

/-- Unrestricted `LK` derivation from premise set `Γ₀`. -/
def SeqLKTree.IsLKDerivFrom {α : Type*} (Γ₀ : Set (Formula α))
    (t : SeqLKTree α) (Γ Δ : List (Formula α)) : Prop :=
  t.IsDerivFrom Γ₀ (fun _ ↦ True) (fun _ ↦ True) Γ Δ

/-- Definitional unfolding of `SeqLKTree.IsCutFreeDeriv`. -/
lemma SeqLKTree.isCutFreeDeriv_def {α : Type*} (t : SeqLKTree α) (Γ Δ : List (Formula α)) :
    t.IsCutFreeDeriv Γ Δ = t.IsDerivFrom ∅ (fun _ ↦ False) (fun _ ↦ True) Γ Δ := by rfl

@[simp, grind =] lemma SeqLKTree.isCutFreeDeriv_iff {α : Type*} {t : SeqLKTree α}
    {Γ Δ : List (Formula α)} :
    t.IsCutFreeDeriv Γ Δ ↔ t.IsDerivFrom ∅ (fun _ ↦ False) (fun _ ↦ True) Γ Δ := Iff.rfl

/-- Definitional unfolding of `SeqLKTree.IsCut32DerivFrom`. -/
lemma SeqLKTree.isCut32DerivFrom_def {α : Type*} (Γ₀ : Set (Formula α)) (t : SeqLKTree α)
    (Γ Δ : List (Formula α)) :
    t.IsCut32DerivFrom Γ₀ Γ Δ =
      t.IsDerivFrom Γ₀ Formula.IsDepth32 (fun _ ↦ True) Γ Δ := by rfl

@[simp, grind =] lemma SeqLKTree.isCut32DerivFrom_iff {α : Type*} {Γ₀ : Set (Formula α)}
    {t : SeqLKTree α} {Γ Δ : List (Formula α)} :
    t.IsCut32DerivFrom Γ₀ Γ Δ ↔
      t.IsDerivFrom Γ₀ Formula.IsDepth32 (fun _ ↦ True) Γ Δ := Iff.rfl

/-- Definitional unfolding of `SeqLKTree.IsLK32DerivFrom`. -/
lemma SeqLKTree.isLK32DerivFrom_def {α : Type*} (Γ₀ : Set (Formula α)) (t : SeqLKTree α)
    (Γ Δ : List (Formula α)) :
    t.IsLK32DerivFrom Γ₀ Γ Δ =
      t.IsDerivFrom Γ₀ Formula.IsDepth32 Formula.IsDepth32 Γ Δ := by rfl

@[simp, grind =] lemma SeqLKTree.isLK32DerivFrom_iff {α : Type*} {Γ₀ : Set (Formula α)}
    {t : SeqLKTree α} {Γ Δ : List (Formula α)} :
    t.IsLK32DerivFrom Γ₀ Γ Δ ↔
      t.IsDerivFrom Γ₀ Formula.IsDepth32 Formula.IsDepth32 Γ Δ := Iff.rfl

/-- Definitional unfolding of `SeqLKTree.IsLKDerivFrom`. -/
lemma SeqLKTree.isLKDerivFrom_def {α : Type*} (Γ₀ : Set (Formula α)) (t : SeqLKTree α)
    (Γ Δ : List (Formula α)) :
    t.IsLKDerivFrom Γ₀ Γ Δ = t.IsDerivFrom Γ₀ (fun _ ↦ True) (fun _ ↦ True) Γ Δ := by rfl

@[simp, grind =] lemma SeqLKTree.isLKDerivFrom_iff {α : Type*} {Γ₀ : Set (Formula α)}
    {t : SeqLKTree α} {Γ Δ : List (Formula α)} :
    t.IsLKDerivFrom Γ₀ Γ Δ ↔
      t.IsDerivFrom Γ₀ (fun _ ↦ True) (fun _ ↦ True) Γ Δ := Iff.rfl

/-- Monotonicity of `SeqLKTree.IsDerivFrom` in the premise set and formula predicates. -/
theorem SeqLKTree.IsDerivFrom.mono {α : Type*} {Γ₀ Γ₁ : Set (Formula α)}
    {c₀ c₁ s₀ s₁ : Formula α → Prop} (hΓ : Γ₀ ⊆ Γ₁) (hc : ∀ φ, c₀ φ → c₁ φ)
    (hs : ∀ φ, s₀ φ → s₁ φ) {t : SeqLKTree α} {Γ Δ : List (Formula α)}
    (hd : t.IsDerivFrom Γ₀ c₀ s₀ Γ Δ) : t.IsDerivFrom Γ₁ c₁ s₁ Γ Δ := by
  induction hd with
  | premise hφ hsf => exact .premise (hΓ hφ) (hs _ hsf)
  | init hsf => exact .init (hs _ hsf)
  | botL hsf => exact .botL (hs _ hsf)
  | topR hsf => exact .topR (hs _ hsf)
  | weakL hsf _ ih => exact .weakL (hs _ hsf) ih
  | weakR hsf _ ih => exact .weakR (hs _ hsf) ih
  | contractL _ ih => exact .contractL ih
  | contractR _ ih => exact .contractR ih
  | focusL hk _ ih => exact .focusL hk ih
  | focusR hk _ ih => exact .focusR hk ih
  | moveFrontL hk _ ih => exact .moveFrontL hk ih
  | moveFrontR hk _ ih => exact .moveFrontR hk ih
  | complL hsf _ ih => exact .complL (hs _ hsf) ih
  | complR hsf _ ih => exact .complR (hs _ hsf) ih
  | infL hsf _ ih => exact .infL (hs _ hsf) ih
  | infR hsf _ _ ih₁ ih₂ => exact .infR (hs _ hsf) ih₁ ih₂
  | supL hsf _ _ ih₁ ih₂ => exact .supL (hs _ hsf) ih₁ ih₂
  | supR hsf _ ih => exact .supR (hs _ hsf) ih
  | cut hcf hsf _ _ ih₁ ih₂ => exact .cut (hc _ hcf) (hs _ hsf) ih₁ ih₂

/-- Every `IsCutFreeDeriv` is an `IsCut32DerivFrom`. -/
theorem SeqLKTree.IsCutFreeDeriv.isCut32DerivFrom {α : Type*} (Γ₀ : Set (Formula α))
    {t : SeqLKTree α} {Γ Δ : List (Formula α)} (h : t.IsCutFreeDeriv Γ Δ) :
    t.IsCut32DerivFrom Γ₀ Γ Δ :=
  h.mono (Set.empty_subset _) (fun _ hF ↦ False.elim hF) fun _ _ ↦ trivial

private lemma sound_complL {α : Type*} {φ : Formula α} {Γ Δ : List (Formula α)}
    (ih : SequentValid Γ (φ :: Δ)) : SequentValid (φ.compl :: Γ) Δ := fun v hv ↦ by
  have hc := hv _ List.mem_cons_self
  obtain ⟨ψ, hψ, hev⟩ := ih v fun χ hχ ↦ hv χ (List.mem_cons_of_mem _ hχ)
  rcases List.mem_cons.mp hψ with rfl | hψ'
  · simp [eval_compl, hev] at hc
  · exact ⟨ψ, hψ', hev⟩

private lemma sound_complR {α : Type*} {φ : Formula α} {Γ Δ : List (Formula α)}
    (ih : SequentValid (φ :: Γ) Δ) : SequentValid Γ (φ.compl :: Δ) := fun v hv ↦ by
  by_cases hf : φ.eval v = true
  · obtain ⟨ψ, hψ, hev⟩ := ih v fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hf) (hv χ)
    exact ⟨ψ, List.mem_cons_of_mem _ hψ, hev⟩
  · exact ⟨φ.compl, List.mem_cons_self, by simp [eval_compl, Bool.eq_false_iff.mpr hf]⟩

private lemma sound_infL {α : Type*} {φ ψ : Formula α} {Γ Δ : List (Formula α)}
    (ih : SequentValid (φ :: ψ :: Γ) Δ) : SequentValid (φ.inf ψ :: Γ) Δ := fun v hv ↦ by
  have hi := hv _ List.mem_cons_self
  have h12 : φ.eval v = true ∧ ψ.eval v = true := by
    rw [eval_inf] at hi; revert hi; cases φ.eval v <;> cases ψ.eval v <;> simp
  exact ih v fun χ hχ ↦
    (List.mem_cons.mp hχ).elim (· ▸ h12.1) fun h' ↦
      (List.mem_cons.mp h').elim (· ▸ h12.2) (fun h'' ↦ hv χ (List.mem_cons_of_mem _ h''))

private lemma sound_supL {α : Type*} {φ ψ : Formula α} {Γ Δ : List (Formula α)}
    (ih₁ : SequentValid (φ :: Γ) Δ) (ih₂ : SequentValid (ψ :: Γ) Δ) :
    SequentValid (φ.sup ψ :: Γ) Δ := fun v hv ↦ by
  have hs := hv _ List.mem_cons_self
  have hor : φ.eval v = true ∨ ψ.eval v = true := by
    rw [eval_sup] at hs; revert hs; cases φ.eval v <;> cases ψ.eval v <;> simp
  exact hor.elim
    (fun h₁ ↦ ih₁ v fun χ hχ ↦
      (List.mem_cons.mp hχ).elim (· ▸ h₁) (fun h' ↦ hv χ (List.mem_cons_of_mem _ h')))
    (fun h₂ ↦ ih₂ v fun χ hχ ↦
      (List.mem_cons.mp hχ).elim (· ▸ h₂) (fun h' ↦ hv χ (List.mem_cons_of_mem _ h')))

/-- Soundness of `SeqLKTree.IsDerivFrom`: valid premises imply valid conclusion sequents. -/
theorem SeqLKTree.IsDerivFrom.sound {α : Type*} {Γ₀ : Set (Formula α)}
    {c s : Formula α → Prop} (hΓ₀ : ∀ γ ∈ Γ₀, γ.IsTautology)
    {t : SeqLKTree α} {Γ Δ : List (Formula α)} (hd : t.IsDerivFrom Γ₀ c s Γ Δ) :
    SequentValid Γ Δ := by
  induction hd with
  | premise hφ _ =>
    intro v _
    exact ⟨_, List.mem_singleton.mpr rfl, hΓ₀ _ hφ v⟩
  | init _ =>
    intro v hv
    exact ⟨_, List.mem_singleton.mpr rfl, hv _ (List.mem_singleton.mpr rfl)⟩
  | botL _ =>
    intro v hv
    have hb := hv .bot (List.mem_singleton.mpr rfl)
    simp at hb
  | topR _ =>
    intro v _
    exact ⟨.top, List.mem_singleton.mpr rfl, rfl⟩
  | weakL _ _ ih =>
    intro v hv
    exact ih v fun ψ hψ ↦ hv ψ (List.mem_cons_of_mem _ hψ)
  | weakR _ _ ih =>
    intro v hv
    obtain ⟨ψ, hψ, hev⟩ := ih v hv
    exact ⟨ψ, List.mem_cons_of_mem _ hψ, hev⟩
  | contractL _ ih =>
    intro v hv
    refine ih v fun ψ hψ ↦ ?_
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · exact hv _ (List.mem_cons_self)
    · exact hv _ hψ'
  | contractR _ ih =>
    intro v hv
    obtain ⟨ψ, hψ, hev⟩ := ih v hv
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · exact ⟨_, List.mem_cons_self, hev⟩
    · exact ⟨ψ, hψ', hev⟩
  | focusL _ _ ih =>
    intro v hv
    exact ih v fun ψ hψ ↦ hv ψ (mem_moveFront_iff.mp hψ)
  | focusR _ _ ih =>
    intro v hv
    obtain ⟨ψ, hψ, hev⟩ := ih v hv
    exact ⟨ψ, mem_moveFront_iff.mp hψ, hev⟩
  | moveFrontL _ _ ih =>
    intro v hv
    exact ih v fun ψ hψ ↦ hv ψ (mem_moveFront_iff.mpr hψ)
  | moveFrontR _ _ ih =>
    intro v hv
    obtain ⟨ψ, hψ, hev⟩ := ih v hv
    exact ⟨ψ, mem_moveFront_iff.mpr hψ, hev⟩
  | complL _ _ ih => exact sound_complL ih
  | complR _ _ ih => exact sound_complR ih
  | infL _ _ ih => exact sound_infL ih
  | infR _ _ _ ih₁ ih₂ =>
    intro v hv
    obtain ⟨ψ₁, hψ₁, hev₁⟩ := ih₁ v hv
    obtain ⟨ψ₂, hψ₂, hev₂⟩ := ih₂ v hv
    rcases List.mem_cons.mp hψ₁ with rfl | h₁
    · rcases List.mem_cons.mp hψ₂ with rfl | h₂
      · exact ⟨_, List.mem_cons_self, by simp [hev₁, hev₂]⟩
      · exact ⟨ψ₂, List.mem_cons_of_mem _ h₂, hev₂⟩
    · exact ⟨ψ₁, List.mem_cons_of_mem _ h₁, hev₁⟩
  | supL _ _ _ ih₁ ih₂ => exact sound_supL ih₁ ih₂
  | supR _ _ ih =>
    intro v hv
    obtain ⟨ψ, hψ, hev⟩ := ih v hv
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · exact ⟨_, List.mem_cons_self, by simp [hev]⟩
    · rcases List.mem_cons.mp hψ' with rfl | hψ''
      · exact ⟨_, List.mem_cons_self, by simp [hev]⟩
      · exact ⟨ψ, List.mem_cons_of_mem _ hψ'', hev⟩
  | cut _ _ _ _ ih₁ ih₂ =>
    intro v hv
    obtain ⟨ψ, hψ, hev⟩ := ih₁ v fun χ hχ ↦ hv χ (List.mem_append_left _ hχ)
    rcases List.mem_cons.mp hψ with rfl | h₁
    · obtain ⟨χ, hχ, hev₂⟩ := ih₂ v fun η hη ↦ by
        rcases List.mem_cons.mp hη with rfl | hη'
        exacts [hev, hv η (List.mem_append_right _ hη')]
      exact ⟨χ, List.mem_append_right _ hχ, hev₂⟩
    · exact ⟨ψ, List.mem_append_left _ h₁, hev⟩

/-- Variable renaming `f : α → β` preserves `SeqLKTree.IsDerivFrom`. -/
theorem SeqLKTree.IsDerivFrom.mapInput {α β : Type*} (f : α → β)
    {Γ₀ : Set (Formula α)} {Γ₁ : Set (Formula β)}
    {c₀ s₀ : Formula α → Prop} {c₁ s₁ : Formula β → Prop}
    (hΓ : ∀ γ ∈ Γ₀, γ.mapInput f ∈ Γ₁)
    (hc : ∀ φ, c₀ φ → c₁ (φ.mapInput f))
    (hs : ∀ φ, s₀ φ → s₁ (φ.mapInput f))
    {t : SeqLKTree α} {Γ Δ : List (Formula α)}
    (hd : t.IsDerivFrom Γ₀ c₀ s₀ Γ Δ) :
    (t.mapInput f).IsDerivFrom Γ₁ c₁ s₁ (Γ.map (Formula.mapInput f))
      (Δ.map (Formula.mapInput f)) := by
  induction hd with
  | premise hφ hsf => exact .premise (hΓ _ hφ) (hs _ hsf)
  | init hsf => exact .init (hs _ hsf)
  | botL hsf => exact .botL (hs _ hsf)
  | topR hsf => exact .topR (hs _ hsf)
  | weakL hsf _ ih => exact .weakL (hs _ hsf) ih
  | weakR hsf _ ih => exact .weakR (hs _ hsf) ih
  | contractL _ ih => exact .contractL ih
  | contractR _ ih => exact .contractR ih
  | focusL hk _ ih =>
    exact .focusL (by simpa using hk) (by simpa [map_moveFront] using ih)
  | focusR hk _ ih =>
    exact .focusR (by simpa using hk) (by simpa [map_moveFront] using ih)
  | moveFrontL hk _ ih =>
    simpa [SeqLKTree.mapInput, map_moveFront] using
      SeqLKTree.IsDerivFrom.moveFrontL (by simpa using hk) ih
  | moveFrontR hk _ ih =>
    simpa [SeqLKTree.mapInput, map_moveFront] using
      SeqLKTree.IsDerivFrom.moveFrontR (by simpa using hk) ih
  | complL hsf _ ih => exact .complL (hs _ hsf) ih
  | complR hsf _ ih => exact .complR (hs _ hsf) ih
  | infL hsf _ ih => exact .infL (hs _ hsf) ih
  | infR hsf _ _ ih₁ ih₂ => exact .infR (hs _ hsf) ih₁ ih₂
  | supL hsf _ _ ih₁ ih₂ => exact .supL (hs _ hsf) ih₁ ih₂
  | supR hsf _ ih => exact .supR (hs _ hsf) ih
  | cut hcf hsf _ _ ih₁ ih₂ =>
    simpa [SeqLKTree.mapInput, List.map_append] using
      SeqLKTree.IsDerivFrom.cut (hc _ hcf) (hs _ hsf) ih₁ ih₂

end DerivationTrees

section CutFreeCompleteness

private def dropTailL {α : Type*} : List (Formula α) → SeqLKTree α → SeqLKTree α
  | [], t => t
  | χ :: Γ', t => .focusL 1 (.weakL χ (dropTailL Γ' t))

private lemma isDeriv_dropTailL {α : Type*} (Γ₀ : Set (Formula α)) (c s : Formula α → Prop)
    (hs : ∀ φ, s φ) (φ : Formula α) (Γ Δ : List (Formula α)) {t : SeqLKTree α}
    (ht : t.IsDerivFrom Γ₀ c s [φ] Δ) :
    (dropTailL Γ t).IsDerivFrom Γ₀ c s (φ :: Γ) Δ := by
  induction Γ with
  | nil => exact ht
  | cons χ Γ' ih =>
    exact .focusL (by simp) (.weakL (hs χ) ih)

private def dropTailR {α : Type*} : List (Formula α) → SeqLKTree α → SeqLKTree α
  | [], t => t
  | χ :: Δ', t => .focusR 1 (.weakR χ (dropTailR Δ' t))

private lemma isDeriv_dropTailR {α : Type*} (Γ₀ : Set (Formula α)) (c s : Formula α → Prop)
    (hs : ∀ φ, s φ) (φ : Formula α) (Γ Δ : List (Formula α)) {t : SeqLKTree α}
    (ht : t.IsDerivFrom Γ₀ c s Γ [φ]) :
    (dropTailR Δ t).IsDerivFrom Γ₀ c s Γ (φ :: Δ) := by
  induction Δ with
  | nil => exact ht
  | cons χ Δ' ih =>
    exact .focusR (by simp) (.weakR (hs χ) ih)

private def weakAllL {α : Type*} (Γ : List (Formula α)) (t : SeqLKTree α) : SeqLKTree α :=
  Γ.foldr SeqLKTree.weakL t

private lemma isDeriv_weakAllL {α : Type*} (Γ₀ : Set (Formula α)) (c s : Formula α → Prop)
    (hs : ∀ φ, s φ) (Γ Δ : List (Formula α)) {t : SeqLKTree α}
    (ht : t.IsDerivFrom Γ₀ c s [] Δ) :
    (weakAllL Γ t).IsDerivFrom Γ₀ c s Γ Δ := by
  induction Γ with
  | nil => exact ht
  | cons χ Γ' ih => exact .weakL (hs χ) ih

private def weakAllR {α : Type*} (Δ : List (Formula α)) (t : SeqLKTree α) : SeqLKTree α :=
  Δ.foldr SeqLKTree.weakR t

private lemma isDeriv_weakAllR {α : Type*} (Γ₀ : Set (Formula α)) (c s : Formula α → Prop)
    (hs : ∀ φ, s φ) (Γ Δ : List (Formula α)) {t : SeqLKTree α}
    (ht : t.IsDerivFrom Γ₀ c s Γ []) :
    (weakAllR Δ t).IsDerivFrom Γ₀ c s Γ Δ := by
  induction Δ with
  | nil => exact ht
  | cons χ Δ' ih => exact .weakR (hs χ) ih

private def seqWeight {α : Type*} (Γ Δ : List (Formula α)) : ℕ :=
  (Γ.map Formula.gateSize).sum + (Δ.map Formula.gateSize).sum

private lemma list_le_sum_of_mem {a : ℕ} {L : List ℕ} (ha : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => simp at ha
  | cons b L' ih =>
    rcases List.mem_cons.mp ha with rfl | h'
    · simp
    · exact (ih h').trans (by simp)

private lemma moveFront_head_eq {α : Type*} {k : ℕ} {L : List α} (hk : k < L.length) :
    moveFront k L = L[k] :: (L.take k ++ L.drop (k + 1)) := by
  simp [moveFront_def, hk]

private lemma seqWeight_moveFront_left {α : Type*} {k : ℕ} {Γ Δ : List (Formula α)}
    (hk : k < Γ.length) :
    seqWeight (moveFront k Γ) Δ = seqWeight Γ Δ := by
  simp only [seqWeight, Nat.add_right_cancel_iff]
  have hsplit : Γ = Γ.take k ++ Γ[k] :: Γ.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  rw [moveFront_head_eq hk]
  conv_rhs => rw [hsplit]
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
  omega

private lemma seqWeight_moveFront_right {α : Type*} {k : ℕ} {Γ Δ : List (Formula α)}
    (hk : k < Δ.length) :
    seqWeight Γ (moveFront k Δ) = seqWeight Γ Δ := by
  simp only [seqWeight, Nat.add_left_cancel_iff]
  have hsplit : Δ = Δ.take k ++ Δ[k] :: Δ.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  rw [moveFront_head_eq hk]
  conv_rhs => rw [hsplit]
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
  omega

/-- Cut-free completeness of `SeqLKTree`: every semantically valid sequent `SequentValid Γ Δ`
over `Formula α` admits a cut-free derivation tree `t.IsCutFreeDeriv Γ Δ`. -/
theorem exists_seqLKTree_cutFree_of_sequentValid {α : Type*} {Γ Δ : List (Formula α)}
    (hvalid : SequentValid Γ Δ) :
    ∃ t : SeqLKTree α, t.IsCutFreeDeriv Γ Δ := by
  classical
  have hbase : ∀ Γ Δ : List (Formula α), seqWeight Γ Δ ≤ 0 → SequentValid Γ Δ →
      ∃ t : SeqLKTree α, t.IsCutFreeDeriv Γ Δ := by
    intro Γ Δ hw hv
    have hL0 : ∀ φ ∈ Γ, φ.gateSize = 0 := fun φ hφ ↦ by
      have hle : φ.gateSize ≤ (Γ.map Formula.gateSize).sum :=
        list_le_sum_of_mem (List.mem_map_of_mem hφ)
      dsimp only [seqWeight] at hw; omega
    have hR0 : ∀ ψ ∈ Δ, ψ.gateSize = 0 := fun ψ hψ ↦ by
      have hle : ψ.gateSize ≤ (Δ.map Formula.gateSize).sum :=
        list_le_sum_of_mem (List.mem_map_of_mem hψ)
      dsimp only [seqWeight] at hw; omega
    by_cases hbot : Formula.bot ∈ Γ
    · obtain ⟨k, hk, hkb⟩ := List.mem_iff_getElem.mp hbot
      let rest := Γ.take k ++ Γ.drop (k + 1)
      refine ⟨.focusL k (dropTailL rest (weakAllR Δ .botL)), .focusL hk ?_⟩
      rw [moveFront_head_eq hk, hkb]
      exact isDeriv_dropTailL ∅ _ _ (fun _ ↦ trivial) .bot rest Δ
        (isDeriv_weakAllR ∅ _ _ (fun _ ↦ trivial) [.bot] Δ (.botL trivial))
    · by_cases htop : Formula.top ∈ Δ
      · obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp htop
        let rest := Δ.take k ++ Δ.drop (k + 1)
        refine ⟨.focusR k (dropTailR rest (weakAllL Γ .topR)), .focusR hk ?_⟩
        rw [moveFront_head_eq hk, hkt]
        exact isDeriv_dropTailR ∅ _ _ (fun _ ↦ trivial) .top Γ rest
          (isDeriv_weakAllL ∅ _ _ (fun _ ↦ trivial) Γ [.top] (.topR trivial))
      · let val : α → Bool := fun x ↦ decide (Formula.var x ∈ Γ)
        have hG : ∀ φ ∈ Γ, φ.eval val = true := fun φ hφ ↦ by
          cases φ with
          | bot => exact absurd hφ hbot
          | top => rfl
          | var x => simp [val, hφ]
          | compl _ | inf _ _ | sup _ _ =>
            have := hL0 _ hφ; simp at this
        obtain ⟨ψ, hψ, hev⟩ := hv val hG
        cases ψ with
        | bot => simp at hev
        | top => exact absurd hψ htop
        | var x =>
          have hxG : Formula.var x ∈ Γ := by simpa [val] using hev
          obtain ⟨k₁, hk₁, hkx⟩ := List.mem_iff_getElem.mp hxG
          obtain ⟨k₂, hk₂, hky⟩ := List.mem_iff_getElem.mp hψ
          let r₁ := Γ.take k₁ ++ Γ.drop (k₁ + 1)
          let r₂ := Δ.take k₂ ++ Δ.drop (k₂ + 1)
          refine ⟨.focusL k₁ (.focusR k₂
            (dropTailL r₁ (dropTailR r₂ (.init (.var x))))),
            .focusL hk₁ (.focusR hk₂ ?_)⟩
          rw [moveFront_head_eq hk₁, hkx, moveFront_head_eq hk₂, hky]
          exact isDeriv_dropTailL ∅ _ _ (fun _ ↦ trivial) (.var x) r₁ (Formula.var x :: r₂)
            (isDeriv_dropTailR ∅ _ _ (fun _ ↦ trivial) (.var x) [.var x] r₂ (.init trivial))
        | compl _ | inf _ _ | sup _ _ =>
          have := hR0 _ hψ; simp at this
  have haux : ∀ w : ℕ, ∀ Γ Δ : List (Formula α), seqWeight Γ Δ ≤ w → SequentValid Γ Δ →
      ∃ t : SeqLKTree α, t.IsCutFreeDeriv Γ Δ := by
    intro w
    induction w with
    | zero => exact hbase
    | succ w ih =>
      intro Γ Δ hw hv
      by_cases hexL : ∃ φ ∈ Γ, 0 < φ.gateSize
      · rcases hexL with ⟨φ, hφ, hg⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hφ
        let rest := Γ.take k ++ Γ.drop (k + 1)
        have hmv := sequentValid_moveFront_left_iff (k := k).mpr hv
        rw [moveFront_head_eq hk] at hmv
        have hwm := seqWeight_moveFront_left (Δ := Δ) hk
        rw [moveFront_head_eq hk] at hwm
        cases hfk : Γ[k] with
        | bot | top | var _ => simp [hfk] at hg
        | compl φ₁ =>
          rw [hfk] at hmv hwm hg
          have hsub : SequentValid rest (φ₁ :: Δ) := fun v hrest ↦ by
            by_cases h1 : φ₁.eval v = true
            · exact ⟨φ₁, List.mem_cons_self, h1⟩
            · obtain ⟨ψ, hψ, hev⟩ := hmv v fun χ hχ ↦ by
                rcases List.mem_cons.mp hχ with rfl | hχ'
                · simp [Bool.eq_false_iff.mpr h1]
                · exact hrest χ hχ'
              exact ⟨ψ, List.mem_cons_of_mem _ hψ, hev⟩
          have hw' : seqWeight rest (φ₁ :: Δ) ≤ w := by
            simp only [seqWeight, rest, List.map_cons, List.sum_cons, gateSize_compl] at hwm hw ⊢
            omega
          obtain ⟨t, ht⟩ := ih rest (φ₁ :: Δ) hw' hsub
          exact ⟨.focusL k (.complL t),
            .focusL hk (by rw [moveFront_head_eq hk, hfk]; exact .complL trivial ht)⟩
        | inf φ₁ φ₂ =>
          rw [hfk] at hmv hwm hg
          have hsub : SequentValid (φ₁ :: φ₂ :: rest) Δ := fun v hpre ↦
            hmv v fun χ hχ ↦ by
              rcases List.mem_cons.mp hχ with rfl | hχ'
              · simp [hpre φ₁ List.mem_cons_self,
                  hpre φ₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
              · exact hpre χ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ'))
          have hw' : seqWeight (φ₁ :: φ₂ :: rest) Δ ≤ w := by
            simp only [seqWeight, rest, List.map_cons, List.sum_cons, gateSize_inf] at hwm hw ⊢
            omega
          obtain ⟨t, ht⟩ := ih (φ₁ :: φ₂ :: rest) Δ hw' hsub
          exact ⟨.focusL k (.infL t),
            .focusL hk (by rw [moveFront_head_eq hk, hfk]; exact .infL trivial ht)⟩
        | sup φ₁ φ₂ =>
          rw [hfk] at hmv hwm hg
          have hsub₁ : SequentValid (φ₁ :: rest) Δ := fun v hpre ↦
            hmv v fun χ hχ ↦ by
              rcases List.mem_cons.mp hχ with rfl | hχ'
              · simp [hpre φ₁ List.mem_cons_self]
              · exact hpre χ (List.mem_cons_of_mem _ hχ')
          have hsub₂ : SequentValid (φ₂ :: rest) Δ := fun v hpre ↦
            hmv v fun χ hχ ↦ by
              rcases List.mem_cons.mp hχ with rfl | hχ'
              · simp [hpre φ₂ List.mem_cons_self]
              · exact hpre χ (List.mem_cons_of_mem _ hχ')
          have hw₁ : seqWeight (φ₁ :: rest) Δ ≤ w := by
            simp only [seqWeight, rest, List.map_cons, List.sum_cons, gateSize_sup] at hwm hw ⊢
            omega
          have hw₂ : seqWeight (φ₂ :: rest) Δ ≤ w := by
            simp only [seqWeight, rest, List.map_cons, List.sum_cons, gateSize_sup] at hwm hw ⊢
            omega
          obtain ⟨t₁, ht₁⟩ := ih (φ₁ :: rest) Δ hw₁ hsub₁
          obtain ⟨t₂, ht₂⟩ := ih (φ₂ :: rest) Δ hw₂ hsub₂
          exact ⟨.focusL k (.supL t₁ t₂),
            .focusL hk (by rw [moveFront_head_eq hk, hfk]; exact .supL trivial ht₁ ht₂)⟩
      · by_cases hexR : ∃ ψ ∈ Δ, 0 < ψ.gateSize
        · rcases hexR with ⟨ψ, hψ, hg⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hψ
          let rest := Δ.take k ++ Δ.drop (k + 1)
          have hmv := sequentValid_moveFront_right_iff (k := k).mpr hv
          rw [moveFront_head_eq hk] at hmv
          have hwm := seqWeight_moveFront_right (Γ := Γ) hk
          rw [moveFront_head_eq hk] at hwm
          cases hfk : Δ[k] with
          | bot | top | var _ => simp [hfk] at hg
          | compl φ₁ =>
            rw [hfk] at hmv hwm hg
            have hsub : SequentValid (φ₁ :: Γ) rest := fun v hpre ↦ by
              obtain ⟨χ, hχ, hev⟩ := hmv v fun η hη ↦ hpre η (List.mem_cons_of_mem _ hη)
              rcases List.mem_cons.mp hχ with rfl | hχ'
              · have h1 := hpre φ₁ List.mem_cons_self
                simp [h1] at hev
              · exact ⟨χ, hχ', hev⟩
            have hw' : seqWeight (φ₁ :: Γ) rest ≤ w := by
              simp only [seqWeight, rest, List.map_cons, List.sum_cons, gateSize_compl] at hwm hw ⊢
              omega
            obtain ⟨t, ht⟩ := ih (φ₁ :: Γ) rest hw' hsub
            exact ⟨.focusR k (.complR t),
              .focusR hk (by rw [moveFront_head_eq hk, hfk]; exact .complR trivial ht)⟩
          | inf φ₁ φ₂ =>
            rw [hfk] at hmv hwm hg
            have hsub₁ : SequentValid Γ (φ₁ :: rest) := fun v hG ↦ by
              obtain ⟨χ, hχ, hev⟩ := hmv v hG
              rcases List.mem_cons.mp hχ with rfl | hχ'
              · exact ⟨φ₁, List.mem_cons_self, by simp_all⟩
              · exact ⟨χ, List.mem_cons_of_mem _ hχ', hev⟩
            have hsub₂ : SequentValid Γ (φ₂ :: rest) := fun v hG ↦ by
              obtain ⟨χ, hχ, hev⟩ := hmv v hG
              rcases List.mem_cons.mp hχ with rfl | hχ'
              · exact ⟨φ₂, List.mem_cons_self, by simp_all⟩
              · exact ⟨χ, List.mem_cons_of_mem _ hχ', hev⟩
            have hw₁ : seqWeight Γ (φ₁ :: rest) ≤ w := by
              simp only [seqWeight, rest, List.map_cons, List.sum_cons, gateSize_inf] at hwm hw ⊢
              omega
            have hw₂ : seqWeight Γ (φ₂ :: rest) ≤ w := by
              simp only [seqWeight, rest, List.map_cons, List.sum_cons, gateSize_inf] at hwm hw ⊢
              omega
            obtain ⟨t₁, ht₁⟩ := ih Γ (φ₁ :: rest) hw₁ hsub₁
            obtain ⟨t₂, ht₂⟩ := ih Γ (φ₂ :: rest) hw₂ hsub₂
            exact ⟨.focusR k (.infR t₁ t₂),
              .focusR hk (by rw [moveFront_head_eq hk, hfk]; exact .infR trivial ht₁ ht₂)⟩
          | sup φ₁ φ₂ =>
            rw [hfk] at hmv hwm hg
            have hsub : SequentValid Γ (φ₁ :: φ₂ :: rest) := fun v hG ↦ by
              obtain ⟨χ, hχ, hev⟩ := hmv v hG
              rcases List.mem_cons.mp hχ with rfl | hχ'
              · have hor : φ₁.eval v = true ∨ φ₂.eval v = true := by
                  rw [eval_sup] at hev; revert hev; cases φ₁.eval v <;> cases φ₂.eval v <;> simp
                rcases hor with h1 | h2
                · exact ⟨φ₁, List.mem_cons_self, h1⟩
                · exact ⟨φ₂, List.mem_cons_of_mem _ List.mem_cons_self, h2⟩
              · exact ⟨χ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ'), hev⟩
            have hw' : seqWeight Γ (φ₁ :: φ₂ :: rest) ≤ w := by
              simp only [seqWeight, rest, List.map_cons, List.sum_cons, gateSize_sup] at hwm hw ⊢
              omega
            obtain ⟨t, ht⟩ := ih Γ (φ₁ :: φ₂ :: rest) hw' hsub
            exact ⟨.focusR k (.supR t),
              .focusR hk (by rw [moveFront_head_eq hk, hfk]; exact .supR trivial ht)⟩
        · have hw0 : seqWeight Γ Δ ≤ 0 := by
            have h1 : (Γ.map Formula.gateSize).sum = 0 := List.sum_eq_zero fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨φ, hφ, rfl⟩
              by_contra hne; exact hexL ⟨φ, hφ, Nat.pos_of_ne_zero hne⟩
            have h2 : (Δ.map Formula.gateSize).sum = 0 := List.sum_eq_zero fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨ψ, hψ, rfl⟩
              by_contra hne; exact hexR ⟨ψ, hψ, Nat.pos_of_ne_zero hne⟩
            dsimp only [seqWeight]; omega
          exact hbase Γ Δ hw0 hv
  exact haux (seqWeight Γ Δ) Γ Δ le_rfl hvalid

/-- Cut-free completeness of `SeqLKTree` for single propositional tautologies. -/
theorem exists_seqLKTree_cutFree_of_isTautology {α : Type*} {φ : Formula α}
    (htaut : φ.IsTautology) :
    ∃ t : SeqLKTree α, t.IsCutFreeDeriv [] [φ] :=
  exists_seqLKTree_cutFree_of_sequentValid (sequentValid_nil_singleton_iff.mpr htaut)

/-- Concrete non-vacuity witness for `SeqLKTree`: `x₀ ∨ ¬x₀` has a cut-free derivation tree while
the atom `x₀` admits no derivation from empty premises. -/
theorem exists_seqLKTree_cutFree_witness :
    ∃ (φ ψ : Formula ℕ) (t : SeqLKTree ℕ),
      t.IsCutFreeDeriv [] [φ] ∧ ¬ ∃ t' : SeqLKTree ℕ, t'.IsLKDerivFrom ∅ [] [ψ] := by
  refine ⟨(Formula.var 0).sup (Formula.var 0).compl, Formula.var 0,
    .supR (.focusR 1 (.complR (.init (Formula.var 0)))), ?_, ?_⟩
  · exact .supR trivial (.focusR (by simp) (.complR trivial (.init trivial)))
  · rintro ⟨t', ht'⟩
    have hsound := ht'.sound (fun _ h ↦ False.elim h)
    rw [sequentValid_nil_singleton_iff] at hsound
    exact Bool.false_ne_true (hsound (fun _ ↦ false))

end CutFreeCompleteness

end BooleanCircuit.Formula
