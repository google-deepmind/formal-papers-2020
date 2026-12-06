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

public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Distributive Full Lambek Calculus with Modal Operators and Ternary Kripke Semantics

This module formalizes Section 2 of `arXiv:2003.09975`:
1. Propositional syntax `Formula P` for the distributive full Lambek calculus with modal
   operators $\Box$ and $\Diamond$, uniform substitution, and sequents $\varphi \vdash \psi$.
2. Substructural normal distributive modal logics (`IsSubstructuralModalLogic`, Definition 2.1) and
   the minimal logic $\mathbf{L}_{\mathbf{K}}$ (`minimalLogic`).
3. Ternary Kripke frames with binary modal relations (`TernaryKripkeFrame`, Definition 2.2),
   Kripke models (`KripkeModel`, Definition 2.3), upward persistence of satisfaction, frame
   validity, frame/class logics, and Kripke completeness (`IsKripkeComplete`, Definition 2.4).
4. Soundness of `classLog` (`isSubstructuralModalLogic_classLog`, Theorem 2.5), bounded morphisms
   and $p$-morphisms (`BoundedMorphism`, `IsPMorphism`, Definition 2.6), and truth/logic
   preservation (`ModelBoundedMorphism.forces_iff`, `IsPMorphism.frameLog_subset`,
   `FrameIso.frameLog_eq`, Lemma 2.7).

## Main declarations

- `Formula`, `Formula.subst`, `Formula.substOne`, `Sequent`: propositional language and sequents.
- `IsSubstructuralModalLogic`, `minimalLogic`, `isSubstructuralModalLogic_minimalLogic`:
  substructural normal distributive modal logics and the minimal logic $\mathbf{L}_{\mathbf{K}}$.
- `TernaryKripkeFrame`, `KripkeModel`, `KripkeModel.Forces`, `TernaryKripkeFrame.Valid`,
  `frameLog`, `classLog`, `logicFrames`, `IsKripkeComplete`: ternary relational semantics.
- `isSubstructuralModalLogic_classLog`: soundness of ternary Kripke semantics.
- `BoundedMorphism`, `IsPMorphism`, `FrameIso`, `ModelBoundedMorphism`,
  `ModelBoundedMorphism.forces_iff`, `IsPMorphism.frameLog_subset`, `FrameIso.frameLog_eq`:
  bounded morphisms, $p$-morphisms, and truth invariance.

## Source correspondence

From `Rogozin.tex` (Section 2):

- Language (`Rogozin.tex:108-119`): `Formula`, `Formula.subst`, `Sequent`.
- Definition 2.1 (`Rogozin.tex:122-202`): `IsSubstructuralModalLogic`.
- Definition 2.2 (`Rogozin.tex:208-220`): `TernaryKripkeFrame`.
- Definition 2.3 (`Rogozin.tex:225-241`): `KripkeModel`, `KripkeModel.Forces`, `KripkeModel.Valid`.
- Definition 2.4 (`Rogozin.tex:245-253`) & $\mathbf{L}_{\mathbf{K}}$ (`Rogozin.tex:254`):
  `TernaryKripkeFrame.Valid`, `frameLog`, `classLog`, `logicFrames`, `IsKripkeComplete`,
  `minimalLogic`.
- Theorem 2.5 (`Rogozin.tex:258-265`): `isSubstructuralModalLogic_classLog`.
- Definition 2.6 (`Rogozin.tex:269-280`): `BoundedMorphism`, `IsPMorphism`, `ModelBoundedMorphism`.
- Lemma 2.7 (`Rogozin.tex:288-296`): `ModelBoundedMorphism.forces_iff`,
  `IsPMorphism.frameLog_subset`, `FrameIso.frameLog_eq`.

See `README.md` (`## Formalization Notes`) for minor typographical adjustments in Section 2
definitions.
-/

@[expose] public section

namespace Papers.arxiv_2003_09975

/-! ### Propositional Syntax, Substitution, and Sequents -/

/-- Formulas of the distributive full Lambek calculus with modal operators $\Box$ and $\Diamond$
over a type `P` of propositional variables. -/
inductive Formula (P : Type*) : Type _
  | bot : Formula P
  | top : Formula P
  | one : Formula P
  | var (p : P) : Formula P
  | mul (φ ψ : Formula P) : Formula P
  | ldiv (φ ψ : Formula P) : Formula P
  | rdiv (φ ψ : Formula P) : Formula P
  | or (φ ψ : Formula P) : Formula P
  | and (φ ψ : Formula P) : Formula P
  | box (φ : Formula P) : Formula P
  | diamond (φ : Formula P) : Formula P
  deriving DecidableEq

namespace Formula

/-- Simultaneous uniform substitution `σ : P → Formula Q` applied to a formula. -/
def subst {P Q : Type*} (σ : P → Formula Q) : Formula P → Formula Q
  | .bot => .bot
  | .top => .top
  | .one => .one
  | .var p => σ p
  | .mul φ ψ => .mul (subst σ φ) (subst σ ψ)
  | .ldiv φ ψ => .ldiv (subst σ φ) (subst σ ψ)
  | .rdiv φ ψ => .rdiv (subst σ φ) (subst σ ψ)
  | .or φ ψ => .or (subst σ φ) (subst σ ψ)
  | .and φ ψ => .and (subst σ φ) (subst σ ψ)
  | .box φ => .box (subst σ φ)
  | .diamond φ => .diamond (subst σ φ)

@[simp] lemma subst_bot {P Q : Type*} (σ : P → Formula Q) :
    subst σ (.bot : Formula P) = .bot := rfl

@[simp] lemma subst_top {P Q : Type*} (σ : P → Formula Q) :
    subst σ (.top : Formula P) = .top := rfl

@[simp] lemma subst_one {P Q : Type*} (σ : P → Formula Q) :
    subst σ (.one : Formula P) = .one := rfl

@[simp] lemma subst_var {P Q : Type*} (σ : P → Formula Q) (p : P) :
    subst σ (.var p) = σ p := rfl

@[simp] lemma subst_mul {P Q : Type*} (σ : P → Formula Q) (φ ψ : Formula P) :
    subst σ (.mul φ ψ) = .mul (subst σ φ) (subst σ ψ) := rfl

@[simp] lemma subst_ldiv {P Q : Type*} (σ : P → Formula Q) (φ ψ : Formula P) :
    subst σ (.ldiv φ ψ) = .ldiv (subst σ φ) (subst σ ψ) := rfl

@[simp] lemma subst_rdiv {P Q : Type*} (σ : P → Formula Q) (φ ψ : Formula P) :
    subst σ (.rdiv φ ψ) = .rdiv (subst σ φ) (subst σ ψ) := rfl

@[simp] lemma subst_or {P Q : Type*} (σ : P → Formula Q) (φ ψ : Formula P) :
    subst σ (.or φ ψ) = .or (subst σ φ) (subst σ ψ) := rfl

@[simp] lemma subst_and {P Q : Type*} (σ : P → Formula Q) (φ ψ : Formula P) :
    subst σ (.and φ ψ) = .and (subst σ φ) (subst σ ψ) := rfl

@[simp] lemma subst_box {P Q : Type*} (σ : P → Formula Q) (φ : Formula P) :
    subst σ (.box φ) = .box (subst σ φ) := rfl

@[simp] lemma subst_diamond {P Q : Type*} (σ : P → Formula Q) (φ : Formula P) :
    subst σ (.diamond φ) = .diamond (subst σ φ) := rfl

/-- Single-variable uniform substitution $\varphi[p := \gamma]$. -/
def substOne {P : Type*} [DecidableEq P] (p : P) (γ : Formula P) (φ : Formula P) : Formula P :=
  subst (fun q ↦ if q = p then γ else .var q) φ

/-- Substitution by the identity variable map fixes every formula. -/
@[simp] theorem subst_id {P : Type*} (φ : Formula P) : subst Formula.var φ = φ := by
  induction φ with
  | bot | top | one | var => rfl
  | mul φ ψ ih1 ih2 => simp [ih1, ih2]
  | ldiv φ ψ ih1 ih2 => simp [ih1, ih2]
  | rdiv φ ψ ih1 ih2 => simp [ih1, ih2]
  | or φ ψ ih1 ih2 => simp [ih1, ih2]
  | and φ ψ ih1 ih2 => simp [ih1, ih2]
  | box φ ih => simp [ih]
  | diamond φ ih => simp [ih]

/-- Composition of simultaneous substitutions. -/
theorem subst_subst {P Q R : Type*} (τ : Q → Formula R) (σ : P → Formula Q) (φ : Formula P) :
    subst τ (subst σ φ) = subst (fun p ↦ subst τ (σ p)) φ := by
  induction φ with
  | bot | top | one | var => rfl
  | mul φ ψ ih1 ih2 => simp [ih1, ih2]
  | ldiv φ ψ ih1 ih2 => simp [ih1, ih2]
  | rdiv φ ψ ih1 ih2 => simp [ih1, ih2]
  | or φ ψ ih1 ih2 => simp [ih1, ih2]
  | and φ ψ ih1 ih2 => simp [ih1, ih2]
  | box φ ih => simp [ih]
  | diamond φ ih => simp [ih]

end Formula

/-- A sequent $\varphi \vdash \psi$ in the propositional language over `P`. -/
@[ext]
structure Sequent (P : Type*) where
  /-- Antecedent formula $\varphi$. -/
  lhs : Formula P
  /-- Succedent formula $\psi$. -/
  rhs : Formula P
  deriving DecidableEq

/-- Simultaneous substitution applied to both sides of a sequent. -/
def Sequent.subst {P Q : Type*} (σ : P → Formula Q) (s : Sequent P) : Sequent Q :=
  ⟨s.lhs.subst σ, s.rhs.subst σ⟩

@[simp] lemma Sequent.subst_mk {P Q : Type*} (σ : P → Formula Q) (φ ψ : Formula P) :
    Sequent.subst σ ⟨φ, ψ⟩ = ⟨φ.subst σ, ψ.subst σ⟩ := rfl

@[simp] lemma Sequent.lhs_subst {P Q : Type*} (σ : P → Formula Q) (s : Sequent P) :
    (s.subst σ).lhs = s.lhs.subst σ := rfl

@[simp] lemma Sequent.rhs_subst {P Q : Type*} (σ : P → Formula Q) (s : Sequent P) :
    (s.subst σ).rhs = s.rhs.subst σ := rfl

/-! ### Substructural Normal Distributive Modal Logics and $\mathbf{L}_{\mathbf{K}}$ -/

/-- A set `Λ : Set (Sequent P)` of sequents is a **substructural normal distributive modal logic**
if it contains all identity, bounded distributive lattice, associative unital product, and
normal modal axioms, and is closed under cut, uniform substitution, disjunction elimination,
conjunction introduction, left/right residuation, and modal monotonicity. -/
structure IsSubstructuralModalLogic {P : Type*} (Λ : Set (Sequent P)) : Prop where
  /-- Identity axiom $p \vdash p$. -/
  id_mem : ∀ p : P, ⟨.var p, .var p⟩ ∈ Λ
  /-- Bottom axiom $\bot \vdash p$. -/
  bot_mem : ∀ p : P, ⟨.bot, .var p⟩ ∈ Λ
  /-- Top axiom $p \vdash \top$. -/
  top_mem : ∀ p : P, ⟨.var p, .top⟩ ∈ Λ
  /-- Left disjunction introduction $p_1 \vdash p_1 \lor p_2$. -/
  or_inl_mem : ∀ p q : P, ⟨.var p, .or (.var p) (.var q)⟩ ∈ Λ
  /-- Right disjunction introduction $p_2 \vdash p_1 \lor p_2$. -/
  or_inr_mem : ∀ p q : P, ⟨.var q, .or (.var p) (.var q)⟩ ∈ Λ
  /-- Left conjunction elimination $p_1 \land p_2 \vdash p_1$. -/
  and_inl_mem : ∀ p q : P, ⟨.and (.var p) (.var q), .var p⟩ ∈ Λ
  /-- Right conjunction elimination $p_1 \land p_2 \vdash p_2$. -/
  and_inr_mem : ∀ p q : P, ⟨.and (.var p) (.var q), .var q⟩ ∈ Λ
  /-- Distributivity axiom $p \land (q \lor r) \vdash (p \land q) \lor (p \land r)$. -/
  distrib_mem : ∀ p q r : P,
    ⟨.and (.var p) (.or (.var q) (.var r)),
      .or (.and (.var p) (.var q)) (.and (.var p) (.var r))⟩ ∈ Λ
  /-- Left associativity $(p \bullet q) \bullet r \vdash p \bullet (q \bullet r)$. -/
  mul_assoc_left_mem : ∀ p q r : P,
    ⟨.mul (.mul (.var p) (.var q)) (.var r), .mul (.var p) (.mul (.var q) (.var r))⟩ ∈ Λ
  /-- Right associativity $p \bullet (q \bullet r) \vdash (p \bullet q) \bullet r$. -/
  mul_assoc_right_mem : ∀ p q r : P,
    ⟨.mul (.var p) (.mul (.var q) (.var r)), .mul (.mul (.var p) (.var q)) (.var r)⟩ ∈ Λ
  /-- Right identity elimination $p \bullet \mathbf{1} \vdash p$. -/
  mul_one_left_mem : ∀ p : P, ⟨.mul (.var p) .one, .var p⟩ ∈ Λ
  /-- Right identity introduction $p \vdash p \bullet \mathbf{1}$. -/
  mul_one_right_mem : ∀ p : P, ⟨.var p, .mul (.var p) .one⟩ ∈ Λ
  /-- Left identity elimination $\mathbf{1} \bullet p \vdash p$. -/
  one_mul_left_mem : ∀ p : P, ⟨.mul .one (.var p), .var p⟩ ∈ Λ
  /-- Left identity introduction $p \vdash \mathbf{1} \bullet p$. -/
  one_mul_right_mem : ∀ p : P, ⟨.var p, .mul .one (.var p)⟩ ∈ Λ
  /-- Possibility join distribution $\Diamond(p \lor q) \vdash \Diamond p \lor \Diamond q$. -/
  diamond_or_mem : ∀ p q : P,
    ⟨.diamond (.or (.var p) (.var q)), .or (.diamond (.var p)) (.diamond (.var q))⟩ ∈ Λ
  /-- Possibility bottom axiom $\Diamond \bot \vdash \bot$. -/
  diamond_bot_mem : ⟨.diamond .bot, .bot⟩ ∈ Λ
  /-- Necessity meet distribution $\Box p \land \Box q \vdash \Box(p \land q)$. -/
  box_and_mem : ∀ p q : P,
    ⟨.and (.box (.var p)) (.box (.var q)), .box (.and (.var p) (.var q))⟩ ∈ Λ
  /-- Necessity top axiom $\top \vdash \Box \top$. -/
  box_top_mem : ⟨.top, .box .top⟩ ∈ Λ
  /-- Weak normality / promotion $\Box p \bullet \Box q \vdash \Box(p \bullet q)$. -/
  box_mul_mem : ∀ p q : P,
    ⟨.mul (.box (.var p)) (.box (.var q)), .box (.mul (.var p) (.var q))⟩ ∈ Λ
  /-- Cut rule: $\varphi \vdash \psi$ and $\psi \vdash \theta$ yield $\varphi \vdash \theta$. -/
  cut : ∀ {φ ψ θ : Formula P}, ⟨φ, ψ⟩ ∈ Λ → ⟨ψ, θ⟩ ∈ Λ → ⟨φ, θ⟩ ∈ Λ
  /-- Uniform substitution rule. -/
  subst_closed : ∀ {s : Sequent P} (σ : P → Formula P), s ∈ Λ → s.subst σ ∈ Λ
  /-- Disjunction elimination: $\varphi \vdash \psi$ and $\theta \vdash \psi$ yield
  $\varphi \lor \theta \vdash \psi$. -/
  or_elim : ∀ {φ ψ θ : Formula P}, ⟨φ, ψ⟩ ∈ Λ → ⟨θ, ψ⟩ ∈ Λ → ⟨.or φ θ, ψ⟩ ∈ Λ
  /-- Conjunction introduction: $\varphi \vdash \psi$ and $\varphi \vdash \theta$ yield
  $\varphi \vdash \psi \land \theta$. -/
  and_intro : ∀ {φ ψ θ : Formula P}, ⟨φ, ψ⟩ ∈ Λ → ⟨φ, θ⟩ ∈ Λ → ⟨φ, .and ψ θ⟩ ∈ Λ
  /-- Left residuation:
  $\varphi \bullet \theta \vdash \psi \iff \theta \vdash \varphi \setminus \psi$. -/
  ldiv_adj : ∀ {φ θ ψ : Formula P}, ⟨.mul φ θ, ψ⟩ ∈ Λ ↔ ⟨θ, .ldiv φ ψ⟩ ∈ Λ
  /-- Right residuation:
  $\varphi \bullet \theta \vdash \psi \iff \varphi \vdash \psi / \theta$. -/
  rdiv_adj : ∀ {φ θ ψ : Formula P}, ⟨.mul φ θ, ψ⟩ ∈ Λ ↔ ⟨φ, .rdiv ψ θ⟩ ∈ Λ
  /-- Necessity monotonicity: $\varphi \vdash \psi$ yields $\Box \varphi \vdash \Box \psi$. -/
  box_mono : ∀ {φ ψ : Formula P}, ⟨φ, ψ⟩ ∈ Λ → ⟨.box φ, .box ψ⟩ ∈ Λ
  /-- Possibility monotonicity:
  $\varphi \vdash \psi$ yields $\Diamond \varphi \vdash \Diamond \psi$. -/
  diamond_mono : ∀ {φ ψ : Formula P}, ⟨φ, ψ⟩ ∈ Λ → ⟨.diamond φ, .diamond ψ⟩ ∈ Λ

/-- Inductive derivability relation defining the minimal substructural distributive normal
modal logic $\mathbf{L}_{\mathbf{K}}$. -/
inductive MinimalDerivable {P : Type*} : Sequent P → Prop
  | id (p : P) : MinimalDerivable ⟨.var p, .var p⟩
  | bot (p : P) : MinimalDerivable ⟨.bot, .var p⟩
  | top (p : P) : MinimalDerivable ⟨.var p, .top⟩
  | or_inl (p q : P) : MinimalDerivable ⟨.var p, .or (.var p) (.var q)⟩
  | or_inr (p q : P) : MinimalDerivable ⟨.var q, .or (.var p) (.var q)⟩
  | and_inl (p q : P) : MinimalDerivable ⟨.and (.var p) (.var q), .var p⟩
  | and_inr (p q : P) : MinimalDerivable ⟨.and (.var p) (.var q), .var q⟩
  | distrib (p q r : P) :
      MinimalDerivable ⟨.and (.var p) (.or (.var q) (.var r)),
        .or (.and (.var p) (.var q)) (.and (.var p) (.var r))⟩
  | mul_assoc_left (p q r : P) :
      MinimalDerivable ⟨.mul (.mul (.var p) (.var q)) (.var r),
        .mul (.var p) (.mul (.var q) (.var r))⟩
  | mul_assoc_right (p q r : P) :
      MinimalDerivable ⟨.mul (.var p) (.mul (.var q) (.var r)),
        .mul (.mul (.var p) (.var q)) (.var r)⟩
  | mul_one_left (p : P) : MinimalDerivable ⟨.mul (.var p) .one, .var p⟩
  | mul_one_right (p : P) : MinimalDerivable ⟨.var p, .mul (.var p) .one⟩
  | one_mul_left (p : P) : MinimalDerivable ⟨.mul .one (.var p), .var p⟩
  | one_mul_right (p : P) : MinimalDerivable ⟨.var p, .mul .one (.var p)⟩
  | diamond_or (p q : P) :
      MinimalDerivable ⟨.diamond (.or (.var p) (.var q)),
        .or (.diamond (.var p)) (.diamond (.var q))⟩
  | diamond_bot : MinimalDerivable ⟨.diamond .bot, .bot⟩
  | box_and (p q : P) :
      MinimalDerivable ⟨.and (.box (.var p)) (.box (.var q)), .box (.and (.var p) (.var q))⟩
  | box_top : MinimalDerivable ⟨.top, .box .top⟩
  | box_mul (p q : P) :
      MinimalDerivable ⟨.mul (.box (.var p)) (.box (.var q)), .box (.mul (.var p) (.var q))⟩
  | cut {φ ψ θ : Formula P} :
      MinimalDerivable ⟨φ, ψ⟩ → MinimalDerivable ⟨ψ, θ⟩ → MinimalDerivable ⟨φ, θ⟩
  | subst {s : Sequent P} (σ : P → Formula P) :
      MinimalDerivable s → MinimalDerivable (s.subst σ)
  | or_elim {φ ψ θ : Formula P} :
      MinimalDerivable ⟨φ, ψ⟩ → MinimalDerivable ⟨θ, ψ⟩ → MinimalDerivable ⟨.or φ θ, ψ⟩
  | and_intro {φ ψ θ : Formula P} :
      MinimalDerivable ⟨φ, ψ⟩ → MinimalDerivable ⟨φ, θ⟩ → MinimalDerivable ⟨φ, .and ψ θ⟩
  | ldiv_to {φ θ ψ : Formula P} :
      MinimalDerivable ⟨.mul φ θ, ψ⟩ → MinimalDerivable ⟨θ, .ldiv φ ψ⟩
  | ldiv_from {φ θ ψ : Formula P} :
      MinimalDerivable ⟨θ, .ldiv φ ψ⟩ → MinimalDerivable ⟨.mul φ θ, ψ⟩
  | rdiv_to {φ θ ψ : Formula P} :
      MinimalDerivable ⟨.mul φ θ, ψ⟩ → MinimalDerivable ⟨φ, .rdiv ψ θ⟩
  | rdiv_from {φ θ ψ : Formula P} :
      MinimalDerivable ⟨φ, .rdiv ψ θ⟩ → MinimalDerivable ⟨.mul φ θ, ψ⟩
  | box_mono {φ ψ : Formula P} :
      MinimalDerivable ⟨φ, ψ⟩ → MinimalDerivable ⟨.box φ, .box ψ⟩
  | diamond_mono {φ ψ : Formula P} :
      MinimalDerivable ⟨φ, ψ⟩ → MinimalDerivable ⟨.diamond φ, .diamond ψ⟩

/-- The minimal substructural distributive normal modal logic $\mathbf{L}_{\mathbf{K}}$. -/
def minimalLogic (P : Type*) : Set (Sequent P) := {s | MinimalDerivable s}

/-- `minimalLogic P` ($\mathbf{L}_{\mathbf{K}}$) is a substructural normal distributive modal
logic. -/
theorem isSubstructuralModalLogic_minimalLogic (P : Type*) :
    IsSubstructuralModalLogic (minimalLogic P) where
  id_mem := MinimalDerivable.id
  bot_mem := MinimalDerivable.bot
  top_mem := MinimalDerivable.top
  or_inl_mem := MinimalDerivable.or_inl
  or_inr_mem := MinimalDerivable.or_inr
  and_inl_mem := MinimalDerivable.and_inl
  and_inr_mem := MinimalDerivable.and_inr
  distrib_mem := MinimalDerivable.distrib
  mul_assoc_left_mem := MinimalDerivable.mul_assoc_left
  mul_assoc_right_mem := MinimalDerivable.mul_assoc_right
  mul_one_left_mem := MinimalDerivable.mul_one_left
  mul_one_right_mem := MinimalDerivable.mul_one_right
  one_mul_left_mem := MinimalDerivable.one_mul_left
  one_mul_right_mem := MinimalDerivable.one_mul_right
  diamond_or_mem := MinimalDerivable.diamond_or
  diamond_bot_mem := MinimalDerivable.diamond_bot
  box_and_mem := MinimalDerivable.box_and
  box_top_mem := MinimalDerivable.box_top
  box_mul_mem := MinimalDerivable.box_mul
  cut := MinimalDerivable.cut
  subst_closed := MinimalDerivable.subst
  or_elim := MinimalDerivable.or_elim
  and_intro := MinimalDerivable.and_intro
  ldiv_adj := ⟨MinimalDerivable.ldiv_to, MinimalDerivable.ldiv_from⟩
  rdiv_adj := ⟨MinimalDerivable.rdiv_to, MinimalDerivable.rdiv_from⟩
  box_mono := MinimalDerivable.box_mono
  diamond_mono := MinimalDerivable.diamond_mono

/-- Minimality of $\mathbf{L}_{\mathbf{K}}$: `minimalLogic P` is contained in every
substructural normal distributive modal logic. -/
theorem minimalLogic_subset_of_isSubstructuralModalLogic {P : Type*} {Λ : Set (Sequent P)}
    (hΛ : IsSubstructuralModalLogic Λ) : minimalLogic P ⊆ Λ := by
  intro s hs
  induction hs with
  | id p => exact hΛ.id_mem p
  | bot p => exact hΛ.bot_mem p
  | top p => exact hΛ.top_mem p
  | or_inl p q => exact hΛ.or_inl_mem p q
  | or_inr p q => exact hΛ.or_inr_mem p q
  | and_inl p q => exact hΛ.and_inl_mem p q
  | and_inr p q => exact hΛ.and_inr_mem p q
  | distrib p q r => exact hΛ.distrib_mem p q r
  | mul_assoc_left p q r => exact hΛ.mul_assoc_left_mem p q r
  | mul_assoc_right p q r => exact hΛ.mul_assoc_right_mem p q r
  | mul_one_left p => exact hΛ.mul_one_left_mem p
  | mul_one_right p => exact hΛ.mul_one_right_mem p
  | one_mul_left p => exact hΛ.one_mul_left_mem p
  | one_mul_right p => exact hΛ.one_mul_right_mem p
  | diamond_or p q => exact hΛ.diamond_or_mem p q
  | diamond_bot => exact hΛ.diamond_bot_mem
  | box_and p q => exact hΛ.box_and_mem p q
  | box_top => exact hΛ.box_top_mem
  | box_mul p q => exact hΛ.box_mul_mem p q
  | cut _ _ ih1 ih2 => exact hΛ.cut ih1 ih2
  | subst σ _ ih => exact hΛ.subst_closed σ ih
  | or_elim _ _ ih1 ih2 => exact hΛ.or_elim ih1 ih2
  | and_intro _ _ ih1 ih2 => exact hΛ.and_intro ih1 ih2
  | ldiv_to _ ih => exact hΛ.ldiv_adj.mp ih
  | ldiv_from _ ih => exact hΛ.ldiv_adj.mpr ih
  | rdiv_to _ ih => exact hΛ.rdiv_adj.mp ih
  | rdiv_from _ ih => exact hΛ.rdiv_adj.mpr ih
  | box_mono _ ih => exact hΛ.box_mono ih
  | diamond_mono _ ih => exact hΛ.diamond_mono ih

/-- Extension of $\mathbf{L}_{\mathbf{K}}$ by an arbitrary set of axiom sequents $\Delta$,
closed under all structural and modal inference rules. -/
inductive ExtDerivable {P : Type*} (Δ : Set (Sequent P)) : Sequent P → Prop
  | of_minimal {s : Sequent P} : MinimalDerivable s → ExtDerivable Δ s
  | of_axiom {s : Sequent P} : s ∈ Δ → ExtDerivable Δ s
  | cut {φ ψ θ : Formula P} :
      ExtDerivable Δ ⟨φ, ψ⟩ → ExtDerivable Δ ⟨ψ, θ⟩ → ExtDerivable Δ ⟨φ, θ⟩
  | subst {s : Sequent P} (σ : P → Formula P) :
      ExtDerivable Δ s → ExtDerivable Δ (s.subst σ)
  | or_elim {φ ψ θ : Formula P} :
      ExtDerivable Δ ⟨φ, ψ⟩ → ExtDerivable Δ ⟨θ, ψ⟩ → ExtDerivable Δ ⟨.or φ θ, ψ⟩
  | and_intro {φ ψ θ : Formula P} :
      ExtDerivable Δ ⟨φ, ψ⟩ → ExtDerivable Δ ⟨φ, θ⟩ → ExtDerivable Δ ⟨φ, .and ψ θ⟩
  | ldiv_to {φ θ ψ : Formula P} :
      ExtDerivable Δ ⟨.mul φ θ, ψ⟩ → ExtDerivable Δ ⟨θ, .ldiv φ ψ⟩
  | ldiv_from {φ θ ψ : Formula P} :
      ExtDerivable Δ ⟨θ, .ldiv φ ψ⟩ → ExtDerivable Δ ⟨.mul φ θ, ψ⟩
  | rdiv_to {φ θ ψ : Formula P} :
      ExtDerivable Δ ⟨.mul φ θ, ψ⟩ → ExtDerivable Δ ⟨φ, .rdiv ψ θ⟩
  | rdiv_from {φ θ ψ : Formula P} :
      ExtDerivable Δ ⟨φ, .rdiv ψ θ⟩ → ExtDerivable Δ ⟨.mul φ θ, ψ⟩
  | box_mono {φ ψ : Formula P} :
      ExtDerivable Δ ⟨φ, ψ⟩ → ExtDerivable Δ ⟨.box φ, .box ψ⟩
  | diamond_mono {φ ψ : Formula P} :
      ExtDerivable Δ ⟨φ, ψ⟩ → ExtDerivable Δ ⟨.diamond φ, .diamond ψ⟩

/-- The logic $\mathbf{L}_{\mathbf{K}} \oplus \Delta$ generated by adding `Δ` to
$\mathbf{L}_{\mathbf{K}}$. -/
def logicPlus {P : Type*} (Δ : Set (Sequent P)) : Set (Sequent P) := {s | ExtDerivable Δ s}

/-- `logicPlus Δ` is a substructural normal distributive modal logic containing `Δ`. -/
theorem isSubstructuralModalLogic_logicPlus {P : Type*} (Δ : Set (Sequent P)) :
    IsSubstructuralModalLogic (logicPlus Δ) where
  id_mem p := .of_minimal (.id p)
  bot_mem p := .of_minimal (.bot p)
  top_mem p := .of_minimal (.top p)
  or_inl_mem p q := .of_minimal (.or_inl p q)
  or_inr_mem p q := .of_minimal (.or_inr p q)
  and_inl_mem p q := .of_minimal (.and_inl p q)
  and_inr_mem p q := .of_minimal (.and_inr p q)
  distrib_mem p q r := .of_minimal (.distrib p q r)
  mul_assoc_left_mem p q r := .of_minimal (.mul_assoc_left p q r)
  mul_assoc_right_mem p q r := .of_minimal (.mul_assoc_right p q r)
  mul_one_left_mem p := .of_minimal (.mul_one_left p)
  mul_one_right_mem p := .of_minimal (.mul_one_right p)
  one_mul_left_mem p := .of_minimal (.one_mul_left p)
  one_mul_right_mem p := .of_minimal (.one_mul_right p)
  diamond_or_mem p q := .of_minimal (.diamond_or p q)
  diamond_bot_mem := .of_minimal .diamond_bot
  box_and_mem p q := .of_minimal (.box_and p q)
  box_top_mem := .of_minimal .box_top
  box_mul_mem p q := .of_minimal (.box_mul p q)
  cut := ExtDerivable.cut
  subst_closed := ExtDerivable.subst
  or_elim := ExtDerivable.or_elim
  and_intro := ExtDerivable.and_intro
  ldiv_adj := ⟨ExtDerivable.ldiv_to, ExtDerivable.ldiv_from⟩
  rdiv_adj := ⟨ExtDerivable.rdiv_to, ExtDerivable.rdiv_from⟩
  box_mono := ExtDerivable.box_mono
  diamond_mono := ExtDerivable.diamond_mono

/-! ### Ternary Kripke Frames and Models -/

/-- A **ternary Kripke frame** $\mathcal{F} = \langle W, \le, R, R_\Box, R_\Diamond, \mathcal{O}
\rangle$ on a partially ordered set of worlds `W`. -/
structure TernaryKripkeFrame (W : Type*) [PartialOrder W] where
  /-- Ternary accessibility relation $R \subseteq W^3$ interpreting product and residuals. -/
  rel : W → W → W → Prop
  /-- Binary accessibility relation $R_\Box \subseteq W^2$ interpreting $\Box$. -/
  boxRel : W → W → Prop
  /-- Binary accessibility relation $R_\Diamond \subseteq W^2$ interpreting $\Diamond$. -/
  diamondRel : W → W → Prop
  /-- Distinguished unit subset $\mathcal{O} \subseteq W$ interpreting $\mathbf{1}$. -/
  unitSet : Set W
  /-- Interaction between $R$ and $R_\Box$ validating
  $\Box p \bullet \Box q \vdash \Box(p \bullet q)$. -/
  box_mul_comm : ∀ {u v w w' : W}, rel u v w → boxRel w w' →
    ∃ x y : W, rel x y w' ∧ boxRel u x ∧ boxRel v y
  /-- Relational associativity of $R$. -/
  rel_assoc : ∀ u w u' v' : W,
    (∃ x : W, rel u w x ∧ rel x u' v') ↔ (∃ y : W, rel w u' y ∧ rel u y v')
  /-- Antitonicity of $R$ in its first argument. -/
  rel_anti_left : ∀ {u u' v w : W}, rel u v w → u' ≤ u → rel u' v w
  /-- Antitonicity of $R$ in its second argument. -/
  rel_anti_mid : ∀ {u v v' w : W}, rel u v w → v' ≤ v → rel u v' w
  /-- Monotonicity of $R$ in its third argument. -/
  rel_mono_right : ∀ {u v w w' : W}, rel u v w → w ≤ w' → rel u v w'
  /-- Right-unit characterization of the frame order:
  $v \le w \iff \exists o \in \mathcal{O},\; R\, v\, o\, w$. -/
  le_iff_exists_unit_rel_right : ∀ v w : W, v ≤ w ↔ ∃ o ∈ unitSet, rel v o w
  /-- Left-unit characterization of the frame order:
  $v \le w \iff \exists o \in \mathcal{O},\; R\, o\, v\, w$. -/
  le_iff_exists_unit_rel_left : ∀ v w : W, v ≤ w ↔ ∃ o ∈ unitSet, rel o v w
  /-- Upward closure of $\mathcal{O}$. -/
  unitSet_upper : IsUpperSet unitSet
  /-- Antitonicity of $R_\Box$ in its first argument. -/
  boxRel_anti_left : ∀ {u v w : W}, u ≤ v → boxRel v w → boxRel u w
  /-- Monotonicity of $R_\Box$ in its second argument. -/
  boxRel_mono_right : ∀ {u w w' : W}, boxRel u w → w ≤ w' → boxRel u w'
  /-- Monotonicity of $R_\Diamond$ in its first argument. -/
  diamondRel_mono_left : ∀ {u v w : W}, u ≤ v → diamondRel u w → diamondRel v w
  /-- Antitonicity of $R_\Diamond$ in its second argument. -/
  diamondRel_anti_right : ∀ {u w w' : W}, diamondRel u w → w' ≤ w → diamondRel u w'

/-- A **Kripke model** $\mathcal{M} = \langle \mathcal{F}, \vartheta \rangle$ assigns to each
propositional variable an upward-closed subset of worlds. -/
structure KripkeModel {W : Type*} [PartialOrder W] (F : TernaryKripkeFrame W) (P : Type*) where
  /-- Valuation mapping propositional variables to upward-closed sets of worlds. -/
  val : P → UpperSet W

namespace KripkeModel

section Semantics

variable {W : Type*} [PartialOrder W] {F : TernaryKripkeFrame W} {P : Type*}

/-- Relational satisfaction $\mathcal{M}, w \models \varphi$. -/
def Forces (M : KripkeModel F P) (w : W) : Formula P → Prop
  | .bot => False
  | .top => True
  | .one => w ∈ F.unitSet
  | .var p => w ∈ M.val p
  | .mul φ ψ => ∃ u v : W, F.rel u v w ∧ Forces M u φ ∧ Forces M v ψ
  | .ldiv φ ψ => ∀ u v : W, F.rel u w v → Forces M u φ → Forces M v ψ
  | .rdiv ψ φ => ∀ u v : W, F.rel w u v → Forces M u φ → Forces M v ψ
  | .or φ ψ => Forces M w φ ∨ Forces M w ψ
  | .and φ ψ => Forces M w φ ∧ Forces M w ψ
  | .box φ => ∀ v : W, F.boxRel w v → Forces M v φ
  | .diamond φ => ∃ v : W, F.diamondRel w v ∧ Forces M v φ

/-- Upward persistence of satisfaction along the frame order: if $w \le w'$ and
$\mathcal{M}, w \models \varphi$, then $\mathcal{M}, w' \models \varphi$. -/
theorem Forces.mono (M : KripkeModel F P) {φ : Formula P} {w w' : W}
    (hww' : w ≤ w') (hw : Forces M w φ) : Forces M w' φ := by
  induction φ generalizing w w' with
  | bot => exact False.elim hw
  | top => trivial
  | one => exact F.unitSet_upper hww' hw
  | var p => exact (M.val p).upper' hww' hw
  | mul φ ψ _ _ =>
    obtain ⟨u, v, hrel, hu, hv⟩ := hw
    exact ⟨u, v, F.rel_mono_right hrel hww', hu, hv⟩
  | ldiv φ ψ _ _ =>
    intro u v hrel hu
    exact hw u v (F.rel_anti_mid hrel hww') hu
  | rdiv ψ φ _ _ =>
    intro u v hrel hu
    exact hw u v (F.rel_anti_left hrel hww') hu
  | or φ ψ ih1 ih2 =>
    exact hw.elim (fun h ↦ Or.inl (ih1 hww' h)) (fun h ↦ Or.inr (ih2 hww' h))
  | and φ ψ ih1 ih2 =>
    exact ⟨ih1 hww' hw.1, ih2 hww' hw.2⟩
  | box φ _ =>
    intro v hbox
    exact hw v (F.boxRel_anti_left hww' hbox)
  | diamond φ _ =>
    obtain ⟨v, hdia, hv⟩ := hw
    exact ⟨v, F.diamondRel_mono_left hww' hdia, hv⟩

/-- Truth set of a formula $\varphi$ in `M` as an `UpperSet W`. -/
def truthUpperSet (M : KripkeModel F P) (φ : Formula P) : UpperSet W :=
  ⟨{w : W | Forces M w φ}, fun _ _ hle hw ↦ Forces.mono M hle hw⟩

/-- Substitution lemma for Kripke satisfaction:
$\mathcal{M}, w \models \varphi[\sigma] \iff \mathcal{M}^\sigma, w \models \varphi$. -/
theorem forces_subst (M : KripkeModel F P) (σ : P → Formula P) (w : W) (φ : Formula P) :
    Forces M w (φ.subst σ) ↔
      Forces (⟨fun p ↦ M.truthUpperSet (σ p)⟩ : KripkeModel F P) w φ := by
  induction φ generalizing w with
  | bot | top | one => rfl
  | var p => rfl
  | mul φ ψ ih1 ih2 =>
    simp only [Formula.subst, Forces, ih1, ih2]
  | ldiv φ ψ ih1 ih2 =>
    simp only [Formula.subst, Forces, ih1, ih2]
  | rdiv ψ φ ih1 ih2 =>
    simp only [Formula.subst, Forces, ih1, ih2]
  | or φ ψ ih1 ih2 =>
    simp only [Formula.subst, Forces, ih1, ih2]
  | and φ ψ ih1 ih2 =>
    simp only [Formula.subst, Forces, ih1, ih2]
  | box φ ih =>
    simp only [Formula.subst, Forces, ih]
  | diamond φ ih =>
    simp only [Formula.subst, Forces, ih]

/-- Model validity of a sequent $\varphi \vdash \psi$: $\mathcal{M} \models \varphi \vdash \psi$. -/
def Valid (M : KripkeModel F P) (s : Sequent P) : Prop :=
  ∀ w : W, Forces M w s.lhs → Forces M w s.rhs

end Semantics

end KripkeModel

namespace TernaryKripkeFrame

/-- Frame validity of a sequent $\varphi \vdash \psi$: $\mathcal{F} \models \varphi \vdash \psi$. -/
def Valid {W : Type*} [PartialOrder W] (F : TernaryKripkeFrame W) {P : Type*}
    (s : Sequent P) : Prop :=
  ∀ M : KripkeModel F P, M.Valid s

end TernaryKripkeFrame

universe u

/-- Bundled ternary Kripke frame in universe `u`. -/
structure BundledKripkeFrame : Type (u + 1) where
  /-- World carrier type. -/
  carrier : Type u
  /-- Partial order on worlds. -/
  [ord : PartialOrder carrier]
  /-- Frame structure on `carrier`. -/
  frame : TernaryKripkeFrame carrier

instance BundledKripkeFrame.instPartialOrder (F : BundledKripkeFrame.{u}) :
    PartialOrder F.carrier := F.ord

/-- Logic $\mathrm{Log}(\mathcal{F})$ of all sequents valid in a ternary Kripke frame
$\mathcal{F}$. -/
def frameLog {W : Type*} [PartialOrder W] (F : TernaryKripkeFrame W) (P : Type*) :
    Set (Sequent P) :=
  {s | F.Valid s}

/-- Logic $\mathrm{Log}(\mathbb{F}) = \bigcap_{\mathcal{F} \in \mathbb{F}}
\mathrm{Log}(\mathcal{F})$ of a class of ternary Kripke frames. -/
def classLog (𝔽 : Set BundledKripkeFrame.{u}) (P : Type*) : Set (Sequent P) :=
  {s | ∀ F ∈ 𝔽, F.frame.Valid s}

/-- Class $\mathrm{Frames}(\Lambda)$ of all ternary Kripke frames validating every sequent in
$\Lambda$. -/
def logicFrames {P : Type*} (Λ : Set (Sequent P)) : Set BundledKripkeFrame.{u} :=
  {F | ∀ s ∈ Λ, F.frame.Valid s}

/-- A substructural normal distributive modal logic $\Lambda$ is **Kripke complete** (in universe
`u`) if $\Lambda = \mathrm{Log}(\mathrm{Frames}(\Lambda))$. -/
def IsKripkeComplete.{w, v} {P : Type v} (Λ : Set (Sequent P)) : Prop :=
  Λ = classLog (logicFrames.{w} Λ) P

/-! ### Soundness of Ternary Kripke Semantics -/

/-- **Soundness theorem**: for any class $\mathbb{F}$ of ternary Kripke frames,
$\mathrm{Log}(\mathbb{F})$ is a substructural normal distributive modal logic. -/
theorem isSubstructuralModalLogic_classLog (𝔽 : Set BundledKripkeFrame.{u}) (P : Type*) :
    IsSubstructuralModalLogic (classLog 𝔽 P) where
  id_mem _ _ _ _ _ h := h
  bot_mem _ _ _ _ _ h := False.elim h
  top_mem _ _ _ _ _ _ := trivial
  or_inl_mem _ _ _ _ _ _ h := Or.inl h
  or_inr_mem _ _ _ _ _ _ h := Or.inr h
  and_inl_mem _ _ _ _ _ _ h := h.1
  and_inr_mem _ _ _ _ _ _ h := h.2
  distrib_mem _ _ _ _ _ _ _ h :=
    h.2.elim (fun hq ↦ Or.inl ⟨h.1, hq⟩) (fun hr ↦ Or.inr ⟨h.1, hr⟩)
  mul_assoc_left_mem _ _ _ F _ M w h := by
    obtain ⟨x, u', hx, ⟨u, v, huvx, hu, hv⟩, hu'⟩ := h
    obtain ⟨y, hvu'y, huyw⟩ := (F.frame.rel_assoc u v u' w).mp ⟨x, huvx, hx⟩
    exact ⟨u, y, huyw, hu, ⟨v, u', hvu'y, hv, hu'⟩⟩
  mul_assoc_right_mem _ _ _ F _ M w h := by
    obtain ⟨u, y, huyw, hu, ⟨v, u', hvu'y, hv, hu'⟩⟩ := h
    have hex : ∃ x, F.frame.rel u v x ∧ F.frame.rel x u' w :=
      (F.frame.rel_assoc u v u' w).mpr ⟨y, hvu'y, huyw⟩
    obtain ⟨x, huvx, hxu'w⟩ := hex
    exact ⟨x, u', hxu'w, ⟨u, v, huvx, hu, hv⟩, hu'⟩
  mul_one_left_mem _ F _ M w h := by
    obtain ⟨u, o, hrel, hu, ho⟩ := h
    have hle : u ≤ w := (F.frame.le_iff_exists_unit_rel_right u w).mpr ⟨o, ho, hrel⟩
    exact KripkeModel.Forces.mono M hle hu
  mul_one_right_mem _ F _ M w h := by
    obtain ⟨o, ho, hrel⟩ := (F.frame.le_iff_exists_unit_rel_right w w).mp le_rfl
    exact ⟨w, o, hrel, h, ho⟩
  one_mul_left_mem _ F _ M w h := by
    obtain ⟨o, v, hrel, ho, hv⟩ := h
    have hle : v ≤ w := (F.frame.le_iff_exists_unit_rel_left v w).mpr ⟨o, ho, hrel⟩
    exact KripkeModel.Forces.mono M hle hv
  one_mul_right_mem _ F _ M w h := by
    obtain ⟨o, ho, hrel⟩ := (F.frame.le_iff_exists_unit_rel_left w w).mp le_rfl
    exact ⟨o, w, hrel, ho, h⟩
  diamond_or_mem _ _ _ _ _ _ h := by
    obtain ⟨v, hdia, hv⟩ := h
    exact hv.elim (fun hp ↦ Or.inl ⟨v, hdia, hp⟩) (fun hq ↦ Or.inr ⟨v, hdia, hq⟩)
  diamond_bot_mem _ _ _ _ h := by
    obtain ⟨_, _, hbot⟩ := h
    exact hbot
  box_and_mem _ _ _ _ _ _ h v hbox := ⟨h.1 v hbox, h.2 v hbox⟩
  box_top_mem _ _ _ _ _ _ _ := trivial
  box_mul_mem _ _ F _ M w h w' hbox := by
    obtain ⟨u, v, hrel, hu, hv⟩ := h
    obtain ⟨x, y, hrel', hux, hvy⟩ := F.frame.box_mul_comm hrel hbox
    exact ⟨x, y, hrel', hu x hux, hv y hvy⟩
  cut h1 h2 F hF M w hw := h2 F hF M w (h1 F hF M w hw)
  subst_closed σ h F hF M w hw := by
    dsimp only [Sequent.subst] at hw ⊢
    rw [KripkeModel.forces_subst] at hw ⊢
    exact h F hF ⟨fun p ↦ M.truthUpperSet (σ p)⟩ w hw
  or_elim h1 h2 F hF M w hw :=
    hw.elim (fun h ↦ h1 F hF M w h) (fun h ↦ h2 F hF M w h)
  and_intro h1 h2 F hF M w hw := ⟨h1 F hF M w hw, h2 F hF M w hw⟩
  ldiv_adj := by
    refine ⟨fun h F hF M w hw u v hrel hu ↦ h F hF M v ⟨u, w, hrel, hu, hw⟩,
      fun h F hF M v hv ↦ ?_⟩
    obtain ⟨u, w, hrel, hu, hw⟩ := hv
    exact h F hF M w hw u v hrel hu
  rdiv_adj := by
    refine ⟨fun h F hF M w hw u v hrel hu ↦ h F hF M v ⟨w, u, hrel, hw, hu⟩,
      fun h F hF M v hv ↦ ?_⟩
    obtain ⟨w, u, hrel, hw, hu⟩ := hv
    exact h F hF M w hw u v hrel hu
  box_mono h F hF M w hw v hbox := h F hF M v (hw v hbox)
  diamond_mono h F hF M w hw := by
    obtain ⟨v, hdia, hv⟩ := hw
    exact ⟨v, hdia, h F hF M v hv⟩

/-! ### Bounded Morphisms, $p$-Morphisms, and Truth Invariance -/

/-- A **bounded morphism** $f : \mathcal{F}_1 \to \mathcal{F}_2$ between ternary Kripke frames
preserving and lifting ternary and binary relations as well as $\mathcal{O}$. -/
@[ext]
structure BoundedMorphism {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    (F₁ : TernaryKripkeFrame W₁) (F₂ : TernaryKripkeFrame W₂) where
  /-- Underlying map of worlds. -/
  toFun : W₁ → W₂
  /-- Forward preservation of $R$. -/
  map_rel : ∀ {u v w : W₁}, F₁.rel u v w → F₂.rel (toFun u) (toFun v) (toFun w)
  /-- First lifting property for $R$. -/
  lift_rel_first : ∀ {u : W₁} {v' w' : W₂}, F₂.rel (toFun u) v' w' →
    ∃ v w : W₁, v' ≤ toFun v ∧ toFun w ≤ w' ∧ F₁.rel u v w
  /-- Second lifting property for $R$. -/
  lift_rel_second : ∀ {u' w' : W₂} {v : W₁}, F₂.rel u' (toFun v) w' →
    ∃ u w : W₁, u' ≤ toFun u ∧ toFun w ≤ w' ∧ F₁.rel u v w
  /-- Third lifting property for $R$. -/
  lift_rel_third : ∀ {u' v' : W₂} {w : W₁}, F₂.rel u' v' (toFun w) →
    ∃ u v : W₁, u' ≤ toFun u ∧ v' ≤ toFun v ∧ F₁.rel u v w
  /-- Forward preservation of $R_\Box$. -/
  map_boxRel : ∀ {x y : W₁}, F₁.boxRel x y → F₂.boxRel (toFun x) (toFun y)
  /-- Lifting property for $R_\Box$: $R_\Box(f(x)) \subseteq \uparrow f[R_\Box(x)]$. -/
  lift_boxRel : ∀ {x : W₁} {y' : W₂}, F₂.boxRel (toFun x) y' →
    ∃ y : W₁, F₁.boxRel x y ∧ toFun y ≤ y'
  /-- Forward preservation of $R_\Diamond$. -/
  map_diamondRel : ∀ {x y : W₁}, F₁.diamondRel x y → F₂.diamondRel (toFun x) (toFun y)
  /-- Lifting property for $R_\Diamond$:
  $R_\Diamond(f(x)) \subseteq \downarrow f[R_\Diamond(x)]$. -/
  lift_diamondRel : ∀ {x : W₁} {y' : W₂}, F₂.diamondRel (toFun x) y' →
    ∃ y : W₁, F₁.diamondRel x y ∧ y' ≤ toFun y
  /-- Preimage condition for $\mathcal{O}$: $f^{-1}[\mathcal{O}_2] = \mathcal{O}_1$. -/
  preimage_unitSet : toFun ⁻¹' F₂.unitSet = F₁.unitSet

instance {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂} :
    CoeFun (BoundedMorphism F₁ F₂) (fun _ ↦ W₁ → W₂) where
  coe := BoundedMorphism.toFun

/-- A **$p$-morphism** $\mathcal{F}_1 \twoheadrightarrow \mathcal{F}_2$ is a surjective bounded
morphism. -/
def IsPMorphism {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    (f : BoundedMorphism F₁ F₂) : Prop :=
  Function.Surjective f

/-- An isomorphism of ternary Kripke frames is an order isomorphism preserving and reflecting
$R$, $R_\Box$, $R_\Diamond$, and $\mathcal{O}$. -/
structure FrameIso {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    (F₁ : TernaryKripkeFrame W₁) (F₂ : TernaryKripkeFrame W₂) extends W₁ ≃o W₂ where
  /-- Preservation and reflection of $R$. -/
  rel_iff : ∀ u v w : W₁, F₁.rel u v w ↔ F₂.rel (toEquiv u) (toEquiv v) (toEquiv w)
  /-- Preservation and reflection of $R_\Box$. -/
  boxRel_iff : ∀ u v : W₁, F₁.boxRel u v ↔ F₂.boxRel (toEquiv u) (toEquiv v)
  /-- Preservation and reflection of $R_\Diamond$. -/
  diamondRel_iff : ∀ u v : W₁, F₁.diamondRel u v ↔ F₂.diamondRel (toEquiv u) (toEquiv v)
  /-- Preservation and reflection of $\mathcal{O}$. -/
  unitSet_iff : ∀ u : W₁, u ∈ F₁.unitSet ↔ toEquiv u ∈ F₂.unitSet

/-- Every frame isomorphism induces a $p$-morphism. -/
def FrameIso.toBoundedMorphism {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    (e : FrameIso F₁ F₂) : BoundedMorphism F₁ F₂ where
  toFun := e.toEquiv
  map_rel h := (e.rel_iff _ _ _).mp h
  lift_rel_first {u v' w'} h :=
    ⟨e.toEquiv.symm v', e.toEquiv.symm w', by simp, by simp,
      (e.rel_iff _ _ _).mpr (by simpa using h)⟩
  lift_rel_second {u' w' v} h :=
    ⟨e.toEquiv.symm u', e.toEquiv.symm w', by simp, by simp,
      (e.rel_iff _ _ _).mpr (by simpa using h)⟩
  lift_rel_third {u' v' w} h :=
    ⟨e.toEquiv.symm u', e.toEquiv.symm v', by simp, by simp,
      (e.rel_iff _ _ _).mpr (by simpa using h)⟩
  map_boxRel h := (e.boxRel_iff _ _).mp h
  lift_boxRel {x y'} h :=
    ⟨e.toEquiv.symm y', (e.boxRel_iff _ _).mpr (by simpa using h), by simp⟩
  map_diamondRel h := (e.diamondRel_iff _ _).mp h
  lift_diamondRel {x y'} h :=
    ⟨e.toEquiv.symm y', (e.diamondRel_iff _ _).mpr (by simpa using h), by simp⟩
  preimage_unitSet := by ext u; exact (e.unitSet_iff u).symm

/-- A **bounded morphism of Kripke models** $f : \mathcal{M}_1 \to \mathcal{M}_2$ is a bounded
morphism of frames satisfying $\mathcal{M}_1, w \models p \iff \mathcal{M}_2, f(w) \models p$
for all propositional variables $p$. -/
structure ModelBoundedMorphism {W₁ W₂ P : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    (M₁ : KripkeModel F₁ P) (M₂ : KripkeModel F₂ P)
    extends BoundedMorphism F₁ F₂ where
  /-- Pointwise agreement on propositional variables. -/
  val_iff : ∀ (w : W₁) (p : P), w ∈ M₁.val p ↔ toFun w ∈ M₂.val p

/-- **Truth invariance under bounded morphisms of models** (Lemma, item 1):
$\mathcal{M}_1, w \models \varphi \iff \mathcal{M}_2, f(w) \models \varphi$ for all formulas
$\varphi$. -/
theorem ModelBoundedMorphism.forces_iff {W₁ W₂ P : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    {M₁ : KripkeModel F₁ P} {M₂ : KripkeModel F₂ P}
    (f : ModelBoundedMorphism M₁ M₂) (w : W₁) (φ : Formula P) :
    M₁.Forces w φ ↔ M₂.Forces (f.toFun w) φ := by
  induction φ generalizing w with
  | bot => rfl
  | top => rfl
  | one =>
    change w ∈ F₁.unitSet ↔ f.toFun w ∈ F₂.unitSet
    rw [← f.preimage_unitSet]
    rfl
  | var p => exact f.val_iff w p
  | mul φ ψ ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hrel, hu, hv⟩
      exact ⟨f.toFun u, f.toFun v, f.map_rel hrel, (ih1 u).mp hu, (ih2 v).mp hv⟩
    · rintro ⟨u', v', hrel', hu', hv'⟩
      obtain ⟨u, v, hu_le, hv_le, hrel⟩ := f.lift_rel_third hrel'
      exact ⟨u, v, hrel, (ih1 u).mpr (KripkeModel.Forces.mono M₂ hu_le hu'),
        (ih2 v).mpr (KripkeModel.Forces.mono M₂ hv_le hv')⟩
  | ldiv φ ψ ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · intro h u' v' hrel' hu'
      obtain ⟨u, v, hu_le, hv_le, hrel⟩ := f.lift_rel_second hrel'
      have hu : M₁.Forces u φ := (ih1 u).mpr (KripkeModel.Forces.mono M₂ hu_le hu')
      exact KripkeModel.Forces.mono M₂ hv_le ((ih2 v).mp (h u v hrel hu))
    · intro h u v hrel hu
      exact (ih2 v).mpr (h (f.toFun u) (f.toFun v) (f.map_rel hrel) ((ih1 u).mp hu))
  | rdiv ψ φ ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · intro h u' v' hrel' hu'
      obtain ⟨u, v, hu_le, hv_le, hrel⟩ := f.lift_rel_first hrel'
      have hu : M₁.Forces u φ := (ih2 u).mpr (KripkeModel.Forces.mono M₂ hu_le hu')
      exact KripkeModel.Forces.mono M₂ hv_le ((ih1 v).mp (h u v hrel hu))
    · intro h u v hrel hu
      exact (ih1 v).mpr (h (f.toFun u) (f.toFun v) (f.map_rel hrel) ((ih2 u).mp hu))
  | or φ ψ ih1 ih2 =>
    simp only [KripkeModel.Forces, ih1, ih2]
  | and φ ψ ih1 ih2 =>
    simp only [KripkeModel.Forces, ih1, ih2]
  | box φ ih =>
    refine ⟨?_, ?_⟩
    · intro h v' hbox'
      obtain ⟨v, hv, hv_le⟩ := f.lift_boxRel hbox'
      exact KripkeModel.Forces.mono M₂ hv_le ((ih v).mp (h v hv))
    · intro h v hv
      exact (ih v).mpr (h (f.toFun v) (f.map_boxRel hv))
  | diamond φ ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, hφ⟩
      exact ⟨f.toFun v, f.map_diamondRel hv, (ih v).mp hφ⟩
    · rintro ⟨v', hdia', hφ'⟩
      obtain ⟨v, hv, hv_le⟩ := f.lift_diamondRel hdia'
      exact ⟨v, hv, (ih v).mpr (KripkeModel.Forces.mono M₂ hv_le hφ')⟩

/-- **Logic inclusion under $p$-morphisms** (Lemma, item 2): if $f : \mathcal{F}_1
\twoheadrightarrow \mathcal{F}_2$ is a surjective bounded morphism, then
$\mathrm{Log}(\mathcal{F}_1) \subseteq \mathrm{Log}(\mathcal{F}_2)$. -/
theorem IsPMorphism.frameLog_subset {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    {f : BoundedMorphism F₁ F₂} (hf : IsPMorphism f) (P : Type*) :
    frameLog F₁ P ⊆ frameLog F₂ P := by
  intro s hs M₂ w₂
  obtain ⟨w₁, rfl⟩ := hf w₂
  let M₁ : KripkeModel F₁ P :=
    ⟨fun p ↦ ⟨f.toFun ⁻¹' (M₂.val p : Set W₂), fun x y hxy hx ↦ by
      obtain ⟨o₁, ho₁, hrel⟩ := (F₁.le_iff_exists_unit_rel_right x y).mp hxy
      have ho₂ : f.toFun o₁ ∈ F₂.unitSet := by
        rw [← f.preimage_unitSet] at ho₁; exact ho₁
      have hle₂ : f.toFun x ≤ f.toFun y :=
        (F₂.le_iff_exists_unit_rel_right (f.toFun x) (f.toFun y)).mpr
          ⟨f.toFun o₁, ho₂, f.map_rel hrel⟩
      exact (M₂.val p).upper' hle₂ hx⟩⟩
  let mf : ModelBoundedMorphism M₁ M₂ :=
    { toBoundedMorphism := f
      val_iff := fun _ _ ↦ Iff.rfl }
  intro hlhs
  exact (mf.forces_iff w₁ s.rhs).mp (hs M₁ w₁ ((mf.forces_iff w₁ s.lhs).mpr hlhs))

/-- **Logic invariance under frame isomorphisms** (Lemma, item 3): if $\mathcal{F}_1 \cong
\mathcal{F}_2$, then $\mathrm{Log}(\mathcal{F}_1) = \mathrm{Log}(\mathcal{F}_2)$. -/
theorem FrameIso.frameLog_eq {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    (e : FrameIso F₁ F₂) (P : Type*) :
    frameLog F₁ P = frameLog F₂ P := by
  refine Set.Subset.antisymm
    (IsPMorphism.frameLog_subset (f := e.toBoundedMorphism) e.toEquiv.surjective P) ?_
  let einv : FrameIso F₂ F₁ :=
    { toRelIso := e.toRelIso.symm
      rel_iff := fun u v w ↦ by
        rw [e.rel_iff]; simp
      boxRel_iff := fun u v ↦ by
        rw [e.boxRel_iff]; simp
      diamondRel_iff := fun u v ↦ by
        rw [e.diamondRel_iff]; simp
      unitSet_iff := fun u ↦ by
        rw [e.unitSet_iff]; simp }
  exact IsPMorphism.frameLog_subset (f := einv.toBoundedMorphism) einv.toEquiv.surjective P

end Papers.arxiv_2003_09975
