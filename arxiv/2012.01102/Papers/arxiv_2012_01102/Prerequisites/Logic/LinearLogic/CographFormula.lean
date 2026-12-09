/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.LabeledGraphFin
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Cograph Formulas, ACU Structural Equivalence, and Duffin's Characterization

This PaperLib module develops propositional literals with involutive duality, unit-par-tensor
cograph formulas over an arbitrary label type `L : Type u`, their associative-commutative-unital
(ACU) structural equivalence, and their semantics as finite vertex-labeled simple graphs
`SimpleGraph.FinVertexLabeledGraph L`.

The two main results establish the exact correspondence between cograph formulas modulo ACU
structural equivalence and finite vertex-labeled cographs modulo labeled graph isomorphism:

1. **Faithfulness and completeness of ACU equivalence**: two cograph formulas
   `φ, ψ : CographFormula L` are ACU-equivalent if and only if their associated finite
   vertex-labeled graphs are isomorphic (`φ.Equiv ψ ↔ φ.toGraph.Equiv ψ.toGraph`).
2. **Duffin's representation theorem**: a finite vertex-labeled graph
   `G : SimpleGraph.FinVertexLabeledGraph L` is isomorphic to `φ.toGraph` for some cograph formula
   `φ` if and only if its underlying simple graph `G.graph` is a cograph (`P₄`-free).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `LinearLogic.Literal`, `LinearLogic.Literal.dual`: propositional literals with involutive
  duality.
* `LinearLogic.CographFormula`, `LinearLogic.CographFormula.neg`,
  `LinearLogic.CographFormula.IsUnitFree`, `LinearLogic.CographFormula.atomCount`: unit-par-tensor
  cograph formulas, De Morgan negation, unit-freeness, and atom count.
* `LinearLogic.CographFormula.Equiv`: associative-commutative-unital (ACU) structural equivalence on
  cograph formulas.
* `LinearLogic.CographFormula.toGraph`, `LinearLogic.CographFormula.toGraphNegIso`: finite
  vertex-labeled graph semantics of cograph formulas and canonical De Morgan duality isomorphism.

## Main results

* `LinearLogic.Literal.dual_involutive`, `LinearLogic.Literal.dual_ne_self`: involutive and
  fixed-point-free properties of literal duality.
* `LinearLogic.CographFormula.neg_neg`, `LinearLogic.CographFormula.isUnitFree_neg`,
  `LinearLogic.CographFormula.atomCount_neg`, `LinearLogic.CographFormula.IsUnitFree.atomCount_pos`:
  involutivity of De Morgan negation, preservation of unit-freeness and atom count, and positivity
  of atom count for unit-free formulas.
* `LinearLogic.CographFormula.Equiv.unit_par`, `LinearLogic.CographFormula.Equiv.unit_tens`,
  `LinearLogic.CographFormula.Equiv.neg`, `LinearLogic.CographFormula.Equiv.atomCount_eq`: left-unit
  laws, negation congruence, and atom-count invariance under ACU equivalence.
* `LinearLogic.CographFormula.toGraph_card`, `LinearLogic.CographFormula.toGraph_neg`,
  `LinearLogic.CographFormula.toGraph_isCograph`: vertex cardinality, strict De Morgan duality, and
  cograph (`P₄`-free) property of `φ.toGraph`.
* `LinearLogic.CographFormula.equiv_unit_of_atomCount_eq_zero`,
  `LinearLogic.CographFormula.exists_isUnitFree_equiv`,
  `LinearLogic.CographFormula.Equiv.toGraph_equiv`,
  `LinearLogic.CographFormula.equiv_iff_toGraph_equiv`: unit elimination and exact soundness and
  completeness of ACU structural equivalence with respect to labeled graph isomorphism.
* `LinearLogic.CographFormula.exists_toGraph_equiv_iff_isCograph`: Duffin's representation theorem
  characterizing finite vertex-labeled cographs by cograph formulas.

## References

* J.-Y. Girard, *Linear Logic*, Theoretical Computer Science **50** (1987), 1–101.
* [A. Blass, *A game semantics for linear logic*][MR1167694] (1992), *Annals of Pure and Applied
  Logic* **56**(1–3), 183–220, doi:10.1016/0168-0072(92)90073-9, MR1167694.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics **173**,
  Ch. 1 (§1.4) & Ch. 5, doi:10.1007/978-3-662-70107-2 (for series-parallel and `P₄`-free cograph
  characterizations see R. J. Duffin (1965), D. Seinsche (1974), and D. G. Corneil, H. Lerchs, and
  L. Stewart Burlingham (1981)).

## Tags

linear logic, cograph formula, cograph, ACU equivalence, Duffin theorem, Seinsche theorem
-/

public section

universe u

namespace LinearLogic

open SimpleGraph

/-! ### Propositional literals with involutive duality -/

/-- A propositional literal over an atom type `α`: either positive (`pos a`) or negative (`neg a`).
-/
inductive Literal (α : Type u) : Type u
  | pos (a : α) : Literal α
  | neg (a : α) : Literal α

@[expose] section
deriving instance DecidableEq for Literal
end

namespace Literal

variable {α : Type u}

/-- Involutive duality on literals, exchanging `pos a` and `neg a`. -/
@[expose] def dual : Literal α → Literal α
  | pos a => neg a
  | neg a => pos a

/-- Duality sends a positive literal to the corresponding negative literal. -/
@[simp] theorem dual_pos (a : α) : (pos a).dual = neg a := rfl

/-- Duality sends a negative literal to the corresponding positive literal. -/
@[simp] theorem dual_neg (a : α) : (neg a).dual = pos a := rfl

/-- Duality on literals is self-inverse. -/
@[simp] theorem dual_dual (l : Literal α) : l.dual.dual = l := by
  cases l <;> rfl

/-- Duality on literals is an involution. -/
theorem dual_involutive : Function.Involutive (dual (α := α)) :=
  dual_dual

/-- No literal equals its own dual. -/
theorem dual_ne_self (a : Literal α) : a.dual ≠ a := by
  cases a <;> intro h <;> cases h

end Literal

/-! ### Unit-par-tensor cograph formulas -/

/-- A unit-par-tensor cograph formula with atom labels in `L`. -/
inductive CographFormula (L : Type u) : Type u
  | unit : CographFormula L
  | atom (l : L) : CographFormula L
  | par (φ ψ : CographFormula L) : CographFormula L
  | tens (φ ψ : CographFormula L) : CographFormula L

@[expose] section
deriving instance DecidableEq for CographFormula
end

namespace CographFormula

variable {L : Type u}

/-- De Morgan negation of a cograph formula relative to a label map `inv : L → L`, exchanging
`par` and `tens` while fixing `unit`. -/
@[expose] def neg (inv : L → L) : CographFormula L → CographFormula L
  | unit => unit
  | atom l => atom (inv l)
  | par φ ψ => tens (neg inv φ) (neg inv ψ)
  | tens φ ψ => par (neg inv φ) (neg inv ψ)

@[simp] theorem neg_unit (inv : L → L) : (unit : CographFormula L).neg inv = unit := rfl

@[simp] theorem neg_atom (inv : L → L) (l : L) : (atom l).neg inv = atom (inv l) := rfl

@[simp] theorem neg_par (inv : L → L) (φ ψ : CographFormula L) :
    (par φ ψ).neg inv = tens (φ.neg inv) (ψ.neg inv) := rfl

@[simp] theorem neg_tens (inv : L → L) (φ ψ : CographFormula L) :
    (tens φ ψ).neg inv = par (φ.neg inv) (ψ.neg inv) := rfl

/-- Double De Morgan negation with an involutive label map recovers the original formula. -/
theorem neg_neg {inv : L → L} (hinv : Function.Involutive inv) (φ : CographFormula L) :
    (φ.neg inv).neg inv = φ := by
  induction φ with
  | unit => rfl
  | atom l => simp [hinv l]
  | par φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | tens φ ψ ihφ ihψ => simp [ihφ, ihψ]

/-- Predicate expressing that no `unit` leaf occurs in a cograph formula. -/
@[expose] def IsUnitFree : CographFormula L → Prop
  | unit => False
  | atom _ => True
  | par φ ψ => φ.IsUnitFree ∧ ψ.IsUnitFree
  | tens φ ψ => φ.IsUnitFree ∧ ψ.IsUnitFree

@[simp] theorem isUnitFree_unit : ¬ (unit : CographFormula L).IsUnitFree := id

@[simp] theorem isUnitFree_atom (l : L) : (atom l).IsUnitFree := trivial

@[simp] theorem isUnitFree_par (φ ψ : CographFormula L) :
    (par φ ψ).IsUnitFree ↔ φ.IsUnitFree ∧ ψ.IsUnitFree := Iff.rfl

@[simp] theorem isUnitFree_tens (φ ψ : CographFormula L) :
    (tens φ ψ).IsUnitFree ↔ φ.IsUnitFree ∧ ψ.IsUnitFree := Iff.rfl

/-- De Morgan negation preserves and reflects unit-freeness. -/
@[simp] theorem isUnitFree_neg (inv : L → L) (φ : CographFormula L) :
    (φ.neg inv).IsUnitFree ↔ φ.IsUnitFree := by
  induction φ with
  | unit => simp
  | atom l => simp
  | par φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | tens φ ψ ihφ ihψ => simp [ihφ, ihψ]

/-- The number of `atom` leaves occurring in a cograph formula. -/
@[expose] def atomCount : CographFormula L → ℕ
  | unit => 0
  | atom _ => 1
  | par φ ψ => φ.atomCount + ψ.atomCount
  | tens φ ψ => φ.atomCount + ψ.atomCount

@[simp] theorem atomCount_unit : (unit : CographFormula L).atomCount = 0 := rfl

@[simp] theorem atomCount_atom (l : L) : (atom l).atomCount = 1 := rfl

@[simp] theorem atomCount_par (φ ψ : CographFormula L) :
    (par φ ψ).atomCount = φ.atomCount + ψ.atomCount := rfl

@[simp] theorem atomCount_tens (φ ψ : CographFormula L) :
    (tens φ ψ).atomCount = φ.atomCount + ψ.atomCount := rfl

/-- De Morgan negation preserves the atom count of a cograph formula. -/
@[simp] theorem atomCount_neg (inv : L → L) (φ : CographFormula L) :
    (φ.neg inv).atomCount = φ.atomCount := by
  induction φ with
  | unit => rfl
  | atom l => rfl
  | par φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | tens φ ψ ihφ ihψ => simp [ihφ, ihψ]

/-- Every unit-free cograph formula contains at least one atom. -/
theorem IsUnitFree.atomCount_pos {φ : CographFormula L} (h : φ.IsUnitFree) :
    0 < φ.atomCount := by
  induction φ with
  | unit => exact h.elim
  | atom l => simp
  | par φ ψ ihφ _ =>
    have hφ := ihφ h.1
    simp only [atomCount_par]; omega
  | tens φ ψ ihφ _ =>
    have hφ := ihφ h.1
    simp only [atomCount_tens]; omega

/-! ### ACU structural equivalence -/

/-- Associative-commutative-unital (ACU) structural equivalence on cograph formulas. -/
inductive Equiv : CographFormula L → CographFormula L → Prop
  | refl (φ : CographFormula L) : Equiv φ φ
  | symm {φ ψ : CographFormula L} : Equiv φ ψ → Equiv ψ φ
  | trans {φ ψ ξ : CographFormula L} : Equiv φ ψ → Equiv ψ ξ → Equiv φ ξ
  | par_congr {φ₁ φ₂ ψ₁ ψ₂ : CographFormula L} :
      Equiv φ₁ φ₂ → Equiv ψ₁ ψ₂ → Equiv (par φ₁ ψ₁) (par φ₂ ψ₂)
  | tens_congr {φ₁ φ₂ ψ₁ ψ₂ : CographFormula L} :
      Equiv φ₁ φ₂ → Equiv ψ₁ ψ₂ → Equiv (tens φ₁ ψ₁) (tens φ₂ ψ₂)
  | par_assoc (φ ψ ξ : CographFormula L) : Equiv (par φ (par ψ ξ)) (par (par φ ψ) ξ)
  | tens_assoc (φ ψ ξ : CographFormula L) : Equiv (tens φ (tens ψ ξ)) (tens (tens φ ψ) ξ)
  | par_comm (φ ψ : CographFormula L) : Equiv (par φ ψ) (par ψ φ)
  | tens_comm (φ ψ : CographFormula L) : Equiv (tens φ ψ) (tens ψ φ)
  | par_unit (φ : CographFormula L) : Equiv (par φ unit) φ
  | tens_unit (φ : CographFormula L) : Equiv (tens φ unit) φ

namespace Equiv

/-- Left unit law for `par`. -/
theorem unit_par (φ : CographFormula L) : Equiv (par unit φ) φ :=
  (par_comm unit φ).trans (par_unit φ)

/-- Left unit law for `tens`. -/
theorem unit_tens (φ : CographFormula L) : Equiv (tens unit φ) φ :=
  (tens_comm unit φ).trans (tens_unit φ)

/-- De Morgan negation preserves ACU structural equivalence. -/
theorem neg (inv : L → L) {φ ψ : CographFormula L} (h : φ.Equiv ψ) :
    (φ.neg inv).Equiv (ψ.neg inv) := by
  induction h with
  | refl φ => exact refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_congr _ _ ih₁ ih₂ => exact tens_congr ih₁ ih₂
  | tens_congr _ _ ih₁ ih₂ => exact par_congr ih₁ ih₂
  | par_assoc φ ψ ξ => exact tens_assoc _ _ _
  | tens_assoc φ ψ ξ => exact par_assoc _ _ _
  | par_comm φ ψ => exact tens_comm _ _
  | tens_comm φ ψ => exact par_comm _ _
  | par_unit φ => exact tens_unit _
  | tens_unit φ => exact par_unit _

/-- ACU-equivalent cograph formulas have the same number of atoms. -/
theorem atomCount_eq {φ ψ : CographFormula L} (h : φ.Equiv ψ) :
    φ.atomCount = ψ.atomCount := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | tens_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | par_assoc _ _ _ => simp [Nat.add_assoc]
  | tens_assoc _ _ _ => simp [Nat.add_assoc]
  | par_comm _ _ => simp [Nat.add_comm]
  | tens_comm _ _ => simp [Nat.add_comm]
  | par_unit _ => simp
  | tens_unit _ => simp

end Equiv

/-! ### Translation to finite vertex-labeled graphs -/

/-- Interpret a cograph formula as a finite vertex-labeled simple graph. -/
@[expose] def toGraph : CographFormula L → FinVertexLabeledGraph L
  | unit => FinVertexLabeledGraph.empty
  | atom l => FinVertexLabeledGraph.single l
  | par φ ψ => φ.toGraph.par ψ.toGraph
  | tens φ ψ => φ.toGraph.tens ψ.toGraph

@[simp] theorem toGraph_unit : (unit : CographFormula L).toGraph = FinVertexLabeledGraph.empty :=
  rfl

@[simp] theorem toGraph_atom (l : L) : (atom l).toGraph = FinVertexLabeledGraph.single l := rfl

@[simp] theorem toGraph_par (φ ψ : CographFormula L) :
    (par φ ψ).toGraph = φ.toGraph.par ψ.toGraph := rfl

@[simp] theorem toGraph_tens (φ ψ : CographFormula L) :
    (tens φ ψ).toGraph = φ.toGraph.tens ψ.toGraph := rfl

/-- The number of vertices of `φ.toGraph` equals the atom count of `φ`. -/
@[simp] theorem toGraph_card (φ : CographFormula L) : φ.toGraph.card = φ.atomCount := by
  induction φ with
  | unit => rfl
  | atom l => rfl
  | par φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | tens φ ψ ihφ ihψ => simp [ihφ, ihψ]

/-- De Morgan duality identity: negating a formula corresponds strictly to dualizing its graph. -/
theorem toGraph_neg (inv : L → L) (φ : CographFormula L) :
    (φ.neg inv).toGraph = φ.toGraph.dual inv := by
  induction φ with
  | unit =>
    simp only [neg_unit, toGraph_unit, FinVertexLabeledGraph.empty_def,
      FinVertexLabeledGraph.dual_def]
    congr 1
    apply LabeledGraph.ext
    · ext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
  | atom l =>
    simp only [neg_atom, toGraph_atom, FinVertexLabeledGraph.single_def,
      FinVertexLabeledGraph.dual_def]
    congr 1
    apply LabeledGraph.ext
    · ext i j
      simp [Subsingleton.elim i j]
    · rfl
  | par φ ψ ihφ ihψ =>
    rw [neg_par, toGraph_tens, toGraph_par, FinVertexLabeledGraph.dual_par, ihφ, ihψ]
  | tens φ ψ ihφ ihψ =>
    rw [neg_tens, toGraph_par, toGraph_tens, FinVertexLabeledGraph.dual_tens, ihφ, ihψ]

/-- Canonical labeled graph isomorphism expressing De Morgan duality between `(φ.neg inv).toGraph`
and `φ.toGraph.dual inv`. -/
@[expose] def toGraphNegIso (inv : L → L) (φ : CographFormula L) :
    (φ.neg inv).toGraph.Iso (φ.toGraph.dual inv) :=
  FinVertexLabeledGraph.Iso.ofEq (toGraph_neg inv φ)

/-- The underlying simple graph of every cograph formula is a cograph (`P₄`-free). -/
theorem toGraph_isCograph (φ : CographFormula L) : φ.toGraph.graph.IsCograph := by
  induction φ with
  | unit => exact isCograph_bot
  | atom l => exact isCograph_bot
  | par φ ψ ihφ ihψ =>
    exact (FinVertexLabeledGraph.parIso φ.toGraph ψ.toGraph).toSimpleGraphIso.isCograph_iff.mpr
      (ihφ.sum ihψ)
  | tens φ ψ ihφ ihψ =>
    exact (FinVertexLabeledGraph.tensIso φ.toGraph ψ.toGraph).toSimpleGraphIso.isCograph_iff.mpr
      (ihφ.join ihψ)

/-! ### Normalization and connected-component decomposition -/

/-- Every cograph formula with zero atoms is ACU-equivalent to `unit`. -/
theorem equiv_unit_of_atomCount_eq_zero {φ : CographFormula L} (h : φ.atomCount = 0) :
    φ.Equiv unit := by
  induction φ with
  | unit => exact .refl _
  | atom l => simp at h
  | par φ ψ ihφ ihψ =>
    simp only [atomCount_par, Nat.add_eq_zero_iff] at h
    exact (Equiv.par_congr (ihφ h.1) (ihψ h.2)).trans (.par_unit unit)
  | tens φ ψ ihφ ihψ =>
    simp only [atomCount_tens, Nat.add_eq_zero_iff] at h
    exact (Equiv.tens_congr (ihφ h.1) (ihψ h.2)).trans (.tens_unit unit)

/-- Every cograph formula with at least one atom is ACU-equivalent to a unit-free formula. -/
theorem exists_isUnitFree_equiv {φ : CographFormula L} (h : 0 < φ.atomCount) :
    ∃ χ : CographFormula L, χ.IsUnitFree ∧ φ.Equiv χ := by
  induction φ with
  | unit => simp at h
  | atom l => exact ⟨atom l, trivial, .refl _⟩
  | par φ ψ ihφ ihψ =>
    by_cases hφ : φ.atomCount = 0
    · have hψ : 0 < ψ.atomCount := by simp only [atomCount_par] at h; omega
      obtain ⟨χ, hχ_uf, hχ⟩ := ihψ hψ
      exact ⟨χ, hχ_uf,
        (Equiv.par_congr (equiv_unit_of_atomCount_eq_zero hφ) hχ).trans (.unit_par χ)⟩
    · by_cases hψ : ψ.atomCount = 0
      · obtain ⟨χ, hχ_uf, hχ⟩ := ihφ (Nat.pos_of_ne_zero hφ)
        exact ⟨χ, hχ_uf,
          (Equiv.par_congr hχ (equiv_unit_of_atomCount_eq_zero hψ)).trans (.par_unit χ)⟩
      · obtain ⟨χ₁, h₁_uf, h₁⟩ := ihφ (Nat.pos_of_ne_zero hφ)
        obtain ⟨χ₂, h₂_uf, h₂⟩ := ihψ (Nat.pos_of_ne_zero hψ)
        exact ⟨par χ₁ χ₂, ⟨h₁_uf, h₂_uf⟩, .par_congr h₁ h₂⟩
  | tens φ ψ ihφ ihψ =>
    by_cases hφ : φ.atomCount = 0
    · have hψ : 0 < ψ.atomCount := by simp only [atomCount_tens] at h; omega
      obtain ⟨χ, hχ_uf, hχ⟩ := ihψ hψ
      exact ⟨χ, hχ_uf,
        (Equiv.tens_congr (equiv_unit_of_atomCount_eq_zero hφ) hχ).trans (.unit_tens χ)⟩
    · by_cases hψ : ψ.atomCount = 0
      · obtain ⟨χ, hχ_uf, hχ⟩ := ihφ (Nat.pos_of_ne_zero hφ)
        exact ⟨χ, hχ_uf,
          (Equiv.tens_congr hχ (equiv_unit_of_atomCount_eq_zero hψ)).trans (.tens_unit χ)⟩
      · obtain ⟨χ₁, h₁_uf, h₁⟩ := ihφ (Nat.pos_of_ne_zero hφ)
        obtain ⟨χ₂, h₂_uf, h₂⟩ := ihψ (Nat.pos_of_ne_zero hψ)
        exact ⟨tens χ₁ χ₂, ⟨h₁_uf, h₂_uf⟩, .tens_congr h₁ h₂⟩

/-- ACU-equivalent cograph formulas translate to isomorphic finite vertex-labeled graphs. -/
theorem Equiv.toGraph_equiv {φ ψ : CographFormula L} (h : φ.Equiv ψ) :
    φ.toGraph.Equiv ψ.toGraph := by
  induction h with
  | refl _ => exact FinVertexLabeledGraph.equiv_refl _
  | symm _ ih => exact FinVertexLabeledGraph.equiv_symm ih
  | trans _ _ ih₁ ih₂ => exact FinVertexLabeledGraph.equiv_trans ih₁ ih₂
  | par_congr _ _ ih₁ ih₂ =>
    exact ih₁.elim fun e₁ ↦ ih₂.elim fun e₂ ↦ ⟨FinVertexLabeledGraph.Iso.parCongr e₁ e₂⟩
  | tens_congr _ _ ih₁ ih₂ =>
    exact ih₁.elim fun e₁ ↦ ih₂.elim fun e₂ ↦ ⟨FinVertexLabeledGraph.Iso.tensCongr e₁ e₂⟩
  | par_assoc _ _ _ => exact ⟨FinVertexLabeledGraph.Iso.parAssoc.symm⟩
  | tens_assoc _ _ _ => exact ⟨FinVertexLabeledGraph.Iso.tensAssoc.symm⟩
  | par_comm _ _ => exact ⟨FinVertexLabeledGraph.Iso.parComm⟩
  | tens_comm _ _ => exact ⟨FinVertexLabeledGraph.Iso.tensComm⟩
  | par_unit _ => exact ⟨FinVertexLabeledGraph.Iso.parEmpty _⟩
  | tens_unit _ => exact ⟨FinVertexLabeledGraph.Iso.tensEmpty _⟩

private lemma exists_atom_of_isUnitFree_of_atomCount_eq_one {φ : CographFormula L}
    (huf : φ.IsUnitFree) (hc : φ.atomCount = 1) : ∃ l : L, φ = atom l := by
  cases φ with
  | unit => exact huf.elim
  | atom l => exact ⟨l, rfl⟩
  | par φ₁ φ₂ =>
    have h1 := huf.1.atomCount_pos
    have h2 := huf.2.atomCount_pos
    simp only [atomCount_par] at hc; omega
  | tens φ₁ φ₂ =>
    have h1 := huf.1.atomCount_pos
    have h2 := huf.2.atomCount_pos
    simp only [atomCount_tens] at hc; omega

private lemma connected_join_of_nonempty {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : (G.join H).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
  · exact (Adj.reachable (join_adj_inl_inr u₁ w₀)).trans (Adj.reachable (join_adj_inr_inl w₀ u₂))
  · exact Adj.reachable (join_adj_inl_inr u₁ w₂)
  · exact Adj.reachable (join_adj_inr_inl w₁ u₂)
  · exact (Adj.reachable (join_adj_inr_inl w₁ v₀)).trans (Adj.reachable (join_adj_inl_inr v₀ w₂))

private lemma connected_toGraph_tens {φ ψ : CographFormula L}
    (hφ : φ.IsUnitFree) (hψ : ψ.IsUnitFree) : (tens φ ψ).toGraph.graph.Connected := by
  have : Nonempty (Fin φ.toGraph.card) :=
    Fin.pos_iff_nonempty.mp (by rw [toGraph_card]; exact hφ.atomCount_pos)
  have : Nonempty (Fin ψ.toGraph.card) :=
    Fin.pos_iff_nonempty.mp (by rw [toGraph_card]; exact hψ.atomCount_pos)
  exact (FinVertexLabeledGraph.tensIso φ.toGraph ψ.toGraph).toSimpleGraphIso.connected_iff.mpr
    (connected_join_of_nonempty φ.toGraph.graph ψ.toGraph.graph)

private def parList : CographFormula L → List (CographFormula L)
  | par φ ψ => parList φ ++ parList ψ
  | φ => [φ]

private def parFold : List (CographFormula L) → CographFormula L
  | [] => unit
  | φ :: l => par φ (parFold l)

private lemma parFold_append (l₁ l₂ : List (CographFormula L)) :
    (parFold (l₁ ++ l₂)).Equiv (par (parFold l₁) (parFold l₂)) := by
  induction l₁ with
  | nil => exact (Equiv.unit_par (parFold l₂)).symm
  | cons a l₁ ih =>
    exact (Equiv.par_congr (.refl a) ih).trans (.par_assoc a (parFold l₁) (parFold l₂))

private lemma parFold_parList_equiv (φ : CographFormula L) :
    (parFold (parList φ)).Equiv φ := by
  induction φ with
  | unit => exact .par_unit unit
  | atom l => exact .par_unit (atom l)
  | tens φ ψ _ _ => exact .par_unit (tens φ ψ)
  | par φ ψ ihφ ihψ =>
    exact (parFold_append (parList φ) (parList ψ)).trans (.par_congr ihφ ihψ)

private lemma parFold_perm_equiv {l₁ l₂ : List (CographFormula L)} (h : l₁.Perm l₂) :
    (parFold l₁).Equiv (parFold l₂) := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => exact .par_congr (.refl x) ih
  | swap x y l =>
    exact (Equiv.par_assoc y x (parFold l)).trans
      ((Equiv.par_congr (.par_comm y x) (.refl _)).trans (.symm (.par_assoc x y (parFold l))))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma parFold_congr {l₁ l₂ : List (CographFormula L)}
    (h : List.Forall₂ Equiv l₁ l₂) : (parFold l₁).Equiv (parFold l₂) := by
  induction h with
  | nil => exact .refl _
  | cons hhead _ ih => exact .par_congr hhead ih

private lemma parList_mem_isUnitFree {φ : CographFormula L} (h : φ.IsUnitFree)
    {χ : CographFormula L} (hχ : χ ∈ parList φ) : χ.IsUnitFree := by
  induction φ with
  | unit => exact h.elim
  | atom l => simp only [parList, List.mem_singleton] at hχ; rwa [hχ]
  | tens φ ψ _ _ => simp only [parList, List.mem_singleton] at hχ; rwa [hχ]
  | par φ ψ ihφ ihψ =>
    simp only [parList, List.mem_append] at hχ
    exact hχ.elim (ihφ h.1) (ihψ h.2)

private lemma parList_mem_connected {φ : CographFormula L} (h : φ.IsUnitFree)
    {χ : CographFormula L} (hχ : χ ∈ parList φ) : χ.toGraph.graph.Connected := by
  induction φ with
  | unit => exact h.elim
  | atom l =>
    simp only [parList, List.mem_singleton] at hχ
    subst hχ
    have : Nonempty (Fin (atom l).toGraph.card) := ⟨⟨0, by simp⟩⟩
    have : Subsingleton (Fin (atom l).toGraph.card) := by
      rw [toGraph_card, atomCount_atom]
      infer_instance
    exact ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
  | tens φ ψ _ _ =>
    simp only [parList, List.mem_singleton] at hχ
    subst hχ
    exact connected_toGraph_tens h.1 h.2
  | par φ ψ ihφ ihψ =>
    simp only [parList, List.mem_append] at hχ
    exact hχ.elim (ihφ h.1) (ihψ h.2)

private lemma parList_ne_nil (φ : CographFormula L) : parList φ ≠ [] := by
  induction φ with
  | unit => simp [parList]
  | atom _ => simp [parList]
  | tens _ _ _ _ => simp [parList]
  | par φ ψ ihφ _ => simp [parList, ihφ]

private lemma atomCount_sum_parList (φ : CographFormula L) :
    ((parList φ).map atomCount).sum = φ.atomCount := by
  induction φ with
  | unit => simp [parList]
  | atom _ => simp [parList]
  | tens _ _ _ _ => simp [parList]
  | par φ ψ ihφ ihψ => simp [parList, ihφ, ihψ]

private lemma parList_atomCount_lt_of_not_connected {φ : CographFormula L}
    (huf : φ.IsUnitFree) (hdisc : ¬ φ.toGraph.graph.Connected)
    {χ : CographFormula L} (hχ : χ ∈ parList φ) : χ.atomCount < φ.atomCount := by
  have hlen : 2 ≤ (parList φ).length := by
    by_contra hlt
    have hpos : 0 < (parList φ).length := List.length_pos_of_ne_nil (parList_ne_nil φ)
    have h1 : (parList φ).length = 1 := by omega
    obtain ⟨ξ, hξ⟩ := List.length_eq_one_iff.mp h1
    have hconn : ξ.toGraph.graph.Connected :=
      parList_mem_connected huf (hξ ▸ List.mem_singleton_self ξ)
    have heq : φ.Equiv ξ :=
      (parFold_parList_equiv φ).symm.trans (by rw [hξ]; exact .par_unit ξ)
    obtain ⟨e⟩ := heq.toGraph_equiv
    exact hdisc (e.toSimpleGraphIso.connected_iff.mpr hconn)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hχ
  have hrest_ne : l₁ ++ l₂ ≠ [] := by
    intro hemp
    have h1 : l₁.length + l₂.length = 0 := by simpa using congrArg List.length hemp
    have h2 : (parList φ).length = l₁.length + 1 + l₂.length := by
      simp only [hl, List.length_append, List.length_cons]
      omega
    omega
  obtain ⟨ξ, hξ_mem⟩ := List.exists_mem_of_ne_nil _ hrest_ne
  have hξ_in : ξ ∈ parList φ := by
    rw [hl]
    rcases List.mem_append.mp hξ_mem with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
  have hξ_pos : 0 < ξ.atomCount := (parList_mem_isUnitFree huf hξ_in).atomCount_pos
  have hle : ξ.atomCount ≤ ((l₁ ++ l₂).map atomCount).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hξ_mem)
  have hsum : φ.atomCount = χ.atomCount + ((l₁ ++ l₂).map atomCount).sum := by
    rw [← atomCount_sum_parList φ, hl]
    simp [Nat.add_assoc, Nat.add_comm]
  omega

private def parFoldComposeIso (l : List (CographFormula L)) :
    (parFold l).toGraph.toLabeledGraph.Iso
      (LabeledGraph.compose (⊥ : SimpleGraph (Fin l.length))
        (fun i ↦ l[i].toGraph.toLabeledGraph)) := by
  induction l with
  | nil =>
    exact LabeledGraph.Iso.ofEquiv
      (Equiv.equivOfIsEmpty (Fin 0)
        ((i : Fin 0) × Fin (([] : List (CographFormula L))[i]).toGraph.card))
      (fun {u _} ↦ Fin.elim0 u) (fun u ↦ Fin.elim0 u)
  | cons a l ih =>
    refine (FinVertexLabeledGraph.parIso a.toGraph (parFold l).toGraph).trans ?_
    refine (LabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _) ih).trans ?_
    let e : Fin a.toGraph.card ⊕ ((i : Fin l.length) × Fin l[i].toGraph.card) ≃
        (i : Fin (l.length + 1)) × Fin (a :: l)[i].toGraph.card :=
      { toFun
          | .inl u => ⟨0, u⟩
          | .inr ⟨i, v⟩ => ⟨i.succ, v⟩
        invFun x := Fin.cases (motive := fun i ↦ Fin (a :: l)[i].toGraph.card → _)
          (fun u ↦ .inl u) (fun i v ↦ .inr ⟨i, v⟩) x.1 x.2
        left_inv x := by rcases x with u | ⟨i, v⟩ <;> rfl
        right_inv x := by
          rcases x with ⟨i, v⟩
          refine Fin.cases ?_ ?_ i v
          · intro u; rfl
          · intro j u; rfl }
    have he_inl : ∀ u, e (.inl u) = ⟨0, u⟩ := fun _ ↦ rfl
    have he_inr : ∀ (i : Fin l.length) (v : Fin l[i].toGraph.card), e (.inr ⟨i, v⟩) = ⟨i.succ, v⟩ :=
      fun _ _ ↦ rfl
    refine LabeledGraph.Iso.ofEquiv e (fun {x y} ↦ ?_) (fun x ↦ ?_)
    · rcases x with u₁ | ⟨i₁, v₁⟩ <;> rcases y with u₂ | ⟨i₂, v₂⟩
      · rw [he_inl, he_inl]
        exact (LabeledGraph.compose_adj_mk_same
          (Q := (⊥ : SimpleGraph (Fin (l.length + 1))))
          (H := fun i ↦ (a :: l)[i].toGraph.toLabeledGraph)).trans LabeledGraph.par_adj_inl.symm
      · rw [he_inl, he_inr]
        refine iff_of_false (fun h ↦ ?_) (LabeledGraph.not_par_adj_inl_inr _ _ _ _)
        exact (LabeledGraph.compose_adj_mk_of_ne (Fin.succ_ne_zero i₂).symm).mp h
      · rw [he_inr, he_inl]
        refine iff_of_false (fun h ↦ ?_) (LabeledGraph.not_par_adj_inr_inl _ _ _ _)
        exact (LabeledGraph.compose_adj_mk_of_ne (Fin.succ_ne_zero i₁)).mp h
      · rcases eq_or_ne i₁ i₂ with rfl | hne
        · rw [he_inr, he_inr]
          rw [LabeledGraph.compose_adj_mk_same, LabeledGraph.par_adj_inr,
            LabeledGraph.compose_adj_mk_same]
          rfl
        · have hsne : i₁.succ ≠ i₂.succ := fun h ↦ hne (Fin.succ_injective _ h)
          rw [he_inr, he_inr]
          rw [LabeledGraph.compose_adj_mk_of_ne hsne, LabeledGraph.par_adj_inr,
            LabeledGraph.compose_adj_mk_of_ne hne]
          simp only [bot_adj]
    · rcases x with u | ⟨i, v⟩ <;> rfl

private lemma compose_bot_reachable_iff {I : Type*} {W : I → Type*}
    {H : ∀ i : I, LabeledGraph (W i) L} (hconn : ∀ i, (H i).graph.Connected)
    {x y : (i : I) × W i} :
    (LabeledGraph.compose (⊥ : SimpleGraph I) H).graph.Reachable x y ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rcases hab with ⟨h1, _⟩ | ⟨_, hbot⟩
      · exact h1.trans ih
      · exact hbot.elim
  · intro h
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    dsimp only at h
    subst h
    obtain ⟨p⟩ := (hconn i) u v
    exact ⟨p.map (SimpleGraph.Embedding.substFiber (⊥ : SimpleGraph I)
      (fun k ↦ (H k).graph) i).toHom⟩

private lemma list_ofFn_perm_comp {α : Type*} {m n : ℕ} (f : Fin n → α) (e : Fin m ≃ Fin n) :
    (List.ofFn (f ∘ e)).Perm (List.ofFn f) := by
  classical
  rw [List.perm_iff_count]
  intro a
  have hc : ∀ {k : ℕ} (g : Fin k → α),
      (List.ofFn g).count a = (Finset.univ.filter (fun i : Fin k ↦ g i = a)).card := by
    intro k g
    rw [List.count_eq_countP, List.countP_ofFn]
    congr 1
  rw [hc (f ∘ e), hc f]
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun i₁ _ i₂ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj, e.apply_symm_apply j⟩)

private lemma sigma_mk_eqRec {I : Type*} {W : I → Type*} {i j : I} (h : i = j) (v : W i) :
    (⟨j, h ▸ v⟩ : (k : I) × W k) = ⟨i, v⟩ := by
  subst h
  rfl

private lemma fiber_iso_of_compose_bot_iso {I J : Type*} {W₁ : I → Type*} {W₂ : J → Type*}
    {H₁ : ∀ i : I, LabeledGraph (W₁ i) L} {H₂ : ∀ j : J, LabeledGraph (W₂ j) L}
    (hconn₁ : ∀ i, (H₁ i).graph.Connected) (hconn₂ : ∀ j, (H₂ j).graph.Connected)
    (e : (LabeledGraph.compose (⊥ : SimpleGraph I) H₁).Iso
      (LabeledGraph.compose (⊥ : SimpleGraph J) H₂)) :
    ∃ σ : I ≃ J, ∀ i : I, Nonempty ((H₁ i).Iso (H₂ (σ i))) := by
  -- Step 1: Pick a basepoint in each nonempty connected fiber and track fiber indices along `e`.
  have hne₁ : ∀ i : I, Nonempty (W₁ i) := fun i ↦ (hconn₁ i).nonempty
  have hne₂ : ∀ j : J, Nonempty (W₂ j) := fun j ↦ (hconn₂ j).nonempty
  let u₀ : ∀ i : I, W₁ i := fun i ↦ Classical.choice (hne₁ i)
  let v₀ : ∀ j : J, W₂ j := fun j ↦ Classical.choice (hne₂ j)
  let fwd : ((i : I) × W₁ i) → ((j : J) × W₂ j) := fun x ↦ e x
  let bwd : ((j : J) × W₂ j) → ((i : I) × W₁ i) := fun y ↦ e.symm y
  let σfun : I → J := fun i ↦ (fwd ⟨i, u₀ i⟩).1
  let τfun : J → I := fun j ↦ (bwd ⟨j, v₀ j⟩).1
  have hσ : ∀ (i : I) (u : W₁ i), (fwd ⟨i, u⟩).1 = σfun i := by
    intro i u
    have hreach : (LabeledGraph.compose (⊥ : SimpleGraph I) H₁).graph.Reachable
        ⟨i, u⟩ ⟨i, u₀ i⟩ := (compose_bot_reachable_iff hconn₁).mpr rfl
    exact (compose_bot_reachable_iff hconn₂).mp (hreach.map e.toSimpleGraphIso.toHom)
  have hτ : ∀ (j : J) (v : W₂ j), (bwd ⟨j, v⟩).1 = τfun j := by
    intro j v
    have hreach : (LabeledGraph.compose (⊥ : SimpleGraph J) H₂).graph.Reachable
        ⟨j, v⟩ ⟨j, v₀ j⟩ := (compose_bot_reachable_iff hconn₂).mpr rfl
    exact (compose_bot_reachable_iff hconn₁).mp (hreach.map e.symm.toSimpleGraphIso.toHom)
  -- Step 2: Package the induced bijection `σ : I ≃ J` on fiber indices.
  let σ : I ≃ J :=
    { toFun := σfun
      invFun := τfun
      left_inv i := by
        have h1 : fwd ⟨i, u₀ i⟩ = ⟨σfun i, (fwd ⟨i, u₀ i⟩).2⟩ := rfl
        have h2 := hτ (σfun i) (fwd ⟨i, u₀ i⟩).2
        rw [← h1] at h2
        change (e.symm (e ⟨i, u₀ i⟩)).1 = τfun (σfun i) at h2
        rw [LabeledGraph.Iso.symm_apply_apply] at h2
        exact h2.symm
      right_inv j := by
        have h1 : bwd ⟨j, v₀ j⟩ = ⟨τfun j, (bwd ⟨j, v₀ j⟩).2⟩ := rfl
        have h2 := hσ (τfun j) (bwd ⟨j, v₀ j⟩).2
        rw [← h1] at h2
        change (e (e.symm ⟨j, v₀ j⟩)).1 = σfun (τfun j) at h2
        rw [LabeledGraph.Iso.apply_symm_apply] at h2
        exact h2.symm }
  have hσ' : ∀ (i : I) (u : W₁ i), (fwd ⟨i, u⟩).1 = σ i := hσ
  have hτ' : ∀ (j : J) (v : W₂ j), (bwd ⟨j, v⟩).1 = σ.symm j := hτ
  -- Step 3: Restrict `e` and `e.symm` to an isomorphism `(H₁ i).Iso (H₂ (σ i))` on each fiber.
  refine ⟨σ, fun i ↦ ?_⟩
  let f : W₁ i → W₂ (σ i) := fun u ↦ (hσ' i u) ▸ (fwd ⟨i, u⟩).2
  let g : W₂ (σ i) → W₁ i := fun v ↦ ((hτ' (σ i) v).trans (σ.left_inv i)) ▸ (bwd ⟨σ i, v⟩).2
  have hmk_f : ∀ u, (⟨σ i, f u⟩ : (j : J) × W₂ j) = fwd ⟨i, u⟩ := fun u ↦
    sigma_mk_eqRec (hσ' i u) (fwd ⟨i, u⟩).2
  have hmk_g : ∀ v, (⟨i, g v⟩ : (k : I) × W₁ k) = bwd ⟨σ i, v⟩ := fun v ↦
    sigma_mk_eqRec ((hτ' (σ i) v).trans (σ.left_inv i)) (bwd ⟨σ i, v⟩).2
  let eqv : W₁ i ≃ W₂ (σ i) :=
    { toFun := f
      invFun := g
      left_inv u := by
        have h : (⟨i, g (f u)⟩ : (k : I) × W₁ k) = ⟨i, u⟩ := by
          rw [hmk_g, hmk_f]
          exact LabeledGraph.Iso.symm_apply_apply e ⟨i, u⟩
        exact eq_of_heq (Sigma.mk.inj h).2
      right_inv v := by
        have h : (⟨σ i, f (g v)⟩ : (j : J) × W₂ j) = ⟨σ i, v⟩ := by
          rw [hmk_f, hmk_g]
          exact LabeledGraph.Iso.apply_symm_apply e ⟨σ i, v⟩
        exact eq_of_heq (Sigma.mk.inj h).2 }
  refine ⟨LabeledGraph.Iso.ofEquiv eqv (fun {u₁ u₂} ↦ ?_) (fun u ↦ ?_)⟩
  · change (H₂ (σ i)).graph.Adj (f u₁) (f u₂) ↔ (H₁ i).graph.Adj u₁ u₂
    rw [← LabeledGraph.compose_adj_mk_same (Q := (⊥ : SimpleGraph J)) (H := H₂),
      hmk_f u₁, hmk_f u₂]
    exact (e.map_adj_iff.trans (LabeledGraph.compose_adj_mk_same (Q := (⊥ : SimpleGraph I))
      (H := H₁)))
  · change (H₂ (σ i)).label (f u) = (H₁ i).label u
    rw [← LabeledGraph.compose_label_mk (Q := (⊥ : SimpleGraph J)) (H := H₂), hmk_f u]
    exact (e.map_label ⟨i, u⟩).trans (LabeledGraph.compose_label_mk (Q := (⊥ : SimpleGraph I))
      (H := H₁) i u)

private lemma list_forall₂_ofFn {α : Type*} {R : α → α → Prop} {n : ℕ} (f g : Fin n → α)
    (h : ∀ i : Fin n, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ fun i ↦ h i.succ)

private lemma equiv_of_disconnected_aux {n : ℕ}
    (ih : ∀ a b : CographFormula L, a.atomCount < n → a.toGraph.Equiv b.toGraph → a.Equiv b)
    {φ ψ : CographFormula L} (hφ_uf : φ.IsUnitFree) (hψ_uf : ψ.IsUnitFree)
    (hcard : φ.atomCount = n) (hdisc : ¬ φ.toGraph.graph.Connected)
    (heq : φ.toGraph.Equiv ψ.toGraph) : φ.Equiv ψ := by
  -- Step 1: Flatten top-level `par`-trees into connected unit-free fibers and match them via `⊥`.
  let l₁ := parList φ
  let l₂ := parList ψ
  let H₁ : ∀ i : Fin l₁.length, LabeledGraph (Fin l₁[i].toGraph.card) L :=
    fun i ↦ l₁[i].toGraph.toLabeledGraph
  let H₂ : ∀ j : Fin l₂.length, LabeledGraph (Fin l₂[j].toGraph.card) L :=
    fun j ↦ l₂[j].toGraph.toLabeledGraph
  have hconn₁ : ∀ i : Fin l₁.length, (H₁ i).graph.Connected :=
    fun i ↦ parList_mem_connected hφ_uf (List.getElem_mem i.isLt)
  have hconn₂ : ∀ j : Fin l₂.length, (H₂ j).graph.Connected :=
    fun j ↦ parList_mem_connected hψ_uf (List.getElem_mem j.isLt)
  obtain ⟨e₀⟩ := heq
  obtain ⟨eφ⟩ := (parFold_parList_equiv φ).toGraph_equiv
  obtain ⟨eψ⟩ := (parFold_parList_equiv ψ).toGraph_equiv
  let e₀' : φ.toGraph.toLabeledGraph.Iso ψ.toGraph.toLabeledGraph := e₀
  let eφ' : (parFold l₁).toGraph.toLabeledGraph.Iso φ.toGraph.toLabeledGraph := eφ
  let eψ' : (parFold l₂).toGraph.toLabeledGraph.Iso ψ.toGraph.toLabeledGraph := eψ
  let e : (LabeledGraph.compose (⊥ : SimpleGraph (Fin l₁.length)) H₁).Iso
      (LabeledGraph.compose (⊥ : SimpleGraph (Fin l₂.length)) H₂) :=
    (parFoldComposeIso l₁).symm.trans <|
      (eφ'.trans (e₀'.trans eψ'.symm)).trans (parFoldComposeIso l₂)
  -- Step 2: Apply the induction hypothesis fiberwise and lift via list congruence and permutation.
  obtain ⟨σ, hfiber_iso⟩ := fiber_iso_of_compose_bot_iso hconn₁ hconn₂ e
  have hfiber_eq : ∀ i : Fin l₁.length, l₁[i].Equiv l₂[σ i] := fun i ↦
    ih l₁[i] l₂[σ i]
      (hcard ▸ parList_atomCount_lt_of_not_connected hφ_uf hdisc (List.getElem_mem i.isLt))
      (hfiber_iso i)
  let l₁' : List (CographFormula L) := List.ofFn (fun i : Fin l₁.length ↦ l₂[σ i])
  have hforall₂ : List.Forall₂ Equiv l₁ l₁' := by
    have hl₁ : l₁ = List.ofFn (fun i : Fin l₁.length ↦ l₁[i]) :=
      (List.ofFn_getElem (xs := l₁)).symm
    conv_lhs => rw [hl₁]
    exact list_forall₂_ofFn _ _ hfiber_eq
  have hperm : l₁'.Perm l₂ := by
    have hl₂ : l₂ = List.ofFn (fun j : Fin l₂.length ↦ l₂[j]) :=
      (List.ofFn_getElem (xs := l₂)).symm
    conv_rhs => rw [hl₂]
    exact list_ofFn_perm_comp (fun j : Fin l₂.length ↦ l₂[j]) σ
  exact (parFold_parList_equiv φ).symm.trans <|
    (parFold_congr hforall₂).trans <|
      (parFold_perm_equiv hperm).trans (parFold_parList_equiv ψ)

private lemma equiv_of_toGraph_equiv_aux :
    ∀ n : ℕ, ∀ φ ψ : CographFormula L,
      φ.atomCount = n → φ.toGraph.Equiv ψ.toGraph → φ.Equiv ψ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro φ ψ hcard heq
    have hψcard : ψ.atomCount = n := by
      have hc := heq.card_eq
      rw [toGraph_card, toGraph_card] at hc
      omega
    -- Step 1: Handle the zero-atom base case by collapsing both formulas to `unit`.
    rcases eq_or_ne n 0 with rfl | hn0
    · exact (equiv_unit_of_atomCount_eq_zero hcard).trans
        (equiv_unit_of_atomCount_eq_zero hψcard).symm
    -- Step 2: Normalize to unit-free formulas and resolve the single-atom case.
    · have hφpos : 0 < φ.atomCount := by omega
      have hψpos : 0 < ψ.atomCount := by omega
      obtain ⟨φ', hφ'_uf, hφ'_eq⟩ := exists_isUnitFree_equiv hφpos
      obtain ⟨ψ', hψ'_uf, hψ'_eq⟩ := exists_isUnitFree_equiv hψpos
      have hφ'card : φ'.atomCount = n := hφ'_eq.atomCount_eq.symm.trans hcard
      have hψ'card : ψ'.atomCount = n := hψ'_eq.atomCount_eq.symm.trans hψcard
      have heq' : φ'.toGraph.Equiv ψ'.toGraph :=
        FinVertexLabeledGraph.equiv_trans (FinVertexLabeledGraph.equiv_symm hφ'_eq.toGraph_equiv)
          (FinVertexLabeledGraph.equiv_trans heq hψ'_eq.toGraph_equiv)
      suffices hmain : φ'.Equiv ψ' from hφ'_eq.trans (hmain.trans hψ'_eq.symm)
      rcases eq_or_ne n 1 with rfl | hn1
      · obtain ⟨l₁, rfl⟩ := exists_atom_of_isUnitFree_of_atomCount_eq_one hφ'_uf hφ'card
        obtain ⟨l₂, rfl⟩ := exists_atom_of_isUnitFree_of_atomCount_eq_one hψ'_uf hψ'card
        obtain ⟨e⟩ := heq'
        have hl : l₂ = l₁ := by simpa using e.map_label (0 : Fin 1)
        subst hl
        exact .refl _
      -- Step 3: For `n ≥ 2`, apply Seinsche's theorem directly or after De Morgan dualization.
      · have hge2 : 2 ≤ φ'.toGraph.card := by rw [toGraph_card]; omega
        have : Nontrivial (Fin φ'.toGraph.card) :=
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
        have hih : ∀ a b : CographFormula L, a.atomCount < n →
            a.toGraph.Equiv b.toGraph → a.Equiv b :=
          fun a b hlt hab ↦ ih a.atomCount hlt a b rfl hab
        rcases (toGraph_isCograph φ').not_connected_or_not_connected_compl with hdisc | hdiscC
        · exact equiv_of_disconnected_aux hih hφ'_uf hψ'_uf hφ'card hdisc heq'
        · have hneg_eq : (φ'.neg id).toGraph.Equiv (ψ'.neg id).toGraph := by
            obtain ⟨e⟩ := heq'
            exact ⟨(toGraphNegIso id φ').trans
              ((FinVertexLabeledGraph.Iso.dual id e).trans (toGraphNegIso id ψ').symm)⟩
          have hneg_disc : ¬ (φ'.neg id).toGraph.graph.Connected := by
            rw [toGraph_neg]
            exact hdiscC
          have hneg_equiv : (φ'.neg id).Equiv (ψ'.neg id) :=
            equiv_of_disconnected_aux hih ((isUnitFree_neg id φ').mpr hφ'_uf)
              ((isUnitFree_neg id ψ').mpr hψ'_uf) (by simp [hφ'card]) hneg_disc hneg_eq
          have hres := hneg_equiv.neg id
          rwa [neg_neg (fun _ ↦ rfl), neg_neg (fun _ ↦ rfl)] at hres

/-- **Soundness and completeness of ACU structural equivalence**: two cograph formulas are
ACU-equivalent if and only if their associated finite vertex-labeled simple graphs are isomorphic.
-/
theorem equiv_iff_toGraph_equiv (φ ψ : CographFormula L) :
    φ.Equiv ψ ↔ φ.toGraph.Equiv ψ.toGraph :=
  ⟨Equiv.toGraph_equiv, equiv_of_toGraph_equiv_aux φ.atomCount φ ψ rfl⟩

/-! ### Duffin's characterization of labeled cographs -/

private lemma isCograph_induce_fin (G : FinVertexLabeledGraph L) (hG : G.graph.IsCograph)
    (S : Set (Fin G.card)) : (G.induce S).graph.IsCograph :=
  (FinVertexLabeledGraph.induceIso G S).toSimpleGraphIso.isCograph_iff.mpr (hG.induce S)

private lemma exists_induce_pair_of_isCograph {n : ℕ}
    (ih : ∀ m < n, ∀ H : FinVertexLabeledGraph L,
      H.card = m → H.graph.IsCograph → ∃ φ : CographFormula L, φ.toGraph.Equiv H)
    {G : FinVertexLabeledGraph L} (hcard : G.card = n) (hG : G.graph.IsCograph)
    {A : Set (Fin G.card)} (hu₀ : ∃ u₀, u₀ ∈ A) (hv₀ : ∃ v₀, v₀ ∉ A) :
    ∃ φ₁ φ₂ : CographFormula L,
      Nonempty (φ₁.toGraph.Iso (G.induce Aᶜ)) ∧ Nonempty (φ₂.toGraph.Iso (G.induce A)) := by
  have hltA : (G.induce A).card < n :=
    hcard ▸ FinVertexLabeledGraph.induce_card_lt_of_exists_not_mem hv₀
  have hltAc : (G.induce Aᶜ).card < n := by
    obtain ⟨u₀, hu₀'⟩ := hu₀
    exact hcard ▸ FinVertexLabeledGraph.induce_card_lt_of_exists_not_mem ⟨u₀, fun h ↦ h hu₀'⟩
  obtain ⟨φ₁, h₁⟩ := ih (G.induce Aᶜ).card hltAc (G.induce Aᶜ) rfl
    (isCograph_induce_fin G hG Aᶜ)
  obtain ⟨φ₂, h₂⟩ := ih (G.induce A).card hltA (G.induce A) rfl
    (isCograph_induce_fin G hG A)
  exact ⟨φ₁, φ₂, h₁, h₂⟩

private lemma exists_toGraph_equiv_of_isCograph_aux :
    ∀ n : ℕ, ∀ G : FinVertexLabeledGraph L,
      G.card = n → G.graph.IsCograph → ∃ φ : CographFormula L, φ.toGraph.Equiv G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G hcard hG
    -- Step 1: Handle the 0-vertex and 1-vertex base cases directly with `unit` and `atom`.
    rcases eq_or_ne n 0 with rfl | hn0
    · have : IsEmpty (Fin G.card) := Fin.isEmpty_iff.mpr (by omega)
      refine ⟨unit, ⟨LabeledGraph.Iso.ofEquiv
        (Equiv.equivOfIsEmpty (Fin 0) (Fin G.card)) (fun {u _} ↦ Fin.elim0 u)
        (fun u ↦ Fin.elim0 u)⟩⟩
    · rcases eq_or_ne n 1 with rfl | hn1
      · let l : L := G.label ⟨0, by omega⟩
        have : Subsingleton (Fin (atom l).toGraph.card) := by
          rw [toGraph_card, atomCount_atom]
          infer_instance
        refine ⟨atom l, ⟨LabeledGraph.Iso.ofEquiv (finCongr hcard.symm)
          (fun {u v} ↦ ?_) (fun u ↦ ?_)⟩⟩
        · have huv : u = v := Subsingleton.elim u v
          subst huv
          exact iff_of_false (G.graph.loopless.irrefl _)
            ((atom l).toGraph.graph.loopless.irrefl _)
        · change G.label (finCongr hcard.symm u) = l
          have h0 : finCongr hcard.symm u = ⟨0, by omega⟩ := by
            ext; simp [Fin.eq_zero u]
          rw [h0]
      -- Step 2: For `n ≥ 2`, apply Seinsche's theorem to split along a disconnected component.
      · have hge2 : 2 ≤ G.card := by omega
        have : Nonempty (Fin G.card) := ⟨⟨0, by omega⟩⟩
        have : Nontrivial (Fin G.card) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
        rcases hG.not_connected_or_not_connected_compl with hdisc | hdiscC
        · have hnprec : ¬ G.graph.Preconnected := fun hp ↦ hdisc ⟨hp⟩
          simp only [SimpleGraph.Preconnected, not_forall] at hnprec
          obtain ⟨u₀, v₀, hnr⟩ := hnprec
          let c := G.graph.connectedComponentMk u₀
          let A : Set (Fin G.card) := c.supp
          have hu₀ : u₀ ∈ A := rfl
          have hv₀ : v₀ ∉ A := fun hm ↦ hnr (ConnectedComponent.exact hm.symm)
          have hmod : G.graph.IsModule A := c.isModule_supp
          have hno : ∀ ⦃x y : Fin G.card⦄, x ∈ A → y ∉ A → ¬ G.graph.Adj x y :=
            fun x y hx hy hadj ↦ hy ((ConnectedComponent.sound hadj.symm.reachable).trans hx)
          obtain ⟨φ₁, φ₂, ⟨e₁⟩, ⟨e₂⟩⟩ :=
            exists_induce_pair_of_isCograph ih hcard hG ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩
          have hR_empty :
              {u : Fin (G.induce Aᶜ).card |
                ∀ x ∈ A, G.graph.Adj (FinVertexLabeledGraph.induceIso G Aᶜ u).1 x} = ∅ := by
            ext u
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
            exact ⟨u₀, hu₀, fun hadj ↦ hno hu₀ (FinVertexLabeledGraph.induceIso G Aᶜ u).2 hadj.symm⟩
          have eplug : G.Iso ((G.induce Aᶜ).par (G.induce A)) := by
            have e0 := FinVertexLabeledGraph.plugIsoOfModule G hmod
            rw [hR_empty, FinVertexLabeledGraph.plug_empty_set] at e0
            exact e0
          exact ⟨par φ₁ φ₂, ⟨(FinVertexLabeledGraph.Iso.parCongr e₁ e₂).trans eplug.symm⟩⟩
        · have hnprec : ¬ G.graphᶜ.Preconnected := fun hp ↦ hdiscC ⟨hp⟩
          simp only [SimpleGraph.Preconnected, not_forall] at hnprec
          obtain ⟨u₀, v₀, hnr⟩ := hnprec
          let c := G.graphᶜ.connectedComponentMk u₀
          let A : Set (Fin G.card) := c.supp
          have hu₀ : u₀ ∈ A := rfl
          have hv₀ : v₀ ∉ A := fun hm ↦ hnr (ConnectedComponent.exact hm.symm)
          have hmod : G.graph.IsModule A := isModule_compl.mp c.isModule_supp
          have hall : ∀ ⦃x y : Fin G.card⦄, x ∈ A → y ∉ A → G.graph.Adj x y := by
            intro x y hx hy
            by_contra hnadj
            have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
            have hadj : G.graphᶜ.Adj y x := ⟨hne.symm, fun h ↦ hnadj h.symm⟩
            exact hy ((ConnectedComponent.sound hadj.reachable).trans hx)
          obtain ⟨φ₁, φ₂, ⟨e₁⟩, ⟨e₂⟩⟩ :=
            exists_induce_pair_of_isCograph ih hcard hG ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩
          have hR_univ :
              {u : Fin (G.induce Aᶜ).card |
                ∀ x ∈ A, G.graph.Adj (FinVertexLabeledGraph.induceIso G Aᶜ u).1 x} = Set.univ := by
            ext u
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            intro x hx
            exact (hall hx (FinVertexLabeledGraph.induceIso G Aᶜ u).2).symm
          have eplug : G.Iso ((G.induce Aᶜ).tens (G.induce A)) := by
            have e0 := FinVertexLabeledGraph.plugIsoOfModule G hmod
            rw [hR_univ, FinVertexLabeledGraph.plug_univ_set] at e0
            exact e0
          exact ⟨tens φ₁ φ₂, ⟨(FinVertexLabeledGraph.Iso.tensCongr e₁ e₂).trans eplug.symm⟩⟩

/-- **Duffin's Theorem (1965)** for finite vertex-labeled graphs: a finite vertex-labeled simple
graph `G` is represented up to isomorphism by some cograph formula `φ : CographFormula L` if and
only if its underlying simple graph `G.graph` is a cograph (`P₄`-free). -/
theorem exists_toGraph_equiv_iff_isCograph (G : FinVertexLabeledGraph L) :
    (∃ φ : CographFormula L, φ.toGraph.Equiv G) ↔ G.graph.IsCograph := by
  constructor
  · rintro ⟨φ, ⟨e⟩⟩
    exact e.toSimpleGraphIso.isCograph_iff.mp (toGraph_isCograph φ)
  · exact exists_toGraph_equiv_of_isCograph_aux G.card G rfl

end CographFormula

end LinearLogic
