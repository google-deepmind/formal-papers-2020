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

public import Papers.arxiv_2003_09975.SubexponentialCompleteness

/-!
# Subexponential Polymodal Logic $\mathrm{DSMALC}_\Sigma$

Formalizes the subexponential polymodal extension of the distributive full Lambek calculus
(`Rogozin.tex:575-601`) from Daniel Rogozin, *"The Distributive Full Lambek Calculus with Modal
Operators"*:
- **Subexponential signature** (`SubexpSignature`, `Rogozin.tex:577-579`): ordered quintuple
  $\Sigma = \langle \mathcal{I}, \preceq, \mathcal{W}, \mathcal{C}, \mathcal{E} \rangle$ with
  upward-closed subsets $\mathcal{W}, \mathcal{C}, \mathcal{E} \subseteq \mathcal{I}$ and
  $\mathcal{W} \cap \mathcal{C} \subseteq \mathcal{E}$;
- **Syntax and proof system** (`PolymodalFormula`, `PolymodalSequent`, `DSMALCDerivable`,
  `DSMALC`, `Rogozin.tex:581-592`), noting that `Rogozin.tex:588` prints $p \bullet \Box_s q$ as a
  typo for the exchange sequent $q \bullet \Box_s p$ of `Rogozin.tex:537`;
- **Algebraic semantics, Lindenbaum–Tarski theorem, and canonicity** (`SubexpRDMA`,
  `CanonicalExt.instSubexpRDMA`, `LindenbaumSubexpRDMA`, `isCanonical_dsmalc`,
  `Rogozin.tex:594-601`);
- **Polymodal ternary Kripke frames, discrete duality, and Kripke completeness**
  (`SubexpKripkeFrame`, `ComplexUpSet.complexSubexpRDMA`, `dualSubexpFrame`,
  `subexpRDMA_iso_complex_dual`, `isKripkeComplete_dsmalc`, `Rogozin.tex:594-601`).
-/

public section

namespace Papers.arxiv_2003_09975

open OrderDual Set

/-! ### Subexponential Signatures and Polymodal Syntax (`Rogozin.tex:577-592`) -/

/-- A **subexponential signature** (`Rogozin.tex:577-579`): an ordered quintuple
$\Sigma = \langle \mathcal{I}, \preceq, \mathcal{W}, \mathcal{C}, \mathcal{E} \rangle$ with
upward-closed subsets $\mathcal{W}, \mathcal{C}, \mathcal{E} \subseteq \mathcal{I}$ and
$\mathcal{W} \cap \mathcal{C} \subseteq \mathcal{E}$. -/
structure SubexpSignature.{u} : Type (u + 1) where
  /-- Index set $\mathcal{I}$ of subexponential labels. -/
  Index : Type u
  [preorder : Preorder Index]
  /-- Upward-closed set $\mathcal{W} \subseteq \mathcal{I}$ of weakening labels. -/
  W : Set Index
  /-- Upward-closed set $\mathcal{C} \subseteq \mathcal{I}$ of contraction labels. -/
  C : Set Index
  /-- Upward-closed set $\mathcal{E} \subseteq \mathcal{I}$ of exchange labels. -/
  E : Set Index
  W_upper : IsUpperSet W
  C_upper : IsUpperSet C
  E_upper : IsUpperSet E
  WC_subset_E : W ∩ C ⊆ E

instance SubexpSignature.instPreorder.{u} (S : SubexpSignature.{u}) :
    Preorder S.Index := S.preorder

/-- Polymodal formulas of the distributive full Lambek calculus with indexed modalities
$\Box_s$ and $\Diamond_s$ (`Rogozin.tex:581-592`). -/
inductive PolymodalFormula (I P : Type*) : Type _
  | bot | top | one | var (p : P)
  | mul (φ ψ : PolymodalFormula I P) | ldiv (φ ψ : PolymodalFormula I P)
  | rdiv (φ ψ : PolymodalFormula I P) | or (φ ψ : PolymodalFormula I P)
  | and (φ ψ : PolymodalFormula I P)
  | box (s : I) (φ : PolymodalFormula I P) | diamond (s : I) (φ : PolymodalFormula I P)
  deriving DecidableEq

namespace PolymodalFormula

/-- Simultaneous uniform substitution `σ : P → PolymodalFormula I Q` applied to a formula. -/
@[expose] def subst {I P Q : Type*} (σ : P → PolymodalFormula I Q) :
    PolymodalFormula I P → PolymodalFormula I Q
  | .bot => .bot | .top => .top | .one => .one | .var p => σ p
  | .mul φ ψ => .mul (subst σ φ) (subst σ ψ) | .ldiv φ ψ => .ldiv (subst σ φ) (subst σ ψ)
  | .rdiv φ ψ => .rdiv (subst σ φ) (subst σ ψ) | .or φ ψ => .or (subst σ φ) (subst σ ψ)
  | .and φ ψ => .and (subst σ φ) (subst σ ψ)
  | .box s φ => .box s (subst σ φ) | .diamond s φ => .diamond s (subst σ φ)

@[simp] theorem subst_id {I P : Type*} (φ : PolymodalFormula I P) :
    subst PolymodalFormula.var φ = φ := by
  induction φ with
  | bot | top | one | var => rfl
  | mul _ _ ih1 ih2 | ldiv _ _ ih1 ih2 | rdiv _ _ ih1 ih2 | or _ _ ih1 ih2
  | and _ _ ih1 ih2 => simp [subst, ih1, ih2]
  | box _ _ ih | diamond _ _ ih => simp [subst, ih]

end PolymodalFormula

/-- A polymodal sequent $\varphi \vdash \psi$ over index type `I` and variables `P`. -/
@[ext] structure PolymodalSequent (I P : Type*) where
  /-- Antecedent formula $\varphi$. -/
  lhs : PolymodalFormula I P
  /-- Succedent formula $\psi$. -/
  rhs : PolymodalFormula I P
  deriving DecidableEq

/-- Simultaneous substitution applied to both sides of a polymodal sequent. -/
@[expose] def PolymodalSequent.subst {I P Q : Type*} (σ : P → PolymodalFormula I Q)
    (s : PolymodalSequent I P) : PolymodalSequent I Q :=
  ⟨s.lhs.subst σ, s.rhs.subst σ⟩

/-! ### Proof System $\mathrm{DSMALC}_\Sigma$ (`Rogozin.tex:583-592`) -/

/-- Inductive derivability relation for $\mathrm{DSMALC}_\Sigma$ (`Rogozin.tex:583-592`).
Note: `Rogozin.tex:588` prints $\Box_s p \bullet q \dashv \vdash p \bullet \Box_s q$ as a typo
for the exchange sequent $\Box_s p \bullet q \dashv \vdash q \bullet \Box_s p$ of
`Rogozin.tex:537`. -/
inductive DSMALCDerivable (S : SubexpSignature) {P : Type*} :
    PolymodalSequent S.Index P → Prop
  | id (p : P) : DSMALCDerivable S ⟨.var p, .var p⟩
  | bot (p : P) : DSMALCDerivable S ⟨.bot, .var p⟩
  | top (p : P) : DSMALCDerivable S ⟨.var p, .top⟩
  | or_inl (p q : P) : DSMALCDerivable S ⟨.var p, .or (.var p) (.var q)⟩
  | or_inr (p q : P) : DSMALCDerivable S ⟨.var q, .or (.var p) (.var q)⟩
  | and_inl (p q : P) : DSMALCDerivable S ⟨.and (.var p) (.var q), .var p⟩
  | and_inr (p q : P) : DSMALCDerivable S ⟨.and (.var p) (.var q), .var q⟩
  | distrib (p q r : P) : DSMALCDerivable S ⟨.and (.var p) (.or (.var q) (.var r)),
      .or (.and (.var p) (.var q)) (.and (.var p) (.var r))⟩
  | mul_assoc_left (p q r : P) : DSMALCDerivable S
      ⟨.mul (.mul (.var p) (.var q)) (.var r), .mul (.var p) (.mul (.var q) (.var r))⟩
  | mul_assoc_right (p q r : P) : DSMALCDerivable S
      ⟨.mul (.var p) (.mul (.var q) (.var r)), .mul (.mul (.var p) (.var q)) (.var r)⟩
  | mul_one_left (p : P) : DSMALCDerivable S ⟨.mul (.var p) .one, .var p⟩
  | mul_one_right (p : P) : DSMALCDerivable S ⟨.var p, .mul (.var p) .one⟩
  | one_mul_left (p : P) : DSMALCDerivable S ⟨.mul .one (.var p), .var p⟩
  | one_mul_right (p : P) : DSMALCDerivable S ⟨.var p, .mul .one (.var p)⟩
  | box_mul {s s₁ s₂ : S.Index} : s ≤ s₁ → s ≤ s₂ → ∀ p q : P, DSMALCDerivable S
      ⟨.mul (.box s₁ (.var p)) (.box s₂ (.var q)), .box s (.mul (.var p) (.var q))⟩
  | box_t (s : S.Index) (p : P) : DSMALCDerivable S ⟨.box s (.var p), .var p⟩
  | box_four (s : S.Index) (p : P) : DSMALCDerivable S ⟨.box s (.var p), .box s (.box s (.var p))⟩
  | box_contr_left {s : S.Index} : s ∈ S.C → ∀ p q : P, DSMALCDerivable S
      ⟨.mul (.box s (.var p)) (.var q), .mul (.mul (.box s (.var p)) (.var q)) (.box s (.var p))⟩
  | box_contr_right {s : S.Index} : s ∈ S.C → ∀ p q : P, DSMALCDerivable S
      ⟨.mul (.var q) (.box s (.var p)), .mul (.mul (.box s (.var p)) (.var q)) (.box s (.var p))⟩
  | box_exch_left {s : S.Index} : s ∈ S.E → ∀ p q : P,
      DSMALCDerivable S ⟨.mul (.box s (.var p)) (.var q), .mul (.var q) (.box s (.var p))⟩
  | box_exch_right {s : S.Index} : s ∈ S.E → ∀ p q : P,
      DSMALCDerivable S ⟨.mul (.var q) (.box s (.var p)), .mul (.box s (.var p)) (.var q)⟩
  | box_weak {s : S.Index} : s ∈ S.W → ∀ p : P, DSMALCDerivable S ⟨.box s (.var p), .one⟩
  | box_and_left (s : S.Index) (p q : P) :
      DSMALCDerivable S ⟨.box s (.and (.var p) (.var q)), .and (.box s (.var p)) (.box s (.var q))⟩
  | box_and_right (s : S.Index) (p q : P) :
      DSMALCDerivable S ⟨.and (.box s (.var p)) (.box s (.var q)), .box s (.and (.var p) (.var q))⟩
  | box_top_left (s : S.Index) : DSMALCDerivable S ⟨.box s .top, .top⟩
  | box_top_right (s : S.Index) : DSMALCDerivable S ⟨.top, .box s .top⟩
  | diamond_or_left (s : S.Index) (p q : P) : DSMALCDerivable S
      ⟨.diamond s (.or (.var p) (.var q)), .or (.diamond s (.var p)) (.diamond s (.var q))⟩
  | diamond_or_right (s : S.Index) (p q : P) : DSMALCDerivable S
      ⟨.or (.diamond s (.var p)) (.diamond s (.var q)), .diamond s (.or (.var p) (.var q))⟩
  | diamond_bot_left (s : S.Index) : DSMALCDerivable S ⟨.diamond s .bot, .bot⟩
  | diamond_bot_right (s : S.Index) : DSMALCDerivable S ⟨.bot, .diamond s .bot⟩
  | diamond_t (s : S.Index) (p : P) : DSMALCDerivable S ⟨.var p, .diamond s (.var p)⟩
  | diamond_four (s : S.Index) (p : P) :
      DSMALCDerivable S ⟨.diamond s (.diamond s (.var p)), .diamond s (.var p)⟩
  | cut {φ ψ θ : PolymodalFormula S.Index P} :
      DSMALCDerivable S ⟨φ, ψ⟩ → DSMALCDerivable S ⟨ψ, θ⟩ → DSMALCDerivable S ⟨φ, θ⟩
  | subst {s : PolymodalSequent S.Index P} (σ : P → PolymodalFormula S.Index P) :
      DSMALCDerivable S s → DSMALCDerivable S (s.subst σ)
  | or_elim {φ ψ θ : PolymodalFormula S.Index P} :
      DSMALCDerivable S ⟨φ, ψ⟩ → DSMALCDerivable S ⟨θ, ψ⟩ → DSMALCDerivable S ⟨.or φ θ, ψ⟩
  | and_intro {φ ψ θ : PolymodalFormula S.Index P} :
      DSMALCDerivable S ⟨φ, ψ⟩ → DSMALCDerivable S ⟨φ, θ⟩ → DSMALCDerivable S ⟨φ, .and ψ θ⟩
  | ldiv_to {φ θ ψ : PolymodalFormula S.Index P} :
      DSMALCDerivable S ⟨.mul φ θ, ψ⟩ → DSMALCDerivable S ⟨θ, .ldiv φ ψ⟩
  | ldiv_from {φ θ ψ : PolymodalFormula S.Index P} :
      DSMALCDerivable S ⟨θ, .ldiv φ ψ⟩ → DSMALCDerivable S ⟨.mul φ θ, ψ⟩
  | rdiv_to {φ θ ψ : PolymodalFormula S.Index P} :
      DSMALCDerivable S ⟨.mul φ θ, ψ⟩ → DSMALCDerivable S ⟨φ, .rdiv ψ θ⟩
  | rdiv_from {φ θ ψ : PolymodalFormula S.Index P} :
      DSMALCDerivable S ⟨φ, .rdiv ψ θ⟩ → DSMALCDerivable S ⟨.mul φ θ, ψ⟩
  | box_mono {s₁ s₂ : S.Index} : s₁ ≤ s₂ → ∀ {φ ψ : PolymodalFormula S.Index P},
      DSMALCDerivable S ⟨φ, ψ⟩ → DSMALCDerivable S ⟨.box s₂ φ, .box s₁ ψ⟩
  | diamond_mono {s₁ s₂ : S.Index} : s₁ ≤ s₂ → ∀ {φ ψ : PolymodalFormula S.Index P},
      DSMALCDerivable S ⟨φ, ψ⟩ → DSMALCDerivable S ⟨.diamond s₂ φ, .diamond s₁ ψ⟩

/-- The subexponential polymodal logic $\mathrm{DSMALC}_\Sigma$ (`Rogozin.tex:592`). -/
def DSMALC (S : SubexpSignature) (P : Type*) : Set (PolymodalSequent S.Index P) :=
  {s | DSMALCDerivable S s}

/-! ### Polymodal Residuated Distributive Modal Algebras (`Rogozin.tex:594-601`) -/

/-- A **subexponential polymodal RDMA** (`Rogozin.tex:583-601`). -/
class SubexpRDMA (S : SubexpSignature) (M : Type*) extends DistribResiduatedLattice M where
  /-- Indexed necessity operator $\Box_s$. -/
  box : S.Index → M → M
  /-- Indexed possibility operator $\Diamond_s$. -/
  dia : S.Index → M → M
  box_inf : ∀ (s : S.Index) (a b : M), box s (a ⊓ b) = box s a ⊓ box s b
  box_top : ∀ s : S.Index, box s ⊤ = ⊤
  dia_sup : ∀ (s : S.Index) (a b : M), dia s (a ⊔ b) = dia s a ⊔ dia s b
  dia_bot : ∀ s : S.Index, dia s ⊥ = ⊥
  box_anti : ∀ {s₁ s₂ : S.Index}, s₁ ≤ s₂ → ∀ a : M, box s₂ a ≤ box s₁ a
  dia_anti : ∀ {s₁ s₂ : S.Index}, s₁ ≤ s₂ → ∀ a : M, dia s₂ a ≤ dia s₁ a
  box_mul_le : ∀ {s s₁ s₂ : S.Index}, s ≤ s₁ → s ≤ s₂ → ∀ a b : M,
    box s₁ a * box s₂ b ≤ box s (a * b)
  box_le_self : ∀ (s : S.Index) (a : M), box s a ≤ a
  box_le_box_box : ∀ (s : S.Index) (a : M), box s a ≤ box s (box s a)
  self_le_dia : ∀ (s : S.Index) (a : M), a ≤ dia s a
  dia_dia_le : ∀ (s : S.Index) (a : M), dia s (dia s a) ≤ dia s a
  box_contr_left : ∀ {s : S.Index}, s ∈ S.C → ∀ a b : M, box s a * b ≤ box s a * b * box s a
  box_contr_right : ∀ {s : S.Index}, s ∈ S.C → ∀ a b : M, b * box s a ≤ box s a * b * box s a
  box_exch : ∀ {s : S.Index}, s ∈ S.E → ∀ a b : M, box s a * b = b * box s a
  box_weak : ∀ {s : S.Index}, s ∈ S.W → ∀ a : M, box s a ≤ 1

namespace SubexpRDMA

/-- View a `SubexpRDMA S M` at a fixed index `s : S.Index` as a single-modal `RDMA M`. -/
@[expose, instance_reducible]
def toRDMAAt {S : SubexpSignature} (M : Type*) [SubexpRDMA S M] (s : S.Index) : RDMA M where
  box := SubexpRDMA.box s; dia := SubexpRDMA.dia s
  box_inf := SubexpRDMA.box_inf s; box_top := SubexpRDMA.box_top s
  dia_sup := SubexpRDMA.dia_sup s; dia_bot := SubexpRDMA.dia_bot s
  box_mul_le := SubexpRDMA.box_mul_le le_rfl le_rfl

theorem box_mono {S : SubexpSignature} {M : Type*} [SubexpRDMA S M] (s : S.Index)
    {a b : M} (hab : a ≤ b) : SubexpRDMA.box s a ≤ SubexpRDMA.box s b :=
  @RDMA.box_mono M (toRDMAAt M s) a b hab

theorem dia_mono {S : SubexpSignature} {M : Type*} [SubexpRDMA S M] (s : S.Index)
    {a b : M} (hab : a ≤ b) : SubexpRDMA.dia s a ≤ SubexpRDMA.dia s b :=
  @RDMA.dia_mono M (toRDMAAt M s) a b hab

end SubexpRDMA

/-- Isomorphism of subexponential polymodal RDMAs. -/
structure SubexpRDMAIso (S : SubexpSignature) (M₁ M₂ : Type*)
    [SubexpRDMA S M₁] [SubexpRDMA S M₂] extends ResiduatedLatticeIso M₁ M₂ where
  map_box' : ∀ (s : S.Index) (a : M₁), toEquiv (SubexpRDMA.box s a) = SubexpRDMA.box s (toEquiv a)
  map_dia' : ∀ (s : S.Index) (a : M₁), toEquiv (SubexpRDMA.dia s a) = SubexpRDMA.dia s (toEquiv a)

namespace PolymodalFormula

/-- Algebraic evaluation of a polymodal formula in `SubexpRDMA S M` under `v : P → M`. -/
@[expose] def evalAlg {S : SubexpSignature} {P M : Type*} [SubexpRDMA S M]
    (v : P → M) : PolymodalFormula S.Index P → M
  | .bot => ⊥ | .top => ⊤ | .one => 1 | .var p => v p
  | .mul φ ψ => evalAlg v φ * evalAlg v ψ
  | .ldiv φ ψ => ResiduatedLatticeOps.ldiv (evalAlg v φ) (evalAlg v ψ)
  | .rdiv φ ψ => ResiduatedLatticeOps.rdiv (evalAlg v φ) (evalAlg v ψ)
  | .or φ ψ => evalAlg v φ ⊔ evalAlg v ψ
  | .and φ ψ => evalAlg v φ ⊓ evalAlg v ψ
  | .box s φ => SubexpRDMA.box s (evalAlg v φ)
  | .diamond s φ => SubexpRDMA.dia s (evalAlg v φ)

section SimpEval
variable {S : SubexpSignature} {P M : Type*} [SubexpRDMA S M] (v : P → M)
@[simp] theorem evalAlg_bot : evalAlg v (.bot : PolymodalFormula S.Index P) = ⊥ := rfl
@[simp] theorem evalAlg_top : evalAlg v (.top : PolymodalFormula S.Index P) = ⊤ := rfl
@[simp] theorem evalAlg_one : evalAlg v (.one : PolymodalFormula S.Index P) = 1 := rfl
@[simp] theorem evalAlg_var (p : P) : evalAlg v (.var p : PolymodalFormula S.Index P) = v p := rfl
@[simp] theorem evalAlg_mul (φ ψ : PolymodalFormula S.Index P) :
    evalAlg v (.mul φ ψ) = evalAlg v φ * evalAlg v ψ := rfl
@[simp] theorem evalAlg_ldiv (φ ψ : PolymodalFormula S.Index P) :
    evalAlg v (.ldiv φ ψ) = ResiduatedLatticeOps.ldiv (evalAlg v φ) (evalAlg v ψ) := rfl
@[simp] theorem evalAlg_rdiv (φ ψ : PolymodalFormula S.Index P) :
    evalAlg v (.rdiv φ ψ) = ResiduatedLatticeOps.rdiv (evalAlg v φ) (evalAlg v ψ) := rfl
@[simp] theorem evalAlg_or (φ ψ : PolymodalFormula S.Index P) :
    evalAlg v (.or φ ψ) = evalAlg v φ ⊔ evalAlg v ψ := rfl
@[simp] theorem evalAlg_and (φ ψ : PolymodalFormula S.Index P) :
    evalAlg v (.and φ ψ) = evalAlg v φ ⊓ evalAlg v ψ := rfl
@[simp] theorem evalAlg_box (s : S.Index) (φ : PolymodalFormula S.Index P) :
    evalAlg v (.box s φ) = SubexpRDMA.box s (evalAlg v φ) := rfl
@[simp] theorem evalAlg_diamond (s : S.Index) (φ : PolymodalFormula S.Index P) :
    evalAlg v (.diamond s φ) = SubexpRDMA.dia s (evalAlg v φ) := rfl
end SimpEval

theorem evalAlg_subst {S : SubexpSignature} {P Q M : Type*} [SubexpRDMA S M]
    (v : Q → M) (σ : P → PolymodalFormula S.Index Q) (φ : PolymodalFormula S.Index P) :
    (φ.subst σ).evalAlg v = φ.evalAlg (fun p ↦ (σ p).evalAlg v) := by
  induction φ with
  | bot | top | one | var => rfl
  | mul _ _ ih1 ih2 | ldiv _ _ ih1 ih2 | rdiv _ _ ih1 ih2 | or _ _ ih1 ih2
  | and _ _ ih1 ih2 => simp [PolymodalFormula.subst, ih1, ih2]
  | box _ _ ih | diamond _ _ ih => simp [PolymodalFormula.subst, ih]

theorem evalAlg_iso {S : SubexpSignature} {P M₁ M₂ : Type*} [SubexpRDMA S M₁] [SubexpRDMA S M₂]
    (e : SubexpRDMAIso S M₁ M₂) (v : P → M₁) (φ : PolymodalFormula S.Index P) :
    e.toEquiv (φ.evalAlg v) = φ.evalAlg (fun p ↦ e.toEquiv (v p)) := by
  induction φ with
  | bot => exact map_bot e.toResiduatedLatticeIso.toRelIso
  | top => exact map_top e.toResiduatedLatticeIso.toRelIso
  | one => exact e.map_one'
  | var => rfl
  | mul _ _ ih1 ih2 => exact (e.map_mul' _ _).trans (congrArg₂ (· * ·) ih1 ih2)
  | ldiv _ _ ih1 ih2 => exact (e.map_ldiv' _ _).trans (congrArg₂ ResiduatedLatticeOps.ldiv ih1 ih2)
  | rdiv _ _ ih1 ih2 => exact (e.map_rdiv' _ _).trans (congrArg₂ ResiduatedLatticeOps.rdiv ih1 ih2)
  | or _ _ ih1 ih2 =>
    exact (map_sup e.toResiduatedLatticeIso.toRelIso _ _).trans (congrArg₂ (· ⊔ ·) ih1 ih2)
  | and _ _ ih1 ih2 =>
    exact (map_inf e.toResiduatedLatticeIso.toRelIso _ _).trans (congrArg₂ (· ⊓ ·) ih1 ih2)
  | box s _ ih => exact (e.map_box' s _).trans (congrArg (SubexpRDMA.box s) ih)
  | diamond s _ ih => exact (e.map_dia' s _).trans (congrArg (SubexpRDMA.dia s) ih)

end PolymodalFormula

/-- Algebraic validity of a polymodal sequent $\varphi \vdash \psi$ in `SubexpRDMA S M`. -/
def SubexpRDMA.ValidSequent {S : SubexpSignature} {P : Type*} (M : Type*) [SubexpRDMA S M]
    (s : PolymodalSequent S.Index P) : Prop :=
  ∀ v : P → M, s.lhs.evalAlg v ≤ s.rhs.evalAlg v

/-- Algebraic validity of a set of polymodal sequents in `SubexpRDMA S M`. -/
def SubexpRDMA.ValidLogic {S : SubexpSignature} {P : Type*} (M : Type*) [SubexpRDMA S M]
    (Λ : Set (PolymodalSequent S.Index P)) : Prop :=
  ∀ s ∈ Λ, SubexpRDMA.ValidSequent M s

theorem SubexpRDMAIso.validSequent_iff {S : SubexpSignature} {P M₁ M₂ : Type*}
    [SubexpRDMA S M₁] [SubexpRDMA S M₂] (e : SubexpRDMAIso S M₁ M₂)
    (s : PolymodalSequent S.Index P) :
    SubexpRDMA.ValidSequent M₁ s ↔ SubexpRDMA.ValidSequent M₂ s := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have h1 := e.map_rel_iff'.mpr (h fun p ↦ e.toEquiv.symm (v p))
    rw [PolymodalFormula.evalAlg_iso e, PolymodalFormula.evalAlg_iso e] at h1; simpa using h1
  · have h1 := h fun p ↦ e.toEquiv (v p)
    rw [← PolymodalFormula.evalAlg_iso e, ← PolymodalFormula.evalAlg_iso e] at h1
    exact e.map_rel_iff'.mp h1

/-- Soundness of $\mathrm{DSMALC}_\Sigma$ in every `SubexpRDMA S M`. -/
theorem dsmalc_valid_in_subexpRDMA (S : SubexpSignature) {P : Type*}
    (M : Type*) [SubexpRDMA S M] : SubexpRDMA.ValidLogic M (DSMALC S P) := by
  intro s hs v
  induction hs generalizing v with
  | id p => exact @le_rfl M _ (v p)
  | bot _ => exact bot_le | top _ => exact le_top
  | or_inl _ _ => exact le_sup_left | or_inr _ _ => exact le_sup_right
  | and_inl _ _ => exact inf_le_left | and_inr _ _ => exact inf_le_right
  | distrib _ _ _ => exact le_of_eq (inf_sup_left _ _ _)
  | mul_assoc_left _ _ _ => exact (mul_assoc _ _ _).le
  | mul_assoc_right _ _ _ => exact (mul_assoc _ _ _).ge
  | mul_one_left _ => exact (mul_one _).le | mul_one_right _ => exact (mul_one _).ge
  | one_mul_left _ => exact (one_mul _).le | one_mul_right _ => exact (one_mul _).ge
  | box_mul hs₁ hs₂ _ _ => exact SubexpRDMA.box_mul_le hs₁ hs₂ _ _
  | box_t s _ => exact SubexpRDMA.box_le_self s _
  | box_four s _ => exact SubexpRDMA.box_le_box_box s _
  | box_contr_left hs _ _ => exact SubexpRDMA.box_contr_left hs _ _
  | box_contr_right hs _ _ => exact SubexpRDMA.box_contr_right hs _ _
  | box_exch_left hs _ _ => exact (SubexpRDMA.box_exch hs _ _).le
  | box_exch_right hs _ _ => exact (SubexpRDMA.box_exch hs _ _).ge
  | box_weak hs _ => exact SubexpRDMA.box_weak hs _
  | box_and_left s _ _ => exact (SubexpRDMA.box_inf s _ _).le
  | box_and_right s _ _ => exact (SubexpRDMA.box_inf s _ _).ge
  | box_top_left s => exact (SubexpRDMA.box_top s).le
  | box_top_right s => exact (SubexpRDMA.box_top s).ge
  | diamond_or_left s _ _ => exact (SubexpRDMA.dia_sup s _ _).le
  | diamond_or_right s _ _ => exact (SubexpRDMA.dia_sup s _ _).ge
  | diamond_bot_left s => exact (SubexpRDMA.dia_bot s).le
  | diamond_bot_right s => exact (SubexpRDMA.dia_bot s).ge
  | diamond_t s _ => exact SubexpRDMA.self_le_dia s _
  | diamond_four s _ => exact SubexpRDMA.dia_dia_le s _
  | cut _ _ ih1 ih2 => exact (ih1 v).trans (ih2 v)
  | subst _ _ ih =>
    rw [PolymodalSequent.subst, PolymodalFormula.evalAlg_subst, PolymodalFormula.evalAlg_subst]
    exact ih _
  | or_elim _ _ ih1 ih2 => exact sup_le (ih1 v) (ih2 v)
  | and_intro _ _ ih1 ih2 => exact le_inf (ih1 v) (ih2 v)
  | ldiv_to _ ih => exact (ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mp (ih v)
  | ldiv_from _ ih => exact (ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mpr (ih v)
  | rdiv_to _ ih => exact (ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mp (ih v)
  | rdiv_from _ ih => exact (ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mpr (ih v)
  | box_mono hs _ ih => exact (SubexpRDMA.box_anti hs _).trans (SubexpRDMA.box_mono _ (ih v))
  | diamond_mono hs _ ih => exact (SubexpRDMA.dia_anti hs _).trans (SubexpRDMA.dia_mono _ (ih v))

/-! ### Lindenbaum–Tarski Completeness for $\mathrm{DSMALC}_\Sigma$ -/

section LindenbaumSubexp

private noncomputable def pvars3 (P : Type*) [Infinite P] : P × P × P := by
  classical
  let p0 := (Infinite.exists_notMem_finset (∅ : Finset P)).choose
  let p1 := (Infinite.exists_notMem_finset ({p0} : Finset P)).choose
  exact (p0, p1, (Infinite.exists_notMem_finset ({p0, p1} : Finset P)).choose)

/-- First fresh propositional variable in an infinite variable type `P`. -/
noncomputable def pvar0 (P : Type*) [Infinite P] : P := (pvars3 P).1
/-- Second fresh propositional variable in an infinite variable type `P`. -/
noncomputable def pvar1 (P : Type*) [Infinite P] : P := (pvars3 P).2.1
/-- Third fresh propositional variable in an infinite variable type `P`. -/
noncomputable def pvar2 (P : Type*) [Infinite P] : P := (pvars3 P).2.2

private lemma pvars3_distinct (P : Type*) [Infinite P] :
    pvar0 P ≠ pvar1 P ∧ pvar0 P ≠ pvar2 P ∧ pvar1 P ≠ pvar2 P := by
  classical
  have h1 := (Infinite.exists_notMem_finset
    ({(Infinite.exists_notMem_finset (∅ : Finset P)).choose} : Finset P)).choose_spec
  have h2 := (Infinite.exists_notMem_finset ({pvar0 P, pvar1 P} : Finset P)).choose_spec
  exact ⟨fun e ↦ h1 (Finset.mem_singleton.mpr e.symm),
    fun e ↦ h2 (Finset.mem_insert.mpr (Or.inl e.symm)),
    fun e ↦ h2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e.symm)))⟩

/-- Two-variable substitution mapping `pvar0 P ↦ φ` and other variables to `ψ`. -/
noncomputable def psubst2 (I P : Type*) [Infinite P] [DecidableEq P]
    (φ ψ : PolymodalFormula I P) (x : P) : PolymodalFormula I P :=
  if x = pvar0 P then φ else ψ

/-- Three-variable substitution mapping `pvar0 P ↦ φ`, `pvar1 P ↦ ψ`, and others to `θ`. -/
noncomputable def psubst3 (I P : Type*) [Infinite P] [DecidableEq P]
    (φ ψ θ : PolymodalFormula I P) (x : P) : PolymodalFormula I P :=
  if x = pvar0 P then φ else if x = pvar1 P then ψ else θ

@[simp] private lemma psubst2_var0 (I P : Type*) [Infinite P] [DecidableEq P]
    (φ ψ : PolymodalFormula I P) : psubst2 I P φ ψ (pvar0 P) = φ := by simp [psubst2]
@[simp] private lemma psubst2_var1 (I P : Type*) [Infinite P] [DecidableEq P]
    (φ ψ : PolymodalFormula I P) : psubst2 I P φ ψ (pvar1 P) = ψ := by
  simp [psubst2, (pvars3_distinct P).1.symm]
@[simp] private lemma psubst3_var0 (I P : Type*) [Infinite P] [DecidableEq P]
    (φ ψ θ : PolymodalFormula I P) : psubst3 I P φ ψ θ (pvar0 P) = φ := by simp [psubst3]
@[simp] private lemma psubst3_var1 (I P : Type*) [Infinite P] [DecidableEq P]
    (φ ψ θ : PolymodalFormula I P) : psubst3 I P φ ψ θ (pvar1 P) = ψ := by
  simp [psubst3, (pvars3_distinct P).1.symm]
@[simp] private lemma psubst3_var2 (I P : Type*) [Infinite P] [DecidableEq P]
    (φ ψ θ : PolymodalFormula I P) : psubst3 I P φ ψ θ (pvar2 P) = θ := by
  simp [psubst3, (pvars3_distinct P).2.1.symm, (pvars3_distinct P).2.2.symm]

private lemma dsmalc_inst1 {S : SubexpSignature} {P : Type*}
    {φ ψ : PolymodalFormula S.Index P} (hs : DSMALCDerivable S ⟨φ, ψ⟩)
    (α : PolymodalFormula S.Index P) :
    DSMALCDerivable S ⟨φ.subst fun _ ↦ α, ψ.subst fun _ ↦ α⟩ := .subst _ hs

private lemma dsmalc_inst2 {S : SubexpSignature} {P : Type*} [Infinite P] [DecidableEq P]
    {φ ψ : PolymodalFormula S.Index P} (hs : DSMALCDerivable S ⟨φ, ψ⟩)
    (α β : PolymodalFormula S.Index P) :
    DSMALCDerivable S ⟨φ.subst (psubst2 S.Index P α β), ψ.subst (psubst2 S.Index P α β)⟩ :=
  .subst _ hs

private lemma dsmalc_inst3 {S : SubexpSignature} {P : Type*} [Infinite P] [DecidableEq P]
    {φ ψ : PolymodalFormula S.Index P} (hs : DSMALCDerivable S ⟨φ, ψ⟩)
    (α β γ : PolymodalFormula S.Index P) :
    DSMALCDerivable S
      ⟨φ.subst (psubst3 S.Index P α β γ), ψ.subst (psubst3 S.Index P α β γ)⟩ := .subst _ hs

/-- Reflexivity $\varphi \vdash \varphi$ is derivable in $\mathrm{DSMALC}_\Sigma$. -/
theorem dsmalc_refl {S : SubexpSignature} {P : Type*} [Infinite P]
    (φ : PolymodalFormula S.Index P) : DSMALCDerivable S ⟨φ, φ⟩ :=
  dsmalc_inst1 (.id (pvar0 P)) φ

lemma dsmalc_and_mono {S : SubexpSignature} {P : Type*} [Infinite P]
    {φ₁ φ₂ ψ₁ ψ₂ : PolymodalFormula S.Index P}
    (h₁ : DSMALCDerivable S ⟨φ₁, φ₂⟩) (h₂ : DSMALCDerivable S ⟨ψ₁, ψ₂⟩) :
    DSMALCDerivable S ⟨.and φ₁ ψ₁, .and φ₂ ψ₂⟩ := by
  classical
  exact .and_intro
    (.cut (by simpa [PolymodalFormula.subst] using
      dsmalc_inst2 (.and_inl (pvar0 P) (pvar1 P)) φ₁ ψ₁) h₁)
    (.cut (by simpa [PolymodalFormula.subst] using
      dsmalc_inst2 (.and_inr (pvar0 P) (pvar1 P)) φ₁ ψ₁) h₂)

lemma dsmalc_or_mono {S : SubexpSignature} {P : Type*} [Infinite P]
    {φ₁ φ₂ ψ₁ ψ₂ : PolymodalFormula S.Index P}
    (h₁ : DSMALCDerivable S ⟨φ₁, φ₂⟩) (h₂ : DSMALCDerivable S ⟨ψ₁, ψ₂⟩) :
    DSMALCDerivable S ⟨.or φ₁ ψ₁, .or φ₂ ψ₂⟩ := by
  classical
  exact .or_elim
    (.cut h₁ (by simpa [PolymodalFormula.subst] using
      dsmalc_inst2 (.or_inl (pvar0 P) (pvar1 P)) φ₂ ψ₂))
    (.cut h₂ (by simpa [PolymodalFormula.subst] using
      dsmalc_inst2 (.or_inr (pvar0 P) (pvar1 P)) φ₂ ψ₂))

lemma dsmalc_mul_mono {S : SubexpSignature} {P : Type*} [Infinite P]
    {φ₁ φ₂ ψ₁ ψ₂ : PolymodalFormula S.Index P}
    (h₁ : DSMALCDerivable S ⟨φ₁, φ₂⟩) (h₂ : DSMALCDerivable S ⟨ψ₁, ψ₂⟩) :
    DSMALCDerivable S ⟨.mul φ₁ ψ₁, .mul φ₂ ψ₂⟩ :=
  .ldiv_from (.cut h₂ (.ldiv_to (.rdiv_from (.cut h₁ (.rdiv_to (dsmalc_refl (.mul φ₂ ψ₂)))))))

/-- Provable equivalence relation on `PolymodalFormula S.Index P` in $\mathrm{DSMALC}_\Sigma$. -/
@[expose] def dsmalcSetoid (S : SubexpSignature) (P : Type*) [Infinite P] :
    Setoid (PolymodalFormula S.Index P) where
  r φ ψ := DSMALCDerivable S ⟨φ, ψ⟩ ∧ DSMALCDerivable S ⟨ψ, φ⟩
  iseqv :=
    { refl := fun φ ↦ ⟨dsmalc_refl φ, dsmalc_refl φ⟩, symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨.cut h₁.1 h₂.1, .cut h₂.2 h₁.2⟩ }

/-- Lindenbaum–Tarski algebra of $\mathrm{DSMALC}_\Sigma$. -/
abbrev LindenbaumSubexpRDMA (S : SubexpSignature) (P : Type*) [Infinite P] : Type _ :=
  Quotient (dsmalcSetoid S P)

namespace LindenbaumSubexpRDMA

variable {S : SubexpSignature} {P : Type*} [Infinite P]

/-- Quotient class constructor into `LindenbaumSubexpRDMA S P`. -/
abbrev mk (φ : PolymodalFormula S.Index P) : LindenbaumSubexpRDMA S P :=
  Quotient.mk (dsmalcSetoid S P) φ

instance : LE (LindenbaumSubexpRDMA S P) where
  le := Quotient.lift₂ (fun φ ψ ↦ DSMALCDerivable S ⟨φ, ψ⟩) fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ .cut h₁.2 (.cut h h₂.1), fun h ↦ .cut h₁.1 (.cut h h₂.2)⟩

instance : PartialOrder (LindenbaumSubexpRDMA S P) where
  le_refl := Quotient.ind fun φ ↦ dsmalc_refl φ
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ .cut h₁ h₂
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

instance : Bot (LindenbaumSubexpRDMA S P) := ⟨mk .bot⟩
instance : Top (LindenbaumSubexpRDMA S P) := ⟨mk .top⟩
instance : One (LindenbaumSubexpRDMA S P) := ⟨mk .one⟩

instance : Min (LindenbaumSubexpRDMA S P) where
  min := Quotient.lift₂ (fun φ ψ ↦ mk (.and φ ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨dsmalc_and_mono h₁.1 h₂.1, dsmalc_and_mono h₁.2 h₂.2⟩

instance : Max (LindenbaumSubexpRDMA S P) where
  max := Quotient.lift₂ (fun φ ψ ↦ mk (.or φ ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨dsmalc_or_mono h₁.1 h₂.1, dsmalc_or_mono h₁.2 h₂.2⟩

instance : Mul (LindenbaumSubexpRDMA S P) where
  mul := Quotient.lift₂ (fun φ ψ ↦ mk (.mul φ ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨dsmalc_mul_mono h₁.1 h₂.1, dsmalc_mul_mono h₁.2 h₂.2⟩

omit [Infinite P] in
lemma ax1 {a b : PolymodalFormula S.Index P} (h : DSMALCDerivable S ⟨a, b⟩)
    (φ : PolymodalFormula S.Index P) {lhs rhs : PolymodalFormula S.Index P}
    (hl : a.subst (fun _ ↦ φ) = lhs := by simp [PolymodalFormula.subst])
    (hr : b.subst (fun _ ↦ φ) = rhs := by simp [PolymodalFormula.subst]) :
    DSMALCDerivable S ⟨lhs, rhs⟩ := by rw [← hl, ← hr]; exact dsmalc_inst1 h φ

lemma ax2 [DecidableEq P] {lhs0 rhs0 : P → P → PolymodalFormula S.Index P}
    (c : ∀ p q, DSMALCDerivable S ⟨lhs0 p q, rhs0 p q⟩)
    (φ ψ : PolymodalFormula S.Index P) {lhs rhs : PolymodalFormula S.Index P}
    (hl : (lhs0 (pvar0 P) (pvar1 P)).subst (psubst2 S.Index P φ ψ) = lhs := by
      simp [PolymodalFormula.subst])
    (hr : (rhs0 (pvar0 P) (pvar1 P)).subst (psubst2 S.Index P φ ψ) = rhs := by
      simp [PolymodalFormula.subst]) :
    DSMALCDerivable S ⟨lhs, rhs⟩ := by
  rw [← hl, ← hr]; exact dsmalc_inst2 (c (pvar0 P) (pvar1 P)) φ ψ

lemma ax3 [DecidableEq P] {lhs0 rhs0 : P → P → P → PolymodalFormula S.Index P}
    (c : ∀ p q r, DSMALCDerivable S ⟨lhs0 p q r, rhs0 p q r⟩)
    (φ ψ θ : PolymodalFormula S.Index P) {lhs rhs : PolymodalFormula S.Index P}
    (hl : (lhs0 (pvar0 P) (pvar1 P) (pvar2 P)).subst (psubst3 S.Index P φ ψ θ) = lhs := by
      simp [PolymodalFormula.subst])
    (hr : (rhs0 (pvar0 P) (pvar1 P) (pvar2 P)).subst (psubst3 S.Index P φ ψ θ) = rhs := by
      simp [PolymodalFormula.subst]) :
    DSMALCDerivable S ⟨lhs, rhs⟩ := by
  rw [← hl, ← hr]; exact dsmalc_inst3 (c (pvar0 P) (pvar1 P) (pvar2 P)) φ ψ θ

instance : SubexpRDMA S (LindenbaumSubexpRDMA S P) where
  inf := (· ⊓ ·); sup := (· ⊔ ·)
  le_inf := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ .and_intro h₁ h₂
  inf_le_left := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by classical exact ax2 .and_inl φ ψ
  inf_le_right := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by classical exact ax2 .and_inr φ ψ
  sup_le := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦ .or_elim h₁ h₂
  le_sup_left := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by classical exact ax2 .or_inl φ ψ
  le_sup_right := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by classical exact ax2 .or_inr φ ψ
  le_sup_inf := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ Quotient.ind fun θ ↦ by
    classical
    have and_comm : ∀ α β : PolymodalFormula S.Index P,
        DSMALCDerivable S ⟨.and α β, .and β α⟩ := fun α β ↦
      .and_intro (ax2 .and_inr α β) (ax2 .and_inl α β)
    have h1 : DSMALCDerivable S ⟨.and (.or φ ψ) (.or φ θ),
        .or (.and (.or φ ψ) φ) (.and (.or φ ψ) θ)⟩ := ax3 (S := S) .distrib (.or φ ψ) φ θ
    have h2 : DSMALCDerivable S ⟨.and (.or φ ψ) φ, .or φ (.and ψ θ)⟩ :=
      .cut (show DSMALCDerivable S ⟨.and (.or φ ψ) φ, φ⟩ from ax2 .and_inr (.or φ ψ) φ)
        (ax2 .or_inl φ (.and ψ θ))
    have h3 : DSMALCDerivable S ⟨.and (.or φ ψ) θ, .or (.and φ θ) (.and ψ θ)⟩ :=
      .cut (and_comm _ _)
        (.cut (ax3 .distrib θ φ ψ) (dsmalc_or_mono (and_comm θ φ) (and_comm θ ψ)))
    exact .cut h1 (.or_elim h2 (.cut h3
      (dsmalc_or_mono (ax2 .and_inl φ θ) (dsmalc_refl _))))
  bot_le := Quotient.ind fun φ ↦ ax1 (.bot (pvar0 P)) φ
  le_top := Quotient.ind fun φ ↦ ax1 (.top (pvar0 P)) φ
  mul_assoc := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ Quotient.ind fun θ ↦ by
    classical exact Quotient.sound ⟨ax3 .mul_assoc_left φ ψ θ, ax3 .mul_assoc_right φ ψ θ⟩
  one_mul := Quotient.ind fun φ ↦ Quotient.sound
    ⟨ax1 (.one_mul_left (pvar0 P)) φ, ax1 (.one_mul_right (pvar0 P)) φ⟩
  mul_one := Quotient.ind fun φ ↦ Quotient.sound
    ⟨ax1 (.mul_one_left (pvar0 P)) φ, ax1 (.mul_one_right (pvar0 P)) φ⟩
  ldiv := Quotient.lift₂ (fun φ ψ ↦ mk (.ldiv φ ψ)) fun _ _ _ _ h₁ h₂ ↦ Quotient.sound
    ⟨.ldiv_to (.cut (dsmalc_mul_mono h₁.2 (dsmalc_refl _))
      (.cut (.ldiv_from (dsmalc_refl _)) h₂.1)),
     .ldiv_to (.cut (dsmalc_mul_mono h₁.1 (dsmalc_refl _))
      (.cut (.ldiv_from (dsmalc_refl _)) h₂.2))⟩
  rdiv := Quotient.lift₂ (fun φ ψ ↦ mk (.rdiv φ ψ)) fun _ _ _ _ h₁ h₂ ↦ Quotient.sound
    ⟨.rdiv_to (.cut (dsmalc_mul_mono (dsmalc_refl _) h₂.2)
      (.cut (.rdiv_from (dsmalc_refl _)) h₁.1)),
     .rdiv_to (.cut (dsmalc_mul_mono (dsmalc_refl _) h₂.1)
      (.cut (.rdiv_from (dsmalc_refl _)) h₁.2))⟩
  mul_le_iff_le_rdiv := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ ↦
    ⟨.rdiv_to, .rdiv_from⟩
  mul_le_iff_le_ldiv := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ ↦
    ⟨.ldiv_to, .ldiv_from⟩
  box s := Quotient.lift (fun φ ↦ mk (.box s φ)) fun _ _ h ↦
    Quotient.sound ⟨.box_mono le_rfl h.1, .box_mono le_rfl h.2⟩
  dia s := Quotient.lift (fun φ ↦ mk (.diamond s φ)) fun _ _ h ↦
    Quotient.sound ⟨.diamond_mono le_rfl h.1, .diamond_mono le_rfl h.2⟩
  box_inf s := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by
    classical exact Quotient.sound ⟨ax2 (.box_and_left s) φ ψ, ax2 (.box_and_right s) φ ψ⟩
  box_top s := Quotient.sound ⟨.box_top_left s, .box_top_right s⟩
  dia_sup s := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by
    classical exact Quotient.sound ⟨ax2 (.diamond_or_left s) φ ψ, ax2 (.diamond_or_right s) φ ψ⟩
  dia_bot s := Quotient.sound ⟨.diamond_bot_left s, .diamond_bot_right s⟩
  box_anti hs := Quotient.ind fun φ ↦ .box_mono hs (dsmalc_refl φ)
  dia_anti hs := Quotient.ind fun φ ↦ .diamond_mono hs (dsmalc_refl φ)
  box_mul_le hs₁ hs₂ := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by
    classical exact ax2 (.box_mul hs₁ hs₂) φ ψ
  box_le_self s := Quotient.ind fun φ ↦ ax1 (.box_t s (pvar0 P)) φ
  box_le_box_box s := Quotient.ind fun φ ↦ ax1 (.box_four s (pvar0 P)) φ
  self_le_dia s := Quotient.ind fun φ ↦ ax1 (.diamond_t s (pvar0 P)) φ
  dia_dia_le s := Quotient.ind fun φ ↦ ax1 (.diamond_four s (pvar0 P)) φ
  box_contr_left hs := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by
    classical exact ax2 (.box_contr_left hs) φ ψ
  box_contr_right hs := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by
    classical exact ax2 (.box_contr_right hs) φ ψ
  box_exch hs := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ by
    classical exact Quotient.sound ⟨ax2 (.box_exch_left hs) φ ψ, ax2 (.box_exch_right hs) φ ψ⟩
  box_weak hs := Quotient.ind fun φ ↦ ax1 (.box_weak hs (pvar0 P)) φ

@[simp] lemma mk_mul (φ ψ : PolymodalFormula S.Index P) : mk φ * mk ψ = mk (.mul φ ψ) := rfl
@[simp] lemma mk_ldiv (φ ψ : PolymodalFormula S.Index P) :
    ResiduatedLatticeOps.ldiv (mk φ) (mk ψ) = mk (.ldiv φ ψ) := by
  change Quotient.lift₂ (fun a b ↦ mk (.ldiv a b)) _ (mk φ) (mk ψ) = _; rfl
@[simp] lemma mk_rdiv (φ ψ : PolymodalFormula S.Index P) :
    ResiduatedLatticeOps.rdiv (mk φ) (mk ψ) = mk (.rdiv φ ψ) := by
  change Quotient.lift₂ (fun a b ↦ mk (.rdiv a b)) _ (mk φ) (mk ψ) = _; rfl
@[simp] lemma mk_or (φ ψ : PolymodalFormula S.Index P) : mk φ ⊔ mk ψ = mk (.or φ ψ) := rfl
@[simp] lemma mk_and (φ ψ : PolymodalFormula S.Index P) : mk φ ⊓ mk ψ = mk (.and φ ψ) := rfl
@[simp] lemma mk_box (s : S.Index) (φ : PolymodalFormula S.Index P) :
    SubexpRDMA.box s (mk φ) = mk (.box s φ) := by
  change Quotient.lift (fun a ↦ mk (.box s a)) _ (mk φ) = _; rfl
@[simp] lemma mk_dia (s : S.Index) (φ : PolymodalFormula S.Index P) :
    SubexpRDMA.dia s (mk φ) = mk (.diamond s φ) := by
  change Quotient.lift (fun a ↦ mk (.diamond s a)) _ (mk φ) = _; rfl

/-- Canonical variable assignment `p ↦ [p]` into `LindenbaumSubexpRDMA S P`. -/
def canonAssign (p : P) : LindenbaumSubexpRDMA S P := mk (.var p)

@[simp] lemma evalAlg_canonAssign (φ : PolymodalFormula S.Index P) :
    φ.evalAlg (canonAssign (S := S)) = mk φ := by
  induction φ with
  | bot => exact show (⊥ : LindenbaumSubexpRDMA S P) = mk .bot from rfl
  | top => exact show (⊤ : LindenbaumSubexpRDMA S P) = mk .top from rfl
  | one => exact show (1 : LindenbaumSubexpRDMA S P) = mk .one from rfl
  | var => rfl
  | mul _ _ ih1 ih2 | ldiv _ _ ih1 ih2 | rdiv _ _ ih1 ih2 | or _ _ ih1 ih2
  | and _ _ ih1 ih2 => simp [ih1, ih2]
  | box _ _ ih | diamond _ _ ih => simp [ih]

lemma evalAlg_eq_mk_subst (v : P → LindenbaumSubexpRDMA S P) (φ : PolymodalFormula S.Index P) :
    φ.evalAlg v = mk (φ.subst fun p ↦ Quotient.out (v p)) := by
  induction φ with
  | bot => exact show (⊥ : LindenbaumSubexpRDMA S P) = mk .bot from rfl
  | top => exact show (⊤ : LindenbaumSubexpRDMA S P) = mk .top from rfl
  | one => exact show (1 : LindenbaumSubexpRDMA S P) = mk .one from rfl
  | var p => exact (Quotient.out_eq (v p)).symm
  | mul _ _ ih1 ih2 | ldiv _ _ ih1 ih2 | rdiv _ _ ih1 ih2 | or _ _ ih1 ih2
  | and _ _ ih1 ih2 => simp [PolymodalFormula.subst, ih1, ih2]
  | box _ _ ih | diamond _ _ ih => simp [PolymodalFormula.subst, ih]

end LindenbaumSubexpRDMA

/-- **Lindenbaum–Tarski completeness** for $\mathrm{DSMALC}_\Sigma$: a sequent is
derivable iff it is valid in `LindenbaumSubexpRDMA S P`. -/
theorem lindenbaum_dsmalc_iff (S : SubexpSignature) {P : Type*} [Infinite P]
    (s : PolymodalSequent S.Index P) :
    s ∈ DSMALC S P ↔ SubexpRDMA.ValidSequent (LindenbaumSubexpRDMA S P) s := by
  refine ⟨fun hs v ↦ ?_, fun hvalid ↦ ?_⟩
  · rw [LindenbaumSubexpRDMA.evalAlg_eq_mk_subst, LindenbaumSubexpRDMA.evalAlg_eq_mk_subst]
    exact (Quotient.lift₂_mk (fun φ ψ ↦ DSMALCDerivable S ⟨φ, ψ⟩) _ _ _).mpr
      (DSMALCDerivable.subst _ hs)
  · have h := hvalid (LindenbaumSubexpRDMA.canonAssign (S := S))
    rw [LindenbaumSubexpRDMA.evalAlg_canonAssign, LindenbaumSubexpRDMA.evalAlg_canonAssign] at h
    exact (Quotient.lift₂_mk (fun φ ψ ↦ DSMALCDerivable S ⟨φ, ψ⟩) _ _ _).mp h

end LindenbaumSubexp

/-! ### Perfect Polymodal RDMAs and Canonical Extensions (`Rogozin.tex:594-601`) -/

/-- A **perfect subexponential polymodal RDMA** (`Rogozin.tex:594-601`). -/
class IsPerfectSubexpRDMA (S : SubexpSignature) (M : Type*) extends
    IsPerfectDistribResiduatedLattice M where
  /-- Complete indexed necessity operator $\Box_s$. -/
  box : S.Index → M → M
  /-- Complete indexed possibility operator $\Diamond_s$. -/
  dia : S.Index → M → M
  box_sInf : ∀ (s : S.Index) (K : Set M), box s (sInf K) = sInf (box s '' K)
  dia_sSup : ∀ (s : S.Index) (K : Set M), dia s (sSup K) = sSup (dia s '' K)
  box_anti : ∀ {s₁ s₂ : S.Index}, s₁ ≤ s₂ → ∀ a : M, box s₂ a ≤ box s₁ a
  dia_anti : ∀ {s₁ s₂ : S.Index}, s₁ ≤ s₂ → ∀ a : M, dia s₂ a ≤ dia s₁ a
  box_mul_le : ∀ {s s₁ s₂ : S.Index}, s ≤ s₁ → s ≤ s₂ → ∀ a b : M,
    box s₁ a * box s₂ b ≤ box s (a * b)
  box_le_self : ∀ (s : S.Index) (a : M), box s a ≤ a
  box_le_box_box : ∀ (s : S.Index) (a : M), box s a ≤ box s (box s a)
  self_le_dia : ∀ (s : S.Index) (a : M), a ≤ dia s a
  dia_dia_le : ∀ (s : S.Index) (a : M), dia s (dia s a) ≤ dia s a
  box_contr_left : ∀ {s : S.Index}, s ∈ S.C → ∀ a b : M, box s a * b ≤ box s a * b * box s a
  box_contr_right : ∀ {s : S.Index}, s ∈ S.C → ∀ a b : M, b * box s a ≤ box s a * b * box s a
  box_exch : ∀ {s : S.Index}, s ∈ S.E → ∀ a b : M, box s a * b = b * box s a
  box_weak : ∀ {s : S.Index}, s ∈ S.W → ∀ a : M, box s a ≤ 1

namespace IsPerfectSubexpRDMA

/-- View a perfect subexponential RDMA as a `SubexpRDMA S M`. -/
@[expose, instance_reducible]
def toSubexpRDMA (S : SubexpSignature) (M : Type*) [IsPerfectSubexpRDMA S M] :
    SubexpRDMA S M where
  toDistribResiduatedLattice := IsPerfectDistribResiduatedLattice.toDistribResiduatedLattice M
  box := IsPerfectSubexpRDMA.box; dia := IsPerfectSubexpRDMA.dia
  box_inf s a b := by simpa [Set.image_pair] using IsPerfectSubexpRDMA.box_sInf s ({a, b} : Set M)
  box_top s := by simpa using IsPerfectSubexpRDMA.box_sInf s (∅ : Set M)
  dia_sup s a b := by simpa [Set.image_pair] using IsPerfectSubexpRDMA.dia_sSup s ({a, b} : Set M)
  dia_bot s := by simpa using IsPerfectSubexpRDMA.dia_sSup s (∅ : Set M)
  box_anti := IsPerfectSubexpRDMA.box_anti; dia_anti := IsPerfectSubexpRDMA.dia_anti
  box_mul_le := IsPerfectSubexpRDMA.box_mul_le; box_le_self := IsPerfectSubexpRDMA.box_le_self
  box_le_box_box := IsPerfectSubexpRDMA.box_le_box_box
  self_le_dia := IsPerfectSubexpRDMA.self_le_dia; dia_dia_le := IsPerfectSubexpRDMA.dia_dia_le
  box_contr_left := IsPerfectSubexpRDMA.box_contr_left
  box_contr_right := IsPerfectSubexpRDMA.box_contr_right
  box_exch := IsPerfectSubexpRDMA.box_exch; box_weak := IsPerfectSubexpRDMA.box_weak

/-- View a perfect subexponential RDMA at a fixed index `s : S.Index` as an `IsPerfectRDMA M`. -/
@[expose, instance_reducible]
def toPerfectRDMAAt {S : SubexpSignature} (M : Type*) [IsPerfectSubexpRDMA S M] (s : S.Index) :
    IsPerfectRDMA M where
  box := IsPerfectSubexpRDMA.box s; dia := IsPerfectSubexpRDMA.dia s
  box_sInf := IsPerfectSubexpRDMA.box_sInf s; dia_sSup := IsPerfectSubexpRDMA.dia_sSup s
  box_mul_le := IsPerfectSubexpRDMA.box_mul_le le_rfl le_rfl

end IsPerfectSubexpRDMA

namespace CanonicalExt

section Subexp

variable {S : SubexpSignature} {M : Type*} [SubexpRDMA S M]

/-- Canonical extension $\Box_s^\sigma$ on `CanonicalExt M`. -/
@[expose] noncomputable def subexpBox (s : S.Index) (u : CanonicalExt M) : CanonicalExt M :=
  @CanonicalExt.box M (SubexpRDMA.toRDMAAt M s) u

/-- Canonical extension $\Diamond_s^\sigma$ on `CanonicalExt M`. -/
@[expose] noncomputable def subexpDia (s : S.Index) (u : CanonicalExt M) : CanonicalExt M :=
  @CanonicalExt.dia M (SubexpRDMA.toRDMAAt M s) u

private lemma compact_singleton {K : Set M} {c : M}
    (hcomp : sInf (CanonicalExt.embed M '' K) ≤ CanonicalExt.embed M c) :
    ∃ K' : Finset M, (↑K' : Set M) ⊆ K ∧ K'.inf id ≤ c := by
  have hcomp' : sInf (CanonicalExt.embed M '' K) ≤ sSup (CanonicalExt.embed M '' {c}) := by
    rwa [Set.image_singleton, sSup_singleton]
  obtain ⟨K', _, hK', hW', hle⟩ := (CanonicalExt.isCanonicalExtension (L := M)).compact K {c} hcomp'
  exact ⟨K', hK', hle.trans (Finset.sup_le fun b hb ↦ le_of_eq (by simpa using hW' hb))⟩

private lemma finset_image_inf_bound {s : Finset M} {x : CanonicalExt M}
    (hs : ∀ a ∈ s, x ≤ CanonicalExt.embed M a) : x ≤ CanonicalExt.embed M (s.inf id) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert, id_eq, map_inf (CanonicalExt.embed M)]
    exact le_inf (hs a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))

private lemma subexpBox_eq_sInf_image {s : S.Index} {x : CanonicalExt M}
    (hx : x ∈ filterElements (CanonicalExt.embed M)) :
    subexpBox s x = sInf (CanonicalExt.embed M ''
      {c : M | ∃ a : M, x ≤ CanonicalExt.embed M a ∧ c = SubexpRDMA.box s a}) := by
  dsimp only [subexpBox]; rw [@CanonicalExt.box_on_filter M (SubexpRDMA.toRDMAAt M s) x hx]
  ext z; simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun h _ ⟨c, ⟨a, hxa, hca⟩, hcz⟩ ↦ by subst hca; exact h _ ⟨a, hxa, hcz.symm⟩,
    fun h _ ⟨a, hxa, hfaz⟩ ↦ h _ ⟨SubexpRDMA.box s a, ⟨a, hxa, rfl⟩, hfaz.symm⟩⟩

private lemma compact_box_le {s : S.Index} {x : CanonicalExt M} {c : M}
    (hx : x ∈ filterElements (CanonicalExt.embed M))
    (hxc : subexpBox s x ≤ CanonicalExt.embed M c) :
    ∃ a₀ : M, x ≤ CanonicalExt.embed M a₀ ∧ SubexpRDMA.box s a₀ ≤ c := by
  classical
  have hcomp : sInf (CanonicalExt.embed M ''
      {c' : M | ∃ a : M, x ≤ CanonicalExt.embed M a ∧ c' = SubexpRDMA.box s a}) ≤
      CanonicalExt.embed M c := by rw [← subexpBox_eq_sInf_image hx]; exact hxc
  obtain ⟨K', hK'sub, hKc⟩ := compact_singleton hcomp
  choose! fa hfa hfb using fun b : {b : M // b ∈ K'} ↦ hK'sub b.2
  refine ⟨(K'.attach.image fa).inf id, finset_image_inf_bound fun a ha ↦ ?_,
    (Finset.le_inf fun b hb ↦ ?_).trans hKc⟩
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha; exact hfa b
  · change SubexpRDMA.box s ((K'.attach.image fa).inf id) ≤ (⟨b, hb⟩ : {b : M // b ∈ K'}).1
    rw [hfb ⟨b, hb⟩]
    exact SubexpRDMA.box_mono s
      (Finset.inf_le (Finset.mem_image_of_mem fa (Finset.mem_attach _ ⟨b, hb⟩)))

private lemma subexpBox_mul_on_filter {s₁ s₂ : S.Index} {x y : CanonicalExt M}
    (hx : x ∈ filterElements (CanonicalExt.embed M))
    (hy : y ∈ filterElements (CanonicalExt.embed M)) :
    subexpBox s₁ x * subexpBox s₂ y =
      sInf {w : CanonicalExt M | ∃ a b : M, x ≤ CanonicalExt.embed M a ∧
        y ≤ CanonicalExt.embed M b ∧
          w = CanonicalExt.embed M (SubexpRDMA.box s₁ a * SubexpRDMA.box s₂ b)} := by
  let inst1 : RDMA M := SubexpRDMA.toRDMAAt M s₁
  let inst2 : RDMA M := SubexpRDMA.toRDMAAt M s₂
  rw [CanonicalExt.filter_mul_eq_sInf
    ⟨_, subexpBox_eq_sInf_image hx⟩ ⟨_, subexpBox_eq_sInf_image hy⟩]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨a, b, hxa, hyb, rfl⟩
    refine sInf_le ⟨SubexpRDMA.box s₁ a, SubexpRDMA.box s₂ b, ?_, ?_, rfl⟩
    · dsimp only [subexpBox]; rw [@CanonicalExt.box_on_filter M inst1 x hx]
      exact sInf_le (Set.mem_ofPred.mpr ⟨a, hxa, rfl⟩)
    · dsimp only [subexpBox]; rw [@CanonicalExt.box_on_filter M inst2 y hy]
      exact sInf_le (Set.mem_ofPred.mpr ⟨b, hyb, rfl⟩)
  · rintro _ ⟨a', b', hxa', hyb', rfl⟩
    obtain ⟨a₀, hxa₀, hfa0⟩ := compact_box_le hx hxa'
    obtain ⟨b₀, hyb₀, hgb0⟩ := compact_box_le hy hyb'
    exact (sInf_le (Set.mem_ofPred.mpr ⟨a₀, b₀, hxa₀, hyb₀, rfl⟩)).trans
      (OrderHomClass.mono (CanonicalExt.embed M) (ResiduatedLattice.mul_mono hfa0 hgb0))

lemma subexpBox_anti {s₁ s₂ : S.Index} (hs : s₁ ≤ s₂) (u : CanonicalExt M) :
    subexpBox s₂ u ≤ subexpBox s₁ u := by
  let inst1 : RDMA M := SubexpRDMA.toRDMAAt M s₁
  let inst2 : RDMA M := SubexpRDMA.toRDMAAt M s₂
  dsimp only [subexpBox]
  rw [@CanonicalExt.box_eq_sSup_filter M inst2 u, @CanonicalExt.box_eq_sSup_filter M inst1 u]
  refine sSup_le fun _ ⟨x, hx, hxu, h_eq⟩ ↦ ?_; subst h_eq
  refine le_trans ?_ (le_sSup (show @CanonicalExt.box M inst1 x ∈ _ from ⟨x, hx, hxu, rfl⟩))
  rw [@CanonicalExt.box_on_filter M inst2 x hx, @CanonicalExt.box_on_filter M inst1 x hx]
  refine le_sInf fun _ ⟨a, hxa, h_eq2⟩ ↦ ?_; subst h_eq2
  exact (sInf_le (Set.mem_ofPred.mpr ⟨a, hxa, rfl⟩)).trans
    (OrderHomClass.mono (CanonicalExt.embed M) (SubexpRDMA.box_anti hs a))

lemma subexpDia_anti {s₁ s₂ : S.Index} (hs : s₁ ≤ s₂) (u : CanonicalExt M) :
    subexpDia s₂ u ≤ subexpDia s₁ u := by
  let inst1 : RDMA M := SubexpRDMA.toRDMAAt M s₁
  let inst2 : RDMA M := SubexpRDMA.toRDMAAt M s₂
  dsimp only [subexpDia]
  rw [@CanonicalExt.dia_eq_sSup_filter M inst2 u, @CanonicalExt.dia_eq_sSup_filter M inst1 u]
  refine sSup_le fun _ ⟨x, hx, hxu, h_eq⟩ ↦ ?_; subst h_eq
  refine le_trans ?_ (le_sSup (show @CanonicalExt.dia M inst1 x ∈ _ from ⟨x, hx, hxu, rfl⟩))
  rw [@CanonicalExt.dia_on_filter M inst2 x hx, @CanonicalExt.dia_on_filter M inst1 x hx]
  refine le_sInf fun _ ⟨a, hxa, h_eq2⟩ ↦ ?_; subst h_eq2
  exact (sInf_le (Set.mem_ofPred.mpr ⟨a, hxa, rfl⟩)).trans
    (OrderHomClass.mono (CanonicalExt.embed M) (SubexpRDMA.dia_anti hs a))

lemma subexpBox_mul_le {s s₁ s₂ : S.Index} (hs₁ : s ≤ s₁) (hs₂ : s ≤ s₂)
    (u v : CanonicalExt M) : subexpBox s₁ u * subexpBox s₂ v ≤ subexpBox s (u * v) := by
  let inst : RDMA M := SubexpRDMA.toRDMAAt M s
  let inst1 : RDMA M := SubexpRDMA.toRDMAAt M s₁
  let inst2 : RDMA M := SubexpRDMA.toRDMAAt M s₂
  have hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      ∀ y ∈ filterElements (CanonicalExt.embed M),
        subexpBox s₁ x * subexpBox s₂ y ≤ subexpBox s (x * y) := by
    intro x hx y hy
    rw [subexpBox_mul_on_filter hx hy, CanonicalExt.filter_mul_eq_sInf hx hy]
    dsimp only [subexpBox]; rw [@CanonicalExt.box_sInf M inst]
    refine le_sInf ?_; rintro _ ⟨_, ⟨a, b, hxa, hyb, rfl⟩, rfl⟩
    rw [@CanonicalExt.embed_box M inst]
    exact (sInf_le (Set.mem_ofPred.mpr ⟨a, b, hxa, hyb, rfl⟩)).trans
      (OrderHomClass.mono (CanonicalExt.embed M) (SubexpRDMA.box_mul_le hs₁ hs₂ a b))
  dsimp only [subexpBox]
  rw [@CanonicalExt.box_eq_sSup_filter M inst1 u, @CanonicalExt.box_eq_sSup_filter M inst2 v,
    IsPerfectDistribResiduatedLattice.sSup_mul]
  refine sSup_le fun _ ⟨_, ⟨x, hx, hxu, h_eq1⟩, h_eq2⟩ ↦ ?_; subst h_eq1 h_eq2; dsimp only
  rw [IsPerfectDistribResiduatedLattice.mul_sSup]
  refine sSup_le fun _ ⟨_, ⟨y, hy, hyv, h_eq3⟩, h_eq4⟩ ↦ ?_; subst h_eq3 h_eq4; dsimp only
  exact (hfilter x hx y hy).trans
    (@CanonicalExt.box_mono M inst _ _ (IsPerfectDistribResiduatedLattice.mul_mono hxu hyv))

lemma subexpBox_le_self (s : S.Index) (u : CanonicalExt M) : subexpBox s u ≤ u := by
  let inst : RDMA M := SubexpRDMA.toRDMAAt M s
  dsimp only [subexpBox]; rw [@CanonicalExt.box_eq_sSup_filter M inst u]
  refine sSup_le fun _ ⟨x, hx, hxu, h_eq⟩ ↦ ?_; subst h_eq
  refine le_trans ?_ hxu; rw [@CanonicalExt.box_on_filter M inst x hx]
  obtain ⟨K, rfl⟩ := hx
  refine le_sInf fun _ ⟨a, haK, h_eq2⟩ ↦ ?_; subst h_eq2
  exact (sInf_le (Set.mem_ofPred.mpr ⟨a, sInf_le (Set.mem_image_of_mem _ haK), rfl⟩)).trans
    (OrderHomClass.mono (CanonicalExt.embed M) (SubexpRDMA.box_le_self s a))

lemma subexpBox_le_box_box (s : S.Index) (u : CanonicalExt M) :
    subexpBox s u ≤ subexpBox s (subexpBox s u) := by
  let inst : RDMA M := SubexpRDMA.toRDMAAt M s
  have hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      subexpBox s x ≤ subexpBox s (subexpBox s x) := by
    intro x hx
    have hfilt_bx : subexpBox s x ∈ filterElements (CanonicalExt.embed M) :=
      ⟨_, subexpBox_eq_sInf_image hx⟩
    dsimp only [subexpBox] at hfilt_bx ⊢
    rw [@CanonicalExt.box_on_filter M inst _ hfilt_bx]
    refine le_sInf fun _ ⟨c, hbxc, h_eq⟩ ↦ ?_; subst h_eq
    obtain ⟨a₀, hxa₀, hba₀_c⟩ := compact_box_le hx hbxc
    rw [@CanonicalExt.box_on_filter M inst x hx]
    exact (sInf_le (Set.mem_ofPred.mpr ⟨a₀, hxa₀, rfl⟩)).trans
      (OrderHomClass.mono (CanonicalExt.embed M)
        ((SubexpRDMA.box_le_box_box s _).trans (SubexpRDMA.box_mono s hba₀_c)))
  dsimp only [subexpBox] at hfilter ⊢
  conv_lhs => rw [@CanonicalExt.box_eq_sSup_filter M inst u]
  refine sSup_le fun _ ⟨x, hx, hxu, h_eq⟩ ↦ ?_; subst h_eq
  exact (hfilter x hx).trans
    (@CanonicalExt.box_mono M inst _ _ (@CanonicalExt.box_mono M inst _ _ hxu))

lemma subexp_self_le_dia (s : S.Index) (u : CanonicalExt M) : u ≤ subexpDia s u := by
  let inst : RDMA M := SubexpRDMA.toRDMAAt M s
  dsimp only [subexpDia]
  conv_lhs => rw [(CanonicalExt.isCanonicalExtension (L := M)).supDense_filter.eq_sSup u]
  conv_rhs => rw [@CanonicalExt.dia_eq_sSup_filter M inst u]
  refine sSup_le fun x ⟨hx, hxu⟩ ↦ le_trans ?_
    (le_sSup (show @CanonicalExt.dia M inst x ∈ _ from ⟨x, hx, hxu, rfl⟩))
  rw [@CanonicalExt.dia_on_filter M inst x hx]
  refine le_sInf fun _ ⟨a, hxa, h_eq⟩ ↦ ?_; subst h_eq
  exact hxa.trans (OrderHomClass.mono (CanonicalExt.embed M) (SubexpRDMA.self_le_dia s a))

lemma subexpDia_dia_le (s : S.Index) (u : CanonicalExt M) :
    subexpDia s (subexpDia s u) ≤ subexpDia s u := by
  let inst : RDMA M := SubexpRDMA.toRDMAAt M s
  have hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      subexpDia s (subexpDia s x) ≤ subexpDia s x := by
    intro x hx
    have hdx_im : subexpDia s x = sInf (CanonicalExt.embed M ''
        {b : M | ∃ a : M, x ≤ CanonicalExt.embed M a ∧ b = SubexpRDMA.dia s a}) := by
      dsimp only [subexpDia]; rw [@CanonicalExt.dia_on_filter M inst x hx]
      ext z; simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun h _ ⟨b, ⟨a, hxa, hb⟩, hbz⟩ ↦ by subst hb; exact h _ ⟨a, hxa, hbz.symm⟩,
        fun h _ ⟨a, hxa, hfz⟩ ↦ h _ ⟨SubexpRDMA.dia s a, ⟨a, hxa, rfl⟩, hfz.symm⟩⟩
    dsimp only [subexpDia] at hdx_im ⊢
    conv_lhs => rw [@CanonicalExt.dia_on_filter M inst _ ⟨_, hdx_im⟩]
    conv_rhs => rw [@CanonicalExt.dia_on_filter M inst x hx]
    refine le_sInf fun z hz ↦ ?_; obtain ⟨a, hxa, rfl⟩ := hz
    have hle_da : @CanonicalExt.dia M inst x ≤ CanonicalExt.embed M (SubexpRDMA.dia s a) := by
      rw [@CanonicalExt.dia_on_filter M inst x hx]; exact sInf_le ⟨a, hxa, rfl⟩
    exact (sInf_le (s := {w : CanonicalExt M | ∃ a' : M,
          @CanonicalExt.dia M inst x ≤ CanonicalExt.embed M a' ∧
          w = CanonicalExt.embed M (SubexpRDMA.dia s a')})
        ⟨SubexpRDMA.dia s a, hle_da, rfl⟩).trans
      (OrderHomClass.mono (CanonicalExt.embed M) (SubexpRDMA.dia_dia_le s a))
  dsimp only [subexpDia]
  rw [@CanonicalExt.dia_eq_sSup_filter M inst u, @CanonicalExt.dia_sSup M inst]
  refine sSup_le fun y ⟨z, ⟨⟨x, hx, hxu, h_eq⟩, h_eq2⟩⟩ ↦ ?_; subst h_eq h_eq2
  exact (hfilter x hx).trans (le_sSup ⟨x, hx, hxu, rfl⟩)

/-- Canonical extension $\mathcal{M}^\sigma$ of a `SubexpRDMA S M` as a perfect
subexponential RDMA (`Rogozin.tex:599-600`). -/
noncomputable instance instIsPerfectSubexpRDMA : IsPerfectSubexpRDMA S (CanonicalExt M) where
  box := subexpBox; dia := subexpDia
  box_sInf s := @CanonicalExt.box_sInf M (SubexpRDMA.toRDMAAt M s)
  dia_sSup s := @CanonicalExt.dia_sSup M (SubexpRDMA.toRDMAAt M s)
  box_anti := subexpBox_anti; dia_anti := subexpDia_anti
  box_mul_le := subexpBox_mul_le; box_le_self := subexpBox_le_self
  box_le_box_box := subexpBox_le_box_box; self_le_dia := subexp_self_le_dia
  dia_dia_le := subexpDia_dia_le
  box_contr_left hs u v :=
    @canonical_nc_contraction_left M (SubexpRDMA.toRDMAAt M _) (SubexpRDMA.box_contr_left hs) u v
  box_contr_right hs u v :=
    @canonical_nc_contraction_right M (SubexpRDMA.toRDMAAt M _) (SubexpRDMA.box_contr_right hs) u v
  box_exch hs u v := le_antisymm
    (@canonical_box_mul_comm_left M (SubexpRDMA.toRDMAAt M _)
      (fun a b ↦ (SubexpRDMA.box_exch hs a b).le) u v)
    (@canonical_box_mul_comm_right M (SubexpRDMA.toRDMAAt M _)
      (fun a b ↦ (SubexpRDMA.box_exch hs a b).ge) u v)
  box_weak hs u :=
    @canonical_box_weakening M (SubexpRDMA.toRDMAAt M _) (SubexpRDMA.box_weak hs) u

/-- Canonical extension $\mathcal{M}^\sigma$ as a `SubexpRDMA S (CanonicalExt M)`. -/
noncomputable instance instSubexpRDMA : SubexpRDMA S (CanonicalExt M) :=
  IsPerfectSubexpRDMA.toSubexpRDMA S (CanonicalExt M)

theorem embed_evalAlg {P : Type*} (v : P → M) (φ : PolymodalFormula S.Index P) :
    CanonicalExt.embed M (φ.evalAlg v) =
      φ.evalAlg (fun p ↦ CanonicalExt.embed M (v p)) := by
  induction φ with
  | bot => exact (CanonicalExt.embed M).map_bot'
  | top => exact (CanonicalExt.embed M).map_top'
  | one | var => rfl
  | mul _ _ ih1 ih2 => simp [PolymodalFormula.evalAlg, CanonicalExt.embed_mul, ih1, ih2]
  | ldiv _ _ ih1 ih2 => simp [PolymodalFormula.evalAlg, CanonicalExt.embed_ldiv, ih1, ih2]; rfl
  | rdiv _ _ ih1 ih2 => simp [PolymodalFormula.evalAlg, CanonicalExt.embed_rdiv, ih1, ih2]; rfl
  | or _ _ ih1 ih2 | and _ _ ih1 ih2 => simp [PolymodalFormula.evalAlg, ih1, ih2]
  | box s ψ ih =>
    dsimp only [PolymodalFormula.evalAlg]; rw [← ih]
    exact (@CanonicalExt.embed_box M (SubexpRDMA.toRDMAAt M s) (ψ.evalAlg v)).symm
  | diamond s ψ ih =>
    dsimp only [PolymodalFormula.evalAlg]; rw [← ih]
    exact (@CanonicalExt.embed_dia M (SubexpRDMA.toRDMAAt M s) (ψ.evalAlg v)).symm

end Subexp

end CanonicalExt

/-- Canonicity predicate for subexponential polymodal logics (`Rogozin.tex:595`). -/
def IsCanonicalSubexpLogic.{w, v} {S : SubexpSignature} {P : Type v}
    (Λ : Set (PolymodalSequent S.Index P)) : Prop :=
  ∀ (M : Type w) [SubexpRDMA S M], SubexpRDMA.ValidLogic M Λ →
    SubexpRDMA.ValidLogic (CanonicalExt M) Λ

/-- **Theorem (`Rogozin.tex:594-596`, part 1)**: $\mathrm{DSMALC}_\Sigma$ is canonical. -/
theorem isCanonical_dsmalc.{w, v} (S : SubexpSignature) (P : Type v) :
    IsCanonicalSubexpLogic.{w, v} (DSMALC S P) := fun M _ _ ↦
  dsmalc_valid_in_subexpRDMA S (CanonicalExt M)

/-! ### Polymodal Ternary Kripke Frames, Discrete Duality, and Kripke Completeness -/

/-- A **subexponential ternary Kripke frame** (`Rogozin.tex:594-601`) over a signature `S` on a
partially ordered set of worlds `W`. -/
structure SubexpKripkeFrame (S : SubexpSignature) (W : Type*) [PartialOrder W] where
  /-- Ternary fusion accessibility relation $R \subseteq W^3$. -/
  rel : W → W → W → Prop
  /-- Indexed binary modal relation $R_{\Box, s} \subseteq W^2$. -/
  boxRel : S.Index → W → W → Prop
  /-- Indexed binary modal relation $R_{\Diamond, s} \subseteq W^2$. -/
  diamondRel : S.Index → W → W → Prop
  /-- Upward-closed unit set $\mathcal{O} \subseteq W$. -/
  unitSet : Set W
  rel_assoc : ∀ u w u' v' : W,
    (∃ x : W, rel u w x ∧ rel x u' v') ↔ (∃ y : W, rel w u' y ∧ rel u y v')
  rel_anti_left : ∀ {u u' v w : W}, rel u v w → u' ≤ u → rel u' v w
  rel_anti_mid : ∀ {u v v' w : W}, rel u v w → v' ≤ v → rel u v' w
  rel_mono_right : ∀ {u v w w' : W}, rel u v w → w ≤ w' → rel u v w'
  le_iff_exists_unit_rel_right : ∀ v w : W, v ≤ w ↔ ∃ o ∈ unitSet, rel v o w
  le_iff_exists_unit_rel_left : ∀ v w : W, v ≤ w ↔ ∃ o ∈ unitSet, rel o v w
  unitSet_upper : IsUpperSet unitSet
  boxRel_anti_left : ∀ {s : S.Index} {u v w : W}, u ≤ v → boxRel s v w → boxRel s u w
  boxRel_mono_right : ∀ {s : S.Index} {u w w' : W}, boxRel s u w → w ≤ w' → boxRel s u w'
  diamondRel_mono_left : ∀ {s : S.Index} {u v w : W}, u ≤ v → diamondRel s u w → diamondRel s v w
  diamondRel_anti_right : ∀ {s : S.Index} {u w w' : W},
    diamondRel s u w → w' ≤ w → diamondRel s u w'
  boxRel_anti_index : ∀ {s₁ s₂ : S.Index}, s₁ ≤ s₂ → ∀ {u w : W}, boxRel s₁ u w → boxRel s₂ u w
  diamondRel_anti_index : ∀ {s₁ s₂ : S.Index}, s₁ ≤ s₂ → ∀ {u w : W},
    diamondRel s₂ u w → diamondRel s₁ u w
  box_mul_comm : ∀ {s s₁ s₂ : S.Index}, s ≤ s₁ → s ≤ s₂ → ∀ {u v w w' : W},
    rel u v w → boxRel s w w' → ∃ x y : W, rel x y w' ∧ boxRel s₁ u x ∧ boxRel s₂ v y
  boxRel_refl : ∀ (s : S.Index) (u : W), boxRel s u u
  boxRel_trans : ∀ (s : S.Index) {u v w : W}, boxRel s u v → boxRel s v w → boxRel s u w
  diamondRel_refl : ∀ (s : S.Index) (u : W), diamondRel s u u
  diamondRel_trans : ∀ (s : S.Index) {u v w : W},
    diamondRel s u v → diamondRel s v w → diamondRel s u w
  box_contr_left : ∀ {s : S.Index}, s ∈ S.C → ∀ {u v w : W}, rel u v w →
    ∃ u' v' x z : W, rel x z w ∧ rel u' v' x ∧ v ≤ v' ∧
      (∀ y : W, boxRel s u' y → boxRel s u y) ∧ (∀ y : W, boxRel s z y → boxRel s u y)
  box_contr_right : ∀ {s : S.Index}, s ∈ S.C → ∀ {u v w : W}, rel v u w →
    ∃ u' v' x z : W, rel x z w ∧ rel u' v' x ∧ v ≤ v' ∧
      (∀ y : W, boxRel s u' y → boxRel s u y) ∧ (∀ y : W, boxRel s z y → boxRel s u y)
  box_exch_left : ∀ {s : S.Index}, s ∈ S.E → ∀ {u v w : W}, rel u v w →
    ∃ u' v' : W, rel v' u' w ∧ v ≤ v' ∧ (∀ y : W, boxRel s u' y → boxRel s u y)
  box_exch_right : ∀ {s : S.Index}, s ∈ S.E → ∀ {u v w : W}, rel v u w →
    ∃ u' v' : W, rel u' v' w ∧ v ≤ v' ∧ (∀ y : W, boxRel s u' y → boxRel s u y)
  box_weak : ∀ {s : S.Index}, s ∈ S.W → ∀ u : W, u ∈ unitSet

/-- Base ternary residuated frame underlying a `SubexpKripkeFrame S W`. -/
@[expose] def SubexpKripkeFrame.toBaseFrame {S : SubexpSignature} {W : Type*} [PartialOrder W]
    (F : SubexpKripkeFrame S W) : TernaryKripkeFrame W where
  rel := F.rel; boxRel _ _ := False; diamondRel _ _ := False; unitSet := F.unitSet
  box_mul_comm _ h := False.elim h; rel_assoc := F.rel_assoc
  rel_anti_left := F.rel_anti_left; rel_anti_mid := F.rel_anti_mid
  rel_mono_right := F.rel_mono_right
  le_iff_exists_unit_rel_right := F.le_iff_exists_unit_rel_right
  le_iff_exists_unit_rel_left := F.le_iff_exists_unit_rel_left
  unitSet_upper := F.unitSet_upper
  boxRel_anti_left _ h := False.elim h; boxRel_mono_right h _ := False.elim h
  diamondRel_mono_left _ h := False.elim h; diamondRel_anti_right h _ := False.elim h

/-- Restrict a `SubexpKripkeFrame S W` to a single index `s : S.Index`. -/
@[expose] def SubexpKripkeFrame.toFrameAt {S : SubexpSignature} {W : Type*} [PartialOrder W]
    (F : SubexpKripkeFrame S W) (s : S.Index) : TernaryKripkeFrame W where
  rel := F.rel; boxRel := F.boxRel s; diamondRel := F.diamondRel s; unitSet := F.unitSet
  box_mul_comm := F.box_mul_comm le_rfl le_rfl; rel_assoc := F.rel_assoc
  rel_anti_left := F.rel_anti_left; rel_anti_mid := F.rel_anti_mid
  rel_mono_right := F.rel_mono_right
  le_iff_exists_unit_rel_right := F.le_iff_exists_unit_rel_right
  le_iff_exists_unit_rel_left := F.le_iff_exists_unit_rel_left
  unitSet_upper := F.unitSet_upper
  boxRel_anti_left := F.boxRel_anti_left; boxRel_mono_right := F.boxRel_mono_right
  diamondRel_mono_left := F.diamondRel_mono_left; diamondRel_anti_right := F.diamondRel_anti_right

/-- A polymodal Kripke model over a subexponential ternary Kripke frame `F`. -/
structure SubexpKripkeModel {S : SubexpSignature} {W : Type*} [PartialOrder W]
    (F : SubexpKripkeFrame S W) (P : Type*) where
  /-- Valuation assigning each propositional variable an upward-closed set of worlds. -/
  val : P → UpperSet W

namespace SubexpKripkeModel

variable {S : SubexpSignature} {W : Type*} [PartialOrder W] {F : SubexpKripkeFrame S W} {P : Type*}

/-- Relational satisfaction $\mathcal{M}, w \models \varphi$ for polymodal formulas. -/
def Forces (M : SubexpKripkeModel F P) (w : W) : PolymodalFormula S.Index P → Prop
  | .bot => False | .top => True | .one => w ∈ F.unitSet | .var p => w ∈ M.val p
  | .mul φ ψ => ∃ u v : W, F.rel u v w ∧ Forces M u φ ∧ Forces M v ψ
  | .ldiv φ ψ => ∀ u v : W, F.rel u w v → Forces M u φ → Forces M v ψ
  | .rdiv ψ φ => ∀ u v : W, F.rel w u v → Forces M u φ → Forces M v ψ
  | .or φ ψ => Forces M w φ ∨ Forces M w ψ
  | .and φ ψ => Forces M w φ ∧ Forces M w ψ
  | .box s φ => ∀ v : W, F.boxRel s w v → Forces M v φ
  | .diamond s φ => ∃ v : W, F.diamondRel s w v ∧ Forces M v φ

/-- Upward persistence of polymodal satisfaction along the frame order. -/
theorem Forces.mono (M : SubexpKripkeModel F P) {φ : PolymodalFormula S.Index P} {w w' : W}
    (hww' : w ≤ w') (hw : Forces M w φ) : Forces M w' φ := by
  induction φ generalizing w w' with
  | bot => exact False.elim hw
  | top => trivial
  | one => exact F.unitSet_upper hww' hw
  | var p => exact (M.val p).upper' hww' hw
  | mul _ _ _ _ =>
    obtain ⟨u, v, hrel, hu, hv⟩ := hw; exact ⟨u, v, F.rel_mono_right hrel hww', hu, hv⟩
  | ldiv _ _ _ _ => intro u v hrel hu; exact hw u v (F.rel_anti_mid hrel hww') hu
  | rdiv _ _ _ _ => intro u v hrel hu; exact hw u v (F.rel_anti_left hrel hww') hu
  | or _ _ ih1 ih2 => exact hw.elim (fun h ↦ Or.inl (ih1 hww' h)) (fun h ↦ Or.inr (ih2 hww' h))
  | and _ _ ih1 ih2 => exact ⟨ih1 hww' hw.1, ih2 hww' hw.2⟩
  | box _ _ _ => intro v hbox; exact hw v (F.boxRel_anti_left hww' hbox)
  | diamond _ _ _ => obtain ⟨v, hdia, hv⟩ := hw; exact ⟨v, F.diamondRel_mono_left hww' hdia, hv⟩

/-- Model validity of a polymodal sequent. -/
def Valid (M : SubexpKripkeModel F P) (s : PolymodalSequent S.Index P) : Prop :=
  ∀ w : W, Forces M w s.lhs → Forces M w s.rhs

end SubexpKripkeModel

/-- Frame validity of a polymodal sequent. -/
def SubexpKripkeFrame.Valid {S : SubexpSignature} {W : Type*} [PartialOrder W]
    (F : SubexpKripkeFrame S W) {P : Type*} (s : PolymodalSequent S.Index P) : Prop :=
  ∀ M : SubexpKripkeModel F P, M.Valid s

/-- Bundled subexponential ternary Kripke frame in universe `u`. -/
structure BundledSubexpKripkeFrame.{u, w} (S : SubexpSignature.{w}) : Type (max (u + 1) w) where
  /-- Underlying type of worlds. -/
  carrier : Type u
  [ord : PartialOrder carrier]
  /-- Subexponential ternary Kripke frame structure on `carrier`. -/
  frame : SubexpKripkeFrame S carrier

instance BundledSubexpKripkeFrame.instPartialOrder.{u, w} {S : SubexpSignature.{w}}
    (F : BundledSubexpKripkeFrame.{u, w} S) : PartialOrder F.carrier := F.ord

/-- Logic $\mathrm{Log}(\mathbb{F})$ of a class of subexponential ternary Kripke frames. -/
def subexpClassLog.{u, w, v} {S : SubexpSignature.{w}}
    (𝔽 : Set (BundledSubexpKripkeFrame.{u, w} S)) (P : Type v) :
    Set (PolymodalSequent S.Index P) :=
  {s | ∀ F ∈ 𝔽, F.frame.Valid s}

/-- Class $\mathrm{Frames}_\Sigma(\Lambda)$ of subexponential frames validating `Λ`. -/
def subexpLogicFrames.{u, w, v} {S : SubexpSignature.{w}} {P : Type v}
    (Λ : Set (PolymodalSequent S.Index P)) : Set (BundledSubexpKripkeFrame.{u, w} S) :=
  {F | ∀ s ∈ Λ, F.frame.Valid s}

/-- Kripke completeness of a subexponential polymodal logic `Λ` (`Rogozin.tex:595`). -/
def IsSubexpKripkeComplete.{u, w, v} (S : SubexpSignature.{w}) {P : Type v}
    (Λ : Set (PolymodalSequent S.Index P)) : Prop :=
  Λ = subexpClassLog.{u, w, v} (subexpLogicFrames.{u, w, v} Λ) P

/-! ### Complex Algebras $\mathcal{F}^+$, Dual Frames $\mathcal{M}_+$, and Discrete Duality -/

/-- Complex algebra $\mathcal{F}^+$ of a subexponential ternary Kripke frame `F` as a perfect
subexponential RDMA. -/
@[expose, instance_reducible]
noncomputable def ComplexUpSet.complexSubexpRDMA {S : SubexpSignature} {W : Type*} [PartialOrder W]
    (F : SubexpKripkeFrame S W) : IsPerfectSubexpRDMA S (ComplexUpSet W) where
  toIsPerfectDistribResiduatedLattice := ComplexUpSet.complexDRL F.toBaseFrame
  box s := ComplexUpSet.frameBox (F.toFrameAt s)
  dia s := ComplexUpSet.frameDia (F.toFrameAt s)
  box_sInf s K := (ComplexUpSet.complexRDMA (F.toFrameAt s)).box_sInf K
  dia_sSup s K := (ComplexUpSet.complexRDMA (F.toFrameAt s)).dia_sSup K
  box_anti hs A u hu w hbox := hu w (F.boxRel_anti_index hs hbox)
  dia_anti hs A u h := let ⟨w, hdia, hwA⟩ := h; ⟨w, F.diamondRel_anti_index hs hdia, hwA⟩
  box_mul_le {s s₁ s₂} hs₁ hs₂ A B w hw w' hbox := by
    change w ∈ frameMul F.toBaseFrame
      (frameBox (F.toFrameAt s₁) A) (frameBox (F.toFrameAt s₂) B) at hw
    obtain ⟨u, hu, v, hv, hrel⟩ := hw
    obtain ⟨x, y, hrel', hux, hvy⟩ := F.box_mul_comm hs₁ hs₂ hrel hbox
    exact ⟨x, hu x hux, y, hv y hvy, hrel'⟩
  box_le_self s A u hu := hu u (F.boxRel_refl s u)
  box_le_box_box s A u hu v huv w hvw := hu w (F.boxRel_trans s huv hvw)
  self_le_dia s A u hu := ⟨u, F.diamondRel_refl s u, hu⟩
  dia_dia_le s A u h := let ⟨v, huv, w, hvw, hwA⟩ := h; ⟨w, F.diamondRel_trans s huv hvw, hwA⟩
  box_contr_left hs A B w h := by
    obtain ⟨u, hu, v, hv, hrel⟩ := h
    obtain ⟨u', v', x, z, hrel1, hrel2, hv', hu', hz⟩ := F.box_contr_left hs hrel
    exact ⟨x, ⟨u', fun y hy ↦ hu y (hu' y hy), v', B.isUpperSet hv' hv, hrel2⟩,
      z, fun y hy ↦ hu y (hz y hy), hrel1⟩
  box_contr_right hs A B w h := by
    obtain ⟨v, hv, u, hu, hrel⟩ := h
    obtain ⟨u', v', x, z, hrel1, hrel2, hv', hu', hz⟩ := F.box_contr_right hs hrel
    exact ⟨x, ⟨u', fun y hy ↦ hu y (hu' y hy), v', B.isUpperSet hv' hv, hrel2⟩,
      z, fun y hy ↦ hu y (hz y hy), hrel1⟩
  box_exch hs A B := le_antisymm
    (fun w ⟨u, hu, v, hv, hrel⟩ ↦ by
      obtain ⟨u', v', hrel', hv', hu'⟩ := F.box_exch_left hs hrel
      exact ⟨v', B.isUpperSet hv' hv, u', fun y hy ↦ hu y (hu' y hy), hrel'⟩)
    (fun w ⟨v, hv, u, hu, hrel⟩ ↦ by
      obtain ⟨u', v', hrel', hv', hu'⟩ := F.box_exch_right hs hrel
      exact ⟨u', fun y hy ↦ hu y (hu' y hy), v', B.isUpperSet hv' hv, hrel'⟩)
  box_weak hs A u _ := F.box_weak hs u

/-- Frame validity of a polymodal sequent is equivalent to validity in its complex algebra
$\mathcal{F}^+$. -/
theorem subexpFrame_valid_iff_complexSubexpRDMA_valid {S : SubexpSignature} {W P : Type*}
    [PartialOrder W] (F : SubexpKripkeFrame S W) (s : PolymodalSequent S.Index P) :
    let _ := ComplexUpSet.complexSubexpRDMA F
    let _ := IsPerfectSubexpRDMA.toSubexpRDMA S (ComplexUpSet W)
    F.Valid s ↔ SubexpRDMA.ValidSequent (ComplexUpSet W) s := by
  let _ := ComplexUpSet.complexSubexpRDMA F
  let _ := IsPerfectSubexpRDMA.toSubexpRDMA S (ComplexUpSet W)
  have heval : ∀ (v : P → ComplexUpSet W) (φ : PolymodalFormula S.Index P) (w : W),
      w ∈ φ.evalAlg v ↔
        (⟨fun p ↦ ⟨(v p : Set W), (v p).isUpperSet⟩⟩ : SubexpKripkeModel F P).Forces w φ := by
    intro v φ
    induction φ with
    | bot | top | one | var _ => intro _; exact Iff.rfl
    | mul φ ψ ih1 ih2 =>
      intro w; change (∃ a ∈ φ.evalAlg v, ∃ b ∈ ψ.evalAlg v, F.rel a b w) ↔ _
      simp only [ih1, ih2]
      exact ⟨fun ⟨a, ha, b, hb, hrel⟩ ↦ ⟨a, b, hrel, ha, hb⟩,
        fun ⟨a, b, hrel, ha, hb⟩ ↦ ⟨a, ha, b, hb, hrel⟩⟩
    | ldiv φ ψ ih1 ih2 =>
      intro w; change (∀ a b : W, F.rel a w b → a ∈ φ.evalAlg v → b ∈ ψ.evalAlg v) ↔ _
      simp only [ih1, ih2]; rfl
    | rdiv ψ φ ih1 ih2 =>
      intro w; change (∀ a b : W, F.rel w a b → a ∈ φ.evalAlg v → b ∈ ψ.evalAlg v) ↔ _
      simp only [ih1, ih2]; rfl
    | or φ ψ ih1 ih2 =>
      intro w; change (w ∈ φ.evalAlg v ∨ w ∈ ψ.evalAlg v) ↔ _; simp only [ih1, ih2]; rfl
    | and φ ψ ih1 ih2 =>
      intro w; change (w ∈ φ.evalAlg v ∧ w ∈ ψ.evalAlg v) ↔ _; simp only [ih1, ih2]; rfl
    | box s φ ih =>
      intro w; change (∀ b : W, F.boxRel s w b → b ∈ φ.evalAlg v) ↔ _; simp only [ih]; rfl
    | diamond s φ ih =>
      intro w; change (∃ b : W, F.diamondRel s w b ∧ b ∈ φ.evalAlg v) ↔ _; simp only [ih]; rfl
  refine ⟨fun hF v w hw ↦ ?_, fun hAlg M w hw ↦ ?_⟩
  · change w ∈ s.lhs.evalAlg v at hw; change w ∈ s.rhs.evalAlg v
    rw [heval] at hw ⊢; exact hF ⟨fun p ↦ ⟨(v p : Set W), (v p).isUpperSet⟩⟩ w hw
  · let v : P → ComplexUpSet W := fun p ↦ ⟨(M.val p : Set W), (M.val p).upper'⟩
    have hv : (⟨fun p ↦ ⟨(v p : Set W), (v p).isUpperSet⟩⟩ : SubexpKripkeModel F P) = M := by
      cases M; rfl
    exact hv ▸ (heval v s.rhs w).mp (hAlg v ((heval v s.lhs w).mpr (hv ▸ hw)))

private lemma completeSupPrime_mul {R : Type*} [IsPerfectDistribResiduatedLattice R]
    {a b : R} {w : {x : R // CompleteSupIrred x}} (hw : w.1 ≤ a * b) :
    ∃ u v : {x : R // CompleteSupIrred x}, u.1 ≤ a ∧ v.1 ≤ b ∧ w.1 ≤ u.1 * v.1 := by
  rw [eq_sSup_completeSupIrred a, IsPerfectDistribResiduatedLattice.sSup_mul] at hw
  obtain ⟨_, ⟨u, ⟨huirr, hua⟩, rfl⟩, hwu⟩ := (completeSupPrime_of_completeSupIrred w.2) _ hw
  dsimp only at hwu
  rw [eq_sSup_completeSupIrred b, IsPerfectDistribResiduatedLattice.mul_sSup] at hwu
  obtain ⟨_, ⟨v, ⟨hvirr, hvb⟩, rfl⟩, hwuv⟩ := (completeSupPrime_of_completeSupIrred w.2) _ hwu
  exact ⟨⟨u, huirr⟩, ⟨v, hvirr⟩, hua, hvb, hwuv⟩

private def subexpBoxCone {S : SubexpSignature} {M : Type*} [IsPerfectSubexpRDMA S M]
    (s : S.Index) (u : {x : M // CompleteSupIrred x}) : M :=
  sSup ((fun x : {x : M // CompleteSupIrred x} ↦ x.1) ''
    {x : {x : M // CompleteSupIrred x} |
      IsPerfectSubexpRDMA.box s (kappaFun x.1) ≤ kappaFun u.1})

private lemma self_le_subexpBox_cone {S : SubexpSignature} {M : Type*} [IsPerfectSubexpRDMA S M]
    (s : S.Index) (u : {x : M // CompleteSupIrred x}) :
    u.1 ≤ IsPerfectSubexpRDMA.box s (subexpBoxCone s u) := by
  let A0 : Set {x : M // CompleteSupIrred x} :=
    {x | IsPerfectSubexpRDMA.box s (kappaFun x.1) ≤ kappaFun u.1}
  let c : M := sInf ((fun x : {x : M // CompleteSupIrred x} ↦ kappaFun x.1) '' A0ᶜ)
  have hc_le : c ≤ subexpBoxCone s u := by
    rw [eq_sSup_completeSupIrred c]
    refine sSup_le fun z ⟨hzirr, hzc⟩ ↦ ?_
    have hzA0 : (⟨z, hzirr⟩ : {x : M // CompleteSupIrred x}) ∈ A0 := by
      by_contra hnot
      exact ((le_kappaFun_iff hzirr z).mp (hzc.trans (sInf_le ⟨⟨z, hzirr⟩, hnot, rfl⟩))) le_rfl
    exact le_sSup ⟨⟨z, hzirr⟩, hzA0, rfl⟩
  refine le_trans ?_
    (@IsPerfectRDMA.box_mono M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s) _ _ hc_le)
  change u.1 ≤ IsPerfectSubexpRDMA.box s c
  have hboxc : IsPerfectSubexpRDMA.box s c =
      sInf ((fun x : {x : M // CompleteSupIrred x} ↦
        IsPerfectSubexpRDMA.box s (kappaFun x.1)) '' A0ᶜ) := by
    dsimp only [c]; rw [IsPerfectSubexpRDMA.box_sInf s, ← Set.image_comp]; rfl
  rw [hboxc]; refine le_sInf fun z hz ↦ ?_; obtain ⟨x, hxnot, rfl⟩ := hz
  by_contra hnot_le; exact hxnot ((le_kappaFun_iff u.2 _).mpr hnot_le)

private lemma subexpBoxRel_imp_of_le_box_cone {S : SubexpSignature} {M : Type*}
    [IsPerfectSubexpRDMA S M] {s : S.Index} {u w₀ : {x : M // CompleteSupIrred x}}
    (hw₀ : w₀.1 ≤ IsPerfectSubexpRDMA.box s (subexpBoxCone s u))
    {y : ({x : M // CompleteSupIrred x})ᵒᵈ}
    (hby : IsPerfectSubexpRDMA.box s (kappaFun (ofDual y).1) ≤ kappaFun w₀.1) :
    IsPerfectSubexpRDMA.box s (kappaFun (ofDual y).1) ≤ kappaFun u.1 := by
  by_contra hnot
  have hcone : IsPerfectSubexpRDMA.box s (subexpBoxCone s u) ≤
      IsPerfectSubexpRDMA.box s (kappaFun (ofDual y).1) := by
    refine @IsPerfectRDMA.box_mono M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s) _ _ (sSup_le ?_)
    rintro _ ⟨x, hbox, rfl⟩; dsimp only; by_contra hnotx
    have hyx : (ofDual y).1 ≤ x.1 :=
      Classical.not_not.mp ((le_kappaFun_iff (ofDual y).2 x.1).not.mp hnotx)
    have hak : kappaFun (ofDual y).1 ≤ kappaFun x.1 :=
      OrderIso.monotone (kappaIso (L := M)) (Subtype.mk_le_mk.mpr hyx)
    exact hnot ((@IsPerfectRDMA.box_mono M
      (IsPerfectSubexpRDMA.toPerfectRDMAAt M s) _ _ hak).trans hbox)
  exact ((le_kappaFun_iff w₀.2 w₀.1).mp (hw₀.trans (hcone.trans hby))) le_rfl

private lemma dual_box_contr_aux {S : SubexpSignature} {M : Type*} [IsPerfectSubexpRDMA S M]
    {s : S.Index} {u v w : ({x : M // CompleteSupIrred x})ᵒᵈ}
    (hw : (ofDual w).1 ≤ (IsPerfectSubexpRDMA.box s (subexpBoxCone s (ofDual u)) *
      (ofDual v).1) * IsPerfectSubexpRDMA.box s (subexpBoxCone s (ofDual u))) :
    ∃ u' v' x z : ({x : M // CompleteSupIrred x})ᵒᵈ,
      (ofDual w).1 ≤ (ofDual x).1 * (ofDual z).1 ∧
      (ofDual x).1 ≤ (ofDual u').1 * (ofDual v').1 ∧ v ≤ v' ∧
      (∀ y : ({x : M // CompleteSupIrred x})ᵒᵈ,
        IsPerfectSubexpRDMA.box s (kappaFun (ofDual y).1) ≤ kappaFun (ofDual u').1 →
        IsPerfectSubexpRDMA.box s (kappaFun (ofDual y).1) ≤ kappaFun (ofDual u).1) ∧
      (∀ y : ({x : M // CompleteSupIrred x})ᵒᵈ,
        IsPerfectSubexpRDMA.box s (kappaFun (ofDual y).1) ≤ kappaFun (ofDual z).1 →
        IsPerfectSubexpRDMA.box s (kappaFun (ofDual y).1) ≤ kappaFun (ofDual u).1) := by
  obtain ⟨x, z, hx, hz, hwxz⟩ := completeSupPrime_mul (w := ofDual w) hw
  obtain ⟨u', v', hu', hv', hxu'v'⟩ := completeSupPrime_mul (w := x) hx
  exact ⟨toDual u', toDual v', toDual x, toDual z, hwxz, hxu'v', hv',
    fun _ h ↦ subexpBoxRel_imp_of_le_box_cone hu' h,
    fun _ h ↦ subexpBoxRel_imp_of_le_box_cone hz h⟩

/-- Dual subexponential ternary Kripke frame $\mathcal{M}_+$ of a perfect subexponential RDMA. -/
def dualSubexpFrame (S : SubexpSignature) (M : Type*) [IsPerfectSubexpRDMA S M] :
    SubexpKripkeFrame S ({u : M // CompleteSupIrred u})ᵒᵈ where
  rel := (dualResiduatedFrame M).rel
  boxRel s u v := IsPerfectSubexpRDMA.box s (kappaFun (ofDual v).1) ≤ kappaFun (ofDual u).1
  diamondRel s u v := (ofDual u).1 ≤ IsPerfectSubexpRDMA.dia s (ofDual v).1
  unitSet := (dualResiduatedFrame M).unitSet
  rel_assoc := (dualResiduatedFrame M).rel_assoc
  rel_anti_left := (dualResiduatedFrame M).rel_anti_left
  rel_anti_mid := (dualResiduatedFrame M).rel_anti_mid
  rel_mono_right := (dualResiduatedFrame M).rel_mono_right
  le_iff_exists_unit_rel_right := (dualResiduatedFrame M).le_iff_exists_unit_rel_right
  le_iff_exists_unit_rel_left := (dualResiduatedFrame M).le_iff_exists_unit_rel_left
  unitSet_upper := (dualResiduatedFrame M).unitSet_upper
  boxRel_anti_left {s} :=
    (@dualModalFrame M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s)).boxRel_anti_left
  boxRel_mono_right {s} :=
    (@dualModalFrame M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s)).boxRel_mono_right
  diamondRel_mono_left {s} :=
    (@dualModalFrame M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s)).diamondRel_mono_left
  diamondRel_anti_right {s} :=
    (@dualModalFrame M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s)).diamondRel_anti_right
  boxRel_anti_index {s₁ s₂} hs {u w} hbox :=
    (IsPerfectSubexpRDMA.box_anti hs (kappaFun (ofDual w).1)).trans hbox
  diamondRel_anti_index {s₁ s₂} hs {u w} hdia :=
    hdia.trans (IsPerfectSubexpRDMA.dia_anti hs (ofDual w).1)
  box_mul_comm {s s₁ s₂} hs₁ hs₂ {u v w' w''} hrel hbox := by
    by_contra hall; push Not at hall
    have hprod : subexpBoxCone s₁ (ofDual u) * subexpBoxCone s₂ (ofDual v) ≤
        kappaFun (ofDual w'').1 := by
      rw [eq_sSup_completeSupIrred (subexpBoxCone s₁ (ofDual u)),
        IsPerfectDistribResiduatedLattice.sSup_mul]
      refine sSup_le ?_; rintro _ ⟨x0, ⟨hx0irr, hx0⟩, rfl⟩; dsimp only
      rw [eq_sSup_completeSupIrred (subexpBoxCone s₂ (ofDual v)),
        IsPerfectDistribResiduatedLattice.mul_sSup]
      refine sSup_le ?_; rintro _ ⟨y0, ⟨hy0irr, hy0⟩, rfl⟩; dsimp only
      obtain ⟨_, ⟨x, hx, rfl⟩, hx0x⟩ := (completeSupPrime_of_completeSupIrred hx0irr) _ hx0
      obtain ⟨_, ⟨y, hy, rfl⟩, hy0y⟩ := (completeSupPrime_of_completeSupIrred hy0irr) _ hy0
      exact (le_kappaFun_iff (ofDual w'').2 _).mpr fun hw'' ↦ hall (toDual x) (toDual y)
        (hw''.trans (IsPerfectDistribResiduatedLattice.mul_mono hx0x hy0y)) hx hy
    have hw'k : (ofDual w').1 ≤ kappaFun (ofDual w').1 := by
      calc (ofDual w').1 ≤ (ofDual u).1 * (ofDual v).1 := hrel
        _ ≤ IsPerfectSubexpRDMA.box s₁ (subexpBoxCone s₁ (ofDual u)) *
              IsPerfectSubexpRDMA.box s₂ (subexpBoxCone s₂ (ofDual v)) :=
            IsPerfectDistribResiduatedLattice.mul_mono
              (self_le_subexpBox_cone s₁ (ofDual u)) (self_le_subexpBox_cone s₂ (ofDual v))
        _ ≤ IsPerfectSubexpRDMA.box s (subexpBoxCone s₁ (ofDual u) * subexpBoxCone s₂ (ofDual v)) :=
            IsPerfectSubexpRDMA.box_mul_le hs₁ hs₂ _ _
        _ ≤ IsPerfectSubexpRDMA.box s (kappaFun (ofDual w'').1) :=
            @IsPerfectRDMA.box_mono M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s) _ _ hprod
        _ ≤ kappaFun (ofDual w').1 := hbox
    exact ((le_kappaFun_iff (ofDual w').2 _).mp hw'k) le_rfl
  boxRel_refl s u := IsPerfectSubexpRDMA.box_le_self s _
  boxRel_trans s {u v w} h1 h2 := (IsPerfectSubexpRDMA.box_le_box_box s _).trans
    ((@IsPerfectRDMA.box_mono M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s) _ _ h2).trans h1)
  diamondRel_refl s u := IsPerfectSubexpRDMA.self_le_dia s _
  diamondRel_trans s {u v w} h1 h2 := h1.trans
    ((@IsPerfectRDMA.dia_mono M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s) _ _ h2).trans
      (IsPerfectSubexpRDMA.dia_dia_le s (ofDual w).1))
  box_contr_left {s} hs {u v w} hrel := dual_box_contr_aux
    ((hrel.trans (IsPerfectDistribResiduatedLattice.mul_mono
      (self_le_subexpBox_cone s (ofDual u)) le_rfl)).trans
      (IsPerfectSubexpRDMA.box_contr_left hs _ _))
  box_contr_right {s} hs {u v w} hrel := dual_box_contr_aux
    ((hrel.trans (IsPerfectDistribResiduatedLattice.mul_mono
      le_rfl (self_le_subexpBox_cone s (ofDual u)))).trans
      (IsPerfectSubexpRDMA.box_contr_right hs _ _))
  box_exch_left {s} hs {u v w} hrel := by
    have hw : (ofDual w).1 ≤ (ofDual v).1 *
        IsPerfectSubexpRDMA.box s (subexpBoxCone s (ofDual u)) :=
      (hrel.trans (IsPerfectDistribResiduatedLattice.mul_mono
        (self_le_subexpBox_cone s (ofDual u)) le_rfl)).trans
        (IsPerfectSubexpRDMA.box_exch hs _ _).le
    obtain ⟨v', u', hv', hu', hwv'u'⟩ := completeSupPrime_mul (w := ofDual w) hw
    exact ⟨toDual u', toDual v', hwv'u', hv', fun _ h ↦ subexpBoxRel_imp_of_le_box_cone hu' h⟩
  box_exch_right {s} hs {u v w} hrel := by
    have hw : (ofDual w).1 ≤ IsPerfectSubexpRDMA.box s (subexpBoxCone s (ofDual u)) *
        (ofDual v).1 :=
      (hrel.trans (IsPerfectDistribResiduatedLattice.mul_mono
        le_rfl (self_le_subexpBox_cone s (ofDual u)))).trans
        (IsPerfectSubexpRDMA.box_exch hs _ _).ge
    obtain ⟨u', v', hu', hv', hwu'v'⟩ := completeSupPrime_mul (w := ofDual w) hw
    exact ⟨toDual u', toDual v', hwu'v', hv', fun _ h ↦ subexpBoxRel_imp_of_le_box_cone hu' h⟩
  box_weak {s} hs u := by
    change (ofDual u).1 ≤ 1
    exact le_top.trans (((IsPerfectSubexpRDMA.toSubexpRDMA S M).box_top s).symm.trans_le
      (IsPerfectSubexpRDMA.box_weak hs (⊤ : M)))

/-- **Discrete duality** (`Rogozin.tex:506, 594-601`): any perfect subexponential RDMA
$\mathcal{M}$ is isomorphic to $(\mathcal{M}_+)^+$. -/
noncomputable def subexpRDMA_iso_complex_dual (S : SubexpSignature) (M : Type*)
    [IsPerfectSubexpRDMA S M] :
    let instM := IsPerfectSubexpRDMA.toSubexpRDMA S M
    let _ := ComplexUpSet.complexSubexpRDMA (dualSubexpFrame S M)
    let instC := IsPerfectSubexpRDMA.toSubexpRDMA S (ComplexUpSet ({u : M // CompleteSupIrred u})ᵒᵈ)
    @SubexpRDMAIso S M (ComplexUpSet ({u : M // CompleteSupIrred u})ᵒᵈ) instM instC :=
  let instM := IsPerfectSubexpRDMA.toSubexpRDMA S M
  let _ := ComplexUpSet.complexSubexpRDMA (dualSubexpFrame S M)
  let instC := IsPerfectSubexpRDMA.toSubexpRDMA S (ComplexUpSet ({u : M // CompleteSupIrred u})ᵒᵈ)
  @SubexpRDMAIso.mk S M (ComplexUpSet ({u : M // CompleteSupIrred u})ᵒᵈ) instM instC
    (perfectDRL_iso_complex_dual M)
    (fun s a ↦ @PerfectRDMAIso.map_box' M (ComplexUpSet ({u : M // CompleteSupIrred u})ᵒᵈ)
      (IsPerfectSubexpRDMA.toPerfectRDMAAt M s)
      (ComplexUpSet.complexRDMA ((dualSubexpFrame S M).toFrameAt s))
      (@perfectRDMA_iso_complex_dual M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s)) a)
    (fun s a ↦ @PerfectRDMAIso.map_dia' M (ComplexUpSet ({u : M // CompleteSupIrred u})ᵒᵈ)
      (IsPerfectSubexpRDMA.toPerfectRDMAAt M s)
      (ComplexUpSet.complexRDMA ((dualSubexpFrame S M).toFrameAt s))
      (@perfectRDMA_iso_complex_dual M (IsPerfectSubexpRDMA.toPerfectRDMAAt M s)) a)

/-- **Theorem (`Rogozin.tex:594-601`, part 2)**: $\mathrm{DSMALC}_\Sigma$ is Kripke
complete with respect to the class of all subexponential ternary Kripke frames. -/
theorem isKripkeComplete_dsmalc.{u₁, u₂} (S : SubexpSignature.{u₁}) (P : Type u₂) [Infinite P] :
    IsSubexpKripkeComplete.{max u₁ u₂, u₁, u₂} S (DSMALC S P) := by
  refine Set.Subset.antisymm (fun s hs F hF ↦ hF s hs) fun s hs ↦ ?_
  let M := LindenbaumSubexpRDMA S P
  have hM_valid : SubexpRDMA.ValidLogic M (DSMALC S P) := fun t ht ↦
    (lindenbaum_dsmalc_iff S t).mp ht
  have hσ_valid : SubexpRDMA.ValidLogic (CanonicalExt M) (DSMALC S P) :=
    isCanonical_dsmalc S P M hM_valid
  let F : BundledSubexpKripkeFrame.{max u₁ u₂, u₁} S :=
    ⟨({u : CanonicalExt M // CompleteSupIrred u})ᵒᵈ, dualSubexpFrame S (CanonicalExt M)⟩
  let iso := subexpRDMA_iso_complex_dual S (CanonicalExt M)
  let _ := ComplexUpSet.complexSubexpRDMA F.frame
  let _ := IsPerfectSubexpRDMA.toSubexpRDMA S (ComplexUpSet F.carrier)
  have hF_valid : ∀ t ∈ DSMALC S P, F.frame.Valid t := fun t ht ↦
    (subexpFrame_valid_iff_complexSubexpRDMA_valid F.frame t).mpr
      ((iso.validSequent_iff t).mp (hσ_valid t ht))
  have hσs : SubexpRDMA.ValidSequent (CanonicalExt M) s :=
    (iso.validSequent_iff s).mpr
      ((subexpFrame_valid_iff_complexSubexpRDMA_valid F.frame s).mp (hs F hF_valid))
  have hMs : SubexpRDMA.ValidSequent M s := by
    intro v
    have h := hσs (fun p ↦ CanonicalExt.embed M (v p))
    rw [← CanonicalExt.embed_evalAlg v s.lhs, ← CanonicalExt.embed_evalAlg v s.rhs] at h
    exact ((CanonicalExt.isCanonicalExtension (L := M)).le_iff_le _ _).mp h
  exact (lindenbaum_dsmalc_iff S s).mpr hMs

end Papers.arxiv_2003_09975
