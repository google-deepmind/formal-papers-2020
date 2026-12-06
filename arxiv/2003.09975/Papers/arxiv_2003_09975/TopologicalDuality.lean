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

public import Papers.arxiv_2003_09975.KripkeCompleteness

/-!
# Topological Priestley Duality for Residuated Distributive Modal Algebras

Formalizes Section 5 (`Rogozin.tex:603-716`) of Daniel Rogozin,
*"The Distributive Full Lambek Calculus with Modal Operators"*:
- `BDRLSpace` and `ModalBDRLSpace` (`Rogozin.tex:611-639`): Priestley spaces equipped with
  compatible ternary multiplication and binary modal accessibility relations, together with
  `ModalBDRLSpace.toTernaryKripkeFrame`;
- `ClopenUpperSet.dualRDMA` and `PrimeSpectrumBDL.dualModalBDRLSpace` (`Rogozin.tex:641-677`):
  duality between modal `bDRL`-spaces and residuated distributive modal algebras;
- `ContinuousBoundedMorphism`, `ModalBDRLSpaceIso`, and `TKFCat` (`Rogozin.tex:679-684`):
  continuous order-preserving bounded morphisms and the category of topological Kripke frames;
- `rdma_iso_dualAlgebra_dualSpace`, `modalBDRLSpace_iso_dualSpace_dualAlgebra`, and
  `dualEquiv_RDMACat_TKFCat : RDMACat.{u}ᵒᵖ ≌ TKFCat.{u}` (`Rogozin.tex:686-714`):
  algebraic, spatial, and categorical Priestley duality for RDMAs.
-/

@[expose] public section

namespace Papers.arxiv_2003_09975

open OrderDual CategoryTheory

/-! ### `bDRL`-Spaces and Modal `bDRL`-Spaces -/

/-- Ternary image product $R[A, B, -] = \{ z \in X \mid \exists a \in A,\; \exists b \in B,\;
R(a, b, z) \}$ of two clopen upper sets. -/
def relSetMul {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (rel : X → X → X → Prop) (A B : ClopenUpperSet X) : Set X :=
  {z : X | ∃ a ∈ A, ∃ b ∈ B, rel a b z}

/-- Right-residual set $\{ z \in X \mid R[z, B, -] \subseteq A \}$ of two clopen upper sets. -/
def relSetRdiv {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (rel : X → X → X → Prop) (A B : ClopenUpperSet X) : Set X :=
  {z : X | ∀ b ∈ B, ∀ w : X, rel z b w → w ∈ A}

/-- Left-residual set $\{ z \in X \mid R[B, z, -] \subseteq A \}$ of two clopen upper sets. -/
def relSetLdiv {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (rel : X → X → X → Prop) (B A : ClopenUpperSet X) : Set X :=
  {z : X | ∀ b ∈ B, ∀ w : X, rel b z w → w ∈ A}

@[simp, grind =] lemma mem_relSetMul_iff {X : Type*} [PartialOrder X] [TopologicalSpace X]
    {rel : X → X → X → Prop} {A B : ClopenUpperSet X} {z : X} :
    z ∈ relSetMul rel A B ↔ ∃ a ∈ A, ∃ b ∈ B, rel a b z := Iff.rfl

@[simp, grind =] lemma mem_relSetRdiv_iff {X : Type*} [PartialOrder X] [TopologicalSpace X]
    {rel : X → X → X → Prop} {A B : ClopenUpperSet X} {z : X} :
    z ∈ relSetRdiv rel A B ↔ ∀ b ∈ B, ∀ w : X, rel z b w → w ∈ A := Iff.rfl

@[simp, grind =] lemma mem_relSetLdiv_iff {X : Type*} [PartialOrder X] [TopologicalSpace X]
    {rel : X → X → X → Prop} {B A : ClopenUpperSet X} {z : X} :
    z ∈ relSetLdiv rel B A ↔ ∀ b ∈ B, ∀ w : X, rel b z w → w ∈ A := Iff.rfl

/-- A **`bDRL`-space** is a compact partially ordered Priestley space equipped with a ternary
relation `rel` and a clopen upper unit set `unitSet` satisfying associativity, order
compatibility, clopen closure under ternary product and residuals, total disconnectedness, and
unit laws. -/
class BDRLSpace (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] where
  /-- Ternary accessibility relation $R \subseteq X^3$. -/
  rel : X → X → X → Prop
  /-- Distinguished clopen upper unit set $E \in \mathrm{ClUp}(X)$. -/
  unitSet : ClopenUpperSet X
  /-- Relational associativity of `rel`. -/
  rel_assoc : ∀ u w u' v' : X,
    (∃ x : X, rel u w x ∧ rel x u' v') ↔ (∃ y : X, rel w u' y ∧ rel u y v')
  /-- Antitonicity of `rel` in its first argument. -/
  rel_anti_left : ∀ {u u' v w : X}, rel u v w → u' ≤ u → rel u' v w
  /-- Antitonicity of `rel` in its second argument. -/
  rel_anti_mid : ∀ {u v v' w : X}, rel u v w → v' ≤ v → rel u v' w
  /-- Monotonicity of `rel` in its third argument. -/
  rel_mono_right : ∀ {u v w w' : X}, rel u v w → w ≤ w' → rel u v w'
  /-- Clopen closure under ternary image product $R[A, B, -]$. -/
  isClopen_relSetMul : ∀ A B : ClopenUpperSet X, IsClopen (relSetMul rel A B)
  /-- Clopen closure under $\{ z \in X \mid R[z, B, -] \subseteq A \}$. -/
  isClopen_relSetRdiv : ∀ A B : ClopenUpperSet X,
    IsClopen {z : X | ∀ b ∈ B, ∀ w : X, rel z b w → w ∈ A}
  /-- Clopen closure under $\{ z \in X \mid R[B, z, -] \subseteq A \}$. -/
  isClopen_relSetLdiv : ∀ B A : ClopenUpperSet X,
    IsClopen {z : X | ∀ b ∈ B, ∀ w : X, rel b z w → w ∈ A}
  /-- Total disconnectedness with respect to `rel`. -/
  not_rel_iff : ∀ x y z : X,
    ¬ rel x y z ↔ ∃ A B : ClopenUpperSet X, x ∈ A ∧ y ∈ B ∧ z ∉ relSetMul rel A B
  /-- Left unit law $R[E, A, -] = A$ for clopen upper sets. -/
  relSetMul_unitSet_left : ∀ A : ClopenUpperSet X, relSetMul rel unitSet A = (A : Set X)
  /-- Right unit law $R[A, E, -] = A$ for clopen upper sets. -/
  relSetMul_unitSet_right : ∀ A : ClopenUpperSet X, relSetMul rel A unitSet = (A : Set X)

namespace BDRLSpace

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]
  [BDRLSpace X]

/-- Product $A \circ B = R[A, B, -]$ in `ClopenUpperSet X`. -/
def mul (A B : ClopenUpperSet X) : ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen (relSetMul rel A B) (isClopen_relSetMul A B)
    (fun _ _ hle ⟨a, ha, b, hb, hrel⟩ ↦ ⟨a, ha, b, hb, rel_mono_right hrel hle⟩)

/-- Left residual $A \setminus B = \{ z \in X \mid R[A, z, -] \subseteq B \}$ in
`ClopenUpperSet X`. -/
def ldiv (A B : ClopenUpperSet X) : ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen {z : X | ∀ a ∈ A, ∀ w : X, rel a z w → w ∈ B}
    (isClopen_relSetLdiv A B)
    (fun _ _ hle hz a ha w hrel ↦ hz a ha w (rel_anti_mid hrel hle))

/-- Right residual $B / A = \{ z \in X \mid R[z, A, -] \subseteq B \}$ in
`ClopenUpperSet X`. -/
def rdiv (B A : ClopenUpperSet X) : ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen {z : X | ∀ a ∈ A, ∀ w : X, rel z a w → w ∈ B}
    (isClopen_relSetRdiv B A)
    (fun _ _ hle hz a ha w hrel ↦ hz a ha w (rel_anti_left hrel hle))

@[simp, grind =] lemma mem_mul_iff {A B : ClopenUpperSet X} {z : X} :
    z ∈ mul A B ↔ ∃ a ∈ A, ∃ b ∈ B, rel a b z := Iff.rfl

@[simp, grind =] lemma mem_ldiv_iff {A B : ClopenUpperSet X} {z : X} :
    z ∈ ldiv A B ↔ ∀ a ∈ A, ∀ w : X, rel a z w → w ∈ B := Iff.rfl

@[simp, grind =] lemma mem_rdiv_iff {B A : ClopenUpperSet X} {z : X} :
    z ∈ rdiv B A ↔ ∀ a ∈ A, ∀ w : X, rel z a w → w ∈ B := Iff.rfl

end BDRLSpace

/-- A **modal `bDRL`-space** (topological Kripke frame) extends a `bDRL`-space with binary
accessibility relations `boxRel` and `diamondRel` closed on clopen upper sets, having closed
point-images, satisfying the $\Box$-multiplication interaction, and compatible with the Priestley
partial order. -/
class ModalBDRLSpace (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] extends BDRLSpace X where
  /-- Binary accessibility relation $R_\Box \subseteq X^2$. -/
  boxRel : X → X → Prop
  /-- Binary accessibility relation $R_\Diamond \subseteq X^2$. -/
  diamondRel : X → X → Prop
  /-- Clopen closure under $[R_\Box] A = \{ x \in X \mid \forall y,\; x R_\Box y \Rightarrow
  y \in A \}$. -/
  isClopen_box : ∀ A : ClopenUpperSet X, IsClopen {x : X | ∀ y : X, boxRel x y → y ∈ A}
  /-- Clopen closure under $\langle R_\Diamond \rangle A = \{ x \in X \mid \exists y,\;
  x R_\Diamond y \land y \in A \}$. -/
  isClopen_diamond : ∀ A : ClopenUpperSet X, IsClopen {x : X | ∃ y : X, diamondRel x y ∧ y ∈ A}
  /-- Closedness of $R_\Box(x)$ for every $x \in X$. -/
  isClosed_boxRel : ∀ x : X, IsClosed {y : X | boxRel x y}
  /-- Closedness of $R_\Diamond(x)$ for every $x \in X$. -/
  isClosed_diamondRel : ∀ x : X, IsClosed {y : X | diamondRel x y}
  /-- Interaction of $R$ and $R_\Box$:
  $R(u, v, w) \land w R_\Box w' \Rightarrow \exists x, y,\; R(x, y, w') \land u R_\Box x \land
  v R_\Box y$. -/
  box_mul_comm : ∀ {u v w w' : X}, BDRLSpace.rel u v w → boxRel w w' →
    ∃ x y : X, BDRLSpace.rel x y w' ∧ boxRel u x ∧ boxRel v y
  /-- Antitonicity of $R_\Box$ in its first argument. -/
  boxRel_anti_left : ∀ {u v w : X}, u ≤ v → boxRel v w → boxRel u w
  /-- Monotonicity of $R_\Box$ in its second argument. -/
  boxRel_mono_right : ∀ {u w w' : X}, boxRel u w → w ≤ w' → boxRel u w'
  /-- Monotonicity of $R_\Diamond$ in its first argument. -/
  diamondRel_mono_left : ∀ {u v w : X}, u ≤ v → diamondRel u w → diamondRel v w
  /-- Antitonicity of $R_\Diamond$ in its second argument. -/
  diamondRel_anti_right : ∀ {u w w' : X}, diamondRel u w → w' ≤ w → diamondRel u w'

namespace ModalBDRLSpace

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]
  [ModalBDRLSpace X]

/-- Modal necessity operator $[R_\Box]$ on `ClopenUpperSet X`. -/
def box (A : ClopenUpperSet X) : ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen {x : X | ∀ y : X, boxRel x y → y ∈ A} (isClopen_box A)
    (fun _ _ hle hx y hbox ↦ hx y (boxRel_anti_left hle hbox))

/-- Modal possibility operator $\langle R_\Diamond \rangle$ on `ClopenUpperSet X`. -/
def diamond (A : ClopenUpperSet X) : ClopenUpperSet X :=
  ClopenUpperSet.ofIsClopen {x : X | ∃ y : X, diamondRel x y ∧ y ∈ A} (isClopen_diamond A)
    (fun _ _ hle ⟨y, hdia, hyA⟩ ↦ ⟨y, diamondRel_mono_left hle hdia, hyA⟩)

@[simp, grind =] lemma mem_box_iff {A : ClopenUpperSet X} {x : X} :
    x ∈ box A ↔ ∀ y : X, boxRel x y → y ∈ A := Iff.rfl

@[simp, grind =] lemma mem_diamond_iff {A : ClopenUpperSet X} {x : X} :
    x ∈ diamond A ↔ ∃ y : X, diamondRel x y ∧ y ∈ A := Iff.rfl

/-- Right-unit characterization of the Priestley partial order in a modal `bDRL`-space,
derived from compactness of `unitSet` and Priestley separation. -/
theorem le_iff_exists_unit_rel_right (v w : X) :
    v ≤ w ↔ ∃ o ∈ (BDRLSpace.unitSet (X := X) : Set X), BDRLSpace.rel v o w := by
  let E : ClopenUpperSet X := BDRLSpace.unitSet
  refine ⟨fun hvw ↦ ?_, fun ⟨o, hoE, hrel⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hsep : ∀ o : (E : Set X), ∃ AB : ClopenUpperSet X × ClopenUpperSet X,
        v ∈ AB.1 ∧ o.1 ∈ AB.2 ∧ w ∉ relSetMul BDRLSpace.rel AB.1 AB.2 := fun o ↦ by
      obtain ⟨A, B, hvA, hoB, hwAB⟩ := (BDRLSpace.not_rel_iff v o.1 w).mp (hno o.1 o.2)
      exact ⟨(A, B), hvA, hoB, hwAB⟩
    choose AB hvA hoB hwAB using hsep
    obtain ⟨s, hs⟩ := E.isClopen.isClosed.isCompact.elim_finite_subcover
      (fun o : (E : Set X) ↦ ((AB o).2 : Set X)) (fun o ↦ (AB o).2.isClopen.isOpen)
      (fun o ho ↦ Set.mem_iUnion.mpr ⟨⟨o, ho⟩, hoB ⟨o, ho⟩⟩)
    let A : ClopenUpperSet X := s.inf fun o ↦ (AB o).1
    let B : ClopenUpperSet X := s.sup fun o ↦ (AB o).2
    have hwA' : w ∈ A := A.upper hvw (ClopenUpperSet.mem_finsetInf_iff.mpr fun o _ ↦ hvA o)
    have hwmul : w ∈ relSetMul BDRLSpace.rel A E := by
      rw [BDRLSpace.relSetMul_unitSet_right]; exact hwA'
    obtain ⟨a, haA, o, hoE, hrel⟩ := hwmul
    obtain ⟨i, his, hoBi⟩ := Set.mem_iUnion₂.mp (hs hoE)
    exact hwAB i ⟨a, ClopenUpperSet.mem_finsetInf_iff.mp haA i his, o, hoBi, hrel⟩
  · by_contra hnot
    obtain ⟨U, hUcl, hUup, hvU, hwU⟩ := exists_isClopen_upper_of_not_le hnot
    let A : ClopenUpperSet X := ClopenUpperSet.ofIsClopen U hUcl hUup
    have hwA : w ∈ (A : Set X) := by
      rw [← BDRLSpace.relSetMul_unitSet_right A]; exact ⟨v, hvU, o, hoE, hrel⟩
    exact hwU hwA

/-- Left-unit characterization of the Priestley partial order in a modal `bDRL`-space,
derived from compactness of `unitSet` and Priestley separation. -/
theorem le_iff_exists_unit_rel_left (v w : X) :
    v ≤ w ↔ ∃ o ∈ (BDRLSpace.unitSet (X := X) : Set X), BDRLSpace.rel o v w := by
  let E : ClopenUpperSet X := BDRLSpace.unitSet
  refine ⟨fun hvw ↦ ?_, fun ⟨o, hoE, hrel⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hsep : ∀ o : (E : Set X), ∃ AB : ClopenUpperSet X × ClopenUpperSet X,
        o.1 ∈ AB.1 ∧ v ∈ AB.2 ∧ w ∉ relSetMul BDRLSpace.rel AB.1 AB.2 := fun o ↦ by
      obtain ⟨A, B, hoA, hvB, hwAB⟩ := (BDRLSpace.not_rel_iff o.1 v w).mp (hno o.1 o.2)
      exact ⟨(A, B), hoA, hvB, hwAB⟩
    choose AB hoA hvB hwAB using hsep
    obtain ⟨s, hs⟩ := E.isClopen.isClosed.isCompact.elim_finite_subcover
      (fun o : (E : Set X) ↦ ((AB o).1 : Set X)) (fun o ↦ (AB o).1.isClopen.isOpen)
      (fun o ho ↦ Set.mem_iUnion.mpr ⟨⟨o, ho⟩, hoA ⟨o, ho⟩⟩)
    let A : ClopenUpperSet X := s.sup fun o ↦ (AB o).1
    let B : ClopenUpperSet X := s.inf fun o ↦ (AB o).2
    have hwB' : w ∈ B := B.upper hvw (ClopenUpperSet.mem_finsetInf_iff.mpr fun o _ ↦ hvB o)
    have hwmul : w ∈ relSetMul BDRLSpace.rel E B := by
      rw [BDRLSpace.relSetMul_unitSet_left]; exact hwB'
    obtain ⟨o, hoE, b, hbB, hrel⟩ := hwmul
    obtain ⟨i, his, hoAi⟩ := Set.mem_iUnion₂.mp (hs hoE)
    exact hwAB i ⟨o, hoAi, b, ClopenUpperSet.mem_finsetInf_iff.mp hbB i his, hrel⟩
  · by_contra hnot
    obtain ⟨U, hUcl, hUup, hvU, hwU⟩ := exists_isClopen_upper_of_not_le hnot
    let A : ClopenUpperSet X := ClopenUpperSet.ofIsClopen U hUcl hUup
    have hwA : w ∈ (A : Set X) := by
      rw [← BDRLSpace.relSetMul_unitSet_left A]; exact ⟨o, hoE, v, hvU, hrel⟩
    exact hwU hwA

variable (X) in
/-- View a modal `bDRL`-space as a `TernaryKripkeFrame`. -/
def toTernaryKripkeFrame : TernaryKripkeFrame X where
  rel := BDRLSpace.rel
  boxRel := boxRel
  diamondRel := diamondRel
  unitSet := (BDRLSpace.unitSet (X := X) : Set X)
  box_mul_comm := box_mul_comm
  rel_assoc := BDRLSpace.rel_assoc
  rel_anti_left := BDRLSpace.rel_anti_left
  rel_anti_mid := BDRLSpace.rel_anti_mid
  rel_mono_right := BDRLSpace.rel_mono_right
  le_iff_exists_unit_rel_right := le_iff_exists_unit_rel_right (X := X)
  le_iff_exists_unit_rel_left := le_iff_exists_unit_rel_left (X := X)
  unitSet_upper := (BDRLSpace.unitSet (X := X)).upper
  boxRel_anti_left := boxRel_anti_left
  boxRel_mono_right := boxRel_mono_right
  diamondRel_mono_left := diamondRel_mono_left
  diamondRel_anti_right := diamondRel_anti_right

end ModalBDRLSpace

/-! ### Dual Algebra $\mathrm{ClUp}(\mathcal{X})$ and Dual Space $\mathrm{PF}(\mathcal{M})$ -/

namespace ClopenUpperSet

variable (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]
  [ModalBDRLSpace X]

/-- The **dual algebra** $\langle \mathrm{ClUp}(\mathcal{X}), \cup, \cap, \emptyset, X, \circ,
\setminus, /, E, [R_\Box], \langle R_\Diamond \rangle \rangle$ of a modal `bDRL`-space
$\mathcal{X}$ as an `RDMA`. -/
scoped instance dualRDMA : RDMA (ClopenUpperSet X) where
  mul := BDRLSpace.mul
  one := BDRLSpace.unitSet
  mul_assoc A B C := by
    ext w
    change (∃ x ∈ BDRLSpace.mul A B, ∃ c ∈ C, BDRLSpace.rel x c w) ↔
      (∃ a ∈ A, ∃ y ∈ BDRLSpace.mul B C, BDRLSpace.rel a y w)
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨a, ha, b, hb, habx⟩, c, hc, hxcw⟩
      obtain ⟨y, hbcy, hayw⟩ := (BDRLSpace.rel_assoc a b c w).mp ⟨x, habx, hxcw⟩
      exact ⟨a, ha, y, ⟨b, hb, c, hc, hbcy⟩, hayw⟩
    · rintro ⟨a, ha, y, ⟨b, hb, c, hc, hbcy⟩, hayw⟩
      obtain ⟨x, habx, hxcw⟩ := (BDRLSpace.rel_assoc a b c w).mpr ⟨y, hbcy, hayw⟩
      exact ⟨x, ⟨a, ha, b, hb, habx⟩, c, hc, hxcw⟩
  one_mul A := SetLike.coe_injective (BDRLSpace.relSetMul_unitSet_left A)
  mul_one A := SetLike.coe_injective (BDRLSpace.relSetMul_unitSet_right A)
  ldiv := BDRLSpace.ldiv
  rdiv := BDRLSpace.rdiv
  mul_le_iff_le_rdiv _ _ _ :=
    ⟨fun h {_} ha _ hb _ hrel ↦ h ⟨_, ha, _, hb, hrel⟩,
     fun h _ ⟨a, ha, b, hb, hrel⟩ ↦ h ha b hb _ hrel⟩
  mul_le_iff_le_ldiv _ _ _ :=
    ⟨fun h {_} hb _ ha _ hrel ↦ h ⟨_, ha, _, hb, hrel⟩,
     fun h _ ⟨a, ha, b, hb, hrel⟩ ↦ h hb a ha _ hrel⟩
  le_sup_inf _ _ _ _ hx :=
    hx.1.elim Or.inl fun hV ↦ hx.2.elim Or.inl fun hW ↦ Or.inr ⟨hV, hW⟩
  box := ModalBDRLSpace.box
  dia := ModalBDRLSpace.diamond
  box_inf A B := by
    ext x
    exact ⟨fun h ↦ ⟨fun y hy ↦ (h y hy).1, fun y hy ↦ (h y hy).2⟩,
      fun ⟨h1, h2⟩ y hy ↦ ⟨h1 y hy, h2 y hy⟩⟩
  box_top := by ext x; simp
  dia_sup A B := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyA | hyB⟩
      · exact Or.inl ⟨y, hy, hyA⟩
      · exact Or.inr ⟨y, hy, hyB⟩
    · rintro (⟨y, hy, hyA⟩ | ⟨y, hy, hyB⟩)
      · exact ⟨y, hy, Or.inl hyA⟩
      · exact ⟨y, hy, Or.inr hyB⟩
  dia_bot := by ext x; simp
  box_mul_le _ _ w hw w' hbox := by
    obtain ⟨u, hu, v, hv, hrel⟩ := hw
    obtain ⟨x, y, hrel', hux, hvy⟩ := ModalBDRLSpace.box_mul_comm hrel hbox
    exact ⟨x, hu x hux, y, hv y hvy, hrel'⟩

/-- **Theorem (Section 5, item 1)**: the dual algebra of a modal `bDRL`-space is an RDMA. -/
theorem dualAlgebra_isRDMA : Nonempty (RDMA (ClopenUpperSet X)) :=
  ⟨@dualRDMA X _ _ _ _ ‹ModalBDRLSpace X›⟩

end ClopenUpperSet

open scoped Papers.arxiv_2003_09975

namespace PrimeSpectrumBDL

section DualRelations

variable {M : Type*} [RDMA M]

/-- Canonical ternary relation $R(P, Q, R) \iff P \cdot Q \subseteq R$ on `PrimeSpectrumBDL M`. -/
def dualRel (P Q R : PrimeSpectrumBDL M) : Prop :=
  setMul (P : Set M) (Q : Set M) ⊆ (R : Set M)

/-- Canonical box accessibility relation $P R_\Box Q \iff \forall a,\; \Box a \in P \Rightarrow
a \in Q$ on `PrimeSpectrumBDL M`. -/
def dualBoxRel (P Q : PrimeSpectrumBDL M) : Prop :=
  ∀ a : M, box a ∈ P → a ∈ Q

/-- Canonical diamond accessibility relation $P R_\Diamond Q \iff \forall b,\; b \in Q \Rightarrow
\Diamond b \in P$ on `PrimeSpectrumBDL M`. -/
def dualDiamondRel (P Q : PrimeSpectrumBDL M) : Prop :=
  ∀ b : M, b ∈ Q → dia b ∈ P

lemma dualRel_iff_forall {P Q R : PrimeSpectrumBDL M} :
    dualRel P Q R ↔ ∀ a ∈ P, ∀ b ∈ Q, a * b ∈ R := by
  refine ⟨fun h a ha b hb ↦ h ⟨a, ha, b, hb, rfl⟩, ?_⟩
  rintro h _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

/-- $\varphi(a \cdot b) = R[\varphi(a), \varphi(b), -]$ on `PrimeSpectrumBDL M`. -/
theorem toClopenUpperSet_mul (a b : M) :
    relSetMul (dualRel (M := M)) (toClopenUpperSet a) (toClopenUpperSet b) =
      (toClopenUpperSet (a * b) : Set (PrimeSpectrumBDL M)) := by
  ext R
  simp only [mem_relSetMul_iff, mem_toClopenUpperSet_iff, SetLike.mem_coe]
  refine ⟨?_, fun habR ↦ ?_⟩
  · rintro ⟨P, haP, Q, hbQ, hrel⟩
    exact hrel ⟨a, haP, b, hbQ, rfl⟩
  · let P₀ : Order.PFilter M := Order.PFilter.principal a
    let Q₀ : Order.PFilter M := Order.PFilter.principal b
    have hsub : setMul (P₀ : Set M) (Q₀ : Set M) ⊆ (R : Set M) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact R.mem_of_le (ResiduatedLattice.mul_mono hx hy) habR
    obtain ⟨P', Q', hP', hQ', haP', hbQ', hP'Q'⟩ :=
      exists_isPrime_filterMul_subset R.isPrime' hsub
    exact ⟨⟨P', hP'⟩, haP' (le_rfl : a ≤ a), ⟨Q', hQ'⟩, hbQ' (le_rfl : b ≤ b), hP'Q'⟩

/-- $\varphi(a \setminus b) = \{ Q \mid R[\varphi(a), Q, -] \subseteq \varphi(b) \}$ on
`PrimeSpectrumBDL M`. -/
theorem toClopenUpperSet_ldiv (a b : M) :
    relSetLdiv (dualRel (M := M)) (toClopenUpperSet a) (toClopenUpperSet b) =
      (toClopenUpperSet (ResiduatedLatticeOps.ldiv a b) : Set (PrimeSpectrumBDL M)) := by
  ext Q
  simp only [mem_relSetLdiv_iff, mem_toClopenUpperSet_iff, SetLike.mem_coe]
  refine ⟨fun h ↦ ?_, fun hldiv P haP S hrel ↦ ?_⟩
  · by_contra hnot
    let F₀ : Order.PFilter M := filterMul (Order.PFilter.principal a) Q.toPFilter
    let I₀ : Order.Ideal M := Order.Ideal.principal b
    have hdisj : Disjoint (F₀ : Set M) (I₀ : Set M) := by
      rw [Set.disjoint_left]
      rintro z ⟨x, hx, y, hyQ, hxyz⟩ hzb
      have hle : a * y ≤ b :=
        (ResiduatedLattice.mul_mono hx le_rfl).trans (hxyz.trans hzb)
      exact hnot (Q.mem_of_le ((ResiduatedLattice.mul_le_iff_le_ldiv a y b).mp hle) hyQ)
    obtain ⟨R₀, hR₀, hF₀R₀, hI₀R₀⟩ :=
      DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    have hsub : setMul (Order.PFilter.principal a : Set M) (Q.toPFilter : Set M) ⊆
        (R₀ : Set M) :=
      (filterMul_subset_pfilter_iff _ _ _).mpr hF₀R₀
    obtain ⟨P', Q', hP', _, haP', hQQ', hP'Q'⟩ :=
      exists_isPrime_filterMul_subset hR₀ hsub
    have hbR₀ : b ∉ R₀ := Set.disjoint_right.mp hI₀R₀ Order.Ideal.mem_principal_self
    have hrel' : dualRel ⟨P', hP'⟩ Q ⟨R₀, hR₀⟩ := by
      rintro _ ⟨x, hxP', y, hyQ, rfl⟩
      exact hP'Q' ⟨x, hxP', y, hQQ' hyQ, rfl⟩
    exact hbR₀ (h ⟨P', hP'⟩ (haP' (le_rfl : a ≤ a)) ⟨R₀, hR₀⟩ hrel')
  · have hmul : a * ResiduatedLatticeOps.ldiv a b ∈ S := hrel ⟨a, haP, _, hldiv, rfl⟩
    exact S.mem_of_le (ResiduatedLattice.mul_ldiv_le a b) hmul

/-- $\varphi(b / a) = \{ Q \mid R[Q, \varphi(a), -] \subseteq \varphi(b) \}$ on
`PrimeSpectrumBDL M`. -/
theorem toClopenUpperSet_rdiv (b a : M) :
    relSetRdiv (dualRel (M := M)) (toClopenUpperSet b) (toClopenUpperSet a) =
      (toClopenUpperSet (ResiduatedLatticeOps.rdiv b a) : Set (PrimeSpectrumBDL M)) := by
  ext Q
  simp only [mem_relSetRdiv_iff, mem_toClopenUpperSet_iff, SetLike.mem_coe]
  refine ⟨fun h ↦ ?_, fun hrdiv P haP S hrel ↦ ?_⟩
  · by_contra hnot
    let F₀ : Order.PFilter M := filterMul Q.toPFilter (Order.PFilter.principal a)
    let I₀ : Order.Ideal M := Order.Ideal.principal b
    have hdisj : Disjoint (F₀ : Set M) (I₀ : Set M) := by
      rw [Set.disjoint_left]
      rintro z ⟨y, hyQ, x, hx, hyxz⟩ hzb
      have hle : y * a ≤ b :=
        (ResiduatedLattice.mul_mono le_rfl hx).trans (hyxz.trans hzb)
      exact hnot (Q.mem_of_le ((ResiduatedLattice.mul_le_iff_le_rdiv y a b).mp hle) hyQ)
    obtain ⟨R₀, hR₀, hF₀R₀, hI₀R₀⟩ :=
      DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    have hsub : setMul (Q.toPFilter : Set M) (Order.PFilter.principal a : Set M) ⊆
        (R₀ : Set M) :=
      (filterMul_subset_pfilter_iff _ _ _).mpr hF₀R₀
    obtain ⟨Q', P', _, hP', hQQ', haP', hQ'P'⟩ :=
      exists_isPrime_filterMul_subset hR₀ hsub
    have hbR₀ : b ∉ R₀ := Set.disjoint_right.mp hI₀R₀ Order.Ideal.mem_principal_self
    have hrel' : dualRel Q ⟨P', hP'⟩ ⟨R₀, hR₀⟩ := by
      rintro _ ⟨y, hyQ, x, hxP', rfl⟩
      exact hQ'P' ⟨y, hQQ' hyQ, x, hxP', rfl⟩
    exact hbR₀ (h ⟨P', hP'⟩ (haP' (le_rfl : a ≤ a)) ⟨R₀, hR₀⟩ hrel')
  · have hmul : ResiduatedLatticeOps.rdiv b a * a ∈ S := hrel ⟨_, hrdiv, a, haP, rfl⟩
    exact S.mem_of_le (ResiduatedLattice.rdiv_mul_le a b) hmul

private def boxPreimageFilter (P : PrimeSpectrumBDL M) : Order.PFilter M :=
  mkPFilter {x : M | box x ∈ P}
    ⟨⊤, by change RDMA.box ⊤ ∈ P; rw [RDMA.box_top]; exact P.top_mem⟩
    (fun x hx y hy ↦ ⟨x ⊓ y, by
      change RDMA.box (x ⊓ y) ∈ P; rw [RDMA.box_inf]; exact P.inf_mem_iff.mpr ⟨hx, hy⟩,
      inf_le_left, inf_le_right⟩)
    (fun _ _ hle hx ↦ P.mem_of_le (RDMA.box_mono hle) hx)

private def diaComplIdeal (P : PrimeSpectrumBDL M) : Order.Ideal M where
  carrier := {b : M | dia b ∉ P}
  lower' := fun {_ _} hle hb hda ↦ hb (P.mem_of_le (RDMA.dia_mono hle) hda)
  nonempty' := ⟨⊥, by change RDMA.dia ⊥ ∉ P; rw [RDMA.dia_bot]; exact P.bot_notMem⟩
  directed' := fun b₁ hb₁ b₂ hb₂ ↦ ⟨b₁ ⊔ b₂, fun hsup ↦ by
    change RDMA.dia (b₁ ⊔ b₂) ∈ P at hsup
    rw [RDMA.dia_sup, P.sup_mem_iff] at hsup
    exact hsup.elim hb₁ hb₂, le_sup_left, le_sup_right⟩

/-- $\varphi(\Box a) = [R_\Box]\varphi(a)$ on `PrimeSpectrumBDL M`. -/
theorem toClopenUpperSet_box (a : M) :
    {P : PrimeSpectrumBDL M | ∀ Q : PrimeSpectrumBDL M, dualBoxRel P Q → Q ∈ toClopenUpperSet a} =
      (toClopenUpperSet (box a) : Set (PrimeSpectrumBDL M)) := by
  ext P
  simp only [Set.mem_ofPred_eq, mem_toClopenUpperSet_iff, SetLike.mem_coe]
  refine ⟨fun h ↦ ?_, fun hbox Q hrel ↦ hrel a hbox⟩
  by_contra hnot
  have hdisj : Disjoint (boxPreimageFilter P : Set M) (Order.Ideal.principal a : Set M) :=
    Set.disjoint_left.mpr fun _ hxF hxI ↦ hnot (P.mem_of_le (RDMA.box_mono hxI) hxF)
  obtain ⟨Q₀, hQ₀, hF₀Q₀, hI₀Q₀⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact Set.disjoint_right.mp hI₀Q₀ Order.Ideal.mem_principal_self (h ⟨Q₀, hQ₀⟩ fun _ hx ↦ hF₀Q₀ hx)

/-- $\varphi(\Diamond a) = \langle R_\Diamond \rangle \varphi(a)$ on `PrimeSpectrumBDL M`. -/
theorem toClopenUpperSet_dia (a : M) :
    {P : PrimeSpectrumBDL M |
      ∃ Q : PrimeSpectrumBDL M, dualDiamondRel P Q ∧ Q ∈ toClopenUpperSet a} =
      (toClopenUpperSet (dia a) : Set (PrimeSpectrumBDL M)) := by
  ext P
  simp only [Set.mem_ofPred_eq, mem_toClopenUpperSet_iff, SetLike.mem_coe]
  refine ⟨fun ⟨Q, hrel, haQ⟩ ↦ hrel a haQ, fun hdia ↦ ?_⟩
  have hdisj : Disjoint (Order.PFilter.principal a : Set M) (diaComplIdeal P : Set M) :=
    Set.disjoint_left.mpr fun _ hbF hbI ↦ hbI (P.mem_of_le (RDMA.dia_mono hbF) hdia)
  obtain ⟨Q₀, hQ₀, hF₀Q₀, hI₀Q₀⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨⟨Q₀, hQ₀⟩, fun _ hbQ ↦ Classical.not_not.mp (Set.disjoint_left.mp hI₀Q₀ hbQ),
    hF₀Q₀ (le_rfl : a ≤ a)⟩

variable (M) in
/-- The **dual space** $\langle \mathrm{PF}(\mathcal{M}), \tau, \subseteq, R, R_\Box, R_\Diamond,
\varphi(\varepsilon) \rangle$ of an RDMA $\mathcal{M}$ as a `ModalBDRLSpace`. -/
noncomputable scoped instance dualModalBDRLSpace : ModalBDRLSpace (PrimeSpectrumBDL M) where
  rel := dualRel
  unitSet := toClopenUpperSet (1 : M)
  rel_assoc P Q R S := by
    refine ⟨?_, ?_⟩
    · rintro ⟨U, hPQU, hURS⟩
      let V₀ : Order.PFilter M := filterMul Q.toPFilter R.toPFilter
      have hPV₀S : setMul (P : Set M) (V₀ : Set M) ⊆ (S : Set M) := by
        rintro _ ⟨a, haP, _, ⟨b, hbQ, c, hcR, hbcz⟩, rfl⟩
        have habcS : (a * b) * c ∈ S := hURS ⟨a * b, hPQU ⟨a, haP, b, hbQ, rfl⟩, c, hcR, rfl⟩
        rw [mul_assoc] at habcS
        exact S.mem_of_le (ResiduatedLattice.mul_mono le_rfl hbcz) habcS
      obtain ⟨P', V', _, hV', _, hV₀V', hP'V'S⟩ := exists_isPrime_filterMul_subset S.isPrime' hPV₀S
      refine ⟨⟨V', hV'⟩, (filterMul_subset_pfilter_iff Q.toPFilter R.toPFilter V').mpr hV₀V', ?_⟩
      rintro _ ⟨a, haP, y, hyV', rfl⟩
      exact hP'V'S ⟨a, ‹(P : Set M) ⊆ P'› haP, y, hyV', rfl⟩
    · rintro ⟨V, hQRV, hPVS⟩
      let U₀ : Order.PFilter M := filterMul P.toPFilter Q.toPFilter
      have hU₀RS : setMul (U₀ : Set M) (R : Set M) ⊆ (S : Set M) := by
        rintro _ ⟨_, ⟨a, haP, b, hbQ, habx⟩, c, hcR, rfl⟩
        have habcS : a * (b * c) ∈ S := hPVS ⟨a, haP, b * c, hQRV ⟨b, hbQ, c, hcR, rfl⟩, rfl⟩
        rw [← mul_assoc] at habcS
        exact S.mem_of_le (ResiduatedLattice.mul_mono habx le_rfl) habcS
      obtain ⟨U', R', hU', _, hU₀U', _, hU'R'S⟩ := exists_isPrime_filterMul_subset S.isPrime' hU₀RS
      refine ⟨⟨U', hU'⟩, (filterMul_subset_pfilter_iff P.toPFilter Q.toPFilter U').mpr hU₀U', ?_⟩
      rintro _ ⟨x, hxU', c, hcR, rfl⟩
      exact hU'R'S ⟨x, hxU', c, ‹(R : Set M) ⊆ R'› hcR, rfl⟩
  rel_anti_left hrel hle := by rintro _ ⟨a, ha, b, hb, rfl⟩; exact hrel ⟨a, hle ha, b, hb, rfl⟩
  rel_anti_mid hrel hle := by rintro _ ⟨a, ha, b, hb, rfl⟩; exact hrel ⟨a, ha, b, hle hb, rfl⟩
  rel_mono_right hrel hle _ hmem := hle (hrel hmem)
  isClopen_relSetMul A B := by
    obtain ⟨a, rfl⟩ := toClopenUpperSet_surjective A
    obtain ⟨b, rfl⟩ := toClopenUpperSet_surjective B
    rw [toClopenUpperSet_mul]; exact isClopen_basicOpen (a * b)
  isClopen_relSetRdiv A B := by
    obtain ⟨a, rfl⟩ := toClopenUpperSet_surjective A
    obtain ⟨b, rfl⟩ := toClopenUpperSet_surjective B
    change IsClopen (relSetRdiv dualRel (toClopenUpperSet a) (toClopenUpperSet b))
    rw [toClopenUpperSet_rdiv a b]; exact isClopen_basicOpen (ResiduatedLatticeOps.rdiv a b)
  isClopen_relSetLdiv B A := by
    obtain ⟨b, rfl⟩ := toClopenUpperSet_surjective B
    obtain ⟨a, rfl⟩ := toClopenUpperSet_surjective A
    change IsClopen (relSetLdiv dualRel (toClopenUpperSet b) (toClopenUpperSet a))
    rw [toClopenUpperSet_ldiv b a]; exact isClopen_basicOpen (ResiduatedLatticeOps.ldiv b a)
  not_rel_iff P Q R := by
    refine ⟨fun hnot ↦ ?_, fun ⟨A, B, hPA, hQB, hRnot⟩ hrel ↦ hRnot ⟨P, hPA, Q, hQB, hrel⟩⟩
    obtain ⟨_, ⟨a, haP, b, hbQ, rfl⟩, habR⟩ := Set.not_subset.mp hnot
    refine ⟨toClopenUpperSet a, toClopenUpperSet b, haP, hbQ, ?_⟩
    rw [toClopenUpperSet_mul]; exact habR
  relSetMul_unitSet_left A := by
    obtain ⟨a, rfl⟩ := toClopenUpperSet_surjective A; rw [toClopenUpperSet_mul, one_mul]
  relSetMul_unitSet_right A := by
    obtain ⟨a, rfl⟩ := toClopenUpperSet_surjective A; rw [toClopenUpperSet_mul, mul_one]
  boxRel := dualBoxRel
  diamondRel := dualDiamondRel
  isClopen_box A := by
    obtain ⟨a, rfl⟩ := toClopenUpperSet_surjective A
    rw [toClopenUpperSet_box]; exact isClopen_basicOpen (box a)
  isClopen_diamond A := by
    obtain ⟨a, rfl⟩ := toClopenUpperSet_surjective A
    rw [toClopenUpperSet_dia]; exact isClopen_basicOpen (dia a)
  isClosed_boxRel P := by
    have heq : {Q : PrimeSpectrumBDL M | dualBoxRel P Q} =
        ⋂ (a : M) (_ : box a ∈ P), basicOpen a := by ext Q; simp [dualBoxRel]
    rw [heq]; exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ (isClopen_basicOpen a).isClosed
  isClosed_diamondRel P := by
    have heq : {Q : PrimeSpectrumBDL M | dualDiamondRel P Q} =
        ⋂ (b : M) (_ : dia b ∉ P), (basicOpen b)ᶜ := by
      ext Q
      simp only [Set.mem_ofPred_eq, dualDiamondRel, Set.mem_iInter, Set.mem_compl_iff,
        mem_basicOpen_iff]
      exact ⟨fun h b hdia hbQ ↦ hdia (h b hbQ), fun h b hbQ ↦
        Classical.not_not.mp (fun hdia ↦ h b hdia hbQ)⟩
    rw [heq]
    exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ (isClopen_basicOpen b).compl.isClosed
  box_mul_comm {P Q R R'} hrel hbox := by
    have hsub : setMul (boxPreimageFilter P : Set M) (boxPreimageFilter Q : Set M) ⊆
        (R' : Set M) := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hbox (a * b) (R.mem_of_le (RDMA.box_mul_le a b) (hrel ⟨box a, ha, box b, hb, rfl⟩))
    obtain ⟨P', Q', hP', hQ', hP₁P', hQ₁Q', hP'Q'R'⟩ :=
      exists_isPrime_filterMul_subset R'.isPrime' hsub
    exact ⟨⟨P', hP'⟩, ⟨Q', hQ'⟩, hP'Q'R', fun a ha ↦ hP₁P' ha, fun b hb ↦ hQ₁Q' hb⟩
  boxRel_anti_left hle hbox a ha := hbox a (hle ha)
  boxRel_mono_right hbox hle a ha := hle (hbox a ha)
  diamondRel_mono_left hle hdia b hb := hle (hdia b hb)
  diamondRel_anti_right hdia hle b hb := hdia b (hle hb)

variable (M) in
/-- **Theorem (Section 5, item 2)**: the dual space of an RDMA is a modal `bDRL`-space. -/
theorem dualSpace_isModalBDRLSpace : Nonempty (ModalBDRLSpace (PrimeSpectrumBDL M)) :=
  ⟨dualModalBDRLSpace M⟩

end DualRelations

end PrimeSpectrumBDL

open scoped Papers.arxiv_2003_09975.ClopenUpperSet Papers.arxiv_2003_09975.PrimeSpectrumBDL

/-! ### Continuous Bounded Morphisms, Spatial Isomorphisms, and Category `TKFCat` -/

/-- A **continuous bounded morphism** between modal `bDRL`-spaces is a continuous bounded
morphism between their underlying ternary Kripke frames. -/
@[ext]
structure ContinuousBoundedMorphism (X Y : Type*)
    [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X] [ModalBDRLSpace X]
    [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y] [ModalBDRLSpace Y]
    extends BoundedMorphism (ModalBDRLSpace.toTernaryKripkeFrame X)
      (ModalBDRLSpace.toTernaryKripkeFrame Y) where
  /-- Continuity of the underlying map. -/
  continuous_toFun : Continuous toFun

namespace ContinuousBoundedMorphism

section Operations

variable {X Y Z : Type*}
  [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X] [ModalBDRLSpace X]
  [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y] [ModalBDRLSpace Y]
  [PartialOrder Z] [TopologicalSpace Z] [CompactSpace Z] [PriestleySpace Z] [ModalBDRLSpace Z]

instance : CoeFun (ContinuousBoundedMorphism X Y) (fun _ ↦ X → Y) where
  coe f := f.toFun

/-- Every continuous bounded morphism is monotone. -/
lemma monotone (f : ContinuousBoundedMorphism X Y) : Monotone f :=
  f.toBoundedMorphism.monotone

/-- View a `ContinuousBoundedMorphism` as a `ContinuousOrderHom`. -/
def toContinuousOrderHom (f : ContinuousBoundedMorphism X Y) : X →Co Y where
  toFun := f.toFun
  monotone' := f.monotone
  continuous_toFun := f.continuous_toFun

/-- Composition of continuous bounded morphisms. -/
def comp (g : ContinuousBoundedMorphism Y Z) (f : ContinuousBoundedMorphism X Y) :
    ContinuousBoundedMorphism X Z where
  toBoundedMorphism := g.toBoundedMorphism.comp f.toBoundedMorphism
  continuous_toFun := g.continuous_toFun.comp f.continuous_toFun

end Operations

/-- Identity continuous bounded morphism on a modal `bDRL`-space. -/
def id (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X]
    [ModalBDRLSpace X] : ContinuousBoundedMorphism X X where
  toBoundedMorphism := BoundedMorphism.id (ModalBDRLSpace.toTernaryKripkeFrame X)
  continuous_toFun := continuous_id

end ContinuousBoundedMorphism

/-- An isomorphism of modal `bDRL`-spaces: a homeomorphism that is simultaneously a ternary
Kripke frame isomorphism. -/
structure ModalBDRLSpaceIso (X Y : Type*)
    [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X] [ModalBDRLSpace X]
    [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y] [ModalBDRLSpace Y]
    extends FrameIso (ModalBDRLSpace.toTernaryKripkeFrame X)
      (ModalBDRLSpace.toTernaryKripkeFrame Y) where
  /-- Continuity of the forward map. -/
  continuous_toFun : Continuous toEquiv
  /-- Continuity of the inverse map. -/
  continuous_invFun : Continuous toEquiv.symm

namespace ModalBDRLSpaceIso

variable {X Y : Type*}
  [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X] [ModalBDRLSpace X]
  [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y] [ModalBDRLSpace Y]

/-- Underlying homeomorphism of a `ModalBDRLSpaceIso`. -/
def toHomeomorph (e : ModalBDRLSpaceIso X Y) : X ≃ₜ Y where
  toEquiv := e.toEquiv
  continuous_toFun := e.continuous_toFun
  continuous_invFun := e.continuous_invFun

/-- Symmetry of `ModalBDRLSpaceIso`. -/
def symm (e : ModalBDRLSpaceIso X Y) : ModalBDRLSpaceIso Y X where
  toFrameIso := e.toFrameIso.symm
  continuous_toFun := e.continuous_invFun
  continuous_invFun := e.continuous_toFun

/-- Forward `ContinuousBoundedMorphism` induced by a `ModalBDRLSpaceIso`. -/
def toContinuousBoundedMorphism (e : ModalBDRLSpaceIso X Y) :
    ContinuousBoundedMorphism X Y where
  toBoundedMorphism := e.toFrameIso.toBoundedMorphism
  continuous_toFun := e.continuous_toFun

end ModalBDRLSpaceIso

universe u

/-- Bundled topological Kripke frame (modal `bDRL`-space) in universe `u`. -/
structure BundledTKF : Type (u + 1) where
  /-- Underlying set of points. -/
  carrier : Type u
  /-- Partial order on `carrier`. -/
  [ord : PartialOrder carrier]
  /-- Topology on `carrier`. -/
  [top : TopologicalSpace carrier]
  /-- Compactness of `carrier`. -/
  [comp : CompactSpace carrier]
  /-- Priestley separation on `carrier`. -/
  [priest : PriestleySpace carrier]
  /-- Modal `bDRL`-space structure on `carrier`. -/
  [modalSpace : ModalBDRLSpace carrier]

instance BundledTKF.instPartialOrder (X : BundledTKF.{u}) : PartialOrder X.carrier := X.ord
instance BundledTKF.instTopologicalSpace (X : BundledTKF.{u}) :
    TopologicalSpace X.carrier := X.top
instance BundledTKF.instCompactSpace (X : BundledTKF.{u}) : CompactSpace X.carrier := X.comp
instance BundledTKF.instPriestleySpace (X : BundledTKF.{u}) :
    PriestleySpace X.carrier := X.priest
instance BundledTKF.instModalBDRLSpace (X : BundledTKF.{u}) :
    ModalBDRLSpace X.carrier := X.modalSpace

/-- Category $\mathrm{TKF}$ of topological Kripke frames (modal `bDRL`-spaces) and continuous
bounded morphisms. -/
abbrev TKFCat : Type (u + 1) := BundledTKF.{u}

instance instCategoryTKFCat : Category TKFCat.{u} where
  Hom X Y := ContinuousBoundedMorphism X.carrier Y.carrier
  id X := ContinuousBoundedMorphism.id X.carrier
  comp f g := ContinuousBoundedMorphism.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-! ### Topological Priestley Duality Theorems (`Rogozin.tex:686-714`) -/

/-- **Theorem (Section 5, item 1)**: every residuated distributive modal algebra $\mathcal{M}$
is isomorphic to $\mathrm{ClUp}(\mathrm{PF}(\mathcal{M}))$. -/
noncomputable def rdma_iso_dualAlgebra_dualSpace (M : Type*) [RDMA M] :
    RDMAIso M (ClopenUpperSet (PrimeSpectrumBDL M)) where
  toEquiv := (PrimeSpectrumBDL.clopenUpperSetOrderIso M).toEquiv
  map_rel_iff' := (PrimeSpectrumBDL.clopenUpperSetOrderIso M).map_rel_iff'
  map_one' := rfl
  map_mul' a b := SetLike.coe_injective (PrimeSpectrumBDL.toClopenUpperSet_mul a b).symm
  map_ldiv' a b := SetLike.coe_injective (PrimeSpectrumBDL.toClopenUpperSet_ldiv a b).symm
  map_rdiv' b a := SetLike.coe_injective (PrimeSpectrumBDL.toClopenUpperSet_rdiv b a).symm
  map_box' a := SetLike.ext fun P ↦
    (Set.ext_iff.mp (PrimeSpectrumBDL.toClopenUpperSet_box a) P).symm
  map_dia' a := SetLike.ext fun P ↦
    (Set.ext_iff.mp (PrimeSpectrumBDL.toClopenUpperSet_dia a) P).symm

/-- **Theorem (Section 5, item 2)**: every modal `bDRL`-space $\mathcal{X}$ is topologically
and relationally isomorphic to $\mathrm{PF}(\mathrm{ClUp}(\mathcal{X}))$. -/
noncomputable def modalBDRLSpace_iso_dualSpace_dualAlgebra (X : Type*)
    [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X] [ModalBDRLSpace X] :
    ModalBDRLSpaceIso X (PrimeSpectrumBDL (ClopenUpperSet X)) where
  toEquiv := (evalPrimeSpectrumOrderIso X).toEquiv
  map_rel_iff' := (evalPrimeSpectrumOrderIso X).map_rel_iff'
  rel_iff x y z := by
    refine ⟨fun hrel ↦ ?_, fun hrel ↦ ?_⟩
    · rintro _ ⟨A, hxA, B, hyB, rfl⟩
      exact ⟨x, hxA, y, hyB, hrel⟩
    · by_contra hnot
      obtain ⟨A, B, hxA, hyB, hzAB⟩ := (BDRLSpace.not_rel_iff x y z).mp hnot
      exact hzAB (hrel ⟨A, hxA, B, hyB, rfl⟩)
  boxRel_iff x y := by
    refine ⟨fun hbox A hA ↦ hA y hbox, fun hall ↦ ?_⟩
    have hall' : ∀ A : ClopenUpperSet X,
        (∀ z : X, ModalBDRLSpace.boxRel x z → z ∈ A) → y ∈ A := hall
    by_contra hnot
    let K : Set X := {z : X | ModalBDRLSpace.boxRel x z}
    have hsep : ∀ z : K, ∃ U : ClopenUpperSet X, z.1 ∈ U ∧ y ∉ U := fun z ↦ by
      have hnotle : ¬ z.1 ≤ y := fun hzy ↦
        hnot (ModalBDRLSpace.boxRel_mono_right z.2 hzy)
      obtain ⟨U, hUcl, hUup, hzU, hyU⟩ := exists_isClopen_upper_of_not_le hnotle
      exact ⟨ClopenUpperSet.ofIsClopen U hUcl hUup, hzU, hyU⟩
    choose U hzU hyU using hsep
    obtain ⟨s, hs⟩ := (ModalBDRLSpace.isClosed_boxRel x).isCompact.elim_finite_subcover
      (fun z : K ↦ (U z : Set X)) (fun z ↦ (U z).isClopen.isOpen)
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
    let A : ClopenUpperSet X := s.sup U
    have hA : ∀ z : X, ModalBDRLSpace.boxRel x z → z ∈ A := fun z hz ↦ by
      obtain ⟨i, his, hzUi⟩ := Set.mem_iUnion₂.mp (hs hz)
      exact ClopenUpperSet.mem_finsetSup_iff.mpr ⟨i, his, hzUi⟩
    obtain ⟨i, _, hyUi⟩ := ClopenUpperSet.mem_finsetSup_iff.mp (hall' A hA)
    exact hyU i hyUi
  diamondRel_iff x y := by
    refine ⟨fun hdia A hyA ↦ ⟨y, hdia, hyA⟩, fun hall ↦ ?_⟩
    have hall' : ∀ A : ClopenUpperSet X,
        y ∈ A → ∃ z : X, ModalBDRLSpace.diamondRel x z ∧ z ∈ A := hall
    by_contra hnot
    let K : Set X := {z : X | ModalBDRLSpace.diamondRel x z}
    have hsep : ∀ z : K, ∃ U : ClopenUpperSet X, y ∈ U ∧ z.1 ∉ U := fun z ↦ by
      have hnotle : ¬ y ≤ z.1 := fun hyz ↦
        hnot (ModalBDRLSpace.diamondRel_anti_right z.2 hyz)
      obtain ⟨U, hUcl, hUup, hyU, hzU⟩ := exists_isClopen_upper_of_not_le hnotle
      exact ⟨ClopenUpperSet.ofIsClopen U hUcl hUup, hyU, hzU⟩
    choose U hyU hzU using hsep
    obtain ⟨s, hs⟩ := (ModalBDRLSpace.isClosed_diamondRel x).isCompact.elim_finite_subcover
      (fun z : K ↦ (U z : Set X)ᶜ) (fun z ↦ (U z).isClopen.compl.isOpen)
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
    let A : ClopenUpperSet X := s.inf U
    have hyA : y ∈ A := ClopenUpperSet.mem_finsetInf_iff.mpr fun i _ ↦ hyU i
    obtain ⟨z, hxz, hzA⟩ := hall' A hyA
    obtain ⟨i, his, hzUi⟩ := Set.mem_iUnion₂.mp (hs hxz)
    exact hzUi (ClopenUpperSet.mem_finsetInf_iff.mp hzA i his)
  unitSet_iff _ := Iff.rfl
  continuous_toFun := (evalPrimeSpectrumHomeomorph X).continuous_toFun
  continuous_invFun := (evalPrimeSpectrumHomeomorph X).continuous_invFun

private def comapPullbackFilter {M₁ M₂ : Type*} [RDMA M₁] [RDMA M₂] (h : RDMAHom M₁ M₂)
    (P' : PrimeSpectrumBDL M₁) : Order.PFilter M₂ :=
  mkPFilter {a : M₂ | ∃ a' : M₁, a' ∈ P' ∧ h a' ≤ a}
    ⟨⊤, ⊤, P'.top_mem, le_top⟩
    (fun x ⟨a₁', ha₁', hle₁⟩ y ⟨a₂', ha₂', hle₂⟩ ↦
      ⟨x ⊓ y, ⟨a₁' ⊓ a₂', P'.inf_mem_iff.mpr ⟨ha₁', ha₂'⟩,
        by rw [h.map_inf]; exact inf_le_inf hle₁ hle₂⟩, inf_le_left, inf_le_right⟩)
    (fun _ _ hle ⟨a', ha', ha'le⟩ ↦ ⟨a', ha', ha'le.trans hle⟩)

private def comapComplementIdeal {M₁ M₂ : Type*} [RDMA M₁] [RDMA M₂] (h : RDMAHom M₁ M₂)
    (R' : PrimeSpectrumBDL M₁) : Order.Ideal M₂ where
  carrier := {c : M₂ | ∃ c' : M₁, c' ∉ R' ∧ c ≤ h c'}
  lower' := fun {_ _} hle ⟨c', hc', hcc'⟩ ↦ ⟨c', hc', hle.trans hcc'⟩
  nonempty' := ⟨⊥, ⊥, R'.bot_notMem, by simp⟩
  directed' := fun x ⟨c₁', hc₁', hcc₁⟩ y ⟨c₂', hc₂', hcc₂⟩ ↦
    ⟨x ⊔ y, ⟨c₁' ⊔ c₂', fun hsup ↦ (R'.sup_mem_iff.mp hsup).elim hc₁' hc₂',
      by rw [h.map_sup]; exact sup_le_sup hcc₁ hcc₂⟩, le_sup_left, le_sup_right⟩

/-- Contravariant prime-filter morphism $\mathrm{PF}(h) : \mathrm{PF}(\mathcal{M}_2) \to
\mathrm{PF}(\mathcal{M}_1)$ induced by an RDMA homomorphism $h : \mathcal{M}_1 \to
\mathcal{M}_2$. -/
noncomputable def primeFilterBoundedMorphismOfRDMAHom {M₁ M₂ : Type*} [RDMA M₁] [RDMA M₂]
    (h : RDMAHom M₁ M₂) :
    ContinuousBoundedMorphism (PrimeSpectrumBDL M₂) (PrimeSpectrumBDL M₁) where
  toFun := PrimeSpectrumBDL.comap h.toBoundedLatticeHom
  continuous_toFun := PrimeSpectrumBDL.continuous_comap h.toBoundedLatticeHom
  preimage_unitSet := by ext P; change h (1 : M₁) ∈ P ↔ (1 : M₂) ∈ P; rw [h.map_one]
  map_rel {P Q R} hrel := by
    rintro _ ⟨a, haP, b, hbQ, rfl⟩
    change h (a * b) ∈ R; rw [h.map_mul]; exact hrel ⟨h a, haP, h b, hbQ, rfl⟩
  lift_rel_first {P Q' R'} hrel := by
    have hrel' : setMul (PrimeSpectrumBDL.comap h.toBoundedLatticeHom P : Set M₁) (Q' : Set M₁) ⊆
        (R' : Set M₁) := hrel
    let Q₀ := comapPullbackFilter h Q'
    let I₀ := comapComplementIdeal h R'
    have hdisj : Disjoint (filterMul P.toPFilter Q₀ : Set M₂) (I₀ : Set M₂) := by
      rw [Set.disjoint_left]
      rintro z ⟨a, haP, b, ⟨b', hb'Q', hbb'⟩, habz⟩ ⟨c', hc'R', hzc'⟩
      have har : a ≤ h (ResiduatedLatticeOps.rdiv c' b') := by
        rw [h.map_rdiv]
        exact (ResiduatedLattice.mul_le_iff_le_rdiv a (h b') (h c')).mp
          ((ResiduatedLattice.mul_mono le_rfl hbb').trans (habz.trans hzc'))
      have hrP :
          ResiduatedLatticeOps.rdiv c' b' ∈ PrimeSpectrumBDL.comap h.toBoundedLatticeHom P :=
        P.mem_of_le har haP
      exact hc'R' (R'.mem_of_le (ResiduatedLattice.rdiv_mul_le b' c')
        (hrel' ⟨_, hrP, b', hb'Q', rfl⟩))
    obtain ⟨R₀, hR₀, hFR₀, hIR₀⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    obtain ⟨P', Q'', _, hQ'', _, hQ₀Q'', hP'Q''R₀⟩ := exists_isPrime_filterMul_subset hR₀
      ((filterMul_subset_pfilter_iff P.toPFilter Q₀ R₀).mpr hFR₀)
    refine ⟨⟨Q'', hQ''⟩, ⟨R₀, hR₀⟩, fun b' hb'Q' ↦ hQ₀Q'' ⟨b', hb'Q', le_rfl⟩,
      fun c' hc' ↦ Classical.not_not.mp fun hc'R' ↦
        Set.disjoint_left.mp hIR₀ hc' ⟨c', hc'R', le_rfl⟩,
      ?_⟩
    rintro _ ⟨a, haP, b, hbQ'', rfl⟩
    exact hP'Q''R₀ ⟨a, ‹(P : Set M₂) ⊆ P'› haP, b, hbQ'', rfl⟩
  lift_rel_second {P' R' Q} hrel := by
    have hrel' :
        setMul (P' : Set M₁) (PrimeSpectrumBDL.comap h.toBoundedLatticeHom Q : Set M₁) ⊆
          (R' : Set M₁) := hrel
    let P₀ := comapPullbackFilter h P'
    let I₀ := comapComplementIdeal h R'
    have hdisj : Disjoint (filterMul P₀ Q.toPFilter : Set M₂) (I₀ : Set M₂) := by
      rw [Set.disjoint_left]
      rintro z ⟨a, ⟨a', ha'P', haa'⟩, b, hbQ, habz⟩ ⟨c', hc'R', hzc'⟩
      have hbl : b ≤ h (ResiduatedLatticeOps.ldiv a' c') := by
        rw [h.map_ldiv]
        exact (ResiduatedLattice.mul_le_iff_le_ldiv (h a') b (h c')).mp
          ((ResiduatedLattice.mul_mono haa' le_rfl).trans (habz.trans hzc'))
      have hlQ :
          ResiduatedLatticeOps.ldiv a' c' ∈ PrimeSpectrumBDL.comap h.toBoundedLatticeHom Q :=
        Q.mem_of_le hbl hbQ
      exact hc'R' (R'.mem_of_le (ResiduatedLattice.mul_ldiv_le a' c')
        (hrel' ⟨a', ha'P', _, hlQ, rfl⟩))
    obtain ⟨R₀, hR₀, hFR₀, hIR₀⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    obtain ⟨P'', Q', hP'', _, hP₀P'', _, hP''Q'R₀⟩ := exists_isPrime_filterMul_subset hR₀
      ((filterMul_subset_pfilter_iff P₀ Q.toPFilter R₀).mpr hFR₀)
    refine ⟨⟨P'', hP''⟩, ⟨R₀, hR₀⟩, fun a' ha'P' ↦ hP₀P'' ⟨a', ha'P', le_rfl⟩,
      fun c' hc' ↦ Classical.not_not.mp fun hc'R' ↦
        Set.disjoint_left.mp hIR₀ hc' ⟨c', hc'R', le_rfl⟩,
      ?_⟩
    rintro _ ⟨a, haP'', b, hbQ, rfl⟩
    exact hP''Q'R₀ ⟨a, haP'', b, ‹(Q : Set M₂) ⊆ Q'› hbQ, rfl⟩
  lift_rel_third {P' Q' R} hrel := by
    have hrel' : setMul (P' : Set M₁) (Q' : Set M₁) ⊆
        (PrimeSpectrumBDL.comap h.toBoundedLatticeHom R : Set M₁) := hrel
    let P₀ := comapPullbackFilter h P'
    let Q₀ := comapPullbackFilter h Q'
    have hsub : setMul (P₀ : Set M₂) (Q₀ : Set M₂) ⊆ (R : Set M₂) := by
      rintro _ ⟨a, ⟨a', ha', haa'⟩, b, ⟨b', hb', hbb'⟩, rfl⟩
      have habR : h (a' * b') ∈ R := hrel' ⟨a', ha', b', hb', rfl⟩
      rw [h.map_mul] at habR
      exact R.mem_of_le (ResiduatedLattice.mul_mono haa' hbb') habR
    obtain ⟨P, Q, hP, hQ, hP₀P, hQ₀Q, hPQR⟩ := exists_isPrime_filterMul_subset R.isPrime' hsub
    exact ⟨⟨P, hP⟩, ⟨Q, hQ⟩, fun a' ha' ↦ hP₀P ⟨a', ha', le_rfl⟩,
      fun b' hb' ↦ hQ₀Q ⟨b', hb', le_rfl⟩, hPQR⟩
  map_boxRel {P Q} hbox a haP := by
    change h (box a) ∈ P at haP; rw [h.map_box] at haP; exact hbox (h a) haP
  lift_boxRel {P Q'} hbox := by
    have hbox' : ∀ a : M₁, box a ∈ PrimeSpectrumBDL.comap h.toBoundedLatticeHom P → a ∈ Q' :=
      hbox
    have hdisj : Disjoint (PrimeSpectrumBDL.boxPreimageFilter P : Set M₂)
        (comapComplementIdeal h Q' : Set M₂) := by
      rw [Set.disjoint_left]
      rintro a haF ⟨a', ha'Q', haa'⟩
      have hboxa' : h (box a') ∈ P := by
        rw [h.map_box]; exact P.mem_of_le (RDMA.box_mono haa') haF
      exact ha'Q' (hbox' a' hboxa')
    obtain ⟨Q₀, hQ₀, hF₀Q₀, hI₀Q₀⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    refine ⟨⟨Q₀, hQ₀⟩, fun a ha ↦ hF₀Q₀ ha, fun a' ha' ↦ ?_⟩
    by_contra ha'Q'
    exact Set.disjoint_left.mp hI₀Q₀ ha' ⟨a', ha'Q', le_rfl⟩
  map_diamondRel {P Q} hdia b hbQ := by
    change h (dia b) ∈ P; rw [h.map_dia]; exact hdia (h b) hbQ
  lift_diamondRel {P Q'} hdia := by
    have hdia' :
        ∀ b : M₁, b ∈ Q' → dia b ∈ PrimeSpectrumBDL.comap h.toBoundedLatticeHom P := hdia
    have hdisj : Disjoint (comapPullbackFilter h Q' : Set M₂)
        (PrimeSpectrumBDL.diaComplIdeal P : Set M₂) := by
      rw [Set.disjoint_left]
      rintro b ⟨b', hb'Q', hbb'⟩ hbI
      have hdiab' : h (dia b') ∈ P := hdia' b' hb'Q'
      rw [h.map_dia] at hdiab'
      exact hbI (P.mem_of_le (RDMA.dia_mono hbb') hdiab')
    obtain ⟨Q₀, hQ₀, hF₀Q₀, hI₀Q₀⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    exact ⟨⟨Q₀, hQ₀⟩, fun b hbQ₀ ↦ Classical.not_not.mp (Set.disjoint_left.mp hI₀Q₀ hbQ₀),
      fun b' hb'Q' ↦ hF₀Q₀ ⟨b', hb'Q', le_rfl⟩⟩

/-- Contravariant RDMA homomorphism $\mathrm{ClUp}(f) : \mathrm{ClUp}(\mathcal{Y}) \to
\mathrm{ClUp}(\mathcal{X})$ induced by a continuous bounded morphism $f : \mathcal{X} \to
\mathcal{Y}$. -/
def clopenUpperSetRDMAHom {X Y : Type*}
    [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [PriestleySpace X] [ModalBDRLSpace X]
    [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [PriestleySpace Y] [ModalBDRLSpace Y]
    (f : ContinuousBoundedMorphism X Y) : RDMAHom (ClopenUpperSet Y) (ClopenUpperSet X) where
  toFun := ClopenUpperSet.comap f.toContinuousOrderHom
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_one' := by ext x; exact Set.ext_iff.mp f.preimage_unitSet x
  map_mul' A B := by
    ext w
    refine ⟨?_, fun ⟨u, hu, v, hv, hrel⟩ ↦ ⟨f u, hu, f v, hv, f.map_rel hrel⟩⟩
    rintro ⟨u', hu', v', hv', hrel⟩
    obtain ⟨u, v, huu', hvv', hrel₁⟩ := f.lift_rel_third hrel
    exact ⟨u, A.upper huu' hu', v, B.upper hvv' hv', hrel₁⟩
  map_ldiv' A B := by
    ext w
    refine ⟨fun h u hu v hrel ↦ h (f u) hu (f v) (f.map_rel hrel), fun h u' hu' v' hrel ↦ ?_⟩
    obtain ⟨u, v, huu', hvv', hrel₁⟩ := f.lift_rel_second hrel
    exact B.upper hvv' (h u (A.upper huu' hu') v hrel₁)
  map_rdiv' B A := by
    ext w
    refine ⟨fun h u hu v hrel ↦ h (f u) hu (f v) (f.map_rel hrel), fun h u' hu' v' hrel ↦ ?_⟩
    obtain ⟨u, v, huu', hvv', hrel₁⟩ := f.lift_rel_first hrel
    exact B.upper hvv' (h u (A.upper huu' hu') v hrel₁)
  map_box' A := by
    ext x
    refine ⟨fun h y hbox ↦ h (f y) (f.map_boxRel hbox), fun h y' hbox ↦ ?_⟩
    obtain ⟨y, hybox, hle⟩ := f.lift_boxRel hbox
    exact A.upper hle (h y hybox)
  map_dia' A := by
    ext x
    refine ⟨?_, fun ⟨y, hydia, hyA⟩ ↦ ⟨f y, f.map_diamondRel hydia, hyA⟩⟩
    rintro ⟨y', hdia, hy'A⟩
    obtain ⟨y, hydia, hle⟩ := f.lift_diamondRel hdia
    exact ⟨y, hydia, A.upper hle hy'A⟩

/-- Contravariant prime-filter functor $\mathrm{PF} : \mathrm{RDMA}^{\mathrm{op}} \to
\mathrm{TKF}$. -/
noncomputable def primeFilterRDMAFunctor : RDMACat.{u}ᵒᵖ ⥤ TKFCat.{u} where
  obj M :=
    let _ := M.unop.instRDMA
    { carrier := PrimeSpectrumBDL M.unop.carrier
      modalSpace := PrimeSpectrumBDL.dualModalBDRLSpace M.unop.carrier }
  map {M₁ M₂} f :=
    let _ := M₁.unop.instRDMA
    let _ := M₂.unop.instRDMA
    primeFilterBoundedMorphismOfRDMAHom f.unop
  map_id M := by
    let _ := M.unop.instRDMA
    exact ContinuousBoundedMorphism.ext (funext fun _ ↦ PrimeSpectrumBDL.ext fun _ ↦ Iff.rfl)
  map_comp {M₁ M₂ M₃} _ _ := by
    let _ := M₁.unop.instRDMA; let _ := M₂.unop.instRDMA; let _ := M₃.unop.instRDMA
    exact ContinuousBoundedMorphism.ext (funext fun _ ↦ PrimeSpectrumBDL.ext fun _ ↦ Iff.rfl)

/-- Contravariant clopen-upper-set functor $\mathrm{ClUp} : \mathrm{TKF} \to
\mathrm{RDMA}^{\mathrm{op}}$. -/
def clopenUpperSetRDMAFunctor : TKFCat.{u} ⥤ RDMACat.{u}ᵒᵖ where
  obj X :=
    Opposite.op ({ carrier := ClopenUpperSet X.carrier
                   instRDMA := ClopenUpperSet.dualRDMA X.carrier } : BundledRDMA.{u})
  map f := Quiver.Hom.op (clopenUpperSetRDMAHom f)
  map_id _ := Quiver.Hom.unop_inj (RDMAHom.ext (funext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl))
  map_comp _ _ := Quiver.Hom.unop_inj (RDMAHom.ext (funext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl))

/-- Objectwise unit isomorphism $\mathcal{M} \cong \mathrm{ClUp}(\mathrm{PF}(\mathcal{M}))$ in
$\mathrm{RDMA}^{\mathrm{op}}$. -/
noncomputable def rdmaUnitIsoObj (M : RDMACat.{u}ᵒᵖ) :
    M ≅ (primeFilterRDMAFunctor.{u} ⋙ clopenUpperSetRDMAFunctor.{u}).obj M := by
  let _ := M.unop.instRDMA
  let e := rdma_iso_dualAlgebra_dualSpace M.unop.carrier
  exact
    { hom := Quiver.Hom.op e.symm.toRDMAHom
      inv := Quiver.Hom.op e.toRDMAHom
      hom_inv_id := Quiver.Hom.unop_inj (RDMAHom.ext (funext fun a ↦ e.left_inv a))
      inv_hom_id := Quiver.Hom.unop_inj (RDMAHom.ext (funext fun U ↦ e.right_inv U)) }

/-- Objectwise counit isomorphism $\mathrm{PF}(\mathrm{ClUp}(\mathcal{X})) \cong \mathcal{X}$ in
$\mathrm{TKF}$. -/
noncomputable def tkfCounitIsoObj (X : TKFCat.{u}) :
    (clopenUpperSetRDMAFunctor.{u} ⋙ primeFilterRDMAFunctor.{u}).obj X ≅ X := by
  let e := modalBDRLSpace_iso_dualSpace_dualAlgebra X.carrier
  exact
    { hom := e.symm.toContinuousBoundedMorphism
      inv := e.toContinuousBoundedMorphism
      hom_inv_id := ContinuousBoundedMorphism.ext (funext fun P ↦ e.right_inv P)
      inv_hom_id := ContinuousBoundedMorphism.ext (funext fun x ↦ e.left_inv x) }

/-- Natural unit isomorphism $\mathrm{Id}_{\mathrm{RDMA}^{\mathrm{op}}} \cong
\mathrm{ClUp} \circ \mathrm{PF}$. -/
noncomputable def rdmaUnitIso :
    𝟭 RDMACat.{u}ᵒᵖ ≅ primeFilterRDMAFunctor.{u} ⋙ clopenUpperSetRDMAFunctor.{u} :=
  NatIso.ofComponents rdmaUnitIsoObj fun {M₁ M₂} f ↦ by
    apply Quiver.Hom.unop_inj
    let A₁ : BundledRDMA := M₁.unop
    let A₂ : BundledRDMA := M₂.unop
    let _ := A₁.instRDMA
    let _ := A₂.instRDMA
    let e₁ := rdma_iso_dualAlgebra_dualSpace A₁.carrier
    let e₂ := rdma_iso_dualAlgebra_dualSpace A₂.carrier
    have hri₁ : ∀ z, e₁.toFun (e₁.symm.toFun z) = z := e₁.right_inv
    let hL : RDMAHom (ClopenUpperSet (PrimeSpectrumBDL A₂.carrier)) A₁.carrier :=
      ((𝟭 RDMACatᵒᵖ).map f ≫ (rdmaUnitIsoObj M₂).hom).unop
    let hR : RDMAHom (ClopenUpperSet (PrimeSpectrumBDL A₂.carrier)) A₁.carrier :=
      ((rdmaUnitIsoObj M₁).hom ≫
        (primeFilterRDMAFunctor ⋙ clopenUpperSetRDMAFunctor).map f).unop
    change hL = hR
    refine RDMAHom.ext (funext fun U ↦ ?_)
    apply e₁.toRelIso.injective
    have h1 : hL.toFun U = f.unop.toFun (e₂.symm.toFun U) := rfl
    have h2 : hR.toFun U =
      e₁.symm.toFun (clopenUpperSetRDMAHom (primeFilterBoundedMorphismOfRDMAHom f.unop) U) := rfl
    rw [h1, h2]
    change e₁.toFun (f.unop.toFun (e₂.symm.toFun U)) =
      e₁.toFun (e₁.symm.toFun
        (clopenUpperSetRDMAHom (primeFilterBoundedMorphismOfRDMAHom f.unop) U))
    rw [hri₁]
    ext P
    exact SetLike.ext_iff.mp (e₂.right_inv U)
      (PrimeSpectrumBDL.comap f.unop.toBoundedLatticeHom P)

/-- Natural counit isomorphism $\mathrm{PF} \circ \mathrm{ClUp} \cong
\mathrm{Id}_{\mathrm{TKF}}$. -/
noncomputable def tkfCounitIso :
    clopenUpperSetRDMAFunctor.{u} ⋙ primeFilterRDMAFunctor.{u} ≅ 𝟭 TKFCat.{u} :=
  NatIso.ofComponents tkfCounitIsoObj fun {X Y} f ↦ by
    let e₁ := modalBDRLSpace_iso_dualSpace_dualAlgebra X.carrier
    let e₂ := modalBDRLSpace_iso_dualSpace_dualAlgebra Y.carrier
    have hri₂ : ∀ z, e₂.toFun (e₂.symm.toFun z) = z := e₂.right_inv
    refine ContinuousBoundedMorphism.ext
      (funext fun (P : PrimeSpectrumBDL (ClopenUpperSet X.carrier)) ↦ ?_)
    apply e₂.toRelIso.injective
    have h1 : (((clopenUpperSetRDMAFunctor ⋙ primeFilterRDMAFunctor).map f ≫
        (tkfCounitIsoObj Y).hom).toFun P) =
      e₂.symm.toFun (primeFilterBoundedMorphismOfRDMAHom (clopenUpperSetRDMAHom f) P) := rfl
    have h2 : (((tkfCounitIsoObj X).hom ≫ (𝟭 TKFCat).map f).toFun P) =
      f.toFun (e₁.symm.toFun P) := rfl
    rw [h1, h2]
    change e₂.toFun (e₂.symm.toFun
        (primeFilterBoundedMorphismOfRDMAHom (clopenUpperSetRDMAHom f) P)) =
      e₂.toFun (f.toFun (e₁.symm.toFun P))
    rw [hri₂]
    ext U
    exact (SetLike.ext_iff.mp (e₁.right_inv P) (clopenUpperSetRDMAHom f U)).symm

/-- **Theorem (Section 5, item 3)**: contravariant functors $\mathrm{PF} :
\mathrm{RDMA}^{\mathrm{op}} \rightleftarrows \mathrm{TKF} : \mathrm{ClUp}$ establish a dual
equivalence between the category of RDMAs and the category of topological Kripke frames. -/
noncomputable def dualEquiv_RDMACat_TKFCat : RDMACat.{u}ᵒᵖ ≌ TKFCat.{u} where
  functor := primeFilterRDMAFunctor.{u}
  inverse := clopenUpperSetRDMAFunctor.{u}
  unitIso := rdmaUnitIso.{u}
  counitIso := tkfCounitIso.{u}
  functor_unitIso_comp M := by
    let _ := M.unop.instRDMA
    let ep := modalBDRLSpace_iso_dualSpace_dualAlgebra (PrimeSpectrumBDL M.unop.carrier)
    let uM : RDMAHom (ClopenUpperSet (PrimeSpectrumBDL M.unop.carrier)) M.unop.carrier :=
      (rdmaUnitIsoObj M).hom.unop
    have hrip : ∀ z, ep.toFun (ep.symm.toFun z) = z := ep.right_inv
    refine ContinuousBoundedMorphism.ext
      (funext fun (P : PrimeSpectrumBDL M.unop.carrier) ↦ ?_)
    apply ep.toRelIso.injective
    change ep.toFun (ep.symm.toFun ((primeFilterBoundedMorphismOfRDMAHom uM).toFun P)) =
      ep.toFun P
    rw [hrip]
    ext U
    exact SetLike.ext_iff.mp
      ((rdma_iso_dualAlgebra_dualSpace M.unop.carrier).right_inv U) P

end Papers.arxiv_2003_09975
