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

public import Papers.arxiv_2003_09975.PerfectResiduated

/-!
# Discrete Duality, Canonicity, and Kripke Completeness

Formalizes Section 4 (`Rogozin.tex:446-533`) of Daniel Rogozin,
*"The Distributive Full Lambek Calculus with Modal Operators"*:
- `IsPerfectRDMA` and `PerfectRDMACat`: perfect residuated distributive modal algebras and
  complete homomorphisms (`Rogozin.tex:450-459`);
- **Lemma `\label{pRDMA}`** (`Rogozin.tex:463-486`): canonical extension $\mathcal{M}^\sigma$
  of an RDMA is a perfect RDMA;
- `ComplexUpSet.complexRDMA`, `dualModalFrame`, **Proposition `\label{complex}`**
  (`Rogozin.tex:495-497`), and **Theorem `\label{discrete}`** (`Rogozin.tex:501-512`): discrete
  duality $\mathcal{F} \cong (\mathcal{F}^+)_+$, $\mathcal{M} \cong (\mathcal{M}_+)^+$, and
  categorical dual equivalence $\mathrm{pDRMA}^{\mathrm{op}} \simeq \mathrm{KF}$;
- **Theorem `\label{complete}`** (`Rogozin.tex:516-528`) and **Corollary `\label{completeK}`**
  (`Rogozin.tex:531-533`): Kripke completeness of canonical substructural distributive modal
  logics and of the minimal logic $\mathbf{L}_{\mathbf{K}}$.
-/

@[expose] public section

namespace Papers.arxiv_2003_09975

open OrderDual CategoryTheory

/-! ### Perfect Residuated Distributive Modal Algebras (`Rogozin.tex:450-459`) -/

/-- A **perfect residuated distributive modal algebra** (`Rogozin.tex:450-457`): a perfect
distributive residuated lattice equipped with completely multiplicative $\Box$ and completely
additive $\Diamond$ satisfying $\Box a \cdot \Box b \le \Box(a \cdot b)$. -/
class IsPerfectRDMA (M : Type*) extends IsPerfectDistribResiduatedLattice M where
  /-- Necessity operator $\Box$. -/
  box : M → M
  /-- Possibility operator $\Diamond$. -/
  dia : M → M
  /-- Complete multiplicativity of $\Box$: $\Box \bigwedge S = \bigwedge \Box[S]$. -/
  box_sInf : ∀ S : Set M, box (sInf S) = sInf (box '' S)
  /-- Complete additivity of $\Diamond$: $\Diamond \bigvee S = \bigvee \Diamond[S]$. -/
  dia_sSup : ∀ S : Set M, dia (sSup S) = sSup (dia '' S)
  /-- Interaction of $\Box$ with monoid product: $\Box a \cdot \Box b \le \Box(a * b)$. -/
  box_mul_le : ∀ a b : M, box a * box b ≤ box (a * b)

namespace IsPerfectRDMA

/-- View a perfect RDMA as an `RDMA`. -/
@[instance_reducible]
def toRDMA (M : Type*) [IsPerfectRDMA M] : RDMA M where
  toDistribResiduatedLattice := IsPerfectDistribResiduatedLattice.toDistribResiduatedLattice M
  box := IsPerfectRDMA.box
  dia := IsPerfectRDMA.dia
  box_top := by
    have h := IsPerfectRDMA.box_sInf (∅ : Set M)
    simpa using h
  box_inf a b := by
    have h := IsPerfectRDMA.box_sInf ({a, b} : Set M)
    simpa [Set.image_pair] using h
  dia_bot := by
    have h := IsPerfectRDMA.dia_sSup (∅ : Set M)
    simpa using h
  dia_sup a b := by
    have h := IsPerfectRDMA.dia_sSup ({a, b} : Set M)
    simpa [Set.image_pair] using h
  box_mul_le := IsPerfectRDMA.box_mul_le

section Properties

variable {M : Type*} [IsPerfectRDMA M]

lemma box_mono {a b : M} (hab : a ≤ b) : IsPerfectRDMA.box a ≤ IsPerfectRDMA.box b := by
  have h : a ⊓ b = a := inf_of_le_left hab
  have hinf := IsPerfectRDMA.box_sInf ({a, b} : Set M)
  simp only [sInf_pair, Set.image_pair, h] at hinf
  rw [hinf]
  exact inf_le_right

lemma dia_mono {a b : M} (hab : a ≤ b) : IsPerfectRDMA.dia a ≤ IsPerfectRDMA.dia b := by
  have h : a ⊔ b = b := sup_of_le_right hab
  have hsup := IsPerfectRDMA.dia_sSup ({a, b} : Set M)
  simp only [sSup_pair, Set.image_pair, h] at hsup
  rw [hsup]
  exact le_sup_left

end Properties

end IsPerfectRDMA

/-- Homomorphism of perfect RDMAs (`Rogozin.tex:459`): a complete lattice homomorphism preserving
multiplicative unit, product, both residuals, $\Box$, and $\Diamond$. -/
@[ext]
structure PerfectRDMAHom (M₁ M₂ : Type*) [IsPerfectRDMA M₁] [IsPerfectRDMA M₂] where
  /-- Underlying function. -/
  toFun : M₁ → M₂
  /-- Preservation of arbitrary suprema. -/
  map_sSup' : ∀ S : Set M₁, toFun (sSup S) = sSup (toFun '' S)
  /-- Preservation of arbitrary infima. -/
  map_sInf' : ∀ S : Set M₁, toFun (sInf S) = sInf (toFun '' S)
  /-- Preservation of multiplicative unit. -/
  map_one' : toFun 1 = 1
  /-- Preservation of multiplication. -/
  map_mul' : ∀ a b : M₁, toFun (a * b) = toFun a * toFun b
  /-- Preservation of left residual. -/
  map_ldiv' : ∀ a b : M₁,
    toFun (IsPerfectDistribResiduatedLattice.ldiv a b) =
      IsPerfectDistribResiduatedLattice.ldiv (toFun a) (toFun b)
  /-- Preservation of right residual. -/
  map_rdiv' : ∀ a b : M₁,
    toFun (IsPerfectDistribResiduatedLattice.rdiv a b) =
      IsPerfectDistribResiduatedLattice.rdiv (toFun a) (toFun b)
  /-- Preservation of $\Box$. -/
  map_box' : ∀ a : M₁, toFun (IsPerfectRDMA.box a) = IsPerfectRDMA.box (toFun a)
  /-- Preservation of $\Diamond$. -/
  map_dia' : ∀ a : M₁, toFun (IsPerfectRDMA.dia a) = IsPerfectRDMA.dia (toFun a)

namespace PerfectRDMAHom

variable {M₁ M₂ M₃ : Type*} [IsPerfectRDMA M₁] [IsPerfectRDMA M₂] [IsPerfectRDMA M₃]

instance : CoeFun (PerfectRDMAHom M₁ M₂) (fun _ ↦ M₁ → M₂) where
  coe f := f.toFun

@[simp] lemma map_sSup (f : PerfectRDMAHom M₁ M₂) (S : Set M₁) :
    f (sSup S) = sSup (f '' S) := f.map_sSup' S
@[simp] lemma map_sInf (f : PerfectRDMAHom M₁ M₂) (S : Set M₁) :
    f (sInf S) = sInf (f '' S) := f.map_sInf' S
@[simp] lemma map_one (f : PerfectRDMAHom M₁ M₂) : f 1 = 1 := f.map_one'
@[simp] lemma map_mul (f : PerfectRDMAHom M₁ M₂) (a b : M₁) : f (a * b) = f a * f b :=
  f.map_mul' a b
@[simp] lemma map_ldiv (f : PerfectRDMAHom M₁ M₂) (a b : M₁) :
    f (IsPerfectDistribResiduatedLattice.ldiv a b) =
      IsPerfectDistribResiduatedLattice.ldiv (f a) (f b) := f.map_ldiv' a b
@[simp] lemma map_rdiv (f : PerfectRDMAHom M₁ M₂) (a b : M₁) :
    f (IsPerfectDistribResiduatedLattice.rdiv a b) =
      IsPerfectDistribResiduatedLattice.rdiv (f a) (f b) := f.map_rdiv' a b
@[simp] lemma map_box (f : PerfectRDMAHom M₁ M₂) (a : M₁) :
    f (IsPerfectRDMA.box a) = IsPerfectRDMA.box (f a) := f.map_box' a
@[simp] lemma map_dia (f : PerfectRDMAHom M₁ M₂) (a : M₁) :
    f (IsPerfectRDMA.dia a) = IsPerfectRDMA.dia (f a) := f.map_dia' a

lemma monotone (f : PerfectRDMAHom M₁ M₂) : Monotone f := by
  intro a b hab
  have h : sInf ({a, b} : Set M₁) = a := by simp [hab]
  rw [← h, map_sInf]
  exact sInf_le ⟨b, by simp, rfl⟩

/-- View a `PerfectRDMAHom` as an `RDMAHom`. -/
def toRDMAHom (f : PerfectRDMAHom M₁ M₂) :
    let _ := IsPerfectRDMA.toRDMA M₁
    let _ := IsPerfectRDMA.toRDMA M₂
    RDMAHom M₁ M₂ :=
  let _ := IsPerfectRDMA.toRDMA M₁
  let _ := IsPerfectRDMA.toRDMA M₂
  { toFun := f.toFun
    map_sup' := fun a b ↦ by
      have h := f.map_sSup ({a, b} : Set M₁)
      simpa [Set.image_pair] using h
    map_inf' := fun a b ↦ by
      have h := f.map_sInf ({a, b} : Set M₁)
      simpa [Set.image_pair] using h
    map_top' := by
      have h := f.map_sInf (∅ : Set M₁)
      simpa using h
    map_bot' := by
      have h := f.map_sSup (∅ : Set M₁)
      simpa using h
    map_one' := f.map_one'
    map_mul' := f.map_mul'
    map_ldiv' := f.map_ldiv'
    map_rdiv' := f.map_rdiv'
    map_box' := f.map_box'
    map_dia' := f.map_dia' }

/-- Identity homomorphism of perfect RDMAs. -/
def id (M : Type*) [IsPerfectRDMA M] : PerfectRDMAHom M M where
  toFun x := x
  map_sSup' S := by simp
  map_sInf' S := by simp
  map_one' := rfl
  map_mul' _ _ := rfl
  map_ldiv' _ _ := rfl
  map_rdiv' _ _ := rfl
  map_box' _ := rfl
  map_dia' _ := rfl

/-- Composition of homomorphisms of perfect RDMAs. -/
def comp (g : PerfectRDMAHom M₂ M₃) (f : PerfectRDMAHom M₁ M₂) : PerfectRDMAHom M₁ M₃ where
  toFun x := g (f x)
  map_sSup' S := by
    rw [map_sSup, map_sSup, ← Set.image_comp]
    rfl
  map_sInf' S := by
    rw [map_sInf, map_sInf, ← Set.image_comp]
    rfl
  map_one' := by simp
  map_mul' a b := by simp
  map_ldiv' a b := by simp
  map_rdiv' a b := by simp
  map_box' a := by simp
  map_dia' a := by simp

@[simp] lemma comp_apply (g : PerfectRDMAHom M₂ M₃) (f : PerfectRDMAHom M₁ M₂) (x : M₁) :
    comp g f x = g (f x) := rfl

end PerfectRDMAHom

/-- Isomorphism of perfect RDMAs. -/
structure PerfectRDMAIso (M₁ M₂ : Type*) [IsPerfectRDMA M₁] [IsPerfectRDMA M₂]
    extends M₁ ≃o M₂ where
  /-- Preservation of multiplicative unit. -/
  map_one' : toEquiv 1 = 1
  /-- Preservation of multiplication. -/
  map_mul' : ∀ a b : M₁, toEquiv (a * b) = toEquiv a * toEquiv b
  /-- Preservation of left residual. -/
  map_ldiv' : ∀ a b : M₁,
    toEquiv (IsPerfectDistribResiduatedLattice.ldiv a b) =
      IsPerfectDistribResiduatedLattice.ldiv (toEquiv a) (toEquiv b)
  /-- Preservation of right residual. -/
  map_rdiv' : ∀ a b : M₁,
    toEquiv (IsPerfectDistribResiduatedLattice.rdiv a b) =
      IsPerfectDistribResiduatedLattice.rdiv (toEquiv a) (toEquiv b)
  /-- Preservation of $\Box$. -/
  map_box' : ∀ a : M₁, toEquiv (IsPerfectRDMA.box a) = IsPerfectRDMA.box (toEquiv a)
  /-- Preservation of $\Diamond$. -/
  map_dia' : ∀ a : M₁, toEquiv (IsPerfectRDMA.dia a) = IsPerfectRDMA.dia (toEquiv a)

namespace PerfectRDMAIso

/-- Convert a `PerfectRDMAIso` into a `PerfectRDMAHom`. -/
def toPerfectRDMAHom {M₁ M₂ : Type*} [IsPerfectRDMA M₁] [IsPerfectRDMA M₂]
    (e : PerfectRDMAIso M₁ M₂) : PerfectRDMAHom M₁ M₂ :=
  let oi : M₁ ≃o M₂ := { toEquiv := e.toEquiv, map_rel_iff' := e.map_rel_iff' }
  { toFun := e.toEquiv
    map_sSup' := fun S ↦ by rw [sSup_image]; exact oi.map_sSup S
    map_sInf' := fun S ↦ by rw [sInf_image]; exact oi.map_sInf S
    map_one' := e.map_one'
    map_mul' := e.map_mul'
    map_ldiv' := e.map_ldiv'
    map_rdiv' := e.map_rdiv'
    map_box' := e.map_box'
    map_dia' := e.map_dia' }

@[simp] lemma toPerfectRDMAHom_apply {M₁ M₂ : Type*} [IsPerfectRDMA M₁] [IsPerfectRDMA M₂]
    (e : PerfectRDMAIso M₁ M₂) (x : M₁) : e.toPerfectRDMAHom x = e.toEquiv x := rfl

/-- Convert a `PerfectRDMAIso` into an `RDMAIso`. -/
def toRDMAIso {M₁ M₂ : Type*} [IsPerfectRDMA M₁] [IsPerfectRDMA M₂]
    (e : PerfectRDMAIso M₁ M₂) :
    let _ := IsPerfectRDMA.toRDMA M₁
    let _ := IsPerfectRDMA.toRDMA M₂
    RDMAIso M₁ M₂ :=
  let _ := IsPerfectRDMA.toRDMA M₁
  let _ := IsPerfectRDMA.toRDMA M₂
  { toEquiv := e.toEquiv
    map_rel_iff' := e.map_rel_iff'
    map_one' := e.map_one'
    map_mul' := e.map_mul'
    map_ldiv' := e.map_ldiv'
    map_rdiv' := e.map_rdiv'
    map_box' := e.map_box'
    map_dia' := e.map_dia' }

end PerfectRDMAIso

/-- Bundled perfect RDMA in universe `u`. -/
structure BundledPerfectRDMA.{u} where
  /-- Carrier type. -/
  carrier : Type u
  /-- Perfect RDMA structure on `carrier`. -/
  [inst : IsPerfectRDMA carrier]

instance BundledPerfectRDMA.instIsPerfectRDMA.{u} (M : BundledPerfectRDMA.{u}) :
    IsPerfectRDMA M.carrier := M.inst

/-- Category $\mathrm{pDRMA}$ of perfect RDMAs and complete RDMA homomorphisms. -/
def PerfectRDMACat.{u} : Type (u + 1) := BundledPerfectRDMA.{u}

instance instCategoryPerfectRDMACat.{u} : Category PerfectRDMACat.{u} where
  Hom M N :=
    let _ := M.inst
    let _ := N.inst
    PerfectRDMAHom M.carrier N.carrier
  id M :=
    let _ := M.inst
    PerfectRDMAHom.id M.carrier
  comp {M N K} f g :=
    let _ := M.inst
    let _ := N.inst
    let _ := K.inst
    PerfectRDMAHom.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-! ### Canonical Extension of an RDMA (`Lemma \label{pRDMA}`, `Rogozin.tex:463-486`) -/

namespace CanonicalExt

section Modal

variable {M : Type*} [RDMA M]

/-- Canonical extension $\Box^\pi = \Box^\sigma$ on `CanonicalExt M`. -/
noncomputable def box (u : CanonicalExt M) : CanonicalExt M :=
  upperExtension (CanonicalExt.embed M) (CanonicalExt.embed M) RDMAOps.box u

/-- Canonical extension $\Diamond^\sigma = \Diamond^\pi$ on `CanonicalExt M`. -/
noncomputable def dia (u : CanonicalExt M) : CanonicalExt M :=
  lowerExtension (CanonicalExt.embed M) (CanonicalExt.embed M) RDMAOps.dia u

theorem box_eq_lowerExtension :
    (CanonicalExt.box : CanonicalExt M → CanonicalExt M) =
      lowerExtension (CanonicalExt.embed M) (CanonicalExt.embed M) RDMAOps.box :=
  (lowerExtension_eq_upperExtension_of_box
    (CanonicalExt.isCanonicalExtension (L := M))
    (CanonicalExt.isCanonicalExtension (L := M))
    RDMA.box_top RDMA.box_inf).symm

theorem dia_eq_upperExtension :
    (CanonicalExt.dia : CanonicalExt M → CanonicalExt M) =
      upperExtension (CanonicalExt.embed M) (CanonicalExt.embed M) RDMAOps.dia :=
  lowerExtension_eq_upperExtension_of_diamond
    (CanonicalExt.isCanonicalExtension (L := M))
    (CanonicalExt.isCanonicalExtension (L := M))
    RDMA.dia_bot RDMA.dia_sup

@[simp] theorem embed_box (a : M) :
    CanonicalExt.box (CanonicalExt.embed M a) = CanonicalExt.embed M (RDMAOps.box a) :=
  upperExtension_apply_embed (CanonicalExt.isCanonicalExtension (L := M))
    (CanonicalExt.embed M) RDMAOps.box a

@[simp] theorem embed_dia (a : M) :
    CanonicalExt.dia (CanonicalExt.embed M a) = CanonicalExt.embed M (RDMAOps.dia a) :=
  lowerExtension_apply_embed (CanonicalExt.isCanonicalExtension (L := M))
    (CanonicalExt.embed M) RDMAOps.dia a

theorem box_mono {u v : CanonicalExt M} (huv : u ≤ v) :
    CanonicalExt.box u ≤ CanonicalExt.box v := by
  let he := CanonicalExt.isCanonicalExtension (L := M)
  simp only [CanonicalExt.box,
    upperExtension_eq_of_monotone he (CanonicalExt.embed M) (f := RDMAOps.box)
      (fun _ _ h ↦ RDMA.box_mono h)]
  refine le_sInf ?_
  rintro _ ⟨y, hy, hvy, rfl⟩
  exact sInf_le ⟨y, hy, huv.trans hvy, rfl⟩

theorem dia_mono {u v : CanonicalExt M} (huv : u ≤ v) :
    CanonicalExt.dia u ≤ CanonicalExt.dia v := by
  let he := CanonicalExt.isCanonicalExtension (L := M)
  simp only [CanonicalExt.dia,
    lowerExtension_eq_of_monotone he (CanonicalExt.embed M) (f := RDMAOps.dia)
      (fun _ _ h ↦ RDMA.dia_mono h)]
  refine sSup_le ?_
  rintro _ ⟨x, hx, hxu, rfl⟩
  exact le_sSup ⟨x, hx, hxu.trans huv, rfl⟩

theorem box_on_filter {x : CanonicalExt M} (hx : x ∈ filterElements (CanonicalExt.embed M)) :
    CanonicalExt.box x =
      sInf {w : CanonicalExt M | ∃ a : M,
        x ≤ CanonicalExt.embed M a ∧ w = CanonicalExt.embed M (RDMAOps.box a)} :=
  (lowerExtension_eq_upperExtension_on_filter
    (CanonicalExt.isCanonicalExtension (L := M))
    (CanonicalExt.embed M) (fun _ _ h ↦ RDMA.box_mono h) hx).2

theorem dia_on_filter {x : CanonicalExt M} (hx : x ∈ filterElements (CanonicalExt.embed M)) :
    CanonicalExt.dia x =
      sInf {w : CanonicalExt M | ∃ a : M,
        x ≤ CanonicalExt.embed M a ∧ w = CanonicalExt.embed M (RDMAOps.dia a)} :=
  (lowerExtension_eq_upperExtension_on_filter
    (CanonicalExt.isCanonicalExtension (L := M))
    (CanonicalExt.embed M) (fun _ _ h ↦ RDMA.dia_mono h) hx).1

theorem dia_on_ideal {y : CanonicalExt M} (hy : y ∈ idealElements (CanonicalExt.embed M)) :
    CanonicalExt.dia y =
      sSup {w : CanonicalExt M | ∃ a : M,
        CanonicalExt.embed M a ≤ y ∧ w = CanonicalExt.embed M (RDMAOps.dia a)} :=
  (lowerExtension_eq_upperExtension_on_ideal
    (CanonicalExt.isCanonicalExtension (L := M))
    (CanonicalExt.embed M) (fun _ _ h ↦ RDMA.dia_mono h) hy).1

theorem box_eq_sSup_filter (u : CanonicalExt M) :
    CanonicalExt.box u =
      sSup {z : CanonicalExt M | ∃ x ∈ filterElements (CanonicalExt.embed M),
        x ≤ u ∧ z = CanonicalExt.box x} := by
  rw [CanonicalExt.box_eq_lowerExtension]
  exact lowerExtension_eq_sSup_filter
    (CanonicalExt.isCanonicalExtension (L := M)) (CanonicalExt.embed M)
    (fun _ _ h ↦ RDMA.box_mono h) u

theorem dia_eq_sSup_filter (u : CanonicalExt M) :
    CanonicalExt.dia u =
      sSup {z : CanonicalExt M | ∃ x ∈ filterElements (CanonicalExt.embed M),
        x ≤ u ∧ z = CanonicalExt.dia x} :=
  lowerExtension_eq_sSup_filter
    (CanonicalExt.isCanonicalExtension (L := M)) (CanonicalExt.embed M)
    (fun _ _ h ↦ RDMA.dia_mono h) u

private structure InfTopHom (M : Type*) [SemilatticeInf M] [OrderTop M] where
  toFun : M → M
  map_inf' : ∀ a b : M, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_top' : toFun ⊤ = ⊤

private instance (M : Type*) [SemilatticeInf M] [OrderTop M] :
    CoeFun (InfTopHom M) (fun _ ↦ M → M) where
  coe := InfTopHom.toFun

private lemma InfTopHom.map_finset_inf {M : Type*} [SemilatticeInf M] [OrderTop M]
    (f : InfTopHom M) (S : Finset M) : f (S.inf id) = S.inf f := by
  classical
  induction S using Finset.induction with
  | empty => exact f.map_top'
  | @insert a s ha ih =>
    rw [Finset.inf_insert, Finset.inf_insert, f.map_inf', ih, id_eq]

private def boxHom (M : Type*) [RDMA M] : InfTopHom M where
  toFun := RDMAOps.box
  map_inf' := RDMA.box_inf
  map_top' := RDMA.box_top

lemma finset_inf_embed_eq (S' : Finset M) :
    sInf (CanonicalExt.embed M '' (S' : Set M)) = CanonicalExt.embed M (S'.inf id) := by
  classical
  induction S' using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, sInf_insert, Finset.inf_insert,
      map_inf, ih, id_eq]

lemma finset_sup_embed_eq (T' : Finset M) :
    sSup (CanonicalExt.embed M '' (T' : Set M)) = CanonicalExt.embed M (T'.sup id) := by
  classical
  induction T' using Finset.induction with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, sSup_insert, Finset.sup_insert,
      map_sup, ih, id_eq]

/-- General product formula on filter elements for finite-meet-preserving operators: if `f` and
`g` preserve finite meets and `F, G` agree with `sInf {e (f a) | x ≤ e a}` on filter elements,
then `F x * G y = sInf {e (f a * g b) | x ≤ e a, y ≤ e b}`. -/
private theorem filter_infHom_mul_eq_sInf (f g : InfTopHom M)
    {F G : CanonicalExt M → CanonicalExt M}
    (hF : ∀ x ∈ filterElements (CanonicalExt.embed M),
      F x = sInf {w : CanonicalExt M | ∃ a : M,
        x ≤ CanonicalExt.embed M a ∧ w = CanonicalExt.embed M (f a)})
    (hG : ∀ y ∈ filterElements (CanonicalExt.embed M),
      G y = sInf {w : CanonicalExt M | ∃ b : M,
        y ≤ CanonicalExt.embed M b ∧ w = CanonicalExt.embed M (g b)})
    {x y : CanonicalExt M}
    (hx : x ∈ filterElements (CanonicalExt.embed M))
    (hy : y ∈ filterElements (CanonicalExt.embed M)) :
    F x * G y = sInf {w : CanonicalExt M | ∃ a b : M,
      x ≤ CanonicalExt.embed M a ∧ y ≤ CanonicalExt.embed M b ∧
        w = CanonicalExt.embed M (f a * g b)} := by
  classical
  have hFx_im : F x = sInf (CanonicalExt.embed M ''
      {c : M | ∃ a : M, x ≤ CanonicalExt.embed M a ∧ c = f a}) := by
    rw [hF x hx]
    ext z
    simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun h _ ⟨c, ⟨a, hxa, hca⟩, hcz⟩ ↦ h _ ⟨a, hxa, hca ▸ hcz.symm⟩,
      fun h _ ⟨a, hxa, hfaz⟩ ↦
        h _ ⟨f.toFun a, ⟨a, hxa, (rfl : f.toFun a = f.toFun a)⟩, hfaz.symm⟩⟩
  have hGy_im : G y = sInf (CanonicalExt.embed M ''
      {c : M | ∃ b : M, y ≤ CanonicalExt.embed M b ∧ c = g b}) := by
    rw [hG y hy]
    ext z
    simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun h _ ⟨c, ⟨b, hyb, hcb⟩, hcz⟩ ↦ h _ ⟨b, hyb, hcb ▸ hcz.symm⟩,
      fun h _ ⟨b, hyb, hgbz⟩ ↦
        h _ ⟨g.toFun b, ⟨b, hyb, (rfl : g.toFun b = g.toFun b)⟩, hgbz.symm⟩⟩
  have hFx_f : F x ∈ filterElements (CanonicalExt.embed M) := ⟨_, hFx_im⟩
  have hGy_f : G y ∈ filterElements (CanonicalExt.embed M) := ⟨_, hGy_im⟩
  rw [filter_mul_eq_sInf hFx_f hGy_f]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨a, b, hxa, hyb, rfl⟩
    refine sInf_le ⟨f a, g b, ?_, ?_, rfl⟩
    · rw [hF x hx]; exact sInf_le ⟨a, hxa, rfl⟩
    · rw [hG y hy]; exact sInf_le ⟨b, hyb, rfl⟩
  · rintro _ ⟨a', b', hxa', hyb', rfl⟩
    let he := CanonicalExt.isCanonicalExtension (L := M)
    have hcomp_x : sInf (CanonicalExt.embed M ''
        {c : M | ∃ a : M, x ≤ CanonicalExt.embed M a ∧ c = f a}) ≤
        sSup (CanonicalExt.embed M '' {a'}) := by
      rw [Set.image_singleton, sSup_singleton, ← hFx_im]
      exact hxa'
    obtain ⟨S', W₁, hS'sub, hW₁sub, hle_a'_raw⟩ :=
      he.compact {c : M | ∃ a : M, x ≤ CanonicalExt.embed M a ∧ c = f a} {a'} hcomp_x
    have hle_a' : S'.inf id ≤ a' := hle_a'_raw.trans (Finset.sup_le fun b hb ↦ by
      have : b ∈ ({a'} : Set M) := hW₁sub hb
      exact le_of_eq (by simpa using this))
    choose! fa hfa hfc using fun c : {c : M // c ∈ S'} ↦ hS'sub c.2
    let Ax : Finset M := S'.attach.image fa
    have hxa0 : x ≤ CanonicalExt.embed M (Ax.inf id) := by
      rw [← finset_inf_embed_eq]
      refine le_sInf ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
      exact hfa c
    have hfa0 : f (Ax.inf id) ≤ a' := by
      rw [f.map_finset_inf]
      refine le_trans (Finset.le_inf fun c hcS' ↦ ?_) hle_a'
      have hc_eq : c = f.toFun (fa ⟨c, hcS'⟩) := hfc ⟨c, hcS'⟩
      rw [id_eq, hc_eq]
      exact Finset.inf_le (Finset.mem_image.mpr ⟨⟨c, hcS'⟩, Finset.mem_attach _ _, rfl⟩)
    have hcomp_y : sInf (CanonicalExt.embed M ''
        {c : M | ∃ b : M, y ≤ CanonicalExt.embed M b ∧ c = g b}) ≤
        sSup (CanonicalExt.embed M '' {b'}) := by
      rw [Set.image_singleton, sSup_singleton, ← hGy_im]
      exact hyb'
    obtain ⟨T', W₂, hT'sub, hW₂sub, hle_b'_raw⟩ :=
      he.compact {c : M | ∃ b : M, y ≤ CanonicalExt.embed M b ∧ c = g b} {b'} hcomp_y
    have hle_b' : T'.inf id ≤ b' := hle_b'_raw.trans (Finset.sup_le fun b hb ↦ by
      have : b ∈ ({b'} : Set M) := hW₂sub hb
      exact le_of_eq (by simpa using this))
    choose! fb hfb hgc using fun c : {c : M // c ∈ T'} ↦ hT'sub c.2
    let By : Finset M := T'.attach.image fb
    have hyb0 : y ≤ CanonicalExt.embed M (By.inf id) := by
      rw [← finset_inf_embed_eq]
      refine le_sInf ?_
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
      exact hfb c
    have hgb0 : g (By.inf id) ≤ b' := by
      rw [g.map_finset_inf]
      refine le_trans (Finset.le_inf fun c hcT' ↦ ?_) hle_b'
      have hc_eq : c = g.toFun (fb ⟨c, hcT'⟩) := hgc ⟨c, hcT'⟩
      rw [id_eq, hc_eq]
      exact Finset.inf_le (Finset.mem_image.mpr ⟨⟨c, hcT'⟩, Finset.mem_attach _ _, rfl⟩)
    refine le_trans (sInf_le ⟨Ax.inf id, By.inf id, hxa0, hyb0, rfl⟩) ?_
    exact OrderHomClass.mono (CanonicalExt.embed M) (ResiduatedLattice.mul_mono hfa0 hgb0)

/-- Complete multiplicativity of $\Box^\sigma$ on `CanonicalExt M`. -/
theorem box_sInf (S : Set (CanonicalExt M)) :
    CanonicalExt.box (sInf S) = sInf (CanonicalExt.box '' S) := by
  classical
  let he := CanonicalExt.isCanonicalExtension (L := M)
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨u, huS, rfl⟩
    exact box_mono (sInf_le huS)
  · intro P hP
    have hP' : P ∈ sInf (CanonicalExt.box '' S) := hP
    rw [CanonicalExt.mem_sInf_iff] at hP'
    let FP : Set M := {a : M | RDMAOps.box a ∈ P}
    let xP : CanonicalExt M := sInf (CanonicalExt.embed M '' FP)
    have hxP_f : xP ∈ filterElements (CanonicalExt.embed M) := ⟨FP, rfl⟩
    have hPxP : P ∈ CanonicalExt.box xP := by
      rw [box_on_filter hxP_f, CanonicalExt.mem_sInf_iff]
      rintro _ ⟨a, hxa, rfl⟩
      have hcomp : sInf (CanonicalExt.embed M '' FP) ≤ sSup (CanonicalExt.embed M '' {a}) := by
        rw [Set.image_singleton, sSup_singleton]
        exact hxa
      obtain ⟨S', W', hS'FP, hW'a, hle_raw⟩ := he.compact FP {a} hcomp
      have hle_a : S'.inf id ≤ a := hle_raw.trans (Finset.sup_le fun b hb ↦ by
        have : b ∈ ({a} : Set M) := hW'a hb
        exact le_of_eq (by simpa using this))
      have hbox_inf : RDMAOps.box (S'.inf id) ∈ P := by
        clear hle_raw hle_a
        induction S' using Finset.induction with
        | empty =>
          change RDMA.box ⊤ ∈ P
          rw [RDMA.box_top]; exact P.top_mem
        | @insert c s hc ih =>
          rw [Finset.inf_insert, id_eq]
          change RDMA.box (c ⊓ s.inf id) ∈ P
          rw [RDMA.box_inf, P.inf_mem_iff]
          exact ⟨hS'FP (Finset.mem_insert_self c s),
            ih fun z hz ↦ hS'FP (Finset.mem_insert_of_mem hz)⟩
      exact P.mem_of_le (RDMA.box_mono hle_a) hbox_inf
    have hxP_le_sInf : xP ≤ sInf S := by
      refine le_sInf fun u huS ↦ ?_
      have hPu : P ∈ CanonicalExt.box u := hP' (CanonicalExt.box u) ⟨u, huS, rfl⟩
      rw [box_eq_sSup_filter u, CanonicalExt.mem_sSup_iff] at hPu
      obtain ⟨_, ⟨x, hx, hxu, rfl⟩, hPx⟩ := hPu
      rw [box_on_filter hx, CanonicalExt.mem_sInf_iff] at hPx
      have hx' : ∃ T : Set M, x = sInf (CanonicalExt.embed M '' T) := hx
      obtain ⟨T, hT⟩ := hx'
      rw [hT] at hxu
      refine le_trans (le_sInf ?_) hxu
      rintro _ ⟨t, htT, rfl⟩
      have hxt : x ≤ CanonicalExt.embed M t := by
        rw [hT]
        exact sInf_le ⟨t, htT, rfl⟩
      have htFP : t ∈ FP := hPx _ ⟨t, hxt, rfl⟩
      exact sInf_le ⟨t, htFP, rfl⟩
    exact box_mono hxP_le_sInf hPxP

/-- Complete additivity of $\Diamond^\sigma$ on `CanonicalExt M`. -/
theorem dia_sSup (S : Set (CanonicalExt M)) :
    CanonicalExt.dia (sSup S) = sSup (CanonicalExt.dia '' S) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [dia_eq_sSup_filter (sSup S)]
    refine sSup_le fun (_ : CanonicalExt M) hmem ↦ ?_
    obtain ⟨x, hx, hxS, rfl⟩ := hmem
    intro P hP
    have hP' : P ∈ CanonicalExt.dia x := hP
    rw [dia_on_filter hx, CanonicalExt.mem_sInf_iff] at hP'
    let F₀ : Order.PFilter M :=
      { dual :=
          { carrier := {a : Mᵒᵈ | x ≤ CanonicalExt.embed M (ofDual a)}
            lower' := fun {_ _} hab ha ↦
              ha.trans (OrderHomClass.mono (CanonicalExt.embed M) hab)
            nonempty' := ⟨toDual ⊤, by simp⟩
            directed' := fun a ha b hb ↦
              ⟨toDual (ofDual a ⊓ ofDual b), by
                change x ≤ CanonicalExt.embed M (ofDual a ⊓ ofDual b)
                rw [map_inf]; exact le_inf ha hb,
                inf_le_left, inf_le_right⟩ } }
    let I₀ : Order.Ideal M :=
      { carrier := {b : M | RDMAOps.dia b ∉ P}
        lower' := fun {_ _} hab hb hda ↦ hb (P.mem_of_le (RDMA.dia_mono hab) hda)
        nonempty' := ⟨⊥, by
          change RDMA.dia ⊥ ∉ P
          rw [RDMA.dia_bot]; exact P.bot_notMem⟩
        directed' := fun b₁ hb₁ b₂ hb₂ ↦
          ⟨b₁ ⊔ b₂, fun hsup ↦ by
            have hsup' : RDMA.dia (b₁ ⊔ b₂) ∈ P := hsup
            rw [RDMA.dia_sup, P.sup_mem_iff] at hsup'
            exact hsup'.elim hb₁ hb₂, le_sup_left, le_sup_right⟩ }
    have hFI : Disjoint (F₀ : Set M) (I₀ : Set M) :=
      Set.disjoint_left.mpr fun a haF haI ↦ haI (hP' _ ⟨a, haF, rfl⟩)
    obtain ⟨Q₀, hQ₀, hFQ₀, hIQ₀⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hFI
    let Q : PrimeSpectrumBDL M := ⟨Q₀, hQ₀⟩
    have hQx : Q ∈ x := by
      have hx' : ∃ T : Set M, x = sInf (CanonicalExt.embed M '' T) := hx
      obtain ⟨T, hT⟩ := hx'
      rw [hT, CanonicalExt.mem_sInf_iff]
      rintro U hU
      obtain ⟨t, htT, rfl⟩ := hU
      exact hFQ₀ (show x ≤ CanonicalExt.embed M t by
        rw [hT]; exact sInf_le (Set.mem_image_of_mem _ htT))
    obtain ⟨u, huS, hQu⟩ := CanonicalExt.mem_sSup_iff.mp (hxS hQx)
    have hPQ : P ∈ CanonicalExt.dia (CanonicalExt.principalUpper Q) := by
      have hpr_f : CanonicalExt.principalUpper Q ∈ filterElements (CanonicalExt.embed M) :=
        ⟨(Q : Set M), CanonicalExt.principalUpper_eq_sInf_embed Q⟩
      rw [dia_on_filter hpr_f, CanonicalExt.mem_sInf_iff]
      rintro _ ⟨a, hQa, rfl⟩
      have haQ : a ∈ Q₀ := hQa (le_rfl : Q ≤ Q)
      exact Classical.not_not.mp (Set.disjoint_left.mp hIQ₀ haQ)
    have hpr_le : CanonicalExt.principalUpper Q ≤ u :=
      fun R hQR ↦ u.isUpperSet hQR hQu
    exact CanonicalExt.mem_sSup_iff.mpr
      ⟨CanonicalExt.dia u, ⟨u, huS, rfl⟩, dia_mono hpr_le hPQ⟩
  · rintro _ ⟨u, huS, rfl⟩
    exact dia_mono (le_sSup huS)

/-- Filter-element product formula for $\Box^\sigma$ (`Rogozin.tex:468`). -/
theorem box_mul_box_on_filter {x y : CanonicalExt M}
    (hx : x ∈ filterElements (CanonicalExt.embed M))
    (hy : y ∈ filterElements (CanonicalExt.embed M)) :
    CanonicalExt.box x * CanonicalExt.box y =
      sInf {w : CanonicalExt M | ∃ a b : M,
        x ≤ CanonicalExt.embed M a ∧ y ≤ CanonicalExt.embed M b ∧
          w = CanonicalExt.embed M (RDMAOps.box a * RDMAOps.box b)} :=
  filter_infHom_mul_eq_sInf (boxHom M) (boxHom M)
    (fun _ h ↦ box_on_filter h) (fun _ h ↦ box_on_filter h) hx hy

/-- **Lemma `\label{pRDMA}`** (`Rogozin.tex:463-486`): the canonical extension $\mathcal{M}^\sigma$
of an RDMA is a perfect RDMA. -/
theorem box_mul_le (u v : CanonicalExt M) :
    CanonicalExt.box u * CanonicalExt.box v ≤ CanonicalExt.box (u * v) := by
  have hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      ∀ y ∈ filterElements (CanonicalExt.embed M),
        CanonicalExt.box x * CanonicalExt.box y ≤ CanonicalExt.box (x * y) := by
    intro x hx y hy
    rw [box_mul_box_on_filter hx hy, filter_mul_eq_sInf hx hy, box_sInf]
    refine le_sInf ?_
    rintro _ ⟨_, ⟨a, b, hxa, hyb, rfl⟩, rfl⟩
    rw [embed_box]
    refine le_trans (sInf_le ⟨a, b, hxa, hyb, rfl⟩) ?_
    exact OrderHomClass.mono (CanonicalExt.embed M) (RDMA.box_mul_le a b)
  rw [box_eq_sSup_filter u, box_eq_sSup_filter v, IsPerfectDistribResiduatedLattice.sSup_mul]
  refine sSup_le ?_
  rintro _ ⟨_, ⟨x, hx, hxu, rfl⟩, rfl⟩
  dsimp only
  rw [IsPerfectDistribResiduatedLattice.mul_sSup]
  refine sSup_le ?_
  rintro _ ⟨_, ⟨y, hy, hyv, rfl⟩, rfl⟩
  dsimp only
  exact (hfilter x hx y hy).trans (box_mono (IsPerfectDistribResiduatedLattice.mul_mono hxu hyv))

/-- Canonical extension $\mathcal{M}^\sigma$ as an `IsPerfectRDMA` instance. -/
noncomputable instance instIsPerfectRDMA : IsPerfectRDMA (CanonicalExt M) where
  box := CanonicalExt.box
  dia := CanonicalExt.dia
  box_sInf := CanonicalExt.box_sInf
  dia_sSup := CanonicalExt.dia_sSup
  box_mul_le := CanonicalExt.box_mul_le

/-- Canonical embedding `CanonicalExt.embed M` as an `RDMAHom M (CanonicalExt M)`. -/
noncomputable def embedRDMAHom (M : Type*) [RDMA M] :
    let _ := IsPerfectRDMA.toRDMA (CanonicalExt M)
    RDMAHom M (CanonicalExt M) :=
  let _ := IsPerfectRDMA.toRDMA (CanonicalExt M)
  { toBoundedLatticeHom := CanonicalExt.embed M
    map_one' := rfl
    map_mul' := CanonicalExt.embed_mul
    map_ldiv' := CanonicalExt.embed_ldiv
    map_rdiv' := CanonicalExt.embed_rdiv
    map_box' := fun a ↦ (CanonicalExt.embed_box a).symm
    map_dia' := fun a ↦ (CanonicalExt.embed_dia a).symm }

end Modal

end CanonicalExt

/-! ### Canonicity Definition (`Rogozin.tex:488-490`) -/

/-- A substructural normal modal logic $\Lambda$ is **canonical** (`Rogozin.tex:488-490`) if
the variety $\mathcal{V}_\Lambda$ is closed under canonical extensions. -/
def IsCanonicalLogic.{w, v} {P : Type v} (Λ : Set (Sequent P)) : Prop :=
  ∀ (M : Type w) [RDMA M], RDMA.ValidLogic M Λ →
    let _ := IsPerfectRDMA.toRDMA (CanonicalExt M)
    RDMA.ValidLogic (CanonicalExt M) Λ

/-! ### Complex Algebras $\mathcal{F}^+$ and Dual Frames $\mathcal{M}_+$ (`Rogozin.tex:492-497`) -/

namespace ComplexUpSet

section ModalComplex

variable {W : Type*} [PartialOrder W] (F : TernaryKripkeFrame W)

/-- Complex box $[R_\Box] A = \{ u \in W \mid \forall w \in W,\; u R_\Box w \Rightarrow w \in A \}$
(`Rogozin.tex:492`). -/
def frameBox (A : ComplexUpSet W) : ComplexUpSet W where
  carrier := {u : W | ∀ w : W, F.boxRel u w → w ∈ A}
  isUpperSet' := fun _ _ hle hu w hbox ↦ hu w (F.boxRel_anti_left hle hbox)

/-- Complex diamond $\langle R_\Diamond \rangle A = \{ u \in W \mid \exists w \in W,\;
u R_\Diamond w \land w \in A \}$ (`Rogozin.tex:492`). -/
def frameDia (A : ComplexUpSet W) : ComplexUpSet W where
  carrier := {u : W | ∃ w : W, F.diamondRel u w ∧ w ∈ A}
  isUpperSet' := by
    rintro u u' hle ⟨w, hdia, hwA⟩
    exact ⟨w, F.diamondRel_mono_left hle hdia, hwA⟩

@[simp] lemma mem_frameBox_iff {A : ComplexUpSet W} {u : W} :
    u ∈ frameBox F A ↔ ∀ w : W, F.boxRel u w → w ∈ A := Iff.rfl

@[simp] lemma mem_frameDia_iff {A : ComplexUpSet W} {u : W} :
    u ∈ frameDia F A ↔ ∃ w : W, F.diamondRel u w ∧ w ∈ A := Iff.rfl

/-- Complex algebra $\mathcal{F}^+$ of a ternary Kripke frame as a perfect RDMA
(`Rogozin.tex:492, 669-672`). -/
@[instance_reducible]
noncomputable def complexRDMA : IsPerfectRDMA (ComplexUpSet W) where
  toIsPerfectDistribResiduatedLattice := ComplexUpSet.complexDRL F
  box := frameBox F
  dia := frameDia F
  box_sInf S := by
    ext u
    simp only [mem_frameBox_iff, mem_sInf_iff, Set.mem_image]
    refine ⟨?_, fun h w hbox A hAS ↦ h (frameBox F A) ⟨A, hAS, rfl⟩ w hbox⟩
    rintro h _ ⟨B, hBS, rfl⟩ w hbox
    exact h w hbox B hBS
  dia_sSup S := by
    ext u
    simp only [mem_frameDia_iff, mem_sSup_iff, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hdia, A, hAS, hwA⟩
      exact ⟨frameDia F A, ⟨A, hAS, rfl⟩, w, hdia, hwA⟩
    · rintro ⟨_, ⟨A, hAS, rfl⟩, w, hdia, hwA⟩
      exact ⟨w, hdia, A, hAS, hwA⟩
  box_mul_le A B := by
    intro w hw w' hbox
    change w ∈ frameMul F (frameBox F A) (frameBox F B) at hw
    obtain ⟨u, hu, v, hv, hrel⟩ := hw
    obtain ⟨x, y, hrel', hux, hvy⟩ := F.box_mul_comm hrel hbox
    exact ⟨x, hu x hux, y, hv y hvy, hrel'⟩

end ModalComplex

end ComplexUpSet

/-- **Proposition `\label{complex}`** (`Rogozin.tex:495-497`): a sequent $\varphi \vdash \psi$
is valid on a ternary Kripke frame $\mathcal{F}$ if and only if $\varphi \le \psi$ holds in its
complex algebra $\mathcal{F}^+$. -/
theorem frame_valid_iff_complexRDMA_valid {W P : Type*} [PartialOrder W]
    (F : TernaryKripkeFrame W) (s : Sequent P) :
    let _ := ComplexUpSet.complexRDMA F
    let _ := IsPerfectRDMA.toRDMA (ComplexUpSet W)
    F.Valid s ↔ RDMA.ValidSequent (ComplexUpSet W) s := by
  let _ := ComplexUpSet.complexRDMA F
  let _ := IsPerfectRDMA.toRDMA (ComplexUpSet W)
  have heval : ∀ (v : P → ComplexUpSet W) (φ : Formula P) (w : W),
      w ∈ φ.evalAlg v ↔
        (⟨fun p ↦ ⟨(v p : Set W), (v p).isUpperSet⟩⟩ : KripkeModel F P).Forces w φ := by
    intro v φ
    induction φ with
    | bot => intro _; exact Iff.rfl
    | top => intro _; exact Iff.rfl
    | one => intro _; exact Iff.rfl
    | var p => intro _; exact Iff.rfl
    | mul φ ψ ih1 ih2 =>
      intro w
      change (∃ a ∈ φ.evalAlg v, ∃ b ∈ ψ.evalAlg v, F.rel a b w) ↔
        ∃ a b : W, F.rel a b w ∧ _ ∧ _
      simp only [ih1, ih2]
      exact ⟨fun ⟨a, ha, b, hb, hrel⟩ ↦ ⟨a, b, hrel, ha, hb⟩,
        fun ⟨a, b, hrel, ha, hb⟩ ↦ ⟨a, ha, b, hb, hrel⟩⟩
    | ldiv φ ψ ih1 ih2 =>
      intro w
      change (∀ a b : W, F.rel a w b → a ∈ φ.evalAlg v → b ∈ ψ.evalAlg v) ↔ _
      simp only [ih1, ih2]
      rfl
    | rdiv ψ φ ih1 ih2 =>
      intro w
      change (∀ a b : W, F.rel w a b → a ∈ φ.evalAlg v → b ∈ ψ.evalAlg v) ↔ _
      simp only [ih1, ih2]
      rfl
    | or φ ψ ih1 ih2 =>
      intro w
      change (w ∈ φ.evalAlg v ∨ w ∈ ψ.evalAlg v) ↔ _
      simp only [ih1, ih2]
      rfl
    | and φ ψ ih1 ih2 =>
      intro w
      change (w ∈ φ.evalAlg v ∧ w ∈ ψ.evalAlg v) ↔ _
      simp only [ih1, ih2]
      rfl
    | box φ ih =>
      intro w
      change (∀ b : W, F.boxRel w b → b ∈ φ.evalAlg v) ↔ _
      simp only [ih]
      rfl
    | diamond φ ih =>
      intro w
      change (∃ b : W, F.diamondRel w b ∧ b ∈ φ.evalAlg v) ↔ _
      simp only [ih]
      rfl
  refine ⟨fun hF v w hw ↦ ?_, fun hAlg M w hw ↦ ?_⟩
  · change w ∈ s.lhs.evalAlg v at hw
    change w ∈ s.rhs.evalAlg v
    rw [heval] at hw ⊢
    exact hF ⟨fun p ↦ ⟨(v p : Set W), (v p).isUpperSet⟩⟩ w hw
  · let v : P → ComplexUpSet W := fun p ↦ ⟨(M.val p : Set W), (M.val p).upper'⟩
    have hv : (⟨fun p ↦ ⟨(v p : Set W), (v p).isUpperSet⟩⟩ : KripkeModel F P) = M := by
      cases M; rfl
    have hw' : w ∈ s.lhs.evalAlg v := (heval v s.lhs w).mpr (hv ▸ hw)
    have hwr : w ∈ s.rhs.evalAlg v := hAlg v hw'
    exact hv ▸ (heval v s.rhs w).mp hwr

private lemma mul_eq_sSup_completeSupIrred {M : Type*} [IsPerfectRDMA M] (a b : M) :
    a * b = sSup {z : M | ∃ u : {x : M // CompleteSupIrred x}, u.1 ≤ a ∧
      ∃ v : {x : M // CompleteSupIrred x}, v.1 ≤ b ∧ z = u.1 * v.1} := by
  conv_lhs => rw [eq_sSup_completeSupIrred a, eq_sSup_completeSupIrred b]
  rw [IsPerfectDistribResiduatedLattice.sSup_mul]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨u, ⟨huirr, hu⟩, rfl⟩
    dsimp only
    rw [IsPerfectDistribResiduatedLattice.mul_sSup]
    refine sSup_le ?_
    rintro _ ⟨v, ⟨hvirr, hv⟩, rfl⟩
    exact le_sSup ⟨⟨u, huirr⟩, hu, ⟨v, hvirr⟩, hv, rfl⟩
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    refine le_trans ?_ (le_sSup ⟨u.1, ⟨u.2, hu⟩, rfl⟩)
    dsimp only
    rw [IsPerfectDistribResiduatedLattice.mul_sSup]
    exact le_sSup ⟨v.1, ⟨v.2, hv⟩, rfl⟩

private lemma self_le_box_sSup_boxRel {M : Type*} [IsPerfectRDMA M]
    (u : {x : M // CompleteSupIrred x}) :
    u.1 ≤ IsPerfectRDMA.box (sSup ((fun x : {x : M // CompleteSupIrred x} ↦ x.1) ''
      {x : {x : M // CompleteSupIrred x} | IsPerfectRDMA.box (kappaFun x.1) ≤ kappaFun u.1})) := by
  let A0 : Set {x : M // CompleteSupIrred x} :=
    {x | IsPerfectRDMA.box (kappaFun x.1) ≤ kappaFun u.1}
  let c : M := sInf ((fun x : {x : M // CompleteSupIrred x} ↦ kappaFun x.1) '' A0ᶜ)
  have hc_le : c ≤ sSup ((fun x : {x : M // CompleteSupIrred x} ↦ x.1) '' A0) := by
    rw [eq_sSup_completeSupIrred c]
    refine sSup_le ?_
    rintro z ⟨hzirr, hzc⟩
    have hzA0 : (⟨z, hzirr⟩ : {x : M // CompleteSupIrred x}) ∈ A0 := by
      by_contra hnot
      have hck : c ≤ kappaFun z := sInf_le ⟨⟨z, hzirr⟩, hnot, rfl⟩
      exact ((le_kappaFun_iff hzirr z).mp (hzc.trans hck)) le_rfl
    exact le_sSup ⟨⟨z, hzirr⟩, hzA0, rfl⟩
  refine le_trans ?_ (IsPerfectRDMA.box_mono hc_le)
  have hboxc : IsPerfectRDMA.box c =
      sInf ((fun x : {x : M // CompleteSupIrred x} ↦
        IsPerfectRDMA.box (kappaFun x.1)) '' A0ᶜ) := by
    dsimp only [c]
    rw [IsPerfectRDMA.box_sInf, ← Set.image_comp]
    rfl
  rw [hboxc]
  refine le_sInf ?_
  rintro _ ⟨x, hxnot, rfl⟩
  by_contra hnot_le
  exact hxnot ((le_kappaFun_iff u.2 _).mpr hnot_le)

section DualModalFrame

variable (M : Type*) [IsPerfectRDMA M]

/-- Dual Kripke frame $\mathcal{M}_+$ (`Rogozin.tex:492-493`) of a perfect RDMA $\mathcal{M}$
on $\langle J^\infty(\mathcal{M}), \le_\delta \rangle$ with $u R_\Box v \iff
\Box \kappa(v) \le \kappa(u)$ and $u R_\Diamond v \iff u \le \Diamond v$. -/
def dualModalFrame : TernaryKripkeFrame ({u : M // CompleteSupIrred u})ᵒᵈ where
  rel := (dualResiduatedFrame M).rel
  boxRel u v := IsPerfectRDMA.box (kappaFun (ofDual v).1) ≤ kappaFun (ofDual u).1
  diamondRel u v := (ofDual u).1 ≤ IsPerfectRDMA.dia (ofDual v).1
  unitSet := (dualResiduatedFrame M).unitSet
  box_mul_comm {u v w' w''} hrel hbox := by
    let A0 : Set {x : M // CompleteSupIrred x} :=
      {x | IsPerfectRDMA.box (kappaFun x.1) ≤ kappaFun (ofDual u).1}
    let B0 : Set {y : M // CompleteSupIrred y} :=
      {y | IsPerfectRDMA.box (kappaFun y.1) ≤ kappaFun (ofDual v).1}
    let a1 : M := sSup ((fun x : {x : M // CompleteSupIrred x} ↦ x.1) '' A0)
    let b1 : M := sSup ((fun y : {y : M // CompleteSupIrred y} ↦ y.1) '' B0)
    have ha1_le : (ofDual u).1 ≤ IsPerfectRDMA.box a1 := self_le_box_sSup_boxRel (ofDual u)
    have hb1_le : (ofDual v).1 ≤ IsPerfectRDMA.box b1 := self_le_box_sSup_boxRel (ofDual v)
    have hnot_prod : ¬ (a1 * b1 ≤ kappaFun (ofDual w'').1) := by
      intro hprod
      have hw'k : (ofDual w').1 ≤ kappaFun (ofDual w').1 := by
        calc (ofDual w').1 ≤ (ofDual u).1 * (ofDual v).1 := hrel
          _ ≤ IsPerfectRDMA.box a1 * IsPerfectRDMA.box b1 :=
              IsPerfectDistribResiduatedLattice.mul_mono ha1_le hb1_le
          _ ≤ IsPerfectRDMA.box (a1 * b1) := IsPerfectRDMA.box_mul_le a1 b1
          _ ≤ IsPerfectRDMA.box (kappaFun (ofDual w'').1) := IsPerfectRDMA.box_mono hprod
          _ ≤ kappaFun (ofDual w').1 := hbox
      exact ((le_kappaFun_iff (ofDual w').2 _).mp hw'k) le_rfl
    have hex : ∃ x ∈ A0, ∃ y ∈ B0, (ofDual w'').1 ≤ x.1 * y.1 := by
      by_contra hall
      push Not at hall
      apply hnot_prod
      rw [mul_eq_sSup_completeSupIrred a1 b1]
      refine sSup_le ?_
      rintro _ ⟨x0, hx0, y0, hy0, rfl⟩
      obtain ⟨_, ⟨x, hxA0, rfl⟩, hx0x⟩ :=
        (completeSupPrime_of_completeSupIrred x0.2) _ hx0
      obtain ⟨_, ⟨y, hyB0, rfl⟩, hy0y⟩ :=
        (completeSupPrime_of_completeSupIrred y0.2) _ hy0
      refine (le_kappaFun_iff (ofDual w'').2 _).mpr fun hw''_le ↦ ?_
      exact hall x hxA0 y hyB0
        (hw''_le.trans (IsPerfectDistribResiduatedLattice.mul_mono hx0x hy0y))
    obtain ⟨x, hxA0, y, hyB0, hw''xy⟩ := hex
    exact ⟨toDual x, toDual y, hw''xy, hxA0, hyB0⟩
  rel_assoc := (dualResiduatedFrame M).rel_assoc
  rel_anti_left := (dualResiduatedFrame M).rel_anti_left
  rel_anti_mid := (dualResiduatedFrame M).rel_anti_mid
  rel_mono_right := (dualResiduatedFrame M).rel_mono_right
  le_iff_exists_unit_rel_right := (dualResiduatedFrame M).le_iff_exists_unit_rel_right
  le_iff_exists_unit_rel_left := (dualResiduatedFrame M).le_iff_exists_unit_rel_left
  unitSet_upper := (dualResiduatedFrame M).unitSet_upper
  boxRel_anti_left {u v w} hle hbox := by
    have hvu : (ofDual v).1 ≤ (ofDual u).1 := hle
    have hkv : kappaFun (ofDual v).1 ≤ kappaFun (ofDual u).1 :=
      OrderIso.monotone (kappaIso (L := M)) (Subtype.mk_le_mk.mpr hvu)
    exact hbox.trans hkv
  boxRel_mono_right {u w w'} hbox hle := by
    have hw'w : (ofDual w').1 ≤ (ofDual w).1 := hle
    have hkw : kappaFun (ofDual w').1 ≤ kappaFun (ofDual w).1 :=
      OrderIso.monotone (kappaIso (L := M)) (Subtype.mk_le_mk.mpr hw'w)
    exact (IsPerfectRDMA.box_mono hkw).trans hbox
  diamondRel_mono_left {u v w} hle hdia := by
    have hvu : (ofDual v).1 ≤ (ofDual u).1 := hle
    exact hvu.trans hdia
  diamondRel_anti_right {u w w'} hdia hle := by
    have hww' : (ofDual w).1 ≤ (ofDual w').1 := hle
    exact hdia.trans (IsPerfectRDMA.dia_mono hww')

/-- **Theorem `\label{discrete}` item 1** (`Rogozin.tex:505`): any ternary Kripke frame
$\mathcal{F}$ is isomorphic to $(\mathcal{F}^+)_+$. -/
noncomputable def kripkeFrame_iso_dual_complex {W : Type*} [PartialOrder W]
    (F : TernaryKripkeFrame W) :
    let _ := ComplexUpSet.complexRDMA F
    FrameIso F (dualModalFrame (ComplexUpSet W)) := by
  let _ : IsPerfectRDMA (ComplexUpSet W) := ComplexUpSet.complexRDMA F
  let e := ComplexUpSet.worldOrderIso (W := W)
  have hkappa : ∀ v : W,
      kappaFun (ofDual (e v)).1 = ComplexUpSet.complPrincipalLower v := by
    intro v
    ext w
    rw [← ComplexUpSet.principal_le_iff, le_kappaFun_iff (ofDual (e v)).2,
      ComplexUpSet.mem_complPrincipalLower_iff]
    have hev : (ofDual (e v)).1 = ComplexUpSet.principal v := by
      simp [e]
    rw [hev, ComplexUpSet.principal_le_iff, ComplexUpSet.mem_principal_iff]
  exact
    { toEquiv := e.toEquiv
      map_rel_iff' := e.map_rel_iff'
      rel_iff := fun u v w ↦ by
        change F.rel u v w ↔ ∀ z : W, w ≤ z → ∃ u' ≥ u, ∃ v' ≥ v, F.rel u' v' z
        refine ⟨fun hrel z hle ↦ ?_, fun hsub ↦ ?_⟩
        · exact ⟨u, le_rfl, v, le_rfl, F.rel_mono_right hrel hle⟩
        · obtain ⟨u', hu', v', hv', hrel'⟩ := @hsub w (le_rfl : w ≤ w)
          exact F.rel_anti_left (F.rel_anti_mid hrel' hv') hu'
      boxRel_iff := fun u v ↦ by
        change F.boxRel u v ↔ IsPerfectRDMA.box (kappaFun (e v |> ofDual).1) ≤
          kappaFun (e u |> ofDual).1
        rw [hkappa u, hkappa v]
        refine ⟨fun hbox z hz hzu ↦ ?_, fun hsub ↦ ?_⟩
        · exact (hz v (F.boxRel_anti_left hzu hbox)) le_rfl
        · by_contra hnot
          have hu_mem : u ∈ IsPerfectRDMA.box (ComplexUpSet.complPrincipalLower v) := by
            intro w huw hwv
            exact hnot (F.boxRel_mono_right huw hwv)
          exact hsub hu_mem (le_rfl : u ≤ u)
      diamondRel_iff := fun u v ↦ by
        change F.diamondRel u v ↔ ∀ z : W, u ≤ z → ∃ w : W, F.diamondRel z w ∧ v ≤ w
        refine ⟨fun hdia z hzu ↦ ⟨v, F.diamondRel_mono_left hzu hdia, le_rfl⟩, fun hsub ↦ ?_⟩
        obtain ⟨w, hdw, hvw⟩ := @hsub u (le_rfl : u ≤ u)
        exact F.diamondRel_anti_right hdw hvw
      unitSet_iff := fun u ↦ by
        change u ∈ F.unitSet ↔ ∀ z : W, u ≤ z → z ∈ F.unitSet
        exact ⟨fun hu _ hle ↦ F.unitSet_upper hle hu, fun hsub ↦ @hsub u (le_rfl : u ≤ u)⟩ }

/-- **Theorem `\label{discrete}` item 2** (`Rogozin.tex:506`): any perfect RDMA $\mathcal{M}$
is isomorphic to $(\mathcal{M}_+)^+$. -/
noncomputable def perfectRDMA_iso_complex_dual :
    let _ := ComplexUpSet.complexRDMA (dualModalFrame M)
    PerfectRDMAIso M (ComplexUpSet ({u : M // CompleteSupIrred u})ᵒᵈ) := by
  let _ : DistribResiduatedLattice M :=
    IsPerfectDistribResiduatedLattice.toDistribResiduatedLattice M
  let _ : IsPerfectRDMA (ComplexUpSet ({u : M // CompleteSupIrred u})ᵒᵈ) :=
    ComplexUpSet.complexRDMA (dualModalFrame M)
  let _ : DistribResiduatedLattice (ComplexUpSet ({u : M // CompleteSupIrred u})ᵒᵈ) :=
    IsPerfectDistribResiduatedLattice.toDistribResiduatedLattice _
  let base := perfectDRL_iso_complex_dual M
  exact
    { toEquiv := base.toEquiv
      map_rel_iff' := base.map_rel_iff'
      map_one' := base.map_one'
      map_mul' := base.map_mul'
      map_ldiv' := base.map_ldiv'
      map_rdiv' := base.map_rdiv'
      map_box' := fun a ↦ by
        ext u
        change (ofDual u).1 ≤ IsPerfectRDMA.box a ↔
          ∀ v : ({u : M // CompleteSupIrred u})ᵒᵈ,
            IsPerfectRDMA.box (kappaFun (ofDual v).1) ≤ kappaFun (ofDual u).1 →
              (ofDual v).1 ≤ a
        refine ⟨fun hub v hbox ↦ ?_, fun hall ↦ ?_⟩
        · by_contra hnot
          have hak : a ≤ kappaFun (ofDual v).1 := (le_kappaFun_iff (ofDual v).2 a).mpr hnot
          have hbuk : IsPerfectRDMA.box a ≤ kappaFun (ofDual u).1 :=
            (IsPerfectRDMA.box_mono hak).trans hbox
          exact ((le_kappaFun_iff (ofDual u).2 _).mp hbuk) hub
        · rw [eq_sInf_completeInfIrred a, IsPerfectRDMA.box_sInf]
          refine le_sInf ?_
          rintro _ ⟨m, ⟨hmirr, ham⟩, rfl⟩
          let v : {u : M // CompleteSupIrred u} := (kappaIso (L := M)).symm ⟨m, hmirr⟩
          have hv_eq : kappaFun v.1 = m :=
            congrArg Subtype.val ((kappaIso (L := M)).apply_symm_apply ⟨m, hmirr⟩)
          by_contra hnot_u
          have hbox_le : IsPerfectRDMA.box (kappaFun v.1) ≤ kappaFun (ofDual u).1 := by
            rw [hv_eq]
            exact (le_kappaFun_iff (ofDual u).2 _).mpr hnot_u
          have hle_m : v.1 ≤ m := (hall (toDual v) hbox_le).trans ham
          exact ((le_kappaFun_iff v.2 v.1).mp (hv_eq ▸ hle_m)) le_rfl
      map_dia' := fun a ↦ by
        ext u
        change (ofDual u).1 ≤ IsPerfectRDMA.dia a ↔
          ∃ v : ({u : M // CompleteSupIrred u})ᵒᵈ,
            (ofDual u).1 ≤ IsPerfectRDMA.dia (ofDual v).1 ∧ (ofDual v).1 ≤ a
        refine ⟨fun hudia ↦ ?_, ?_⟩
        · rw [eq_sSup_completeSupIrred a, IsPerfectRDMA.dia_sSup] at hudia
          obtain ⟨_, ⟨v, ⟨hvirr, hva⟩, rfl⟩, huv⟩ :=
            (completeSupPrime_of_completeSupIrred (ofDual u).2) _ hudia
          exact ⟨toDual ⟨v, hvirr⟩, huv, hva⟩
        · rintro ⟨v, huv, hva⟩
          exact huv.trans (IsPerfectRDMA.dia_mono hva) }

end DualModalFrame

end Papers.arxiv_2003_09975
