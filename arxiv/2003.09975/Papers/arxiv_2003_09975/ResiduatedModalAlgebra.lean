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

public import Papers.arxiv_2003_09975.SyntaxSemantics
public import Papers.arxiv_2003_09975.CanonicalExtension
public import PaperLib.Logic.NonClassical.ResiduatedLattice

/-!
# Residuated Distributive Modal Algebras and Lindenbaum–Tarski Completeness

This module formalizes the first half of Section 3 of `arXiv:2003.09975`:
1. Bounded distributive residuated lattices (`DistribResiduatedLattice`, Definition 3.1),
   residuated lattice homomorphisms (`ResiduatedLatticeHom`), and the filter product lemma
   (`setMul`, `setMulUp`, `filterMul`, `setMul_subset_pfilter_iff`,
   `exists_isPrime_filterMul_subset`, Lemma 3.2 / `\label{filter}`).
2. Residuated distributive modal algebras (`RDMAOps`, `RDMA`, Definition 3.3), homomorphisms and
   isomorphisms (`RDMAHom`, `RDMAIso`, `RDMACat`), and modal residual inequalities (`box_ldiv_le`,
   `box_rdiv_le`).
3. Algebraic validity (`Formula.evalAlg`, `RDMA.ValidSequent`, `RDMA.ValidLogic`), soundness of
   $\mathbf{L}_{\mathbf{K}}$, varieties $\mathcal{V}_\Lambda$ (Definition 3.4), the
   Lindenbaum–Tarski theorem (`LindenbaumRDMA`, `lindenbaum_tarski_iff`, Theorem 3.5 /
   `\label{linden}`), Birkhoff HSP varieties (`IsRDMAVariety`, `isRDMAVariety_iff_equational`),
   and the complete lattice dual isomorphism between substructural normal modal logics and
   varieties of RDMAs (`logicVarietyOrderIso`, Lemma 3.6).

## Main declarations

- `DistribResiduatedLattice`, `ResiduatedLatticeHom`, `ResiduatedLatticeIso`: bounded
  distributive residuated lattices and their morphisms/isomorphisms.
- `setMul`, `setMulUp`, `filterMul`, `setMul_subset_pfilter_iff`,
  `exists_isPrime_filterMul_subset`: filter product and prime filter separation (Lemma 3.2 /
  `\label{filter}`).
- `RDMAOps`, `RDMA`, `RDMAHom`, `RDMAIso`, `BundledRDMA`, `RDMACat`: residuated distributive
  modal algebras and their category.
- `Formula.evalAlg`, `RDMA.ValidSequent`, `RDMA.ValidLogic`, `minimalLogic_valid_in_RDMA`:
  algebraic semantics and soundness.
- `VarietyRDMA`, `IsRDMAVariety`, `LindenbaumRDMA`, `lindenbaum_tarski_iff`,
  `isRDMAVariety_iff_equational`, `logicVarietyOrderIso`: varieties of RDMAs, Lindenbaum–Tarski
  completeness (Theorem 3.5 / `\label{linden}`), Birkhoff's HSP theorem for RDMAs, and the
  logic-variety complete lattice dual isomorphism (Lemma 3.6).

## Source correspondence

From `Rogozin.tex` (Section 3):

- Definition 3.1 (`Rogozin.tex:302-313`): `DistribResiduatedLattice`, `ResiduatedLatticeHom`.
- Lemma 3.2 (`\label{filter}`, `Rogozin.tex:317-325`): `setMul`, `setMulUp`, `filterMul`,
  `setMul_subset_pfilter_iff`, `exists_isPrime_filterMul_subset`.
- Definition 3.3 (`Rogozin.tex:337-347`): `RDMAOps`, `RDMA`, `RDMAHom`, `RDMAIso`.
- Definition 3.4 (`Rogozin.tex:351-353`): `VarietyRDMA`.
- Theorem 3.5 (`\label{linden}`, `Rogozin.tex:356-358`): `LindenbaumRDMA`,
  `lindenbaum_tarski_iff`.
- Lemma 3.6 (`Rogozin.tex:363-365`): `IsRDMAVariety`, `logicVarietyOrderIso`.
-/

@[expose] public section

namespace Papers.arxiv_2003_09975

open CategoryTheory

/-! ### Bounded Distributive Residuated Lattices and the Filter Product Lemma -/

/-- A bounded distributive residuated lattice (`Rogozin.tex:313`): a residuated lattice
$\langle L, \sqcap, \sqcup, \bot, \top, \cdot, \varepsilon, \backslash, / \rangle$ whose lattice
reduct is bounded and distributive. -/
class DistribResiduatedLattice (L : Type*) extends ResiduatedLattice L, BoundedOrder L where
  /-- Distributivity of `⊔` over `⊓`. -/
  le_sup_inf : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z

/-- Every `DistribResiduatedLattice` is a `DistribLattice`. -/
instance (priority := 100) DistribResiduatedLattice.toDistribLattice (L : Type*)
    [DistribResiduatedLattice L] : DistribLattice L where
  le_sup_inf := DistribResiduatedLattice.le_sup_inf

/-- A homomorphism of bounded distributive residuated lattices, preserving lattice bounds and
operations, monoid multiplication and unit, and both left and right residuals. -/
@[ext]
structure ResiduatedLatticeHom (L₁ L₂ : Type*)
    [DistribResiduatedLattice L₁] [DistribResiduatedLattice L₂]
    extends BoundedLatticeHom L₁ L₂ where
  /-- Preservation of multiplicative identity $\varepsilon = 1$. -/
  map_one' : toFun 1 = 1
  /-- Preservation of multiplication $a \cdot b$. -/
  map_mul' : ∀ a b : L₁, toFun (a * b) = toFun a * toFun b
  /-- Preservation of left residual $a \backslash b$. -/
  map_ldiv' : ∀ a b : L₁, toFun (ldiv a b) = ldiv (toFun a) (toFun b)
  /-- Preservation of right residual $a / b$. -/
  map_rdiv' : ∀ a b : L₁, toFun (rdiv a b) = rdiv (toFun a) (toFun b)

namespace ResiduatedLatticeHom

variable {L₁ L₂ L₃ : Type*}
  [DistribResiduatedLattice L₁] [DistribResiduatedLattice L₂] [DistribResiduatedLattice L₃]

instance : CoeFun (ResiduatedLatticeHom L₁ L₂) (fun _ ↦ L₁ → L₂) where
  coe f := f.toFun

@[simp] lemma coe_mk (f : BoundedLatticeHom L₁ L₂) (h1 hm hl hr) :
    ((⟨f, h1, hm, hl, hr⟩ : ResiduatedLatticeHom L₁ L₂) : L₁ → L₂) = f := rfl

@[simp] lemma map_one (f : ResiduatedLatticeHom L₁ L₂) : f 1 = 1 := f.map_one'
@[simp] lemma map_mul (f : ResiduatedLatticeHom L₁ L₂) (a b : L₁) : f (a * b) = f a * f b :=
  f.map_mul' a b
@[simp] lemma map_ldiv (f : ResiduatedLatticeHom L₁ L₂) (a b : L₁) :
    f (ldiv a b) = ldiv (f a) (f b) := f.map_ldiv' a b
@[simp] lemma map_rdiv (f : ResiduatedLatticeHom L₁ L₂) (a b : L₁) :
    f (rdiv a b) = rdiv (f a) (f b) := f.map_rdiv' a b
@[simp] lemma map_inf (f : ResiduatedLatticeHom L₁ L₂) (a b : L₁) : f (a ⊓ b) = f a ⊓ f b :=
  f.toBoundedLatticeHom.map_inf' a b
@[simp] lemma map_sup (f : ResiduatedLatticeHom L₁ L₂) (a b : L₁) : f (a ⊔ b) = f a ⊔ f b :=
  f.toBoundedLatticeHom.map_sup' a b
@[simp] lemma map_bot (f : ResiduatedLatticeHom L₁ L₂) : f ⊥ = ⊥ :=
  f.toBoundedLatticeHom.map_bot'
@[simp] lemma map_top (f : ResiduatedLatticeHom L₁ L₂) : f ⊤ = ⊤ :=
  f.toBoundedLatticeHom.map_top'

lemma monotone (f : ResiduatedLatticeHom L₁ L₂) : Monotone f :=
  OrderHomClass.mono f.toBoundedLatticeHom

/-- Identity homomorphism on a bounded distributive residuated lattice. -/
def id (L : Type*) [DistribResiduatedLattice L] : ResiduatedLatticeHom L L where
  toBoundedLatticeHom := BoundedLatticeHom.id L
  map_one' := rfl
  map_mul' _ _ := rfl
  map_ldiv' _ _ := rfl
  map_rdiv' _ _ := rfl

/-- Composition of homomorphisms of bounded distributive residuated lattices. -/
def comp (g : ResiduatedLatticeHom L₂ L₃) (f : ResiduatedLatticeHom L₁ L₂) :
    ResiduatedLatticeHom L₁ L₃ where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_one' := by
    change g (f 1) = 1
    simp
  map_mul' a b := by
    change g (f (a * b)) = g (f a) * g (f b)
    simp
  map_ldiv' a b := by
    change g (f (ldiv a b)) = ldiv (g (f a)) (g (f b))
    simp
  map_rdiv' a b := by
    change g (f (rdiv a b)) = rdiv (g (f a)) (g (f b))
    simp

end ResiduatedLatticeHom

/-- An isomorphism of bounded distributive residuated lattices. -/
structure ResiduatedLatticeIso (L₁ L₂ : Type*)
    [DistribResiduatedLattice L₁] [DistribResiduatedLattice L₂]
    extends L₁ ≃o L₂ where
  /-- Preservation of multiplicative identity. -/
  map_one' : toEquiv 1 = 1
  /-- Preservation of multiplication. -/
  map_mul' : ∀ a b : L₁, toEquiv (a * b) = toEquiv a * toEquiv b
  /-- Preservation of left residual. -/
  map_ldiv' : ∀ a b : L₁, toEquiv (ldiv a b) = ldiv (toEquiv a) (toEquiv b)
  /-- Preservation of right residual. -/
  map_rdiv' : ∀ a b : L₁, toEquiv (rdiv a b) = rdiv (toEquiv a) (toEquiv b)

section FilterProduct

variable {L : Type*} [DistribResiduatedLattice L]

/-- Basic absorption properties of `⊥` under multiplication in a bounded residuated lattice. -/
@[simp] lemma bot_mul_eq (x : L) : (⊥ : L) * x = ⊥ :=
  le_bot_iff.mp ((ResiduatedLattice.mul_le_iff_le_rdiv ⊥ x ⊥).mpr bot_le)

@[simp] lemma mul_bot_eq (x : L) : x * (⊥ : L) = ⊥ :=
  le_bot_iff.mp ((ResiduatedLattice.mul_le_iff_le_ldiv x ⊥ ⊥).mpr bot_le)

/-- Helper constructor for `Order.PFilter L` from an upward-closed, nonempty, downward-directed
carrier set. -/
def mkPFilter (s : Set L) (hne : s.Nonempty)
    (hdir : ∀ x ∈ s, ∀ y ∈ s, ∃ z ∈ s, z ≤ x ∧ z ≤ y)
    (hup : ∀ ⦃x y : L⦄, x ≤ y → x ∈ s → y ∈ s) : Order.PFilter L where
  dual :=
    { carrier := OrderDual.ofDual ⁻¹' s
      lower' := @fun _ _ hle hy ↦ hup hle hy
      nonempty' := hne
      directed' := fun x hx y hy ↦ hdir x hx y hy }

@[simp] lemma mem_mkPFilter_iff {s : Set L} {hne hdir hup} {a : L} :
    a ∈ mkPFilter s hne hdir hup ↔ a ∈ s := Iff.rfl

/-- Pointwise product $X \cdot Y = \{ x \cdot y \mid x \in X,\; y \in Y \}$ of subsets of `L`. -/
def setMul (X Y : Set L) : Set L := {z : L | ∃ x ∈ X, ∃ y ∈ Y, z = x * y}

/-- Upward closure $X \bullet Y = {\uparrow}(X \cdot Y) = \{ z \mid \exists x \in X,\;
\exists y \in Y,\; x \cdot y \le z \}$ of the pointwise product of subsets `X, Y : Set L`
(Lemma 3.2, `Rogozin.tex:319`). -/
def setMulUp (X Y : Set L) : Set L := {z : L | ∃ x ∈ X, ∃ y ∈ Y, x * y ≤ z}

/-- `setMulUp X Y` coincides with `upperClosure (setMul X Y)`. -/
lemma setMulUp_eq_upperClosure (X Y : Set L) :
    setMulUp X Y = (upperClosure (setMul X Y) : Set L) := by
  ext z
  simp only [setMulUp, setMul, SetLike.mem_coe, mem_upperClosure, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x * y, ⟨x, hx, y, hy, rfl⟩, hxy⟩,
    fun ⟨_, ⟨x, hx, y, hy, rfl⟩, hxy⟩ ↦ ⟨x, hx, y, hy, hxy⟩⟩

/-- Filter product $X \bullet Y = {\uparrow}(X \cdot Y)$ of two filters `X, Y : Order.PFilter L`
(Lemma 3.2 item 2 / `\label{filter}`). -/
def filterMul (X Y : Order.PFilter L) : Order.PFilter L :=
  mkPFilter (setMulUp (X : Set L) (Y : Set L))
    (by
      obtain ⟨x₀, hx₀⟩ := X.nonempty
      obtain ⟨y₀, hy₀⟩ := Y.nonempty
      exact ⟨x₀ * y₀, x₀, hx₀, y₀, hy₀, le_rfl⟩)
    (by
      rintro z₁ ⟨x₁, hx₁, y₁, hy₁, hz₁⟩ z₂ ⟨x₂, hx₂, y₂, hy₂, hz₂⟩
      refine ⟨(x₁ ⊓ x₂) * (y₁ ⊓ y₂),
        ⟨x₁ ⊓ x₂, X.inf_mem hx₁ hx₂, y₁ ⊓ y₂, Y.inf_mem hy₁ hy₂, le_rfl⟩,
        ⟨?_, ?_⟩⟩
      · exact (ResiduatedLattice.mul_mono inf_le_left inf_le_left).trans hz₁
      · exact (ResiduatedLattice.mul_mono inf_le_right inf_le_right).trans hz₂)
    (by
      rintro z₁ z₂ hle ⟨x, hx, y, hy, hz₁⟩
      exact ⟨x, hx, y, hy, hz₁.trans hle⟩)

/-- **Lemma 3.2 item 1** (`\label{filter}`, `Rogozin.tex:321`): for arbitrary subsets
`X, Y : Set L` and any filter `Z : Order.PFilter L`, $X \cdot Y \subseteq Z$ iff
$X \bullet Y = {\uparrow}(X \cdot Y) \subseteq Z$. -/
theorem setMul_subset_pfilter_iff (X Y : Set L) (Z : Order.PFilter L) :
    setMul X Y ⊆ (Z : Set L) ↔ setMulUp X Y ⊆ (Z : Set L) := by
  refine ⟨fun h z ⟨x, hx, y, hy, hxy⟩ ↦ Z.mem_of_le hxy (h ⟨x, hx, y, hy, rfl⟩),
    fun h z ⟨x, hx, y, hy, hzeq⟩ ↦ h ⟨x, hx, y, hy, hzeq.symm.le⟩⟩

/-- Specialization of `setMul_subset_pfilter_iff` to filters `X, Y, Z : Order.PFilter L`. -/
theorem filterMul_subset_pfilter_iff (X Y Z : Order.PFilter L) :
    setMul (X : Set L) (Y : Set L) ⊆ (Z : Set L) ↔ (filterMul X Y : Set L) ⊆ (Z : Set L) :=
  setMul_subset_pfilter_iff (X : Set L) (Y : Set L) Z

/-- Adjoining an element `a` to a filter `F : Order.PFilter L` yields the filter
$\{ w \in L \mid \exists x \in F,\; x \sqcap a \le w \}$. -/
private def adjoinPFilter (F : Order.PFilter L) (a : L) : Order.PFilter L :=
  mkPFilter {w : L | ∃ x ∈ F, x ⊓ a ≤ w}
    ⟨a, ⊤, F.top_mem, inf_le_right⟩
    (by
      rintro z₁ ⟨x₁, hx₁, hz₁⟩ z₂ ⟨x₂, hx₂, hz₂⟩
      refine ⟨(x₁ ⊓ x₂) ⊓ a, ⟨x₁ ⊓ x₂, F.inf_mem hx₁ hx₂, le_rfl⟩, ⟨?_, ?_⟩⟩
      · exact (inf_le_inf_right a inf_le_left).trans hz₁
      · exact (inf_le_inf_right a inf_le_right).trans hz₂)
    (by
      rintro z₁ z₂ hle ⟨x, hx, hz₁⟩
      exact ⟨x, hx, hz₁.trans hle⟩)

private lemma subset_adjoinPFilter (F : Order.PFilter L) (a : L) :
    (F : Set L) ⊆ (adjoinPFilter F a : Set L) :=
  fun x hx ↦ ⟨x, hx, inf_le_left⟩

private lemma mem_adjoinPFilter_self (F : Order.PFilter L) (a : L) :
    a ∈ adjoinPFilter F a :=
  ⟨⊤, F.top_mem, inf_le_right⟩

private lemma isPrime_pfilter_of_not_bot_and_sup {F : Order.PFilter L}
    (hbot : (⊥ : L) ∉ F) (hsup : ∀ a b : L, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F) : F.IsPrime :=
  ⟨fun _ _ hle ha hb ↦ ha (F.mem_of_le hle hb),
   ⟨⊥, hbot⟩,
   fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦ (hsup a b hab).elim ha hb, le_sup_left, le_sup_right⟩⟩

/-- **Lemma `\label{filter}` item 3**: if $X, Y, Z$ are filters in a bounded distributive
residuated lattice with $Z$ prime and $X \cdot Y \subseteq Z$, then there exist prime filters
$X' \supseteq X$ and $Y' \supseteq Y$ such that $X' \cdot Y' \subseteq Z$. -/
theorem exists_isPrime_filterMul_subset {X Y Z : Order.PFilter L} (hZ : Z.IsPrime)
    (hXYZ : setMul (X : Set L) (Y : Set L) ⊆ (Z : Set L)) :
    ∃ (X' Y' : Order.PFilter L), X'.IsPrime ∧ Y'.IsPrime ∧
      (X : Set L) ⊆ (X' : Set L) ∧ (Y : Set L) ⊆ (Y' : Set L) ∧
      setMul (X' : Set L) (Y' : Set L) ⊆ (Z : Set L) := by
  let S₁ : Set (Set L) := {s | ∃ F : Order.PFilter L,
    (F : Set L) = s ∧ (X : Set L) ⊆ s ∧ setMul s (Y : Set L) ⊆ (Z : Set L)}
  have hX_mem : (X : Set L) ∈ S₁ := ⟨X, rfl, Set.Subset.rfl, hXYZ⟩
  have hzorn₁ : ∃ m, Maximal (· ∈ S₁) m := by
    refine zorn_subset S₁ fun C hCS₁ hCchain ↦ ?_
    rcases C.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀C⟩
    · exact ⟨(X : Set L), hX_mem, by simp⟩
    · obtain ⟨F₀, hs₀eq, hXF₀, _⟩ := hCS₁ hs₀C
      subst hs₀eq
      have hdir : DirectedOn (· ⊆ ·) C := hCchain.directedOn
      obtain ⟨w₀, hw₀⟩ := F₀.nonempty
      let F_union : Order.PFilter L :=
        mkPFilter (⋃₀ C) ⟨w₀, (F₀ : Set L), hs₀C, hw₀⟩
          (by
            rintro u ⟨su, hsu, husu⟩ v ⟨sv, hsv, hvsv⟩
            obtain ⟨sw, hsw, husw, hvsw⟩ := hdir su hsu sv hsv
            obtain ⟨Fw, rfl, _, _⟩ := hCS₁ hsw
            exact ⟨u ⊓ v, ⟨(Fw : Set L), hsw, Fw.inf_mem (husw husu) (hvsw hvsv)⟩,
              inf_le_left, inf_le_right⟩)
          (by
            rintro u v hle ⟨su, hsu, husu⟩
            obtain ⟨Fu, rfl, _, _⟩ := hCS₁ hsu
            exact ⟨(Fu : Set L), hsu, Fu.mem_of_le hle husu⟩)
      refine ⟨(F_union : Set L), ⟨F_union, rfl, ?_, ?_⟩,
        fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      · exact hXF₀.trans (Set.subset_sUnion_of_mem hs₀C)
      · rintro _ ⟨u, hu_union, y, hy, rfl⟩
        obtain ⟨su, hsu, husu⟩ := hu_union
        obtain ⟨Fu, rfl, _, hFuY⟩ := hCS₁ hsu
        exact hFuY ⟨u, husu, y, hy, rfl⟩
  obtain ⟨s₁, hs₁_max⟩ := hzorn₁
  obtain ⟨X', rfl, hXX', hX'YZ⟩ := hs₁_max.prop
  have hX'max : ∀ s ∈ S₁, (X' : Set L) ⊆ s → s = (X' : Set L) :=
    fun s hs hle ↦ hs₁_max.eq_of_ge hs hle
  have hX'_prime : X'.IsPrime := by
    refine isPrime_pfilter_of_not_bot_and_sup ?_ ?_
    · intro hbot
      obtain ⟨y₀, hy₀⟩ := Y.nonempty
      have hbotZ : (⊥ : L) ∈ (Z : Set L) := by
        have h := hX'YZ ⟨⊥, hbot, y₀, hy₀, rfl⟩
        simp at h
      exact Z.bot_notMem hbotZ
    · intro a b hab
      by_contra hneither
      push Not at hneither
      obtain ⟨haX', hbX'⟩ := hneither
      let Xa := adjoinPFilter X' a
      let Xb := adjoinPFilter X' b
      have hXa_ne : (Xa : Set L) ≠ (X' : Set L) := by
        intro h
        have hmem : a ∈ (Xa : Set L) := mem_adjoinPFilter_self X' a
        rw [h] at hmem
        exact haX' hmem
      have hXb_ne : (Xb : Set L) ≠ (X' : Set L) := by
        intro h
        have hmem : b ∈ (Xb : Set L) := mem_adjoinPFilter_self X' b
        rw [h] at hmem
        exact hbX' hmem
      have hXa_not : ¬ setMul (Xa : Set L) (Y : Set L) ⊆ (Z : Set L) := fun hsub ↦
        hXa_ne (hX'max Xa ⟨Xa, rfl, hXX'.trans (subset_adjoinPFilter X' a), hsub⟩
          (subset_adjoinPFilter X' a))
      have hXb_not : ¬ setMul (Xb : Set L) (Y : Set L) ⊆ (Z : Set L) := fun hsub ↦
        hXb_ne (hX'max Xb ⟨Xb, rfl, hXX'.trans (subset_adjoinPFilter X' b), hsub⟩
          (subset_adjoinPFilter X' b))
      rw [Set.not_subset] at hXa_not hXb_not
      obtain ⟨_, ⟨u₁, hu₁, y₁, hy₁, rfl⟩, hnot₁⟩ := hXa_not
      obtain ⟨_, ⟨u₂, hu₂, y₂, hy₂, rfl⟩, hnot₂⟩ := hXb_not
      obtain ⟨x₁, hx₁, hxu₁⟩ := hu₁
      obtain ⟨x₂, hx₂, hxu₂⟩ := hu₂
      let x := x₁ ⊓ x₂
      let y := y₁ ⊓ y₂
      have hx : x ∈ X' := X'.inf_mem hx₁ hx₂
      have hy : y ∈ Y := Y.inf_mem hy₁ hy₂
      have hnot_a : (x ⊓ a) * y ∉ (Z : Set L) := fun hmem ↦
        hnot₁ (Z.mem_of_le (ResiduatedLattice.mul_mono
          ((inf_le_inf_right a inf_le_left).trans hxu₁) inf_le_left) hmem)
      have hnot_b : (x ⊓ b) * y ∉ (Z : Set L) := fun hmem ↦
        hnot₂ (Z.mem_of_le (ResiduatedLattice.mul_mono
          ((inf_le_inf_right b inf_le_right).trans hxu₂) inf_le_right) hmem)
      have hor_mem : ((x ⊓ a) * y) ⊔ ((x ⊓ b) * y) ∈ (Z : Set L) := by
        rw [← ResiduatedLattice.sup_mul, ← inf_sup_left]
        exact hX'YZ ⟨x ⊓ (a ⊔ b), X'.inf_mem hx hab, y, hy, rfl⟩
      rcases Order.PFilter.sup_mem_iff.mp hor_mem with h1 | h2
      · exact hnot_a h1
      · exact hnot_b h2
  let S₂ : Set (Set L) := {s | ∃ F : Order.PFilter L,
    (F : Set L) = s ∧ (Y : Set L) ⊆ s ∧ setMul (X' : Set L) s ⊆ (Z : Set L)}
  have hY_mem : (Y : Set L) ∈ S₂ := ⟨Y, rfl, Set.Subset.rfl, hX'YZ⟩
  have hzorn₂ : ∃ m, Maximal (· ∈ S₂) m := by
    refine zorn_subset S₂ fun C hCS₂ hCchain ↦ ?_
    rcases C.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀C⟩
    · exact ⟨(Y : Set L), hY_mem, by simp⟩
    · obtain ⟨F₀, hs₀eq, hYF₀, _⟩ := hCS₂ hs₀C
      subst hs₀eq
      have hdir : DirectedOn (· ⊆ ·) C := hCchain.directedOn
      obtain ⟨w₀, hw₀⟩ := F₀.nonempty
      let F_union : Order.PFilter L :=
        mkPFilter (⋃₀ C) ⟨w₀, (F₀ : Set L), hs₀C, hw₀⟩
          (by
            rintro u ⟨su, hsu, husu⟩ v ⟨sv, hsv, hvsv⟩
            obtain ⟨sw, hsw, husw, hvsw⟩ := hdir su hsu sv hsv
            obtain ⟨Fw, rfl, _, _⟩ := hCS₂ hsw
            exact ⟨u ⊓ v, ⟨(Fw : Set L), hsw, Fw.inf_mem (husw husu) (hvsw hvsv)⟩,
              inf_le_left, inf_le_right⟩)
          (by
            rintro u v hle ⟨su, hsu, husu⟩
            obtain ⟨Fu, rfl, _, _⟩ := hCS₂ hsu
            exact ⟨(Fu : Set L), hsu, Fu.mem_of_le hle husu⟩)
      refine ⟨(F_union : Set L), ⟨F_union, rfl, ?_, ?_⟩,
        fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      · exact hYF₀.trans (Set.subset_sUnion_of_mem hs₀C)
      · rintro _ ⟨x, hx, v, hv_union, rfl⟩
        obtain ⟨sv, hsv, hvsv⟩ := hv_union
        obtain ⟨Fv, rfl, _, hX'Fv⟩ := hCS₂ hsv
        exact hX'Fv ⟨x, hx, v, hvsv, rfl⟩
  obtain ⟨s₂, hs₂_max⟩ := hzorn₂
  obtain ⟨Y', rfl, hYY', hX'Y'Z⟩ := hs₂_max.prop
  have hY'max : ∀ s ∈ S₂, (Y' : Set L) ⊆ s → s = (Y' : Set L) :=
    fun s hs hle ↦ hs₂_max.eq_of_ge hs hle
  have hY'_prime : Y'.IsPrime := by
    refine isPrime_pfilter_of_not_bot_and_sup ?_ ?_
    · intro hbot
      obtain ⟨x₀, hx₀⟩ := X'.nonempty
      have hbotZ : (⊥ : L) ∈ (Z : Set L) := by
        have h := hX'Y'Z ⟨x₀, hx₀, ⊥, hbot, rfl⟩
        simp at h
      exact Z.bot_notMem hbotZ
    · intro a b hab
      by_contra hneither
      push Not at hneither
      obtain ⟨haY', hbY'⟩ := hneither
      let Ya := adjoinPFilter Y' a
      let Yb := adjoinPFilter Y' b
      have hYa_ne : (Ya : Set L) ≠ (Y' : Set L) := by
        intro h
        have hmem : a ∈ (Ya : Set L) := mem_adjoinPFilter_self Y' a
        rw [h] at hmem
        exact haY' hmem
      have hYb_ne : (Yb : Set L) ≠ (Y' : Set L) := by
        intro h
        have hmem : b ∈ (Yb : Set L) := mem_adjoinPFilter_self Y' b
        rw [h] at hmem
        exact hbY' hmem
      have hYa_not : ¬ setMul (X' : Set L) (Ya : Set L) ⊆ (Z : Set L) := fun hsub ↦
        hYa_ne (hY'max Ya ⟨Ya, rfl, hYY'.trans (subset_adjoinPFilter Y' a), hsub⟩
          (subset_adjoinPFilter Y' a))
      have hYb_not : ¬ setMul (X' : Set L) (Yb : Set L) ⊆ (Z : Set L) := fun hsub ↦
        hYb_ne (hY'max Yb ⟨Yb, rfl, hYY'.trans (subset_adjoinPFilter Y' b), hsub⟩
          (subset_adjoinPFilter Y' b))
      rw [Set.not_subset] at hYa_not hYb_not
      obtain ⟨_, ⟨x₁, hx₁, v₁, hv₁, rfl⟩, hnot₁⟩ := hYa_not
      obtain ⟨_, ⟨x₂, hx₂, v₂, hv₂, rfl⟩, hnot₂⟩ := hYb_not
      obtain ⟨y₁, hy₁, hyv₁⟩ := hv₁
      obtain ⟨y₂, hy₂, hyv₂⟩ := hv₂
      let x := x₁ ⊓ x₂
      let y := y₁ ⊓ y₂
      have hx : x ∈ X' := X'.inf_mem hx₁ hx₂
      have hy : y ∈ Y' := Y'.inf_mem hy₁ hy₂
      have hnot_a : x * (y ⊓ a) ∉ (Z : Set L) := fun hmem ↦
        hnot₁ (Z.mem_of_le (ResiduatedLattice.mul_mono
          inf_le_left ((inf_le_inf_right a inf_le_left).trans hyv₁)) hmem)
      have hnot_b : x * (y ⊓ b) ∉ (Z : Set L) := fun hmem ↦
        hnot₂ (Z.mem_of_le (ResiduatedLattice.mul_mono
          inf_le_right ((inf_le_inf_right b inf_le_right).trans hyv₂)) hmem)
      have hor_mem : (x * (y ⊓ a)) ⊔ (x * (y ⊓ b)) ∈ (Z : Set L) := by
        rw [← ResiduatedLattice.mul_sup, ← inf_sup_left]
        exact hX'Y'Z ⟨x, hx, y ⊓ (a ⊔ b), Y'.inf_mem hy hab, rfl⟩
      rcases Order.PFilter.sup_mem_iff.mp hor_mem with h1 | h2
      · exact hnot_a h1
      · exact hnot_b h2
  exact ⟨X', Y', hX'_prime, hY'_prime, hXX', hYY', hX'Y'Z⟩

end FilterProduct

/-! ### Residuated Distributive Modal Algebras (RDMAs) -/

/-- Primitive unary modal operations $\Box$ and $\Diamond$ extending a residuated lattice. -/
class RDMAOps (M : Type*) extends ResiduatedLatticeOps M where
  /-- Necessity operator $\Box$. -/
  box : M → M
  /-- Possibility operator $\Diamond$. -/
  dia : M → M

export RDMAOps (box dia)

/-- A **residuated distributive modal algebra (RDMA)** (Definition 3.3, `Rogozin.tex:337-347`) is a
bounded distributive residuated lattice equipped with normal modal operators $\Box$ and $\Diamond$
satisfying the weak normality (promotion) inequality $\Box a \cdot \Box b \le \Box (a \cdot b)$.
-/
class RDMA (M : Type*) extends DistribResiduatedLattice M, RDMAOps M where
  /-- $\Box$ preserves binary meets: $\Box(a \sqcap b) = \Box a \sqcap \Box b$. -/
  box_inf : ∀ a b : M, box (a ⊓ b) = box a ⊓ box b
  /-- $\Box$ preserves top: $\Box \top = \top$. -/
  box_top : box ⊤ = ⊤
  /-- $\Diamond$ preserves binary joins: $\Diamond(a \sqcup b) = \Diamond a \sqcup \Diamond b$. -/
  dia_sup : ∀ a b : M, dia (a ⊔ b) = dia a ⊔ dia b
  /-- $\Diamond$ preserves bottom: $\Diamond \bot = \bot$. -/
  dia_bot : dia ⊥ = ⊥
  /-- Weak normality / promotion inequality: $\Box a \cdot \Box b \le \Box(a \cdot b)$. -/
  box_mul_le : ∀ a b : M, box a * box b ≤ box (a * b)

namespace RDMA

variable {M : Type*} [RDMA M]

/-- Monotonicity of $\Box$ in an RDMA. -/
theorem box_mono {a b : M} (hab : a ≤ b) : box a ≤ box b := by
  have h := box_inf a b
  rw [inf_eq_left.mpr hab] at h
  exact inf_eq_left.mp h.symm

/-- Monotonicity of $\Diamond$ in an RDMA. -/
theorem dia_mono {a b : M} (hab : a ≤ b) : dia a ≤ dia b := by
  have h := dia_sup a b
  rw [sup_eq_right.mpr hab] at h
  exact sup_eq_right.mp h.symm

/-- Modal Kripke law for left residuals (`Rogozin.tex:334`):
$\Box(a \backslash b) \le \Box a \backslash \Box b$. -/
theorem box_ldiv_le (a b : M) : box (ldiv a b) ≤ ldiv (box a) (box b) := by
  rw [← ResiduatedLattice.mul_le_iff_le_ldiv]
  refine (box_mul_le a (ldiv a b)).trans (box_mono ?_)
  exact (ResiduatedLattice.mul_le_iff_le_ldiv a (ldiv a b) b).mpr le_rfl

/-- Modal Kripke law for right residuals (`Rogozin.tex:334`):
$\Box(b / a) \le \Box b / \Box a$. -/
theorem box_rdiv_le (a b : M) : box (rdiv b a) ≤ rdiv (box b) (box a) := by
  rw [← ResiduatedLattice.mul_le_iff_le_rdiv]
  refine (box_mul_le (rdiv b a) a).trans (box_mono ?_)
  exact (ResiduatedLattice.mul_le_iff_le_rdiv (rdiv b a) a b).mpr le_rfl

end RDMA

/-- Homomorphism of residuated distributive modal algebras (`Rogozin.tex:346`). -/
@[ext]
structure RDMAHom (M₁ M₂ : Type*) [RDMA M₁] [RDMA M₂]
    extends ResiduatedLatticeHom M₁ M₂ where
  /-- Preservation of $\Box$. -/
  map_box' : ∀ a : M₁, toFun (box a) = box (toFun a)
  /-- Preservation of $\Diamond$. -/
  map_dia' : ∀ a : M₁, toFun (dia a) = dia (toFun a)

namespace RDMAHom

variable {M₁ M₂ M₃ : Type*} [RDMA M₁] [RDMA M₂] [RDMA M₃]

instance : CoeFun (RDMAHom M₁ M₂) (fun _ ↦ M₁ → M₂) where
  coe f := f.toFun

@[simp] lemma map_box (f : RDMAHom M₁ M₂) (a : M₁) : f (box a) = box (f a) := f.map_box' a
@[simp] lemma map_dia (f : RDMAHom M₁ M₂) (a : M₁) : f (dia a) = dia (f a) := f.map_dia' a
lemma map_one (f : RDMAHom M₁ M₂) : f 1 = 1 := f.toResiduatedLatticeHom.map_one'
lemma map_mul (f : RDMAHom M₁ M₂) (a b : M₁) : f (a * b) = f a * f b :=
  f.toResiduatedLatticeHom.map_mul' a b
lemma map_ldiv (f : RDMAHom M₁ M₂) (a b : M₁) : f (ldiv a b) = ldiv (f a) (f b) :=
  f.toResiduatedLatticeHom.map_ldiv' a b
lemma map_rdiv (f : RDMAHom M₁ M₂) (a b : M₁) : f (rdiv a b) = rdiv (f a) (f b) :=
  f.toResiduatedLatticeHom.map_rdiv' a b
lemma map_inf (f : RDMAHom M₁ M₂) (a b : M₁) : f (a ⊓ b) = f a ⊓ f b :=
  f.toResiduatedLatticeHom.map_inf a b
lemma map_sup (f : RDMAHom M₁ M₂) (a b : M₁) : f (a ⊔ b) = f a ⊔ f b :=
  f.toResiduatedLatticeHom.map_sup a b
lemma map_bot (f : RDMAHom M₁ M₂) : f ⊥ = ⊥ := f.toResiduatedLatticeHom.map_bot
lemma map_top (f : RDMAHom M₁ M₂) : f ⊤ = ⊤ := f.toResiduatedLatticeHom.map_top

/-- Identity RDMA homomorphism. -/
def id (M : Type*) [RDMA M] : RDMAHom M M where
  toResiduatedLatticeHom := ResiduatedLatticeHom.id M
  map_box' _ := rfl
  map_dia' _ := rfl

/-- Composition of RDMA homomorphisms. -/
def comp (g : RDMAHom M₂ M₃) (f : RDMAHom M₁ M₂) : RDMAHom M₁ M₃ where
  toResiduatedLatticeHom := g.toResiduatedLatticeHom.comp f.toResiduatedLatticeHom
  map_box' a := by
    change g (f (box a)) = box (g (f a))
    rw [map_box, map_box]
  map_dia' a := by
    change g (f (dia a)) = dia (g (f a))
    rw [map_dia, map_dia]

end RDMAHom

/-- Isomorphism of residuated distributive modal algebras. -/
structure RDMAIso (M₁ M₂ : Type*) [RDMA M₁] [RDMA M₂] extends ResiduatedLatticeIso M₁ M₂ where
  /-- Preservation of $\Box$. -/
  map_box' : ∀ a : M₁, toEquiv (box a) = box (toEquiv a)
  /-- Preservation of $\Diamond$. -/
  map_dia' : ∀ a : M₁, toEquiv (dia a) = dia (toEquiv a)

namespace RDMAIso

variable {M₁ M₂ M₃ : Type*} [RDMA M₁] [RDMA M₂] [RDMA M₃]

/-- Reflexivity of `RDMAIso`. -/
def refl (M : Type*) [RDMA M] : RDMAIso M M where
  toEquiv := Equiv.refl M
  map_rel_iff' := Iff.rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_ldiv' _ _ := rfl
  map_rdiv' _ _ := rfl
  map_box' _ := rfl
  map_dia' _ := rfl

/-- Symmetry of `RDMAIso`. -/
def symm (e : RDMAIso M₁ M₂) : RDMAIso M₂ M₁ where
  toEquiv := e.toEquiv.symm
  map_rel_iff' {a b} := by
    rw [← e.map_rel_iff']
    simp
  map_one' := by
    apply e.toEquiv.injective
    simp [e.map_one']
  map_mul' a b := by
    apply e.toEquiv.injective
    simp [e.map_mul']
  map_ldiv' a b := by
    apply e.toEquiv.injective
    simp [e.map_ldiv']
  map_rdiv' a b := by
    apply e.toEquiv.injective
    simp [e.map_rdiv']
  map_box' a := by
    apply e.toEquiv.injective
    simp [e.map_box']
  map_dia' a := by
    apply e.toEquiv.injective
    simp [e.map_dia']

/-- Transitivity of `RDMAIso`. -/
def trans (e₁ : RDMAIso M₁ M₂) (e₂ : RDMAIso M₂ M₃) : RDMAIso M₁ M₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_rel_iff' := e₂.map_rel_iff'.trans e₁.map_rel_iff'
  map_one' := by simp [e₁.map_one', e₂.map_one']
  map_mul' a b := by simp [e₁.map_mul', e₂.map_mul']
  map_ldiv' a b := by simp [e₁.map_ldiv', e₂.map_ldiv']
  map_rdiv' a b := by simp [e₁.map_rdiv', e₂.map_rdiv']
  map_box' a := by simp [e₁.map_box', e₂.map_box']
  map_dia' a := by simp [e₁.map_dia', e₂.map_dia']

/-- Underlying forward `RDMAHom` of an `RDMAIso`. -/
def toRDMAHom (e : RDMAIso M₁ M₂) : RDMAHom M₁ M₂ :=
  let oi : M₁ ≃o M₂ := { toEquiv := e.toEquiv, map_rel_iff' := e.map_rel_iff' }
  { toFun := e.toEquiv
    map_sup' := fun a b ↦ oi.map_sup a b
    map_inf' := fun a b ↦ oi.map_inf a b
    map_top' := oi.map_top
    map_bot' := oi.map_bot
    map_one' := e.map_one'
    map_mul' := e.map_mul'
    map_ldiv' := e.map_ldiv'
    map_rdiv' := e.map_rdiv'
    map_box' := e.map_box'
    map_dia' := e.map_dia' }

end RDMAIso

/-- Bundled residuated distributive modal algebra in universe `u`. -/
structure BundledRDMA.{u} where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- RDMA structure on `carrier`. -/
  [instRDMA : RDMA carrier]

instance BundledRDMA.instRDMAInstance.{u} (M : BundledRDMA.{u}) : RDMA M.carrier := M.instRDMA

/-- Category $\mathrm{RDMA}$ of residuated distributive modal algebras and RDMA homomorphisms. -/
def RDMACat.{u} : Type (u + 1) := BundledRDMA.{u}

instance instCategoryRDMACat.{u} : Category RDMACat.{u} where
  Hom M N :=
    let _ := M.instRDMA
    let _ := N.instRDMA
    RDMAHom M.carrier N.carrier
  id M :=
    let _ := M.instRDMA
    RDMAHom.id M.carrier
  comp {M N K} f g :=
    let _ := M.instRDMA
    let _ := N.instRDMA
    let _ := K.instRDMA
    RDMAHom.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-! ### Algebraic Semantics, Varieties $\mathcal{V}_\Lambda$, and Lindenbaum–Tarski Theorem -/

namespace Formula

/-- Algebraic interpretation of a propositional formula in an RDMA `M` under an assignment
`v : P → M`. -/
def evalAlg {P M : Type*} [RDMA M] (v : P → M) : Formula P → M
  | .bot => ⊥
  | .top => ⊤
  | .one => 1
  | .var p => v p
  | .mul φ ψ => evalAlg v φ * evalAlg v ψ
  | .ldiv φ ψ => ResiduatedLatticeOps.ldiv (evalAlg v φ) (evalAlg v ψ)
  | .rdiv φ ψ => ResiduatedLatticeOps.rdiv (evalAlg v φ) (evalAlg v ψ)
  | .or φ ψ => evalAlg v φ ⊔ evalAlg v ψ
  | .and φ ψ => evalAlg v φ ⊓ evalAlg v ψ
  | .box φ => RDMAOps.box (evalAlg v φ)
  | .diamond φ => RDMAOps.dia (evalAlg v φ)

@[simp] lemma evalAlg_bot {P M : Type*} [RDMA M] (v : P → M) :
    evalAlg v (.bot : Formula P) = ⊥ := rfl
@[simp] lemma evalAlg_top {P M : Type*} [RDMA M] (v : P → M) :
    evalAlg v (.top : Formula P) = ⊤ := rfl
@[simp] lemma evalAlg_one {P M : Type*} [RDMA M] (v : P → M) :
    evalAlg v (.one : Formula P) = 1 := rfl
@[simp] lemma evalAlg_var {P M : Type*} [RDMA M] (v : P → M) (p : P) :
    evalAlg v (.var p) = v p := rfl
@[simp] lemma evalAlg_mul {P M : Type*} [RDMA M] (v : P → M) (φ ψ : Formula P) :
    evalAlg v (.mul φ ψ) = evalAlg v φ * evalAlg v ψ := rfl
@[simp] lemma evalAlg_ldiv {P M : Type*} [RDMA M] (v : P → M) (φ ψ : Formula P) :
    evalAlg v (.ldiv φ ψ) = ResiduatedLatticeOps.ldiv (evalAlg v φ) (evalAlg v ψ) := rfl
@[simp] lemma evalAlg_rdiv {P M : Type*} [RDMA M] (v : P → M) (φ ψ : Formula P) :
    evalAlg v (.rdiv φ ψ) = ResiduatedLatticeOps.rdiv (evalAlg v φ) (evalAlg v ψ) := rfl
@[simp] lemma evalAlg_or {P M : Type*} [RDMA M] (v : P → M) (φ ψ : Formula P) :
    evalAlg v (.or φ ψ) = evalAlg v φ ⊔ evalAlg v ψ := rfl
@[simp] lemma evalAlg_and {P M : Type*} [RDMA M] (v : P → M) (φ ψ : Formula P) :
    evalAlg v (.and φ ψ) = evalAlg v φ ⊓ evalAlg v ψ := rfl
@[simp] lemma evalAlg_box {P M : Type*} [RDMA M] (v : P → M) (φ : Formula P) :
    evalAlg v (.box φ) = RDMAOps.box (evalAlg v φ) := rfl
@[simp] lemma evalAlg_diamond {P M : Type*} [RDMA M] (v : P → M) (φ : Formula P) :
    evalAlg v (.diamond φ) = RDMAOps.dia (evalAlg v φ) := rfl

/-- Substitution lemma for algebraic evaluation:
`evalAlg v (φ.subst σ) = evalAlg (fun p ↦ (σ p).evalAlg v) φ`. -/
theorem evalAlg_subst {P Q M : Type*} [RDMA M] (v : Q → M) (σ : P → Formula Q)
    (φ : Formula P) :
    (φ.subst σ).evalAlg v = φ.evalAlg (fun p ↦ (σ p).evalAlg v) := by
  induction φ with
  | bot | top | one | var => rfl
  | mul φ ψ ih1 ih2 => simp [ih1, ih2]
  | ldiv φ ψ ih1 ih2 => simp [ih1, ih2]
  | rdiv φ ψ ih1 ih2 => simp [ih1, ih2]
  | or φ ψ ih1 ih2 => simp [ih1, ih2]
  | and φ ψ ih1 ih2 => simp [ih1, ih2]
  | box φ ih => simp [ih]
  | diamond φ ih => simp [ih]

/-- Naturality of algebraic evaluation along an RDMA homomorphism `h : RDMAHom M₁ M₂`. -/
theorem evalAlg_hom {P M₁ M₂ : Type*} [RDMA M₁] [RDMA M₂] (h : RDMAHom M₁ M₂)
    (v : P → M₁) (φ : Formula P) :
    h (φ.evalAlg v) = φ.evalAlg (fun p ↦ h (v p)) := by
  induction φ with
  | bot => simp
  | top => simp
  | one => simp
  | var => rfl
  | mul φ ψ ih1 ih2 => simp [ih1, ih2]
  | ldiv φ ψ ih1 ih2 => simp [ih1, ih2]
  | rdiv φ ψ ih1 ih2 => simp [ih1, ih2]
  | or φ ψ ih1 ih2 => simp [ih1, ih2]
  | and φ ψ ih1 ih2 => simp [ih1, ih2]
  | box φ ih => simp [ih]
  | diamond φ ih => simp [ih]

end Formula

/-- Validity of a sequent $\varphi \vdash \psi$ in an RDMA `M`: `M ⊨ φ ≤ ψ` iff
`φ.evalAlg v ≤ ψ.evalAlg v` for every valuation `v : P → M`. -/
def RDMA.ValidSequent {P : Type*} (M : Type*) [RDMA M] (s : Sequent P) : Prop :=
  ∀ v : P → M, s.lhs.evalAlg v ≤ s.rhs.evalAlg v

/-- Validity of a set of sequents `Λ` in an RDMA `M`. -/
def RDMA.ValidLogic {P : Type*} (M : Type*) [RDMA M] (Λ : Set (Sequent P)) : Prop :=
  ∀ s ∈ Λ, RDMA.ValidSequent M s

/-- Transfer of sequent validity along an RDMA isomorphism. -/
theorem RDMAIso.validSequent_iff {P M₁ M₂ : Type*} [RDMA M₁] [RDMA M₂] (e : RDMAIso M₁ M₂)
    (s : Sequent P) :
    RDMA.ValidSequent M₁ s ↔ RDMA.ValidSequent M₂ s := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have h1 := h (fun p ↦ e.toEquiv.symm (v p))
    have h2 := e.map_rel_iff'.mpr h1
    change e.toRDMAHom (s.lhs.evalAlg fun p ↦ e.toEquiv.symm (v p)) ≤
      e.toRDMAHom (s.rhs.evalAlg fun p ↦ e.toEquiv.symm (v p)) at h2
    rw [Formula.evalAlg_hom e.toRDMAHom, Formula.evalAlg_hom e.toRDMAHom] at h2
    simpa [RDMAIso.toRDMAHom] using h2
  · have h1 := h (fun p ↦ e.toEquiv (v p))
    have h2 : e.toRDMAHom (s.lhs.evalAlg v) ≤ e.toRDMAHom (s.rhs.evalAlg v) := by
      rw [Formula.evalAlg_hom e.toRDMAHom, Formula.evalAlg_hom e.toRDMAHom]
      exact h1
    exact e.map_rel_iff'.mp h2

/-- The set of all sequents valid in a class `V : Set BundledRDMA.{u}` of RDMAs. -/
def algClassLog.{u} {P : Type*} (V : Set BundledRDMA.{u}) : Set (Sequent P) :=
  {s : Sequent P | ∀ M ∈ V, RDMA.ValidSequent M.carrier s}

/-- Every `algClassLog V` is a substructural normal distributive modal logic. -/
theorem isSubstructuralModalLogic_algClassLog.{u} (P : Type*) (V : Set BundledRDMA.{u}) :
    IsSubstructuralModalLogic (algClassLog.{u} (P := P) V) where
  id_mem _ _ _ _ := le_rfl
  bot_mem _ _ _ _ := bot_le
  top_mem _ _ _ _ := le_top
  or_inl_mem _ _ _ _ _ := le_sup_left
  or_inr_mem _ _ _ _ _ := le_sup_right
  and_inl_mem _ _ _ _ _ := inf_le_left
  and_inr_mem _ _ _ _ _ := inf_le_right
  distrib_mem _ _ _ _ _ _ := le_of_eq (inf_sup_left _ _ _)
  mul_assoc_left_mem _ _ _ _ _ _ := (mul_assoc _ _ _).le
  mul_assoc_right_mem _ _ _ _ _ _ := (mul_assoc _ _ _).ge
  mul_one_left_mem _ _ _ _ := (mul_one _).le
  mul_one_right_mem _ _ _ _ := (mul_one _).ge
  one_mul_left_mem _ _ _ _ := (one_mul _).le
  one_mul_right_mem _ _ _ _ := (one_mul _).ge
  diamond_or_mem _ _ _ _ _ := (RDMA.dia_sup _ _).le
  diamond_bot_mem _ _ _ := RDMA.dia_bot.le
  box_and_mem _ _ _ _ _ := (RDMA.box_inf _ _).ge
  box_top_mem _ _ _ := RDMA.box_top.ge
  box_mul_mem _ _ _ _ _ := RDMA.box_mul_le _ _
  cut h1 h2 M hM v := (h1 M hM v).trans (h2 M hM v)
  subst_closed σ hs M hM v := by
    simp only [Sequent.lhs_subst, Sequent.rhs_subst, Formula.evalAlg_subst]
    exact hs M hM _
  or_elim h1 h2 M hM v := sup_le (h1 M hM v) (h2 M hM v)
  and_intro h1 h2 M hM v := le_inf (h1 M hM v) (h2 M hM v)
  ldiv_adj := ⟨fun h M hM v ↦ (ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mp (h M hM v),
    fun h M hM v ↦ (ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mpr (h M hM v)⟩
  rdiv_adj := ⟨fun h M hM v ↦ (ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mp (h M hM v),
    fun h M hM v ↦ (ResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mpr (h M hM v)⟩
  box_mono h M hM v := RDMA.box_mono (h M hM v)
  diamond_mono h M hM v := RDMA.dia_mono (h M hM v)

/-- Soundness of $\mathbf{L}_{\mathbf{K}}$ (`minimalLogic P`) in every RDMA. -/
theorem minimalLogic_valid_in_RDMA.{u} {P : Type*} (M : Type u) [RDMA M] :
    RDMA.ValidLogic M (minimalLogic P) := by
  intro s hs
  have hsub := minimalLogic_subset_of_isSubstructuralModalLogic
    (isSubstructuralModalLogic_algClassLog.{u} P ({⟨M⟩} : Set BundledRDMA.{u}))
  exact hsub hs ⟨M⟩ rfl

/-- The variety $\mathcal{V}_\Lambda$ of RDMAs validating a logic $\Lambda$ (`Rogozin.tex:352`). -/
def VarietyRDMA.{u} {P : Type*} (Λ : Set (Sequent P)) : Set BundledRDMA.{u} :=
  {M : BundledRDMA.{u} | RDMA.ValidLogic M.carrier Λ}

section LindenbaumTarski

private noncomputable def var0 (P : Type*) [Infinite P] : P :=
  (Infinite.exists_notMem_finset (∅ : Finset P)).choose

private noncomputable def var1 (P : Type*) [Infinite P] : P :=
  (Infinite.exists_notMem_finset ({var0 P} : Finset P)).choose

private lemma var0_ne_var1 (P : Type*) [Infinite P] : var0 P ≠ var1 P := by
  have h : var1 P ∉ ({var0 P} : Finset P) :=
    (Infinite.exists_notMem_finset ({var0 P} : Finset P)).choose_spec
  simp only [Finset.mem_singleton] at h
  exact Ne.symm h

private noncomputable def var2 (P : Type*) [Infinite P] : P :=
  (Infinite.exists_notMem_finset
    (Finset.cons (var0 P) {var1 P} (Finset.notMem_singleton.mpr (var0_ne_var1 P)))).choose

private lemma var0_ne_var2 (P : Type*) [Infinite P] : var0 P ≠ var2 P := by
  have h : var2 P ∉
      Finset.cons (var0 P) {var1 P} (Finset.notMem_singleton.mpr (var0_ne_var1 P)) :=
    (Infinite.exists_notMem_finset _).choose_spec
  simp only [Finset.mem_cons, Finset.mem_singleton, not_or] at h
  exact Ne.symm h.1

private lemma var1_ne_var2 (P : Type*) [Infinite P] : var1 P ≠ var2 P := by
  have h : var2 P ∉
      Finset.cons (var0 P) {var1 P} (Finset.notMem_singleton.mpr (var0_ne_var1 P)) :=
    (Infinite.exists_notMem_finset _).choose_spec
  simp only [Finset.mem_cons, Finset.mem_singleton, not_or] at h
  exact Ne.symm h.2

private noncomputable def subst2 (P : Type*) [Infinite P] (φ ψ : Formula P) (x : P) : Formula P :=
  @ite _ (x = var0 P) (Classical.propDecidable _) φ ψ

private noncomputable def subst3 (P : Type*) [Infinite P] (φ ψ θ : Formula P) (x : P) :
    Formula P :=
  @ite _ (x = var0 P) (Classical.propDecidable _) φ
    (@ite _ (x = var1 P) (Classical.propDecidable _) ψ θ)

lemma deriv_refl {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ : Formula P) : ⟨φ, φ⟩ ∈ Λ := by
  simpa using hΛ.subst_closed (fun _ : P ↦ φ) (hΛ.id_mem (var0 P))

lemma deriv_bot {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ : Formula P) : ⟨.bot, φ⟩ ∈ Λ := by
  simpa using hΛ.subst_closed (fun _ : P ↦ φ) (hΛ.bot_mem (var0 P))

lemma deriv_top {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ : Formula P) : ⟨φ, .top⟩ ∈ Λ := by
  simpa using hΛ.subst_closed (fun _ : P ↦ φ) (hΛ.top_mem (var0 P))

lemma deriv_or_inl {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ : Formula P) : ⟨φ, .or φ ψ⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst2 P φ ψ) (hΛ.or_inl_mem (var0 P) (var1 P))
  simpa [subst2, (var0_ne_var1 P).symm] using h

lemma deriv_or_inr {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ : Formula P) : ⟨ψ, .or φ ψ⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst2 P φ ψ) (hΛ.or_inr_mem (var0 P) (var1 P))
  simpa [subst2, (var0_ne_var1 P).symm] using h

lemma deriv_and_inl {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ : Formula P) : ⟨.and φ ψ, φ⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst2 P φ ψ) (hΛ.and_inl_mem (var0 P) (var1 P))
  simpa [subst2, (var0_ne_var1 P).symm] using h

lemma deriv_and_inr {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ : Formula P) : ⟨.and φ ψ, ψ⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst2 P φ ψ) (hΛ.and_inr_mem (var0 P) (var1 P))
  simpa [subst2, (var0_ne_var1 P).symm] using h

lemma deriv_distrib {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ θ : Formula P) :
    ⟨.and φ (.or ψ θ), .or (.and φ ψ) (.and φ θ)⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst3 P φ ψ θ) (hΛ.distrib_mem (var0 P) (var1 P) (var2 P))
  simpa [subst3, (var0_ne_var1 P).symm, (var0_ne_var2 P).symm,
    (var1_ne_var2 P).symm] using h

lemma deriv_mul_assoc_left {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ θ : Formula P) :
    ⟨.mul (.mul φ ψ) θ, .mul φ (.mul ψ θ)⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst3 P φ ψ θ) (hΛ.mul_assoc_left_mem (var0 P) (var1 P) (var2 P))
  simpa [subst3, (var0_ne_var1 P).symm, (var0_ne_var2 P).symm,
    (var1_ne_var2 P).symm] using h

lemma deriv_mul_assoc_right {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ θ : Formula P) :
    ⟨.mul φ (.mul ψ θ), .mul (.mul φ ψ) θ⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst3 P φ ψ θ) (hΛ.mul_assoc_right_mem (var0 P) (var1 P) (var2 P))
  simpa [subst3, (var0_ne_var1 P).symm, (var0_ne_var2 P).symm,
    (var1_ne_var2 P).symm] using h

lemma deriv_mul_one_left {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ : Formula P) : ⟨.mul φ .one, φ⟩ ∈ Λ := by
  simpa using hΛ.subst_closed (fun _ : P ↦ φ) (hΛ.mul_one_left_mem (var0 P))

lemma deriv_mul_one_right {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ : Formula P) : ⟨φ, .mul φ .one⟩ ∈ Λ := by
  simpa using hΛ.subst_closed (fun _ : P ↦ φ) (hΛ.mul_one_right_mem (var0 P))

lemma deriv_one_mul_left {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ : Formula P) : ⟨.mul .one φ, φ⟩ ∈ Λ := by
  simpa using hΛ.subst_closed (fun _ : P ↦ φ) (hΛ.one_mul_left_mem (var0 P))

lemma deriv_one_mul_right {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ : Formula P) : ⟨φ, .mul .one φ⟩ ∈ Λ := by
  simpa using hΛ.subst_closed (fun _ : P ↦ φ) (hΛ.one_mul_right_mem (var0 P))

lemma deriv_diamond_or {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ : Formula P) :
    ⟨.diamond (.or φ ψ), .or (.diamond φ) (.diamond ψ)⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst2 P φ ψ) (hΛ.diamond_or_mem (var0 P) (var1 P))
  simpa [subst2, (var0_ne_var1 P).symm] using h

lemma deriv_box_and {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ : Formula P) :
    ⟨.and (.box φ) (.box ψ), .box (.and φ ψ)⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst2 P φ ψ) (hΛ.box_and_mem (var0 P) (var1 P))
  simpa [subst2, (var0_ne_var1 P).symm] using h

lemma deriv_box_mul {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (φ ψ : Formula P) :
    ⟨.mul (.box φ) (.box ψ), .box (.mul φ ψ)⟩ ∈ Λ := by
  have h := hΛ.subst_closed (subst2 P φ ψ) (hΛ.box_mul_mem (var0 P) (var1 P))
  simpa [subst2, (var0_ne_var1 P).symm] using h

lemma deriv_and_mono {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) {φ₁ φ₂ ψ₁ ψ₂ : Formula P}
    (h₁ : ⟨φ₁, φ₂⟩ ∈ Λ) (h₂ : ⟨ψ₁, ψ₂⟩ ∈ Λ) : ⟨.and φ₁ ψ₁, .and φ₂ ψ₂⟩ ∈ Λ :=
  hΛ.and_intro (hΛ.cut (deriv_and_inl Λ hΛ φ₁ ψ₁) h₁) (hΛ.cut (deriv_and_inr Λ hΛ φ₁ ψ₁) h₂)

lemma deriv_or_mono {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) {φ₁ φ₂ ψ₁ ψ₂ : Formula P}
    (h₁ : ⟨φ₁, φ₂⟩ ∈ Λ) (h₂ : ⟨ψ₁, ψ₂⟩ ∈ Λ) : ⟨.or φ₁ ψ₁, .or φ₂ ψ₂⟩ ∈ Λ :=
  hΛ.or_elim (hΛ.cut h₁ (deriv_or_inl Λ hΛ φ₂ ψ₂)) (hΛ.cut h₂ (deriv_or_inr Λ hΛ φ₂ ψ₂))

lemma deriv_mul_mono {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) {φ₁ φ₂ ψ₁ ψ₂ : Formula P}
    (h₁ : ⟨φ₁, φ₂⟩ ∈ Λ) (h₂ : ⟨ψ₁, ψ₂⟩ ∈ Λ) : ⟨.mul φ₁ ψ₁, .mul φ₂ ψ₂⟩ ∈ Λ := by
  have hrefl := deriv_refl Λ hΛ (.mul φ₂ ψ₂)
  have hstep1 : ⟨.mul φ₁ ψ₂, .mul φ₂ ψ₂⟩ ∈ Λ :=
    hΛ.rdiv_adj.mpr (hΛ.cut h₁ (hΛ.rdiv_adj.mp hrefl))
  exact hΛ.ldiv_adj.mpr (hΛ.cut h₂ (hΛ.ldiv_adj.mp hstep1))

lemma deriv_ldiv_mono {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) {φ₁ φ₂ ψ₁ ψ₂ : Formula P}
    (hφ : ⟨φ₂, φ₁⟩ ∈ Λ) (hψ : ⟨ψ₁, ψ₂⟩ ∈ Λ) : ⟨.ldiv φ₁ ψ₁, .ldiv φ₂ ψ₂⟩ ∈ Λ := by
  have h1 : ⟨.mul φ₁ (.ldiv φ₁ ψ₁), ψ₁⟩ ∈ Λ :=
    hΛ.ldiv_adj.mpr (deriv_refl Λ hΛ (.ldiv φ₁ ψ₁))
  have h2 : ⟨.mul φ₂ (.ldiv φ₁ ψ₁), .mul φ₁ (.ldiv φ₁ ψ₁)⟩ ∈ Λ :=
    deriv_mul_mono Λ hΛ hφ (deriv_refl Λ hΛ (.ldiv φ₁ ψ₁))
  exact hΛ.ldiv_adj.mp (hΛ.cut h2 (hΛ.cut h1 hψ))

lemma deriv_rdiv_mono {P : Type*} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) {φ₁ φ₂ ψ₁ ψ₂ : Formula P}
    (hφ : ⟨φ₁, φ₂⟩ ∈ Λ) (hψ : ⟨ψ₂, ψ₁⟩ ∈ Λ) : ⟨.rdiv φ₁ ψ₁, .rdiv φ₂ ψ₂⟩ ∈ Λ := by
  have h1 : ⟨.mul (.rdiv φ₁ ψ₁) ψ₁, φ₁⟩ ∈ Λ :=
    hΛ.rdiv_adj.mpr (deriv_refl Λ hΛ (.rdiv φ₁ ψ₁))
  have h2 : ⟨.mul (.rdiv φ₁ ψ₁) ψ₂, .mul (.rdiv φ₁ ψ₁) ψ₁⟩ ∈ Λ :=
    deriv_mul_mono Λ hΛ (deriv_refl Λ hΛ (.rdiv φ₁ ψ₁)) hψ
  exact hΛ.rdiv_adj.mp (hΛ.cut h2 (hΛ.cut h1 hφ))

variable {P : Type*} [Infinite P] (Λ : Set (Sequent P)) (hΛ : IsSubstructuralModalLogic Λ)

/-- Provable equivalence relation on `Formula P` induced by a substructural modal logic `Λ`. -/
def lindenbaumSetoid : Setoid (Formula P) where
  r φ ψ := ⟨φ, ψ⟩ ∈ Λ ∧ ⟨ψ, φ⟩ ∈ Λ
  iseqv :=
    { refl := fun φ ↦ ⟨deriv_refl Λ hΛ φ, deriv_refl Λ hΛ φ⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨hΛ.cut h₁.1 h₂.1, hΛ.cut h₂.2 h₁.2⟩ }

/-- The Lindenbaum–Tarski algebra $\mathcal{R}_\Lambda$ of a substructural normal modal logic
$\Lambda$ (`Rogozin.tex:357-359`). -/
def LindenbaumRDMA : Type _ := Quotient (lindenbaumSetoid Λ hΛ)

namespace LindenbaumRDMA

/-- Quotient class constructor into `LindenbaumRDMA Λ hΛ`. -/
def mk (φ : Formula P) : LindenbaumRDMA Λ hΛ :=
  Quotient.mk (lindenbaumSetoid Λ hΛ) φ

instance : LE (LindenbaumRDMA Λ hΛ) where
  le := Quotient.lift₂ (fun φ ψ ↦ ⟨φ, ψ⟩ ∈ Λ) fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ hΛ.cut h₁.2 (hΛ.cut h h₂.1), fun h ↦ hΛ.cut h₁.1 (hΛ.cut h h₂.2)⟩

instance : PartialOrder (LindenbaumRDMA Λ hΛ) where
  le_refl := Quotient.ind fun φ ↦ deriv_refl Λ hΛ φ
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    hΛ.cut h₁ h₂
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    Quotient.sound ⟨h₁, h₂⟩

instance : Bot (LindenbaumRDMA Λ hΛ) := ⟨mk Λ hΛ .bot⟩
instance : Top (LindenbaumRDMA Λ hΛ) := ⟨mk Λ hΛ .top⟩
instance : One (LindenbaumRDMA Λ hΛ) := ⟨mk Λ hΛ .one⟩

instance : Min (LindenbaumRDMA Λ hΛ) where
  min := Quotient.lift₂ (fun φ ψ ↦ mk Λ hΛ (.and φ ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨deriv_and_mono Λ hΛ h₁.1 h₂.1, deriv_and_mono Λ hΛ h₁.2 h₂.2⟩

instance : Max (LindenbaumRDMA Λ hΛ) where
  max := Quotient.lift₂ (fun φ ψ ↦ mk Λ hΛ (.or φ ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨deriv_or_mono Λ hΛ h₁.1 h₂.1, deriv_or_mono Λ hΛ h₁.2 h₂.2⟩

instance : Mul (LindenbaumRDMA Λ hΛ) where
  mul := Quotient.lift₂ (fun φ ψ ↦ mk Λ hΛ (.mul φ ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨deriv_mul_mono Λ hΛ h₁.1 h₂.1, deriv_mul_mono Λ hΛ h₁.2 h₂.2⟩

instance : RDMA (LindenbaumRDMA Λ hΛ) where
  inf := (· ⊓ ·)
  sup := (· ⊔ ·)
  le_inf := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    hΛ.and_intro h₁ h₂
  inf_le_left := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ deriv_and_inl Λ hΛ φ ψ
  inf_le_right := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ deriv_and_inr Λ hΛ φ ψ
  sup_le := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    hΛ.or_elim h₁ h₂
  le_sup_left := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ deriv_or_inl Λ hΛ φ ψ
  le_sup_right := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ deriv_or_inr Λ hΛ φ ψ
  le_sup_inf := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ Quotient.ind fun θ ↦ by
    change ⟨.and (.or φ ψ) (.or φ θ), .or φ (.and ψ θ)⟩ ∈ Λ
    have h1 : ⟨.and (.or φ ψ) (.or φ θ),
        .or (.and (.or φ ψ) φ) (.and (.or φ ψ) θ)⟩ ∈ Λ :=
      deriv_distrib Λ hΛ (.or φ ψ) φ θ
    have h2 : ⟨.and (.or φ ψ) φ, .or φ (.and ψ θ)⟩ ∈ Λ :=
      hΛ.cut (deriv_and_inr Λ hΛ (.or φ ψ) φ) (deriv_or_inl Λ hΛ φ (.and ψ θ))
    have h3 : ⟨.and (.or φ ψ) θ, .or (.and φ θ) (.and ψ θ)⟩ ∈ Λ := by
      have hcomm : ⟨.and (.or φ ψ) θ, .and θ (.or φ ψ)⟩ ∈ Λ :=
        hΛ.and_intro (deriv_and_inr Λ hΛ (.or φ ψ) θ) (deriv_and_inl Λ hΛ (.or φ ψ) θ)
      have hdist := deriv_distrib Λ hΛ θ φ ψ
      have hswap : ⟨.or (.and θ φ) (.and θ ψ), .or (.and φ θ) (.and ψ θ)⟩ ∈ Λ :=
        deriv_or_mono Λ hΛ
          (hΛ.and_intro (deriv_and_inr Λ hΛ θ φ) (deriv_and_inl Λ hΛ θ φ))
          (hΛ.and_intro (deriv_and_inr Λ hΛ θ ψ) (deriv_and_inl Λ hΛ θ ψ))
      exact hΛ.cut hcomm (hΛ.cut hdist hswap)
    have h4 : ⟨.or (.and φ θ) (.and ψ θ), .or φ (.and ψ θ)⟩ ∈ Λ :=
      deriv_or_mono Λ hΛ (deriv_and_inl Λ hΛ φ θ) (deriv_refl Λ hΛ (.and ψ θ))
    exact hΛ.cut h1 (hΛ.or_elim h2 (hΛ.cut h3 h4))
  bot_le := Quotient.ind fun φ ↦ deriv_bot Λ hΛ φ
  le_top := Quotient.ind fun φ ↦ deriv_top Λ hΛ φ
  mul_assoc := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ Quotient.ind fun θ ↦
    Quotient.sound ⟨deriv_mul_assoc_left Λ hΛ φ ψ θ, deriv_mul_assoc_right Λ hΛ φ ψ θ⟩
  one_mul := Quotient.ind fun φ ↦
    Quotient.sound ⟨deriv_one_mul_left Λ hΛ φ, deriv_one_mul_right Λ hΛ φ⟩
  mul_one := Quotient.ind fun φ ↦
    Quotient.sound ⟨deriv_mul_one_left Λ hΛ φ, deriv_mul_one_right Λ hΛ φ⟩
  ldiv := Quotient.lift₂ (fun φ ψ ↦ mk Λ hΛ (.ldiv φ ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨deriv_ldiv_mono Λ hΛ h₁.2 h₂.1, deriv_ldiv_mono Λ hΛ h₁.1 h₂.2⟩
  rdiv := Quotient.lift₂ (fun φ ψ ↦ mk Λ hΛ (.rdiv φ ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨deriv_rdiv_mono Λ hΛ h₁.1 h₂.2, deriv_rdiv_mono Λ hΛ h₁.2 h₂.1⟩
  mul_le_iff_le_rdiv := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ ↦
    hΛ.rdiv_adj
  mul_le_iff_le_ldiv := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ ↦
    hΛ.ldiv_adj
  box := Quotient.lift (fun φ ↦ mk Λ hΛ (.box φ)) fun _ _ h ↦
    Quotient.sound ⟨hΛ.box_mono h.1, hΛ.box_mono h.2⟩
  dia := Quotient.lift (fun φ ↦ mk Λ hΛ (.diamond φ)) fun _ _ h ↦
    Quotient.sound ⟨hΛ.diamond_mono h.1, hΛ.diamond_mono h.2⟩
  box_inf := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦
    Quotient.sound ⟨hΛ.and_intro (hΛ.box_mono (deriv_and_inl Λ hΛ φ ψ))
      (hΛ.box_mono (deriv_and_inr Λ hΛ φ ψ)), deriv_box_and Λ hΛ φ ψ⟩
  box_top := Quotient.sound ⟨deriv_top Λ hΛ (.box .top), hΛ.box_top_mem⟩
  dia_sup := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦
    Quotient.sound ⟨deriv_diamond_or Λ hΛ φ ψ,
      hΛ.or_elim (hΛ.diamond_mono (deriv_or_inl Λ hΛ φ ψ))
        (hΛ.diamond_mono (deriv_or_inr Λ hΛ φ ψ))⟩
  dia_bot := Quotient.sound ⟨hΛ.diamond_bot_mem, deriv_bot Λ hΛ (.diamond .bot)⟩
  box_mul_le := Quotient.ind fun φ ↦ Quotient.ind fun ψ ↦ deriv_box_mul Λ hΛ φ ψ

/-- Canonical variable assignment `p ↦ [p]_Λ` into `LindenbaumRDMA Λ hΛ`. -/
def canonAssign (p : P) : LindenbaumRDMA Λ hΛ := mk Λ hΛ (.var p)

@[simp] lemma evalAlg_canonAssign (φ : Formula P) :
    φ.evalAlg (canonAssign Λ hΛ) = mk Λ hΛ φ := by
  induction φ with
  | bot => rfl
  | top => rfl
  | one => rfl
  | var p => rfl
  | mul φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | ldiv φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | rdiv φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | or φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | and φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | box φ ih => simp [ih]; rfl
  | diamond φ ih => simp [ih]; rfl

/-- Evaluation of `φ` at an arbitrary assignment `v : P → LindenbaumRDMA Λ hΛ` reduces to
substitution along representatives of `v`. -/
lemma evalAlg_eq_mk_subst (v : P → LindenbaumRDMA Λ hΛ) (φ : Formula P) :
    φ.evalAlg v = mk Λ hΛ (φ.subst fun p ↦ Quotient.out (v p)) := by
  induction φ with
  | bot => rfl
  | top => rfl
  | one => rfl
  | var p => exact (Quotient.out_eq (v p)).symm
  | mul φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | ldiv φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | rdiv φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | or φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | and φ ψ ih1 ih2 => simp [ih1, ih2]; rfl
  | box φ ih => simp [ih]; rfl
  | diamond φ ih => simp [ih]; rfl

end LindenbaumRDMA

/-- **Theorem `\label{linden}`** (`Rogozin.tex:356-358`): for any substructural normal modal
logic $\Lambda$, the Lindenbaum–Tarski RDMA $\mathcal{R}_\Lambda$ satisfies
$\varphi \vdash \psi \in \Lambda \iff \mathcal{R}_\Lambda \models \varphi \le \psi$. -/
theorem lindenbaum_tarski_iff (s : Sequent P) :
    s ∈ Λ ↔ RDMA.ValidSequent (LindenbaumRDMA Λ hΛ) s := by
  refine ⟨fun hs v ↦ ?_, fun hvalid ↦ ?_⟩
  · rw [LindenbaumRDMA.evalAlg_eq_mk_subst, LindenbaumRDMA.evalAlg_eq_mk_subst]
    exact hΛ.subst_closed (fun p ↦ Quotient.out (v p)) hs
  · have h := hvalid (LindenbaumRDMA.canonAssign Λ hΛ)
    rw [LindenbaumRDMA.evalAlg_canonAssign, LindenbaumRDMA.evalAlg_canonAssign] at h
    exact h

/-- `LindenbaumRDMA Λ hΛ` belongs to the variety $\mathcal{V}_\Lambda$. -/
theorem lindenbaum_validLogic : RDMA.ValidLogic (LindenbaumRDMA Λ hΛ) Λ :=
  fun s hs ↦ (lindenbaum_tarski_iff Λ hΛ s).mp hs

end LindenbaumTarski

/-- Universe-lifting of an RDMA `M : Type u` to `ULift.{v} M : Type (max u v)`. -/
instance ULift.instRDMA.{u, v} (M : Type u) [RDMA M] : RDMA (ULift.{v} M) where
  le a b := a.down ≤ b.down; lt a b := a.down < b.down
  le_refl _ := le_rfl; le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := ULift.ext (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  inf a b := ⟨a.down ⊓ b.down⟩; sup a b := ⟨a.down ⊔ b.down⟩
  le_inf _ _ _ h1 h2 := le_inf h1 h2; inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right; sup_le _ _ _ h1 h2 := sup_le h1 h2
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right
  le_sup_inf _ _ _ := le_sup_inf; bot := ⟨⊥⟩; top := ⟨⊤⟩
  bot_le _ := bot_le; le_top _ := le_top
  mul a b := ⟨a.down * b.down⟩; one := ⟨1⟩
  mul_assoc _ _ _ := ULift.ext (mul_assoc _ _ _)
  one_mul _ := ULift.ext (one_mul _); mul_one _ := ULift.ext (mul_one _)
  ldiv a b := ⟨ResiduatedLatticeOps.ldiv a.down b.down⟩
  rdiv a b := ⟨ResiduatedLatticeOps.rdiv a.down b.down⟩
  mul_le_iff_le_rdiv _ _ _ := ResiduatedLattice.mul_le_iff_le_rdiv _ _ _
  mul_le_iff_le_ldiv _ _ _ := ResiduatedLattice.mul_le_iff_le_ldiv _ _ _
  box a := ⟨RDMAOps.box a.down⟩; dia a := ⟨RDMAOps.dia a.down⟩
  box_inf _ _ := ULift.ext (RDMA.box_inf _ _); box_top := ULift.ext RDMA.box_top
  dia_sup _ _ := ULift.ext (RDMA.dia_sup _ _); dia_bot := ULift.ext RDMA.dia_bot
  box_mul_le _ _ := RDMA.box_mul_le _ _

/-- Canonical isomorphism between `ULift.{v} M` and `M`. -/
def ULift.rdmaIso.{u, v} (M : Type u) [RDMA M] : RDMAIso (ULift.{v} M) M where
  toEquiv := Equiv.ulift; map_rel_iff' := Iff.rfl
  map_one' := rfl; map_mul' _ _ := rfl; map_ldiv' _ _ := rfl; map_rdiv' _ _ := rfl
  map_box' _ := rfl; map_dia' _ := rfl

lemma validSequent_ulift_iff.{u, v} {P : Type*} (M : Type u) [RDMA M] (s : Sequent P) :
    RDMA.ValidSequent (ULift.{v} M) s ↔ RDMA.ValidSequent M s :=
  (ULift.rdmaIso.{u, v} M).validSequent_iff s

/-- Pointwise RDMA structure on an indexed direct product `∀ i : ι, M i`. -/
instance Pi.instRDMA {ι : Type*} (M : ι → Type*) [∀ i, RDMA (M i)] : RDMA (∀ i, M i) where
  mul f g i := f i * g i; one _ := 1
  npow n f i := (f i) ^ n
  npow_zero _ := funext fun _ ↦ pow_zero _
  npow_succ _ _ := funext fun _ ↦ pow_succ _ _
  mul_assoc _ _ _ := funext fun _ ↦ mul_assoc _ _ _
  one_mul _ := funext fun _ ↦ one_mul _; mul_one _ := funext fun _ ↦ mul_one _
  ldiv f g i := ResiduatedLatticeOps.ldiv (f i) (g i)
  rdiv f g i := ResiduatedLatticeOps.rdiv (f i) (g i)
  mul_le_iff_le_rdiv _ _ _ :=
    forall_congr' fun _ ↦ ResiduatedLattice.mul_le_iff_le_rdiv _ _ _
  mul_le_iff_le_ldiv _ _ _ :=
    forall_congr' fun _ ↦ ResiduatedLattice.mul_le_iff_le_ldiv _ _ _
  le_sup_inf _ _ _ _ := le_sup_inf
  box f i := RDMAOps.box (f i); dia f i := RDMAOps.dia (f i)
  box_inf _ _ := funext fun _ ↦ RDMA.box_inf _ _; box_top := funext fun _ ↦ RDMA.box_top
  dia_sup _ _ := funext fun _ ↦ RDMA.dia_sup _ _; dia_bot := funext fun _ ↦ RDMA.dia_bot
  box_mul_le _ _ _ := RDMA.box_mul_le _ _

private lemma Formula.evalAlg_pi {P ι : Type*} {M : ι → Type*} [∀ i, RDMA (M i)]
    (v : P → ∀ i, M i) (φ : Formula P) (i : ι) :
    φ.evalAlg v i = φ.evalAlg (fun p ↦ v p i) := by
  induction φ with
  | bot | top | one | var => rfl
  | mul φ ψ ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2
  | ldiv φ ψ ih1 ih2 => exact congrArg₂ ResiduatedLatticeOps.ldiv ih1 ih2
  | rdiv φ ψ ih1 ih2 => exact congrArg₂ ResiduatedLatticeOps.rdiv ih1 ih2
  | or φ ψ ih1 ih2 => exact congrArg₂ (· ⊔ ·) ih1 ih2
  | and φ ψ ih1 ih2 => exact congrArg₂ (· ⊓ ·) ih1 ih2
  | box φ ih => exact congrArg RDMAOps.box ih
  | diamond φ ih => exact congrArg RDMAOps.dia ih

private def Formula.vars {P : Type*} [DecidableEq P] : Formula P → Finset P
  | .bot | .top | .one => ∅
  | .var p => {p}
  | .mul φ ψ | .ldiv φ ψ | .rdiv φ ψ | .or φ ψ | .and φ ψ => φ.vars ∪ ψ.vars
  | .box φ | .diamond φ => φ.vars

private lemma Formula.evalAlg_congr {P M : Type*} [DecidableEq P] [RDMA M]
    {v₁ v₂ : P → M} {φ : Formula P} (h : ∀ p ∈ φ.vars, v₁ p = v₂ p) :
    φ.evalAlg v₁ = φ.evalAlg v₂ := by
  induction φ with
  | bot | top | one => rfl
  | var p => exact h p (Finset.mem_singleton_self p)
  | mul φ ψ ih1 ih2 =>
    exact congrArg₂ (· * ·) (ih1 fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (ih2 fun p hp ↦ h p (Finset.mem_union_right _ hp))
  | ldiv φ ψ ih1 ih2 =>
    exact congrArg₂ ResiduatedLatticeOps.ldiv (ih1 fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (ih2 fun p hp ↦ h p (Finset.mem_union_right _ hp))
  | rdiv φ ψ ih1 ih2 =>
    exact congrArg₂ ResiduatedLatticeOps.rdiv (ih1 fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (ih2 fun p hp ↦ h p (Finset.mem_union_right _ hp))
  | or φ ψ ih1 ih2 =>
    exact congrArg₂ (· ⊔ ·) (ih1 fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (ih2 fun p hp ↦ h p (Finset.mem_union_right _ hp))
  | and φ ψ ih1 ih2 =>
    exact congrArg₂ (· ⊓ ·) (ih1 fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (ih2 fun p hp ↦ h p (Finset.mem_union_right _ hp))
  | box φ ih => exact congrArg RDMAOps.box (ih h)
  | diamond φ ih => exact congrArg RDMAOps.dia (ih h)

/-- A class `V : Set BundledRDMA.{u}` is a **variety of RDMAs** (Birkhoff HSP closure) if it is
closed under homomorphic images (`H`), subalgebras / injective homomorphisms (`S`), and
arbitrary `Type u`-indexed direct products (`P`). -/
structure IsRDMAVariety.{u} (V : Set BundledRDMA.{u}) : Prop where
  /-- Closure under homomorphic images (`H`). -/
  closed_hom : ∀ {M N : BundledRDMA.{u}}, M ∈ V →
    (∃ f : RDMAHom M.carrier N.carrier, Function.Surjective f) → N ∈ V
  /-- Closure under subalgebras / injective homomorphisms (`S`). -/
  closed_sub : ∀ {M N : BundledRDMA.{u}}, M ∈ V →
    (∃ f : RDMAHom N.carrier M.carrier, Function.Injective f) → N ∈ V
  /-- Closure under arbitrary `Type u`-indexed direct products (`P`). -/
  closed_prod : ∀ {ι : Type u} (M : ι → BundledRDMA.{u}),
    (∀ i, M i ∈ V) → (⟨∀ i, (M i).carrier⟩ : BundledRDMA.{u}) ∈ V

/-- Every equational/sequent class `VarietyRDMA Λ` is a Birkhoff HSP variety of RDMAs. -/
theorem isRDMAVariety_varietyRDMA.{u} {P : Type*} (Λ : Set (Sequent P)) :
    IsRDMAVariety.{u} (VarietyRDMA.{u} Λ) where
  closed_hom {M N} hM hsurj s hs v := by
    obtain ⟨f, hf⟩ := hsurj
    choose g hg using hf
    have hle : s.lhs.evalAlg (g ∘ v) ≤ s.rhs.evalAlg (g ∘ v) := hM s hs (g ∘ v)
    have hmap : f (s.lhs.evalAlg (g ∘ v)) ≤ f (s.rhs.evalAlg (g ∘ v)) :=
      f.toResiduatedLatticeHom.monotone hle
    rw [Formula.evalAlg_hom f, Formula.evalAlg_hom f] at hmap
    simpa [Function.comp_def, hg] using hmap
  closed_sub {M N} hM hinj s hs v := by
    obtain ⟨f, hf⟩ := hinj
    have hle : f (s.lhs.evalAlg v) ≤ f (s.rhs.evalAlg v) := by
      rw [Formula.evalAlg_hom f, Formula.evalAlg_hom f]
      exact hM s hs (fun p ↦ f (v p))
    have hinf : f (s.lhs.evalAlg v ⊓ s.rhs.evalAlg v) = f (s.lhs.evalAlg v) := by
      rw [f.map_inf, inf_eq_left.mpr hle]
    exact inf_eq_left.mp (hf hinf)
  closed_prod M hM s hs v i := by
    rw [Formula.evalAlg_pi, Formula.evalAlg_pi]
    exact hM i s hs (fun p ↦ v p i)

/-- **Birkhoff's HSP theorem for RDMAs**: every HSP-closed class `V` of RDMAs coincides with
`VarietyRDMA (algClassLog V)`. -/
theorem varietyRDMA_algClassLog_eq.{u} {V : Set BundledRDMA.{u}} (hV : IsRDMAVariety.{u} V) :
    VarietyRDMA.{u} (algClassLog.{u} (P := ℕ) V) = V := by
  classical
  ext M
  refine ⟨fun hM ↦ ?_, fun hM s hs ↦ hs M hM⟩
  let P : Type u := M.carrier ⊕ ULift.{u} ℕ
  have : Infinite P := Infinite.of_injective (fun n : ℕ ↦ Sum.inr (ULift.up n))
    fun _ _ h ↦ ULift.up.inj (Sum.inr.inj h)
  let ΛP : Set (Sequent P) := algClassLog.{u} (P := P) V
  have hΛP : IsSubstructuralModalLogic ΛP := isSubstructuralModalLogic_algClassLog.{u} P V
  have hM_validP : RDMA.ValidLogic M.carrier ΛP := by
    intro s hs v
    let S : Finset P := s.lhs.vars ∪ s.rhs.vars
    let l : List P := S.toList
    let toNat : P → ℕ := fun p ↦ if h : ∃ n, ∃ hn : n < l.length, l[n] = p then h.choose else 0
    let s' : Sequent ℕ := s.subst (fun p ↦ .var (toNat p))
    have hs'_mem : s' ∈ algClassLog.{u} (P := ℕ) V := by
      intro N hN u
      simp only [s', Sequent.lhs_subst, Sequent.rhs_subst, Formula.evalAlg_subst,
        Formula.evalAlg_var]
      exact hs N hN (fun p ↦ u (toNat p))
    let w : ℕ → M.carrier := fun n ↦ if h : n < l.length then v l[n] else ⊥
    have hw_eq : ∀ p ∈ S, w (toNat p) = v p := by
      intro p hp
      have hex : ∃ n, ∃ hn : n < l.length, l[n] = p :=
        List.mem_iff_getElem.mp (Finset.mem_toList.mpr hp)
      obtain ⟨hlt, hget⟩ := hex.choose_spec
      simp only [toNat, dite_eq_left, hex, w, hlt, hget]
    have hval := hM s' hs'_mem w
    simp only [s', Sequent.lhs_subst, Sequent.rhs_subst, Formula.evalAlg_subst,
      Formula.evalAlg_var] at hval
    rw [Formula.evalAlg_congr (v₂ := fun p ↦ w (toNat p))
        (fun p hp ↦ (hw_eq p (Finset.mem_union_left _ hp)).symm),
      Formula.evalAlg_congr (v₂ := fun p ↦ w (toNat p))
        (fun p hp ↦ (hw_eq p (Finset.mem_union_right _ hp)).symm)]
    exact hval
  let F : Type u := LindenbaumRDMA ΛP hΛP
  let evalHom : RDMAHom F M.carrier :=
    { toFun := Quotient.lift (Formula.evalAlg (Sum.elim id fun _ ↦ (⊥ : M.carrier)))
        fun _ _ h ↦ le_antisymm (hM_validP _ h.1 _) (hM_validP _ h.2 _)
      map_sup' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_inf' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl
      map_one' := rfl
      map_mul' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_ldiv' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_rdiv' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_box' := Quotient.ind fun _ ↦ rfl
      map_dia' := Quotient.ind fun _ ↦ rfl }
  have heval_surj : Function.Surjective evalHom :=
    fun x ↦ ⟨LindenbaumRDMA.mk ΛP hΛP (.var (.inl x)), rfl⟩
  let ι : Type u := {s : Sequent P // s ∉ ΛP}
  have hex : ∀ i : ι, ∃ N : BundledRDMA.{u}, N ∈ V ∧
      ∃ v : P → N.carrier, ¬ (i.1.lhs.evalAlg v ≤ i.1.rhs.evalAlg v) := by
    intro ⟨s, hs⟩
    change ¬ ∀ N ∈ V, ∀ v : P → N.carrier, s.lhs.evalAlg v ≤ s.rhs.evalAlg v at hs
    push Not at hs
    exact hs
  choose N hNV v hv using hex
  have hProd : (⟨∀ i : ι, (N i).carrier⟩ : BundledRDMA.{u}) ∈ V := hV.closed_prod N hNV
  let embedHom : RDMAHom F (∀ i : ι, (N i).carrier) :=
    { toFun := Quotient.lift (fun φ i ↦ φ.evalAlg (v i)) fun _ _ h ↦ funext fun i ↦
        le_antisymm (h.1 (N i) (hNV i) (v i)) (h.2 (N i) (hNV i) (v i))
      map_sup' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_inf' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl
      map_one' := rfl
      map_mul' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_ldiv' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_rdiv' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl
      map_box' := Quotient.ind fun _ ↦ rfl
      map_dia' := Quotient.ind fun _ ↦ rfl }
  have hembed_inj : Function.Injective embedHom := by
    refine Quotient.ind fun φ ↦ Quotient.ind fun ψ heq ↦ Quotient.sound ⟨?_, ?_⟩
    · by_contra hnot
      have h1 : φ.evalAlg (v ⟨⟨φ, ψ⟩, hnot⟩) = ψ.evalAlg (v ⟨⟨φ, ψ⟩, hnot⟩) :=
        congrFun heq ⟨⟨φ, ψ⟩, hnot⟩
      exact hv ⟨⟨φ, ψ⟩, hnot⟩ h1.le
    · by_contra hnot
      have h1 : φ.evalAlg (v ⟨⟨ψ, φ⟩, hnot⟩) = ψ.evalAlg (v ⟨⟨ψ, φ⟩, hnot⟩) :=
        congrFun heq ⟨⟨ψ, φ⟩, hnot⟩
      exact hv ⟨⟨ψ, φ⟩, hnot⟩ h1.ge
  have hF_mem : (⟨F⟩ : BundledRDMA.{u}) ∈ V := hV.closed_sub hProd ⟨embedHom, hembed_inj⟩
  exact hV.closed_hom hF_mem ⟨evalHom, heval_surj⟩

/-- Equivalence between Birkhoff HSP varieties and equational classes of RDMAs. -/
theorem isRDMAVariety_iff_equational.{u} (V : Set BundledRDMA.{u}) :
    IsRDMAVariety.{u} V ↔
      ∃ E : Set (Formula ℕ × Formula ℕ),
        V = {M : BundledRDMA.{u} |
          ∀ e ∈ E, ∀ v : ℕ → M.carrier, e.1.evalAlg v = e.2.evalAlg v} := by
  refine ⟨fun hV ↦ ⟨{e | ∃ s ∈ algClassLog.{u} (P := ℕ) V, e = (.and s.lhs s.rhs, s.lhs)}, ?_⟩,
    ?_⟩
  · conv_lhs => rw [← varietyRDMA_algClassLog_eq hV]
    ext M
    refine ⟨fun hM e ⟨s, hs, hEq⟩ v ↦ ?_, fun hM s hs v ↦ ?_⟩
    · subst hEq
      exact inf_eq_left.mpr (hM s hs v)
    · exact inf_eq_left.mp (hM _ ⟨s, hs, rfl⟩ v)
  · rintro ⟨E, rfl⟩
    let Λ : Set (Sequent ℕ) := {s | ∃ e ∈ E, s = ⟨e.1, e.2⟩ ∨ s = ⟨e.2, e.1⟩}
    have heq : {M : BundledRDMA.{u} |
        ∀ e ∈ E, ∀ v : ℕ → M.carrier, e.1.evalAlg v = e.2.evalAlg v} = VarietyRDMA.{u} Λ := by
      ext M
      refine ⟨fun hM s ⟨e, he, hcases⟩ v ↦ ?_, fun hM e he v ↦ ?_⟩
      · rcases hcases with rfl | rfl
        · exact (hM e he v).le
        · exact (hM e he v).ge
      · exact le_antisymm (hM ⟨e.1, e.2⟩ ⟨e, he, Or.inl rfl⟩ v)
          (hM ⟨e.2, e.1⟩ ⟨e, he, Or.inr rfl⟩ v)
    rw [heq]
    exact isRDMAVariety_varietyRDMA.{u} Λ

/-- Arbitrary intersections of substructural normal modal logics are substructural normal modal
logics. -/
theorem isSubstructuralModalLogic_sInter {P : Type*} (S : Set (Set (Sequent P)))
    (hS : ∀ Λ ∈ S, IsSubstructuralModalLogic Λ) : IsSubstructuralModalLogic (⋂₀ S) where
  id_mem p Λ hΛ := (hS Λ hΛ).id_mem p
  bot_mem p Λ hΛ := (hS Λ hΛ).bot_mem p
  top_mem p Λ hΛ := (hS Λ hΛ).top_mem p
  or_inl_mem p q Λ hΛ := (hS Λ hΛ).or_inl_mem p q
  or_inr_mem p q Λ hΛ := (hS Λ hΛ).or_inr_mem p q
  and_inl_mem p q Λ hΛ := (hS Λ hΛ).and_inl_mem p q
  and_inr_mem p q Λ hΛ := (hS Λ hΛ).and_inr_mem p q
  distrib_mem p q r Λ hΛ := (hS Λ hΛ).distrib_mem p q r
  mul_assoc_left_mem p q r Λ hΛ := (hS Λ hΛ).mul_assoc_left_mem p q r
  mul_assoc_right_mem p q r Λ hΛ := (hS Λ hΛ).mul_assoc_right_mem p q r
  mul_one_left_mem p Λ hΛ := (hS Λ hΛ).mul_one_left_mem p
  mul_one_right_mem p Λ hΛ := (hS Λ hΛ).mul_one_right_mem p
  one_mul_left_mem p Λ hΛ := (hS Λ hΛ).one_mul_left_mem p
  one_mul_right_mem p Λ hΛ := (hS Λ hΛ).one_mul_right_mem p
  diamond_or_mem p q Λ hΛ := (hS Λ hΛ).diamond_or_mem p q
  diamond_bot_mem Λ hΛ := (hS Λ hΛ).diamond_bot_mem
  box_and_mem p q Λ hΛ := (hS Λ hΛ).box_and_mem p q
  box_top_mem Λ hΛ := (hS Λ hΛ).box_top_mem
  box_mul_mem p q Λ hΛ := (hS Λ hΛ).box_mul_mem p q
  cut h1 h2 Λ hΛ := (hS Λ hΛ).cut (h1 Λ hΛ) (h2 Λ hΛ)
  subst_closed σ hs Λ hΛ := (hS Λ hΛ).subst_closed σ (hs Λ hΛ)
  or_elim h1 h2 Λ hΛ := (hS Λ hΛ).or_elim (h1 Λ hΛ) (h2 Λ hΛ)
  and_intro h1 h2 Λ hΛ := (hS Λ hΛ).and_intro (h1 Λ hΛ) (h2 Λ hΛ)
  ldiv_adj := ⟨fun h Λ hΛ ↦ (hS Λ hΛ).ldiv_adj.mp (h Λ hΛ),
    fun h Λ hΛ ↦ (hS Λ hΛ).ldiv_adj.mpr (h Λ hΛ)⟩
  rdiv_adj := ⟨fun h Λ hΛ ↦ (hS Λ hΛ).rdiv_adj.mp (h Λ hΛ),
    fun h Λ hΛ ↦ (hS Λ hΛ).rdiv_adj.mpr (h Λ hΛ)⟩
  box_mono h Λ hΛ := (hS Λ hΛ).box_mono (h Λ hΛ)
  diamond_mono h Λ hΛ := (hS Λ hΛ).diamond_mono (h Λ hΛ)

/-- Arbitrary intersections of RDMA varieties are RDMA varieties. -/
theorem isRDMAVariety_sInter.{u} (S : Set (Set BundledRDMA.{u}))
    (hS : ∀ V ∈ S, IsRDMAVariety.{u} V) : IsRDMAVariety.{u} (⋂₀ S) where
  closed_hom hM hsurj V hV := (hS V hV).closed_hom (hM V hV) hsurj
  closed_sub hM hinj V hV := (hS V hV).closed_sub (hM V hV) hinj
  closed_prod M hM V hV := (hS V hV).closed_prod M (fun i ↦ hM i V hV)

/-- Complete lattice structure on substructural normal distributive modal logics ordered by
inclusion. -/
noncomputable instance instInfSetSubstructuralModalLogic (P : Type*) :
    InfSet {Λ : Set (Sequent P) // IsSubstructuralModalLogic Λ} where
  sInf S := ⟨⋂₀ (Subtype.val '' S),
    isSubstructuralModalLogic_sInter _ (fun _ ⟨Λ, _, hEq⟩ ↦ hEq ▸ Λ.2)⟩

noncomputable instance instCompleteLatticeSubstructuralModalLogic (P : Type*) :
    CompleteLattice {Λ : Set (Sequent P) // IsSubstructuralModalLogic Λ} :=
  completeLatticeOfInf {Λ : Set (Sequent P) // IsSubstructuralModalLogic Λ}
    fun _ ↦ ⟨fun _ hΛ ↦ Set.sInter_subset_of_mem ⟨_, hΛ, rfl⟩,
      fun _ hlb ↦ Set.subset_sInter fun _ ⟨_, hΛ, hEq⟩ ↦ hEq ▸ hlb hΛ⟩

/-- Complete lattice structure on Birkhoff HSP varieties of RDMAs ordered by inclusion. -/
noncomputable instance instInfSetRDMAVariety.{u} :
    InfSet {V : Set BundledRDMA.{u} // IsRDMAVariety.{u} V} where
  sInf S := ⟨⋂₀ (Subtype.val '' S),
    isRDMAVariety_sInter.{u} _ (fun _ ⟨V, _, hEq⟩ ↦ hEq ▸ V.2)⟩

noncomputable instance instCompleteLatticeRDMAVariety.{u} :
    CompleteLattice {V : Set BundledRDMA.{u} // IsRDMAVariety.{u} V} :=
  completeLatticeOfInf {V : Set BundledRDMA.{u} // IsRDMAVariety.{u} V}
    fun _ ↦ ⟨fun _ hV ↦ Set.sInter_subset_of_mem ⟨_, hV, rfl⟩,
      fun _ hlb ↦ Set.subset_sInter fun _ ⟨_, hV, hEq⟩ ↦ hEq ▸ hlb hV⟩

/-- **Lemma 3.6** (`Rogozin.tex:363-365`): the map $\Lambda \mapsto \mathcal{V}_\Lambda$ is a
complete lattice dual isomorphism between the lattice of substructural normal distributive modal
logics (over countable variables `ℕ`) and the lattice of Birkhoff HSP varieties of RDMAs. -/
def logicVarietyOrderIso.{u} :
    {Λ : Set (Sequent ℕ) // IsSubstructuralModalLogic Λ} ≃o
      {V : Set BundledRDMA.{u} // IsRDMAVariety.{u} V}ᵒᵈ where
  toFun Λ := OrderDual.toDual ⟨VarietyRDMA.{u} Λ.1, isRDMAVariety_varietyRDMA.{u} Λ.1⟩
  invFun V :=
    ⟨algClassLog.{u} (P := ℕ) (OrderDual.ofDual V).1,
      isSubstructuralModalLogic_algClassLog.{u} ℕ (OrderDual.ofDual V).1⟩
  left_inv Λ := by
    ext s
    change s ∈ algClassLog.{u} (P := ℕ) (VarietyRDMA.{u} Λ.1) ↔ s ∈ Λ.1
    refine ⟨fun hs ↦ ?_, fun hs M hM ↦ hM s hs⟩
    rw [lindenbaum_tarski_iff Λ.1 Λ.2 s]
    rw [← validSequent_ulift_iff.{0, u} (LindenbaumRDMA Λ.1 Λ.2) s]
    exact hs ⟨ULift.{u} (LindenbaumRDMA Λ.1 Λ.2)⟩
      (fun t ht ↦ (validSequent_ulift_iff.{0, u} _ t).mpr (lindenbaum_validLogic Λ.1 Λ.2 t ht))
  right_inv V := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    exact varietyRDMA_algClassLog_eq.{u} (OrderDual.ofDual V).2
  map_rel_iff' {Λ₁ Λ₂} := by
    refine ⟨fun hsub s hs₁ ↦ ?_, fun hsub M hM s hs₁ ↦ hM s (hsub hs₁)⟩
    rw [lindenbaum_tarski_iff Λ₂.1 Λ₂.2 s]
    rw [← validSequent_ulift_iff.{0, u} (LindenbaumRDMA Λ₂.1 Λ₂.2) s]
    have hM : (⟨ULift.{u} (LindenbaumRDMA Λ₂.1 Λ₂.2)⟩ : BundledRDMA.{u}) ∈
        VarietyRDMA.{u} Λ₁.1 :=
      hsub (fun t ht ↦
        (validSequent_ulift_iff.{0, u} _ t).mpr (lindenbaum_validLogic Λ₂.1 Λ₂.2 t ht))
    exact hM s hs₁

end Papers.arxiv_2003_09975
