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

public import Papers.arxiv_2003_09975.DiscreteCompleteness

/-!
# Categorical Dual Equivalence and Kripke Completeness

Formalizes the second half of Section 4 (`Rogozin.tex:507-533`) of Daniel Rogozin,
*"The Distributive Full Lambek Calculus with Modal Operators"*:
- **Theorem `\label{discrete}` item 3** (`Rogozin.tex:507-512`): contravariant functors
  $(.)_+ : \mathrm{pDRMA}^{\mathrm{op}} \rightleftarrows \mathrm{KF} : (.)^+$ and the categorical
  dual equivalence $\mathrm{pDRMA}^{\mathrm{op}} \simeq \mathrm{KF}$;
- **Theorem `\label{complete}`** (`Rogozin.tex:516-528`): Kripke completeness of every canonical
  substructural distributive modal logic $\Lambda$;
- **Corollary `\label{completeK}`** (`Rogozin.tex:531-533`): Kripke completeness of the minimal
  normal substructural distributive modal logic $\mathbf{L}_{\mathbf{K}}$.
-/

@[expose] public section

namespace Papers.arxiv_2003_09975

open OrderDual CategoryTheory

/-! ### Category of Kripke Frames and Dual Equivalence (`Theorem \label{discrete}` item 3) -/

universe u

/-- Category $\mathrm{KF}$ of ternary Kripke frames and bounded morphisms
(`Rogozin.tex:507-512`). -/
def KripkeFrameCat : Type (u + 1) := BundledKripkeFrame.{u}

/-- Every bounded morphism is monotone. -/
lemma BoundedMorphism.monotone {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    (f : BoundedMorphism F₁ F₂) : Monotone f := by
  intro a b hab
  obtain ⟨o, ho, hrel⟩ := (F₁.le_iff_exists_unit_rel_right a b).mp hab
  refine (F₂.le_iff_exists_unit_rel_right (f a) (f b)).mpr ⟨f o, ?_, f.map_rel hrel⟩
  change o ∈ f.toFun ⁻¹' F₂.unitSet
  rw [f.preimage_unitSet]
  exact ho

/-- Identity bounded morphism on a ternary Kripke frame. -/
def BoundedMorphism.id {W : Type*} [PartialOrder W] (F : TernaryKripkeFrame W) :
    BoundedMorphism F F where
  toFun x := x
  map_rel h := h
  lift_rel_first h := ⟨_, _, le_rfl, le_rfl, h⟩
  lift_rel_second h := ⟨_, _, le_rfl, le_rfl, h⟩
  lift_rel_third h := ⟨_, _, le_rfl, le_rfl, h⟩
  map_boxRel h := h
  lift_boxRel h := ⟨_, h, le_rfl⟩
  map_diamondRel h := h
  lift_diamondRel h := ⟨_, h, le_rfl⟩
  preimage_unitSet := rfl

/-- Composition of bounded morphisms of ternary Kripke frames. -/
def BoundedMorphism.comp {W₁ W₂ W₃ : Type*} [PartialOrder W₁] [PartialOrder W₂] [PartialOrder W₃]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂} {F₃ : TernaryKripkeFrame W₃}
    (g : BoundedMorphism F₂ F₃) (f : BoundedMorphism F₁ F₂) :
    BoundedMorphism F₁ F₃ where
  toFun x := g (f x)
  map_rel h := g.map_rel (f.map_rel h)
  lift_rel_first h := by
    obtain ⟨v₂, w₂, hv₂, hw₂, hrel₂⟩ := g.lift_rel_first h
    obtain ⟨v₁, w₁, hv₁, hw₁, hrel₁⟩ := f.lift_rel_first hrel₂
    exact ⟨v₁, w₁, hv₂.trans (g.monotone hv₁), (g.monotone hw₁).trans hw₂, hrel₁⟩
  lift_rel_second h := by
    obtain ⟨u₂, w₂, hu₂, hw₂, hrel₂⟩ := g.lift_rel_second h
    obtain ⟨u₁, w₁, hu₁, hw₁, hrel₁⟩ := f.lift_rel_second hrel₂
    exact ⟨u₁, w₁, hu₂.trans (g.monotone hu₁), (g.monotone hw₁).trans hw₂, hrel₁⟩
  lift_rel_third h := by
    obtain ⟨u₂, v₂, hu₂, hv₂, hrel₂⟩ := g.lift_rel_third h
    obtain ⟨u₁, v₁, hu₁, hv₁, hrel₁⟩ := f.lift_rel_third hrel₂
    exact ⟨u₁, v₁, hu₂.trans (g.monotone hu₁), hv₂.trans (g.monotone hv₁), hrel₁⟩
  map_boxRel h := g.map_boxRel (f.map_boxRel h)
  lift_boxRel h := by
    obtain ⟨y₂, hy₂, hle₂⟩ := g.lift_boxRel h
    obtain ⟨y₁, hy₁, hle₁⟩ := f.lift_boxRel hy₂
    exact ⟨y₁, hy₁, (g.monotone hle₁).trans hle₂⟩
  map_diamondRel h := g.map_diamondRel (f.map_diamondRel h)
  lift_diamondRel h := by
    obtain ⟨y₂, hy₂, hle₂⟩ := g.lift_diamondRel h
    obtain ⟨y₁, hy₁, hle₁⟩ := f.lift_diamondRel hy₂
    exact ⟨y₁, hy₁, hle₂.trans (g.monotone hle₁)⟩
  preimage_unitSet := by
    change f.toFun ⁻¹' (g.toFun ⁻¹' F₃.unitSet) = F₁.unitSet
    rw [g.preimage_unitSet, f.preimage_unitSet]

instance instCategoryKripkeFrameCat : Category KripkeFrameCat.{u} where
  Hom F₁ F₂ :=
    let _ := F₁.ord
    let _ := F₂.ord
    BoundedMorphism F₁.frame F₂.frame
  id F :=
    let _ := F.ord
    BoundedMorphism.id F.frame
  comp {F₁ F₂ F₃} f g :=
    let _ := F₁.ord
    let _ := F₂.ord
    let _ := F₃.ord
    BoundedMorphism.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Preimage map $f^+ : \mathcal{F}_2^+ \to \mathcal{F}_1^+$ induced by a bounded morphism
$f : \mathcal{F}_1 \to \mathcal{F}_2$ (`Rogozin.tex:511`). -/
noncomputable def complexHomOfBoundedMorphism {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    (f : BoundedMorphism F₁ F₂) :
    let _ := ComplexUpSet.complexRDMA F₂
    let _ := ComplexUpSet.complexRDMA F₁
    PerfectRDMAHom (ComplexUpSet W₂) (ComplexUpSet W₁) :=
  let _ := ComplexUpSet.complexRDMA F₂
  let _ := ComplexUpSet.complexRDMA F₁
  { toFun := fun A ↦ ⟨f.toFun ⁻¹' (A : Set W₂), fun _ _ hle hu ↦ A.isUpperSet (f.monotone hle) hu⟩
    map_sSup' := fun S ↦ by
      ext x
      change f.toFun x ∈ (sSup S : ComplexUpSet W₂) ↔
        x ∈ (sSup ((fun A : ComplexUpSet W₂ ↦
          (⟨f.toFun ⁻¹' (A : Set W₂), fun _ _ hle hu ↦ A.isUpperSet (f.monotone hle) hu⟩ :
            ComplexUpSet W₁)) '' S) : ComplexUpSet W₁)
      simp only [ComplexUpSet.mem_sSup_iff, Set.mem_image]
      exact ⟨fun ⟨A, hAS, hfx⟩ ↦ ⟨⟨f.toFun ⁻¹' A, _⟩, ⟨A, hAS, rfl⟩, hfx⟩,
        fun ⟨_, ⟨A, hAS, rfl⟩, hfx⟩ ↦ ⟨A, hAS, hfx⟩⟩
    map_sInf' := fun S ↦ by
      ext x
      change f.toFun x ∈ (sInf S : ComplexUpSet W₂) ↔
        x ∈ (sInf ((fun A : ComplexUpSet W₂ ↦
          (⟨f.toFun ⁻¹' (A : Set W₂), fun _ _ hle hu ↦ A.isUpperSet (f.monotone hle) hu⟩ :
            ComplexUpSet W₁)) '' S) : ComplexUpSet W₁)
      simp only [ComplexUpSet.mem_sInf_iff, Set.mem_image]
      exact ⟨fun h _ ⟨A, hAS, hEq⟩ ↦ hEq ▸ h A hAS,
        fun h A hAS ↦ @h
          ⟨f.toFun ⁻¹' (A : Set W₂), fun _ _ hle hu ↦ A.isUpperSet (f.monotone hle) hu⟩
          ⟨A, hAS, rfl⟩⟩
    map_one' := by
      ext x
      change x ∈ f.toFun ⁻¹' F₂.unitSet ↔ x ∈ F₁.unitSet
      rw [f.preimage_unitSet]
    map_mul' := fun A B ↦ by
      ext w
      change (∃ u' ∈ A, ∃ v' ∈ B, F₂.rel u' v' (f w)) ↔
        (∃ u : W₁, f u ∈ A ∧ ∃ v : W₁, f v ∈ B ∧ F₁.rel u v w)
      refine ⟨?_, ?_⟩
      · rintro ⟨u', hu', v', hv', hrel⟩
        obtain ⟨u, v, huu', hvv', hrel₁⟩ := f.lift_rel_third hrel
        exact ⟨u, A.isUpperSet huu' hu', v, B.isUpperSet hvv' hv', hrel₁⟩
      · rintro ⟨u, hu, v, hv, hrel⟩
        exact ⟨f u, hu, f v, hv, f.map_rel hrel⟩
    map_ldiv' := fun A B ↦ by
      ext w
      change (∀ u' v' : W₂, F₂.rel u' (f w) v' → u' ∈ A → v' ∈ B) ↔
        (∀ u v : W₁, F₁.rel u w v → f u ∈ A → f v ∈ B)
      refine ⟨fun h u v hrel hu ↦ h (f u) (f v) (f.map_rel hrel) hu, fun h u' v' hrel hu' ↦ ?_⟩
      obtain ⟨u, v, huu', hvv', hrel₁⟩ := f.lift_rel_second hrel
      exact B.isUpperSet hvv' (h u v hrel₁ (A.isUpperSet huu' hu'))
    map_rdiv' := fun B A ↦ by
      ext w
      change (∀ u' v' : W₂, F₂.rel (f w) u' v' → u' ∈ A → v' ∈ B) ↔
        (∀ u v : W₁, F₁.rel w u v → f u ∈ A → f v ∈ B)
      refine ⟨fun h u v hrel hu ↦ h (f u) (f v) (f.map_rel hrel) hu, fun h u' v' hrel hu' ↦ ?_⟩
      obtain ⟨u, v, huu', hvv', hrel₁⟩ := f.lift_rel_first hrel
      exact B.isUpperSet hvv' (h u v hrel₁ (A.isUpperSet huu' hu'))
    map_box' := fun A ↦ by
      ext x
      change (∀ y' : W₂, F₂.boxRel (f x) y' → y' ∈ A) ↔
        (∀ y : W₁, F₁.boxRel x y → f y ∈ A)
      refine ⟨fun h y hbox ↦ h (f y) (f.map_boxRel hbox), fun h y' hbox ↦ ?_⟩
      obtain ⟨y, hybox, hle⟩ := f.lift_boxRel hbox
      exact A.isUpperSet hle (h y hybox)
    map_dia' := fun A ↦ by
      ext x
      change (∃ y' : W₂, F₂.diamondRel (f x) y' ∧ y' ∈ A) ↔
        (∃ y : W₁, F₁.diamondRel x y ∧ f y ∈ A)
      refine ⟨?_, fun ⟨y, hydia, hyA⟩ ↦ ⟨f y, f.map_diamondRel hydia, hyA⟩⟩
      rintro ⟨y', hdia, hy'A⟩
      obtain ⟨y, hydia, hle⟩ := f.lift_diamondRel hdia
      exact ⟨y, hydia, A.isUpperSet hle hy'A⟩ }

/-- Left adjoint $h^\flat(y) = \bigwedge \{ x \in M_1 \mid y \le h(x) \}$ of a complete lattice
homomorphism $h : M_1 \to M_2$, mapping $J^\infty(M_2)$ into $J^\infty(M_1)$. -/
noncomputable def leftAdjointCompleteHom {M₁ M₂ : Type*} [IsPerfectRDMA M₁]
    [IsPerfectRDMA M₂] (h : PerfectRDMAHom M₁ M₂) (y : M₂) : M₁ :=
  sInf {x : M₁ | y ≤ h x}

lemma leftAdjointCompleteHom_le_iff {M₁ M₂ : Type*} [IsPerfectRDMA M₁]
    [IsPerfectRDMA M₂] (h : PerfectRDMAHom M₁ M₂) (y : M₂) (a : M₁) :
    leftAdjointCompleteHom h y ≤ a ↔ y ≤ h a := by
  refine ⟨fun hle ↦ ?_, fun hya ↦ sInf_le hya⟩
  have h1 : y ≤ h (leftAdjointCompleteHom h y) := by
    dsimp only [leftAdjointCompleteHom]
    rw [h.map_sInf]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  exact h1.trans (h.monotone hle)

lemma completeSupIrred_leftAdjointCompleteHom {M₁ M₂ : Type*} [IsPerfectRDMA M₁]
    [IsPerfectRDMA M₂] (h : PerfectRDMAHom M₁ M₂) {y : M₂} (hy : CompleteSupIrred y) :
    CompleteSupIrred (leftAdjointCompleteHom h y) := by
  intro S hS
  have hy_le : y ≤ h (sSup S) :=
    (leftAdjointCompleteHom_le_iff h y (sSup S)).mp (hS ▸ le_rfl)
  rw [h.map_sSup] at hy_le
  obtain ⟨_, ⟨x, hxS, rfl⟩, hyx⟩ := (completeSupPrime_of_completeSupIrred hy) _ hy_le
  have hle : leftAdjointCompleteHom h y ≤ x := (leftAdjointCompleteHom_le_iff h y x).mpr hyx
  exact le_antisymm hle (hS ▸ le_sSup hxS) ▸ hxS

/-- Dual bounded morphism $h_+ : \mathcal{M}_{2+} \to \mathcal{M}_{1+}$ induced by a perfect
RDMA homomorphism $h : \mathcal{M}_1 \to \mathcal{M}_2$ (`Rogozin.tex:511`). -/
noncomputable def dualBoundedMorphismOfHom {M₁ M₂ : Type*} [IsPerfectRDMA M₁] [IsPerfectRDMA M₂]
    (h : PerfectRDMAHom M₁ M₂) :
    BoundedMorphism (dualModalFrame M₂) (dualModalFrame M₁) where
  toFun y := toDual ⟨leftAdjointCompleteHom h (ofDual y).1,
    completeSupIrred_leftAdjointCompleteHom h (ofDual y).2⟩
  map_rel {u v w} hrel := by
    change leftAdjointCompleteHom h (ofDual w).1 ≤
      leftAdjointCompleteHom h (ofDual u).1 * leftAdjointCompleteHom h (ofDual v).1
    rw [leftAdjointCompleteHom_le_iff, h.map_mul]
    have hu : (ofDual u).1 ≤ h (leftAdjointCompleteHom h (ofDual u).1) :=
      (leftAdjointCompleteHom_le_iff h _ _).mp le_rfl
    have hv : (ofDual v).1 ≤ h (leftAdjointCompleteHom h (ofDual v).1) :=
      (leftAdjointCompleteHom_le_iff h _ _).mp le_rfl
    exact hrel.trans (IsPerfectDistribResiduatedLattice.mul_mono hu hv)
  lift_rel_first {u v' w'} hrel := by
    have hrel' : (ofDual w').1 ≤ leftAdjointCompleteHom h (ofDual u).1 * (ofDual v').1 := hrel
    have hnot_rdiv : ¬ ((ofDual u).1 * h (ofDual v').1 ≤ h (kappaFun (ofDual w').1)) := by
      intro hle
      have h1 : (ofDual u).1 ≤ h (IsPerfectDistribResiduatedLattice.rdiv
          (kappaFun (ofDual w').1) (ofDual v').1) := by
        rw [h.map_rdiv]
        exact (IsPerfectDistribResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mp hle
      have h2 : leftAdjointCompleteHom h (ofDual u).1 * (ofDual v').1 ≤ kappaFun (ofDual w').1 :=
        (IsPerfectDistribResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mpr
          ((leftAdjointCompleteHom_le_iff h _ _).mpr h1)
      exact ((le_kappaFun_iff (ofDual w').2 _).mp (hrel'.trans h2)) le_rfl
    have hex_v : ∃ v : {x : M₂ // CompleteSupIrred x}, v.1 ≤ h (ofDual v').1 ∧
        ¬ ((ofDual u).1 * v.1 ≤ h (kappaFun (ofDual w').1)) := by
      by_contra hall
      push Not at hall
      apply hnot_rdiv
      rw [eq_sSup_completeSupIrred (h (ofDual v').1),
        IsPerfectDistribResiduatedLattice.mul_sSup]
      refine sSup_le ?_
      rintro _ ⟨v, ⟨hvirr, hv⟩, rfl⟩
      exact hall ⟨v, hvirr⟩ hv
    obtain ⟨v, hv, huv_not⟩ := hex_v
    have hex_w : ∃ w : {x : M₂ // CompleteSupIrred x}, w.1 ≤ (ofDual u).1 * v.1 ∧
        ¬ (w.1 ≤ h (kappaFun (ofDual w').1)) := by
      by_contra hall
      push Not at hall
      apply huv_not
      rw [eq_sSup_completeSupIrred ((ofDual u).1 * v.1)]
      refine sSup_le ?_
      rintro w ⟨hwirr, hw⟩
      exact hall ⟨w, hwirr⟩ hw
    obtain ⟨w, hw, hw_not⟩ := hex_w
    have hw'_le : (ofDual w').1 ≤ leftAdjointCompleteHom h w.1 := by
      refine le_sInf fun x hx ↦ ?_
      by_contra hnot_x
      exact hw_not (hx.trans (h.monotone ((le_kappaFun_iff (ofDual w').2 x).mpr hnot_x)))
    exact ⟨toDual v, toDual w, (leftAdjointCompleteHom_le_iff h _ _).mpr hv, hw'_le, hw⟩
  lift_rel_second {u' w' v} hrel := by
    have hrel' : (ofDual w').1 ≤ (ofDual u').1 * leftAdjointCompleteHom h (ofDual v).1 := hrel
    have hnot_ldiv : ¬ (h (ofDual u').1 * (ofDual v).1 ≤ h (kappaFun (ofDual w').1)) := by
      intro hle
      have h1 : (ofDual v).1 ≤ h (IsPerfectDistribResiduatedLattice.ldiv
          (ofDual u').1 (kappaFun (ofDual w').1)) := by
        rw [h.map_ldiv]
        exact (IsPerfectDistribResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mp hle
      have h2 : (ofDual u').1 * leftAdjointCompleteHom h (ofDual v).1 ≤ kappaFun (ofDual w').1 :=
        (IsPerfectDistribResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mpr
          ((leftAdjointCompleteHom_le_iff h _ _).mpr h1)
      exact ((le_kappaFun_iff (ofDual w').2 _).mp (hrel'.trans h2)) le_rfl
    have hex_u : ∃ u : {x : M₂ // CompleteSupIrred x}, u.1 ≤ h (ofDual u').1 ∧
        ¬ (u.1 * (ofDual v).1 ≤ h (kappaFun (ofDual w').1)) := by
      by_contra hall
      push Not at hall
      apply hnot_ldiv
      rw [eq_sSup_completeSupIrred (h (ofDual u').1),
        IsPerfectDistribResiduatedLattice.sSup_mul]
      refine sSup_le ?_
      rintro _ ⟨u, ⟨huirr, hu⟩, rfl⟩
      exact hall ⟨u, huirr⟩ hu
    obtain ⟨u, hu, huv_not⟩ := hex_u
    have hex_w : ∃ w : {x : M₂ // CompleteSupIrred x}, w.1 ≤ u.1 * (ofDual v).1 ∧
        ¬ (w.1 ≤ h (kappaFun (ofDual w').1)) := by
      by_contra hall
      push Not at hall
      apply huv_not
      rw [eq_sSup_completeSupIrred (u.1 * (ofDual v).1)]
      refine sSup_le ?_
      rintro w ⟨hwirr, hw⟩
      exact hall ⟨w, hwirr⟩ hw
    obtain ⟨w, hw, hw_not⟩ := hex_w
    have hw'_le : (ofDual w').1 ≤ leftAdjointCompleteHom h w.1 := by
      refine le_sInf fun x hx ↦ ?_
      by_contra hnot_x
      exact hw_not (hx.trans (h.monotone ((le_kappaFun_iff (ofDual w').2 x).mpr hnot_x)))
    exact ⟨toDual u, toDual w, (leftAdjointCompleteHom_le_iff h _ _).mpr hu, hw'_le, hw⟩
  lift_rel_third {u' v' w} hrel := by
    have hsub : (ofDual w).1 ≤ h (ofDual u').1 * h (ofDual v').1 := by
      rw [← h.map_mul]
      exact (leftAdjointCompleteHom_le_iff h _ _).mp hrel
    rw [eq_sSup_completeSupIrred (h (ofDual u').1),
      IsPerfectDistribResiduatedLattice.sSup_mul] at hsub
    obtain ⟨_, ⟨u, ⟨huirr, hu⟩, rfl⟩, hsub2⟩ :=
      (completeSupPrime_of_completeSupIrred (ofDual w).2) _ hsub
    dsimp only at hsub2
    rw [eq_sSup_completeSupIrred (h (ofDual v').1),
      IsPerfectDistribResiduatedLattice.mul_sSup] at hsub2
    obtain ⟨_, ⟨v, ⟨hvirr, hv⟩, rfl⟩, hwuv⟩ :=
      (completeSupPrime_of_completeSupIrred (ofDual w).2) _ hsub2
    exact ⟨toDual ⟨u, huirr⟩, toDual ⟨v, hvirr⟩,
      (leftAdjointCompleteHom_le_iff h _ _).mpr hu,
      (leftAdjointCompleteHom_le_iff h _ _).mpr hv, hwuv⟩
  map_boxRel {x y} hbox := by
    change IsPerfectRDMA.box (kappaFun (leftAdjointCompleteHom h (ofDual y).1)) ≤
      kappaFun (leftAdjointCompleteHom h (ofDual x).1)
    by_contra hnot
    have h1 : leftAdjointCompleteHom h (ofDual x).1 ≤
        IsPerfectRDMA.box (kappaFun (leftAdjointCompleteHom h (ofDual y).1)) :=
      Classical.not_not.mp fun hnot_u ↦
        hnot ((le_kappaFun_iff (completeSupIrred_leftAdjointCompleteHom h (ofDual x).2) _).mpr
          hnot_u)
    rw [leftAdjointCompleteHom_le_iff, h.map_box] at h1
    have h3 : h (kappaFun (leftAdjointCompleteHom h (ofDual y).1)) ≤ kappaFun (ofDual y).1 := by
      by_contra hnot3
      have hy_le : (ofDual y).1 ≤ h (kappaFun (leftAdjointCompleteHom h (ofDual y).1)) :=
        Classical.not_not.mp fun hnot_y ↦
          hnot3 ((le_kappaFun_iff (ofDual y).2 _).mpr hnot_y)
      have hadj : leftAdjointCompleteHom h (ofDual y).1 ≤
          kappaFun (leftAdjointCompleteHom h (ofDual y).1) :=
        (leftAdjointCompleteHom_le_iff h _ _).mpr hy_le
      exact ((le_kappaFun_iff (completeSupIrred_leftAdjointCompleteHom h (ofDual y).2) _).mp
        hadj) le_rfl
    have hbox_le : IsPerfectRDMA.box (h (kappaFun (leftAdjointCompleteHom h (ofDual y).1))) ≤
        kappaFun (ofDual x).1 :=
      (IsPerfectRDMA.box_mono h3).trans hbox
    exact ((le_kappaFun_iff (ofDual x).2 _).mp hbox_le) h1
  lift_boxRel {x y'} hbox := by
    change IsPerfectRDMA.box (kappaFun (ofDual y').1) ≤
      kappaFun (leftAdjointCompleteHom h (ofDual x).1) at hbox
    have hnot_box : ¬ (leftAdjointCompleteHom h (ofDual x).1 ≤
        IsPerfectRDMA.box (kappaFun (ofDual y').1)) :=
      fun hle ↦ ((le_kappaFun_iff (completeSupIrred_leftAdjointCompleteHom h (ofDual x).2) _).mp
        hbox) hle
    have hnot_x : ¬ ((ofDual x).1 ≤ IsPerfectRDMA.box (h (kappaFun (ofDual y').1))) := by
      intro hxle
      apply hnot_box
      rw [leftAdjointCompleteHom_le_iff, h.map_box]
      exact hxle
    have hbox_k : IsPerfectRDMA.box (h (kappaFun (ofDual y').1)) ≤ kappaFun (ofDual x).1 :=
      (le_kappaFun_iff (ofDual x).2 _).mpr hnot_x
    rw [eq_sInf_completeInfIrred (h (kappaFun (ofDual y').1)), IsPerfectRDMA.box_sInf] at hbox_k
    have hkx_irr : CompleteInfIrred (kappaFun (ofDual x).1) :=
      (kappaIso (L := M₂) ⟨(ofDual x).1, (ofDual x).2⟩).2
    obtain ⟨_, ⟨m0, ⟨hm0irr, hle_m0⟩, rfl⟩, hbox_m0⟩ :=
      (completeInfPrime_of_completeInfIrred hkx_irr) _ hbox_k
    let y0 : {w : M₂ // CompleteSupIrred w} := (kappaIso (L := M₂)).symm ⟨m0, hm0irr⟩
    have hky0 : kappaFun y0.1 = m0 :=
      congrArg Subtype.val ((kappaIso (L := M₂)).apply_symm_apply ⟨m0, hm0irr⟩)
    refine ⟨toDual y0, ?_, ?_⟩
    · change IsPerfectRDMA.box (kappaFun y0.1) ≤ kappaFun (ofDual x).1
      rw [hky0]
      exact hbox_m0
    · change (ofDual y').1 ≤ leftAdjointCompleteHom h y0.1
      refine le_sInf fun z hz ↦ ?_
      by_contra hnot_z
      have hzk : z ≤ kappaFun (ofDual y').1 := (le_kappaFun_iff (ofDual y').2 z).mpr hnot_z
      have hy0_le : y0.1 ≤ kappaFun y0.1 :=
        hz.trans ((h.monotone hzk).trans (hky0 ▸ hle_m0))
      exact ((le_kappaFun_iff y0.2 y0.1).mp hy0_le) le_rfl
  map_diamondRel {x y} hdia := by
    change leftAdjointCompleteHom h (ofDual x).1 ≤
      IsPerfectRDMA.dia (leftAdjointCompleteHom h (ofDual y).1)
    rw [leftAdjointCompleteHom_le_iff, h.map_dia]
    have hy : (ofDual y).1 ≤ h (leftAdjointCompleteHom h (ofDual y).1) :=
      (leftAdjointCompleteHom_le_iff h _ _).mp le_rfl
    exact hdia.trans (IsPerfectRDMA.dia_mono hy)
  lift_diamondRel {x y'} hdia := by
    change leftAdjointCompleteHom h (ofDual x).1 ≤ IsPerfectRDMA.dia (ofDual y').1 at hdia
    rw [leftAdjointCompleteHom_le_iff, h.map_dia, eq_sSup_completeSupIrred (h (ofDual y').1),
      IsPerfectRDMA.dia_sSup] at hdia
    obtain ⟨_, ⟨y, ⟨hyirr, hyy'⟩, rfl⟩, hxy⟩ :=
      (completeSupPrime_of_completeSupIrred (ofDual x).2) _ hdia
    exact ⟨toDual ⟨y, hyirr⟩, hxy, (leftAdjointCompleteHom_le_iff h y (ofDual y').1).mpr hyy'⟩
  preimage_unitSet := by
    ext y
    change leftAdjointCompleteHom h (ofDual y).1 ≤ 1 ↔ (ofDual y).1 ≤ 1
    rw [leftAdjointCompleteHom_le_iff, h.map_one]

/-- Contravariant complex functor $(.)^+ : \mathrm{KF} \to \mathrm{pDRMA}^{\mathrm{op}}$
(`Rogozin.tex:507`). -/
noncomputable def complexFunctor : KripkeFrameCat.{u} ⥤ PerfectRDMACat.{u}ᵒᵖ where
  obj F :=
    let _ := F.ord
    Opposite.op ({ carrier := ComplexUpSet F.carrier, inst := ComplexUpSet.complexRDMA F.frame } :
      BundledPerfectRDMA.{u})
  map {F₁ F₂} f :=
    let _ := F₁.ord
    let _ := F₂.ord
    Quiver.Hom.op (complexHomOfBoundedMorphism f)
  map_id F := by
    apply Quiver.Hom.unop_inj
    dsimp only [CategoryStruct.id]
    let _ := F.ord
    let _ := ComplexUpSet.complexRDMA F.frame
    exact PerfectRDMAHom.ext (funext fun A ↦ ComplexUpSet.ext fun x ↦ by rfl)
  map_comp {F₁ F₂ F₃} f g := by
    apply Quiver.Hom.unop_inj
    dsimp only [CategoryStruct.comp, op_comp]
    let _ := F₁.ord
    let _ := F₂.ord
    let _ := F₃.ord
    let _ := ComplexUpSet.complexRDMA F₁.frame
    let _ := ComplexUpSet.complexRDMA F₂.frame
    let _ := ComplexUpSet.complexRDMA F₃.frame
    exact PerfectRDMAHom.ext (funext fun A ↦ ComplexUpSet.ext fun x ↦ by rfl)

/-- Contravariant dual frame functor $(.)_+ : \mathrm{pDRMA}^{\mathrm{op}} \to \mathrm{KF}$
(`Rogozin.tex:507`). -/
noncomputable def dualFrameFunctor : PerfectRDMACat.{u}ᵒᵖ ⥤ KripkeFrameCat.{u} where
  obj M :=
    let _ := M.unop.inst
    ⟨({x : M.unop.carrier // CompleteSupIrred x})ᵒᵈ, dualModalFrame M.unop.carrier⟩
  map {M₁ M₂} f :=
    let _ := M₁.unop.inst
    let _ := M₂.unop.inst
    dualBoundedMorphismOfHom f.unop
  map_id M := by
    dsimp only [CategoryStruct.id]
    let _ := M.unop.inst
    refine BoundedMorphism.ext (funext fun y ↦ congrArg toDual (Subtype.ext.{u + 1} ?_))
    change leftAdjointCompleteHom (PerfectRDMAHom.id M.unop.carrier) (ofDual y).1 = (ofDual y).1
    refine le_antisymm (sInf_le le_rfl) (le_sInf fun x hx ↦ hx)
  map_comp {M₁ M₂ M₃} f g := by
    dsimp only [CategoryStruct.comp, op_comp]
    let _ := M₁.unop.inst
    let _ := M₂.unop.inst
    let _ := M₃.unop.inst
    refine BoundedMorphism.ext (funext fun y ↦ congrArg toDual (Subtype.ext.{u + 1} ?_))
    change leftAdjointCompleteHom (PerfectRDMAHom.comp f.unop g.unop) (ofDual y).1 =
      leftAdjointCompleteHom g.unop (leftAdjointCompleteHom f.unop (ofDual y).1)
    refine le_antisymm ?_ ?_
    · rw [leftAdjointCompleteHom_le_iff]
      change (ofDual y).1 ≤ f.unop.toFun
        (g.unop.toFun (leftAdjointCompleteHom g.unop (leftAdjointCompleteHom f.unop (ofDual y).1)))
      rw [← leftAdjointCompleteHom_le_iff, ← leftAdjointCompleteHom_le_iff]
    · rw [leftAdjointCompleteHom_le_iff, leftAdjointCompleteHom_le_iff]
      exact (leftAdjointCompleteHom_le_iff (PerfectRDMAHom.comp f.unop g.unop) _ _).mp le_rfl

/-- Symmetry of perfect RDMA isomorphisms. -/
def PerfectRDMAIso.symm {M₁ M₂ : Type*} [IsPerfectRDMA M₁] [IsPerfectRDMA M₂]
    (e : PerfectRDMAIso M₁ M₂) : PerfectRDMAIso M₂ M₁ where
  toEquiv := e.toEquiv.symm
  map_rel_iff' {a b} := by
    rw [← e.map_rel_iff']
    simp
  map_one' := e.toEquiv.symm_apply_eq.mpr e.map_one'.symm
  map_mul' a b := e.toEquiv.symm_apply_eq.mpr (by simp [e.map_mul'])
  map_ldiv' a b := e.toEquiv.symm_apply_eq.mpr (by simp [e.map_ldiv'])
  map_rdiv' a b := e.toEquiv.symm_apply_eq.mpr (by simp [e.map_rdiv'])
  map_box' a := e.toEquiv.symm_apply_eq.mpr (by simp [e.map_box'])
  map_dia' a := e.toEquiv.symm_apply_eq.mpr (by simp [e.map_dia'])

/-- Symmetry of ternary Kripke frame isomorphisms. -/
def FrameIso.symm {W₁ W₂ : Type*} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    (e : FrameIso F₁ F₂) : FrameIso F₂ F₁ where
  toEquiv := e.toEquiv.symm
  map_rel_iff' {a b} := by
    rw [← e.map_rel_iff']
    simp
  rel_iff u v w := by
    simpa using (e.rel_iff (e.toEquiv.symm u) (e.toEquiv.symm v) (e.toEquiv.symm w)).symm
  boxRel_iff u v := by simpa using (e.boxRel_iff (e.toEquiv.symm u) (e.toEquiv.symm v)).symm
  diamondRel_iff u v := by
    simpa using (e.diamondRel_iff (e.toEquiv.symm u) (e.toEquiv.symm v)).symm
  unitSet_iff u := by simpa using (e.unitSet_iff (e.toEquiv.symm u)).symm

lemma unit_naturality {M₁ M₂ : Type*} [IsPerfectRDMA M₁] [IsPerfectRDMA M₂]
    (f : PerfectRDMAHom M₂ M₁) :
    let _ := ComplexUpSet.complexRDMA (dualModalFrame M₁)
    let _ := ComplexUpSet.complexRDMA (dualModalFrame M₂)
    PerfectRDMAHom.comp (perfectRDMA_iso_complex_dual M₁).toPerfectRDMAHom f =
      PerfectRDMAHom.comp (complexHomOfBoundedMorphism (dualBoundedMorphismOfHom f))
        (perfectRDMA_iso_complex_dual M₂).toPerfectRDMAHom := by
  refine PerfectRDMAHom.ext (funext fun a ↦ SetLike.ext fun u ↦ ?_)
  change (ofDual u).1 ≤ f a ↔ leftAdjointCompleteHom f (ofDual u).1 ≤ a
  exact (leftAdjointCompleteHom_le_iff f _ _).symm

lemma counit_naturality {W₁ W₂ : Type u} [PartialOrder W₁] [PartialOrder W₂]
    {F₁ : TernaryKripkeFrame W₁} {F₂ : TernaryKripkeFrame W₂}
    (f : BoundedMorphism F₁ F₂) :
    let _ := ComplexUpSet.complexRDMA F₁
    let _ := ComplexUpSet.complexRDMA F₂
    (kripkeFrame_iso_dual_complex F₂).symm.toBoundedMorphism.comp
        (dualBoundedMorphismOfHom (complexHomOfBoundedMorphism f)) =
      f.comp (kripkeFrame_iso_dual_complex F₁).symm.toBoundedMorphism := by
  let inst1 : IsPerfectRDMA (ComplexUpSet W₁) := ComplexUpSet.complexRDMA F₁
  let inst2 : IsPerfectRDMA (ComplexUpSet W₂) := ComplexUpSet.complexRDMA F₂
  let h : @PerfectRDMAHom (ComplexUpSet W₂) (ComplexUpSet W₁) inst2 inst1 :=
    complexHomOfBoundedMorphism f
  let e₁ := kripkeFrame_iso_dual_complex F₁
  let e₂ := kripkeFrame_iso_dual_complex F₂
  refine BoundedMorphism.ext (funext fun J ↦ ?_)
  have hJ : e₁.toEquiv (e₁.toEquiv.symm J) = J := e₁.right_inv J
  change e₂.toEquiv.symm (@dualBoundedMorphismOfHom _ _ inst2 inst1 h J) =
    f (e₁.toEquiv.symm J)
  apply e₂.toEquiv.injective
  rw [e₂.toEquiv.apply_symm_apply]
  nth_rw 1 [← hJ]
  let p₁ : ComplexUpSet W₁ := ComplexUpSet.principal (e₁.toEquiv.symm J)
  let p₂ : ComplexUpSet W₂ := ComplexUpSet.principal (f (e₁.toEquiv.symm J))
  change toDual (⟨@leftAdjointCompleteHom (ComplexUpSet W₂) (ComplexUpSet W₁) inst2 inst1 h p₁, _⟩ :
      {u : ComplexUpSet W₂ // CompleteSupIrred u}) =
    toDual (⟨p₂, _⟩ : {u : ComplexUpSet W₂ // CompleteSupIrred u})
  refine congrArg toDual (Subtype.ext.{u + 1} (le_antisymm ?_ ?_))
  · rw [@leftAdjointCompleteHom_le_iff (ComplexUpSet W₂) (ComplexUpSet W₁) inst2 inst1]
    intro x hx
    exact f.monotone hx
  · intro x hx
    refine ComplexUpSet.mem_sInf_iff.mpr fun A hA ↦ ?_
    exact A.isUpperSet hx (hA (le_rfl : e₁.toEquiv.symm J ≤ e₁.toEquiv.symm J))

/-- **Theorem `\label{discrete}` item 3** (`Rogozin.tex:507-512`): the functors
$(.)_+ : \mathrm{pDRMA}^{\mathrm{op}} \rightleftarrows \mathrm{KF} : (.)^+$ establish a dual
equivalence between the category of ternary Kripke frames and the category of perfect RDMAs. -/
noncomputable def dualEquiv_PerfectRDMACat_KripkeFrameCat :
    PerfectRDMACat.{u}ᵒᵖ ≌ KripkeFrameCat.{u} :=
  CategoryTheory.Equivalence.mk
    (dualFrameFunctor.{u})
    (complexFunctor.{u})
    (NatIso.ofComponents
      (fun M ↦
        let _ := M.unop.inst
        let _ := (dualFrameFunctor.obj M).ord
        let _ : IsPerfectRDMA (ComplexUpSet ({u : M.unop.carrier // CompleteSupIrred u})ᵒᵈ) :=
          ComplexUpSet.complexRDMA (dualModalFrame M.unop.carrier)
        let e := perfectRDMA_iso_complex_dual M.unop.carrier
        Iso.op
          { hom := e.symm.toPerfectRDMAHom
            inv := e.toPerfectRDMAHom
            hom_inv_id := by
              dsimp only [CategoryStruct.comp, CategoryStruct.id]
              exact PerfectRDMAHom.ext (funext fun A ↦ e.right_inv A)
            inv_hom_id := by
              dsimp only [CategoryStruct.comp, CategoryStruct.id]
              exact PerfectRDMAHom.ext (funext fun x ↦ e.left_inv x) })
      (fun {M₁ M₂} f ↦ by
        apply Quiver.Hom.unop_inj
        dsimp only [Iso.op, CategoryStruct.comp, Functor.comp_map, Functor.id_map,
          dualFrameFunctor, complexFunctor, Quiver.Hom.op, Quiver.Hom.unop]
        let _ := M₁.unop.inst
        let _ := M₂.unop.inst
        let _ := ComplexUpSet.complexRDMA (dualModalFrame M₁.unop.carrier)
        let _ := ComplexUpSet.complexRDMA (dualModalFrame M₂.unop.carrier)
        let e₁ := perfectRDMA_iso_complex_dual M₁.unop.carrier
        let e₂ := perfectRDMA_iso_complex_dual M₂.unop.carrier
        refine PerfectRDMAHom.ext (funext fun A ↦ e₁.toEquiv.injective ?_)
        let g : PerfectRDMAHom M₂.unop.carrier M₁.unop.carrier := f.unop
        have hnat := congrArg (fun φ : PerfectRDMAHom M₂.unop.carrier
            (ComplexUpSet ({u : M₁.unop.carrier // CompleteSupIrred u})ᵒᵈ) ↦
          φ (e₂.toEquiv.symm A)) (unit_naturality g)
        simp only [PerfectRDMAHom.comp_apply, PerfectRDMAIso.toPerfectRDMAHom_apply] at hnat
        have he2 : e₂.toEquiv (e₂.toEquiv.symm A) = A := e₂.toEquiv.apply_symm_apply A
        have he1 : e₁.toEquiv (e₁.toEquiv.symm
            (complexHomOfBoundedMorphism (dualBoundedMorphismOfHom g) A)) =
            complexHomOfBoundedMorphism (dualBoundedMorphismOfHom g) A :=
          e₁.toEquiv.apply_symm_apply _
        have hsymm_eq2 : (PerfectRDMAIso.symm e₂).toEquiv A = e₂.toEquiv.symm A := rfl
        have hsymm_eq1 : (PerfectRDMAIso.symm e₁).toEquiv
            (complexHomOfBoundedMorphism (dualBoundedMorphismOfHom g) A) =
            e₁.toEquiv.symm (complexHomOfBoundedMorphism (dualBoundedMorphismOfHom g) A) := rfl
        simp only [PerfectRDMAHom.comp_apply, PerfectRDMAIso.toPerfectRDMAHom_apply]
        change e₁.toEquiv (g ((PerfectRDMAIso.symm e₂).toEquiv A)) =
          e₁.toEquiv ((PerfectRDMAIso.symm e₁).toEquiv
            (complexHomOfBoundedMorphism (dualBoundedMorphismOfHom g) A))
        rw [hsymm_eq2, hsymm_eq1, he1]
        rw [← he2, e₂.toEquiv.symm_apply_apply]
        exact hnat))
    (NatIso.ofComponents
      (fun F ↦
        let _ := F.ord
        let e := kripkeFrame_iso_dual_complex F.frame
        { hom := e.symm.toBoundedMorphism
          inv := e.toBoundedMorphism
          hom_inv_id := by
            dsimp only [CategoryStruct.comp, CategoryStruct.id]
            exact BoundedMorphism.ext (funext fun J ↦ e.right_inv J)
          inv_hom_id := by
            dsimp only [CategoryStruct.comp, CategoryStruct.id]
            exact BoundedMorphism.ext (funext fun w ↦ e.left_inv w) })
      (fun {F₁ F₂} f ↦ by
        let _ := F₁.ord
        let _ := F₂.ord
        exact counit_naturality f))

/-! ### Kripke Completeness (`Theorem \label{complete}` & `Corollary \label{completeK}`) -/

/-- **Theorem `\label{complete}`** (`Rogozin.tex:516-528`): every canonical substructural
distributive modal logic $\Lambda$ is Kripke complete. -/
theorem canonical_isKripkeComplete {P : Type u} [Infinite P] (Λ : Set (Sequent P))
    (hΛ : IsSubstructuralModalLogic Λ) (hcan : IsCanonicalLogic.{u} Λ) :
    IsKripkeComplete.{u} Λ := by
  refine Set.Subset.antisymm (fun s hs F hF ↦ hF s hs) fun s hs ↦ ?_
  let M := LindenbaumRDMA Λ hΛ
  have hM_valid : RDMA.ValidLogic M Λ := lindenbaum_validLogic Λ hΛ
  let _ : IsPerfectRDMA (CanonicalExt M) := CanonicalExt.instIsPerfectRDMA
  let _ : RDMA (CanonicalExt M) := IsPerfectRDMA.toRDMA (CanonicalExt M)
  have hσ_valid : RDMA.ValidLogic (CanonicalExt M) Λ := hcan M hM_valid
  let F : BundledKripkeFrame.{u} :=
    ⟨({u : CanonicalExt M // CompleteSupIrred u})ᵒᵈ, dualModalFrame (CanonicalExt M)⟩
  let iso := perfectRDMA_iso_complex_dual (CanonicalExt M)
  let _ := ComplexUpSet.complexRDMA F.frame
  let _ := IsPerfectRDMA.toRDMA (ComplexUpSet F.carrier)
  have hF_valid : ∀ t ∈ Λ, F.frame.Valid t := fun t ht ↦
    (frame_valid_iff_complexRDMA_valid F.frame t).mpr
      ((iso.toRDMAIso.validSequent_iff t).mp (hσ_valid t ht))
  have hFs : RDMA.ValidSequent (ComplexUpSet F.carrier) s :=
    (frame_valid_iff_complexRDMA_valid F.frame s).mp (hs F hF_valid)
  have hσs : RDMA.ValidSequent (CanonicalExt M) s := (iso.toRDMAIso.validSequent_iff s).mpr hFs
  have hMs : RDMA.ValidSequent M s := by
    intro v
    have h := hσs (fun p ↦ (CanonicalExt.embedRDMAHom M) (v p))
    rw [← Formula.evalAlg_hom (CanonicalExt.embedRDMAHom M) v s.lhs,
      ← Formula.evalAlg_hom (CanonicalExt.embedRDMAHom M) v s.rhs] at h
    exact ((CanonicalExt.isCanonicalExtension (L := M)).le_iff_le _ _).mp h
  exact (lindenbaum_tarski_iff Λ hΛ s).mpr hMs

/-- **Corollary `\label{completeK}`** (`Rogozin.tex:531-533`): the minimal normal substructural
distributive modal logic $\mathbf{L}_{\mathbf{K}}$ is Kripke complete. -/
theorem minimalLogic_isKripkeComplete : IsKripkeComplete.{0} (minimalLogic ℕ) := by
  refine canonical_isKripkeComplete (minimalLogic ℕ) (isSubstructuralModalLogic_minimalLogic ℕ) ?_
  intro M _ _
  let _ : IsPerfectRDMA (CanonicalExt M) := CanonicalExt.instIsPerfectRDMA
  let _ : RDMA (CanonicalExt M) := IsPerfectRDMA.toRDMA (CanonicalExt M)
  exact minimalLogic_valid_in_RDMA (CanonicalExt M)

end Papers.arxiv_2003_09975
