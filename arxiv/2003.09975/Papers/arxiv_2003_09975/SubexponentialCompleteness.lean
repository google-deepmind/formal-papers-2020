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
# Canonicity of Storage Axioms and Modal Logic Extensions

Formalizes Lemma `\label{canonseq}` and Corollary `\label{structcompelete}` (`Rogozin.tex:535-573`)
of Daniel Rogozin, *"The Distributive Full Lambek Calculus with Modal Operators"*:
- **Lemma `\label{canonseq}`** (`Rogozin.tex:535-567`): canonicity of the modal storage and
  structural sequents (exchange, contraction, non-commutative contraction, weakening,
  product-conjunction interaction, and box-over-implication to diamond-over-implication);
- **Corollary `\label{structcompelete}`** (`Rogozin.tex:571-573`): Kripke completeness of
  $\mathbf{L}_{\mathbf{K}} \oplus \Delta$ for every subset $\Delta$ of these canonical sequents.
-/

@[expose] public section

namespace Papers.arxiv_2003_09975

open OrderDual Set

/-! ### Canonical Extension Product Helper for Finite-Meet-Preserving Operators -/

private structure SubexpInfTopHom (M : Type*) [SemilatticeInf M] [OrderTop M] where
  toFun : M → M
  map_inf' : ∀ a b : M, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_top' : toFun ⊤ = ⊤

private instance (M : Type*) [SemilatticeInf M] [OrderTop M] :
    CoeFun (SubexpInfTopHom M) (fun _ ↦ M → M) where
  coe := SubexpInfTopHom.toFun

private lemma SubexpInfTopHom.map_finset_inf {M : Type*} [SemilatticeInf M] [OrderTop M]
    (f : SubexpInfTopHom M) (S : Finset M) : f (S.inf id) = S.inf f := by
  classical
  induction S using Finset.induction with
  | empty => exact f.map_top'
  | @insert a s ha ih =>
    rw [Finset.inf_insert, Finset.inf_insert, f.map_inf', ih, id_eq]

private def SubexpInfTopHom.id (M : Type*) [SemilatticeInf M] [OrderTop M] :
    SubexpInfTopHom M where
  toFun a := a
  map_inf' _ _ := rfl
  map_top' := rfl

private def SubexpInfTopHom.box (M : Type*) [RDMA M] : SubexpInfTopHom M where
  toFun := RDMAOps.box
  map_inf' := RDMA.box_inf
  map_top' := RDMA.box_top

private lemma filter_infTopHom_mul_eq_sInf {M : Type*} [RDMA M]
    (f g : SubexpInfTopHom M) {F G : CanonicalExt M → CanonicalExt M}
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
  rw [CanonicalExt.filter_mul_eq_sInf hFx_f hGy_f]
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
      rw [← CanonicalExt.finset_inf_embed_eq]
      refine le_sInf fun _ hmem ↦ ?_
      obtain ⟨a, ha, rfl⟩ := hmem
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
      rw [← CanonicalExt.finset_inf_embed_eq]
      refine le_sInf fun _ hmem ↦ ?_
      obtain ⟨b, hb, rfl⟩ := hmem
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

private lemma filter_eq_sInf_embed {M : Type*} [RDMA M] {y : CanonicalExt M}
    (hy : y ∈ filterElements (CanonicalExt.embed M)) :
    y = sInf {w : CanonicalExt M | ∃ b : M,
      y ≤ CanonicalExt.embed M b ∧ w = CanonicalExt.embed M b} := by
  have hy' : ∃ S : Set M, y = sInf (CanonicalExt.embed M '' S) := hy
  obtain ⟨S, rfl⟩ := hy'
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨b, hyb, rfl⟩
    exact hyb
  · rintro _ ⟨b, hbS, rfl⟩
    exact sInf_le ⟨b, sInf_le ⟨b, hbS, rfl⟩, rfl⟩

private lemma sInf_embed_inf_sInf_embed {M : Type*} [RDMA M] (S T : Set M) :
    sInf (CanonicalExt.embed M '' S) ⊓ sInf (CanonicalExt.embed M '' T) =
      sInf (CanonicalExt.embed M '' (S ∪ T)) := by
  ext z
  simp only [CanonicalExt.mem_inf_iff, CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_union]
  refine ⟨?_, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩ _ ⟨a, ha, rfl⟩
    rcases ha with ha | ha
    · exact h1 _ ⟨a, ha, rfl⟩
    · exact h2 _ ⟨a, ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact h _ ⟨a, Or.inl ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact h _ ⟨a, Or.inr ha, rfl⟩

private lemma filter_inf_mem {M : Type*} [RDMA M] {x y : CanonicalExt M}
    (hx : x ∈ filterElements (CanonicalExt.embed M))
    (hy : y ∈ filterElements (CanonicalExt.embed M)) :
    x ⊓ y ∈ filterElements (CanonicalExt.embed M) := by
  have hx' : ∃ S : Set M, x = sInf (CanonicalExt.embed M '' S) := hx
  have hy' : ∃ T : Set M, y = sInf (CanonicalExt.embed M '' T) := hy
  obtain ⟨S, rfl⟩ := hx'
  obtain ⟨T, rfl⟩ := hy'
  exact ⟨S ∪ T, sInf_embed_inf_sInf_embed S T⟩

/-! ### Canonicity of the Structural and Modal Storage Sequents (`Lemma \label{canonseq}`) -/

section CanonicalSequents

variable {M : Type*} [RDMA M]

private lemma box_mul_le_of_filter {M : Type*} [RDMA M]
    {rhs : CanonicalExt M → CanonicalExt M → CanonicalExt M}
    (hrhs_mono : ∀ {a₁ a₂ b₁ b₂ : CanonicalExt M}, a₁ ≤ a₂ → b₁ ≤ b₂ → rhs a₁ b₁ ≤ rhs a₂ b₂)
    (hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      ∀ y ∈ filterElements (CanonicalExt.embed M),
        CanonicalExt.box x * y ≤ rhs x y)
    (u v : CanonicalExt M) :
    CanonicalExt.box u * v ≤ rhs u v := by
  let he := CanonicalExt.isCanonicalExtension (L := M)
  conv_lhs =>
    rw [CanonicalExt.box_eq_sSup_filter u, he.supDense_filter.eq_sSup v,
      IsPerfectDistribResiduatedLattice.sSup_mul]
  refine sSup_le fun _ hmem1 ↦ ?_
  obtain ⟨_, ⟨x, hx, hxu, rfl⟩, rfl⟩ := hmem1
  dsimp only
  rw [IsPerfectDistribResiduatedLattice.mul_sSup]
  refine sSup_le fun _ hmem2 ↦ ?_
  obtain ⟨y, ⟨hy, hyv⟩, rfl⟩ := hmem2
  exact (hfilter x hx y hy).trans (hrhs_mono hxu hyv)

private lemma box_mul_box_le_of_filter {M : Type*} [RDMA M]
    {rhs : CanonicalExt M → CanonicalExt M → CanonicalExt M}
    (hrhs_mono : ∀ {a₁ a₂ b₁ b₂ : CanonicalExt M}, a₁ ≤ a₂ → b₁ ≤ b₂ → rhs a₁ b₁ ≤ rhs a₂ b₂)
    (hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      ∀ y ∈ filterElements (CanonicalExt.embed M),
        CanonicalExt.box x * CanonicalExt.box y ≤ rhs x y)
    (u v : CanonicalExt M) :
    CanonicalExt.box u * CanonicalExt.box v ≤ rhs u v := by
  conv_lhs =>
    rw [CanonicalExt.box_eq_sSup_filter u, CanonicalExt.box_eq_sSup_filter v,
      IsPerfectDistribResiduatedLattice.sSup_mul]
  refine sSup_le fun _ hmem1 ↦ ?_
  obtain ⟨_, ⟨x, hx, hxu, rfl⟩, rfl⟩ := hmem1
  dsimp only
  rw [IsPerfectDistribResiduatedLattice.mul_sSup]
  refine sSup_le fun _ hmem2 ↦ ?_
  obtain ⟨_, ⟨y, hy, hyv, rfl⟩, rfl⟩ := hmem2
  dsimp only
  exact (hfilter x hx y hy).trans (hrhs_mono hxu hyv)

/-- Item 1 (left-to-right): canonicity of $\Box p \bullet q \vdash q \bullet \Box p$. -/
theorem canonical_box_mul_comm_left
    (hM : ∀ a b : M, RDMAOps.box a * b ≤ b * RDMAOps.box a)
    (u v : CanonicalExt M) :
    CanonicalExt.box u * v ≤ v * CanonicalExt.box u := by
  refine box_mul_le_of_filter (fun ha hb ↦
    IsPerfectDistribResiduatedLattice.mul_mono hb (CanonicalExt.box_mono ha))
    (fun x hx y hy ↦ ?_) u v
  rw [filter_infTopHom_mul_eq_sInf (.box M) (.id M)
      (fun _ h ↦ CanonicalExt.box_on_filter h) (fun _ h ↦ filter_eq_sInf_embed h) hx hy,
    filter_infTopHom_mul_eq_sInf (.id M) (.box M)
      (fun _ h ↦ filter_eq_sInf_embed h) (fun _ h ↦ CanonicalExt.box_on_filter h) hy hx]
  refine le_sInf ?_
  rintro _ ⟨b, a, hyb, hxa, rfl⟩
  exact le_trans (sInf_le ⟨a, b, hxa, hyb, rfl⟩)
    (OrderHomClass.mono (CanonicalExt.embed M) (hM a b))

/-- Item 1 (right-to-left): canonicity of $q \bullet \Box p \vdash \Box p \bullet q$. -/
theorem canonical_box_mul_comm_right
    (hM : ∀ a b : M, b * RDMAOps.box a ≤ RDMAOps.box a * b)
    (u v : CanonicalExt M) :
    v * CanonicalExt.box u ≤ CanonicalExt.box u * v := by
  have hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      ∀ y ∈ filterElements (CanonicalExt.embed M),
        y * CanonicalExt.box x ≤ CanonicalExt.box x * y := by
    intro x hx y hy
    rw [filter_infTopHom_mul_eq_sInf (.id M) (.box M)
        (fun _ h ↦ filter_eq_sInf_embed h) (fun _ h ↦ CanonicalExt.box_on_filter h) hy hx,
      filter_infTopHom_mul_eq_sInf (.box M) (.id M)
        (fun _ h ↦ CanonicalExt.box_on_filter h) (fun _ h ↦ filter_eq_sInf_embed h) hx hy]
    refine le_sInf ?_
    rintro _ ⟨a, b, hxa, hyb, rfl⟩
    exact le_trans (sInf_le ⟨b, a, hyb, hxa, rfl⟩)
      (OrderHomClass.mono (CanonicalExt.embed M) (hM a b))
  let he := CanonicalExt.isCanonicalExtension (L := M)
  conv_lhs =>
    rw [CanonicalExt.box_eq_sSup_filter u, he.supDense_filter.eq_sSup v,
      IsPerfectDistribResiduatedLattice.sSup_mul]
  refine sSup_le fun _ hmem1 ↦ ?_
  obtain ⟨y, ⟨hy, hyv⟩, rfl⟩ := hmem1
  dsimp only
  rw [IsPerfectDistribResiduatedLattice.mul_sSup]
  refine sSup_le fun _ hmem2 ↦ ?_
  obtain ⟨_, ⟨x, hx, hxu, rfl⟩, rfl⟩ := hmem2
  dsimp only
  exact (hfilter x hx y hy).trans
    (IsPerfectDistribResiduatedLattice.mul_mono (CanonicalExt.box_mono hxu) hyv)

/-- Item 2: canonicity of $\Box p \vdash \Box p \bullet \Box p$. -/
theorem canonical_box_contraction
    (hM : ∀ a : M, RDMAOps.box a ≤ RDMAOps.box a * RDMAOps.box a)
    (u : CanonicalExt M) :
    CanonicalExt.box u ≤ CanonicalExt.box u * CanonicalExt.box u := by
  have hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      CanonicalExt.box x ≤ CanonicalExt.box x * CanonicalExt.box x := by
    intro x hx
    rw [CanonicalExt.box_mul_box_on_filter hx hx, CanonicalExt.box_on_filter hx]
    refine le_sInf ?_
    rintro _ ⟨a, b, hxa, hxb, rfl⟩
    have hxab : x ≤ CanonicalExt.embed M (a ⊓ b) := by
      rw [map_inf]; exact le_inf hxa hxb
    refine le_trans (sInf_le ⟨a ⊓ b, hxab, rfl⟩) ?_
    refine OrderHomClass.mono (CanonicalExt.embed M) ((hM (a ⊓ b)).trans ?_)
    exact ResiduatedLattice.mul_mono (RDMA.box_mono inf_le_left) (RDMA.box_mono inf_le_right)
  conv_lhs => rw [CanonicalExt.box_eq_sSup_filter u]
  refine sSup_le fun _ hmem ↦ ?_
  obtain ⟨x, hx, hxu, rfl⟩ := hmem
  exact (hfilter x hx).trans
    (IsPerfectDistribResiduatedLattice.mul_mono (CanonicalExt.box_mono hxu)
      (CanonicalExt.box_mono hxu))

private lemma le_embed_attach_inf (S' : Finset M) (f : {d : M // d ∈ S'} → M)
    {x : CanonicalExt M} (hf : ∀ d, x ≤ CanonicalExt.embed M (f d)) :
    x ≤ CanonicalExt.embed M (S'.attach.inf f) := by
  classical
  have hf_id : S'.attach.inf f = (S'.attach.image f).inf id := by simp
  rw [hf_id, ← CanonicalExt.finset_inf_embed_eq]
  refine le_sInf fun _ hmem ↦ ?_
  obtain ⟨a, ha, rfl⟩ := hmem
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ha
  exact hf d

/-- Item 3 (first): canonicity of $\Box p \bullet q \vdash \Box p \bullet q \bullet \Box p$. -/
theorem canonical_nc_contraction_left
    (hM : ∀ a b : M, RDMAOps.box a * b ≤ RDMAOps.box a * b * RDMAOps.box a)
    (u v : CanonicalExt M) :
    CanonicalExt.box u * v ≤ CanonicalExt.box u * v * CanonicalExt.box u := by
  classical
  refine box_mul_le_of_filter (fun ha hb ↦
    IsPerfectDistribResiduatedLattice.mul_mono
      (IsPerfectDistribResiduatedLattice.mul_mono (CanonicalExt.box_mono ha) hb)
      (CanonicalExt.box_mono ha))
    (fun x hx y hy ↦ ?_) u v
  have hxy_im : CanonicalExt.box x * y = sInf (CanonicalExt.embed M ''
      {c : M | ∃ a b : M, x ≤ CanonicalExt.embed M a ∧ y ≤ CanonicalExt.embed M b ∧
        c = RDMAOps.box a * b}) := by
    rw [filter_infTopHom_mul_eq_sInf (.box M) (.id M)
      (fun _ h ↦ CanonicalExt.box_on_filter h) (fun _ h ↦ filter_eq_sInf_embed h) hx hy]
    ext z
    simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun h _ ⟨c, ⟨a, b, hxa, hyb, hc⟩, hcz⟩ ↦ h _ ⟨a, b, hxa, hyb, hc ▸ hcz.symm⟩,
      fun h _ ⟨a, b, hxa, hyb, hq⟩ ↦
        h _ ⟨RDMAOps.box a * b, ⟨a, b, hxa, hyb,
          (rfl : RDMAOps.box a * b = RDMAOps.box a * b)⟩, hq.symm⟩⟩
  have hxy_f : CanonicalExt.box x * y ∈ filterElements (CanonicalExt.embed M) := ⟨_, hxy_im⟩
  rw [filter_infTopHom_mul_eq_sInf (.id M) (.box M)
      (fun _ h ↦ filter_eq_sInf_embed h) (fun _ h ↦ CanonicalExt.box_on_filter h) hxy_f hx]
  refine le_sInf ?_
  rintro _ ⟨w, c, hxyw, hxc, rfl⟩
  let he := CanonicalExt.isCanonicalExtension (L := M)
  have hcomp : sInf (CanonicalExt.embed M ''
      {d : M | ∃ a b : M, x ≤ CanonicalExt.embed M a ∧ y ≤ CanonicalExt.embed M b ∧
        d = RDMAOps.box a * b}) ≤ sSup (CanonicalExt.embed M '' {w}) := by
    rw [Set.image_singleton, sSup_singleton, ← hxy_im]
    exact hxyw
  obtain ⟨S', W', hS'sub, hW'sub, hle_raw⟩ := he.compact _ {w} hcomp
  have hSw : S'.inf id ≤ w := hle_raw.trans (Finset.sup_le fun b hb ↦ by
    have : b ∈ ({w} : Set M) := hW'sub hb
    exact le_of_eq (by simpa using this))
  choose! fa fb hfa hfb hfd using fun d : {d : M // d ∈ S'} ↦ hS'sub d.2
  let a₀ : M := (S'.attach.inf fa) ⊓ c
  let b₀ : M := S'.attach.inf fb
  have hxa₀ : x ≤ CanonicalExt.embed M a₀ := by
    dsimp only [a₀]
    rw [map_inf]
    exact le_inf (le_embed_attach_inf S' fa hfa) hxc
  have hyb₀ : y ≤ CanonicalExt.embed M b₀ := le_embed_attach_inf S' fb hfb
  have ha₀_le : ∀ d : {d : M // d ∈ S'}, a₀ ≤ fa d := fun d ↦
    inf_le_of_left_le (Finset.inf_le (Finset.mem_attach S' d))
  have hb₀_le : ∀ d : {d : M // d ∈ S'}, b₀ ≤ fb d := fun d ↦
    Finset.inf_le (Finset.mem_attach S' d)
  have hprod_w : RDMAOps.box a₀ * b₀ ≤ w := by
    refine le_trans ?_ hSw
    refine Finset.le_inf fun d hd ↦ ?_
    have hd_eq : d = RDMAOps.box (fa ⟨d, hd⟩) * fb ⟨d, hd⟩ := hfd ⟨d, hd⟩
    rw [id_eq, hd_eq]
    exact ResiduatedLattice.mul_mono
      (RDMA.box_mono (ha₀_le ⟨d, hd⟩)) (hb₀_le ⟨d, hd⟩)
  rw [filter_infTopHom_mul_eq_sInf (.box M) (.id M)
    (fun _ h ↦ CanonicalExt.box_on_filter h) (fun _ h ↦ filter_eq_sInf_embed h) hx hy]
  refine le_trans (sInf_le ⟨a₀, b₀, hxa₀, hyb₀, rfl⟩) ?_
  refine OrderHomClass.mono (CanonicalExt.embed M) ((hM a₀ b₀).trans ?_)
  exact ResiduatedLattice.mul_mono hprod_w (RDMA.box_mono inf_le_right)

/-- Item 3 (second): canonicity of $q \bullet \Box p \vdash \Box p \bullet q \bullet \Box p$. -/
theorem canonical_nc_contraction_right
    (hM : ∀ a b : M, b * RDMAOps.box a ≤ RDMAOps.box a * b * RDMAOps.box a)
    (u v : CanonicalExt M) :
    v * CanonicalExt.box u ≤ CanonicalExt.box u * v * CanonicalExt.box u := by
  classical
  have hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      ∀ y ∈ filterElements (CanonicalExt.embed M),
        y * CanonicalExt.box x ≤ CanonicalExt.box x * y * CanonicalExt.box x := by
    intro x hx y hy
    have hxy_im : CanonicalExt.box x * y = sInf (CanonicalExt.embed M ''
        {c : M | ∃ a b : M, x ≤ CanonicalExt.embed M a ∧ y ≤ CanonicalExt.embed M b ∧
          c = RDMAOps.box a * b}) := by
      rw [filter_infTopHom_mul_eq_sInf (.box M) (.id M)
        (fun _ h ↦ CanonicalExt.box_on_filter h) (fun _ h ↦ filter_eq_sInf_embed h) hx hy]
      ext z
      simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun h _ ⟨c, ⟨a, b, hxa, hyb, hc⟩, hcz⟩ ↦ h _ ⟨a, b, hxa, hyb, hc ▸ hcz.symm⟩,
        fun h _ ⟨a, b, hxa, hyb, hq⟩ ↦
          h _ ⟨RDMAOps.box a * b, ⟨a, b, hxa, hyb,
            (rfl : RDMAOps.box a * b = RDMAOps.box a * b)⟩, hq.symm⟩⟩
    have hxy_f : CanonicalExt.box x * y ∈ filterElements (CanonicalExt.embed M) := ⟨_, hxy_im⟩
    rw [filter_infTopHom_mul_eq_sInf (.id M) (.box M)
        (fun _ h ↦ filter_eq_sInf_embed h) (fun _ h ↦ CanonicalExt.box_on_filter h) hxy_f hx]
    refine le_sInf ?_
    rintro _ ⟨w, c, hxyw, hxc, rfl⟩
    let he := CanonicalExt.isCanonicalExtension (L := M)
    have hcomp : sInf (CanonicalExt.embed M ''
        {d : M | ∃ a b : M, x ≤ CanonicalExt.embed M a ∧ y ≤ CanonicalExt.embed M b ∧
          d = RDMAOps.box a * b}) ≤ sSup (CanonicalExt.embed M '' {w}) := by
      rw [Set.image_singleton, sSup_singleton, ← hxy_im]
      exact hxyw
    obtain ⟨S', W', hS'sub, hW'sub, hle_raw⟩ := he.compact _ {w} hcomp
    have hSw : S'.inf id ≤ w := hle_raw.trans (Finset.sup_le fun b hb ↦ by
      have : b ∈ ({w} : Set M) := hW'sub hb
      exact le_of_eq (by simpa using this))
    choose! fa fb hfa hfb hfd using fun d : {d : M // d ∈ S'} ↦ hS'sub d.2
    let a₀ : M := (S'.attach.inf fa) ⊓ c
    let b₀ : M := S'.attach.inf fb
    have hxa₀ : x ≤ CanonicalExt.embed M a₀ := by
      dsimp only [a₀]
      rw [map_inf]
      exact le_inf (le_embed_attach_inf S' fa hfa) hxc
    have hyb₀ : y ≤ CanonicalExt.embed M b₀ := le_embed_attach_inf S' fb hfb
    have ha₀_le : ∀ d : {d : M // d ∈ S'}, a₀ ≤ fa d := fun d ↦
      inf_le_of_left_le (Finset.inf_le (Finset.mem_attach S' d))
    have hb₀_le : ∀ d : {d : M // d ∈ S'}, b₀ ≤ fb d := fun d ↦
      Finset.inf_le (Finset.mem_attach S' d)
    have hprod_w : RDMAOps.box a₀ * b₀ ≤ w := by
      refine le_trans ?_ hSw
      refine Finset.le_inf fun d hd ↦ ?_
      have hd_eq : d = RDMAOps.box (fa ⟨d, hd⟩) * fb ⟨d, hd⟩ := hfd ⟨d, hd⟩
      rw [id_eq, hd_eq]
      exact ResiduatedLattice.mul_mono
        (RDMA.box_mono (ha₀_le ⟨d, hd⟩)) (hb₀_le ⟨d, hd⟩)
    rw [filter_infTopHom_mul_eq_sInf (.id M) (.box M)
      (fun _ h ↦ filter_eq_sInf_embed h) (fun _ h ↦ CanonicalExt.box_on_filter h) hy hx]
    refine le_trans (sInf_le ⟨b₀, a₀, hyb₀, hxa₀, rfl⟩) ?_
    refine OrderHomClass.mono (CanonicalExt.embed M) ((hM a₀ b₀).trans ?_)
    exact ResiduatedLattice.mul_mono hprod_w (RDMA.box_mono inf_le_right)
  let he := CanonicalExt.isCanonicalExtension (L := M)
  rw [CanonicalExt.box_eq_sSup_filter u, he.supDense_filter.eq_sSup v,
    IsPerfectDistribResiduatedLattice.sSup_mul]
  refine sSup_le fun _ hmem1 ↦ ?_
  obtain ⟨y, ⟨hy, hyv⟩, rfl⟩ := hmem1
  dsimp only
  rw [IsPerfectDistribResiduatedLattice.mul_sSup]
  refine sSup_le fun _ hmem2 ↦ ?_
  obtain ⟨_, ⟨x, hx, hxu, rfl⟩, rfl⟩ := hmem2
  exact (hfilter x hx y hy).trans
    (IsPerfectDistribResiduatedLattice.mul_mono
      (IsPerfectDistribResiduatedLattice.mul_mono
        (le_sSup ⟨x, hx, hxu, rfl⟩) (le_sSup ⟨hy, hyv⟩))
      (le_sSup ⟨x, hx, hxu, rfl⟩))

/-- Item 4: canonicity of $\Box p \vdash \varepsilon$. -/
theorem canonical_box_weakening
    (hM : ∀ a : M, RDMAOps.box a ≤ 1)
    (u : CanonicalExt M) :
    CanonicalExt.box u ≤ 1 := by
  conv_lhs => rw [CanonicalExt.box_eq_sSup_filter u]
  refine sSup_le fun _ hmem ↦ ?_
  obtain ⟨x, hx, _, rfl⟩ := hmem
  rw [CanonicalExt.box_on_filter hx]
  have hxtop : x ≤ CanonicalExt.embed M ⊤ := by
    rw [map_top]
    exact le_top
  refine le_trans (sInf_le (a := CanonicalExt.embed M (RDMAOps.box ⊤)) ⟨⊤, hxtop, rfl⟩) ?_
  exact OrderHomClass.mono (CanonicalExt.embed M) (hM ⊤)

/-- Item 5 (first): canonicity of $\Box(p \land q) \vdash \Box p \bullet \Box q$. -/
theorem canonical_box_inf_to_mul
    (hM : ∀ a b : M, RDMAOps.box (a ⊓ b) ≤ RDMAOps.box a * RDMAOps.box b)
    (u v : CanonicalExt M) :
    CanonicalExt.box (u ⊓ v) ≤ CanonicalExt.box u * CanonicalExt.box v := by
  have hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      ∀ y ∈ filterElements (CanonicalExt.embed M),
        CanonicalExt.box (x ⊓ y) ≤ CanonicalExt.box x * CanonicalExt.box y := by
    intro x hx y hy
    rw [CanonicalExt.box_mul_box_on_filter hx hy, CanonicalExt.box_on_filter (filter_inf_mem hx hy)]
    refine le_sInf ?_
    rintro _ ⟨a, b, hxa, hyb, rfl⟩
    have hxyab : x ⊓ y ≤ CanonicalExt.embed M (a ⊓ b) := by
      rw [map_inf]; exact inf_le_inf hxa hyb
    refine le_trans (sInf_le ⟨a ⊓ b, hxyab, rfl⟩) ?_
    exact OrderHomClass.mono (CanonicalExt.embed M) (hM a b)
  have hbox_inf : CanonicalExt.box (u ⊓ v) = CanonicalExt.box u ⊓ CanonicalExt.box v := by
    have h := CanonicalExt.box_sInf ({u, v} : Set (CanonicalExt M))
    simpa [Set.image_pair] using h
  rw [hbox_inf]
  conv_lhs => rw [CanonicalExt.box_eq_sSup_filter u, CanonicalExt.box_eq_sSup_filter v, inf_sSup_eq]
  refine iSup₂_le fun _ hmem1 ↦ ?_
  obtain ⟨y, hy, hyv, rfl⟩ := hmem1
  rw [sSup_inf_eq]
  refine iSup₂_le fun _ hmem2 ↦ ?_
  obtain ⟨x, hx, hxu, rfl⟩ := hmem2
  have hxy : CanonicalExt.box x ⊓ CanonicalExt.box y = CanonicalExt.box (x ⊓ y) := by
    have h := CanonicalExt.box_sInf ({x, y} : Set (CanonicalExt M))
    simpa [Set.image_pair] using h.symm
  rw [hxy]
  exact (hfilter x hx y hy).trans
    (IsPerfectDistribResiduatedLattice.mul_mono (CanonicalExt.box_mono hxu)
      (CanonicalExt.box_mono hyv))

/-- Item 5 (second): canonicity of $\Box p \bullet \Box q \vdash \Box(p \land q)$. -/
theorem canonical_box_mul_to_inf
    (hM : ∀ a b : M, RDMAOps.box a * RDMAOps.box b ≤ RDMAOps.box (a ⊓ b))
    (u v : CanonicalExt M) :
    CanonicalExt.box u * CanonicalExt.box v ≤ CanonicalExt.box (u ⊓ v) := by
  classical
  refine box_mul_box_le_of_filter
    (fun ha hb ↦ CanonicalExt.box_mono (inf_le_inf ha hb))
    (fun x hx y hy ↦ ?_) u v
  rw [CanonicalExt.box_mul_box_on_filter hx hy, CanonicalExt.box_on_filter (filter_inf_mem hx hy)]
  refine le_sInf ?_
  rintro _ ⟨c, hxyc, rfl⟩
  let he := CanonicalExt.isCanonicalExtension (L := M)
  have hx' : ∃ S : Set M, x = sInf (CanonicalExt.embed M '' S) := hx
  have hy' : ∃ T : Set M, y = sInf (CanonicalExt.embed M '' T) := hy
  obtain ⟨S, hS⟩ := hx'
  obtain ⟨T, hT⟩ := hy'
  have hxy_eq : x ⊓ y = sInf (CanonicalExt.embed M '' (S ∪ T)) := by
    rw [hS, hT]
    exact sInf_embed_inf_sInf_embed S T
  have hcomp : sInf (CanonicalExt.embed M '' (S ∪ T)) ≤ sSup (CanonicalExt.embed M '' {c}) := by
    rw [Set.image_singleton, sSup_singleton, ← hxy_eq]
    exact hxyc
  obtain ⟨U', W', hU'sub, hW'sub, hle_raw⟩ := he.compact (S ∪ T) {c} hcomp
  have hle_c : U'.inf id ≤ c := hle_raw.trans (Finset.sup_le fun b hb ↦ by
    have : b ∈ ({c} : Set M) := hW'sub hb
    exact le_of_eq (by simpa using this))
  let S' : Finset M := U'.filter (· ∈ S)
  let T' : Finset M := U'.filter (· ∈ T)
  let a₀ : M := S'.inf id
  let b₀ : M := T'.inf id
  have hxa₀ : x ≤ CanonicalExt.embed M a₀ := by
    rw [hS, ← CanonicalExt.finset_inf_embed_eq]
    refine le_sInf fun _ hmem ↦ ?_
    obtain ⟨a, haS', rfl⟩ := hmem
    exact sInf_le (Set.mem_image_of_mem _ (Finset.mem_filter.mp haS').2)
  have hyb₀ : y ≤ CanonicalExt.embed M b₀ := by
    rw [hT, ← CanonicalExt.finset_inf_embed_eq]
    refine le_sInf fun _ hmem ↦ ?_
    obtain ⟨b, hbT', rfl⟩ := hmem
    exact sInf_le (Set.mem_image_of_mem _ (Finset.mem_filter.mp hbT').2)
  have hab_le : a₀ ⊓ b₀ ≤ U'.inf id := by
    refine Finset.le_inf fun u huU' ↦ ?_
    rw [id_eq]
    rcases hU'sub huU' with huS | huT
    · exact inf_le_of_left_le (Finset.inf_le (Finset.mem_filter.mpr ⟨huU', huS⟩))
    · exact inf_le_of_right_le (Finset.inf_le (Finset.mem_filter.mpr ⟨huU', huT⟩))
  refine le_trans (sInf_le ⟨a₀, b₀, hxa₀, hyb₀, rfl⟩) ?_
  exact OrderHomClass.mono (CanonicalExt.embed M)
    ((hM a₀ b₀).trans (RDMA.box_mono (hab_le.trans hle_c)))

/-- Helper for Item 6 (first):
$\Diamond^\sigma u \cdot^\sigma \Box^\sigma w \le \Diamond^\sigma(u \cdot^\sigma w)$. -/
theorem canonical_dia_mul_box_le_dia_mul
    (hM : ∀ a b : M, RDMAOps.box (ResiduatedLatticeOps.ldiv a b) ≤
      ResiduatedLatticeOps.ldiv (RDMAOps.dia a) (RDMAOps.dia b))
    (u w : CanonicalExt M) :
    CanonicalExt.dia u * CanonicalExt.box w ≤ CanonicalExt.dia (u * w) := by
  classical
  let he := CanonicalExt.isCanonicalExtension (L := M)
  have hM_mul : ∀ a b : M, RDMAOps.dia a * RDMAOps.box b ≤ RDMAOps.dia (a * b) := by
    intro a b
    have hb : b ≤ ResiduatedLatticeOps.ldiv a (a * b) :=
      (ResiduatedLattice.mul_le_iff_le_ldiv a b (a * b)).mp le_rfl
    have hbox : RDMAOps.box b ≤
        ResiduatedLatticeOps.ldiv (RDMAOps.dia a) (RDMAOps.dia (a * b)) :=
      (RDMA.box_mono hb).trans (hM a (a * b))
    exact (ResiduatedLattice.mul_le_iff_le_ldiv (RDMAOps.dia a) (RDMAOps.box b)
      (RDMAOps.dia (a * b))).mpr hbox
  have hfilter : ∀ x ∈ filterElements (CanonicalExt.embed M),
      ∀ z ∈ filterElements (CanonicalExt.embed M),
        CanonicalExt.dia x * CanonicalExt.box z ≤ CanonicalExt.dia (x * z) := by
    intro x hx z hz
    have hdx_f : CanonicalExt.dia x ∈ filterElements (CanonicalExt.embed M) := by
      refine ⟨{c : M | ∃ a : M, x ≤ CanonicalExt.embed M a ∧ c = RDMAOps.dia a}, ?_⟩
      rw [CanonicalExt.dia_on_filter hx]
      ext q
      simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun h _ ⟨c, ⟨a, hxa, hca⟩, hcq⟩ ↦ h _ ⟨a, hxa, hca ▸ hcq.symm⟩,
        fun h _ ⟨a, hxa, hq⟩ ↦
          h _ ⟨RDMAOps.dia a, ⟨a, hxa, (rfl : RDMAOps.dia a = RDMAOps.dia a)⟩, hq.symm⟩⟩
    have hbz_f : CanonicalExt.box z ∈ filterElements (CanonicalExt.embed M) := by
      refine ⟨{c : M | ∃ b : M, z ≤ CanonicalExt.embed M b ∧ c = RDMAOps.box b}, ?_⟩
      rw [CanonicalExt.box_on_filter hz]
      ext q
      simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun h _ ⟨c, ⟨b, hzb, hcb⟩, hcq⟩ ↦ h _ ⟨b, hzb, hcb ▸ hcq.symm⟩,
        fun h _ ⟨b, hzb, hq⟩ ↦
          h _ ⟨RDMAOps.box b, ⟨b, hzb, (rfl : RDMAOps.box b = RDMAOps.box b)⟩, hq.symm⟩⟩
    have hxz_f : x * z ∈ filterElements (CanonicalExt.embed M) :=
      ⟨{d : M | ∃ a b : M, x ≤ CanonicalExt.embed M a ∧ z ≤ CanonicalExt.embed M b ∧
          d = a * b}, by
        rw [CanonicalExt.filter_mul_eq_sInf hx hz]
        ext q
        simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun h _ ⟨d, ⟨a, b, hxa, hzb, hd⟩, hq⟩ ↦ h _ ⟨a, b, hxa, hzb, hd ▸ hq.symm⟩,
          fun h _ ⟨a, b, hxa, hzb, hq⟩ ↦
            h _ ⟨a * b, ⟨a, b, hxa, hzb, (rfl : a * b = a * b)⟩, hq.symm⟩⟩⟩
    rw [CanonicalExt.filter_mul_eq_sInf hdx_f hbz_f, CanonicalExt.dia_on_filter hxz_f]
    refine le_sInf ?_
    rintro _ ⟨c, hxzc, rfl⟩
    have hcomp : sInf (CanonicalExt.embed M ''
        {d : M | ∃ a b : M, x ≤ CanonicalExt.embed M a ∧ z ≤ CanonicalExt.embed M b ∧
          d = a * b}) ≤ sSup (CanonicalExt.embed M '' {c}) := by
      rw [Set.image_singleton, sSup_singleton]
      refine le_trans ?_ hxzc
      rw [CanonicalExt.filter_mul_eq_sInf hx hz]
      refine le_sInf ?_
      rintro _ ⟨a, b, hxa, hzb, rfl⟩
      exact sInf_le ⟨a * b, ⟨a, b, hxa, hzb, (rfl : a * b = a * b)⟩, rfl⟩
    obtain ⟨S', W', hS'sub, hW'sub, hle_raw⟩ := he.compact _ {c} hcomp
    have hle_c : S'.inf id ≤ c := hle_raw.trans (Finset.sup_le fun b hb ↦ by
      have : b ∈ ({c} : Set M) := hW'sub hb
      exact le_of_eq (by simpa using this))
    choose! fa fb hfa hfb hfd using fun d : {d : M // d ∈ S'} ↦ hS'sub d.2
    let a₀ : M := S'.attach.inf fa
    let b₀ : M := S'.attach.inf fb
    have hxa₀ : x ≤ CanonicalExt.embed M a₀ := le_embed_attach_inf S' fa hfa
    have hzb₀ : z ≤ CanonicalExt.embed M b₀ := le_embed_attach_inf S' fb hfb
    have hab_c : a₀ * b₀ ≤ c := by
      refine le_trans (Finset.le_inf fun d hdS' ↦ ?_) hle_c
      have hd_eq : d = fa ⟨d, hdS'⟩ * fb ⟨d, hdS'⟩ := hfd ⟨d, hdS'⟩
      rw [id_eq, hd_eq]
      exact ResiduatedLattice.mul_mono
        (Finset.inf_le (Finset.mem_attach _ ⟨d, hdS'⟩))
        (Finset.inf_le (Finset.mem_attach _ ⟨d, hdS'⟩))
    refine le_trans (sInf_le ⟨RDMAOps.dia a₀, RDMAOps.box b₀, ?_, ?_, rfl⟩) ?_
    · rw [CanonicalExt.dia_on_filter hx]; exact sInf_le ⟨a₀, hxa₀, rfl⟩
    · rw [CanonicalExt.box_on_filter hz]; exact sInf_le ⟨b₀, hzb₀, rfl⟩
    · exact OrderHomClass.mono (CanonicalExt.embed M)
        ((hM_mul a₀ b₀).trans (RDMA.dia_mono hab_c))
  conv_lhs =>
    rw [he.supDense_filter.eq_sSup u, CanonicalExt.box_eq_sSup_filter w,
      CanonicalExt.dia_sSup, IsPerfectDistribResiduatedLattice.sSup_mul]
  refine sSup_le fun _ hmem1 ↦ ?_
  obtain ⟨_, ⟨x, ⟨hx, hxu⟩, rfl⟩, rfl⟩ := hmem1
  dsimp only
  rw [IsPerfectDistribResiduatedLattice.mul_sSup]
  refine sSup_le fun _ hmem2 ↦ ?_
  obtain ⟨_, ⟨z, hz, hzw, rfl⟩, rfl⟩ := hmem2
  dsimp only
  exact (hfilter x hx z hz).trans
    (CanonicalExt.dia_mono (IsPerfectDistribResiduatedLattice.mul_mono hxu hzw))

/-- Item 6 (first): canonicity of $\Box(p \setminus q) \vdash \Diamond p \setminus \Diamond q$. -/
theorem canonical_box_ldiv_to_dia
    (hM : ∀ a b : M, RDMAOps.box (ResiduatedLatticeOps.ldiv a b) ≤
      ResiduatedLatticeOps.ldiv (RDMAOps.dia a) (RDMAOps.dia b))
    (u v : CanonicalExt M) :
    CanonicalExt.box (IsPerfectDistribResiduatedLattice.ldiv u v) ≤
      IsPerfectDistribResiduatedLattice.ldiv (CanonicalExt.dia u) (CanonicalExt.dia v) := by
  rw [← IsPerfectDistribResiduatedLattice.mul_le_iff_le_ldiv]
  refine (canonical_dia_mul_box_le_dia_mul hM u _).trans (CanonicalExt.dia_mono ?_)
  exact (IsPerfectDistribResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mpr le_rfl

/-- Helper for Item 6 (second):
$\Box^\sigma w \cdot^\sigma \Diamond^\sigma u \le \Diamond^\sigma(w \cdot^\sigma u)$. -/
theorem canonical_box_mul_dia_le_dia_mul
    (hM : ∀ a b : M, RDMAOps.box (ResiduatedLatticeOps.rdiv b a) ≤
      ResiduatedLatticeOps.rdiv (RDMAOps.dia b) (RDMAOps.dia a))
    (w u : CanonicalExt M) :
    CanonicalExt.box w * CanonicalExt.dia u ≤ CanonicalExt.dia (w * u) := by
  classical
  let he := CanonicalExt.isCanonicalExtension (L := M)
  have hM_mul : ∀ a b : M, RDMAOps.box b * RDMAOps.dia a ≤ RDMAOps.dia (b * a) := by
    intro a b
    have hb : b ≤ ResiduatedLatticeOps.rdiv (b * a) a :=
      (ResiduatedLattice.mul_le_iff_le_rdiv b a (b * a)).mp le_rfl
    have hbox : RDMAOps.box b ≤
        ResiduatedLatticeOps.rdiv (RDMAOps.dia (b * a)) (RDMAOps.dia a) :=
      (RDMA.box_mono hb).trans (hM a (b * a))
    exact (ResiduatedLattice.mul_le_iff_le_rdiv (RDMAOps.box b) (RDMAOps.dia a)
      (RDMAOps.dia (b * a))).mpr hbox
  have hfilter : ∀ z ∈ filterElements (CanonicalExt.embed M),
      ∀ x ∈ filterElements (CanonicalExt.embed M),
        CanonicalExt.box z * CanonicalExt.dia x ≤ CanonicalExt.dia (z * x) := by
    intro z hz x hx
    have hbz_f : CanonicalExt.box z ∈ filterElements (CanonicalExt.embed M) := by
      refine ⟨{c : M | ∃ b : M, z ≤ CanonicalExt.embed M b ∧ c = RDMAOps.box b}, ?_⟩
      rw [CanonicalExt.box_on_filter hz]
      ext q
      simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun h _ ⟨c, ⟨b, hzb, hcb⟩, hcq⟩ ↦ h _ ⟨b, hzb, hcb ▸ hcq.symm⟩,
        fun h _ ⟨b, hzb, hq⟩ ↦
          h _ ⟨RDMAOps.box b, ⟨b, hzb, (rfl : RDMAOps.box b = RDMAOps.box b)⟩, hq.symm⟩⟩
    have hdx_f : CanonicalExt.dia x ∈ filterElements (CanonicalExt.embed M) := by
      refine ⟨{c : M | ∃ a : M, x ≤ CanonicalExt.embed M a ∧ c = RDMAOps.dia a}, ?_⟩
      rw [CanonicalExt.dia_on_filter hx]
      ext q
      simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun h _ ⟨c, ⟨a, hxa, hca⟩, hcq⟩ ↦ h _ ⟨a, hxa, hca ▸ hcq.symm⟩,
        fun h _ ⟨a, hxa, hq⟩ ↦
          h _ ⟨RDMAOps.dia a, ⟨a, hxa, (rfl : RDMAOps.dia a = RDMAOps.dia a)⟩, hq.symm⟩⟩
    have hzx_f : z * x ∈ filterElements (CanonicalExt.embed M) :=
      ⟨{d : M | ∃ b a : M, z ≤ CanonicalExt.embed M b ∧ x ≤ CanonicalExt.embed M a ∧
          d = b * a}, by
        rw [CanonicalExt.filter_mul_eq_sInf hz hx]
        ext q
        simp only [CanonicalExt.mem_sInf_iff, Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun h _ ⟨d, ⟨b, a, hzb, hxa, hd⟩, hq⟩ ↦ h _ ⟨b, a, hzb, hxa, hd ▸ hq.symm⟩,
          fun h _ ⟨b, a, hzb, hxa, hq⟩ ↦
            h _ ⟨b * a, ⟨b, a, hzb, hxa, (rfl : b * a = b * a)⟩, hq.symm⟩⟩⟩
    rw [CanonicalExt.filter_mul_eq_sInf hbz_f hdx_f, CanonicalExt.dia_on_filter hzx_f]
    refine le_sInf ?_
    rintro _ ⟨c, hzxc, rfl⟩
    have hcomp : sInf (CanonicalExt.embed M ''
        {d : M | ∃ b a : M, z ≤ CanonicalExt.embed M b ∧ x ≤ CanonicalExt.embed M a ∧
          d = b * a}) ≤ sSup (CanonicalExt.embed M '' {c}) := by
      rw [Set.image_singleton, sSup_singleton]
      refine le_trans ?_ hzxc
      rw [CanonicalExt.filter_mul_eq_sInf hz hx]
      refine le_sInf ?_
      rintro _ ⟨b, a, hzb, hxa, rfl⟩
      exact sInf_le ⟨b * a, ⟨b, a, hzb, hxa, (rfl : b * a = b * a)⟩, rfl⟩
    obtain ⟨S', W', hS'sub, hW'sub, hle_raw⟩ := he.compact _ {c} hcomp
    have hle_c : S'.inf id ≤ c := hle_raw.trans (Finset.sup_le fun b hb ↦ by
      have : b ∈ ({c} : Set M) := hW'sub hb
      exact le_of_eq (by simpa using this))
    choose! fb fa hfb hfa hfd using fun d : {d : M // d ∈ S'} ↦ hS'sub d.2
    let b₀ : M := S'.attach.inf fb
    let a₀ : M := S'.attach.inf fa
    have hzb₀ : z ≤ CanonicalExt.embed M b₀ := le_embed_attach_inf S' fb hfb
    have hxa₀ : x ≤ CanonicalExt.embed M a₀ := le_embed_attach_inf S' fa hfa
    have hba_c : b₀ * a₀ ≤ c := by
      refine le_trans (Finset.le_inf fun d hdS' ↦ ?_) hle_c
      have hd_eq : d = fb ⟨d, hdS'⟩ * fa ⟨d, hdS'⟩ := hfd ⟨d, hdS'⟩
      rw [id_eq, hd_eq]
      exact ResiduatedLattice.mul_mono
        (Finset.inf_le (Finset.mem_attach _ ⟨d, hdS'⟩))
        (Finset.inf_le (Finset.mem_attach _ ⟨d, hdS'⟩))
    refine le_trans (sInf_le ⟨RDMAOps.box b₀, RDMAOps.dia a₀, ?_, ?_, rfl⟩) ?_
    · rw [CanonicalExt.box_on_filter hz]; exact sInf_le ⟨b₀, hzb₀, rfl⟩
    · rw [CanonicalExt.dia_on_filter hx]; exact sInf_le ⟨a₀, hxa₀, rfl⟩
    · exact OrderHomClass.mono (CanonicalExt.embed M)
        ((hM_mul a₀ b₀).trans (RDMA.dia_mono hba_c))
  conv_lhs =>
    rw [CanonicalExt.box_eq_sSup_filter w, he.supDense_filter.eq_sSup u,
      CanonicalExt.dia_sSup, IsPerfectDistribResiduatedLattice.sSup_mul]
  refine sSup_le fun _ hmem1 ↦ ?_
  obtain ⟨_, ⟨z, hz, hzw, rfl⟩, rfl⟩ := hmem1
  dsimp only
  rw [IsPerfectDistribResiduatedLattice.mul_sSup]
  refine sSup_le fun _ hmem2 ↦ ?_
  obtain ⟨_, ⟨x, ⟨hx, hxu⟩, rfl⟩, rfl⟩ := hmem2
  dsimp only
  exact (hfilter z hz x hx).trans
    (CanonicalExt.dia_mono (IsPerfectDistribResiduatedLattice.mul_mono hzw hxu))

/-- Item 6 (second): canonicity of $\Box(q / p) \vdash \Diamond q / \Diamond p$. -/
theorem canonical_box_rdiv_to_dia
    (hM : ∀ a b : M, RDMAOps.box (ResiduatedLatticeOps.rdiv b a) ≤
      ResiduatedLatticeOps.rdiv (RDMAOps.dia b) (RDMAOps.dia a))
    (v u : CanonicalExt M) :
    CanonicalExt.box (IsPerfectDistribResiduatedLattice.rdiv v u) ≤
      IsPerfectDistribResiduatedLattice.rdiv (CanonicalExt.dia v) (CanonicalExt.dia u) := by
  rw [← IsPerfectDistribResiduatedLattice.mul_le_iff_le_rdiv]
  refine (canonical_box_mul_dia_le_dia_mul hM _ u).trans (CanonicalExt.dia_mono ?_)
  exact (IsPerfectDistribResiduatedLattice.mul_le_iff_le_rdiv _ _ _).mpr le_rfl

end CanonicalSequents

/-! ### Lemma `\label{canonseq}` and Corollary `\label{structcompelete}` (`Rogozin.tex:535-573`) -/

universe u

/-- The canonical modal storage and structural sequents $\Gamma$ of Lemma `\label{canonseq}`
(`Rogozin.tex:537-542`) instantiated at two distinct propositional variables `p ≠ q`. -/
def storageSequents {P : Type*} (p q : P) : Set (Sequent P) :=
  { ⟨.mul (.box (.var p)) (.var q), .mul (.var q) (.box (.var p))⟩,
    ⟨.mul (.var q) (.box (.var p)), .mul (.box (.var p)) (.var q)⟩,
    ⟨.box (.var p), .mul (.box (.var p)) (.box (.var p))⟩,
    ⟨.mul (.box (.var p)) (.var q), .mul (.mul (.box (.var p)) (.var q)) (.box (.var p))⟩,
    ⟨.mul (.var q) (.box (.var p)), .mul (.mul (.box (.var p)) (.var q)) (.box (.var p))⟩,
    ⟨.box (.var p), .one⟩,
    ⟨.box (.and (.var p) (.var q)), .mul (.box (.var p)) (.box (.var q))⟩,
    ⟨.mul (.box (.var p)) (.box (.var q)), .box (.and (.var p) (.var q))⟩,
    ⟨.box (.ldiv (.var p) (.var q)), .ldiv (.diamond (.var p)) (.diamond (.var q))⟩,
    ⟨.box (.rdiv (.var p) (.var q)), .rdiv (.diamond (.var p)) (.diamond (.var q))⟩ }

/-- **Lemma `\label{canonseq}`** (`Rogozin.tex:535-567`): for any subset $\Delta \subseteq \Gamma$
of the storage and structural sequents, the extension $\mathbf{L}_{\mathbf{K}} \oplus \Delta$ is
canonical. -/
theorem isCanonicalLogic_logicPlus_storageSequents {P : Type u}
    {p q : P} (hpq : p ≠ q) {Δ : Set (Sequent P)} (hΔ : Δ ⊆ storageSequents p q) :
    IsCanonicalLogic.{u, u} (logicPlus Δ) := by
  classical
  intro M _ hM_valid _ s hs
  have hsub : ∀ {t : Sequent P}, t ∈ logicPlus Δ →
      t ∈ algClassLog.{u, u} (P := P) {⟨CanonicalExt M⟩} := by
    intro t ht
    induction ht with
    | of_minimal hmin =>
      intro N hN
      rcases Set.mem_singleton_iff.mp hN with rfl
      exact minimalLogic_valid_in_RDMA (CanonicalExt M) _ hmin
    | of_axiom htΔ =>
      intro N hN
      rcases Set.mem_singleton_iff.mp hN with rfl
      have htM : RDMA.ValidSequent M _ := hM_valid _ (ExtDerivable.of_axiom htΔ)
      have htΓ := hΔ htΔ
      simp only [storageSequents, Set.mem_insert_iff, Set.mem_singleton_iff] at htΓ
      rcases htΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro v
        refine canonical_box_mul_comm_left (fun a b ↦ ?_) (v p) (v q)
        simpa [hpq.symm] using htM (fun x ↦ if x = p then a else b)
      · intro v
        refine canonical_box_mul_comm_right (fun a b ↦ ?_) (v p) (v q)
        simpa [hpq.symm] using htM (fun x ↦ if x = p then a else b)
      · intro v
        refine canonical_box_contraction (fun a ↦ ?_) (v p)
        simpa using htM (fun _ ↦ a)
      · intro v
        refine canonical_nc_contraction_left (fun a b ↦ ?_) (v p) (v q)
        simpa [hpq.symm] using htM (fun x ↦ if x = p then a else b)
      · intro v
        refine canonical_nc_contraction_right (fun a b ↦ ?_) (v p) (v q)
        simpa [hpq.symm] using htM (fun x ↦ if x = p then a else b)
      · intro v
        refine canonical_box_weakening (fun a ↦ ?_) (v p)
        simpa using htM (fun _ ↦ a)
      · intro v
        refine canonical_box_inf_to_mul (fun a b ↦ ?_) (v p) (v q)
        simpa [hpq.symm] using htM (fun x ↦ if x = p then a else b)
      · intro v
        refine canonical_box_mul_to_inf (fun a b ↦ ?_) (v p) (v q)
        simpa [hpq.symm] using htM (fun x ↦ if x = p then a else b)
      · intro v
        refine canonical_box_ldiv_to_dia (fun a b ↦ ?_) (v p) (v q)
        simpa [hpq.symm] using htM (fun x ↦ if x = p then a else b)
      · intro v
        refine canonical_box_rdiv_to_dia (fun a b ↦ ?_) (v p) (v q)
        simpa [hpq.symm] using htM (fun x ↦ if x = p then b else a)
    | cut _ _ ih1 ih2 =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).cut ih1 ih2
    | subst σ _ ih =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).subst_closed σ ih
    | or_elim _ _ ih1 ih2 =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).or_elim ih1 ih2
    | and_intro _ _ ih1 ih2 =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).and_intro ih1 ih2
    | ldiv_to _ ih =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).ldiv_adj.mp ih
    | ldiv_from _ ih =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).ldiv_adj.mpr ih
    | rdiv_to _ ih =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).rdiv_adj.mp ih
    | rdiv_from _ ih =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).rdiv_adj.mpr ih
    | box_mono _ ih =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).box_mono ih
    | diamond_mono _ ih =>
      exact (isSubstructuralModalLogic_algClassLog.{u, u} P {⟨CanonicalExt M⟩}).diamond_mono ih
  exact hsub hs ⟨CanonicalExt M⟩ rfl

/-- **Corollary `\label{structcompelete}`** (`Rogozin.tex:571-573`): for any subset
$\Delta \subseteq \Gamma$ of the canonical storage and structural sequents, the extension
$\mathbf{L}_{\mathbf{K}} \oplus \Delta$ is Kripke complete. -/
theorem isKripkeComplete_logicPlus_storageSequents {P : Type u} [Infinite P]
    {p q : P} (hpq : p ≠ q) {Δ : Set (Sequent P)} (hΔ : Δ ⊆ storageSequents p q) :
    IsKripkeComplete.{u} (logicPlus Δ) :=
  canonical_isKripkeComplete (logicPlus Δ) (isSubstructuralModalLogic_logicPlus Δ)
    (isCanonicalLogic_logicPlus_storageSequents hpq hΔ)

end Papers.arxiv_2003_09975
