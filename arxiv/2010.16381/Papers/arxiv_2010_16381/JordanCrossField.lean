/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.JordanCurve.Enclosure
public import Papers.arxiv_2010_16381.CrossField

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# Planar Index Conservation on General and Perforated Jordan Domains

This module generalizes the multi-boundary planar index conservation (Eq. (6))
and total cross-field singularity index (Eq. (10)) identities of `arXiv:2010.16381`
(Sections 2.4–2.5) from perforated disks to arbitrary planar Jordan domains and perforated Jordan
domains, via the Schoenflies theorem (`TauCeti.IsJordanCurve.exists_homeomorph_image_sphere`) and
local homology naturality (`TauCeti.HomologicalOrientation.localIndex_comap`).

## Main declarations

- `Papers.arxiv_2010_16381.IsPosJordanParam`: positive (counterclockwise) boundary orientation
  predicate for a homeomorphism `Circle ≃ₜ Γ` onto a planar Jordan curve `Γ`.
- `Papers.arxiv_2010_16381.sphereCircleEquiv`, `Papers.arxiv_2010_16381.isPosJordanParam_sphere`,
  `Papers.arxiv_2010_16381.IsPosJordanParam.circleDegree_eq_one_of_mem_jordanInside`:
  standard circle parametrization, positivity, and interior-point independence of radial degree.
- `Papers.arxiv_2010_16381.jordanCircleDegree_eq_sum_vectorFieldIndex`: Poincaré–Hopf boundary
  degree formula on any planar Jordan domain.
- `Papers.arxiv_2010_16381.jordanDomain_circleDegree_eq_sum_interior_index_add_sum_hole`,
  `Papers.arxiv_2010_16381.jordanDomain_circleDegree_eq_sum_interior_index_sub_sum_cw_hole`,
  `Papers.arxiv_2010_16381.jordanDomain_crossField_total_index_eq_four_sub_four_mul`:
  multi-boundary index conservation (Eq. (6)) for both counterclockwise and
  clockwise internal Jordan holes and cross-field total index identity (Eq. (10)).
- `Papers.arxiv_2010_16381.ellipseLinEquiv`,
  `Papers.arxiv_2010_16381.jordanDomain_ellipse_with_hole_witness`: non-circular axis-aligned
  ellipse with an off-center disk hole jointly witnessing all hypotheses of the general theorems.
-/

public section

noncomputable section

open Bundle CategoryTheory Complex Metric Module PaperLib PaperLib.PoincareHopf Real Set
open TauCeti TauCeti.Manifold Topology
open scoped ComplexConjugate Manifold Topology unitInterval

namespace Papers.arxiv_2010_16381

/-- Positive (counterclockwise) boundary orientation predicate for a homeomorphic parametrization
`β : Circle ≃ₜ Γ` of a planar Jordan curve `Γ ⊆ ℂ`: the normalized direction
`w ↦ (β w - z₀) / ‖β w - z₀‖` relative to an interior point `z₀ ∈ jordanInside Γ` has mapping
degree `1`. -/
def IsPosJordanParam (Γ : Set ℂ) (β : Circle ≃ₜ Γ) : Prop :=
  ∃ z₀ ∈ jordanInside Γ, ∃ u : C(Circle, Circle),
    (∀ w : Circle, (u w : ℂ) = (‖(β w : ℂ) - z₀‖⁻¹ : ℝ) • ((β w : ℂ) - z₀)) ∧
    u.circleDegree = 1

/-- Definitional unfolding of `IsPosJordanParam`. -/
theorem isPosJordanParam_def (Γ : Set ℂ) (β : Circle ≃ₜ Γ) :
    IsPosJordanParam Γ β ↔
      ∃ z₀ ∈ jordanInside Γ, ∃ u : C(Circle, Circle),
        (∀ w : Circle, (u w : ℂ) = (‖(β w : ℂ) - z₀‖⁻¹ : ℝ) • ((β w : ℂ) - z₀)) ∧
        u.circleDegree = 1 :=
  Iff.rfl

/-- Filled hull of any planar sphere `Metric.sphere c r` (`0 ≤ r`) equals `Metric.closedBall c r`.
-/
private lemma filledHull_sphere_eq_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    filledHull (Metric.sphere c r) = Metric.closedBall c r :=
  TauCeti.filledHull_sphere c hr

/-- Jordan inside of any planar sphere `Metric.sphere c r` (`0 ≤ r`) equals `Metric.ball c r`. -/
theorem jordanInside_sphere_eq_ball (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    jordanInside (Metric.sphere c r) = Metric.ball c r := by
  ext z
  rw [mem_jordanInside_iff, filledHull_sphere_eq_closedBall c hr, mem_closedBall, mem_sphere,
    mem_ball]
  exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2, fun h ↦ ⟨h.le, h.ne⟩⟩

/-- Helper continuous map `(β w - z) / ‖β w - z‖` for any `z ∉ Γ`. -/
private def jordanDirMap {Γ : Set ℂ} (β : Circle ≃ₜ Γ) {z : ℂ} (hz : z ∉ Γ) :
    C(Circle, Circle) where
  toFun w := unitCircleOfNeZero ((β w : ℂ) - z)
    (sub_ne_zero.2 fun h ↦ hz (by have hw : (β w : ℂ) = z := h; exact hw ▸ (β w).2))
  continuous_toFun :=
    continuous_unitCircleOfNeZero
      ((continuous_subtype_val.comp β.continuous).sub continuous_const)
      (fun w ↦ sub_ne_zero.2 fun h ↦ hz (by have hw : (β w : ℂ) = z := h; exact hw ▸ (β w).2))

private theorem jordanDirMap_apply {Γ : Set ℂ} (β : Circle ≃ₜ Γ) {z : ℂ} (hz : z ∉ Γ)
    (w : Circle) :
    ((jordanDirMap β hz w : Circle) : ℂ) = (‖(β w : ℂ) - z‖⁻¹ : ℝ) • ((β w : ℂ) - z) := by
  simp [jordanDirMap]

/-- Local homological orientation of `ℂ` matching `DiskIndex.lean` so we can compose with
`TauCeti.HomologicalOrientation.localIndex_comap`. -/
private def localComplexManifoldOri : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin 2) :=
  Manifold.Orientation.model
    (Module.finBasisOfFinrankEq ℝ ℂ Complex.finrank_real_complex).orientation
    (by rw [Fintype.card_fin, Complex.finrank_real_complex])

private def localComplexHomologicalOri : HomologicalOrientation ℂ ℂ 2 :=
  localComplexManifoldOri.toHomologicalOrientation Complex.finrank_real_complex

/-- On `ℂ`, `planarVectorFieldIndex` agrees with `localComplexHomologicalOri.localIndex` at any
isolated zero. -/
private theorem planarVectorFieldIndex_eq_localIndex (g : C(ℂ, ℂ)) {z : ℂ} (hgz : g z = 0)
    {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U) (hUz : ∀ w ∈ U, g w = 0 → w = z) :
    planarVectorFieldIndex g.continuous z =
      localComplexHomologicalOri.localIndex localComplexHomologicalOri g z := by
  let hC : finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let ori := (Module.finBasisOfFinrankEq ℝ ℂ hC).orientation
  let oM := localComplexManifoldOri
  let oH := localComplexHomologicalOri
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (0 : ℂ)
  have he_base : e.baseSet = univ := rfl
  have he_snd : ∀ (x : ℂ) (w : TangentSpace 𝓘(ℝ, ℂ) x), (e (TotalSpace.mk' ℂ x w)).2 = w := by
    intro x w
    rw [TangentBundle.trivializationAt_apply_tangentCoordChange, tangentCoordChange_def,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    have hcomp : (extChartAt 𝓘(ℝ, ℂ) (0 : ℂ) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) = id := rfl
    rw [hcomp, fderiv_id]; rfl
  have ho_eq : ∀ (x : ℂ) (hx : x ∈ e.baseSet),
      e.mapOrientation (Fin 2) hx (oM.toVectorBundleOrientation x) = ori := fun x hx ↦ by
    dsimp only [oM, localComplexManifoldOri]
    erw [Manifold.Orientation.toVectorBundleOrientation_apply,
      Manifold.Orientation.orientationAt_model, Trivialization.mapOrientation_apply]
    have hlid : e.linearEquivAt ℝ x hx = LinearEquiv.refl ℝ ℂ := by ext w; exact he_snd x w
    erw [hlid, _root_.Orientation.map_refl]; rfl
  have hgen : ∀ (f : C(ℂ, ℂ)) {x₀ : ℂ} (hfx₀ : f x₀ = 0) {W : Set ℂ} (hW : IsOpen W)
      (hx₀ : x₀ ∈ W) (hWx₀ : ∀ w ∈ W, f w = 0 → w = x₀),
      planarVectorFieldIndex f.continuous x₀ • (ori.localOrientation hC).val =
        oH.localIndex oH f x₀ • (oH 0).val := by
    intro f x₀ hfx₀ W hW hx₀ hWx₀
    have hsec := oM.toVectorBundleOrientation.localHomologyMap_eq_sectionIndex_smul hC oH
      (continuous_totalSpaceMk_model f.continuous) e hW hx₀ hWx₀ (by simp [he_base])
      (fun x _ ↦ ho_eq x (by simp [he_base])) (f.restrict W) (fun x ↦ (he_snd x.1 (f x.1)).symm)
      (fun x hx ↦ Subtype.ext (hWx₀ x.1 x.2 (by simpa using hx)))
    have hloc := oH.localHomologyMap_restrict_localOrientationEquiv_symm oH f hfx₀ hW hx₀ hWx₀
    rw [planarVectorFieldIndex_def,
      vectorFieldIndex_eq_sectionIndex hC oM (continuous_totalSpaceMk_model f.continuous) x₀]
    exact hsec.symm.trans hloc
  have hori_eq : (ori.localOrientation hC).val = (oH 0).val := by
    have hid := hgen (ContinuousMap.id ℂ) rfl isOpen_univ (mem_univ 0) (fun _ _ h ↦ h)
    have hvf : planarVectorFieldIndex (v := fun x : ℂ ↦ x) continuous_id (0 : ℂ) = 1 :=
      source_index.1
    change planarVectorFieldIndex (v := fun x : ℂ ↦ x) continuous_id (0 : ℂ) •
        (ori.localOrientation hC).val =
      oH.localIndex oH (ContinuousMap.id ℂ) 0 • (oH 0).val at hid
    rw [hvf, oH.localIndex_id hC 0, one_zsmul, one_zsmul] at hid
    exact hid
  have hmain := hgen g hgz hU hz hUz
  rw [hori_eq] at hmain
  exact oH.zsmul_left_injective hC 0 hmain

/-- Complex conjugation reverses `localComplexHomologicalOri`. -/
private theorem localComplexHomologicalOri_comap_conj :
    localComplexHomologicalOri.comap Complex.conjCLE.toHomeomorph.isOpenEmbedding =
      -localComplexHomologicalOri := by
  let oH := localComplexHomologicalOri
  let conjH : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  let conjC : C(ℂ, ℂ) := ⟨conjH, conjH.continuous⟩
  rcases oH.eq_or_eq_neg Complex.finrank_real_complex (oH.comap conjH.isOpenEmbedding) with
    heq | heq
  · exfalso
    have hidx : oH.localIndex oH conjC (0 : ℂ) = -1 := by
      have h1 := planarVectorFieldIndex_eq_localIndex conjC
        (map_zero Complex.conjCLE) isOpen_univ (mem_univ 0)
        (fun w _ hw ↦ by simpa [conjC, conjH] using hw)
      rw [← h1]
      exact saddle_index.1
    have hcomap := TauCeti.HomologicalOrientation.localIndex_comap
      Complex.finrank_real_complex oH oH conjH.isOpenEmbedding IsOpenEmbedding.id
      (f := conjC) (g := ContinuousMap.id ℂ) (x := (0 : ℂ))
      (Filter.Eventually.of_forall fun z ↦ by simp [conjC, conjH])
    rw [heq, HomologicalOrientation.comap_id,
      HomologicalOrientation.localIndex_id _ Complex.finrank_real_complex, hidx] at hcomap
    norm_num at hcomap
  · exact heq

/-- **Orientation-preserving Schoenflies theorem**: every planar Jordan curve `Γ ⊆ ℂ` admits a
self-homeomorphism `ψ : ℂ ≃ₜ ℂ` mapping `sphere 0 1` onto `Γ`, `ball 0 1` onto `jordanInside Γ`,
and `closedBall 0 1` onto `filledHull Γ` while preserving `localComplexHomologicalOri`. -/
private theorem exists_orientationPreserving_schoenflies {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) :
    ∃ ψ : ℂ ≃ₜ ℂ,
      ψ '' sphere 0 1 = Γ ∧
      ψ '' ball 0 1 = jordanInside Γ ∧
      ψ '' closedBall 0 1 = filledHull Γ ∧
      localComplexHomologicalOri.comap ψ.isOpenEmbedding = localComplexHomologicalOri := by
  obtain ⟨e, he_s, he_b, he_cb⟩ := hΓ.exists_homeomorph_image_sphere
  let oH := localComplexHomologicalOri
  rcases oH.eq_or_eq_neg Complex.finrank_real_complex (oH.comap e.isOpenEmbedding) with
    heq | heq
  · exact ⟨e, he_s, by rwa [jordanInside_def], he_cb, heq⟩
  · let conjH : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
    let ψ : ℂ ≃ₜ ℂ := conjH.trans e
    have hconj_s : conjH '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
      ext z; simp only [mem_image, mem_sphere_zero_iff_norm, conjH]
      exact ⟨fun ⟨w, hw, h⟩ ↦ by subst h; simp [hw],
        fun hz ↦ ⟨conj z, by simpa using hz, Complex.conj_conj z⟩⟩
    have hconj_b : conjH '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
      ext z; simp only [mem_image, mem_ball_zero_iff, conjH]
      exact ⟨fun ⟨w, hw, h⟩ ↦ by subst h; simp [hw],
        fun hz ↦ ⟨conj z, by simpa using hz, Complex.conj_conj z⟩⟩
    have hconj_cb : conjH '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1 := by
      ext z; simp only [mem_image, mem_closedBall_zero_iff, conjH]
      exact ⟨fun ⟨w, hw, h⟩ ↦ by subst h; simp [hw],
        fun hz ↦ ⟨conj z, by simpa using hz, Complex.conj_conj z⟩⟩
    refine ⟨ψ, ?_, ?_, ?_, ?_⟩
    · change (e ∘ conjH) '' sphere 0 1 = Γ; rw [Set.image_comp, hconj_s, he_s]
    · change (e ∘ conjH) '' ball 0 1 = jordanInside Γ
      rw [Set.image_comp, hconj_b, he_b, jordanInside_def]
    · change (e ∘ conjH) '' closedBall 0 1 = filledHull Γ; rw [Set.image_comp, hconj_cb, he_cb]
    · rw [← oH.comap_comap_of_comp_eq e.isOpenEmbedding conjH.isOpenEmbedding ψ.isOpenEmbedding
        rfl, heq, HomologicalOrientation.comap_neg, localComplexHomologicalOri_comap_conj, neg_neg]

/-- Orientation-preserving self-homeomorphisms of `ℂ` preserve `planarVectorFieldIndex`. -/
private theorem planarVectorFieldIndex_comp_homeomorph {ψ : ℂ ≃ₜ ℂ}
    (hψ : localComplexHomologicalOri.comap ψ.isOpenEmbedding = localComplexHomologicalOri)
    {g : ℂ → ℂ} (hg : Continuous g) {w : ℂ} (hw_zero : g (ψ w) = 0)
    {U : Set ℂ} (hU : IsOpen U) (hw : w ∈ U) (hUw : ∀ x ∈ U, g (ψ x) = 0 → x = w) :
    planarVectorFieldIndex (hg.comp ψ.continuous) w = planarVectorFieldIndex hg (ψ w) := by
  let gC : C(ℂ, ℂ) := ⟨g, hg⟩
  let gψC : C(ℂ, ℂ) := ⟨g ∘ ψ, hg.comp ψ.continuous⟩
  have h1 := planarVectorFieldIndex_eq_localIndex gψC hw_zero hU hw hUw
  have h2 := planarVectorFieldIndex_eq_localIndex gC hw_zero (ψ.isOpenMap U hU)
    (Set.mem_image_of_mem ψ hw) (fun y hy hy0 ↦ by
      rcases hy with ⟨x, hx, rfl⟩
      rw [hUw x hx hy0])
  have hcomap := TauCeti.HomologicalOrientation.localIndex_comap Complex.finrank_real_complex
    localComplexHomologicalOri localComplexHomologicalOri ψ.isOpenEmbedding IsOpenEmbedding.id
    (f := gψC) (g := gC) (x := w) (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hψ, HomologicalOrientation.comap_id] at hcomap
  change planarVectorFieldIndex gψC.continuous w = planarVectorFieldIndex gC.continuous (ψ w)
  rw [h1, h2, hcomap]

/-- Canonical homeomorphism `Circle ≃ₜ ψ '' sphere 0 1` induced by `ψ : ℂ ≃ₜ ℂ`. -/
private def schoenfliesBoundaryEquiv (ψ : ℂ ≃ₜ ℂ) : Circle ≃ₜ ↥(ψ '' sphere (0 : ℂ) 1) where
  toFun w := ⟨ψ (w : ℂ), ⟨w, mem_sphere_zero_iff_norm.2 (Circle.norm_coe w), rfl⟩⟩
  invFun z := ⟨ψ.symm z.1, mem_sphere_zero_iff_norm.2 (by
    rcases z.2 with ⟨w, hw, hzw⟩
    rw [← hzw, ψ.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.1 hw)⟩
  left_inv w := Circle.coe_injective (ψ.symm_apply_apply (w : ℂ))
  right_inv z := Subtype.ext (ψ.apply_symm_apply z.1)
  continuous_toFun := (ψ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- For an orientation-preserving Schoenflies map `ψ`, `w ↦ unitize (ψ w - ψ 0)` on `Circle`
has mapping degree `1`. -/
private theorem circleDegree_schoenflies_sub_center {ψ : ℂ ≃ₜ ℂ}
    (hψ : localComplexHomologicalOri.comap ψ.isOpenEmbedding = localComplexHomologicalOri) :
    let h0 : ψ 0 ∉ ψ '' sphere (0 : ℂ) 1 := by
      rintro ⟨w, hw, h⟩
      have hw0 : w = 0 := ψ.injective h
      subst hw0; simp at hw
    (jordanDirMap (schoenfliesBoundaryEquiv ψ) h0).circleDegree = 1 := by
  intro h0
  let g₀ : ℂ → ℂ := fun z ↦
    if ‖z‖ ≤ 1 then ψ z - ψ 0 else (‖z‖ : ℂ) * (ψ ((‖z‖⁻¹ : ℝ) • z) - ψ 0)
  have hg₀_cont : Continuous g₀ := by
    have hcont1 : ContinuousOn (fun z : ℂ ↦ ψ z - ψ 0) {z : ℂ | ‖z‖ ≤ 1} :=
      (ψ.continuous.sub continuous_const).continuousOn
    have hcont2 : ContinuousOn (fun z : ℂ ↦ (‖z‖ : ℂ) * (ψ ((‖z‖⁻¹ : ℝ) • z) - ψ 0))
        {z : ℂ | 1 ≤ ‖z‖} :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn.mul
        ((ψ.continuous.comp_continuousOn <|
          ((continuous_norm.continuousOn.inv₀ fun z hz ↦ by
            have h1 : 1 ≤ ‖z‖ := hz; linarith)).smul continuousOn_id).sub continuousOn_const)
    rw [← continuousOn_univ, ← show {z : ℂ | ‖z‖ ≤ 1} ∪ {z : ℂ | 1 ≤ ‖z‖} = Set.univ
      by ext z; simp [le_total]]
    refine ContinuousOn.union_of_isClosed
      (hcont1.congr fun z hz ↦ by have h1 : ‖z‖ ≤ 1 := hz; simp [g₀, h1])
      (hcont2.congr fun z hz ↦ by
        have h1 : 1 ≤ ‖z‖ := hz
        by_cases hle : ‖z‖ ≤ 1
        · simp [g₀, le_antisymm hle h1]
        · simp [g₀, hle])
      (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
  have hZ_iff : ∀ z : ℂ, z ∈ ({0} : Finset ℂ) ↔ g₀ z = 0 := fun z ↦ by
    simp only [Finset.mem_singleton]
    by_cases hle : ‖z‖ ≤ 1
    · simp [g₀, hle, sub_eq_zero, ψ.injective.eq_iff]
    · have hgt : 1 < ‖z‖ := lt_of_not_ge hle
      have hz0 : ‖z‖ ≠ 0 := by linarith
      have hunit : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)), inv_mul_cancel₀ hz0]
      have hne : g₀ z ≠ 0 := by
        simp only [g₀, hle, ↓reduceIte, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, hz0, false_or,
          sub_eq_zero]
        intro h
        have heq : (‖z‖⁻¹ : ℝ) • z = 0 := ψ.injective h
        rw [heq, norm_zero] at hunit; norm_num at hunit
      exact ⟨fun hz ↦ by subst hz; norm_num at hgt, fun hg0 ↦ absurd hg0 hne⟩
  have hZ_ball : ∀ z ∈ ({0} : Finset ℂ), ‖z‖ < 1 := fun z hz ↦ by
    rw [Finset.mem_singleton] at hz; subst hz; norm_num
  have hu : ∀ w : Circle, (jordanDirMap (schoenfliesBoundaryEquiv ψ) h0 w : ℂ) =
      (‖g₀ w‖⁻¹ : ℝ) • g₀ w := fun w ↦ by
    have hs : (schoenfliesBoundaryEquiv ψ w : ℂ) = ψ (w : ℂ) := rfl
    rw [jordanDirMap_apply, hs]
    simp [g₀, Circle.norm_coe]
  rw [PaperLib.PoincareHopf.circleDegree_eq_sum_vectorFieldIndex hg₀_cont hZ_iff hZ_ball _ hu,
    Finset.sum_singleton]
  have hev : g₀ =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z - ψ 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    simp [g₀, le_of_lt (mem_ball_zero_iff.1 hz)]
  have hidx_eq : planarVectorFieldIndex hg₀_cont 0 =
      localComplexHomologicalOri.localIndex localComplexHomologicalOri ⟨g₀, hg₀_cont⟩ 0 :=
    planarVectorFieldIndex_eq_localIndex ⟨g₀, hg₀_cont⟩ (by simp [g₀]) isOpen_univ (mem_univ 0)
      (fun w _ hw ↦ Finset.mem_singleton.1 ((hZ_iff w).2 hw))
  have hcomap := TauCeti.HomologicalOrientation.localIndex_comap Complex.finrank_real_complex
    localComplexHomologicalOri localComplexHomologicalOri ψ.isOpenEmbedding IsOpenEmbedding.id
    (f := (⟨g₀, hg₀_cont⟩ : C(ℂ, ℂ)))
    (g := (ContinuousMap.addRight (-ψ 0) : C(ℂ, ℂ))) (x := (0 : ℂ))
    (by
      filter_upwards [hev] with z hz
      change ψ z + (-ψ 0) = g₀ z
      rw [hz]; ring)
  rw [hψ, HomologicalOrientation.comap_id,
    HomologicalOrientation.localIndex_addRight _ Complex.finrank_real_complex] at hcomap
  rw [planarVectorFieldIndex_def] at hidx_eq
  rw [hidx_eq, hcomap]

/-- Standard counterclockwise circle homeomorphism `Circle ≃ₜ Metric.sphere c r` for `0 < r`. -/
def sphereCircleEquiv (c : ℂ) {r : ℝ} (hr : 0 < r) : Circle ≃ₜ Metric.sphere c r where
  toFun w := ⟨c + (r : ℂ) * (w : ℂ), by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]⟩
  invFun z := ⟨((r⁻¹ : ℝ) : ℂ) * ((z : ℂ) - c), mem_sphere_zero_iff_norm.2 (by
    have hz : ‖(z : ℂ) - c‖ = r := mem_sphere_iff_norm.1 z.2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le), hz,
      inv_mul_cancel₀ hr.ne'])⟩
  left_inv w := by
    apply Circle.coe_injective; simp; field_simp [hr.ne']
  right_inv z := by
    apply Subtype.ext; dsimp; push_cast; field_simp [hr.ne']; ring
  continuous_toFun :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_const.mul (continuous_subtype_val.sub continuous_const)).subtype_mk _

/-- The standard circle parametrization `sphereCircleEquiv c hr` is positively oriented. -/
theorem isPosJordanParam_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPosJordanParam (Metric.sphere c r) (sphereCircleEquiv c hr) := by
  have hc_in : c ∈ jordanInside (Metric.sphere c r) := by
    rw [jordanInside_sphere_eq_ball c hr.le]; exact mem_ball_self hr
  refine ⟨c, hc_in, ContinuousMap.id Circle, fun w ↦ ?_, ContinuousMap.circleDegree_id⟩
  have hnorm : ‖(sphereCircleEquiv c hr w : ℂ) - c‖ = r := by
    change ‖(c + (r : ℂ) * (w : ℂ)) - c‖ = r
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Circle.norm_coe, mul_one]
  rw [ContinuousMap.id_apply, hnorm]
  change (w : ℂ) = (r⁻¹ : ℝ) • ((c + (r : ℂ) * (w : ℂ)) - c)
  simp [Complex.real_smul]; field_simp [hr.ne']

/-- **Interior-point independence of radial degree**: if `β : Circle ≃ₜ Γ` satisfies
`IsPosJordanParam Γ β` on a Jordan curve `Γ`, then for *every* `z₀ ∈ jordanInside Γ`, the
normalized direction `w ↦ (β w - z₀) / ‖β w - z₀‖` has `circleDegree = 1`. -/
theorem IsPosJordanParam.circleDegree_eq_one_of_mem_jordanInside {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    {β : Circle ≃ₜ Γ} (hpos : IsPosJordanParam Γ β) {z₀ : ℂ} (hz₀ : z₀ ∈ jordanInside Γ)
    (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) = (‖(β w : ℂ) - z₀‖⁻¹ : ℝ) • ((β w : ℂ) - z₀)) :
    u.circleDegree = 1 := by
  rcases hpos with ⟨z₁, hz₁, u₁, hu₁, hdeg₁⟩
  obtain ⟨γ, hγ⟩ := hΓ.isPathConnected_jordanInside.joinedIn z₀ hz₀ z₁ hz₁
  have hnot : ∀ t : I, γ t ∉ Γ := fun t ht ↦
    (disjoint_jordanInside_self Γ).notMem_of_mem_left (hγ t) ht
  let H : ContinuousMap.Homotopy u u₁ :=
    { toFun := fun p ↦ unitCircleOfNeZero ((β p.2 : ℂ) - γ p.1)
        (sub_ne_zero.2 fun h ↦ hnot p.1 (by
          have hw : (β p.2 : ℂ) = γ p.1 := h
          exact hw ▸ (β p.2).2))
      continuous_toFun := continuous_unitCircleOfNeZero
        ((continuous_subtype_val.comp (β.continuous.comp continuous_snd)).sub
          (γ.continuous.comp continuous_fst))
        (fun p ↦ sub_ne_zero.2 fun h ↦ hnot p.1 (by
          have hw : (β p.2 : ℂ) = γ p.1 := h
          exact hw ▸ (β p.2).2))
      map_zero_left := fun w ↦ Circle.coe_injective <| by simp [hu w, γ.source]
      map_one_left := fun w ↦ Circle.coe_injective <| by simp [hu₁ w, γ.target] }
  rw [ContinuousMap.circleDegree_eq_of_homotopic ⟨H⟩, hdeg₁]

/-- **General Jordan-domain Poincaré–Hopf theorem**: for any planar Jordan curve `Γ ⊆ ℂ` with
positive boundary parametrization `β : Circle ≃ₜ Γ`, continuous planar vector field `g : ℂ → ℂ`
whose zero set in `filledHull Γ` is a finite set `Z ⊆ jordanInside Γ`, the boundary mapping
degree `(g ∘ β) / ‖g ∘ β‖` equals `∑ z ∈ Z, planarVectorFieldIndex hg z`. -/
theorem jordanCircleDegree_eq_sum_vectorFieldIndex {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    {β : Circle ≃ₜ Γ} (hpos : IsPosJordanParam Γ β) {g : ℂ → ℂ} (hg : Continuous g)
    {Z : Finset ℂ} (hZ : ∀ z ∈ filledHull Γ, z ∈ Z ↔ g z = 0)
    (hZin : ∀ z ∈ Z, z ∈ jordanInside Γ) (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) = (‖g (β w)‖⁻¹ : ℝ) • g (β w)) :
    u.circleDegree = ∑ z ∈ Z, planarVectorFieldIndex hg z := by
  classical
  obtain ⟨ψ, hψ_s, hψ_b, hψ_cb, hψ_ori⟩ := exists_orientationPreserving_schoenflies hΓ
  let e_s := schoenfliesBoundaryEquiv ψ
  let τ : Circle ≃ₜ Circle := (β.trans (Homeomorph.setCongr hψ_s.symm)).trans e_s.symm
  have hτ_deg : (τ : C(Circle, Circle)).circleDegree = 1 := by
    have h0 : ψ 0 ∈ jordanInside Γ := by
      rw [← hψ_b]; exact Set.mem_image_of_mem ψ (mem_ball_self zero_lt_one)
    have h0_not : ψ 0 ∉ ψ '' sphere (0 : ℂ) 1 := by
      rintro ⟨w, hw, h⟩; have hw0 : w = 0 := ψ.injective h; subst hw0; simp at hw
    let uψ : C(Circle, Circle) := jordanDirMap e_s h0_not
    have hcomp_eq : ∀ w : Circle,
        ((uψ.comp (τ : C(Circle, Circle)) w : Circle) : ℂ) =
          (‖(β w : ℂ) - ψ 0‖⁻¹ : ℝ) • ((β w : ℂ) - ψ 0) := fun w ↦ by
      change (uψ (τ w) : ℂ) = _
      rw [jordanDirMap_apply]
      have hval : (e_s (τ w) : ℂ) = (β w : ℂ) := by
        dsimp only [τ, Homeomorph.trans_apply, Homeomorph.coe_trans, Function.comp_apply]
        exact congrArg Subtype.val (e_s.apply_symm_apply ((Homeomorph.setCongr hψ_s.symm) (β w)))
      rw [hval]
    have h1 := hpos.circleDegree_eq_one_of_mem_jordanInside hΓ h0 (uψ.comp (τ : C(Circle, Circle)))
      hcomp_eq
    have h2 : uψ.circleDegree = 1 := circleDegree_schoenflies_sub_center hψ_ori
    rw [ContinuousMap.circleDegree_comp, h2, one_mul] at h1
    exact h1
  let Z_disk : Finset ℂ := Z.image ψ.symm
  have hgψ_cont : Continuous (g ∘ ψ) := hg.comp ψ.continuous
  have hZ_disk : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, w ∈ Z_disk ↔ (g ∘ ψ) w = 0 := fun w hw ↦ by
    have hmem_cb : ψ w ∈ filledHull Γ := by rw [← hψ_cb]; exact Set.mem_image_of_mem ψ hw
    simp only [Z_disk, Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨z, hz, hzw⟩
      have hzw' : z = ψ w := ψ.symm_apply_eq.1 hzw
      subst hzw'
      exact (hZ _ hmem_cb).1 hz
    · intro hg0; exact ⟨ψ w, (hZ (ψ w) hmem_cb).2 hg0, ψ.symm_apply_apply w⟩
  have hZ_ball : ∀ w ∈ Z_disk, w ∈ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rcases Finset.mem_image.1 hw with ⟨z, hz, rfl⟩
    have hzin : ψ (ψ.symm z) ∈ jordanInside Γ := by simpa using hZin z hz
    rw [← hψ_b] at hzin
    rcases hzin with ⟨y, hy, hyeq⟩
    rwa [← ψ.injective hyeq]
  let u' : C(Circle, Circle) := u.comp (τ.symm : C(Circle, Circle))
  have hu' : ∀ w : Circle, (u' w : ℂ) = (‖(g ∘ ψ) (0 + (1 : ℂ) * (w : ℂ))‖⁻¹ : ℝ) •
      (g ∘ ψ) (0 + (1 : ℂ) * (w : ℂ)) := fun w ↦ by
    have hval : (β (τ.symm w) : ℂ) = ψ (w : ℂ) := by
      dsimp only [τ]
      have heq := (β.trans (Homeomorph.setCongr hψ_s.symm)).apply_symm_apply (e_s w)
      exact congrArg Subtype.val heq
    change (u (τ.symm w) : ℂ) = _
    rw [hu (τ.symm w), hval]
    simp [Function.comp_apply]
  have hdisk := circleDegree_on_disk_eq_sum_vectorFieldIndex hgψ_cont zero_lt_one hZ_disk hZ_ball
    u' hu'
  have hu_eq : u = u'.comp (τ : C(Circle, Circle)) := by
    ext w; change (u w : ℂ) = (u (τ.symm (τ w)) : ℂ); simp
  rw [hu_eq, ContinuousMap.circleDegree_comp, hτ_deg, mul_one, hdisk]
  refine Finset.sum_bij (fun w _ ↦ ψ w) ?_ ?_ ?_ ?_
  · intro w hw; rcases Finset.mem_image.1 hw with ⟨z, hz, rfl⟩; simp [hz]
  · exact fun _ _ _ _ h ↦ ψ.injective h
  · intro z hz; exact ⟨ψ.symm z, Finset.mem_image_of_mem ψ.symm hz, ψ.apply_symm_apply z⟩
  · intro w hw
    have hw_ball := hZ_ball w hw
    have hzero : g (ψ w) = 0 := (hZ_disk w (Metric.ball_subset_closedBall hw_ball)).1 hw
    let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ (↑(Z_disk.erase w) : Set ℂ)
    have hU : IsOpen U := isOpen_ball.sdiff (Z_disk.erase w).finite_toSet.isClosed
    have hwU : w ∈ U := ⟨hw_ball, fun h ↦ (Finset.mem_erase.1 h).1 rfl⟩
    refine planarVectorFieldIndex_comp_homeomorph hψ_ori hg hzero hU hwU ?_
    intro x hx hx0
    have hx_mem : x ∈ Z_disk := (hZ_disk x (Metric.ball_subset_closedBall hx.1)).2 hx0
    by_contra hne
    exact hx.2 (Finset.mem_erase.2 ⟨hne, hx_mem⟩)

/-- **Multi-boundary index conservation on general perforated Jordan domains**: for an outer planar
Jordan curve `Γ_ext` with positive parametrization `β_ext`, `N_int` pairwise-disjointly-filled
Jordan holes `Γ_hole k` strictly enclosed by `Γ_ext` with positive parametrizations `β_hole k`,
a continuous field `g : ℂ → ℂ` having finitely many zeros `Z` in `filledHull Γ_ext` (all inside
`jordanInside Γ_ext` and off every `Γ_hole k`), and interior zeros
`Z_int = Z \ ⋃_k filledHull (Γ_hole k)`, we have
`deg(g, Γ_ext) = ∑_{z ∈ Z_int} index(g, z) + ∑_k deg(g, Γ_hole k)`. -/
theorem jordanDomain_circleDegree_eq_sum_interior_index_add_sum_hole {N_int : ℕ}
    {Γ_ext : Set ℂ} (hΓ_ext : IsJordanCurve Γ_ext) {β_ext : Circle ≃ₜ Γ_ext}
    (hpos_ext : IsPosJordanParam Γ_ext β_ext)
    {Γ_hole : Fin N_int → Set ℂ} (hΓ_hole : ∀ k, IsJordanCurve (Γ_hole k))
    (hencl : ∀ k, JordanStrictlyEncloses (Γ_hole k) Γ_ext)
    (hdisj : Pairwise fun j k ↦ Disjoint (filledHull (Γ_hole j)) (filledHull (Γ_hole k)))
    {β_hole : ∀ k, Circle ≃ₜ Γ_hole k} (hpos_hole : ∀ k, IsPosJordanParam (Γ_hole k) (β_hole k))
    {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z ∈ filledHull Γ_ext, z ∈ Z ↔ g z = 0)
    (hZin : ∀ z ∈ Z, z ∈ jordanInside Γ_ext)
    (havoid : ∀ k, ∀ z ∈ Γ_hole k, g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ filledHull (Γ_hole k))
    (u_ext : C(Circle, Circle))
    (hu_ext : ∀ w : Circle, (u_ext w : ℂ) = (‖g (β_ext w)‖⁻¹ : ℝ) • g (β_ext w))
    (u_hole : Fin N_int → C(Circle, Circle))
    (hu_hole : ∀ (k : Fin N_int) (w : Circle),
      (u_hole k w : ℂ) = (‖g (β_hole k w)‖⁻¹ : ℝ) • g (β_hole k w)) :
    u_ext.circleDegree =
      (∑ z ∈ Z_int, planarVectorFieldIndex hg z) + ∑ k : Fin N_int, (u_hole k).circleDegree := by
  classical
  have htot := jordanCircleDegree_eq_sum_vectorFieldIndex hΓ_ext hpos_ext hg hZ hZin u_ext hu_ext
  have hhole : ∀ k : Fin N_int,
      (u_hole k).circleDegree =
        ∑ z ∈ Z.filter (fun z ↦ z ∈ filledHull (Γ_hole k)),
          planarVectorFieldIndex hg z := fun k ↦ by
    have hsub : filledHull (Γ_hole k) ⊆ filledHull Γ_ext :=
      (hencl k).filledHull_subset_jordanInside (hΓ_hole k) hΓ_ext |>.trans
        (jordanInside_subset_filledHull Γ_ext)
    refine jordanCircleDegree_eq_sum_vectorFieldIndex (hΓ_hole k) (hpos_hole k) hg ?_ ?_
      (u_hole k) (hu_hole k)
    · intro z hz
      simp only [Finset.mem_filter, hZ z (hsub hz)]
      exact ⟨fun h ↦ h.1, fun hg0 ↦ ⟨hg0, hz⟩⟩
    · intro z hz
      have hmem := Finset.mem_filter.1 hz
      have hnot : z ∉ Γ_hole k := fun hc ↦ havoid k z hc ((hZ z (hsub hmem.2)).1 hmem.1)
      rw [mem_jordanInside_iff]
      exact ⟨hmem.2, hnot⟩
  rw [htot]; simp_rw [hhole]
  let S_in : Finset ℂ := Z.filter (fun z ↦ ∃ k, z ∈ filledHull (Γ_hole k))
  have hZ_int_eq : Z_int = Z.filter (fun z ↦ ¬ ∃ k, z ∈ filledHull (Γ_hole k)) := by
    ext z; simp [hZ_int]
  have hsplit : ∑ z ∈ Z, planarVectorFieldIndex hg z =
      (∑ z ∈ Z_int, planarVectorFieldIndex hg z) + ∑ z ∈ S_in, planarVectorFieldIndex hg z := by
    rw [hZ_int_eq, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Z
      (fun z ↦ ∃ k, z ∈ filledHull (Γ_hole k)) (planarVectorFieldIndex hg)).symm
  have hbiUnion : S_in = Finset.univ.biUnion
      (fun k : Fin N_int ↦ Z.filter (fun z ↦ z ∈ filledHull (Γ_hole k))) := by
    ext z; simp [S_in]
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N_int)) : Set (Fin N_int))
      (fun k ↦ Z.filter (fun z ↦ z ∈ filledHull (Γ_hole k))) := by
    intro j _ k _ hjk; change Disjoint _ _; rw [Finset.disjoint_left]
    intro z hzj hzk
    exact Set.disjoint_left.1 (hdisj hjk) (Finset.mem_filter.1 hzj).2 (Finset.mem_filter.1 hzk).2
  rw [hsplit, hbiUnion, Finset.sum_biUnion hpw]

/-- **Multi-boundary index conservation on general perforated Jordan domains (clockwise holes)**:
when internal hole boundaries are traversed clockwise via `β_hole k ∘ Circle.conjHomeomorph`,
their boundary degrees carry the opposite sign, giving
`deg(g, Γ_ext) = ∑_{z ∈ Z_int} index(g, z) - ∑_k deg(g, Γ_hole k)`. -/
theorem jordanDomain_circleDegree_eq_sum_interior_index_sub_sum_cw_hole {N_int : ℕ}
    {Γ_ext : Set ℂ} (hΓ_ext : IsJordanCurve Γ_ext) {β_ext : Circle ≃ₜ Γ_ext}
    (hpos_ext : IsPosJordanParam Γ_ext β_ext)
    {Γ_hole : Fin N_int → Set ℂ} (hΓ_hole : ∀ k, IsJordanCurve (Γ_hole k))
    (hencl : ∀ k, JordanStrictlyEncloses (Γ_hole k) Γ_ext)
    (hdisj : Pairwise fun j k ↦ Disjoint (filledHull (Γ_hole j)) (filledHull (Γ_hole k)))
    {β_hole : ∀ k, Circle ≃ₜ Γ_hole k} (hpos_hole : ∀ k, IsPosJordanParam (Γ_hole k) (β_hole k))
    {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z ∈ filledHull Γ_ext, z ∈ Z ↔ g z = 0)
    (hZin : ∀ z ∈ Z, z ∈ jordanInside Γ_ext)
    (havoid : ∀ k, ∀ z ∈ Γ_hole k, g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ filledHull (Γ_hole k))
    (u_ext : C(Circle, Circle))
    (hu_ext : ∀ w : Circle, (u_ext w : ℂ) = (‖g (β_ext w)‖⁻¹ : ℝ) • g (β_ext w))
    (u_hole_cw : Fin N_int → C(Circle, Circle))
    (hu_hole_cw : ∀ (k : Fin N_int) (w : Circle),
      (u_hole_cw k w : ℂ) =
        (‖g (β_hole k (Circle.conjHomeomorph w))‖⁻¹ : ℝ) •
          g (β_hole k (Circle.conjHomeomorph w))) :
    u_ext.circleDegree =
        (∑ z ∈ Z_int, planarVectorFieldIndex hg z) -
          ∑ k : Fin N_int, (u_hole_cw k).circleDegree ∧
      u_ext.circleDegree + ∑ k : Fin N_int, (u_hole_cw k).circleDegree =
        ∑ z ∈ Z_int, planarVectorFieldIndex hg z := by
  let u_hole : Fin N_int → C(Circle, Circle) :=
    fun k ↦ (u_hole_cw k).comp (Circle.conjHomeomorph : C(Circle, Circle))
  have hccw := jordanDomain_circleDegree_eq_sum_interior_index_add_sum_hole hΓ_ext hpos_ext hΓ_hole
    hencl hdisj hpos_hole hg hZ hZin havoid hZ_int u_ext hu_ext u_hole (fun k w ↦ by
      have h := hu_hole_cw k (Circle.conjHomeomorph w)
      simpa [u_hole] using h)
  have hneg : ∀ k : Fin N_int, (u_hole k).circleDegree = -(u_hole_cw k).circleDegree := fun k ↦ by
    dsimp only [u_hole]
    rw [ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_conjHomeomorph]; ring
  simp_rw [hneg, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hccw
  exact ⟨hccw, by linarith⟩

/-- **Cross-field total index identity on general perforated Jordan domains**: for a continuous
4th-power cross-field representation `g : ℂ → ℂ` on a Jordan domain with `N_int` disjointly-filled
Jordan holes whose boundary traces match `g_ext ^ 4` and `g_hole k ^ 4` for degree-1 boundary cross
fields, the interior 4th-power index sum is `4 - 4 * N_int` and the cross-field index sum is
`1 - N_int`. -/
theorem jordanDomain_crossField_total_index_eq_four_sub_four_mul {N_int : ℕ}
    {Γ_ext : Set ℂ} (hΓ_ext : IsJordanCurve Γ_ext) {β_ext : Circle ≃ₜ Γ_ext}
    (hpos_ext : IsPosJordanParam Γ_ext β_ext)
    {Γ_hole : Fin N_int → Set ℂ} (hΓ_hole : ∀ k, IsJordanCurve (Γ_hole k))
    (hencl : ∀ k, JordanStrictlyEncloses (Γ_hole k) Γ_ext)
    (hdisj : Pairwise fun j k ↦ Disjoint (filledHull (Γ_hole j)) (filledHull (Γ_hole k)))
    {β_hole : ∀ k, Circle ≃ₜ Γ_hole k} (hpos_hole : ∀ k, IsPosJordanParam (Γ_hole k) (β_hole k))
    {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z ∈ filledHull Γ_ext, z ∈ Z ↔ g z = 0)
    (hZin : ∀ z ∈ Z, z ∈ jordanInside Γ_ext)
    (havoid : ∀ k, ∀ z ∈ Γ_hole k, g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ filledHull (Γ_hole k))
    (g_ext : C(Circle, Circle)) (h_ext : g_ext.circleDegree = 1)
    (hu_ext : ∀ w : Circle, ((g_ext ^ 4) w : ℂ) = (‖g (β_ext w)‖⁻¹ : ℝ) • g (β_ext w))
    (g_hole : Fin N_int → C(Circle, Circle)) (h_hole : ∀ k, (g_hole k).circleDegree = 1)
    (hu_hole : ∀ (k : Fin N_int) (w : Circle),
      ((g_hole k ^ 4) w : ℂ) = (‖g (β_hole k w)‖⁻¹ : ℝ) • g (β_hole k w)) :
    (∑ z ∈ Z_int, planarVectorFieldIndex hg z) = 4 - 4 * (N_int : ℤ) ∧
      (∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / 4) = 1 - (N_int : ℝ) := by
  have hcons := jordanDomain_circleDegree_eq_sum_interior_index_add_sum_hole hΓ_ext hpos_ext
    hΓ_hole hencl hdisj hpos_hole hg hZ hZin havoid hZ_int (g_ext ^ 4) hu_ext
    (fun k ↦ g_hole k ^ 4) hu_hole
  have hext4 : (g_ext ^ 4).circleDegree = 4 := by rw [circleDegree_pow_four, h_ext]; norm_num
  have hhole4 : ∑ k : Fin N_int, (g_hole k ^ 4).circleDegree = 4 * (N_int : ℤ) := by
    simp [h_hole]; ring
  have htot : (∑ z ∈ Z_int, planarVectorFieldIndex hg z) = 4 - 4 * (N_int : ℤ) := by linarith
  refine ⟨htot, ?_⟩
  rw [← Finset.sum_div, ← Int.cast_sum, htot]
  push_cast; ring

/-- Helper: a continuous circle map taking values in `{w : Circle | 0 < (w : ℂ).re}` is
null-homotopic (degree `0`) via straight-line homotopy to `1`. -/
private theorem circleDegree_eq_zero_of_re_pos (f : C(Circle, Circle))
    (hre : ∀ w : Circle, 0 < (f w : ℂ).re) : f.circleDegree = 0 := by
  have hne : ∀ (t : I) (w : Circle), (1 - (t : ℝ)) • (f w : ℂ) + (t : ℝ) • (1 : ℂ) ≠ 0 := by
    intro t w h0
    have hre_sum : ((1 - (t : ℝ)) • (f w : ℂ) + (t : ℝ) • (1 : ℂ)).re = 0 := by rw [h0]; simp
    simp only [Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_one] at hre_sum
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have hpos_re := hre w
    have hmul : 0 ≤ (1 - (t : ℝ)) * (f w : ℂ).re := mul_nonneg ht1 hpos_re.le
    have ht_zero : (t : ℝ) = 0 := by linarith
    rw [ht_zero, sub_zero, one_mul, add_zero] at hre_sum
    linarith
  let H : ContinuousMap.Homotopy f (ContinuousMap.const Circle (1 : Circle)) :=
    { toFun := fun p ↦ unitCircleOfNeZero
        ((1 - (p.1 : ℝ)) • (f p.2 : ℂ) + (p.1 : ℝ) • (1 : ℂ)) (hne p.1 p.2)
      continuous_toFun := continuous_unitCircleOfNeZero
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
        fun p ↦ hne p.1 p.2
      map_zero_left := fun w ↦ Circle.coe_injective <| by simp [Circle.norm_coe]
      map_one_left := fun w ↦ Circle.coe_injective <| by simp }
  rw [ContinuousMap.circleDegree_eq_of_homotopic ⟨H⟩]
  exact ContinuousMap.circleDegree_const 1

/-- Real-linear axis-scaling equivalence `z ↦ (2 * z.re) + I * z.im` mapping the unit circle onto
an ellipse of semi-axes `2` and `1`. -/
def ellipseLinEquiv : ℂ ≃L[ℝ] ℂ where
  toFun z := ((2 * z.re : ℝ) : ℂ) + Complex.I * (z.im : ℂ)
  invFun z := (((2⁻¹ : ℝ) * z.re : ℝ) : ℂ) + Complex.I * (z.im : ℂ)
  map_add' _ _ := Complex.ext (by simp; ring) (by simp)
  map_smul' _ _ := Complex.ext (by simp; ring) (by simp)
  left_inv _ := Complex.ext (by simp) (by simp)
  right_inv _ := Complex.ext (by simp) (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem ellipseLinEquiv_symm_apply (z : ℂ) :
    ellipseLinEquiv.symm z = (((2⁻¹ : ℝ) * z.re : ℝ) : ℂ) + Complex.I * (z.im : ℂ) :=
  ellipseLinEquiv.symm_apply_eq.2 <| by
    apply Complex.ext
    · dsimp [ellipseLinEquiv]; simp
    · dsimp [ellipseLinEquiv]; simp

/-- **Concrete non-circular perforated Jordan-domain witness**: an axis-aligned ellipse
`Γ_ext = {2 cos θ + i sin θ}` perforated by the disk hole `Γ_hole 0 = sphere (1/2) (1/4)` with
the fourth-power field `g z = ((z - 1/2) * (z + 1/2) * conj (z + 3/4)) ^ 4` jointly satisfies
all hypotheses of `jordanDomain_crossField_total_index_eq_four_sub_four_mul` (`N_int = 1`, zero
sets `Z = {1/2, -1/2, -3/4}` and `Z_int = {-1/2, -3/4}`, total interior index `4 - 4 * 1 = 0`).
-/
theorem jordanDomain_ellipse_with_hole_witness :
    let L := ellipseLinEquiv
    let Γ_ext : Set ℂ := L '' Metric.sphere (0 : ℂ) 1
    let Γ_hole : Fin 1 → Set ℂ := fun _ ↦ Metric.sphere (1 / 2 : ℂ) (1 / 4)
    let g₀ : ℂ → ℂ := fun z ↦ (z - 1 / 2) * (z + 1 / 2) * conj (z + 3 / 4)
    let g : ℂ → ℂ := fun z ↦ g₀ z ^ 4
    ∃ (hΓ_ext : IsJordanCurve Γ_ext) (β_ext : Circle ≃ₜ Γ_ext)
      (hΓ_hole : ∀ k, IsJordanCurve (Γ_hole k)) (β_hole : ∀ k, Circle ≃ₜ Γ_hole k)
      (Z Z_int : Finset ℂ) (g_ext : C(Circle, Circle)) (g_hole : Fin 1 → C(Circle, Circle)),
      IsPosJordanParam Γ_ext β_ext ∧
      (∀ k, IsPosJordanParam (Γ_hole k) (β_hole k)) ∧
      (∀ k, JordanStrictlyEncloses (Γ_hole k) Γ_ext) ∧
      Pairwise (fun j k ↦ Disjoint (filledHull (Γ_hole j)) (filledHull (Γ_hole k))) ∧
      (∑ z ∈ Z_int, planarVectorFieldIndex (v := g) (by fun_prop) z) = 0 ∧
      Z_int = ({-1 / 2, -3 / 4} : Finset ℂ) ∧
      g_ext.circleDegree = 1 ∧
      (∀ k, (g_hole k).circleDegree = 1) := by
  let L := ellipseLinEquiv
  let Γ_ext : Set ℂ := L '' Metric.sphere (0 : ℂ) 1
  let Γ_hole : Fin 1 → Set ℂ := fun _ ↦ Metric.sphere (1 / 2 : ℂ) (1 / 4)
  let g₀ : ℂ → ℂ := fun z ↦ (z - 1 / 2) * (z + 1 / 2) * conj (z + 3 / 4)
  let g : ℂ → ℂ := fun z ↦ g₀ z ^ 4
  have hg : Continuous g := by fun_prop
  have hL_in : ∀ z : ℂ, z ∈ jordanInside Γ_ext ↔ ‖L.symm z‖ < 1 := fun z ↦ by
    have him : jordanInside Γ_ext = L.toHomeomorph '' jordanInside (Metric.sphere (0 : ℂ) 1) :=
      (TauCeti.image_jordanInside_homeomorph L.toHomeomorph (Metric.sphere 0 1)).symm
    rw [him, jordanInside_sphere_eq_ball 0 zero_le_one]
    exact ⟨fun ⟨w, hw, hwe⟩ ↦ by subst hwe; simpa using mem_ball_zero_iff.1 hw,
      fun h ↦ ⟨L.symm z, mem_ball_zero_iff.2 h, L.apply_symm_apply z⟩⟩
  have hΓ_ext : IsJordanCurve Γ_ext :=
    (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos).image_homeomorph L.toHomeomorph
  let β_ext : Circle ≃ₜ Γ_ext :=
    (sphereCircleEquiv 0 one_pos).trans (L.toHomeomorph.image (Metric.sphere (0 : ℂ) 1))
  have hpos_ext : IsPosJordanParam Γ_ext β_ext := by
    have h0_in : (0 : ℂ) ∈ jordanInside Γ_ext := by rw [hL_in]; simp [L, ellipseLinEquiv]
    have hne : ∀ (t : I) (w : Circle),
        (1 - (t : ℝ)) • L (w : ℂ) + (t : ℝ) • (w : ℂ) ≠ 0 := fun t w h0 ↦ by
      have hre : ((1 - (t : ℝ)) • L (w : ℂ) + (t : ℝ) • (w : ℂ)).re * (w : ℂ).re +
          ((1 - (t : ℝ)) • L (w : ℂ) + (t : ℝ) • (w : ℂ)).im * (w : ℂ).im = 0 := by
        rw [h0]; simp
      have hLw : L (w : ℂ) =
          ((2 * (w : ℂ).re : ℝ) : ℂ) + Complex.I * ((w : ℂ).im : ℂ) := rfl
      simp only [hLw, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero] at hre
      have hre_sq : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
        have h := Complex.sq_norm (w : ℂ)
        rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h; linarith
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      nlinarith [sq_nonneg (w : ℂ).re, sq_nonneg (w : ℂ).im]
    let u0 : C(Circle, Circle) := jordanDirMap β_ext
      ((disjoint_jordanInside_self Γ_ext).notMem_of_mem_left h0_in)
    refine ⟨0, h0_in, u0, fun w ↦ by simp [u0, jordanDirMap_apply], ?_⟩
    let H : ContinuousMap.Homotopy u0 (ContinuousMap.id Circle) :=
      { toFun := fun p ↦ unitCircleOfNeZero
          ((1 - (p.1 : ℝ)) • L (p.2 : ℂ) + (p.1 : ℝ) • (p.2 : ℂ)) (hne p.1 p.2)
        continuous_toFun := continuous_unitCircleOfNeZero
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (L.continuous.comp (continuous_subtype_val.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_subtype_val.comp continuous_snd)))
          fun p ↦ hne p.1 p.2
        map_zero_left := fun w ↦ Circle.coe_injective <| by
          have hbw : (β_ext w : ℂ) = L (w : ℂ) := by
            dsimp [β_ext, sphereCircleEquiv]
            change L (0 + ((1 : ℝ) : ℂ) * (w : ℂ)) = L (w : ℂ)
            simp
          simp [u0, jordanDirMap_apply, hbw]
        map_one_left := fun w ↦ Circle.coe_injective <| by simp [Circle.norm_coe] }
    rw [ContinuousMap.circleDegree_eq_of_homotopic ⟨H⟩, ContinuousMap.circleDegree_id]
  have hΓ_hole : ∀ k : Fin 1, IsJordanCurve (Γ_hole k) := fun _ ↦
    TauCeti.isJordanCurve_sphere (1 / 2 : ℂ) (by norm_num)
  let β_hole : ∀ k : Fin 1, Circle ≃ₜ Γ_hole k := fun _ ↦
    sphereCircleEquiv (1 / 2 : ℂ) (by norm_num)
  have hpos_hole : ∀ k : Fin 1, IsPosJordanParam (Γ_hole k) (β_hole k) := fun _ ↦
    isPosJordanParam_sphere (1 / 2 : ℂ) (by norm_num)
  have hencl : ∀ k : Fin 1, JordanStrictlyEncloses (Γ_hole k) Γ_ext := fun _ ↦ by
    rw [TauCeti.jordanStrictlyEncloses_iff]
    intro z hz
    rw [hL_in]
    have hzd : ‖z - (1 / 2 : ℂ)‖ = 1 / 4 := mem_sphere_iff_norm.1 hz
    have hre_bnd : |z.re - 1 / 2| ≤ 1 / 4 := by
      have := Complex.abs_re_le_norm (z - 1 / 2); simp at this; linarith
    have him_bnd : |z.im| ≤ 1 / 4 := by
      have := Complex.abs_im_le_norm (z - 1 / 2); simp at this; linarith
    rcases abs_le.1 hre_bnd with ⟨hr1, hr2⟩; rcases abs_le.1 him_bnd with ⟨hi1, hi2⟩
    have hsq : ‖L.symm z‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [L]
      rw [ellipseLinEquiv_symm_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul]
      nlinarith
    nlinarith [norm_nonneg (L.symm z)]
  have hdisj : Pairwise fun j k : Fin 1 ↦
      Disjoint (filledHull (Γ_hole j)) (filledHull (Γ_hole k)) := fun j k hjk ↦ by omega
  let Z : Finset ℂ := {1 / 2, -1 / 2, -3 / 4}
  let Z_int : Finset ℂ := {-1 / 2, -3 / 4}
  have hg₀_zero : ∀ z, g₀ z = 0 ↔ z ∈ Z := fun z ↦ by
    simp only [g₀, Z, Finset.mem_insert, Finset.mem_singleton, mul_eq_zero, sub_eq_zero,
      map_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linear_combination h))
      · exact Or.inr (Or.inr (by linear_combination h))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (by norm_num))
      · exact Or.inr (by norm_num)
  have hZ : ∀ z ∈ filledHull Γ_ext, z ∈ Z ↔ g z = 0 := fun z _ ↦ by
    simp only [g, pow_eq_zero_iff (by norm_num : 4 ≠ 0), hg₀_zero]
  have hZin : ∀ z ∈ Z, z ∈ jordanInside Γ_ext := fun z hz ↦ by
    rw [hL_in]
    have hsymm_re : ∀ x : ℝ, L.symm (x : ℂ) = (((2⁻¹ : ℝ) * x : ℝ) : ℂ) := fun x ↦ by
      dsimp only [L]; rw [ellipseLinEquiv_symm_apply]; simp
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, hsymm_re]; norm_num
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl, hsymm_re]; norm_num
      · rw [Finset.mem_singleton.1 hz,
          show (-3 / 4 : ℂ) = ((-3 / 4 : ℝ) : ℂ) by push_cast; rfl, hsymm_re]; norm_num
  have h12_in : (1 / 2 : ℂ) ∈ jordanInside Γ_ext := hZin _ (by simp [Z])
  have hm12_in : (-1 / 2 : ℂ) ∈ jordanInside Γ_ext := hZin _ (by simp [Z])
  have hm34_in : (-3 / 4 : ℂ) ∈ jordanInside Γ_ext := hZin _ (by simp [Z])
  have havoid : ∀ k : Fin 1, ∀ z ∈ Γ_hole k, g z ≠ 0 := fun _ z hz hgz ↦ by
    have hzd : ‖z - (1 / 2 : ℂ)‖ = 1 / 4 := mem_sphere_iff_norm.1 hz
    have hm : z ∈ Z := (hg₀_zero z).1 ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).1 hgz)
    rcases Finset.mem_insert.1 hm with rfl | hm
    · norm_num at hzd
    · rcases Finset.mem_insert.1 hm with rfl | hm
      · norm_num at hzd
      · rw [Finset.mem_singleton.1 hm] at hzd; norm_num at hzd
  have hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k : Fin 1, z ∉ filledHull (Γ_hole k) := fun z ↦ by
    simp only [Z_int, Z, Finset.mem_insert, Finset.mem_singleton, Γ_hole,
      filledHull_sphere_eq_closedBall _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    constructor
    · rintro (rfl | rfl)
      · refine ⟨Or.inr (Or.inl rfl), fun _ h ↦ ?_⟩
        rw [mem_closedBall, dist_eq_norm] at h; norm_num at h
      · refine ⟨Or.inr (Or.inr rfl), fun _ h ↦ ?_⟩
        rw [mem_closedBall, dist_eq_norm] at h; norm_num at h
    · rintro ⟨(rfl | rfl | rfl), h⟩
      · exfalso; apply h 0; rw [mem_closedBall, dist_eq_norm]; norm_num
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hg₀_ext_ne : ∀ w : Circle, g₀ (β_ext w) ≠ 0 := fun w h ↦
    (disjoint_jordanInside_self Γ_ext).notMem_of_mem_left
      (hZin (β_ext w) ((hg₀_zero _).1 h)) (β_ext w).2
  have hg₀_hole_ne : ∀ w : Circle, g₀ (β_hole 0 w) ≠ 0 := fun w h ↦
    havoid 0 (β_hole 0 w) (β_hole 0 w).2 (by simp [g, h])
  let g_ext : C(Circle, Circle) :=
    ⟨fun w ↦ unitCircleOfNeZero (g₀ (β_ext w)) (hg₀_ext_ne w),
      continuous_unitCircleOfNeZero
        ((((continuous_subtype_val.comp β_ext.continuous).sub continuous_const).mul
          ((continuous_subtype_val.comp β_ext.continuous).add continuous_const)).mul
          (Complex.continuous_conj.comp
            ((continuous_subtype_val.comp β_ext.continuous).add continuous_const)))
        hg₀_ext_ne⟩
  let g_hole : Fin 1 → C(Circle, Circle) := fun _ ↦
    ⟨fun w ↦ unitCircleOfNeZero (g₀ (β_hole 0 w)) (hg₀_hole_ne w),
      continuous_unitCircleOfNeZero
        ((((continuous_subtype_val.comp (β_hole 0).continuous).sub continuous_const).mul
          ((continuous_subtype_val.comp (β_hole 0).continuous).add continuous_const)).mul
          (Complex.continuous_conj.comp
            ((continuous_subtype_val.comp (β_hole 0).continuous).add continuous_const)))
        hg₀_hole_ne⟩
  have hunit_pow4 : ∀ (z : ℂ) (hz : z ≠ 0),
      ((unitCircleOfNeZero z hz ^ 4 : Circle) : ℂ) = (‖z ^ 4‖⁻¹ : ℝ) • z ^ 4 := fun z hz ↦ by
    push_cast; simp only [coe_unitCircleOfNeZero, Complex.real_smul, norm_pow]
    push_cast; ring
  have hu_ext : ∀ w : Circle, ((g_ext ^ 4) w : ℂ) = (‖g (β_ext w)‖⁻¹ : ℝ) • g (β_ext w) :=
    fun w ↦ hunit_pow4 (g₀ (β_ext w)) (hg₀_ext_ne w)
  have hu_hole : ∀ (k : Fin 1) (w : Circle),
      ((g_hole k ^ 4) w : ℂ) = (‖g (β_hole k w)‖⁻¹ : ℝ) • g (β_hole k w) := fun k w ↦ by
    fin_cases k; exact hunit_pow4 (g₀ (β_hole 0 w)) (hg₀_hole_ne w)
  have hex_deg : g_ext.circleDegree = 1 := by
    let f1 : C(Circle, Circle) :=
      jordanDirMap β_ext ((disjoint_jordanInside_self Γ_ext).notMem_of_mem_left h12_in)
    let f2 : C(Circle, Circle) :=
      jordanDirMap β_ext ((disjoint_jordanInside_self Γ_ext).notMem_of_mem_left hm12_in)
    let f3_raw : C(Circle, Circle) :=
      jordanDirMap β_ext ((disjoint_jordanInside_self Γ_ext).notMem_of_mem_left hm34_in)
    let f3 : C(Circle, Circle) := (Circle.conjHomeomorph : C(Circle, Circle)).comp f3_raw
    have hg_prod : g_ext = f1 * f2 * f3 := by
      ext w
      change (unitCircleOfNeZero (g₀ (β_ext w)) (hg₀_ext_ne w) : ℂ) =
        (f1 w : ℂ) * (f2 w : ℂ) * (f3 w : ℂ)
      have h1 : (f1 w : ℂ) = (‖(β_ext w : ℂ) - 1 / 2‖⁻¹ : ℝ) • ((β_ext w : ℂ) - 1 / 2) :=
        jordanDirMap_apply _ _ w
      have h2 : (f2 w : ℂ) = (‖(β_ext w : ℂ) - -1 / 2‖⁻¹ : ℝ) • ((β_ext w : ℂ) - -1 / 2) :=
        jordanDirMap_apply _ _ w
      have h3 : (f3 w : ℂ) =
          conj ((‖(β_ext w : ℂ) - -3 / 4‖⁻¹ : ℝ) • ((β_ext w : ℂ) - -3 / 4)) := by
        have hf3 : f3 w = (f3_raw w)⁻¹ := by simp [f3]
        rw [hf3, Circle.coe_inv_eq_conj, jordanDirMap_apply]
      rw [coe_unitCircleOfNeZero, h1, h2, h3]
      simp only [g₀, Complex.real_smul, map_mul, Complex.conj_ofReal, norm_mul, Complex.norm_conj]
      rw [show (β_ext w : ℂ) + 1 / 2 = (β_ext w : ℂ) - -1 / 2 by ring,
        show (β_ext w : ℂ) + 3 / 4 = (β_ext w : ℂ) - -3 / 4 by ring]
      push_cast; ring
    have hd1 : f1.circleDegree = 1 :=
      hpos_ext.circleDegree_eq_one_of_mem_jordanInside hΓ_ext h12_in f1
        (fun w ↦ jordanDirMap_apply _ _ w)
    have hd2 : f2.circleDegree = 1 :=
      hpos_ext.circleDegree_eq_one_of_mem_jordanInside hΓ_ext hm12_in f2
        (fun w ↦ by rw [jordanDirMap_apply])
    have hd3_raw : f3_raw.circleDegree = 1 :=
      hpos_ext.circleDegree_eq_one_of_mem_jordanInside hΓ_ext hm34_in f3_raw
        (fun w ↦ by rw [jordanDirMap_apply])
    have hd3 : f3.circleDegree = -1 := by
      dsimp only [f3]
      rw [ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_conjHomeomorph, hd3_raw]
      ring
    rw [hg_prod, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_mul, hd1, hd2, hd3]
    norm_num
  have hh_deg : ∀ k : Fin 1, (g_hole k).circleDegree = 1 := fun k ↦ by
    fin_cases k
    have h12_hole : (1 / 2 : ℂ) ∈ jordanInside (Γ_hole 0) := by
      rw [jordanInside_sphere_eq_ball _ (by norm_num)]; exact mem_ball_self (by norm_num)
    let h1 : C(Circle, Circle) := jordanDirMap (β_hole 0)
      ((disjoint_jordanInside_self (Γ_hole 0)).notMem_of_mem_left h12_hole)
    have hre_pos2 : ∀ w : Circle, 0 < ((β_hole 0 w : ℂ) + 1 / 2).re := fun w ↦ by
      have hw : (β_hole 0 w : ℂ) = 1 / 2 + ((1 / 4 : ℝ) : ℂ) * (w : ℂ) := rfl
      rw [hw]; simp [Complex.mul_re]
      have := Complex.abs_re_le_norm (w : ℂ); rw [Circle.norm_coe] at this
      linarith [abs_le.1 this]
    have hre_pos3 : ∀ w : Circle, 0 < (conj ((β_hole 0 w : ℂ) + 3 / 4)).re := fun w ↦ by
      have hre34 : (3 / 4 : ℂ).re = 3 / 4 := by norm_num
      have hval : (conj ((β_hole 0 w : ℂ) + 3 / 4)).re = (β_hole 0 w : ℂ).re + 3 / 4 := by
        rw [Complex.conj_re, Complex.add_re, hre34]
      have hw : (β_hole 0 w : ℂ) = 1 / 2 + ((1 / 4 : ℝ) : ℂ) * (w : ℂ) := rfl
      rw [hval, hw]; simp [Complex.mul_re]
      have := Complex.abs_re_le_norm (w : ℂ); rw [Circle.norm_coe] at this
      linarith [abs_le.1 this]
    let h2 : C(Circle, Circle) :=
      ⟨fun w ↦ unitCircleOfNeZero ((β_hole 0 w : ℂ) + 1 / 2)
        (fun h ↦ by have := hre_pos2 w; rw [h] at this; simp at this),
        continuous_unitCircleOfNeZero
          ((continuous_subtype_val.comp (β_hole 0).continuous).add continuous_const) _⟩
    let h3 : C(Circle, Circle) :=
      ⟨fun w ↦ unitCircleOfNeZero (conj ((β_hole 0 w : ℂ) + 3 / 4))
        (fun h ↦ by have := hre_pos3 w; rw [h] at this; simp at this),
        continuous_unitCircleOfNeZero
          (Complex.continuous_conj.comp
            ((continuous_subtype_val.comp (β_hole 0).continuous).add continuous_const)) _⟩
    have hg_prod : g_hole 0 = h1 * h2 * h3 := by
      ext w
      change (unitCircleOfNeZero (g₀ (β_hole 0 w)) (hg₀_hole_ne w) : ℂ) =
        (h1 w : ℂ) * (h2 w : ℂ) * (h3 w : ℂ)
      have hh2 : (h2 w : ℂ) = (‖(β_hole 0 w : ℂ) + 1 / 2‖⁻¹ : ℝ) • ((β_hole 0 w : ℂ) + 1 / 2) :=
        coe_unitCircleOfNeZero _ _
      have hh3 : (h3 w : ℂ) =
          (‖conj ((β_hole 0 w : ℂ) + 3 / 4)‖⁻¹ : ℝ) • conj ((β_hole 0 w : ℂ) + 3 / 4) :=
        coe_unitCircleOfNeZero _ _
      rw [coe_unitCircleOfNeZero, jordanDirMap_apply, hh2, hh3]
      simp only [g₀, Complex.real_smul, norm_mul, Complex.norm_conj]
      push_cast; ring
    have hd1 : h1.circleDegree = 1 :=
      (hpos_hole 0).circleDegree_eq_one_of_mem_jordanInside (hΓ_hole 0) h12_hole h1
        (fun w ↦ jordanDirMap_apply _ _ w)
    have hd2 : h2.circleDegree = 0 := circleDegree_eq_zero_of_re_pos h2 fun w ↦ by
      have hh2 : (h2 w : ℂ) = (‖(β_hole 0 w : ℂ) + 1 / 2‖⁻¹ : ℝ) • ((β_hole 0 w : ℂ) + 1 / 2) :=
        coe_unitCircleOfNeZero _ _
      rw [hh2, Complex.real_smul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 fun h ↦ by
        have := hre_pos2 w; rw [h] at this; simp at this)) (hre_pos2 w)
    have hd3 : h3.circleDegree = 0 := circleDegree_eq_zero_of_re_pos h3 fun w ↦ by
      have hh3 : (h3 w : ℂ) =
          (‖conj ((β_hole 0 w : ℂ) + 3 / 4)‖⁻¹ : ℝ) • conj ((β_hole 0 w : ℂ) + 3 / 4) :=
        coe_unitCircleOfNeZero _ _
      rw [hh3, Complex.real_smul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 fun h ↦ by
        have := hre_pos3 w; rw [h] at this; simp at this)) (hre_pos3 w)
    rw [hg_prod, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_mul, hd1, hd2, hd3]
    norm_num
  have hmain := jordanDomain_crossField_total_index_eq_four_sub_four_mul hΓ_ext hpos_ext hΓ_hole
    hencl hdisj hpos_hole hg hZ hZin havoid hZ_int g_ext hex_deg hu_ext g_hole hh_deg hu_hole
  exact ⟨hΓ_ext, β_ext, hΓ_hole, β_hole, Z, Z_int, g_ext, g_hole, hpos_ext, hpos_hole, hencl,
    hdisj, hmain.1, rfl, hex_deg, hh_deg⟩

end Papers.arxiv_2010_16381

end
