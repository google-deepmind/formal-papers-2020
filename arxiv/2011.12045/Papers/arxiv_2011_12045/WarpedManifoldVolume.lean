module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Anjali Shriwastawa,
   Bankteshwar Tiwari, "On equivalence of two non-Riemannian curvatures in warped product
   Finsler metrics", arXiv:2011.12045v1, https://arxiv.org/abs/2011.12045. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12045.WarpedManifold
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Geometry.Finsler.SmoothMeasure

/-!
# Abstract-Manifold Volume Forms and Isotropic $S$-Curvature on `M = I × M̄`

Lifts Lemma 3.1 and Theorem 3.2 to an arbitrary abstract product manifold `M = ↥I × Mbar`:

- Global warped product measure `warpedMeasure`, chart Lebesgue density identity
  `warpedMeasure_apply_chart`, and uniqueness of continuous nonnegative chart densities
  `eqOn_of_represents_prodChart`;
- Global Busemann--Hausdorff and Holmes--Thompson measures `manifoldBHMeasure` and
  `manifoldHTMeasure` (Lemma 3.1);
- Global isotropic $S$-curvature characterization (Theorem 3.2, Eq. (41)) for general warped
  measures, Busemann--Hausdorff, and Holmes--Thompson measures.
-/

public section

open Bundle Filter Manifold MeasureTheory Matrix Set TopologicalSpace FinslerGeometry
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold Matrix.Norms.Operator
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12045

/-! ### 1. Global Warped Product Measures and Lemma 3.1 on `M = I × M̄` -/

section ManifoldVolumeAndS

private noncomputable def splitJoinLIE (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  { toFun := fun p ↦ joinVec p.ofLp.1 p.ofLp.2
    invFun := fun x ↦ WithLp.toLp 2 (x 0, tailVec x)
    left_inv := fun p ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (tailVec_joinVec p.ofLp.1 p.ofLp.2))
    right_inv := fun x ↦ joinVec_headCoord_tailVec x
    map_add' := fun p q ↦ joinVecCLM.map_add p.ofLp q.ofLp
    map_smul' := fun c p ↦ joinVecCLM.map_smul c p.ofLp
    norm_map' := fun p ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      rw [PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_succ,
        PiLp.norm_sq_eq_of_L2]
      simp [joinVec_apply_zero, joinVec_apply_succ] }

private lemma measurePreserving_splitJoinCLE (m : ℕ) :
    MeasurePreserving (splitJoinCLE (m := m)) MeasureTheory.volume MeasureTheory.volume := by
  have h1 : MeasurePreserving (WithLp.toLp 2 :
      ℝ × EuclideanSpace ℝ (Fin m) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
      MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin m))
  have h2 : MeasurePreserving (splitJoinLIE m) MeasureTheory.volume MeasureTheory.volume :=
    (splitJoinLIE m).measurePreserving
  have h_eq : (splitJoinCLE (m := m) :
      ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))) =
      fun p ↦ splitJoinLIE m (WithLp.toLp 2 p) :=
    funext fun p ↦ by simp [splitJoinLIE]
  rw [h_eq]
  exact h2.comp h1

private lemma measurable_indicator_of_continuousOn {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {U : Set α} (hU : IsOpen U) {f : α → ℝ} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  intro B hB
  classical
  have heq : U.indicator f ⁻¹' B =
      (if (0 : ℝ) ∈ B then Uᶜ else ∅) ∪ ((↑) '' ((U.domRestrict f) ⁻¹' B)) := by
    ext x
    by_cases hx : x ∈ U
    · simp only [mem_preimage, indicator_of_mem hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      constructor
      · intro hfx; exact Or.inr ⟨hx, hfx⟩
      · rintro (h0 | ⟨_, hfx⟩)
        · split_ifs at h0 <;> simp_all
        · exact hfx
    · simp only [mem_preimage, indicator_of_notMem hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      constructor
      · intro h0; exact Or.inl (by simp [h0, hx])
      · rintro (h0 | ⟨hmem, _⟩)
        · split_ifs at h0 with h0B
          · exact h0B
          · simp at h0
        · exact absurd hmem hx
  rw [heq]
  refine MeasurableSet.union (by split_ifs <;> [exact hU.measurableSet.compl; exact .empty]) ?_
  have hcont : Continuous (U.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have hm_pre : MeasurableSet ((U.domRestrict f) ⁻¹' B) := hcont.measurable hB
  exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr hm_pre

/-- Canonical Lebesgue measure on the open interval `I : Opens ℝ`. -/
noncomputable def intervalMeasure (I : TopologicalSpace.Opens ℝ) : Measure ↥I :=
  Measure.comap Subtype.val MeasureTheory.volume

/-- Definitional formula for `intervalMeasure`. -/
theorem intervalMeasure_def (I : TopologicalSpace.Opens ℝ) :
    intervalMeasure I = Measure.comap Subtype.val MeasureTheory.volume := by rfl

/-- Warped product volume measure `k(r) dr ⊗ dV_{ᾱ}` on the abstract product manifold
`M = ↥I × Mbar`. -/
noncomputable def warpedMeasure
    {m : ℕ} (I : TopologicalSpace.Opens ℝ)
    (Mbar : Type*) [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) 1 Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    (k : ℝ → ℝ) : Measure (↥I × Mbar) :=
  ((intervalMeasure I).withDensity (fun r ↦ ENNReal.ofReal (k r.1))).prod
    (TauCeti.riemannianVolume (𝓡 m) Mbar)

/-- Definitional formula for `warpedMeasure`. -/
theorem warpedMeasure_def
    {m : ℕ} (I : TopologicalSpace.Opens ℝ)
    (Mbar : Type*) [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) 1 Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    (k : ℝ → ℝ) :
    warpedMeasure (m := m) I Mbar k =
      ((intervalMeasure I).withDensity (fun r ↦ ENNReal.ofReal (k r.1))).prod
        (TauCeti.riemannianVolume (𝓡 m) Mbar) := by rfl

private lemma contDiffOn_finset_prod_top {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {t : Set E}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) t) :
    ContDiffOn ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiffOn_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_chartFiberMatrix_det
    {m : ℕ} {Mbar : Type*} [TopologicalSpace Mbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar] [IsManifold (𝓡 m) ∞ Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    (xbar₀ : Mbar) :
    ContDiffOn ℝ ∞ (fun u ↦ (chartFiberMatrix (m := m) xbar₀ u).det)
      (extChartAt (𝓡 m) xbar₀).target := by
  have hdet_eq : (fun u ↦ (chartFiberMatrix (m := m) xbar₀ u).det) =
      fun u ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin m, (chartFiberMatrix (m := m) xbar₀ u) (σ i) i := by
    ext u
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul
    (contDiffOn_finset_prod_top Finset.univ fun i _ ↦
      contDiffOn_chartFiberMatrix_entry xbar₀ (σ i) i)

/-- In every product chart centered at `p₀ : ↥I × Mbar`, `warpedMeasure I Mbar k` has coordinate
Lebesgue density `z ↦ k(z₀) * √det(Ā(z̄))`. -/
theorem warpedMeasure_apply_chart
    {m : ℕ} {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    {k : ℝ → ℝ} (hk_cont : ContinuousOn k (I : Set ℝ))
    (hk_nn : ∀ r ∈ (I : Set ℝ), 0 ≤ k r)
    (p₀ : ↥I × Mbar) {s : Set (↥I × Mbar)} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source) :
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
    warpedMeasure (m := m) I Mbar k s =
      ∫⁻ z in (prodChartApply m I p₀) '' s,
        ENNReal.ofReal (k (z 0) * Real.sqrt (chartFiberMatrix p₀.2 (tailVec z)).det)
          ∂MeasureTheory.volume := by
  dsimp only
  let _inst : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
  let ν := TauCeti.riemannianVolume (𝓡 m) Mbar
  let μI := (intervalMeasure I).withDensity (fun r : ↥I ↦ ENNReal.ofReal (k r.1))
  have hk_meas_sub : Measurable (fun r : ↥I ↦ ENNReal.ofReal (k r.1)) :=
    (ENNReal.continuous_ofReal.comp
      (continuousOn_iff_continuous_domRestrict.mp hk_cont)).measurable
  have hprod : warpedMeasure (m := m) I Mbar k s = ∫⁻ r : ↥I, ν (Prod.mk r ⁻¹' s) ∂μI := by
    rw [warpedMeasure_def]
    exact Measure.prod_apply hs_meas
  have hm_slice : Measurable (fun r : ↥I ↦ ν (Prod.mk r ⁻¹' s)) :=
    measurable_measure_prodMk_left hs_meas
  have hwith : ∫⁻ r : ↥I, ν (Prod.mk r ⁻¹' s) ∂μI =
      ∫⁻ r : ↥I, ENNReal.ofReal (k r.1) * ν (Prod.mk r ⁻¹' s) ∂intervalMeasure I := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hk_meas_sub hm_slice]
    refine lintegral_congr fun r ↦ ?_
    rw [Pi.mul_apply, mul_comm]
  have hslice : ∀ r : ↥I,
      ν (Prod.mk r ⁻¹' s) =
        ∫⁻ u in (extChartAt (𝓡 m) p₀.2) '' (Prod.mk r ⁻¹' s),
          ENNReal.ofReal (Real.sqrt (chartFiberMatrix p₀.2 u).det) ∂MeasureTheory.volume := by
    intro r
    have hsm : MeasurableSet (Prod.mk r ⁻¹' s) := hs_meas.preimage measurable_prodMk_left
    have hsub : Prod.mk r ⁻¹' s ⊆ (chartAt (EuclideanSpace ℝ (Fin m)) p₀.2).source := by
      intro xbar hxbar
      have hp_src := hs_sub hxbar
      simp only [extChartAt_prod, PartialEquiv.prod_source, extChartAt_source] at hp_src
      exact hp_src.2
    have hsmooth := isSmoothPositiveMeasure_riemannianVolume (n := m) (M := Mbar)
    rw [hsmooth.measure_apply_eq_setLIntegral_chartMeasureDensity p₀.2 hsm hsub]
    refine setLIntegral_congr_fun ?_ ?_
    · let c := chartAt (EuclideanSpace ℝ (Fin m)) p₀.2
      have heq : (extChartAt (𝓡 m) p₀.2) '' (Prod.mk r ⁻¹' s) =
          c.target ∩ c.symm ⁻¹' (Prod.mk r ⁻¹' s) := by
        ext u
        refine ⟨?_, ?_⟩
        · rintro ⟨xbar, hxbar, rfl⟩
          have hmem : xbar ∈ c.source := hsub hxbar
          refine ⟨c.map_source hmem, ?_⟩
          simpa [c, extChartAt] using by rwa [c.left_inv hmem]
        · rintro ⟨hu_tgt, hu_pre⟩
          refine ⟨c.symm u, hu_pre, ?_⟩
          simpa [c, extChartAt] using c.right_inv hu_tgt
      rw [heq]
      exact measurableSet_inter_preimage_of_continuousOn c.open_target c.continuousOn_symm hsm
    · intro u hu
      have hu_tgt : u ∈ (extChartAt (𝓡 m) p₀.2).target := by
        rcases hu with ⟨xbar, hxbar, rfl⟩
        exact (extChartAt (𝓡 m) p₀.2).map_source (by
          rw [extChartAt_source]; exact hsub hxbar)
      dsimp only
      rw [chartMeasureDensity_riemannianVolume_eq_sqrt_det p₀.2 hu_tgt, ← chartFiberMatrix_def]
  let S' : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    splitJoinCLE.symm '' ((prodChartApply m I p₀) '' s)
  have hS'_sub : S' ⊆ (I : Set ℝ) ×ˢ (extChartAt (𝓡 m) p₀.2).target := by
    rintro q ⟨z, ⟨p, hp, rfl⟩, rfl⟩
    have hp_src : p ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source := hs_sub hp
    have hp_tgt := (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).map_source hp_src
    rw [extChartAt_prod, PartialEquiv.prod_target,
      TopologicalSpace.Opens.extChartAt_opens_target] at hp_tgt
    rwa [splitJoinCLE_symm_prodChartApply]
  have hS'_meas : MeasurableSet S' := by
    let e := extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀
    have hS'_eq : S' = ((I : Set ℝ) ×ˢ (extChartAt (𝓡 m) p₀.2).target) ∩
        (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ e.symm q) ⁻¹' s := by
      ext q
      refine ⟨?_, ?_⟩
      · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
        have hp_src : p ∈ e.source := hs_sub hp
        have hp_tgt := e.map_source hp_src
        dsimp only [e] at hp_tgt
        rw [extChartAt_prod, PartialEquiv.prod_target,
          TopologicalSpace.Opens.extChartAt_opens_target] at hp_tgt
        rw [splitJoinCLE_symm_prodChartApply, extChartAt_prod]
        refine ⟨hp_tgt, ?_⟩
        rw [mem_preimage, ← extChartAt_prod]
        rwa [e.left_inv hp_src]
      · rintro ⟨hq_tgt, hq_pre⟩
        have hq_tgt' : q ∈ e.target := by
          change q ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).target
          rw [extChartAt_prod, PartialEquiv.prod_target,
            TopologicalSpace.Opens.extChartAt_opens_target]
          exact hq_tgt
        refine ⟨splitJoinCLE q, ⟨e.symm q, hq_pre, ?_⟩, splitJoinCLE.symm_apply_apply q⟩
        rw [prodChartApply_def, e.right_inv hq_tgt']
    rw [hS'_eq]
    have he_tgt : IsOpen ((I : Set ℝ) ×ˢ (extChartAt (𝓡 m) p₀.2).target) :=
      I.isOpen.prod (isOpen_extChartAt_target p₀.2)
    have hcont_symm : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ e.symm q)
        ((I : Set ℝ) ×ˢ (extChartAt (𝓡 m) p₀.2).target) := by
      have htarget_eq : (I : Set ℝ) ×ˢ (extChartAt (𝓡 m) p₀.2).target =
          (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).target := by
        rw [extChartAt_prod, PartialEquiv.prod_target,
          TopologicalSpace.Opens.extChartAt_opens_target]
      rw [htarget_eq]
      exact continuousOn_extChartAt_symm p₀
    exact measurableSet_inter_preimage_of_continuousOn he_tgt hcont_symm hs_meas
  have hS'_slice : ∀ r : ↥I,
      Prod.mk (r : ℝ) ⁻¹' S' = (extChartAt (𝓡 m) p₀.2) '' (Prod.mk r ⁻¹' s) := by
    intro r
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨p, hp, rfl⟩, hz⟩
      rw [splitJoinCLE_symm_prodChartApply] at hz
      have hpr : p.1 = r := by
        apply Subtype.ext
        have := congrArg Prod.fst hz
        simpa [extChartAt_prod, Opens.chartAt_eq] using this
      refine ⟨p.2, ?_, ?_⟩
      · change (r, p.2) ∈ s
        rw [← hpr, Prod.eta]
        exact hp
      · have := congrArg Prod.snd hz
        simpa [extChartAt_prod] using this
    · rintro ⟨xbar, hxbar, rfl⟩
      refine ⟨prodChartApply m I p₀ (r, xbar), ⟨(r, xbar), hxbar, rfl⟩, ?_⟩
      rw [splitJoinCLE_symm_prodChartApply]
      simp [Opens.chartAt_eq]
  let kI : ℝ → ℝ := (I : Set ℝ).indicator k
  let Tbar : Set (EuclideanSpace ℝ (Fin m)) := (extChartAt (𝓡 m) p₀.2).target
  let detI : EuclideanSpace ℝ (Fin m) → ℝ :=
    Tbar.indicator (fun u ↦ Real.sqrt (chartFiberMatrix p₀.2 u).det)
  have hkI_meas : Measurable kI :=
    measurable_indicator_of_continuousOn I.isOpen hk_cont
  have hdet_cont : ContinuousOn (fun u ↦ Real.sqrt (chartFiberMatrix p₀.2 u).det) Tbar :=
    (contDiffOn_chartFiberMatrix_det p₀.2).continuousOn.sqrt
  have hdetI_meas : Measurable detI :=
    measurable_indicator_of_continuousOn (isOpen_extChartAt_target p₀.2) hdet_cont
  let f : ℝ × EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun q ↦
    S'.indicator (fun q' ↦ ENNReal.ofReal (kI q'.1 * detI q'.2)) q
  have hf_meas : Measurable f :=
    Measurable.indicator
      (ENNReal.continuous_ofReal.measurable.comp
        ((hkI_meas.comp measurable_fst).mul (hdetI_meas.comp measurable_snd)))
      hS'_meas
  have hf_val : ∀ q ∈ S',
      f q = ENNReal.ofReal (k q.1 * Real.sqrt (chartFiberMatrix p₀.2 q.2).det) := by
    intro q hq
    have hq_dom := hS'_sub hq
    simp only [f, kI, detI, Tbar, indicator_of_mem hq, indicator_of_mem hq_dom.1,
      indicator_of_mem hq_dom.2]
  have h_sub_lint :
      ∫⁻ r : ↥I, ENNReal.ofReal (k r.1) * ν (Prod.mk r ⁻¹' s) ∂intervalMeasure I =
        ∫⁻ t in (I : Set ℝ), ∫⁻ u, f (t, u) ∂MeasureTheory.volume ∂MeasureTheory.volume := by
    have h_eq_fn : ∀ r : ↥I,
        ENNReal.ofReal (k r.1) * ν (Prod.mk r ⁻¹' s) =
          ∫⁻ u, f (r.1, u) ∂MeasureTheory.volume := by
      intro r
      rw [hslice r, ← hS'_slice r, ← lintegral_indicator (hS'_meas.preimage measurable_prodMk_left)]
      simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : (r.1, u) ∈ S'
      · have hmem : u ∈ Prod.mk (r : ℝ) ⁻¹' S' := hu
        rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul (hk_nn r.1 r.2), hf_val (r.1, u) hu]
      · have hnmem : u ∉ Prod.mk (r : ℝ) ⁻¹' S' := hu
        simp [f, indicator_of_notMem hnmem, indicator_of_notMem hu]
    calc ∫⁻ r : ↥I, ENNReal.ofReal (k r.1) * ν (Prod.mk r ⁻¹' s) ∂intervalMeasure I
        = ∫⁻ r : ↥I, (fun t : ℝ ↦ ∫⁻ u, f (t, u) ∂MeasureTheory.volume) r.1
            ∂intervalMeasure I := lintegral_congr h_eq_fn
      _ = ∫⁻ t in (I : Set ℝ), ∫⁻ u, f (t, u) ∂MeasureTheory.volume ∂MeasureTheory.volume := by
          rw [intervalMeasure_def]
          exact lintegral_subtype_comap I.isOpen.measurableSet
            (fun t : ℝ ↦ ∫⁻ u, f (t, u) ∂MeasureTheory.volume)
  have h_rest_univ :
      ∫⁻ t in (I : Set ℝ), ∫⁻ u, f (t, u) ∂MeasureTheory.volume ∂MeasureTheory.volume =
        ∫⁻ t : ℝ, ∫⁻ u, f (t, u) ∂MeasureTheory.volume ∂MeasureTheory.volume := by
    rw [← lintegral_indicator I.isOpen.measurableSet]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ (I : Set ℝ)
    · simp [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht]
      symm
      change ∫⁻ u, (f ∘ Prod.mk t) u ∂MeasureTheory.volume = 0
      rw [lintegral_eq_zero_iff (hf_meas.comp measurable_prodMk_left)]
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have hn : (t, u) ∉ S' := fun hmem ↦ ht (hS'_sub hmem).1
      simp [f, indicator_of_notMem hn]
  have h_fubini :
      ∫⁻ t : ℝ, ∫⁻ u, f (t, u) ∂MeasureTheory.volume ∂MeasureTheory.volume =
        ∫⁻ q : ℝ × EuclideanSpace ℝ (Fin m), f q ∂MeasureTheory.volume := by
    rw [Measure.volume_eq_prod]
    exact (lintegral_prod f hf_meas.aemeasurable).symm
  have h_to_S' :
      ∫⁻ q : ℝ × EuclideanSpace ℝ (Fin m), f q ∂MeasureTheory.volume =
        ∫⁻ q in S',
          ENNReal.ofReal (k q.1 * Real.sqrt (chartFiberMatrix p₀.2 q.2).det)
            ∂MeasureTheory.volume := by
    rw [show f = S'.indicator (fun q' ↦ ENNReal.ofReal (kI q'.1 * detI q'.2)) from rfl,
      lintegral_indicator hS'_meas]
    refine setLIntegral_congr_fun hS'_meas fun q hq ↦ ?_
    have hq_dom := hS'_sub hq
    dsimp only [kI, detI, Tbar]
    rw [indicator_of_mem hq_dom.1, indicator_of_mem hq_dom.2]
  have h_preimage :
      splitJoinCLE (m := m) ⁻¹' ((prodChartApply m I p₀) '' s) = S' := by
    ext q
    refine ⟨?_, ?_⟩
    · intro hq
      exact ⟨splitJoinCLE q, hq, splitJoinCLE.symm_apply_apply q⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  have h_pull :
      ∫⁻ z in (prodChartApply m I p₀) '' s,
          ENNReal.ofReal (k (z 0) * Real.sqrt (chartFiberMatrix p₀.2 (tailVec z)).det)
            ∂MeasureTheory.volume =
        ∫⁻ q in S',
          ENNReal.ofReal (k q.1 * Real.sqrt (chartFiberMatrix p₀.2 q.2).det)
            ∂MeasureTheory.volume := by
    have hemb : MeasurableEmbedding (splitJoinCLE (m := m)) :=
      (splitJoinCLE (m := m)).toHomeomorph.measurableEmbedding
    rw [← (measurePreserving_splitJoinCLE m).setLIntegral_comp_preimage_emb hemb]
    rw [h_preimage]
    refine setLIntegral_congr_fun hS'_meas fun q _ ↦ ?_
    simp [splitJoinCLE_apply]
  rw [hprod, hwith, h_sub_lint, h_rest_univ, h_fubini, h_to_S', h_pull]

private lemma isOpen_prodChartSymm_image_of_subset_domain
    {m : ℕ} {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    (p₀ : ↥I × Mbar) {B : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hB_open : IsOpen B) (hB_sub : B ⊆ prodChartDomain m I p₀.2) :
    IsOpen (prodChartSymm m I p₀ '' B) ∧
      prodChartSymm m I p₀ '' B ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source ∧
      (prodChartApply m I p₀) '' (prodChartSymm m I p₀ '' B) = B := by
  let Iprod := 𝓘(ℝ, ℝ).prod (𝓡 m)
  let c := chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) p₀
  have he_eq : extChartAt Iprod p₀ = c.toPartialEquiv :=
    PartialEquiv.ext (fun _ ↦ rfl) (fun _ ↦ Prod.ext (Subtype.ext rfl) rfl)
      (by simp [extChartAt, OpenPartialHomeomorph.extend, Iprod, c])
  let B' : Set (ℝ × EuclideanSpace ℝ (Fin m)) := splitJoinCLE.symm '' B
  have hB'_open : IsOpen B' :=
    (splitJoinCLE (m := m)).symm.toHomeomorph.isOpenMap B hB_open
  have hB'_sub : B' ⊆ c.target := by
    rintro q ⟨z, hz, rfl⟩
    rw [← he_eq]
    exact splitJoinCLE_symm_mem_target m I (hB_sub hz)
  have himg_eq : c.symm '' B' = c.source ∩ c ⁻¹' B' :=
    c.symm_image_eq_source_inter_preimage hB'_sub
  have hsym_eq : prodChartSymm m I p₀ '' B = c.symm '' B' := by
    ext p
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨splitJoinCLE.symm z, ⟨z, hz, rfl⟩, ?_⟩
      rw [prodChartSymm_def, he_eq]; rfl
    · rintro ⟨q, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      rw [prodChartSymm_def, he_eq]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hsym_eq, himg_eq]
    exact c.continuousOn.isOpen_inter_preimage c.open_source hB'_open
  · rw [hsym_eq, he_eq]
    rintro p ⟨q, hq, rfl⟩
    exact c.map_target (hB'_sub hq)
  · ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨p, ⟨z', hz', rfl⟩, rfl⟩
      rwa [prodChartApply_prodChartSymm m I (hB_sub hz')]
    · intro hz
      exact ⟨prodChartSymm m I p₀ z, ⟨z, hz, rfl⟩, prodChartApply_prodChartSymm m I (hB_sub hz)⟩

private lemma le_of_represents_prodChart
    {m : ℕ} {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [MeasurableSpace Mbar] [BorelSpace Mbar]
    {μ : Measure (↥I × Mbar)} {p₀ : ↥I × Mbar}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h1_cont : ContinuousOn σ₁ (prodChartDomain m I p₀.2))
    (h2_cont : ContinuousOn σ₂ (prodChartDomain m I p₀.2))
    (h2_nn : ∀ z ∈ prodChartDomain m I p₀.2, 0 ≤ σ₂ z)
    (h1_rep : ∀ ⦃s : Set (↥I × Mbar)⦄, MeasurableSet s →
      s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source →
      μ s = ∫⁻ z in (prodChartApply m I p₀) '' s, ENNReal.ofReal (σ₁ z) ∂MeasureTheory.volume)
    (h2_rep : ∀ ⦃s : Set (↥I × Mbar)⦄, MeasurableSet s →
      s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source →
      μ s = ∫⁻ z in (prodChartApply m I p₀) '' s, ENNReal.ofReal (σ₂ z) ∂MeasureTheory.volume)
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))} (hz₀ : z₀ ∈ prodChartDomain m I p₀.2) :
    σ₁ z₀ ≤ σ₂ z₀ := by
  by_contra hlt
  push Not at hlt
  let T := prodChartDomain m I p₀.2
  have hT_nhds : T ∈ 𝓝 z₀ := (isOpen_prodChartDomain m I p₀.2).mem_nhds hz₀
  set a := (2 * σ₂ z₀ + σ₁ z₀) / 3 with ha_def
  set b := (σ₂ z₀ + 2 * σ₁ z₀) / 3 with hb_def
  have h02 : 0 ≤ σ₂ z₀ := h2_nn z₀ hz₀
  have hab : a < b := by linarith [ha_def, hb_def]
  have hb_pos : 0 < b := by linarith [hb_def]
  have h1_at : ContinuousAt σ₁ z₀ := h1_cont.continuousAt hT_nhds
  have h2_at : ContinuousAt σ₂ z₀ := h2_cont.continuousAt hT_nhds
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ T ∧ b ≤ σ₁ z ∧ σ₂ z ≤ a := by
    filter_upwards [hT_nhds,
      h1_at.eventually (isOpen_Ioi.mem_nhds (show b < σ₁ z₀ by linarith [hb_def])),
      h2_at.eventually (isOpen_Iio.mem_nhds (show σ₂ z₀ < a by linarith [ha_def]))]
      with z hzT h1z h2z
    exact ⟨hzT, le_of_lt h1z, le_of_lt h2z⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let B := Metric.ball z₀ r
  obtain ⟨hs_open, hs_sub, hs_img⟩ :=
    isOpen_prodChartSymm_image_of_subset_domain p₀ Metric.isOpen_ball fun z hz ↦ (hr z hz).1
  let s := prodChartSymm m I p₀ '' B
  have hms1 := h1_rep hs_open.measurableSet hs_sub
  have hms2 := h2_rep hs_open.measurableSet hs_sub
  rw [hs_img] at hms1 hms2
  have hge : ENNReal.ofReal b * MeasureTheory.volume B ≤ μ s := by
    rw [hms1, ← setLIntegral_const B (ENNReal.ofReal b)]
    exact setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal (hr z hz).2.1
  have hle : μ s ≤ ENNReal.ofReal a * MeasureTheory.volume B := by
    rw [hms2, ← setLIntegral_const B (ENNReal.ofReal a)]
    exact setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal (hr z hz).2.2
  have hvol_pos : 0 < MeasureTheory.volume B :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr hr_pos)
  have hlt_ab : ENNReal.ofReal a < ENNReal.ofReal b :=
    (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hab
  have hstrict : ENNReal.ofReal a * MeasureTheory.volume B <
      ENNReal.ofReal b * MeasureTheory.volume B :=
    ENNReal.mul_lt_mul_left hvol_pos.ne' measure_ball_lt_top.ne hlt_ab
  exact (hge.trans hle).not_gt hstrict

/-- **Uniqueness of Continuous Nonnegative Product-Chart Densities.** -/
theorem eqOn_of_represents_prodChart
    {m : ℕ} {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [MeasurableSpace Mbar] [BorelSpace Mbar]
    {μ : Measure (↥I × Mbar)} {p₀ : ↥I × Mbar}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h1_cont : ContinuousOn σ₁ (prodChartDomain m I p₀.2))
    (h2_cont : ContinuousOn σ₂ (prodChartDomain m I p₀.2))
    (h1_nn : ∀ z ∈ prodChartDomain m I p₀.2, 0 ≤ σ₁ z)
    (h2_nn : ∀ z ∈ prodChartDomain m I p₀.2, 0 ≤ σ₂ z)
    (h1_rep : ∀ ⦃s : Set (↥I × Mbar)⦄, MeasurableSet s →
      s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source →
      μ s = ∫⁻ z in (prodChartApply m I p₀) '' s, ENNReal.ofReal (σ₁ z) ∂MeasureTheory.volume)
    (h2_rep : ∀ ⦃s : Set (↥I × Mbar)⦄, MeasurableSet s →
      s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source →
      μ s = ∫⁻ z in (prodChartApply m I p₀) '' s, ENNReal.ofReal (σ₂ z) ∂MeasureTheory.volume) :
    EqOn σ₁ σ₂ (prodChartDomain m I p₀.2) :=
  fun _ hz ↦ le_antisymm
    (le_of_represents_prodChart h1_cont h2_cont h2_nn h1_rep h2_rep hz)
    (le_of_represents_prodChart h2_cont h1_cont h1_nn h2_rep h1_rep hz)

/-- Global Busemann--Hausdorff volume measure on `M = ↥I × Mbar` for `F = ᾱ φ(r, s)`
(**Lemma 3.1**): `dV_{BH} = k_{BH}(r) dr ∧ dV_{ᾱ}`. -/
noncomputable def manifoldBHMeasure
    {m : ℕ} (I : TopologicalSpace.Opens ℝ)
    (Mbar : Type*) [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) 1 Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    (phi : ℝ → ℝ → ℝ) : Measure (↥I × Mbar) :=
  warpedMeasure (m := m) I Mbar (warpedBHFactor m phi)

/-- Definitional formula for `manifoldBHMeasure`. -/
theorem manifoldBHMeasure_def
    {m : ℕ} (I : TopologicalSpace.Opens ℝ)
    (Mbar : Type*) [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) 1 Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    (phi : ℝ → ℝ → ℝ) :
    manifoldBHMeasure (m := m) I Mbar phi =
      warpedMeasure (m := m) I Mbar (warpedBHFactor m phi) := by rfl

/-- Global Holmes--Thompson volume measure on `M = ↥I × Mbar` for `F = ᾱ φ(r, s)`
(**Lemma 3.1**): `dV_{HT} = k_{HT}(r) dr ∧ dV_{ᾱ}`. -/
noncomputable def manifoldHTMeasure
    {m : ℕ} (I : TopologicalSpace.Opens ℝ)
    (Mbar : Type*) [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) 1 Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    (phi phis phiss : ℝ → ℝ → ℝ) : Measure (↥I × Mbar) :=
  warpedMeasure (m := m) I Mbar (warpedHTFactor m phi phis phiss)

/-- Definitional formula for `manifoldHTMeasure`. -/
theorem manifoldHTMeasure_def
    {m : ℕ} (I : TopologicalSpace.Opens ℝ)
    (Mbar : Type*) [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) 1 Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    (phi phis phiss : ℝ → ℝ → ℝ) :
    manifoldHTMeasure (m := m) I Mbar phi phis phiss =
      warpedMeasure (m := m) I Mbar (warpedHTFactor m phi phis phiss) := by rfl

/-- **Lemma 3.1 (Busemann--Hausdorff measure on `M = I × M̄` in product charts).**
In every product chart centered at `p₀ : ↥I × Mbar`, `manifoldBHMeasure I Mbar phi` has
coordinate density
`busemannHausdorffSigma (prodChartFinsler m I (manifoldWarpedFinslerOfPhi ...) p₀ z)`. -/
theorem manifoldBHMeasure_apply_chart
    {m : ℕ} (hm : 1 ≤ m) {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    {phi : ℝ → ℝ → ℝ}
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hk_cont : ContinuousOn (warpedBHFactor m phi) (I : Set ℝ))
    (hphi_cont : ∀ r ∈ (I : Set ℝ), Continuous (phi r))
    (hphi_pos : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, 0 < phi r s)
    (p₀ : ↥I × Mbar) {s : Set (↥I × Mbar)} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source) :
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
    manifoldBHMeasure (m := m) I Mbar phi s =
      ∫⁻ z in (prodChartApply m I p₀) '' s,
        ENNReal.ofReal (busemannHausdorffSigma
          (prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀ z))
          ∂MeasureTheory.volume := by
  dsimp only
  let _inst : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
  have hEq : ∀ z ∈ prodChartDomain m I p₀.2, ∀ v,
      prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀ z v =
        warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi z v :=
    fun z hz v ↦ prodChartFinsler_manifoldWarpedFinslerOfPhi m I phi p₀ hz v
  have hFp₀ : IsSmoothFinslerMetricOn (warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi)
      (prodChartDomain m I p₀.2) :=
    (isSmoothFinslerMetricOn_congr hEq).mp ((isManifoldProductFinsler_iff_chart m I _).mp hF p₀)
  have hk_pos : ∀ r ∈ (I : Set ℝ), 0 ≤ warpedBHFactor m phi r := fun r hr ↦ by
    let z : EuclideanSpace ℝ (Fin (m + 1)) := joinVec r (extChartAt (𝓡 m) p₀.2 p₀.2)
    have hz : z ∈ prodChartDomain m I p₀.2 := by
      rw [prodChartDomain_def]
      refine ⟨?_, ?_⟩
      · change z 0 ∈ (I : Set ℝ); simp [z, hr]
      · simp [z]
    have hz0 : z 0 = r := by simp [z]
    have hz_tgt : tailVec z ∈ (extChartAt (𝓡 m) p₀.2).target :=
      (prodChartDomain_def m I p₀.2 ▸ hz).2
    rw [← hz0]
    exact (warpedBHFactor_pos hm (posDef_chartFiberMatrix p₀.2 hz_tgt) (hFp₀.2 z hz)
      (by rw [hz0]; exact hphi_cont r hr) (by rw [hz0]; exact hphi_pos r hr)).le
  rw [manifoldBHMeasure_def (m := m), warpedMeasure_apply_chart hk_cont hk_pos p₀ hs_meas hs_sub]
  refine setLIntegral_congr_fun (measurableSet_prodChartApply_image m I p₀ hs_meas hs_sub) ?_
  rintro z ⟨p, hp, rfl⟩
  dsimp only
  have hp_src : p ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source := hs_sub hp
  have hz : prodChartApply m I p₀ p ∈ prodChartDomain m I p₀.2 :=
    prodChartApply_mem_prodChartDomain m I hp_src
  have hz0 : prodChartApply m I p₀ p 0 = p.1.1 := prodChartApply_zero m I p₀ p
  have hF_eq : prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀
      (prodChartApply m I p₀ p) =
      warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi (prodChartApply m I p₀ p) :=
    funext (hEq _ hz)
  have hz_tgt : tailVec (prodChartApply m I p₀ p) ∈ (extChartAt (𝓡 m) p₀.2).target :=
    (prodChartDomain_def m I p₀.2 ▸ hz).2
  rw [hF_eq, busemannHausdorffSigma_warpedFinslerOfPhi hm (posDef_chartFiberMatrix p₀.2 hz_tgt)
    (hFp₀.2 _ hz) (by rw [hz0]; exact hphi_cont p.1.1 p.1.2)
    (by rw [hz0]; exact hphi_pos p.1.1 p.1.2)]

/-- **Lemma 3.1 (Holmes--Thompson measure on `M = I × M̄` in product charts).**
In every product chart centered at `p₀ : ↥I × Mbar`, `manifoldHTMeasure I Mbar phi phis phiss` has
coordinate density
`holmesThompsonSigma (prodChartFinsler m I (manifoldWarpedFinslerOfPhi ...) p₀ z)`. -/
theorem manifoldHTMeasure_apply_chart
    {m : ℕ} (hm : 1 ≤ m) {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    {phi phis phiss : ℝ → ℝ → ℝ}
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hk_cont : ContinuousOn (warpedHTFactor m phi phis phiss) (I : Set ℝ))
    (hphi_pos : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, 0 < phi r s)
    (hphis : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, HasDerivAt (phi r) (phis r s) s)
    (hphiss : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, HasDerivAt (phis r) (phiss r s) s)
    (hphiss_meas : ∀ r ∈ (I : Set ℝ), Measurable (phiss r))
    (p₀ : ↥I × Mbar) {s : Set (↥I × Mbar)} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source) :
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
    manifoldHTMeasure (m := m) I Mbar phi phis phiss s =
      ∫⁻ z in (prodChartApply m I p₀) '' s,
        ENNReal.ofReal (holmesThompsonSigma
          (prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀ z))
          ∂MeasureTheory.volume := by
  dsimp only
  let _inst : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
  have hEq : ∀ z ∈ prodChartDomain m I p₀.2, ∀ v,
      prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀ z v =
        warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi z v :=
    fun z hz v ↦ prodChartFinsler_manifoldWarpedFinslerOfPhi m I phi p₀ hz v
  have hFp₀ : IsSmoothFinslerMetricOn (warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi)
      (prodChartDomain m I p₀.2) :=
    (isSmoothFinslerMetricOn_congr hEq).mp ((isManifoldProductFinsler_iff_chart m I _).mp hF p₀)
  have hk_pos : ∀ r ∈ (I : Set ℝ), 0 ≤ warpedHTFactor m phi phis phiss r := fun r hr ↦ by
    let z : EuclideanSpace ℝ (Fin (m + 1)) := joinVec r (extChartAt (𝓡 m) p₀.2 p₀.2)
    have hz : z ∈ prodChartDomain m I p₀.2 := by
      rw [prodChartDomain_def]
      refine ⟨?_, ?_⟩
      · change z 0 ∈ (I : Set ℝ); simp [z, hr]
      · simp [z]
    have hz0 : z 0 = r := by simp [z]
    have hz_tgt : tailVec z ∈ (extChartAt (𝓡 m) p₀.2).target :=
      (prodChartDomain_def m I p₀.2 ▸ hz).2
    rw [← hz0]
    exact (warpedHTFactor_pos hm (posDef_chartFiberMatrix p₀.2 hz_tgt) (hFp₀.2 z hz)
      (by rw [hz0]; exact hphi_pos r hr) (by rw [hz0]; exact hphis r hr)
      (by rw [hz0]; exact hphiss r hr) (by rw [hz0]; exact hphiss_meas r hr)).le
  rw [manifoldHTMeasure_def (m := m), warpedMeasure_apply_chart hk_cont hk_pos p₀ hs_meas hs_sub]
  refine setLIntegral_congr_fun (measurableSet_prodChartApply_image m I p₀ hs_meas hs_sub) ?_
  rintro z ⟨p, hp, rfl⟩
  dsimp only
  have hp_src : p ∈ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source := hs_sub hp
  have hz : prodChartApply m I p₀ p ∈ prodChartDomain m I p₀.2 :=
    prodChartApply_mem_prodChartDomain m I hp_src
  have hz0 : prodChartApply m I p₀ p 0 = p.1.1 := prodChartApply_zero m I p₀ p
  have hF_eq : prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀
      (prodChartApply m I p₀ p) =
      warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi (prodChartApply m I p₀ p) :=
    funext (hEq _ hz)
  have hz_tgt : tailVec (prodChartApply m I p₀ p) ∈ (extChartAt (𝓡 m) p₀.2).target :=
    (prodChartDomain_def m I p₀.2 ▸ hz).2
  rw [hF_eq, holmesThompsonSigma_warpedFinslerOfPhi hm (posDef_chartFiberMatrix p₀.2 hz_tgt)
    (hFp₀.2 _ hz) (by rw [hz0]; exact hphi_pos p.1.1 p.1.2)
    (by rw [hz0]; exact hphis p.1.1 p.1.2)
    (by rw [hz0]; exact hphiss p.1.1 p.1.2)
    (by rw [hz0]; exact hphiss_meas p.1.1 p.1.2)]

/-- Global isotropic $S$-curvature on `M = ↥I × Mbar` relative to a Borel volume measure `μ`:
in every product chart centered at `p₀ : ↥I × Mbar`, `μ` has a positive `C^1` coordinate density
`σ` with respect to which the chart pullback of `F` has isotropic $S$-curvature with scalar factor
`c`. -/
def IsIsotropicManifoldProductSCurvature
    (m : ℕ) (I : TopologicalSpace.Opens ℝ)
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar]
    (μ : Measure (↥I × Mbar))
    (F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ)
    (c : ↥I × Mbar → ℝ) : Prop :=
  ∀ p₀ : ↥I × Mbar, ∃ σ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
    ContDiffOn ℝ 1 σ (prodChartDomain m I p₀.2) ∧
    (∀ z ∈ prodChartDomain m I p₀.2, 0 < σ z) ∧
    (∀ ⦃s : Set (↥I × Mbar)⦄, MeasurableSet s →
      s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source →
      μ s = ∫⁻ z in (prodChartApply m I p₀) '' s, ENNReal.ofReal (σ z) ∂MeasureTheory.volume) ∧
    IsIsotropicSCurvatureOn σ (prodChartFinsler m I F p₀) (prodChartDomain m I p₀.2)
      (fun z ↦ c (prodChartSymm m I p₀ z))

/-- Definitional formula for `IsIsotropicManifoldProductSCurvature`. -/
theorem isIsotropicManifoldProductSCurvature_def
    (m : ℕ) (I : TopologicalSpace.Opens ℝ)
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar]
    (μ : Measure (↥I × Mbar))
    (F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ)
    (c : ↥I × Mbar → ℝ) :
    IsIsotropicManifoldProductSCurvature m I μ F c =
      ∀ p₀ : ↥I × Mbar, ∃ σ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContDiffOn ℝ 1 σ (prodChartDomain m I p₀.2) ∧
        (∀ z ∈ prodChartDomain m I p₀.2, 0 < σ z) ∧
        (∀ ⦃s : Set (↥I × Mbar)⦄, MeasurableSet s →
          s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source →
          μ s = ∫⁻ z in (prodChartApply m I p₀) '' s,
            ENNReal.ofReal (σ z) ∂MeasureTheory.volume) ∧
        IsIsotropicSCurvatureOn σ (prodChartFinsler m I F p₀) (prodChartDomain m I p₀.2)
          (fun z ↦ c (prodChartSymm m I p₀ z)) := by rfl

/-- Characterization of `IsIsotropicManifoldProductSCurvature`. -/
theorem isIsotropicManifoldProductSCurvature_iff
    {m : ℕ} {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar]
    {μ : Measure (↥I × Mbar)}
    {F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ}
    {c : ↥I × Mbar → ℝ} :
    IsIsotropicManifoldProductSCurvature m I μ F c ↔
      ∀ p₀ : ↥I × Mbar, ∃ σ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContDiffOn ℝ 1 σ (prodChartDomain m I p₀.2) ∧
        (∀ z ∈ prodChartDomain m I p₀.2, 0 < σ z) ∧
        (∀ ⦃s : Set (↥I × Mbar)⦄, MeasurableSet s →
          s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source →
          μ s = ∫⁻ z in (prodChartApply m I p₀) '' s,
            ENNReal.ofReal (σ z) ∂MeasureTheory.volume) ∧
        IsIsotropicSCurvatureOn σ (prodChartFinsler m I F p₀) (prodChartDomain m I p₀.2)
          (fun z ↦ c (prodChartSymm m I p₀ z)) := by exact Iff.rfl

private lemma contDiffOn_sqrt_det_chartFiberMatrix
    {m : ℕ} {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    (p₀ : ↥I × Mbar) :
    ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      Real.sqrt (chartFiberMatrix p₀.2 (tailVec z)).det) (prodChartDomain m I p₀.2) := by
  have hdet : ContDiffOn ℝ ∞ (fun u ↦ (chartFiberMatrix (m := m) p₀.2 u).det)
      (extChartAt (𝓡 m) p₀.2).target :=
    contDiffOn_chartFiberMatrix_det p₀.2
  have hsqrt : ContDiffOn ℝ ∞ (fun u ↦ Real.sqrt (chartFiberMatrix p₀.2 u).det)
      (extChartAt (𝓡 m) p₀.2).target :=
    hdet.sqrt fun u hu ↦ (posDef_chartFiberMatrix p₀.2 hu).det_pos.ne'
  have hcomp : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      Real.sqrt (chartFiberMatrix p₀.2 (tailVec z)).det) (prodChartDomain m I p₀.2) :=
    hsqrt.comp tailVecCLM.contDiff.contDiffOn fun _ hz ↦
      (prodChartDomain_def m I p₀.2 ▸ hz).2
  exact hcomp.of_le (by simp)

/-- **Theorem 3.2 on `M = I × M̄` (general warped measure `k(r) dr ⊗ dV_{ᾱ}`, Eq. (41)).**
-/
theorem isIsotropicManifoldProductSCurvature_warpedMeasure_iff
    {m : ℕ} (hm : 1 ≤ m) {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    {phi : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {k k' : ℝ → ℝ} (hk_cd : ContDiffOn ℝ 1 k (I : Set ℝ))
    (hk_pos : ∀ r ∈ (I : Set ℝ), 0 < k r)
    (hk_deriv : ∀ r ∈ (I : Set ℝ), HasDerivAt k (k' r) r)
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hW_all : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, (r, s) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (c : ↥I × Mbar → ℝ) :
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
    IsIsotropicManifoldProductSCurvature m I (warpedMeasure (m := m) I Mbar k)
        (manifoldWarpedFinslerOfPhi I Mbar phi) c ↔
      ∀ p : ↥I × Mbar, ∀ s : ℝ, ((p.1 : ℝ), s) ∈ Wdom →
        Phis (p.1 : ℝ) s + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs (p.1 : ℝ) s -
            s * Psis (p.1 : ℝ) s + (-(k' (p.1 : ℝ) / k (p.1 : ℝ))) * s =
          (m + 2 : ℝ) * c p * phi (p.1 : ℝ) s := by
  dsimp only
  let _inst : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
  let σw (p₀ : ↥I × Mbar) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    k (z 0) * Real.sqrt (chartFiberMatrix p₀.2 (tailVec z)).det
  have hσw_cd : ∀ p₀ : ↥I × Mbar, ContDiffOn ℝ 1 (σw p₀) (prodChartDomain m I p₀.2) := by
    intro p₀
    have hk0 : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ k (z 0))
        (prodChartDomain m I p₀.2) :=
      hk_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).contDiff.contDiffOn
        fun _ hz ↦ (prodChartDomain_def m I p₀.2 ▸ hz).1
    exact hk0.mul (contDiffOn_sqrt_det_chartFiberMatrix p₀)
  have hσw_pos : ∀ p₀ : ↥I × Mbar, ∀ z ∈ prodChartDomain m I p₀.2, 0 < σw p₀ z :=
    fun p₀ z hz ↦
      mul_pos (hk_pos (z 0) (prodChartDomain_def m I p₀.2 ▸ hz).1)
        (Real.sqrt_pos.mpr
          (posDef_chartFiberMatrix p₀.2 (prodChartDomain_def m I p₀.2 ▸ hz).2).det_pos)
  have hσw_rep : ∀ p₀ : ↥I × Mbar, ∀ ⦃s : Set (↥I × Mbar)⦄, MeasurableSet s →
      s ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀).source →
      warpedMeasure (m := m) I Mbar k s =
        ∫⁻ z in (prodChartApply m I p₀) '' s, ENNReal.ofReal (σw p₀ z) ∂MeasureTheory.volume :=
    fun p₀ _ hs hsub ↦ warpedMeasure_apply_chart hk_cd.continuousOn
      (fun r hr ↦ (hk_pos r hr).le) p₀ hs hsub
  have hEqChart : ∀ p₀ : ↥I × Mbar, ∀ z ∈ prodChartDomain m I p₀.2, ∀ v,
      prodChartFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi) p₀ z v =
        warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi z v :=
    fun p₀ z hz v ↦ prodChartFinsler_manifoldWarpedFinslerOfPhi m I phi p₀ hz v
  have hChart_iff : ∀ p₀ : ↥I × Mbar,
      IsIsotropicSCurvatureOn (σw p₀) (warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi)
          (prodChartDomain m I p₀.2) (fun z ↦ c (prodChartSymm m I p₀ z)) ↔
        ∀ z ∈ prodChartDomain m I p₀.2, ∀ s : ℝ, (z 0, s) ∈ Wdom →
          warpedIsotropicSCurvatureODE m phi Phis (warpedPsi w ws wss wr wrs) Psis
            (fun r ↦ -(k' r / k r)) (fun z' ↦ c (prodChartSymm m I p₀ z')) z s := by
    intro p₀
    have hFp₀ : IsSmoothFinslerMetricOn (warpedFinslerOfPhi (chartFiberMatrix p₀.2) phi)
        (prodChartDomain m I p₀.2) :=
      (isSmoothFinslerMetricOn_congr (hEqChart p₀)).mp
        ((isManifoldProductFinsler_iff_chart m I _).mp hF p₀)
    exact isIsotropicSCurvatureOn_warpedDensity_iff hm (isOpen_extChartAt_target p₀.2)
      (contDiffOn_chartFiberMatrix (m := m) p₀.2) hWdom hw_cd hphi_pos hw_eq hws hwss hwr hwrs
      hk_cd hk_pos hk_deriv (isOpen_prodChartDomain m I p₀.2) hFp₀
      (fun _ hz ↦ (prodChartDomain_def m I p₀.2 ▸ hz).1)
      (fun _ hz ↦ (prodChartDomain_def m I p₀.2 ▸ hz).2)
      (fun _ hu ↦ posDef_chartFiberMatrix p₀.2 hu)
      (fun z hz _ _ ↦ hW_all (z 0) (prodChartDomain_def m I p₀.2 ▸ hz).1 _) hΛ hPhis hPsis _
  constructor
  · intro hiso p s hsW
    rcases hiso p with ⟨σ, hσ_cd, hσ_pos, hσ_rep, hσ_iso⟩
    have hEqσ : EqOn σ (σw p) (prodChartDomain m I p.2) :=
      eqOn_of_represents_prodChart hσ_cd.continuousOn (hσw_cd p).continuousOn
        (fun z hz ↦ (hσ_pos z hz).le) (fun z hz ↦ (hσw_pos p z hz).le) hσ_rep (hσw_rep p)
    have h_iso_w : IsIsotropicSCurvatureOn (σw p)
        (warpedFinslerOfPhi (chartFiberMatrix p.2) phi)
        (prodChartDomain m I p.2) (fun z ↦ c (prodChartSymm m I p z)) :=
      (isIsotropicSCurvatureOn_congr (isOpen_prodChartDomain m I p.2) hEqσ (hEqChart p)
        (fun _ _ ↦ rfl)).mp hσ_iso
    let z₀ := prodChartApply m I p p
    have hz₀ : z₀ ∈ prodChartDomain m I p.2 :=
      prodChartApply_mem_prodChartDomain m I (mem_extChartAt_source p)
    have hz₀_0 : z₀ 0 = (p.1 : ℝ) := prodChartApply_zero m I p p
    have hsym_p : prodChartSymm m I p z₀ = p :=
      prodChartSymm_prodChartApply m I (mem_extChartAt_source p)
    have hode := (hChart_iff p).mp h_iso_w z₀ hz₀ s (by rwa [hz₀_0])
    rwa [warpedIsotropicSCurvatureODE_def, hz₀_0, hsym_p] at hode
  · intro hode p₀
    refine ⟨σw p₀, hσw_cd p₀, hσw_pos p₀, hσw_rep p₀, ?_⟩
    rw [isIsotropicSCurvatureOn_congr (isOpen_prodChartDomain m I p₀.2) (fun _ _ ↦ rfl)
      (hEqChart p₀) (fun _ _ ↦ rfl), hChart_iff p₀]
    intro z hz s hsW
    rw [warpedIsotropicSCurvatureODE_def]
    have h1 := hode (prodChartSymm m I p₀ z) s (by rw [prodChartSymm_fst_val m I hz]; exact hsW)
    rwa [prodChartSymm_fst_val m I hz] at h1

/-- **Theorem 3.2 on `M = I × M̄` (Busemann--Hausdorff measure `dV_{BH}`).** -/
theorem isIsotropicManifoldProductSCurvature_busemannHausdorff_iff
    {m : ℕ} (hm : 1 ≤ m) {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    {phi : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {kBH' : ℝ → ℝ} (hk_cd : ContDiffOn ℝ 1 (warpedBHFactor m phi) (I : Set ℝ))
    (hk_pos : ∀ r ∈ (I : Set ℝ), 0 < warpedBHFactor m phi r)
    (hk_deriv : ∀ r ∈ (I : Set ℝ), HasDerivAt (warpedBHFactor m phi) (kBH' r) r)
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hW_all : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, (r, s) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (c : ↥I × Mbar → ℝ) :
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
    IsIsotropicManifoldProductSCurvature m I (manifoldBHMeasure (m := m) I Mbar phi)
        (manifoldWarpedFinslerOfPhi I Mbar phi) c ↔
      ∀ p : ↥I × Mbar, ∀ s : ℝ, ((p.1 : ℝ), s) ∈ Wdom →
        Phis (p.1 : ℝ) s + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs (p.1 : ℝ) s -
            s * Psis (p.1 : ℝ) s + (-(kBH' (p.1 : ℝ) / warpedBHFactor m phi (p.1 : ℝ))) * s =
          (m + 2 : ℝ) * c p * phi (p.1 : ℝ) s :=
  isIsotropicManifoldProductSCurvature_warpedMeasure_iff hm hWdom hw_cd hphi_pos hw_eq hws hwss
    hwr hwrs hk_cd hk_pos hk_deriv hF hW_all hΛ hPhis hPsis c

/-- **Theorem 3.2 on `M = I × M̄` (Holmes--Thompson measure `dV_{HT}`).** -/
theorem isIsotropicManifoldProductSCurvature_holmesThompson_iff
    {m : ℕ} (hm : 1 ≤ m) {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ} {Wdom : Set (ℝ × ℝ)} (hWdom : IsOpen Wdom)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) Wdom)
    (hphi_pos : ∀ p ∈ Wdom, 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ Wdom, w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hws : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ Wdom, HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ Wdom, HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    {kHT' : ℝ → ℝ} (hk_cd : ContDiffOn ℝ 1 (warpedHTFactor m phi phis phiss) (I : Set ℝ))
    (hk_pos : ∀ r ∈ (I : Set ℝ), 0 < warpedHTFactor m phi phis phiss r)
    (hk_deriv : ∀ r ∈ (I : Set ℝ), HasDerivAt (warpedHTFactor m phi phis phiss) (kHT' r) r)
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hW_all : ∀ r ∈ (I : Set ℝ), ∀ s : ℝ, (r, s) ∈ Wdom)
    (hΛ : ∀ p ∈ Wdom, warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Psis : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ Wdom, HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ Wdom, HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (c : ↥I × Mbar → ℝ) :
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
    IsIsotropicManifoldProductSCurvature m I (manifoldHTMeasure (m := m) I Mbar phi phis phiss)
        (manifoldWarpedFinslerOfPhi I Mbar phi) c ↔
      ∀ p : ↥I × Mbar, ∀ s : ℝ, ((p.1 : ℝ), s) ∈ Wdom →
        Phis (p.1 : ℝ) s + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs (p.1 : ℝ) s -
            s * Psis (p.1 : ℝ) s +
            (-(kHT' (p.1 : ℝ) / warpedHTFactor m phi phis phiss (p.1 : ℝ))) * s =
          (m + 2 : ℝ) * c p * phi (p.1 : ℝ) s :=
  isIsotropicManifoldProductSCurvature_warpedMeasure_iff hm hWdom hw_cd hphi_pos hw_eq hws hwss
    hwr hwrs hk_cd hk_pos hk_deriv hF hW_all hΛ hPhis hPsis c

end ManifoldVolumeAndS

end Papers.arxiv_2011_12045
