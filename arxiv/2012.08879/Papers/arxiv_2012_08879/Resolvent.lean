module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.KernelAlgebra
public import PaperLib.Analysis.IntegralOperator.CompactKernel
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Resolvent Operator, Fredholm Alternative, and Atkinson–Potra Lemma 5.1

Proves from first principles under standard Lean axioms the compactness, Fredholm invertibility,
and resolvent-kernel smoothness bootstrap of Sections 2.1 and 2.3 of G. Rakshit, A. S. Rane, and
K. Patil, *"Richardson extrapolation for the iterated Galerkin solution of Urysohn integral
equations with Green's kernels"* (`arXiv:2012.08879v1`):

1. **Compactness and Fredholm alternative**: constructs `kernelCLM L` on `C(unitIcc, ℝ)` via
   `MeasureTheory.l1ContinuousKernelCLM`, proves compactness (`isCompactOperator_kernelCLM`), and
   deduces continuous linear invertibility `oneSubKernelCLE` whenever `1` is not an eigenvalue
   (`NotEigenvalueOne`).
2. **Resolvent kernel and Atkinson–Potra Lemma 5.1**: defines the continuous resolvent kernel
   `resolventKernelFun`, proves the left and right resolvent equations, and bootstraps full
   `GreenKernel2D d` regularity by induction on `k ≤ d` (`resolventGreenKernel`).
3. **Bounded-measurable resolvent operator and induced kernels $\mathcal{M}_2, \mathcal{M}_3$**:
   extends $(I - \mathcal{K}'(\phi))^{-1} = I + \mathcal{M}$ to bounded measurable functions
   (`resolventOp`, `mOp`), proves both inverse identities, constructs the third-derivative kernel
   `GreenUrysohnKernel.pStar` of order `d - 1`, and proves the Green's-kernel representation
   `composedGreenKernel` for $\mathcal{M}_2$ and $\mathcal{M}_3$.

## Main declarations

* `Papers.«arxiv-2012.08879».NotEigenvalueOne`, `Papers.«arxiv-2012.08879».kernelCLM`,
  `Papers.«arxiv-2012.08879».isCompactOperator_kernelCLM`,
  `Papers.«arxiv-2012.08879».oneSubKernelCLE`.
* `Papers.«arxiv-2012.08879».resolventKernelFun`, `Papers.«arxiv-2012.08879».resolventGreenKernel`:
  Atkinson–Potra Lemma 5.1.
* `Papers.«arxiv-2012.08879».mOp`, `Papers.«arxiv-2012.08879».resolventOp`,
  `Papers.«arxiv-2012.08879».composedGreenKernel`,
  `Papers.«arxiv-2012.08879».GreenUrysohnKernel.pStar`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 2.1 (compactness of $\mathcal{K}'(\phi)$, invertibility of $I - \mathcal{K}'(\phi)$),
  * Section 2.3 ($\mathcal{M}$, $\mathcal{M}_2$, $\mathcal{M}_3$, Atkinson–Potra Lemma 5.1).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Compact Integral Operator, Fredholm Alternative, and Resolvent Kernel -/

instance : CompactSpace unitIcc := isCompact_iff_compactSpace.mp isCompact_Icc

/-- Canonical Lebesgue measure pulled back to the compact interval subtype `unitIcc`. -/
def unitSubMeasure : Measure unitIcc := (volume : Measure ℝ).comap Subtype.val

lemma unitSubMeasure_univ : unitSubMeasure Set.univ = 1 := by
  have hemb := MeasurableEmbedding.subtype_coe (s := unitIcc) measurableSet_Icc
  rw [unitSubMeasure, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe, unitIcc_def, Real.volume_Icc]
  norm_num

instance : IsFiniteMeasure unitSubMeasure :=
  ⟨by rw [unitSubMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- Bridge between integration over `unitSubMeasure` on `↥unitIcc` and `intervalIntegral` on `0..1`.
-/
lemma integral_unitSubMeasure_eq (g : ℝ → ℝ) :
    ∫ y : unitIcc, g y.1 ∂unitSubMeasure = ∫ t in (0 : ℝ)..1, g t := by
  rw [unitSubMeasure, MeasureTheory.integral_subtype_comap (s := unitIcc) measurableSet_Icc,
    intervalIntegral.integral_of_le zero_le_one, unitIcc_def,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Continuous kernel map `C(unitIcc × unitIcc, ℝ)` associated to `L : GreenKernel2D d`. -/
def GreenKernel2D.toContinuousMap {d : ℕ} (L : GreenKernel2D d) : C(unitIcc × unitIcc, ℝ) :=
  ⟨fun p ↦ L.toFun p.1.1 p.2.1,
    L.continuousOn_sq.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun p ↦ ⟨p.1.2, p.2.2⟩⟩

/-- Every Green's kernel defines an `L¹`-continuous kernel on `(unitIcc, unitSubMeasure)`. -/
lemma GreenKernel2D.isL1ContinuousKernel {d : ℕ} (L : GreenKernel2D d) :
    IsL1ContinuousKernel unitSubMeasure (fun s t : unitIcc ↦ L.toFun s.1 t.1) :=
  IsL1ContinuousKernel.continuous unitSubMeasure L.toContinuousMap

/-- The compact linear integral operator `T_L : C(unitIcc, ℝ) →L[ℝ] C(unitIcc, ℝ)` with kernel
`L : GreenKernel2D d`. -/
def kernelCLM {d : ℕ} (L : GreenKernel2D d) : C(unitIcc, ℝ) →L[ℝ] C(unitIcc, ℝ) :=
  l1ContinuousKernelCLM unitSubMeasure (fun s t : unitIcc ↦ L.toFun s.1 t.1) L.isL1ContinuousKernel

lemma kernelCLM_apply {d : ℕ} (L : GreenKernel2D d) (u : C(unitIcc, ℝ)) (s : unitIcc) :
    kernelCLM L u s = ∫ t in (0 : ℝ)..1, L.toFun s.1 t *
      Function.extend Subtype.val u (fun _ ↦ 0) t := by
  rw [kernelCLM, l1ContinuousKernelCLM_apply]
  have h1 : (∫ y : unitIcc, L.toFun s.1 y.1 * u y ∂unitSubMeasure) =
      ∫ y : unitIcc, L.toFun s.1 y.1 *
        Function.extend Subtype.val u (fun _ ↦ 0) y.1 ∂unitSubMeasure :=
    integral_congr_ae (.of_forall fun y ↦ by
      dsimp only
      rw [Subtype.val_injective.extend_apply (u : unitIcc → ℝ)])
  rw [h1]
  exact integral_unitSubMeasure_eq
    (fun t ↦ L.toFun s.1 t * Function.extend Subtype.val u (fun _ ↦ 0) t)

/-- Compactness of `kernelCLM L` on `C(unitIcc, ℝ)` (Section 2.1). -/
theorem isCompactOperator_kernelCLM {d : ℕ} (L : GreenKernel2D d) :
    IsCompactOperator (kernelCLM L) :=
  isCompactOperator_l1ContinuousKernelCLM unitSubMeasure _ L.isL1ContinuousKernel

/-- Standing spectral hypothesis of Sections 2.1, 2.3, and 3: `1` is not an eigenvalue of the
linear integral operator with kernel `k(s, t)` on `C([0, 1])`. -/
def NotEigenvalueOne (k : ℝ → ℝ → ℝ) : Prop :=
  ∀ v : ℝ → ℝ, ContinuousOn v unitIcc →
    (∀ s ∈ unitIcc, v s = ∫ t in (0 : ℝ)..1, k s t * v t) →
    ∀ s ∈ unitIcc, v s = 0

lemma not_hasEigenvalue_one_of_notEigenvalueOne {d : ℕ} {L : GreenKernel2D d}
    (hne : NotEigenvalueOne L.toFun) :
    ¬ Module.End.HasEigenvalue (kernelCLM L : Module.End ℝ C(unitIcc, ℝ)) 1 := by
  classical
  intro heig
  obtain ⟨u, hu_mem, hu_ne⟩ := heig.exists_hasEigenvector
  have hu_eq : kernelCLM L u = u := by
    simpa [Module.End.mem_eigenspace_iff] using hu_mem
  let v : ℝ → ℝ := fun t ↦ if ht : t ∈ unitIcc then u ⟨t, ht⟩ else 0
  have hv_cont : ContinuousOn v unitIcc := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun y ↦ by simp [v, y.2]
  have hv_fix : ∀ s ∈ unitIcc, v s = ∫ t in (0 : ℝ)..1, L.toFun s t * v t := fun s hs ↦ by
    have h := congrArg (fun f : C(unitIcc, ℝ) ↦ f ⟨s, hs⟩) hu_eq
    rw [kernelCLM_apply] at h
    have h_ext : ∀ t : ℝ, Function.extend Subtype.val u (fun _ ↦ 0) t = v t := fun t ↦ by
      dsimp only [v]
      split_ifs with ht
      · exact Subtype.val_injective.extend_apply (u : unitIcc → ℝ) (fun _ ↦ 0) ⟨t, ht⟩
      · exact Function.extend_apply' u (fun _ ↦ 0) t fun ⟨y, hy⟩ ↦ ht (hy ▸ y.2)
    simp_rw [h_ext] at h
    dsimp only [v]
    split_ifs
    exact h.symm
  have hv0 := hne v hv_cont hv_fix
  apply hu_ne
  ext y
  have := hv0 y.1 y.2
  simpa [v, y.2] using this

/-- **Fredholm alternative invertibility of $I - \mathcal{K}'(\phi)$** on `C([0, 1], ℝ)`:
if `1` is not an eigenvalue of `kernelCLM L`, then `1 - kernelCLM L` is a continuous linear
equivalence on `C(unitIcc, ℝ)`. -/
def oneSubKernelCLE {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun) :
    C(unitIcc, ℝ) ≃L[ℝ] C(unitIcc, ℝ) :=
  let hres : (1 : ℝ) ∈ resolventSet ℝ (kernelCLM L) :=
    (IsCompactOperator.hasEigenvalue_or_mem_resolventSet (isCompactOperator_kernelCLM L)
      one_ne_zero).resolve_left (not_hasEigenvalue_one_of_notEigenvalueOne hne)
  let hunit : IsUnit (1 - kernelCLM L) := by
    rw [spectrum.mem_resolventSet_iff] at hres
    simpa [Algebra.algebraMap_eq_smul_one] using hres
  let U := hunit.unit
  { toLinearMap := (1 - kernelCLM L).toLinearMap
    invFun := (U⁻¹ : Units (C(unitIcc, ℝ) →L[ℝ] C(unitIcc, ℝ))).val
    left_inv := fun x ↦ by
      change (U⁻¹ * U).val x = x
      rw [inv_mul_cancel, Units.val_one, one_apply_eq_self]
    right_inv := fun x ↦ by
      change (U * U⁻¹).val x = x
      rw [mul_inv_cancel, Units.val_one, one_apply_eq_self]
    continuous_toFun := (1 - kernelCLM L).continuous
    continuous_invFun := (U⁻¹ : Units (C(unitIcc, ℝ) →L[ℝ] C(unitIcc, ℝ))).val.continuous }

lemma oneSubKernelCLE_apply {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun)
    (u : C(unitIcc, ℝ)) :
    oneSubKernelCLE L hne u = u - kernelCLM L u := by
  change (1 - kernelCLM L) u = u - kernelCLM L u
  simp

/-- Raw resolvent kernel $m(s, t) = ((I - T_L)^{-1} L(\cdot, t))(s)$ on $[0, 1]^2$ (extended by `0`
outside $[0, 1]^2$). -/
def resolventKernelFun {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun)
    (s t : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ unitIcc then
    if ht : t ∈ unitIcc then
      let slice : C(unitIcc, ℝ) :=
        ⟨fun x ↦ L.toFun x.1 t,
          L.continuousOn_sq.comp_continuous (continuous_subtype_val.prodMk continuous_const)
            fun x ↦ ⟨x.2, ht⟩⟩
      ((oneSubKernelCLE L hne).symm slice) ⟨s, hs⟩
    else 0
  else 0

/-- Joint continuity of the resolvent kernel `m(s, t)` on `[0, 1]²`. -/
lemma continuousOn_resolventKernelFun {d : ℕ} (L : GreenKernel2D d)
    (hne : NotEigenvalueOne L.toFun) :
    ContinuousOn (fun p : ℝ × ℝ ↦ resolventKernelFun L hne p.1 p.2) (unitIcc ×ˢ unitIcc) := by
  classical
  let sliceMap : unitIcc → C(unitIcc, ℝ) := fun t ↦
    ⟨fun x ↦ L.toFun x.1 t.1,
      L.continuousOn_sq.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun x ↦ ⟨x.2, t.2⟩⟩
  have hslice_cont : Continuous sliceMap := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    have hunif : UniformContinuous L.toContinuousMap :=
      CompactSpace.uniformContinuous_of_continuous L.toContinuousMap.continuous
    obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖sliceMap t - sliceMap t₀‖ ≤ ε / 2 := by
      rw [ContinuousMap.norm_le _ (half_pos hε).le]
      intro x
      have hd : dist (x, t) (x, t₀) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact ht
      simpa [sliceMap, GreenKernel2D.toContinuousMap, Real.dist_eq, Real.norm_eq_abs] using
        (hb hd).le
    linarith
  let resMap : unitIcc → C(unitIcc, ℝ) := fun t ↦ (oneSubKernelCLE L hne).symm (sliceMap t)
  have hres_cont : Continuous resMap := (oneSubKernelCLE L hne).symm.continuous.comp hslice_cont
  have heval_cont : Continuous (fun p : unitIcc × unitIcc ↦ resMap p.2 p.1) :=
    continuous_eval.comp ((hres_cont.comp continuous_snd).prodMk continuous_fst)
  rw [continuousOn_iff_continuous_domRestrict]
  let e : ↥(unitIcc ×ˢ unitIcc) → unitIcc × unitIcc := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  have he_cont : Continuous e :=
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
  exact (heval_cont.comp he_cont).congr fun p ↦ by
    simp [Set.domRestrict_apply, resolventKernelFun, p.2.1, p.2.2, resMap, sliceMap, e]

/-- **Left resolvent equation**: $m(s, t) - \int_0^1 L(s, \xi) m(\xi, t)\,d\xi = L(s, t)$ for
$s, t \in [0, 1]$. -/
lemma resolventKernelFun_left_eq {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun)
    {s t : ℝ} (hs : s ∈ unitIcc) (ht : t ∈ unitIcc) :
    resolventKernelFun L hne s t -
      ∫ ξ in (0 : ℝ)..1, L.toFun s ξ * resolventKernelFun L hne ξ t = L.toFun s t := by
  classical
  let slice : C(unitIcc, ℝ) :=
    ⟨fun x ↦ L.toFun x.1 t,
      L.continuousOn_sq.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun x ↦ ⟨x.2, ht⟩⟩
  have hinv := (oneSubKernelCLE L hne).apply_symm_apply slice
  have hpt := congrArg (fun f : C(unitIcc, ℝ) ↦ f ⟨s, hs⟩) hinv
  rw [oneSubKernelCLE_apply, ContinuousMap.coe_sub, Pi.sub_apply, kernelCLM_apply] at hpt
  have h1 : resolventKernelFun L hne s t = ((oneSubKernelCLE L hne).symm slice) ⟨s, hs⟩ := by
    simp [resolventKernelFun, hs, ht, slice]
  have h2 : ∫ ξ in (0 : ℝ)..1, L.toFun s ξ * resolventKernelFun L hne ξ t =
      ∫ ξ in (0 : ℝ)..1, L.toFun s ξ *
        Function.extend Subtype.val ((oneSubKernelCLE L hne).symm slice) (fun _ ↦ 0) ξ :=
    intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le zero_le_one] at hξ
      have hξ' : ξ ∈ unitIcc := hξ
      have hres : resolventKernelFun L hne ξ t =
          ((oneSubKernelCLE L hne).symm slice) ⟨ξ, hξ'⟩ := by
        simp [resolventKernelFun, hξ', ht, slice]
      have hext := Subtype.val_injective.extend_apply
        (((oneSubKernelCLE L hne).symm slice : C(unitIcc, ℝ)) : unitIcc → ℝ)
        (fun _ ↦ 0) ⟨ξ, hξ'⟩
      rw [hres]
      exact congrArg (L.toFun s ξ * ·) hext.symm
  rw [h1, h2]
  exact hpt

/-- **Right resolvent equation**: $m(s, t) - \int_0^1 m(s, \xi) L(\xi, t)\,d\xi = L(s, t)$ for
$s, t \in [0, 1]$. -/
lemma resolventKernelFun_right_eq {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun)
    {s t : ℝ} (hs : s ∈ unitIcc) (ht : t ∈ unitIcc) :
    resolventKernelFun L hne s t -
      ∫ ξ in (0 : ℝ)..1, resolventKernelFun L hne s ξ * L.toFun ξ t = L.toFun s t := by
  let m := resolventKernelFun L hne
  have hm_cont : ContinuousOn (fun p : ℝ × ℝ ↦ m p.1 p.2) (unitIcc ×ˢ unitIcc) :=
    continuousOn_resolventKernelFun L hne
  let g : ℝ → ℝ := fun x ↦ ∫ ξ in (0 : ℝ)..1, m x ξ * L.toFun ξ t
  have hg_cont : ContinuousOn g unitIcc := by
    let G : C(unitIcc × unitIcc, ℝ) :=
      ⟨fun p ↦ m p.1.1 p.2.1 * L.toFun p.2.1 t,
        (hm_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) fun p ↦ ⟨p.1.2, p.2.2⟩).mul
          (L.continuousOn_sq.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
            continuous_const) fun p ↦ ⟨p.2.2, ht⟩)⟩
    have hK := IsL1ContinuousKernel.continuous unitSubMeasure G
    have h1 := hK.continuous_integral_mul (ContinuousMap.const unitIcc (1 : ℝ))
    rw [continuousOn_iff_continuous_domRestrict]
    exact h1.congr fun x ↦ by
      simp only [Set.domRestrict_apply, ContinuousMap.const_apply, mul_one, G, g]
      exact integral_unitSubMeasure_eq (fun ξ ↦ m x.1 ξ * L.toFun ξ t)
  let v : ℝ → ℝ := fun x ↦ m x t - (L.toFun x t + g x)
  have hv_cont : ContinuousOn v unitIcc :=
    (hm_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩).sub
      ((L.continuousOn_sq.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hx ↦ ⟨hx, ht⟩).add hg_cont)
  have hv_fix : ∀ x ∈ unitIcc, v x = ∫ η in (0 : ℝ)..1, L.toFun x η * v η := by
    intro x hx
    have hF_int : Integrable (Function.uncurry fun η ξ ↦ L.toFun x η * m η ξ * L.toFun ξ t)
        ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
      rw [Measure.prod_restrict]
      have hFc : ContinuousOn (fun p : ℝ × ℝ ↦ L.toFun x p.1 * m p.1 p.2 * L.toFun p.2 t)
          (unitIcc ×ˢ unitIcc) :=
        (((L.continuousOn_slice_right hx).comp continuousOn_fst
            (fun (p : ℝ × ℝ) (hp : p ∈ unitIcc ×ˢ unitIcc) ↦ hp.1)).mul hm_cont).mul
          (L.continuousOn_sq.comp (continuousOn_snd.prodMk continuousOn_const)
            fun _ hp ↦ ⟨hp.2, ht⟩)
      exact (hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hfub : (∫ η in (0 : ℝ)..1, L.toFun x η * g η) =
        ∫ ξ in (0 : ℝ)..1, (∫ η in (0 : ℝ)..1, L.toFun x η * m η ξ) * L.toFun ξ t := by
      have h1 : ∀ η ∈ unitIcc, L.toFun x η * g η =
          ∫ ξ in (0 : ℝ)..1, L.toFun x η * m η ξ * L.toFun ξ t := fun η _ ↦ by
        dsimp only [g]; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
      have h2 : ∀ ξ ∈ unitIcc, (∫ η in (0 : ℝ)..1, L.toFun x η * m η ξ) * L.toFun ξ t =
          ∫ η in (0 : ℝ)..1, L.toFun x η * m η ξ * L.toFun ξ t := fun ξ _ ↦ by
        rw [← intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_congr fun η hη ↦ h1 η (by rwa [uIcc_of_le zero_le_one] at hη),
        intervalIntegral.integral_congr fun ξ hξ ↦ h2 ξ (by rwa [uIcc_of_le zero_le_one] at hξ)]
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_integral_swap hF_int
    have hinner : ∫ ξ in (0 : ℝ)..1, (∫ η in (0 : ℝ)..1, L.toFun x η * m η ξ) * L.toFun ξ t =
        (∫ ξ in (0 : ℝ)..1, m x ξ * L.toFun ξ t) -
          ∫ ξ in (0 : ℝ)..1, L.toFun x ξ * L.toFun ξ t := by
      have hi1 : IntervalIntegrable (fun ξ ↦ m x ξ * L.toFun ξ t) volume 0 1 :=
        ((hm_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hξ ↦ ⟨hx, hξ⟩).mul
          (L.continuousOn_sq.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hξ ↦ ⟨hξ, ht⟩)).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable (fun ξ ↦ L.toFun x ξ * L.toFun ξ t) volume 0 1 :=
        ((L.continuousOn_slice_right hx).mul
          (L.continuousOn_sq.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hξ ↦ ⟨hξ, ht⟩)).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hξ
      have hl := resolventKernelFun_left_eq L hne hx hξ
      dsimp only [m] at hl ⊢; linear_combination -L.toFun ξ t * hl
    have hiA : IntervalIntegrable (fun η ↦ L.toFun x η * m η t) volume 0 1 :=
      ((L.continuousOn_slice_right hx).mul
        (hm_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hη ↦ ⟨hη, ht⟩)).intervalIntegrable_of_Icc zero_le_one
    have hiB : IntervalIntegrable (fun η ↦ L.toFun x η * L.toFun η t) volume 0 1 :=
      ((L.continuousOn_slice_right hx).mul
        (L.continuousOn_sq.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hη ↦ ⟨hη, ht⟩)).intervalIntegrable_of_Icc zero_le_one
    have hiC : IntervalIntegrable (fun η ↦ L.toFun x η * g η) volume 0 1 :=
      ((L.continuousOn_slice_right hx).mul hg_cont).intervalIntegrable_of_Icc zero_le_one
    have hsplit : (∫ η in (0 : ℝ)..1, L.toFun x η * v η) =
        (∫ η in (0 : ℝ)..1, L.toFun x η * m η t) -
        ((∫ η in (0 : ℝ)..1, L.toFun x η * L.toFun η t) +
          ∫ η in (0 : ℝ)..1, L.toFun x η * g η) := by
      rw [← intervalIntegral.integral_add hiB hiC,
        ← intervalIntegral.integral_sub hiA (hiB.add hiC)]
      exact intervalIntegral.integral_congr fun η _ ↦ by dsimp only [v]; ring
    rw [hsplit, hfub, hinner]
    have hl := resolventKernelFun_left_eq L hne hx ht
    dsimp only [v, g, m] at hl ⊢; linarith
  have hv0 := hne v hv_cont hv_fix s hs
  dsimp only [v, g, m] at hv0; linarith

/-! ### 2. Atkinson–Potra Lemma 5.1: Smoothness Bootstrap for the Resolvent Kernel -/

/-- Inductive order-`k` resolvent kernel builder for Atkinson–Potra Lemma 5.1. -/
def resolventGreenKernelAux {d : ℕ} (L : GreenKernel2D d)
    (hne : NotEigenvalueOne L.toFun) :
    ∀ k : ℕ, k ≤ d → { M : GreenKernel2D k // M.toFun = resolventKernelFun L hne }
  | 0, _ => by
    let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ x : ℝ, clamp x ∈ unitIcc := fun x ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hclamp_eq : ∀ {x : ℝ}, x ∈ unitIcc → clamp x = x := fun {x} hx ↦ by
      dsimp only [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
    let extM : ℝ → ℝ → ℝ := fun s t ↦ resolventKernelFun L hne (clamp s) (clamp t)
    have hext_cont : Continuous (fun p : ℝ × ℝ ↦ extM p.1 p.2) :=
      (continuousOn_resolventKernelFun L hne).comp_continuous
        ((hclamp_cont.comp continuous_fst).prodMk (hclamp_cont.comp continuous_snd))
        fun p ↦ ⟨hclamp_mem p.1, hclamp_mem p.2⟩
    exact ⟨{
      toFun := resolventKernelFun L hne
      lower := extM
      upper := extM
      continuousOn_sq := continuousOn_resolventKernelFun L hne
      contDiff_lower := contDiff_zero.mpr hext_cont
      contDiff_upper := contDiff_zero.mpr hext_cont
      eq_lower := fun _ _ ht hts hs ↦ by
        dsimp only [extM]; rw [hclamp_eq ⟨ht.trans hts, hs⟩, hclamp_eq ⟨ht, hts.trans hs⟩]
      eq_upper := fun _ _ hs hst ht ↦ by
        dsimp only [extM]; rw [hclamp_eq ⟨hs, hst.trans ht⟩, hclamp_eq ⟨hs.trans hst, ht⟩]
    }, rfl⟩
  | k + 1, hkd => by
    obtain ⟨Mk, hMk_eq⟩ := resolventGreenKernelAux L hne k (Nat.le_of_succ_le hkd)
    let Lk1 : GreenKernel2D (k + 1) := L.ofLe hkd
    let Lk : GreenKernel2D k := L.ofLe (Nat.le_of_succ_le hkd)
    let MkL := Mk.comp Lk
    let LMk := Lk.comp Mk
    let B₁ : ℝ → ℝ → ℝ := branchCompLower Lk1.lower Lk1.upper MkL.lower MkL.upper
    let B₂ : ℝ → ℝ → ℝ := branchCompUpper Lk1.lower Lk1.upper MkL.lower MkL.upper
    have hB₁_eq : ∀ s t : ℝ, B₁ s t =
        branchCompLower LMk.lower LMk.upper Lk1.lower Lk1.upper s t := fun s t ↦
      (branchCompLower_assoc Lk1.contDiff_lower.continuous Lk1.contDiff_upper.continuous
        Mk.contDiff_lower.continuous Mk.contDiff_upper.continuous
        Lk1.contDiff_lower.continuous Lk1.contDiff_upper.continuous s t).symm
    have hB₂_eq : ∀ s t : ℝ, B₂ s t =
        branchCompUpper LMk.lower LMk.upper Lk1.lower Lk1.upper s t := fun s t ↦
      (branchCompUpper_assoc Lk1.contDiff_lower.continuous Lk1.contDiff_upper.continuous
        Mk.contDiff_lower.continuous Mk.contDiff_upper.continuous
        Lk1.contDiff_lower.continuous Lk1.contDiff_upper.continuous s t).symm
    have hcd_ds : ∀ {F : ℝ → ℝ → ℝ},
        ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ F p.1 p.2) →
        ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun z ↦ F z p.2) p.1) := by
      intro F hF
      have h1 : ContDiff ℝ ((k : ℕ∞) + 1) (fun p : ℝ × ℝ ↦ F p.1 p.2) := hF.of_le (by norm_cast)
      have hfd : ContDiff ℝ (k : WithTop ℕ∞)
          (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ F q.1 q.2) p (1, 0)) :=
        ((contDiff_succ_iff_fderiv.mp h1).2.2).clm_apply contDiff_const
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun z ↦ F z p.2) p.1) =
          fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ F q.1 q.2) p (1, 0) := funext fun p ↦ by
        have hpair : HasDerivAt (fun z : ℝ ↦ (z, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact ((hF.of_le (by norm_cast; omega) |>.differentiable one_ne_zero
          p).hasFDerivAt.comp_hasDerivAt p.1 hpair).deriv
      rw [heq]; exact hfd
    have hcd_dt : ∀ {F : ℝ → ℝ → ℝ},
        ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ F p.1 p.2) →
        ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun z ↦ F p.1 z) p.2) := by
      intro F hF
      have h1 : ContDiff ℝ ((k : ℕ∞) + 1) (fun p : ℝ × ℝ ↦ F p.1 p.2) := hF.of_le (by norm_cast)
      have hfd : ContDiff ℝ (k : WithTop ℕ∞)
          (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ F q.1 q.2) p (0, 1)) :=
        ((contDiff_succ_iff_fderiv.mp h1).2.2).clm_apply contDiff_const
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun z ↦ F p.1 z) p.2) =
          fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ F q.1 q.2) p (0, 1) := funext fun p ↦ by
        have hpair : HasDerivAt (fun z : ℝ ↦ (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact ((hF.of_le (by norm_cast; omega) |>.differentiable one_ne_zero
          p).hasFDerivAt.comp_hasDerivAt p.2 hpair).deriv
      rw [heq]; exact hfd
    have hL1_1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Lk1.lower p.1 p.2) :=
      Lk1.contDiff_lower.of_le (by norm_cast; omega)
    have hL2_1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Lk1.upper p.1 p.2) :=
      Lk1.contDiff_upper.of_le (by norm_cast; omega)
    have hL1_k : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Lk1.lower p.1 p.2) :=
      Lk1.contDiff_lower.of_le (by norm_cast; omega)
    have hL2_k : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Lk1.upper p.1 p.2) :=
      Lk1.contDiff_upper.of_le (by norm_cast; omega)
    have hsw_k : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (p.2, p.1)) :=
      contDiff_snd.prodMk contDiff_fst
    have hsw_1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.2, p.1)) :=
      contDiff_snd.prodMk contDiff_fst
    have hsw_c : Continuous (fun p : ℝ × ℝ ↦ (p.2, p.1)) :=
      continuous_snd.prodMk continuous_fst
    have hdt_up : ContDiff ℝ (k : WithTop ℕ∞)
        (fun p : ℝ × ℝ ↦ deriv (fun z ↦ Lk1.upper p.2 z) p.1) :=
      (hcd_dt Lk1.contDiff_upper).comp hsw_k
    have hdt_lo : ContDiff ℝ (k : WithTop ℕ∞)
        (fun p : ℝ × ℝ ↦ deriv (fun z ↦ Lk1.lower p.2 z) p.1) :=
      (hcd_dt Lk1.contDiff_lower).comp hsw_k
    have hLMk_up : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ LMk.upper p.2 p.1) :=
      LMk.contDiff_upper.comp hsw_k
    have hLMk_lo : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ LMk.lower p.2 p.1) :=
      LMk.contDiff_lower.comp hsw_k
    have hL2_1t : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Lk1.upper p.2 p.1) := hL2_1.comp hsw_1
    have hL1_1t : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Lk1.lower p.2 p.1) := hL1_1.comp hsw_1
    have hLMk_upc : Continuous (fun p : ℝ × ℝ ↦ LMk.upper p.2 p.1) :=
      LMk.contDiff_upper.continuous.comp hsw_c
    have hLMk_loc : Continuous (fun p : ℝ × ℝ ↦ LMk.lower p.2 p.1) :=
      LMk.contDiff_lower.continuous.comp hsw_c
    have hB₁_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ B₁ p.1 p.2) := by
      let B₁s : ℝ × ℝ → ℝ := fun p ↦
        branchCompLower (fun x η ↦ deriv (fun z ↦ Lk1.lower z η) x)
          (fun x η ↦ deriv (fun z ↦ Lk1.upper z η) x) MkL.lower MkL.upper p.1 p.2 +
          (Lk1.lower p.1 p.1 - Lk1.upper p.1 p.1) * MkL.lower p.1 p.2
      let B₁t : ℝ × ℝ → ℝ := fun p ↦
        branchCompUpper (fun x η ↦ deriv (fun z ↦ Lk1.upper η z) x)
          (fun x η ↦ deriv (fun z ↦ Lk1.lower η z) x)
          (fun a b ↦ LMk.upper b a) (fun a b ↦ LMk.lower b a) p.2 p.1 +
          (Lk1.upper p.2 p.2 - Lk1.lower p.2 p.2) * LMk.lower p.1 p.2
      have hB₁s_cd : ContDiff ℝ (k : WithTop ℕ∞) B₁s :=
        (contDiff_branchCompLower (hcd_ds Lk1.contDiff_lower) (hcd_ds Lk1.contDiff_upper)
          MkL.contDiff_lower MkL.contDiff_upper).add
          (((hL1_k.comp (contDiff_fst.prodMk contDiff_fst)).sub
            (hL2_k.comp (contDiff_fst.prodMk contDiff_fst))).mul MkL.contDiff_lower)
      have hB₁t_cd : ContDiff ℝ (k : WithTop ℕ∞) B₁t := by
        have h1 := (contDiff_branchCompUpper
          (X₁ := fun x η ↦ deriv (fun z ↦ Lk1.upper η z) x)
          (X₂ := fun x η ↦ deriv (fun z ↦ Lk1.lower η z) x)
          (Y₁ := fun a b ↦ LMk.upper b a) (Y₂ := fun a b ↦ LMk.lower b a)
          hdt_up hdt_lo hLMk_up hLMk_lo).comp hsw_k
        have h2 := ((hL2_k.comp (contDiff_snd.prodMk contDiff_snd)).sub
          (hL1_k.comp (contDiff_snd.prodMk contDiff_snd))).mul LMk.contDiff_lower
        exact h1.add h2
      refine contDiff_succ_of_partials hB₁s_cd hB₁t_cd (fun s t ↦ ?_) (fun s t ↦ ?_)
      · exact hasDerivAt_s_branchCompLower hL1_1 hL2_1 MkL.contDiff_lower.continuous
          MkL.contDiff_upper.continuous s t
      · have heq : (fun y ↦ B₁ s y) = fun y ↦
            branchCompUpper (fun a b ↦ Lk1.upper b a) (fun a b ↦ Lk1.lower b a)
              (fun a b ↦ LMk.upper b a) (fun a b ↦ LMk.lower b a) y s := funext fun y ↦ by
          rw [hB₁_eq s y, branchCompLower_eq_upper_transpose]
        rw [heq]
        exact hasDerivAt_s_branchCompUpper
          (X₁ := fun a b ↦ Lk1.upper b a) (X₂ := fun a b ↦ Lk1.lower b a)
          (Y₁ := fun a b ↦ LMk.upper b a) (Y₂ := fun a b ↦ LMk.lower b a)
          hL2_1t hL1_1t hLMk_upc hLMk_loc t s
    have hB₂_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ B₂ p.1 p.2) := by
      let B₂s : ℝ × ℝ → ℝ := fun p ↦
        branchCompUpper (fun x η ↦ deriv (fun z ↦ Lk1.lower z η) x)
          (fun x η ↦ deriv (fun z ↦ Lk1.upper z η) x) MkL.lower MkL.upper p.1 p.2 +
          (Lk1.lower p.1 p.1 - Lk1.upper p.1 p.1) * MkL.upper p.1 p.2
      let B₂t : ℝ × ℝ → ℝ := fun p ↦
        branchCompLower (fun x η ↦ deriv (fun z ↦ Lk1.upper η z) x)
          (fun x η ↦ deriv (fun z ↦ Lk1.lower η z) x)
          (fun a b ↦ LMk.upper b a) (fun a b ↦ LMk.lower b a) p.2 p.1 +
          (Lk1.upper p.2 p.2 - Lk1.lower p.2 p.2) * LMk.upper p.1 p.2
      have hB₂s_cd : ContDiff ℝ (k : WithTop ℕ∞) B₂s :=
        (contDiff_branchCompUpper (hcd_ds Lk1.contDiff_lower) (hcd_ds Lk1.contDiff_upper)
          MkL.contDiff_lower MkL.contDiff_upper).add
          (((hL1_k.comp (contDiff_fst.prodMk contDiff_fst)).sub
            (hL2_k.comp (contDiff_fst.prodMk contDiff_fst))).mul MkL.contDiff_upper)
      have hB₂t_cd : ContDiff ℝ (k : WithTop ℕ∞) B₂t := by
        have h1 := (contDiff_branchCompLower
          (X₁ := fun x η ↦ deriv (fun z ↦ Lk1.upper η z) x)
          (X₂ := fun x η ↦ deriv (fun z ↦ Lk1.lower η z) x)
          (Y₁ := fun a b ↦ LMk.upper b a) (Y₂ := fun a b ↦ LMk.lower b a)
          hdt_up hdt_lo hLMk_up hLMk_lo).comp hsw_k
        have h2 := ((hL2_k.comp (contDiff_snd.prodMk contDiff_snd)).sub
          (hL1_k.comp (contDiff_snd.prodMk contDiff_snd))).mul LMk.contDiff_upper
        exact h1.add h2
      refine contDiff_succ_of_partials hB₂s_cd hB₂t_cd (fun s t ↦ ?_) (fun s t ↦ ?_)
      · exact hasDerivAt_s_branchCompUpper hL1_1 hL2_1 MkL.contDiff_lower.continuous
          MkL.contDiff_upper.continuous s t
      · have heq : (fun y ↦ B₂ s y) = fun y ↦
            branchCompLower (fun a b ↦ Lk1.upper b a) (fun a b ↦ Lk1.lower b a)
              (fun a b ↦ LMk.upper b a) (fun a b ↦ LMk.lower b a) y s := funext fun y ↦ by
          rw [hB₂_eq s y, branchCompUpper_eq_lower_transpose]
        rw [heq]
        exact hasDerivAt_s_branchCompLower
          (X₁ := fun a b ↦ Lk1.upper b a) (X₂ := fun a b ↦ Lk1.lower b a)
          (Y₁ := fun a b ↦ LMk.upper b a) (Y₂ := fun a b ↦ LMk.lower b a)
          hL2_1t hL1_1t hLMk_upc hLMk_loc t s
    let LL := Lk1.comp Lk1
    let m1 : ℝ → ℝ → ℝ := fun s t ↦ Lk1.lower s t + LL.lower s t + B₁ s t
    let m2 : ℝ → ℝ → ℝ := fun s t ↦ Lk1.upper s t + LL.upper s t + B₂ s t
    have hiter_eq : ∀ s ∈ unitIcc, ∀ t ∈ unitIcc,
        resolventKernelFun L hne s t =
        Lk1.toFun s t + (Lk1.comp Lk1).toFun s t + (Lk.comp MkL).toFun s t := by
      intro s hs t ht
      have hL_eq := resolventKernelFun_left_eq L hne hs ht
      have hR_eq : ∀ η ∈ unitIcc, resolventKernelFun L hne η t =
          L.toFun η t + MkL.toFun η t := fun η hη ↦ by
        have hr := resolventKernelFun_right_eq L hne hη ht
        have hMkL : MkL.toFun η t =
            ∫ ξ in (0 : ℝ)..1, resolventKernelFun L hne η ξ * L.toFun ξ t := by
          dsimp only [MkL, Lk]; rw [GreenKernel2D.comp_toFun, GreenKernel2D.ofLe_toFun, hMk_eq]
        linarith
      have hsplit : ∫ η in (0 : ℝ)..1, L.toFun s η * resolventKernelFun L hne η t =
          (∫ η in (0 : ℝ)..1, L.toFun s η * L.toFun η t) +
          ∫ η in (0 : ℝ)..1, L.toFun s η * MkL.toFun η t := by
        have hi1 : IntervalIntegrable (fun η ↦ L.toFun s η * L.toFun η t) volume 0 1 :=
          ((L.continuousOn_slice_right hs).mul
            (L.continuousOn_sq.comp (continuousOn_id.prodMk continuousOn_const)
              fun _ hη ↦ ⟨hη, ht⟩)).intervalIntegrable_of_Icc zero_le_one
        have hi2 : IntervalIntegrable (fun η ↦ L.toFun s η * MkL.toFun η t) volume 0 1 :=
          ((L.continuousOn_slice_right hs).mul
            (MkL.continuousOn_sq.comp (continuousOn_id.prodMk continuousOn_const)
              fun _ hη ↦ ⟨hη, ht⟩)).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun η hη ↦ ?_
        rw [uIcc_of_le zero_le_one] at hη
        rw [hR_eq η hη, mul_add]
      have hEq1 : (Lk1.comp Lk1).toFun s t = ∫ η in (0 : ℝ)..1, L.toFun s η * L.toFun η t := rfl
      have hEq2 : (Lk.comp MkL).toFun s t = ∫ η in (0 : ℝ)..1, L.toFun s η * MkL.toFun η t := rfl
      have hEq0 : Lk1.toFun s t = L.toFun s t := rfl
      rw [hEq0, hEq1, hEq2]; linarith
    exact ⟨{
      toFun := resolventKernelFun L hne
      lower := m1
      upper := m2
      continuousOn_sq := continuousOn_resolventKernelFun L hne
      contDiff_lower := (Lk1.contDiff_lower.add LL.contDiff_lower).add hB₁_cd
      contDiff_upper := (Lk1.contDiff_upper.add LL.contDiff_upper).add hB₂_cd
      eq_lower := fun s t ht hts hs ↦ by
        rw [hiter_eq s ⟨ht.trans hts, hs⟩ t ⟨ht, hts.trans hs⟩]
        dsimp only [m1, LL, B₁]
        rw [Lk1.eq_lower ht hts hs, (Lk1.comp Lk1).eq_lower ht hts hs,
          (Lk.comp MkL).eq_lower ht hts hs]
        rfl
      eq_upper := fun s t hs hst ht ↦ by
        rw [hiter_eq s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩]
        dsimp only [m2, LL, B₂]
        rw [Lk1.eq_upper hs hst ht, (Lk1.comp Lk1).eq_upper hs hst ht,
          (Lk.comp MkL).eq_upper hs hst ht]
        rfl
    }, rfl⟩

/-- **Atkinson–Potra Lemma 5.1 (proved directly under standard Lean axioms)**:
if `L : GreenKernel2D d` and `1` is not an eigenvalue of `kernelCLM L`, then the resolvent kernel
`m(s, t) = resolventKernelFun L hne s t` is a `GreenKernel2D d` (its lower and upper branches are
globally `C^d` on `ℝ × ℝ`). -/
def resolventGreenKernel {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun) :
    GreenKernel2D d :=
  (resolventGreenKernelAux L hne d le_rfl).1

lemma resolventGreenKernel_toFun {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun) :
    (resolventGreenKernel L hne).toFun = resolventKernelFun L hne :=
  (resolventGreenKernelAux L hne d le_rfl).2

/-! ### 3. Resolvent Operator on Bounded Measurable Functions and Induced Kernels -/

/-- Integral operator $(\mathcal{M} v)(s) = \int_0^1 m(s, t) v(t)\,dt$ for a kernel `m`. -/
def mOp (m : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, m s t * v t

/-- Resolvent operator $((I - \mathcal{K}'(\phi))^{-1} v)(s) = v(s) + (\mathcal{M} v)(s)$. -/
def resolventOp (m : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  v s + mOp m v s

lemma mOp_def (m : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (s : ℝ) :
    mOp m v s = ∫ t in (0 : ℝ)..1, m s t * v t := rfl

lemma resolventOp_def (m : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (s : ℝ) :
    resolventOp m v s = v s + mOp m v s := rfl

/-- Uniform bound `|mOp M.toFun v s| ≤ M.supBound * B` for bounded measurable `v`. -/
lemma abs_mOp_le {d : ℕ} (M : GreenKernel2D d) {v : ℝ → ℝ} {B : ℝ}
    (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ B) {s : ℝ} (hs : s ∈ unitIcc) :
    |mOp M.toFun v s| ≤ M.supBound * B := by
  rw [mOp_def]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ M.toFun s t * v t) (a := 0) (b := 1) (C := M.supBound * B) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (M.abs_toFun_le_supBound hs (Ioc_subset_Icc_self ht))
        (hv_bdd t (Ioc_subset_Icc_self ht)) (abs_nonneg _) M.supBound_nonneg
  simpa [Real.norm_eq_abs] using hbd

/-- Uniform bound `|resolventOp M.toFun v s| ≤ (1 + M.supBound) * B` for bounded measurable `v`. -/
lemma abs_resolventOp_le {d : ℕ} (M : GreenKernel2D d) {v : ℝ → ℝ} {B : ℝ}
    (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ B) {s : ℝ} (hs : s ∈ unitIcc) :
    |resolventOp M.toFun v s| ≤ (1 + M.supBound) * B := by
  rw [resolventOp_def]
  calc |v s + mOp M.toFun v s| ≤ |v s| + |mOp M.toFun v s| := abs_add_le _ _
    _ ≤ B + M.supBound * B := add_le_add (hv_bdd s hs) (abs_mOp_le M hv_bdd hs)
    _ = (1 + M.supBound) * B := by ring

/-- Helper: Fubini swap `∫ ξ in 0..1, K₁(s, ξ) * (∫ t in 0..1, K₂(ξ, t) * v t) =
∫ t in 0..1, (∫ ξ in 0..1, K₁(s, ξ) * K₂(ξ, t)) * v t` for Green's kernels and bounded
measurable `v`. -/
lemma integral_greenKernel_mul_integral_swap {d₁ d₂ : ℕ} (K₁ : GreenKernel2D d₁)
    (K₂ : GreenKernel2D d₂) {v : ℝ → ℝ} {B : ℝ} (hv_meas : Measurable v)
    (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ B) {s : ℝ} (hs : s ∈ unitIcc) :
    (∫ ξ in (0 : ℝ)..1, K₁.toFun s ξ * ∫ t in (0 : ℝ)..1, K₂.toFun ξ t * v t) =
    ∫ t in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..1, K₁.toFun s ξ * K₂.toFun ξ t) * v t := by
  have hF_int : Integrable (Function.uncurry fun ξ t ↦ K₁.toFun s ξ * K₂.toFun ξ t * v t)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hfin : ((volume : Measure ℝ).prod (volume : Measure ℝ))
        (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun ξ t ↦ K₁.toFun s ξ * K₂.toFun ξ t * v t)
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) := by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦ K₁.toFun s p.1 * K₂.toFun p.1 p.2)
          (unitIcc ×ˢ unitIcc) :=
        ((K₁.continuousOn_slice_right hs).comp continuousOn_fst
          (fun (p : ℝ × ℝ) (hp : p ∈ unitIcc ×ˢ unitIcc) ↦ hp.1)).mul K₂.continuousOn_sq
      exact ((hc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).mul
          (hv_meas.comp measurable_snd).aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const (C := K₁.supBound * K₂.supBound * B) hfin)
      hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_eq_abs]; dsimp only [Function.uncurry]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (K₁.abs_toFun_le_supBound hs (Ioc_subset_Icc_self hp.1))
      (K₂.abs_toFun_le_supBound (Ioc_subset_Icc_self hp.1) (Ioc_subset_Icc_self hp.2))
      (abs_nonneg _) K₁.supBound_nonneg) (hv_bdd p.2 (Ioc_subset_Icc_self hp.2)) (abs_nonneg _)
      (mul_nonneg K₁.supBound_nonneg K₂.supBound_nonneg)
  have h1 : ∀ ξ ∈ unitIcc, K₁.toFun s ξ * (∫ t in (0 : ℝ)..1, K₂.toFun ξ t * v t) =
      ∫ t in (0 : ℝ)..1, K₁.toFun s ξ * K₂.toFun ξ t * v t := fun ξ _ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have h2 : ∀ t ∈ unitIcc, (∫ ξ in (0 : ℝ)..1, K₁.toFun s ξ * K₂.toFun ξ t) * v t =
      ∫ ξ in (0 : ℝ)..1, K₁.toFun s ξ * K₂.toFun ξ t * v t := fun t _ ↦ by
    rw [← intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_congr fun ξ hξ ↦ h1 ξ (by rwa [uIcc_of_le zero_le_one] at hξ),
    intervalIntegral.integral_congr fun t ht ↦ h2 t (by rwa [uIcc_of_le zero_le_one] at ht)]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.integral_integral_swap hF_int

/-- Left inverse identity on bounded measurable functions:
`(I - T_L)(resolventOp m v) = v` on `[0, 1]`. -/
lemma oneSub_resolventOp_eq {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun)
    {v : ℝ → ℝ} {B : ℝ} (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ B)
    {s : ℝ} (hs : s ∈ unitIcc) :
    resolventOp (resolventGreenKernel L hne).toFun v s -
      ∫ ξ in (0 : ℝ)..1, L.toFun s ξ * resolventOp (resolventGreenKernel L hne).toFun v ξ =
      v s := by
  set M := resolventGreenKernel L hne
  have hm_eq : M.toFun = resolventKernelFun L hne := resolventGreenKernel_toFun L hne
  have hfub := integral_greenKernel_mul_integral_swap L M hv_meas hv_bdd hs
  have hLv_int : IntervalIntegrable (fun ξ ↦ L.toFun s ξ * v ξ) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (L.continuousOn_slice_right hs) hv_meas hv_bdd
  have hLMv_int : IntervalIntegrable (fun ξ ↦ L.toFun s ξ * mOp M.toFun v ξ) volume 0 1 :=
    ((L.continuousOn_slice_right hs).mul
      (M.continuousOn_integral_mul hv_meas hv_bdd)).intervalIntegrable_of_Icc zero_le_one
  have hsplit : (∫ ξ in (0 : ℝ)..1, L.toFun s ξ * resolventOp M.toFun v ξ) =
      (∫ ξ in (0 : ℝ)..1, L.toFun s ξ * v ξ) +
        ∫ ξ in (0 : ℝ)..1, L.toFun s ξ * mOp M.toFun v ξ := by
    rw [← intervalIntegral.integral_add hLv_int hLMv_int]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by rw [resolventOp_def, mul_add]
  have hMv_int : IntervalIntegrable (fun t ↦ M.toFun s t * v t) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (M.continuousOn_slice_right hs) hv_meas hv_bdd
  have hinner : ∫ t in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..1, L.toFun s ξ * M.toFun ξ t) * v t =
      mOp M.toFun v s - ∫ t in (0 : ℝ)..1, L.toFun s t * v t := by
    rw [mOp_def, ← intervalIntegral.integral_sub hMv_int hLv_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hl := resolventKernelFun_left_eq L hne hs ht
    rw [← hm_eq] at hl; linear_combination -v t * hl
  rw [resolventOp_def, hsplit, mOp_def]
  change (v s + ∫ t in (0 : ℝ)..1, M.toFun s t * v t) -
    ((∫ ξ in (0 : ℝ)..1, L.toFun s ξ * v ξ) +
      ∫ ξ in (0 : ℝ)..1, L.toFun s ξ * ∫ t in (0 : ℝ)..1, M.toFun ξ t * v t) = v s
  rw [hfub, hinner, mOp_def]; ring

/-- Right inverse identity on bounded measurable functions:
`resolventOp m (v - T_L v) = v` on `[0, 1]`. -/
lemma resolventOp_oneSub_eq {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun)
    {v : ℝ → ℝ} {B : ℝ} (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ B)
    {s : ℝ} (hs : s ∈ unitIcc) :
    resolventOp (resolventGreenKernel L hne).toFun
      (fun x ↦ v x - ∫ t in (0 : ℝ)..1, L.toFun x t * v t) s = v s := by
  set M := resolventGreenKernel L hne
  have hm_eq : M.toFun = resolventKernelFun L hne := resolventGreenKernel_toFun L hne
  have hfub := integral_greenKernel_mul_integral_swap M L hv_meas hv_bdd hs
  have hMv_int : IntervalIntegrable (fun t ↦ M.toFun s t * v t) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (M.continuousOn_slice_right hs) hv_meas hv_bdd
  have hMLv_int : IntervalIntegrable
      (fun ξ ↦ M.toFun s ξ * ∫ t in (0 : ℝ)..1, L.toFun ξ t * v t) volume 0 1 :=
    ((M.continuousOn_slice_right hs).mul
      (L.continuousOn_integral_mul hv_meas hv_bdd)).intervalIntegrable_of_Icc zero_le_one
  have hLv_int : IntervalIntegrable (fun t ↦ L.toFun s t * v t) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (L.continuousOn_slice_right hs) hv_meas hv_bdd
  have hsub : mOp M.toFun (fun x ↦ v x - ∫ t in (0 : ℝ)..1, L.toFun x t * v t) s =
      (∫ t in (0 : ℝ)..1, M.toFun s t * v t) -
      ∫ ξ in (0 : ℝ)..1, M.toFun s ξ * ∫ t in (0 : ℝ)..1, L.toFun ξ t * v t := by
    rw [mOp_def, ← intervalIntegral.integral_sub hMv_int hMLv_int]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
  have hinner : ∫ t in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..1, M.toFun s ξ * L.toFun ξ t) * v t =
      (∫ t in (0 : ℝ)..1, M.toFun s t * v t) - ∫ t in (0 : ℝ)..1, L.toFun s t * v t := by
    rw [← intervalIntegral.integral_sub hMv_int hLv_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hr := resolventKernelFun_right_eq L hne hs ht
    rw [← hm_eq] at hr; linear_combination -v t * hr
  rw [resolventOp_def, hsub, hfub, hinner]; ring

/-- Resolvent applied to `T_L v` equals `mOp m v`:
`resolventOp m (fun x ↦ ∫ t in 0..1, L.toFun x t * v t) s = mOp m v s`. -/
lemma resolventOp_kernelOp_eq_mOp {d : ℕ} (L : GreenKernel2D d) (hne : NotEigenvalueOne L.toFun)
    {v : ℝ → ℝ} {B : ℝ} (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ B)
    {s : ℝ} (hs : s ∈ unitIcc) :
    resolventOp (resolventGreenKernel L hne).toFun
      (fun x ↦ ∫ t in (0 : ℝ)..1, L.toFun x t * v t) s =
    mOp (resolventGreenKernel L hne).toFun v s := by
  set M := resolventGreenKernel L hne
  have h1 := resolventOp_oneSub_eq L hne hv_meas hv_bdd hs
  have hMv_int : IntervalIntegrable (fun t ↦ M.toFun s t * v t) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (M.continuousOn_slice_right hs) hv_meas hv_bdd
  have hMLv_int : IntervalIntegrable
      (fun ξ ↦ M.toFun s ξ * ∫ t in (0 : ℝ)..1, L.toFun ξ t * v t) volume 0 1 :=
    ((M.continuousOn_slice_right hs).mul
      (L.continuousOn_integral_mul hv_meas hv_bdd)).intervalIntegrable_of_Icc zero_le_one
  have hlin : resolventOp M.toFun (fun x ↦ v x - ∫ t in (0 : ℝ)..1, L.toFun x t * v t) s =
      resolventOp M.toFun v s -
      resolventOp M.toFun (fun x ↦ ∫ t in (0 : ℝ)..1, L.toFun x t * v t) s := by
    simp only [resolventOp_def, mOp_def]
    have hsub : ∫ ξ in (0 : ℝ)..1, M.toFun s ξ * (v ξ - ∫ t in (0 : ℝ)..1, L.toFun ξ t * v t) =
        (∫ ξ in (0 : ℝ)..1, M.toFun s ξ * v ξ) -
        ∫ ξ in (0 : ℝ)..1, M.toFun s ξ * ∫ t in (0 : ℝ)..1, L.toFun ξ t * v t := by
      rw [← intervalIntegral.integral_sub hMv_int hMLv_int]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
    rw [hsub]; ring
  rw [hlin, resolventOp_def] at h1; linarith

/-- Induced Green's kernel `Q + M ⋆ Q` representing `(I - K'(φ))⁻¹ Q = (I + M) Q` (for
$\mathcal{M}_2$ and $\mathcal{M}_3$ in Section 2.3). -/
def composedGreenKernel {d : ℕ} (M Q : GreenKernel2D d) : GreenKernel2D d :=
  Q.add (M.comp Q)

/-- Representation of `(I - K'(φ))⁻¹ (∫ Q(s, t) v(t) dt)` via `composedGreenKernel M Q` for any
bounded measurable `v`. -/
lemma resolventOp_integral_kernel_eq {d : ℕ} (M Q : GreenKernel2D d) {v : ℝ → ℝ} {B : ℝ}
    (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ B) {s : ℝ} (hs : s ∈ unitIcc) :
    resolventOp M.toFun (fun x ↦ ∫ t in (0 : ℝ)..1, Q.toFun x t * v t) s =
      ∫ t in (0 : ℝ)..1, (composedGreenKernel M Q).toFun s t * v t := by
  have hfub := integral_greenKernel_mul_integral_swap M Q hv_meas hv_bdd hs
  have hi1 : IntervalIntegrable (fun t ↦ Q.toFun s t * v t) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (Q.continuousOn_slice_right hs) hv_meas hv_bdd
  have hi2 : IntervalIntegrable (fun t ↦ (M.comp Q).toFun s t * v t) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ((M.comp Q).continuousOn_slice_right hs) hv_meas hv_bdd
  have hcomp_eq : (∫ t in (0 : ℝ)..1, (Q.toFun s t + (M.comp Q).toFun s t) * v t) =
      ∫ t in (0 : ℝ)..1, (composedGreenKernel M Q).toFun s t * v t := rfl
  rw [resolventOp_def, mOp_def, hfub]
  change (∫ t in (0 : ℝ)..1, Q.toFun s t * v t) +
      ∫ t in (0 : ℝ)..1, (M.comp Q).toFun s t * v t = _
  rw [← intervalIntegral.integral_add hi1 hi2, ← hcomp_eq]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- The cubic kernel $p_*(s, t) = \partial_u^3 \kappa(s, t, \phi(t))$ for a Urysohn Green's kernel
`K : GreenUrysohnKernel d` ($d \ge 1$) and `phi ∈ C^d` is automatically a `GreenKernel2D (d - 1)`,
with branches $\partial_u q_1(s, t, \phi(t))$ and $\partial_u q_2(s, t, \phi(t))$. -/
def GreenUrysohnKernel.pStar {d : ℕ} (hd : 1 ≤ d) (K : GreenUrysohnKernel d)
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ (d : WithTop ℕ∞) phi) : GreenKernel2D (d - 1) where
  toFun s t := K.du 3 s t (phi t)
  lower s t := deriv (fun u ↦ K.q₁ s t u) (phi t)
  upper s t := deriv (fun u ↦ K.q₂ s t u) (phi t)
  continuousOn_sq := by
    have h1 := K.continuousOn_du 3 (by omega)
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2)) :=
      continuous_fst.prodMk (continuous_snd.prodMk (hphi.continuous.comp continuous_snd))
    have h3 : ContinuousOn
        ((fun p : ℝ × ℝ × ℝ ↦ iteratedDeriv 3 (fun u ↦ K.κ p.1 p.2.1 u) p.2.2) ∘
          (fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2))) (unitIcc ×ˢ unitIcc) :=
      h1.comp h2.continuousOn fun _ hp ↦ ⟨hp.1, hp.2⟩
    exact h3.congr fun _ _ ↦ rfl
  contDiff_lower := by
    have h1 : ContDiff ℝ (((d - 1 : ℕ) : ℕ∞) + 1) (fun p : ℝ × ℝ × ℝ ↦ K.q₁ p.1 p.2.1 p.2.2) :=
      K.contDiff_q₁.of_le (by norm_cast; omega)
    have hfd : ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞)
        (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ K.q₁ q.1 q.2.1 q.2.2) p (0, 0, 1)) :=
      ((contDiff_succ_iff_fderiv.mp h1).2.2).clm_apply contDiff_const
    have hmap : ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2)) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk
        ((hphi.of_le (by norm_cast; omega)).comp contDiff_snd))
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun u ↦ K.q₁ p.1 p.2 u) (phi p.2)) =
        (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ K.q₁ q.1 q.2.1 q.2.2) p (0, 0, 1)) ∘
          fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2) := funext fun p ↦ by
      have hpair : HasDerivAt (fun u : ℝ ↦ (p.1, p.2, u)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) (phi p.2) :=
        (hasDerivAt_const (phi p.2) p.1).prodMk
          ((hasDerivAt_const (phi p.2) p.2).prodMk (hasDerivAt_id (phi p.2)))
      exact ((K.contDiff_q₁.of_le (by norm_cast) |>.differentiable one_ne_zero
        (p.1, p.2, phi p.2)).hasFDerivAt.comp_hasDerivAt (phi p.2) hpair).deriv
    rw [heq]; exact hfd.comp hmap
  contDiff_upper := by
    have h1 : ContDiff ℝ (((d - 1 : ℕ) : ℕ∞) + 1) (fun p : ℝ × ℝ × ℝ ↦ K.q₂ p.1 p.2.1 p.2.2) :=
      K.contDiff_q₂.of_le (by norm_cast; omega)
    have hfd : ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞)
        (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ K.q₂ q.1 q.2.1 q.2.2) p (0, 0, 1)) :=
      ((contDiff_succ_iff_fderiv.mp h1).2.2).clm_apply contDiff_const
    have hmap : ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2)) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk
        ((hphi.of_le (by norm_cast; omega)).comp contDiff_snd))
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun u ↦ K.q₂ p.1 p.2 u) (phi p.2)) =
        (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ K.q₂ q.1 q.2.1 q.2.2) p (0, 0, 1)) ∘
          fun p : ℝ × ℝ ↦ (p.1, p.2, phi p.2) := funext fun p ↦ by
      have hpair : HasDerivAt (fun u : ℝ ↦ (p.1, p.2, u)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) (phi p.2) :=
        (hasDerivAt_const (phi p.2) p.1).prodMk
          ((hasDerivAt_const (phi p.2) p.2).prodMk (hasDerivAt_id (phi p.2)))
      exact ((K.contDiff_q₂.of_le (by norm_cast) |>.differentiable one_ne_zero
        (p.1, p.2, phi p.2)).hasFDerivAt.comp_hasDerivAt (phi p.2) hpair).deriv
    rw [heq]; exact hfd.comp hmap
  eq_lower s t ht hts hs := by
    rw [GreenUrysohnKernel.du_def, iteratedDeriv_succ]
    have heq : iteratedDeriv 2 (fun v ↦ K.κ s t v) = fun u ↦ K.q₁ s t u :=
      funext fun u ↦ K.q_eq_q₁ ht hts hs
    rw [heq]
  eq_upper s t hs hst ht := by
    rw [GreenUrysohnKernel.du_def, iteratedDeriv_succ]
    have heq : iteratedDeriv 2 (fun v ↦ K.κ s t v) = fun u ↦ K.q₂ s t u :=
      funext fun u ↦ K.q_eq_q₂ hs hst ht
    rw [heq]

end Papers.arxiv_2012_08879
