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

public import Papers.arxiv_2011_12045.WarpedManifoldVolume
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Finsler.Randers

/-!
# Abstract-Manifold Theorem 1.1 and Curved Non-Vacuity Witness on `M = I × M̄`

Lifts the main equivalence theorem between isotropic $S$-curvature and isotropic $E$-curvature
(Theorem 1.1) to an arbitrary abstract product manifold `M = ↥I × Mbar`, together
with a curved non-Riemannian Randers non-vacuity witness on `ℝ × S²`.
-/

public section

open Bundle Filter Manifold MeasureTheory Matrix Set TopologicalSpace FinslerGeometry
open intervalIntegral
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix.Norms.Operator
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12045

/-! ### 1. Global Equivalence Theorem 1.1 and Curved Manifold Witness on `ℝ × S²` -/

section ManifoldMainEquivalence

/-- **Theorem 1.1 on `M = I × M̄` (forward direction).**
If `F` is a smooth Finsler metric on `M = ↥I × Mbar` with isotropic $S$-curvature relative to a
positive `C^1` volume measure `μ` with scalar factor `c`, then `F` has isotropic $E$-curvature on
`M` with the exact same scalar factor `c`. -/
theorem isIsotropicManifoldProductSCurvature_implies_isIsotropicManifoldProductECurvature
    {m : ℕ} {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar]
    {μ : Measure (↥I × Mbar)}
    {F : Π p : ↥I × Mbar, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p → ℝ}
    (hF : IsManifoldProductFinsler m I F)
    {c : ↥I × Mbar → ℝ}
    (hisoS : IsIsotropicManifoldProductSCurvature m I μ F c) :
    IsIsotropicManifoldProductECurvature m I F c := by
  rw [isIsotropicManifoldProductECurvature_iff]
  rw [isIsotropicManifoldProductSCurvature_iff] at hisoS
  intro p₀
  rcases hisoS p₀ with ⟨σ, hσ_cd, hσ_pos, _, hσ_iso⟩
  have hFp₀ : IsSmoothFinslerMetricOn (prodChartFinsler m I F p₀) (prodChartDomain m I p₀.2) :=
    (isManifoldProductFinsler_iff_chart m I F).mp hF p₀
  exact hσ_iso.isIsotropicECurvatureOn (isOpen_prodChartDomain m I p₀.2) hFp₀ hσ_cd hσ_pos

private lemma linear_of_sub_mul_deriv_eq_zero {H Hs : ℝ → ℝ}
    (hHs : ∀ s : ℝ, HasDerivAt H (Hs s) s)
    (hode : ∀ s : ℝ, H s - s * Hs s = 0) (s : ℝ) :
    H s = Hs 0 * s := by
  by_cases hs : s = 0
  · subst hs; have h0 := hode 0; linarith
  · have hH0 : H 0 = 0 := by have := hode 0; linarith
    have hq_deriv : ∀ u : ℝ, u ≠ 0 →
        HasDerivAt (fun t ↦ H t / t) ((u * Hs u - H u) / u ^ 2) u := by
      intro u hu
      have h1 : HasDerivAt (fun t ↦ H t * t⁻¹) (Hs u * u⁻¹ + H u * (-1 / u ^ 2)) u :=
        (hHs u).mul ((hasDerivAt_id u).inv hu)
      have hfn : (fun t ↦ H t / t) = fun t ↦ H t * t⁻¹ := funext fun t ↦ div_eq_mul_inv _ _
      have hval : (u * Hs u - H u) / u ^ 2 = Hs u * u⁻¹ + H u * (-1 / u ^ 2) := by
        field_simp [hu]; ring
      rw [hfn, hval]
      exact h1
    have hq_zero : ∀ u ∈ ({(0 : ℝ)}ᶜ : Set ℝ), HasDerivAt (fun t ↦ H t / t) 0 u := by
      intro u hu
      have h0 := hq_deriv u hu
      have heq : (u * Hs u - H u) / u ^ 2 = 0 := by
        have h1 := hode u
        have h2 : u * Hs u - H u = 0 := by linarith
        rw [h2, zero_div]
      rwa [heq] at h0
    by_cases hspos : 0 < s
    · have hconst : ∀ u ∈ Ioi (0 : ℝ), H u / u = H s / s := fun u hu ↦
        isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
          (fun x hx ↦ (hq_zero x (ne_of_gt hx)).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ (hq_zero x (ne_of_gt hx)).deriv) hu hspos
      have htend : Tendsto (fun u ↦ H u / u) (𝓝[>] 0) (𝓝 (Hs 0)) := by
        refine (hHs 0).tendsto_slope_zero_right.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u _
        simp [hH0, smul_eq_mul, div_eq_inv_mul]
      have htend_c : Tendsto (fun u ↦ H u / u) (𝓝[>] 0) (𝓝 (H s / s)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (hconst u hu).symm)
      have heq_q := tendsto_nhds_unique htend_c htend
      rw [← heq_q]; field_simp [hs]
    · have hsneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hspos) hs
      have hconst : ∀ u ∈ Iio (0 : ℝ), H u / u = H s / s := fun u hu ↦
        isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
          (fun x hx ↦ (hq_zero x (ne_of_lt hx)).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ (hq_zero x (ne_of_lt hx)).deriv) hu hsneg
      have htend : Tendsto (fun u ↦ H u / u) (𝓝[<] 0) (𝓝 (Hs 0)) := by
        refine (hHs 0).tendsto_slope_zero_left.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u _
        simp [hH0, smul_eq_mul, div_eq_inv_mul]
      have htend_c : Tendsto (fun u ↦ H u / u) (𝓝[<] 0) (𝓝 (H s / s)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (hconst u hu).symm)
      have heq_q := tendsto_nhds_unique htend_c htend
      rw [← heq_q]; field_simp [hs]

/-- **Theorem 1.1 on `M = I × M̄` (converse direction in dimension `n = m + 1 ≥ 3`).**
If `F = ᾱ φ(r, s)` on `M = ↥I × Mbar` has isotropic $E$-curvature with scalar factor `c(r, x̄)`,
then there exists a single global positive `C^1` radial density factor `k : ℝ → ℝ` on `I` such
that `F` has isotropic $S$-curvature with respect to `warpedMeasure I Mbar k` with the exact same
scalar factor `c`. -/
theorem isIsotropicManifoldProductECurvature_implies_exists_warpedMeasure_isotropicSCurvature
    {m : ℕ} (hm : 2 ≤ m) {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ}
    {r₀ : ℝ} (hr₀ : r₀ ∈ (I : Set ℝ)) (hI_conv : Convex ℝ (I : Set ℝ))
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) ((I : Set ℝ) ×ˢ univ))
    (hphi_pos : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hws : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hΛ : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    (hg_cont : ContinuousOn (fun r ↦ -(Phiss r 0 + (m : ℝ) * Psis r 0 -
      ((Phis r 0 + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs r 0) / phi r 0) * phis r 0))
      (I : Set ℝ))
    {c : ↥I × Mbar → ℝ}
    (hisoE : IsIsotropicManifoldProductECurvature m I
      (manifoldWarpedFinslerOfPhi I Mbar phi) c) :
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
    ∃ k : ℝ → ℝ, ContDiffOn ℝ 1 k (I : Set ℝ) ∧ (∀ r ∈ (I : Set ℝ), 0 < k r) ∧
      IsIsotropicManifoldProductSCurvature m I (warpedMeasure (m := m) I Mbar k)
        (manifoldWarpedFinslerOfPhi I Mbar phi) c := by
  dsimp only
  let _inst : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
  let Wdom : Set (ℝ × ℝ) := (I : Set ℝ) ×ˢ univ
  have hWdom : IsOpen Wdom := I.isOpen.prod isOpen_univ
  have hpde : ∀ p : ↥I × Mbar, ∀ s : ℝ, ((p.1 : ℝ), s) ∈ Wdom →
      warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis (p.1 : ℝ) s -
          s * warpedSprayDivProfileS m Phiss Psis Psiss (p.1 : ℝ) s =
        (m + 2 : ℝ) * c p * (phi (p.1 : ℝ) s - s * phis (p.1 : ℝ) s) :=
    fun p s hsW ↦ warpedIsotropicECurvaturePDE_of_isIsotropicManifoldProductECurvature hm hWdom
      hw_cd hphi_pos hw_eq hphis hphiss hws hwss hwr hwrs hF (fun r hr s' ↦ ⟨hr, mem_univ s'⟩)
      hΛ hPhis hPsis hPhiss hPsiss hPhisss hPsisss hisoE hsW
  let Q : ℝ → ℝ → ℝ := warpedSprayDivProfile m Phis (warpedPsi w ws wss wr wrs) Psis
  let Qs : ℝ → ℝ → ℝ := warpedSprayDivProfileS m Phiss Psis Psiss
  let c0 : ℝ → ℝ := fun r ↦ Q r 0 / ((m + 2 : ℝ) * phi r 0)
  let g : ℝ → ℝ := fun r ↦ -(Phiss r 0 + (m : ℝ) * Psis r 0 -
    ((Phis r 0 + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs r 0) / phi r 0) * phis r 0)
  have hc_eq : ∀ p : ↥I × Mbar, c p = c0 (p.1 : ℝ) := fun p ↦ by
    have h0 := hpde p 0 ⟨p.1.2, mem_univ 0⟩
    simp only [zero_mul, sub_zero] at h0
    have hphi0_ne : phi (p.1 : ℝ) 0 ≠ 0 :=
      (hphi_pos ((p.1 : ℝ), 0) ⟨p.1.2, mem_univ 0⟩).ne'
    have hm2_ne : (m + 2 : ℝ) ≠ 0 := by positivity
    dsimp only [c0, Q]
    field_simp [hphi0_ne, hm2_ne]
    linarith
  have hode_p : ∀ p : ↥I × Mbar, ∀ s : ℝ,
      Phis (p.1 : ℝ) s + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs (p.1 : ℝ) s -
          s * Psis (p.1 : ℝ) s + g (p.1 : ℝ) * s =
        (m + 2 : ℝ) * c p * phi (p.1 : ℝ) s := by
    intro p s
    have hpI : (p.1 : ℝ) ∈ (I : Set ℝ) := p.1.2
    let H : ℝ → ℝ := fun s' ↦ Q (p.1 : ℝ) s' - (m + 2 : ℝ) * c p * phi (p.1 : ℝ) s'
    let Hs : ℝ → ℝ := fun s' ↦ Qs (p.1 : ℝ) s' - (m + 2 : ℝ) * c p * phis (p.1 : ℝ) s'
    have hHs : ∀ s' : ℝ, HasDerivAt H (Hs s') s' := fun s' ↦
      (hasDerivAt_warpedSprayDivProfile m (hPhiss ((p.1 : ℝ), s') ⟨hpI, mem_univ s'⟩)
        (hPsis ((p.1 : ℝ), s') ⟨hpI, mem_univ s'⟩)
        (hPsiss ((p.1 : ℝ), s') ⟨hpI, mem_univ s'⟩)).sub
        ((hphis ((p.1 : ℝ), s') ⟨hpI, mem_univ s'⟩).const_mul ((m + 2 : ℝ) * c p))
    have hode_H : ∀ s' : ℝ, H s' - s' * Hs s' = 0 := fun s' ↦ by
      have h1 := hpde p s' ⟨hpI, mem_univ s'⟩
      dsimp only [H, Hs, Q, Qs]
      linarith
    have hlin := linear_of_sub_mul_deriv_eq_zero hHs hode_H s
    have hHs0 : Hs 0 = -g (p.1 : ℝ) := by
      dsimp only [Hs, Qs, g]
      rw [warpedSprayDivProfileS_def, hc_eq p]
      dsimp only [c0, Q]
      rw [warpedSprayDivProfile_def]
      have hm2_ne : (m + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hm2_ne]
      ring
    rw [hHs0] at hlin
    dsimp only [H, Q] at hlin
    rw [warpedSprayDivProfile_def] at hlin
    linarith
  let k : ℝ → ℝ := fun r ↦ Real.exp (- ∫ τ in r₀..r, g τ)
  have hk_pos : ∀ r ∈ (I : Set ℝ), 0 < k r := fun _ _ ↦ Real.exp_pos _
  have hk_deriv : ∀ r ∈ (I : Set ℝ), HasDerivAt k (-g r * k r) r := fun r hr ↦ by
    have hint_g : IntervalIntegrable g MeasureTheory.volume r₀ r :=
      (hg_cont.mono (hI_conv.ordConnected.uIcc_subset hr₀ hr)).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter g (𝓝 r) MeasureTheory.volume :=
      ContinuousOn.stronglyMeasurableAtFilter I.isOpen hg_cont r hr
    have hftc := integral_hasDerivAt_right hint_g hsm
      (hg_cont.continuousAt (I.isOpen.mem_nhds hr))
    convert hftc.neg.exp using 1
    simp only [k, Pi.neg_apply]
    ring
  have hk_cd : ContDiffOn ℝ 1 k (I : Set ℝ) := by
    have hk_cont : ContinuousOn k (I : Set ℝ) :=
      fun r hr ↦ (hk_deriv r hr).continuousAt.continuousWithinAt
    have hprod : ContinuousOn (fun r ↦ (-g r * k r) • ContinuousLinearMap.id ℝ ℝ) (I : Set ℝ) :=
      (hg_cont.neg.mul hk_cont).smul continuousOn_const
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen I.isOpen]
    refine ⟨fun r hr ↦ (hk_deriv r hr).differentiableAt.differentiableWithinAt, ?_⟩
    rw [contDiffOn_zero]
    refine ⟨fun h ↦ absurd h (by simp), hprod.congr fun r hr ↦ ?_⟩
    rw [(hk_deriv r hr).hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext fun u ↦ by simp [smul_eq_mul, mul_comm]
  refine ⟨k, hk_cd, hk_pos, ?_⟩
  have hiff := isIsotropicManifoldProductSCurvature_warpedMeasure_iff (by omega) hWdom hw_cd
    hphi_pos hw_eq hws hwss hwr hwrs hk_cd hk_pos hk_deriv hF
    (fun r hr s' ↦ ⟨hr, mem_univ s'⟩) hΛ hPhis hPsis c
  dsimp only at hiff
  rw [hiff]
  intro p s _
  have hg_rel : -((-g (p.1 : ℝ) * k (p.1 : ℝ)) / k (p.1 : ℝ)) = g (p.1 : ℝ) := by
    field_simp [(hk_pos (p.1 : ℝ) p.1.2).ne']
  rw [hg_rel]
  exact hode_p p s

/-- **Theorem 1.1 on `M = I × M̄` (full bidirectional equivalence in dimension `n = m + 1 ≥ 3`).**
-/
theorem isIsotropicManifoldProductECurvature_iff_isIsotropicManifoldProductSCurvature_warpedMeasure
    {m : ℕ} (hm : 2 ≤ m) {I : TopologicalSpace.Opens ℝ}
    {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mbar]
    [IsManifold (𝓡 m) ∞ Mbar] [MeasurableSpace Mbar] [BorelSpace Mbar]
    [SecondCountableTopology Mbar]
    [Bundle.RiemannianBundle (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _)]
    {phi phis phiss : ℝ → ℝ → ℝ}
    {w ws wss wr wrs : ℝ → ℝ → ℝ}
    {r₀ : ℝ} (hr₀ : r₀ ∈ (I : Set ℝ)) (hI_conv : Convex ℝ (I : Set ℝ))
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) ((I : Set ℝ) ×ˢ univ))
    (hphi_pos : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), 0 < phi p.1 p.2)
    (hw_eq : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), w p.1 p.2 = (phi p.1 p.2) ^ 2)
    (hphis : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun s' ↦ phi p.1 s') (phis p.1 p.2) p.2)
    (hphiss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun s' ↦ phis p.1 s') (phiss p.1 p.2) p.2)
    (hws : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun s' ↦ w p.1 s') (ws p.1 p.2) p.2)
    (hwss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun s' ↦ ws p.1 s') (wss p.1 p.2) p.2)
    (hwr : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun r' ↦ w r' p.2) (wr p.1 p.2) p.1)
    (hwrs : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (fun r' ↦ ws r' p.2) (wrs p.1 p.2) p.1)
    (hF : IsManifoldProductFinsler m I (manifoldWarpedFinslerOfPhi I Mbar phi))
    (hΛ : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), warpedLambda w ws wss p.1 p.2 ≠ 0)
    {Phis Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ}
    (hPhis : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (warpedPhi w ws wss wr wrs p.1) (Phis p.1 p.2) p.2)
    (hPsis : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (warpedPsi w ws wss wr wrs p.1) (Psis p.1 p.2) p.2)
    (hPhiss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), HasDerivAt (Phis p.1) (Phiss p.1 p.2) p.2)
    (hPsiss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)), HasDerivAt (Psis p.1) (Psiss p.1 p.2) p.2)
    (hPhisss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (Phiss p.1) (Phisss p.1 p.2) p.2)
    (hPsisss : ∀ p ∈ ((I : Set ℝ) ×ˢ (univ : Set ℝ)),
      HasDerivAt (Psiss p.1) (Psisss p.1 p.2) p.2)
    (hg_cont : ContinuousOn (fun r ↦ -(Phiss r 0 + (m : ℝ) * Psis r 0 -
      ((Phis r 0 + (m + 1 : ℝ) * warpedPsi w ws wss wr wrs r 0) / phi r 0) * phis r 0))
      (I : Set ℝ))
    (c : ↥I × Mbar → ℝ) :
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (@TangentSpace _ _ _ _ _ _ _ (𝓡 m) Mbar _ _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 m) (n := ∞)
    IsIsotropicManifoldProductECurvature m I (manifoldWarpedFinslerOfPhi I Mbar phi) c ↔
      ∃ k : ℝ → ℝ, ContDiffOn ℝ 1 k (I : Set ℝ) ∧ (∀ r ∈ (I : Set ℝ), 0 < k r) ∧
        IsIsotropicManifoldProductSCurvature m I (warpedMeasure (m := m) I Mbar k)
          (manifoldWarpedFinslerOfPhi I Mbar phi) c :=
  ⟨fun hisoE ↦
    isIsotropicManifoldProductECurvature_implies_exists_warpedMeasure_isotropicSCurvature hm hr₀
      hI_conv hw_cd hphi_pos hw_eq hphis hphiss hws hwss hwr hwrs hF hΛ hPhis hPsis
      hPhiss hPsiss hPhisss hPsisss hg_cont hisoE,
   fun ⟨_, _, _, hisoS⟩ ↦
    isIsotropicManifoldProductSCurvature_implies_isIsotropicManifoldProductECurvature hF hisoS⟩

end ManifoldMainEquivalence

/-! ### 3. Curved-Manifold Non-Vacuity Witness on `ℝ × S²` -/

section CurvedManifoldWitness

private noncomputable def blockDiagOne (Abar : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if j = 0 then 0
    else Abar ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

private lemma blockDiagOne_eq_sum (Abar : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiagOne Abar = Matrix.single (0 : Fin 3) 0 1 +
      ∑ i' : Fin 2, ∑ j' : Fin 2, Abar i' j' • Matrix.single i'.succ j'.succ (1 : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockDiagOne, Fin.sum_univ_two]

private lemma dotProduct_mulVec_blockDiagOne (Abar : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    v.ofLp ⬝ᵥ (blockDiagOne Abar *ᵥ v.ofLp) =
      (v 0) ^ 2 + (tailVec v).ofLp ⬝ᵥ (Abar *ᵥ (tailVec v).ofLp) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, blockDiagOne, Matrix.of_apply,
    Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ, Nat.add_sub_cancel, Fin.eta, tailVec_apply]
  simp
  ring

private lemma blockDiagOne_mulVec_single0 (Abar : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    blockDiagOne Abar *ᵥ (EuclideanSpace.single (0 : Fin 3) c).ofLp =
      (EuclideanSpace.single (0 : Fin 3) c).ofLp := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, blockDiagOne]

private lemma posDef_blockDiagOne {Abar : Matrix (Fin 2) (Fin 2) ℝ} (hA : Abar.PosDef) :
    (blockDiagOne Abar).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    have h10 : Abar 1 0 = Abar 0 1 := by
      simpa using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hA.isHermitian.eq).symm
    fin_cases i <;> fin_cases j <;> simp [blockDiagOne, h10]
  · let xbar : Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i' ↦ x i'.succ)
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * blockDiagOne Abar i j * xj) =
        x 0 ^ 2 + xbar.sum fun i' xi ↦ xbar.sum fun j' xj ↦ star xi * Abar i' j' * xj := by
      have hx_sum : (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * blockDiagOne Abar i j * xj) =
          ∑ i : Fin 3, ∑ j : Fin 3, star (x i) * blockDiagOne Abar i j * x j := by
        rw [Finsupp.sum_fintype x _ (fun i ↦ by simp)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finsupp.sum_fintype x _ (fun j ↦ by simp)
      have hxbar_sum : (xbar.sum fun i' xi ↦ xbar.sum fun j' xj ↦
          star xi * Abar i' j' * xj) =
          ∑ i' : Fin 2, ∑ j' : Fin 2, star (xbar i') * Abar i' j' * xbar j' := by
        rw [Finsupp.sum_fintype xbar _ (fun i' ↦ by simp)]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        exact Finsupp.sum_fintype xbar _ (fun j' ↦ by simp)
      rw [hx_sum, hxbar_sum]
      simp only [star_trivial, Fin.sum_univ_succ, blockDiagOne, Matrix.of_apply,
        Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
      simp [xbar]
      ring
    rw [hsum]
    by_cases hxbar : xbar = 0
    · have hxbar0 : (xbar.sum fun i' xi ↦ xbar.sum fun j' xj ↦ star xi * Abar i' j' * xj) = 0 := by
        simp [hxbar]
      have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i
        · exact h0
        · exact congrFun (congrArg DFunLike.coe hxbar) 0
        · exact congrFun (congrArg DFunLike.coe hxbar) 1
      rw [hxbar0, add_zero]
      exact sq_pos_of_ne_zero hx0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hA.2 hxbar)

/-- **Curved abstract-manifold non-vacuity witness (`M = ℝ × S²`, `m = 2`, `n = 3`).**
For the non-Riemannian Randers warped product profile `φ(r, s) = √(1 + s²) + (1 / 2) s` on the
curved product manifold `↥(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`:
1. `F` is a genuine intrinsic smooth Finsler metric on `TM \ 0` (`IsManifoldProductFinsler`),
2. `F` is strictly non-reversible (`F p v ≠ F p (-v)`),
3. `Λ(r, s) ≠ 0` everywhere on `ℝ²`,
4. `F` has global isotropic $E$-curvature with `c = 0`, and
5. `F` has global isotropic $S$-curvature with `c = 0` relative to `warpedMeasure ⊤ S² (fun _ ↦ 1)`.
-/
theorem nonRiemannian_warpedManifold_sphere_nonvacuity_witness :
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let I : TopologicalSpace.Opens ℝ := ⊤
    let phi : ℝ → ℝ → ℝ := fun _ s ↦ Real.sqrt (1 + s ^ 2) + (1 / 2 : ℝ) * s
    let phis : ℝ → ℝ → ℝ := fun _ s ↦ s / Real.sqrt (1 + s ^ 2) + 1 / 2
    let phiss : ℝ → ℝ → ℝ := fun _ s ↦ 1 / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))
    let w : ℝ → ℝ → ℝ := fun r s ↦ (phi r s) ^ 2
    let ws : ℝ → ℝ → ℝ := fun r s ↦ 2 * phi r s * phis r s
    let wss : ℝ → ℝ → ℝ := fun r s ↦ 2 * (phis r s) ^ 2 + 2 * phi r s * phiss r s
    let F := manifoldWarpedFinslerOfPhi (m := 2) I S2 phi
    IsManifoldProductFinsler 2 I F ∧
      (∃ p : ↥I × S2, ∃ v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p, F p v ≠ F p (-v)) ∧
      (∀ q : ℝ × ℝ, warpedLambda w ws wss q.1 q.2 ≠ 0) ∧
      IsIsotropicManifoldProductECurvature 2 I F (fun _ ↦ 0) ∧
      IsIsotropicManifoldProductSCurvature 2 I (warpedMeasure (m := 2) I S2 (fun _ ↦ 1)) F
        (fun _ ↦ 0) := by
  dsimp only
  let _hdim : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let I : TopologicalSpace.Opens ℝ := ⊤
  let phi : ℝ → ℝ → ℝ := fun _ s ↦ Real.sqrt (1 + s ^ 2) + (1 / 2 : ℝ) * s
  let phis : ℝ → ℝ → ℝ := fun _ s ↦ s / Real.sqrt (1 + s ^ 2) + 1 / 2
  let phiss : ℝ → ℝ → ℝ := fun _ s ↦ 1 / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))
  let w : ℝ → ℝ → ℝ := fun r s ↦ (phi r s) ^ 2
  let ws : ℝ → ℝ → ℝ := fun r s ↦ 2 * phi r s * phis r s
  let wss : ℝ → ℝ → ℝ := fun r s ↦ 2 * (phis r s) ^ 2 + 2 * phi r s * phiss r s
  let F := manifoldWarpedFinslerOfPhi (m := 2) I S2 phi
  have hphi_pos : ∀ r s : ℝ, 0 < phi r s := fun _ s ↦ by
    dsimp only [phi]
    have h1 : |s| < Real.sqrt (1 + s ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
    have h2 : -Real.sqrt (1 + s ^ 2) < s := (abs_lt.mp h1).1
    linarith [abs_nonneg s]
  have hlim_top : ∀ r : ℝ,
      Filter.Tendsto (fun s ↦ phi r s / s) Filter.atTop (𝓝 (3 / 2 : ℝ)) := by
    intro r
    have ht1 : Filter.Tendsto (fun s : ℝ ↦ Real.sqrt (s⁻¹ ^ 2 + 1) + 1 / 2)
        Filter.atTop (𝓝 (3 / 2 : ℝ)) := by
      have hsq : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2 + 1) Filter.atTop (𝓝 (0 ^ 2 + 1)) :=
        (tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds
      convert (hsq.sqrt.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))) using 2
      norm_num
    refine ht1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [phi]
    have hs_sq : 0 ≤ 1 + s ^ 2 := by positivity
    have hinv_sq : s⁻¹ ^ 2 + 1 = (1 + s ^ 2) / s ^ 2 := by field_simp [hs.ne']
    rw [hinv_sq, Real.sqrt_div hs_sq, Real.sqrt_sq hs.le]
    field_simp [hs.ne']
  have hlim_bot : ∀ r : ℝ,
      Filter.Tendsto (fun s ↦ phi r s / (-s)) Filter.atBot (𝓝 (1 / 2 : ℝ)) := by
    intro r
    have ht1 : Filter.Tendsto (fun s : ℝ ↦ Real.sqrt ((-s)⁻¹ ^ 2 + 1) - 1 / 2)
        Filter.atBot (𝓝 (1 / 2 : ℝ)) := by
      have hneg : Filter.Tendsto (fun s : ℝ ↦ -s) Filter.atBot Filter.atTop :=
        Filter.tendsto_neg_atBot_atTop
      have hsq : Filter.Tendsto (fun s : ℝ ↦ (-s)⁻¹ ^ 2 + 1) Filter.atBot (𝓝 (0 ^ 2 + 1)) :=
        ((tendsto_inv_atTop_zero.comp hneg).pow 2).add tendsto_const_nhds
      convert (hsq.sqrt.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))) using 2
      norm_num
    refine ht1.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with s hs
    have hns : 0 < -s := neg_pos.mpr hs
    dsimp only [phi]
    have hs_sq : 0 ≤ 1 + s ^ 2 := by positivity
    have hinv_sq : (-s)⁻¹ ^ 2 + 1 = (1 + s ^ 2) / (-s) ^ 2 := by field_simp [hs.ne]
    rw [hinv_sq, Real.sqrt_div hs_sq, Real.sqrt_sq hns.le]
    field_simp [hs.ne]
    ring
  have hF_smooth : IsManifoldProductFinsler 2 I F := by
    rw [isManifoldProductFinsler_iff_chart]
    intro p₀
    let A_full : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun z ↦
      blockDiagOne (chartFiberMatrix p₀.2 (tailVec z))
    let b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦
      EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)
    have hA_cd : ContDiffOn ℝ ∞ A_full (prodChartDomain 2 I p₀.2) := by
      have hsum : A_full = fun z ↦ Matrix.single (0 : Fin 3) 0 1 +
          ∑ i' : Fin 2, ∑ j' : Fin 2,
            chartFiberMatrix p₀.2 (tailVec z) i' j' • Matrix.single i'.succ j'.succ (1 : ℝ) :=
        funext fun z ↦ blockDiagOne_eq_sum _
      rw [hsum]
      refine contDiffOn_const.add (ContDiffOn.sum fun i' _ ↦ ContDiffOn.sum fun j' _ ↦ ?_)
      have hcomp_ij : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦
          chartFiberMatrix p₀.2 (tailVec z) i' j') (prodChartDomain 2 I p₀.2) :=
        (contDiffOn_chartFiberMatrix_entry p₀.2 i' j').comp tailVecCLM.contDiff.contDiffOn
          fun _ hz ↦ (prodChartDomain_def 2 I p₀.2 ▸ hz).2
      exact hcomp_ij.smul contDiffOn_const
    have hb_cd : ContDiffOn ℝ ∞ b (prodChartDomain 2 I p₀.2) := contDiffOn_const
    have hA_pd : ∀ z ∈ prodChartDomain 2 I p₀.2, (A_full z).PosDef := fun z hz ↦
      posDef_blockDiagOne (posDef_chartFiberMatrix p₀.2 (prodChartDomain_def 2 I p₀.2 ▸ hz).2)
    have hb_lt : ∀ z ∈ prodChartDomain 2 I p₀.2, covectorNormSq (A_full z) (b z) < 1 := by
      intro z hz
      have hpd := hA_pd z hz
      have hdet : (A_full z).det ≠ 0 := hpd.det_pos.ne'
      have hmul : A_full z *ᵥ (b z).ofLp = (b z).ofLp :=
        blockDiagOne_mulVec_single0 _ _
      have hinv : (A_full z)⁻¹ *ᵥ (b z).ofLp = (b z).ofLp := by
        calc (A_full z)⁻¹ *ᵥ (b z).ofLp
            = (A_full z)⁻¹ *ᵥ (A_full z *ᵥ (b z).ofLp) := by rw [hmul]
          _ = ((A_full z)⁻¹ * A_full z) *ᵥ (b z).ofLp := by rw [Matrix.mulVec_mulVec]
          _ = 1 *ᵥ (b z).ofLp := by rw [Matrix.nonsing_inv_mul _ hdet.isUnit]
          _ = (b z).ofLp := Matrix.one_mulVec _
      rw [covectorNormSq_apply, hinv]
      have hdot : (b z).ofLp ⬝ᵥ (b z).ofLp = (1 / 4 : ℝ) := by
        simp [b, dotProduct]; norm_num
      rw [hdot]; norm_num
    have hrand : IsSmoothFinslerMetricOn (randersMetric A_full b) (prodChartDomain 2 I p₀.2) :=
      isSmoothFinslerMetricOn_randersMetric hA_cd hb_cd hA_pd hb_lt
    have hEq : ∀ z ∈ prodChartDomain 2 I p₀.2, ∀ v,
        prodChartFinsler 2 I F p₀ z v = randersMetric A_full b z v := by
      intro z hz v
      rw [prodChartFinsler_manifoldWarpedFinslerOfPhi 2 I phi p₀ hz v]
      rw [randersMetric_apply, randersNorm_apply, riemannianNorm_apply,
        dotProduct_mulVec_blockDiagOne]
      have hinner : ⟪b z, v⟫_ℝ = (1 / 2 : ℝ) * v 0 := by
        dsimp only [b]
        rw [EuclideanSpace.inner_single_left]
        simp
      rw [hinner]
      have hpd_bar := posDef_chartFiberMatrix p₀.2 (prodChartDomain_def 2 I p₀.2 ▸ hz).2
      have hquad_bar : (tailVec v).ofLp ⬝ᵥ (chartFiberMatrix p₀.2 (tailVec z) *ᵥ (tailVec v).ofLp) =
          (baseAlpha (chartFiberMatrix p₀.2) (tailVec z) (tailVec v)) ^ 2 := by
        rw [baseAlpha_apply, sq_riemannianNorm hpd_bar.posSemidef]
      rw [hquad_bar]
      by_cases htv : tailVec v = 0
      · have hα0 : baseAlpha (chartFiberMatrix p₀.2) (tailVec z) (tailVec v) = 0 := by
          simp [baseAlpha_apply, htv]
        rw [hα0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
        rw [warpedFinslerOfPhi_def]
        simp only [htv, ↓reduceIte]
        by_cases hv0 : 0 ≤ v 0
        · simp only [hv0, ↓reduceIte, (hlim_top (z 0)).limUnder_eq, abs_of_nonneg hv0]
          ring
        · simp only [hv0, ↓reduceIte, (hlim_bot (z 0)).limUnder_eq]
          rw [abs_of_neg (lt_of_not_ge hv0)]
          ring
      · have hα_pos : 0 < baseAlpha (chartFiberMatrix p₀.2) (tailVec z) (tailVec v) :=
          riemannianNorm_pos hpd_bar htv
        rw [warpedFinslerOfPhi_of_tailVec_ne_zero htv, warpedRatio_def]
        dsimp only [phi]
        set αb := baseAlpha (chartFiberMatrix p₀.2) (tailVec z) (tailVec v)
        have hsq : (αb * Real.sqrt (1 + (v 0 / αb) ^ 2)) ^ 2 = v 0 ^ 2 + αb ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [hα_pos.ne']
          ring
        have hnn1 : 0 ≤ αb * Real.sqrt (1 + (v 0 / αb) ^ 2) :=
          mul_nonneg hα_pos.le (Real.sqrt_nonneg _)
        have hnn2 : 0 ≤ Real.sqrt (v 0 ^ 2 + αb ^ 2) := Real.sqrt_nonneg _
        have hsq2 : Real.sqrt (v 0 ^ 2 + αb ^ 2) ^ 2 = v 0 ^ 2 + αb ^ 2 :=
          Real.sq_sqrt (by positivity)
        have heq_sqrt : αb * Real.sqrt (1 + (v 0 / αb) ^ 2) = Real.sqrt (v 0 ^ 2 + αb ^ 2) := by
          nlinarith
        calc αb * (Real.sqrt (1 + (v 0 / αb) ^ 2) + (1 / 2 : ℝ) * (v 0 / αb))
            = αb * Real.sqrt (1 + (v 0 / αb) ^ 2) + (1 / 2 : ℝ) * v 0 := by
              field_simp [hα_pos.ne']
          _ = Real.sqrt (v 0 ^ 2 + αb ^ 2) + (1 / 2 : ℝ) * v 0 := by rw [heq_sqrt]
    exact (isSmoothFinslerMetricOn_congr hEq).mpr hrand
  have hphis : ∀ q ∈ (univ : Set (ℝ × ℝ)),
      HasDerivAt (fun s' ↦ phi q.1 s') (phis q.1 q.2) q.2 := fun ⟨_, s⟩ _ ↦ by
    have hd1 : HasDerivAt (fun s' : ℝ ↦ 1 + s' ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_add 1
    have hd_sqrt : HasDerivAt (fun s' ↦ Real.sqrt (1 + s' ^ 2))
        ((2 * s) / (2 * Real.sqrt (1 + s ^ 2))) s := hd1.sqrt (by positivity)
    have hd_lin : HasDerivAt (fun s' : ℝ ↦ (1 / 2 : ℝ) * s') (1 / 2) s := by
      simpa using (hasDerivAt_id s).const_mul (1 / 2 : ℝ)
    refine (hd_sqrt.add hd_lin).congr_deriv ?_
    dsimp only [phis]; field_simp
  have hphiss : ∀ q ∈ (univ : Set (ℝ × ℝ)),
      HasDerivAt (fun s' ↦ phis q.1 s') (phiss q.1 q.2) q.2 := fun ⟨_, s⟩ _ ↦ by
    have hd1 : HasDerivAt (fun s' : ℝ ↦ 1 + s' ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_add 1
    have hd_sqrt : HasDerivAt (fun s' ↦ Real.sqrt (1 + s' ^ 2))
        ((2 * s) / (2 * Real.sqrt (1 + s ^ 2))) s := hd1.sqrt (by positivity)
    have hsq_ne : Real.sqrt (1 + s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hd_div := ((hasDerivAt_id s).div hd_sqrt hsq_ne).add_const (1 / 2 : ℝ)
    have hsq2 : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    refine hd_div.congr_deriv ?_
    dsimp only [phiss]
    simp only [id_eq]
    field_simp [hsq_ne]
    nlinarith [hsq2]
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) univ := by
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ 1 + q.2 ^ 2) :=
      contDiff_const.add (contDiff_snd.pow 2)
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sqrt (1 + q.2 ^ 2)) :=
      h1.sqrt fun q ↦ by positivity
    have h3 : ContDiff ℝ ∞ (Function.uncurry w) :=
      (h2.add (contDiff_const.mul contDiff_snd)).pow 2
    exact h3.contDiffOn.of_le (by simp)
  have hws : ∀ q ∈ (univ : Set (ℝ × ℝ)), HasDerivAt (fun s' ↦ w q.1 s') (ws q.1 q.2) q.2 :=
    fun ⟨r, s⟩ _ ↦ by
      have hsq := (hphis ⟨r, s⟩ (mem_univ _)).pow 2
      have hfn : (fun s' ↦ w r s') = fun s' ↦ phi r s' ^ 2 := rfl
      rw [hfn]
      refine hsq.congr_deriv ?_
      dsimp only [ws]; ring
  have hwss : ∀ q ∈ (univ : Set (ℝ × ℝ)),
      HasDerivAt (fun s' ↦ ws q.1 s') (wss q.1 q.2) q.2 := fun ⟨r, s⟩ _ ↦ by
    have hmul := ((hphis ⟨r, s⟩ (mem_univ _)).mul (hphiss ⟨r, s⟩ (mem_univ _))).const_mul 2
    have hfn : (fun s' ↦ ws r s') = fun s' ↦ 2 * (phi r s' * phis r s') := by
      ext s'; dsimp only [ws]; ring
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp only [wss]; ring
  have hwr : ∀ q ∈ (univ : Set (ℝ × ℝ)), HasDerivAt (fun r' ↦ w r' q.2) 0 q.1 :=
    fun ⟨r, s⟩ _ ↦ by dsimp only [w, phi]; exact hasDerivAt_const r _
  have hwrs : ∀ q ∈ (univ : Set (ℝ × ℝ)), HasDerivAt (fun r' ↦ ws r' q.2) 0 q.1 :=
    fun ⟨r, s⟩ _ ↦ by dsimp only [ws, phi, phis]; exact hasDerivAt_const r _
  have hPhi0 : ∀ r : ℝ, warpedPhi w ws wss (fun _ _ ↦ 0) (fun _ _ ↦ 0) r = fun _ ↦ 0 := by
    intro r; ext s; simp [warpedPhi_def]
  have hPsi0 : ∀ r : ℝ, warpedPsi w ws wss (fun _ _ ↦ 0) (fun _ _ ↦ 0) r = fun _ ↦ 0 := by
    intro r; ext s; simp [warpedPsi_def]
  refine ⟨hF_smooth, ?_, ?_, ?_, ?_⟩
  · let r₀ : ↥I := ⟨0, trivial⟩
    let x₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp [S2, PiLp.norm_single]⟩
    let p : ↥I × S2 := (r₀, x₀)
    let v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p :=
      (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1).symm
          ((NormedSpace.fromTangentSpace (p.1 : ℝ)).symm 1), 0)
    refine ⟨p, v, ?_⟩
    have hv_prod : TauCeti.Manifold.tangentSpaceProdEquiv p v =
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1).symm
          ((NormedSpace.fromTangentSpace (p.1 : ℝ)).symm 1), 0) :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    have hnv_prod : TauCeti.Manifold.tangentSpaceProdEquiv p (-v) =
        -((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1).symm
          ((NormedSpace.fromTangentSpace (p.1 : ℝ)).symm 1), 0) := by
      rw [map_neg, hv_prod]
    have hv_rad : radialTangent p v = 1 := by
      rw [radialTangent_def, hv_prod]
      dsimp only
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hv_fib : fiberTangent p v = 0 := by
      rw [fiberTangent_def, hv_prod]
    have hnv_rad : radialTangent p (-v) = -1 := by
      rw [radialTangent_def, hnv_prod]
      dsimp only [Prod.fst_neg]
      rw [map_neg, map_neg, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    have hnv_fib : fiberTangent p (-v) = 0 := by
      rw [fiberTangent_def, hnv_prod]; simp
    have hFv : F p v = 3 / 2 := by
      dsimp only [F]
      rw [manifoldWarpedFinslerOfPhi_def]
      simp only [hv_fib, hv_rad, zero_le_one, ↓reduceIte, (hlim_top p.1.1).limUnder_eq]
      norm_num
    have hFnv : F p (-v) = 1 / 2 := by
      dsimp only [F]
      rw [manifoldWarpedFinslerOfPhi_def]
      simp only [hnv_fib, hnv_rad, ↓reduceIte, (hlim_bot p.1.1).limUnder_eq]
      norm_num [show ¬ (0 : ℝ) ≤ -1 by norm_num]
    change F p v ≠ F p (-v)
    rw [hFv, hFnv]; norm_num
  · rintro ⟨r, s⟩
    rw [warpedLambda_sq]
    have hphiss_pos : 0 < phiss r s := by dsimp only [phiss]; positivity
    exact (mul_pos (mul_pos (by norm_num) (pow_pos (hphi_pos r s) 3)) hphiss_pos).ne'
  · have hphiss_cont : ∀ r, ContinuousOn (phiss r) {s' | (r, s') ∈ (univ : Set (ℝ × ℝ))} :=
      fun _ ↦ Continuous.continuousOn
        (continuous_const.div
          ((continuous_const.add (continuous_pow 2)).mul
            ((continuous_const.add (continuous_pow 2)).sqrt))
          fun _ ↦ by positivity)
    exact isIsotropicManifoldProductECurvature_manifoldWarpedFinslerOfPhi_of_pde (by omega)
      isOpen_univ hw_cd (fun ⟨r, s⟩ _ ↦ hphi_pos r s) (fun _ _ ↦ rfl) hphis hphiss hphiss_cont
      hws hwss hwr hwrs hF_smooth (fun _ _ _ ↦ mem_univ _)
      (fun ⟨r, s⟩ _ ↦ by
        rw [warpedLambda_sq]
        have hphiss_pos : 0 < phiss r s := by dsimp only [phiss]; positivity
        exact (mul_pos (mul_pos (by norm_num) (pow_pos (hphi_pos r s) 3)) hphiss_pos).ne')
      (Phis := fun _ _ ↦ 0) (Phiss := fun _ _ ↦ 0) (Phisss := fun _ _ ↦ 0)
      (Psis := fun _ _ ↦ 0) (Psiss := fun _ _ ↦ 0) (Psisss := fun _ _ ↦ 0)
      (fun ⟨r, s⟩ _ ↦ by rw [hPhi0 r]; exact hasDerivAt_const s (0 : ℝ))
      (fun ⟨r, s⟩ _ ↦ by rw [hPsi0 r]; exact hasDerivAt_const s (0 : ℝ))
      (fun ⟨_, s⟩ _ ↦ hasDerivAt_const s (0 : ℝ))
      (fun ⟨_, s⟩ _ ↦ hasDerivAt_const s (0 : ℝ))
      (fun ⟨_, s⟩ _ ↦ hasDerivAt_const s (0 : ℝ))
      (fun ⟨_, s⟩ _ ↦ hasDerivAt_const s (0 : ℝ))
      (fun _ ↦ continuousOn_const)
      (fun _ ↦ continuousOn_const)
      (fun _ ↦ continuousOn_const)
      (fun p s _ ↦ by simp [warpedSprayDivProfile_def, warpedSprayDivProfileS_def, hPsi0])
  · have hiff :=
      isIsotropicManifoldProductSCurvature_warpedMeasure_iff (by omega) isOpen_univ hw_cd
        (fun ⟨r, s⟩ _ ↦ hphi_pos r s) (fun _ _ ↦ rfl) hws hwss hwr hwrs
        contDiffOn_const (fun _ _ ↦ one_pos) (fun r _ ↦ hasDerivAt_const r 1)
        hF_smooth (fun _ _ _ ↦ mem_univ _)
        (fun ⟨r, s⟩ _ ↦ by
          rw [warpedLambda_sq]
          have hphiss_pos : 0 < phiss r s := by dsimp only [phiss]; positivity
          exact (mul_pos (mul_pos (by norm_num) (pow_pos (hphi_pos r s) 3)) hphiss_pos).ne')
        (Phis := fun _ _ ↦ 0) (Psis := fun _ _ ↦ 0)
        (fun ⟨r, s⟩ _ ↦ by rw [hPhi0 r]; exact hasDerivAt_const s (0 : ℝ))
        (fun ⟨r, s⟩ _ ↦ by rw [hPsi0 r]; exact hasDerivAt_const s (0 : ℝ))
        (fun _ ↦ 0)
    dsimp only at hiff
    rw [hiff]
    intro p s _; simp [hPsi0]

end CurvedManifoldWitness

end Papers.arxiv_2011_12045
