module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.Propositions

/-!
# Proposition 3.3, Main Asymptotic Expansion (Theorem 3.4), and Richardson Extrapolation (Eq.
(3.17))

Proves from first principles under standard Lean axioms Proposition 3.3, Theorem 3.4,
and the Richardson extrapolation result (Eq. (3.17)) of G. Rakshit, A. S. Rane, and K. Patil,
*"Richardson extrapolation for the iterated Galerkin solution of Urysohn integral equations with
Green's kernels"* (`arXiv:2012.08879v1`).

## Main declarations

* `Papers.«arxiv-2012.08879».prop_3_3_proj_linear_err_partition`.
* `Papers.«arxiv-2012.08879».zeta2r`,
  `Papers.«arxiv-2012.08879».exists_bound_zeta2r`,
  `Papers.«arxiv-2012.08879».thm_3_4_iterated_galerkin_asymptotic_expansion`.
* `Papers.«arxiv-2012.08879».richardsonExtrap`,
  `Papers.«arxiv-2012.08879».thm_3_5_richardson_extrapolation`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 3 (Proposition 3.3, Eqs. (3.11)–(3.16), Theorem 3.4, Eq. (3.17)).

## Formalization notes

* In Theorem 3.4 (`main.tex:906`), combining $+\frac{1}{2}\mathcal{V}_1(\varphi)(t_i) h^{2r}$
  (Proposition 3.1 in Eq. (3.3)) with $-\mathcal{M}(I - \pi_n)\varphi(t_i) =
  -(\mathcal{A}_{2r}\varphi)(t_i)
  h^{2r} + O(h^{2r+2})$ (Eq. (2.10) in Eq. (3.3)) yields
  $\zeta_{2r} = \mathcal{A}_{2r}\varphi - \frac{1}{2}\mathcal{V}_1(\varphi)$ rather than
  $\mathcal{A}_{2r} + \mathcal{V}_1(\varphi)$.
* In Eq. (3.17) (`main.tex:916`), the extrapolation denominator/weight was printed as $2^{4r}$
  instead of $2^{2r}$ (Section 4 `main.tex:966` uses the correct $(4x_{2n}^S - x_n^S)/3$ for
  $r = 1$).
* In Theorem 3.4 (`main.tex:889`), regularity is stated briefly as $f \in C^{2r}[0, 1]$ and
  $\kappa \in \mathscr{G}_4(r, 0)$, whereas Section 2.3 (`main.tex:371, 404, 408`) requires
  $\varphi \in C^{2r+2}[0, 1]$ and $\kappa \in \mathscr{G}_4(2r+2, 0)$ for the $O(h^{2r+2})$
  Euler–Maclaurin remainder in Eq. (2.10).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Proposition 3.3 (`prop:3`) -/

/-- Rectangular double-difference bound on $[0, 1]^2$ for a globally $C^2$ function. -/
private lemma abs_contDiff2_double_diff_le {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ∃ M ≥ 0, ∀ {s₀ u t₀ t : ℝ}, s₀ ∈ unitIcc → u ∈ unitIcc → s₀ ≤ u →
      t₀ ∈ unitIcc → t ∈ unitIcc → t₀ ≤ t →
      |(F (u, t) - F (s₀, t)) - (F (u, t₀) - F (s₀, t₀))| ≤ M * (u - s₀) * (t - t₀) := by
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p ((0 : ℝ), (1 : ℝ))
  have hF₁ : ContDiff ℝ 1 F₁ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hF.fderiv_right (m := 1) (by decide))
  let F₁₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F₁ p ((1 : ℝ), (0 : ℝ))
  have hF₁₂ : Continuous F₁₂ :=
    (hF₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M_raw, hM_raw⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hF₁₂.abs.continuousOn).bddAbove
  refine ⟨max M_raw 0, le_max_right _ _, fun {s₀ u t₀ t} hs₀ hu hsu ht₀ ht htt₀ ↦ ?_⟩
  set M : ℝ := max M_raw 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hF₁_lip : ∀ {τ : ℝ}, τ ∈ unitIcc → |F₁ (u, τ) - F₁ (s₀, τ)| ≤ M * (u - s₀) := by
    intro τ hτ
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc s₀ u)
      (f := fun σ ↦ F₁ (σ, τ)) (f' := fun σ ↦ F₁₂ (σ, τ)) (C := M)
      (fun σ _ ↦ by
        have hf := (hF₁.differentiable one_ne_zero (σ, τ)).hasFDerivAt
        have hpair : HasDerivAt (fun z : ℝ ↦ (z, τ)) ((1 : ℝ), (0 : ℝ)) σ :=
          (hasDerivAt_id σ).prodMk (hasDerivAt_const σ τ)
        exact (hf.comp_hasDerivAt σ hpair).hasDerivWithinAt)
      (fun σ hσ ↦ by
        rw [Real.norm_eq_abs]
        have hσ_mem : σ ∈ unitIcc := ⟨hs₀.1.trans hσ.1, hσ.2.trans hu.2⟩
        exact (hM_raw ⟨(σ, τ), ⟨hσ_mem, hτ⟩, rfl⟩).trans (le_max_left _ _))
      (convex_Icc s₀ u) ⟨le_rfl, hsu⟩ ⟨hsu, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsu)] at hmv
    exact hmv
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc t₀ t)
    (f := fun τ ↦ F (u, τ) - F (s₀, τ)) (f' := fun τ ↦ F₁ (u, τ) - F₁ (s₀, τ))
    (C := M * (u - s₀))
    (fun τ _ ↦ by
      have hf_u := (hF.differentiable (by decide) (u, τ)).hasFDerivAt
      have hf_s := (hF.differentiable (by decide) (s₀, τ)).hasFDerivAt
      have hp_u : HasDerivAt (fun z : ℝ ↦ (u, z)) ((0 : ℝ), (1 : ℝ)) τ :=
        (hasDerivAt_const τ u).prodMk (hasDerivAt_id τ)
      have hp_s : HasDerivAt (fun z : ℝ ↦ (s₀, z)) ((0 : ℝ), (1 : ℝ)) τ :=
        (hasDerivAt_const τ s₀).prodMk (hasDerivAt_id τ)
      exact ((hf_u.comp_hasDerivAt τ hp_u).sub (hf_s.comp_hasDerivAt τ hp_s)).hasDerivWithinAt)
    (fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      exact hF₁_lip ⟨ht₀.1.trans hτ.1, hτ.2.trans ht.2⟩)
    (convex_Icc t₀ t) ⟨le_rfl, htt₀⟩ ⟨htt₀, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htt₀)] at hmv2
  exact hmv2.trans_eq (by ring)

/-- Cellwise Lipschitz projection bound: if $w$ is continuous on $[0, 1]$ and
$|w(u) - w(j/n)| \le L \cdot h$ on every cell $\Delta_{j+1}$, then
$\|(I - \pi_n) w\|_\infty \le (1 + r^2) L h$. -/
private lemma abs_sub_piecewiseLegendreProj_of_cell_lip {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    {w : ℝ → ℝ} {L : ℝ} (hw_cont : ContinuousOn w unitIcc)
    (hlip : ∀ j < n, ∀ u ∈ cellIcc n j, |w u - w (gridPt n j)| ≤ L * gridStep n)
    {t : ℝ} (ht : t ∈ unitIcc) :
    |w t - piecewiseLegendreProj r n w t| ≤ (1 + (r : ℝ) ^ 2) * L * gridStep n := by
  rw [piecewiseLegendreProj_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  set j := cellIdx n t
  have hj : j < n := cellIdx_lt hn t
  have ht_cell : t ∈ cellIcc n j := mem_cellIcc_cellIdx hn ht
  set c : ℝ := w (gridPt n j)
  have hproj_c : cellLegendreProj r n j (fun _ ↦ c) t = c := by
    rw [cellLegendreProj_def]
    have hdeg : (Polynomial.C c).degree < (r : WithBot ℕ) :=
      Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr hr)
    simpa [Polynomial.eval_C] using
      Polynomial.legendreProj_eval_eq_of_degree_lt hdeg ((n : ℝ) * t - (j : ℝ))
  have hsplit : w t - cellLegendreProj r n j w t =
      (w t - c) - cellLegendreProj r n j (fun u ↦ w u - c) t := by
    rw [cellLegendreProj_def] at hproj_c
    rw [cellLegendreProj_def, cellLegendreProj_def,
      legendreProj_sub r
        (intervalIntegrable_comp_cellMap hj (hw_cont.intervalIntegrable_of_Icc zero_le_one))
        intervalIntegrable_const]
    rw [hproj_c]; ring
  rw [hsplit]
  calc |(w t - c) - cellLegendreProj r n j (fun u ↦ w u - c) t|
      ≤ |w t - c| + |cellLegendreProj r n j (fun u ↦ w u - c) t| := abs_sub _ _
    _ ≤ L * gridStep n + (r : ℝ) ^ 2 * (L * gridStep n) :=
        add_le_add (hlip j hj t ht_cell) (abs_cellLegendreProj_le r hn (hlip j hj) ht_cell)
    _ = (1 + (r : ℝ) ^ 2) * L * gridStep n := by ring

/-- $O(h^3)$ projection estimate for $L(I - \pi_n)\phi$ when $r = 1$ and
$L \in \mathscr{G}_4(2, 0)$. -/
private lemma abs_sub_proj_ellStar_mul_sub_proj_r1_le
    (L : GreenKernel2D 2) {phi : ℝ → ℝ} {Mphi : ℝ} (hphi : ContDiff ℝ 1 phi)
    (hMphi : ∀ t ∈ unitIcc, |iteratedDeriv 1 phi t| ≤ Mphi) :
    ∃ C ≥ 0, ∀ {n : ℕ}, 0 < n → ∀ x ∈ unitIcc,
      let w_n : ℝ → ℝ := fun t ↦ phi t - piecewiseLegendreProj 1 n phi t
      let D_w : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, L.toFun s t * w_n t
      |D_w x - piecewiseLegendreProj 1 n D_w x| ≤ C * Mphi * (gridStep n) ^ 3 := by
  have hMphi_nn : 0 ≤ Mphi := (abs_nonneg _).trans (hMphi 0 ⟨le_rfl, zero_le_one⟩)
  set C1 : ℝ := (1 + (1 : ℝ) ^ 2) / ((1 - 1)! : ℝ)
  have hC1_nn : 0 ≤ C1 := by positivity
  obtain ⟨M_low, hM_low_nn, hM_low⟩ := abs_contDiff2_double_diff_le L.contDiff_lower
  obtain ⟨M_upp, hM_upp_nn, hM_upp⟩ := abs_contDiff2_double_diff_le L.contDiff_upper
  set M_st : ℝ := max M_low M_upp
  have hM_st_nn : 0 ≤ M_st := le_trans hM_low_nn (le_max_left _ _)
  have hL_left_lip : ∀ {s₀ u t : ℝ}, s₀ ∈ unitIcc → u ∈ unitIcc → s₀ ≤ u → t ∈ unitIcc →
      |L.toFun u t - L.toFun s₀ t| ≤ L.derivSBound * (u - s₀) := by
    intro s₀ u t hs₀ hu hsu ht
    have hlow : ∀ {a b : ℝ}, t ≤ a → a ≤ b → b ≤ 1 →
        |L.toFun b t - L.toFun a t| ≤ L.derivSBound * (b - a) := by
      intro a b hta hab hb1
      rw [L.eq_lower (s := b) (t := t) ht.1 (hta.trans hab) hb1,
        L.eq_lower (s := a) (t := t) ht.1 hta (hab.trans hb1)]
      have hcd1 : ContDiff ℝ 1 (fun σ ↦ L.lower σ t) :=
        (L.contDiff_lower.of_le (by decide)).comp (contDiff_id.prodMk contDiff_const)
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a b)
        (f := fun σ ↦ L.lower σ t) (f' := fun σ ↦ deriv (fun z ↦ L.lower z t) σ)
        (C := L.derivSBound)
        (fun σ _ ↦ (hcd1.differentiable one_ne_zero σ).hasDerivAt.hasDerivWithinAt)
        (fun σ hσ ↦ by
          rw [Real.norm_eq_abs]
          exact L.abs_deriv_lower_le (by decide) ht.1 (hta.trans hσ.1) (hσ.2.trans hb1))
        (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmv
      exact hmv
    have hupp : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t →
        |L.toFun b t - L.toFun a t| ≤ L.derivSBound * (b - a) := by
      intro a b ha0 hab hbt
      rw [L.eq_upper (s := b) (t := t) (ha0.trans hab) hbt ht.2,
        L.eq_upper (s := a) (t := t) ha0 (hab.trans hbt) ht.2]
      have hcd1 : ContDiff ℝ 1 (fun σ ↦ L.upper σ t) :=
        (L.contDiff_upper.of_le (by decide)).comp (contDiff_id.prodMk contDiff_const)
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a b)
        (f := fun σ ↦ L.upper σ t) (f' := fun σ ↦ deriv (fun z ↦ L.upper z t) σ)
        (C := L.derivSBound)
        (fun σ _ ↦ (hcd1.differentiable one_ne_zero σ).hasDerivAt.hasDerivWithinAt)
        (fun σ hσ ↦ by
          rw [Real.norm_eq_abs]
          exact L.abs_deriv_upper_le (by decide) (ha0.trans hσ.1) (hσ.2.trans hbt) ht.2)
        (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmv
      exact hmv
    rcases le_total t s₀ with hts₀ | hs₀t
    · exact hlow hts₀ hsu hu.2
    · rcases le_total u t with hut | htu
      · exact hupp hs₀.1 hsu hut
      · calc |L.toFun u t - L.toFun s₀ t|
            ≤ |L.toFun u t - L.toFun t t| + |L.toFun t t - L.toFun s₀ t| := abs_sub_le _ _ _
          _ ≤ L.derivSBound * (u - t) + L.derivSBound * (t - s₀) :=
              add_le_add (hlow le_rfl htu hu.2) (hupp hs₀.1 hs₀t le_rfl)
          _ = L.derivSBound * (u - s₀) := by ring
  refine ⟨(1 + (1 : ℝ) ^ 2) * ((L.derivSBound + M_st) * C1),
    mul_nonneg (by positivity) (mul_nonneg (add_nonneg L.derivSBound_nonneg hM_st_nn) hC1_nn),
    fun {n} hn x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  dsimp only
  set w_n : ℝ → ℝ := fun t ↦ phi t - piecewiseLegendreProj 1 n phi t
  set D_w : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, L.toFun s t * w_n t
  have hw_bdd : ∀ t ∈ unitIcc, |w_n t| ≤ C1 * Mphi * gridStep n := fun t ht ↦ by
    dsimp only [w_n, C1]
    simpa only [pow_one, Nat.cast_one] using
      abs_sub_piecewiseLegendreProj_le_of_contDiffOn (M := Mphi) (le_refl 1) hn hphi.contDiffOn
        (fun v hv ↦ by
          rw [unitIcc_def] at hv ⊢
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
            hphi.contDiffAt hv]
          exact hMphi v hv) ht
  have hw_int : ∀ s ∈ unitIcc, IntervalIntegrable (fun t ↦ L.toFun s t * w_n t) volume 0 1 := by
    intro s hs
    refine intervalIntegrable_of_aestronglyMeasurable_bounded
      (M := L.supBound * (C1 * Mphi * gridStep n)) ?_ fun t ht ↦ ?_
    · have hL_ae : AEStronglyMeasurable (fun t ↦ L.toFun s t) (volume.restrict (uIoc (0 : ℝ) 1)) :=
        ((L.continuousOn_slice_right hs).aestronglyMeasurable measurableSet_Icc).mono_set
          (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
      exact hL_ae.mul
        (hphi.continuous.measurable.sub
          (measurable_piecewiseLegendreProj 1 n phi)).aestronglyMeasurable
    · rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul]
      exact mul_le_mul (L.abs_toFun_le_supBound hs ht) (hw_bdd t ht) (abs_nonneg _)
        L.supBound_nonneg
  have hD_w_cont : ContinuousOn D_w unitIcc :=
    L.continuousOn_integral_mul
      (hphi.continuous.measurable.sub (measurable_piecewiseLegendreProj 1 n phi)) hw_bdd
  have hD_w_lip : ∀ k < n, ∀ u ∈ cellIcc n k,
      |D_w u - D_w (gridPt n k)| ≤ ((L.derivSBound + M_st) * C1 * Mphi * (gridStep n) ^ 2) *
        gridStep n := by
    intro k hk u hu
    set s₀ : ℝ := gridPt n k
    have hs₀_mem : s₀ ∈ unitIcc := gridPt_mem_unitIcc (Nat.le_of_lt hk)
    have hu_mem : u ∈ unitIcc := cellIcc_subset_unitIcc hk hu
    have hsu : s₀ ≤ u := hu.1
    have hsu_le : u - s₀ ≤ gridStep n := by rw [← gridPt_succ_sub n k]; linarith [hu.2]
    have hsub_eq : D_w u - D_w s₀ =
        ∫ t in (0 : ℝ)..1, (L.toFun u t - L.toFun s₀ t) * w_n t := by
      dsimp only [D_w]; rw [← intervalIntegral.integral_sub (hw_int u hu_mem) (hw_int s₀ hs₀_mem)]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsub_eq, integral_unit_eq_sum_cells hn ((hw_int u hu_mem).sub (hw_int s₀ hs₀_mem) |>.congr
      (fun t _ ↦ by ring))]
    have hcell_eq : ∀ j ∈ Finset.range n,
        ∫ t in gridPt n j..gridPt n (j + 1), (L.toFun u t - L.toFun s₀ t) * w_n t =
        ∫ t in gridPt n j..gridPt n (j + 1),
          (L.toFun u t - L.toFun s₀ t) * (phi t - cellLegendreProj 1 n j phi t) := fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj
      exact intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j)) fun t ht ↦ by
        dsimp only [w_n]; rw [piecewiseLegendreProj_eq_cell_on_Ioo hj_lt phi ht]
    rw [Finset.sum_congr rfl hcell_eq]
    have hterm : ∀ j ∈ Finset.range n,
        |∫ t in gridPt n j..gridPt n (j + 1),
          (L.toFun u t - L.toFun s₀ t) * (phi t - cellLegendreProj 1 n j phi t)| ≤
        (if j = k then L.derivSBound * C1 * Mphi * (gridStep n) ^ 3 else 0) +
          M_st * C1 * Mphi * (gridStep n) ^ 4 := by
      intro j hj
      have hj_lt := Finset.mem_range.mp hj
      have hsub_j : cellIcc n j ⊆ unitIcc := cellIcc_subset_unitIcc hj_lt
      have hlt_j : gridPt n j < gridPt n (j + 1) := by
        linarith [gridPt_succ_sub n j, gridStep_pos hn]
      split_ifs with hjk
      · have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ (L.toFun u t - L.toFun s₀ t) * (phi t - cellLegendreProj 1 n j phi t))
          (a := gridPt n j) (b := gridPt n (j + 1))
          (C := (L.derivSBound * gridStep n) * (C1 * Mphi * gridStep n)) fun t ht ↦ by
            rw [uIoc_of_le hlt_j.le] at ht
            have ht' : t ∈ cellIcc n j := Ioc_subset_Icc_self ht
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := (hL_left_lip hs₀_mem hu_mem hsu (hsub_j ht')).trans
              (mul_le_mul_of_nonneg_left hsu_le L.derivSBound_nonneg)
            have h2 : |phi t - cellLegendreProj 1 n j phi t| ≤ C1 * Mphi * gridStep n := by
              dsimp only [C1]
              simpa only [pow_one, Nat.cast_one] using
                abs_sub_cellLegendreProj_le_of_contDiffOn (M := Mphi) (le_refl 1) hn hphi.contDiffOn
                  (fun v hv ↦ by
                    rw [cellIcc_def] at hv ⊢
                    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt_j)
                      hphi.contDiffAt hv]
                    exact hMphi v (hsub_j hv)) ht'
            exact mul_le_mul h1 h2 (abs_nonneg _)
              (mul_nonneg L.derivSBound_nonneg (gridStep_nonneg n))
        rw [Real.norm_eq_abs, gridPt_succ_sub, abs_of_nonneg (gridStep_nonneg n)] at hbd
        have hnn : 0 ≤ M_st * C1 * Mphi * (gridStep n) ^ 4 := by positivity
        linarith [show (L.derivSBound * gridStep n) * (C1 * Mphi * gridStep n) * gridStep n =
          L.derivSBound * C1 * Mphi * (gridStep n) ^ 3 by ring]
      · rw [zero_add]
        set t₀ : ℝ := gridPt n j
        have ht₀_mem : t₀ ∈ unitIcc := gridPt_mem_unitIcc (Nat.le_of_lt hj_lt)
        set c : ℝ := L.toFun u t₀ - L.toFun s₀ t₀
        have horth_c : ∫ t in gridPt n j..gridPt n (j + 1),
            c * (phi t - cellLegendreProj 1 n j phi t) = 0 := by
          rw [intervalIntegral.integral_const_mul, integral_cell_eq_scaled hn]
          have hsimp : ∀ τ : ℝ, cellLegendreProj 1 n j phi (cellMap n j τ) =
              Polynomial.legendreProj 1 (fun σ ↦ phi (cellMap n j σ)) τ := fun τ ↦ by
            rw [cellLegendreProj_def, cellMap_def, mul_div_cancel₀ _ hn0, add_sub_cancel_left]
          simp_rw [hsimp]
          have hg_int : IntervalIntegrable (fun τ ↦ phi (cellMap n j τ)) volume 0 1 :=
            (hphi.continuous.comp
              ((continuous_const.add continuous_id).div_const (n : ℝ))).intervalIntegrable 0 1
          have hdeg1 : ((1 : Polynomial ℝ)).degree < ((1 : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_one]; exact_mod_cast Nat.one_pos
          have h1 := Polynomial.integral_sub_legendreProj_mul_eval hg_int hdeg1
          simp only [Polynomial.eval_one, mul_one] at h1
          rw [h1, mul_zero, mul_zero]
        have hint_sub : IntervalIntegrable
            (fun t ↦ ((L.toFun u t - L.toFun s₀ t) - c) *
              (phi t - cellLegendreProj 1 n j phi t))
            volume (gridPt n j) (gridPt n (j + 1)) :=
          ((((L.continuousOn_slice_right hu_mem).mono hsub_j).sub
            ((L.continuousOn_slice_right hs₀_mem).mono hsub_j)).sub continuousOn_const).mul
            (hphi.continuous.continuousOn.sub
              ((Polynomial.continuous_legendreProj 1 _).comp
                ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn)
            |>.intervalIntegrable_of_Icc hlt_j.le
        have hint_c : IntervalIntegrable
            (fun t ↦ c * (phi t - cellLegendreProj 1 n j phi t))
            volume (gridPt n j) (gridPt n (j + 1)) :=
          (continuousOn_const.mul (hphi.continuous.continuousOn.sub
            ((Polynomial.continuous_legendreProj 1 _).comp
              ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn))
            |>.intervalIntegrable_of_Icc hlt_j.le
        have hrewrite : ∫ t in gridPt n j..gridPt n (j + 1),
              (L.toFun u t - L.toFun s₀ t) * (phi t - cellLegendreProj 1 n j phi t) =
            ∫ t in gridPt n j..gridPt n (j + 1),
              ((L.toFun u t - L.toFun s₀ t) - c) * (phi t - cellLegendreProj 1 n j phi t) := by
          have heq : (fun t ↦ (L.toFun u t - L.toFun s₀ t) *
              (phi t - cellLegendreProj 1 n j phi t)) =
              fun t ↦ ((L.toFun u t - L.toFun s₀ t) - c) *
                (phi t - cellLegendreProj 1 n j phi t) +
                c * (phi t - cellLegendreProj 1 n j phi t) := by ext t; ring
          rw [heq, intervalIntegral.integral_add hint_sub hint_c, horth_c, add_zero]
        rw [hrewrite]
        have hdisj : gridPt n (j + 1) ≤ s₀ ∨ u ≤ gridPt n j := by
          rcases le_or_gt (j + 1) k with h1 | h2
          · exact Or.inl (gridPt_mono n h1)
          · exact Or.inr (hu.2.trans (gridPt_mono n (by omega)))
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ ((L.toFun u t - L.toFun s₀ t) - c) *
            (phi t - cellLegendreProj 1 n j phi t))
          (a := gridPt n j) (b := gridPt n (j + 1))
          (C := (M_st * (gridStep n) ^ 2) * (C1 * Mphi * gridStep n)) fun t ht ↦ by
            rw [uIoc_of_le hlt_j.le] at ht
            have ht' : t ∈ cellIcc n j := Ioc_subset_Icc_self ht
            have ht_mem : t ∈ unitIcc := hsub_j ht'
            have htt₀ : t₀ ≤ t := ht'.1
            have htt₀_le : t - t₀ ≤ gridStep n := by
              rw [← gridPt_succ_sub n j]; linarith [ht'.2]
            rw [Real.norm_eq_abs, abs_mul]
            have hdd : |(L.toFun u t - L.toFun s₀ t) - c| ≤ M_st * (gridStep n) ^ 2 := by
              dsimp only [c]
              rcases hdisj with hle | hge
              · have ht_s₀ : t ≤ s₀ := ht'.2.trans hle
                have ht₀_s₀ : t₀ ≤ s₀ := htt₀.trans ht_s₀
                rw [L.eq_lower ht_mem.1 (ht_s₀.trans hsu) hu_mem.2,
                  L.eq_lower ht_mem.1 ht_s₀ hs₀_mem.2,
                  L.eq_lower ht₀_mem.1 (ht₀_s₀.trans hsu) hu_mem.2,
                  L.eq_lower ht₀_mem.1 ht₀_s₀ hs₀_mem.2]
                calc |(L.lower u t - L.lower s₀ t) - (L.lower u t₀ - L.lower s₀ t₀)|
                    ≤ M_low * (u - s₀) * (t - t₀) :=
                      hM_low hs₀_mem hu_mem hsu ht₀_mem ht_mem htt₀
                  _ ≤ M_st * gridStep n * gridStep n :=
                      mul_le_mul (mul_le_mul (le_max_left _ _) hsu_le (sub_nonneg.mpr hsu)
                        hM_st_nn) htt₀_le (sub_nonneg.mpr htt₀)
                        (mul_nonneg hM_st_nn (gridStep_nonneg n))
                  _ = M_st * (gridStep n) ^ 2 := by ring
              · have hu_t₀ : u ≤ t₀ := hge
                have hu_t : u ≤ t := hu_t₀.trans htt₀
                rw [L.eq_upper hu_mem.1 hu_t ht_mem.2,
                  L.eq_upper hs₀_mem.1 (hsu.trans hu_t) ht_mem.2,
                  L.eq_upper hu_mem.1 hu_t₀ ht₀_mem.2,
                  L.eq_upper hs₀_mem.1 (hsu.trans hu_t₀) ht₀_mem.2]
                calc |(L.upper u t - L.upper s₀ t) - (L.upper u t₀ - L.upper s₀ t₀)|
                    ≤ M_upp * (u - s₀) * (t - t₀) :=
                      hM_upp hs₀_mem hu_mem hsu ht₀_mem ht_mem htt₀
                  _ ≤ M_st * gridStep n * gridStep n :=
                      mul_le_mul (mul_le_mul (le_max_right _ _) hsu_le (sub_nonneg.mpr hsu)
                        hM_st_nn) htt₀_le (sub_nonneg.mpr htt₀)
                        (mul_nonneg hM_st_nn (gridStep_nonneg n))
                  _ = M_st * (gridStep n) ^ 2 := by ring
            have h2 : |phi t - cellLegendreProj 1 n j phi t| ≤ C1 * Mphi * gridStep n := by
              dsimp only [C1]
              simpa only [pow_one, Nat.cast_one] using
                abs_sub_cellLegendreProj_le_of_contDiffOn (M := Mphi) (le_refl 1) hn hphi.contDiffOn
                  (fun v hv ↦ by
                    rw [cellIcc_def] at hv ⊢
                    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt_j)
                      hphi.contDiffAt hv]
                    exact hMphi v (hsub_j hv)) ht'
            exact mul_le_mul hdd h2 (abs_nonneg _)
              (mul_nonneg hM_st_nn (sq_nonneg _))
        rw [Real.norm_eq_abs, gridPt_succ_sub, abs_of_nonneg (gridStep_nonneg n)] at hbd
        exact hbd.trans_eq (by ring)
    calc |∑ j ∈ Finset.range n, ∫ t in gridPt n j..gridPt n (j + 1),
            (L.toFun u t - L.toFun s₀ t) * (phi t - cellLegendreProj 1 n j phi t)|
        ≤ ∑ j ∈ Finset.range n, |∫ t in gridPt n j..gridPt n (j + 1),
            (L.toFun u t - L.toFun s₀ t) * (phi t - cellLegendreProj 1 n j phi t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range n,
            ((if j = k then L.derivSBound * C1 * Mphi * (gridStep n) ^ 3 else 0) +
              M_st * C1 * Mphi * (gridStep n) ^ 4) := Finset.sum_le_sum hterm
      _ = L.derivSBound * C1 * Mphi * (gridStep n) ^ 3 +
            (n : ℝ) * (M_st * C1 * Mphi * (gridStep n) ^ 4) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) k
            (fun _ ↦ L.derivSBound * C1 * Mphi * (gridStep n) ^ 3),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          simp [Finset.mem_range.mpr hk]
      _ = ((L.derivSBound + M_st) * C1 * Mphi * (gridStep n) ^ 2) * gridStep n := by
          have hnh : (n : ℝ) * gridStep n = 1 := by
            rw [gridStep_def]; exact mul_one_div_cancel hn0
          calc L.derivSBound * C1 * Mphi * (gridStep n) ^ 3 +
                (n : ℝ) * (M_st * C1 * Mphi * (gridStep n) ^ 4)
              = L.derivSBound * C1 * Mphi * (gridStep n) ^ 3 +
                  ((n : ℝ) * gridStep n) * (M_st * C1 * Mphi * (gridStep n) ^ 3) := by ring
            _ = ((L.derivSBound + M_st) * C1 * Mphi * (gridStep n) ^ 2) * gridStep n := by
                  rw [hnh]; ring
  exact (abs_sub_piecewiseLegendreProj_of_cell_lip le_rfl hn hD_w_cont hD_w_lip hx).trans_eq
    (by ring)

/-- $O(h^{r+2})$ projection estimate for $L(I - \pi_n)\phi$ when $r \ge 2$ and
$L \in \mathscr{G}_4(r, 0)$. -/
private lemma abs_sub_proj_ellStar_mul_sub_proj_le {r : ℕ} (hr : 2 ≤ r)
    (L : GreenKernel2D r) {phi : ℝ → ℝ} {Mphi : ℝ} (hphi : ContDiffOn ℝ r phi unitIcc)
    (hMphi : ∀ t ∈ unitIcc, |iteratedDerivWithin r phi unitIcc t| ≤ Mphi) :
    ∃ C ≥ 0, ∀ {n : ℕ}, 0 < n → ∀ x ∈ unitIcc,
      let w_n : ℝ → ℝ := fun t ↦ phi t - piecewiseLegendreProj r n phi t
      let D_w : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, L.toFun s t * w_n t
      |D_w x - piecewiseLegendreProj r n D_w x| ≤ C * Mphi * (gridStep n) ^ (r + 2) := by
  have hMphi_nn : 0 ≤ Mphi := (abs_nonneg _).trans (hMphi 0 ⟨le_rfl, zero_le_one⟩)
  set Cr : ℝ := (1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)
  have hCr_nn : 0 ≤ Cr := by positivity
  set Cint : ℝ := Cr * (Cr * L.derivTBound r + L.derivTBound 1)
  have hCint_nn : 0 ≤ Cint :=
    mul_nonneg hCr_nn (add_nonneg (mul_nonneg hCr_nn (L.derivTBound_nonneg r))
      (L.derivTBound_nonneg 1))
  refine ⟨(1 + (r : ℝ) ^ 2) * Cint, by positivity, fun {n} hn x hx ↦ ?_⟩
  dsimp only
  set w_n : ℝ → ℝ := fun t ↦ phi t - piecewiseLegendreProj r n phi t
  set D_w : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, L.toFun s t * w_n t
  have hDw_bdd : ∀ s ∈ unitIcc, |D_w s| ≤ Cint * Mphi * (gridStep n) ^ (r + 2) := by
    intro s hs
    have h1 := abs_integral_greenKernel_mul_sub_proj_le (by omega : 1 ≤ r) hn L hphi hMphi hs
    have hp_le : (gridStep n) ^ (2 * r) ≤ (gridStep n) ^ (r + 2) :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn) (by omega)
    calc |D_w s|
        ≤ (Cr * Mphi) * ((Cr * L.derivTBound r) * (gridStep n) ^ (2 * r) +
            L.derivTBound 1 * (gridStep n) ^ (r + 2)) := h1
      _ ≤ (Cr * Mphi) * ((Cr * L.derivTBound r) * (gridStep n) ^ (r + 2) +
            L.derivTBound 1 * (gridStep n) ^ (r + 2)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hp_le
              (mul_nonneg hCr_nn (L.derivTBound_nonneg r))) le_rfl)
            (mul_nonneg hCr_nn hMphi_nn)
      _ = Cint * Mphi * (gridStep n) ^ (r + 2) := by dsimp only [Cint]; ring
  calc |D_w x - piecewiseLegendreProj r n D_w x|
      ≤ |D_w x| + |piecewiseLegendreProj r n D_w x| := abs_sub _ _
    _ ≤ Cint * Mphi * (gridStep n) ^ (r + 2) +
          (r : ℝ) ^ 2 * (Cint * Mphi * (gridStep n) ^ (r + 2)) :=
        add_le_add (hDw_bdd x hx) (abs_piecewiseLegendreProj_le r n hDw_bdd hx)
    _ = ((1 + (r : ℝ) ^ 2) * Cint) * Mphi * (gridStep n) ^ (r + 2) := by ring

private lemma prop_3_3_proj_linear_err_partition_aux {d r : ℕ} (hr : 1 ≤ r) (hd : max (r + 1) 2 ≤ d)
    (K : GreenUrysohnKernel d) {phi : ℝ → ℝ} {xS : ℕ → ℝ → ℝ}
    (hphi_cd : ContDiffOn ℝ d phi unitIcc)
    (hne : NotEigenvalueOne
      (K.ellStar (extendUnitIcc d phi) (contDiff_extendUnitIcc d hphi_cd)).toFun)
    (hxS_meas : ∀ n, Measurable (xS n))
    (hxS_bdd_all : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B)
    {CS : ℝ} {N₀ : ℕ} (hCS_nn : 0 ≤ CS) (hN₀ : 0 < N₀)
    (hCS : ∀ n ≥ N₀, ∀ t ∈ unitIcc, |xS n t - phi t| ≤ CS * (gridStep n) ^ min (r + 2) (2 * r)) :
    let φt : ℝ → ℝ := extendUnitIcc d phi
    let hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
    let M : GreenKernel2D r := (resolventGreenKernel (K.ellStar φt hφt_cd) hne).ofLe (by omega)
    ∃ C ≥ 0, ∀ n ≥ N₀, ∀ i ≤ n,
      let xG := piecewiseLegendreProj r n (xS n)
      let Dx : ℝ → ℝ := fun t ↦ urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
      |mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) (gridPt n i)| ≤
        C * (gridStep n) ^ (2 * r + 2) := by
  intro φt hφt_cd M
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hrd : r ≤ d := by omega
  obtain ⟨M0, Mr, hM0_nn, hMr_nn, hphi_bdd, hMr_bdd⟩ := exists_phi_bounds_unitIcc hrd hphi_cd
  set Cφ : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr
  have hCφ_nn : 0 ≤ Cφ := by positivity
  set CM : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * M.derivTBound r
  have hCM_nn : 0 ≤ CM := mul_nonneg (by positivity) (M.derivTBound_nonneg r)
  let L : GreenKernel2D 1 := (K.ellStar φt hφt_cd).ofLe (by omega)
  have hL_eq : ∀ s, ∀ t ∈ unitIcc, L.toFun s t = iteratedDeriv 1 (fun u ↦ K.κ s t u) (phi t) :=
    fun s t ht ↦ by
      have h1 : L.toFun s t = K.du 1 s t (φt t) := rfl
      rw [h1, GreenUrysohnKernel.du_def, hφt_eq t ht]
  have hDx_proj_exists : ∃ CDx ≥ 0, ∀ n ≥ N₀, ∀ x ∈ unitIcc,
      let xG := piecewiseLegendreProj r n (xS n)
      let Dx : ℝ → ℝ := fun t ↦ urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
      |Dx x - piecewiseLegendreProj r n Dx x| ≤ CDx * (gridStep n) ^ (r + 2) := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · have hcont_1 : Continuous (iteratedDeriv 1 φt) :=
        hφt_cd.continuous_iteratedDeriv 1 (by exact_mod_cast (by omega : 1 ≤ d))
      obtain ⟨M1_raw, hM1_raw⟩ :=
        (isCompact_Icc.image_of_continuousOn hcont_1.abs.continuousOn).bddAbove
      set M1 : ℝ := max M1_raw 0
      have hM1_nn : 0 ≤ M1 := le_max_right _ _
      have hM1_bdd : ∀ t ∈ unitIcc, |iteratedDeriv 1 φt t| ≤ M1 := fun t ht ↦
        (hM1_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
      obtain ⟨CK1, hCK1_nn, hCK1⟩ := abs_sub_proj_ellStar_mul_sub_proj_r1_le
        ((K.ellStar φt hφt_cd).ofLe (by omega : 2 ≤ d))
        (hφt_cd.of_le (by exact_mod_cast (by omega : 1 ≤ d))) hM1_bdd
      refine ⟨(1 + (1 : ℝ) ^ 2) * (L.derivSBound * ((1 : ℝ) ^ 2 * CS)) + CK1 * M1,
        add_nonneg (mul_nonneg (by positivity)
          (mul_nonneg L.derivSBound_nonneg (by positivity))) (mul_nonneg hCK1_nn hM1_nn),
        fun n hn x hx ↦ ?_⟩
      have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
      dsimp only
      set xG : ℝ → ℝ := piecewiseLegendreProj 1 n (xS n)
      let u_n : ℝ → ℝ := piecewiseLegendreProj 1 n (fun u ↦ xS n u - phi u)
      let w_n : ℝ → ℝ := fun u ↦ φt u - piecewiseLegendreProj 1 n φt u
      obtain ⟨Bn, hBn⟩ := hxS_bdd_all n
      have hxS_int : IntervalIntegrable (xS n) volume 0 1 :=
        intervalIntegrable_of_measurable_bounded (hxS_meas n) fun u hu ↦ by
          rw [uIcc_of_le zero_le_one] at hu; exact hBn u hu
      have hphi_int : IntervalIntegrable phi volume 0 1 :=
        hphi_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one
      have hu_bdd : ∀ u ∈ unitIcc, |u_n u| ≤ (1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2 := fun u hu ↦
        (abs_piecewiseLegendreProj_le 1 n (fun v hv ↦ by simpa using hCS n hn v hv) hu).trans_eq
          (by ring)
      have hw_bdd : ∀ u ∈ unitIcc, |w_n u| ≤ Cφ * gridStep n := fun u hu ↦ by
        simpa only [pow_one] using abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl 1) hn_pos
          (hφt_cd.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ d))) hMr_bdd hu
      let D_u : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..1, L.toFun s u * u_n u
      let D_w : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..1, L.toFun s u * w_n u
      have hDx_eq : ∀ s ∈ unitIcc,
          urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) s = D_u s - D_w s := fun s hs ↦ by
        dsimp only [D_u, D_w]; rw [urysohnDeriv1_apply]
        have hi1 : IntervalIntegrable (fun u ↦ L.toFun s u * u_n u) volume 0 1 :=
          intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
            (L.continuousOn_slice_right hs)
            (measurable_piecewiseLegendreProj 1 n _) hu_bdd
        have hi2 : IntervalIntegrable (fun u ↦ L.toFun s u * w_n u) volume 0 1 :=
          intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
            (L.continuousOn_slice_right hs)
            (hφt_cd.continuous.measurable.sub (measurable_piecewiseLegendreProj 1 n _)) hw_bdd
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le zero_le_one] at hu
        have hcongr : piecewiseLegendreProj 1 n phi u = piecewiseLegendreProj 1 n φt u :=
          piecewiseLegendreProj_congr 1 n (fun v hv ↦ (hφt_eq v hv).symm) u
        rw [hL_eq s u hu, galerkin_sub_eq hxS_int hphi_int u]
        dsimp only [u_n, w_n]; rw [← hφt_eq u hu, hcongr]; ring
      have hD_u_int : IntervalIntegrable D_u volume 0 1 :=
        (L.continuousOn_integral_mul (measurable_piecewiseLegendreProj 1 n _)
          hu_bdd).intervalIntegrable_of_Icc zero_le_one
      have hD_w_int : IntervalIntegrable D_w volume 0 1 :=
        (L.continuousOn_integral_mul
          (hφt_cd.continuous.measurable.sub (measurable_piecewiseLegendreProj 1 n _))
          hw_bdd).intervalIntegrable_of_Icc zero_le_one
      rw [hDx_eq x hx, piecewiseLegendreProj_congr 1 n hDx_eq x,
        piecewiseLegendreProj_sub 1 n hD_u_int hD_w_int x,
        show (D_u x - D_w x) - (piecewiseLegendreProj 1 n D_u x - piecewiseLegendreProj 1 n D_w x) =
          (D_u x - piecewiseLegendreProj 1 n D_u x) -
            (D_w x - piecewiseLegendreProj 1 n D_w x) by ring]
      have h1 : |D_u x - piecewiseLegendreProj 1 n D_u x| ≤
          (1 + (1 : ℝ) ^ 2) * (L.derivSBound * ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2)) *
            gridStep n := by
        dsimp only [D_u, u_n]
        simpa only [Nat.cast_one] using
          abs_sub_piecewiseLegendreProj_le_of_deriv_bound le_rfl hn_pos
            (mul_nonneg L.derivSBound_nonneg (by positivity))
            (L.continuousOn_integral_mul (measurable_piecewiseLegendreProj 1 n _) hu_bdd)
            (fun s hs ↦ (L.hasDerivAt_integral_mul le_rfl
              (measurable_piecewiseLegendreProj 1 n _) hu_bdd hs).differentiableAt)
            (fun s hs ↦ L.abs_deriv_integral_mul_le le_rfl
              (measurable_piecewiseLegendreProj 1 n _) hu_bdd hs) hx
      have h2 : |D_w x - piecewiseLegendreProj 1 n D_w x| ≤ CK1 * M1 * (gridStep n) ^ (1 + 2) :=
        hCK1 hn_pos x hx
      calc |(D_u x - piecewiseLegendreProj 1 n D_u x) - (D_w x - piecewiseLegendreProj 1 n D_w x)|
          ≤ |D_u x - piecewiseLegendreProj 1 n D_u x| +
              |D_w x - piecewiseLegendreProj 1 n D_w x| := abs_sub _ _
        _ ≤ (1 + (1 : ℝ) ^ 2) * (L.derivSBound * ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2)) *
              gridStep n + CK1 * M1 * (gridStep n) ^ (1 + 2) := add_le_add h1 h2
        _ = ((1 + (1 : ℝ) ^ 2) * (L.derivSBound * ((1 : ℝ) ^ 2 * CS)) + CK1 * M1) *
              (gridStep n) ^ (1 + 2) := by ring
    · obtain ⟨CKr, hCKr_nn, hCKr⟩ := abs_sub_proj_ellStar_mul_sub_proj_le
        (by omega : 2 ≤ r) ((K.ellStar φt hφt_cd).ofLe (by omega : r ≤ d))
        (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd
      refine ⟨(1 + (r : ℝ) ^ 2) * (L.supBound * ((r : ℝ) ^ 2 * CS)) + CKr * Mr,
        add_nonneg (mul_nonneg (by positivity)
          (mul_nonneg L.supBound_nonneg (by positivity))) (mul_nonneg hCKr_nn hMr_nn),
        fun n hn x hx ↦ ?_⟩
      have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
      dsimp only
      set xG : ℝ → ℝ := piecewiseLegendreProj r n (xS n)
      let u_n : ℝ → ℝ := piecewiseLegendreProj r n (fun u ↦ xS n u - phi u)
      let w_n : ℝ → ℝ := fun u ↦ φt u - piecewiseLegendreProj r n φt u
      obtain ⟨Bn, hBn⟩ := hxS_bdd_all n
      have hxS_int : IntervalIntegrable (xS n) volume 0 1 :=
        intervalIntegrable_of_measurable_bounded (hxS_meas n) fun u hu ↦ by
          rw [uIcc_of_le zero_le_one] at hu; exact hBn u hu
      have hphi_int : IntervalIntegrable phi volume 0 1 :=
        hphi_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one
      have hmin_eq : min (r + 2) (2 * r) = r + 2 := by omega
      have hu_bdd : ∀ u ∈ unitIcc, |u_n u| ≤ (r : ℝ) ^ 2 * CS * (gridStep n) ^ (r + 2) :=
        fun u hu ↦
          (abs_piecewiseLegendreProj_le r n (fun v hv ↦ by simpa [hmin_eq] using hCS n hn v hv)
            hu).trans_eq (by ring)
      have hw_bdd : ∀ u ∈ unitIcc, |w_n u| ≤ Cφ * (gridStep n) ^ r := fun u hu ↦
        abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl r) hn_pos
          (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd hu
      let D_u : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..1, L.toFun s u * u_n u
      let D_w : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..1, L.toFun s u * w_n u
      have hDx_eq : ∀ s ∈ unitIcc,
          urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) s = D_u s - D_w s := fun s hs ↦ by
        dsimp only [D_u, D_w]; rw [urysohnDeriv1_apply]
        have hi1 : IntervalIntegrable (fun u ↦ L.toFun s u * u_n u) volume 0 1 :=
          intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
            (L.continuousOn_slice_right hs)
            (measurable_piecewiseLegendreProj r n _) hu_bdd
        have hi2 : IntervalIntegrable (fun u ↦ L.toFun s u * w_n u) volume 0 1 :=
          intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
            (L.continuousOn_slice_right hs)
            (hφt_cd.continuous.measurable.sub (measurable_piecewiseLegendreProj r n _)) hw_bdd
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le zero_le_one] at hu
        have hcongr : piecewiseLegendreProj r n phi u = piecewiseLegendreProj r n φt u :=
          piecewiseLegendreProj_congr r n (fun v hv ↦ (hφt_eq v hv).symm) u
        rw [hL_eq s u hu, galerkin_sub_eq hxS_int hphi_int u]
        dsimp only [u_n, w_n]; rw [← hφt_eq u hu, hcongr]; ring
      have hD_u_int : IntervalIntegrable D_u volume 0 1 :=
        (L.continuousOn_integral_mul (measurable_piecewiseLegendreProj r n _)
          hu_bdd).intervalIntegrable_of_Icc zero_le_one
      have hD_w_int : IntervalIntegrable D_w volume 0 1 :=
        (L.continuousOn_integral_mul
          (hφt_cd.continuous.measurable.sub (measurable_piecewiseLegendreProj r n _))
          hw_bdd).intervalIntegrable_of_Icc zero_le_one
      rw [hDx_eq x hx, piecewiseLegendreProj_congr r n hDx_eq x,
        piecewiseLegendreProj_sub r n hD_u_int hD_w_int x,
        show (D_u x - D_w x) - (piecewiseLegendreProj r n D_u x - piecewiseLegendreProj r n D_w x) =
          (D_u x - piecewiseLegendreProj r n D_u x) -
            (D_w x - piecewiseLegendreProj r n D_w x) by ring]
      have hDu_bdd : ∀ s ∈ unitIcc,
          |D_u s| ≤ L.supBound * ((r : ℝ) ^ 2 * CS) * (gridStep n) ^ (r + 2) := fun s hs ↦ by
        dsimp only [D_u]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u ↦ L.toFun s u * u_n u) (a := 0) (b := 1)
          (C := L.supBound * ((r : ℝ) ^ 2 * CS) * (gridStep n) ^ (r + 2)) fun u hu ↦ by
            rw [uIoc_of_le zero_le_one] at hu
            have hu' := Ioc_subset_Icc_self hu
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (L.abs_toFun_le_supBound hs hu') (hu_bdd u hu') (abs_nonneg _)
              L.supBound_nonneg).trans_eq (by ring)
        simpa [Real.norm_eq_abs] using hbd
      have h1 : |D_u x - piecewiseLegendreProj r n D_u x| ≤
          (1 + (r : ℝ) ^ 2) * (L.supBound * ((r : ℝ) ^ 2 * CS)) * (gridStep n) ^ (r + 2) := by
        calc |D_u x - piecewiseLegendreProj r n D_u x|
            ≤ |D_u x| + |piecewiseLegendreProj r n D_u x| := abs_sub _ _
          _ ≤ L.supBound * ((r : ℝ) ^ 2 * CS) * (gridStep n) ^ (r + 2) +
                (r : ℝ) ^ 2 * (L.supBound * ((r : ℝ) ^ 2 * CS) * (gridStep n) ^ (r + 2)) :=
              add_le_add (hDu_bdd x hx) (abs_piecewiseLegendreProj_le r n hDu_bdd hx)
          _ = (1 + (r : ℝ) ^ 2) * (L.supBound * ((r : ℝ) ^ 2 * CS)) * (gridStep n) ^ (r + 2) := by
              ring
      have h2 : |D_w x - piecewiseLegendreProj r n D_w x| ≤ CKr * Mr * (gridStep n) ^ (r + 2) :=
        hCKr hn_pos x hx
      calc |(D_u x - piecewiseLegendreProj r n D_u x) - (D_w x - piecewiseLegendreProj r n D_w x)|
          ≤ |D_u x - piecewiseLegendreProj r n D_u x| +
              |D_w x - piecewiseLegendreProj r n D_w x| := abs_sub _ _
        _ ≤ (1 + (r : ℝ) ^ 2) * (L.supBound * ((r : ℝ) ^ 2 * CS)) * (gridStep n) ^ (r + 2) +
              CKr * Mr * (gridStep n) ^ (r + 2) := add_le_add h1 h2
        _ = ((1 + (r : ℝ) ^ 2) * (L.supBound * ((r : ℝ) ^ 2 * CS)) + CKr * Mr) *
              (gridStep n) ^ (r + 2) := by ring
  obtain ⟨CDx, hCDx_nn, hCDx⟩ := hDx_proj_exists
  refine ⟨CM * CDx, mul_nonneg hCM_nn hCDx_nn, fun n hn i hi ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
  dsimp only
  set xG : ℝ → ℝ := piecewiseLegendreProj r n (xS n)
  let Dx : ℝ → ℝ := fun t ↦ urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
  have hxG_sub_const : ∀ u ∈ unitIcc, |xG u - phi u| ≤ (r : ℝ) ^ 2 * CS + Cφ := fun u hu ↦ by
    obtain ⟨Bn, hBn⟩ := hxS_bdd_all n
    have hxS_int : IntervalIntegrable (xS n) volume 0 1 :=
      intervalIntegrable_of_measurable_bounded (hxS_meas n) fun v hv ↦ by
        rw [uIcc_of_le zero_le_one] at hv; exact hBn v hv
    have hphi_int : IntervalIntegrable phi volume 0 1 :=
      hphi_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [galerkin_sub_eq hxS_int hphi_int u]
    have h1 := abs_piecewiseLegendreProj_le r n (hCS n hn) hu
    have hp1 : (gridStep n) ^ min (r + 2) (2 * r) ≤ 1 :=
      pow_le_one₀ (gridStep_nonneg n) (gridStep_le_one hn_pos)
    have h2 : |phi u - piecewiseLegendreProj r n phi u| ≤ Cφ := by
      have hcongr : piecewiseLegendreProj r n phi u = piecewiseLegendreProj r n φt u :=
        piecewiseLegendreProj_congr r n (fun v hv ↦ (hφt_eq v hv).symm) u
      rw [← hφt_eq u hu, hcongr]
      exact (abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl r) hn_pos
        (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd hu).trans
        (mul_le_of_le_one_right hCφ_nn
          (pow_le_one₀ (gridStep_nonneg n) (gridStep_le_one hn_pos)))
    calc |piecewiseLegendreProj r n (fun v ↦ xS n v - phi v) u -
            (phi u - piecewiseLegendreProj r n phi u)|
        ≤ |piecewiseLegendreProj r n (fun v ↦ xS n v - phi v) u| +
            |phi u - piecewiseLegendreProj r n phi u| := abs_sub _ _
      _ ≤ (r : ℝ) ^ 2 * CS + Cφ :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right hCS_nn hp1) (sq_nonneg _))) h2
  have hDx_cont : ContinuousOn Dx unitIcc := by
    have hxG_meas := measurable_piecewiseLegendreProj r n (xS n)
    have hphi_meas := measurable_indicator_of_continuousOn hphi_cd.continuousOn
    refine (L.continuousOn_integral_mul (hxG_meas.sub hphi_meas) fun u hu ↦ by
      rw [Pi.sub_apply, Set.indicator_of_mem (s := unitIcc) hu]; exact hxG_sub_const u hu).congr
        fun x _ ↦ ?_
    dsimp only [Dx]; rw [urysohnDeriv1_apply]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [hL_eq x u hu, Pi.sub_apply, Set.indicator_of_mem (s := unitIcc) hu]
  have hDx_bdd : ∀ x ∈ unitIcc, |Dx x| ≤ L.supBound * ((r : ℝ) ^ 2 * CS + Cφ) := fun x hx ↦ by
    dsimp only [Dx]; rw [urysohnDeriv1_apply]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u ↦ iteratedDeriv 1 (fun v ↦ K.κ x u v) (phi u) * (xG u - phi u)) (a := 0) (b := 1)
      (C := L.supBound * ((r : ℝ) ^ 2 * CS + Cφ)) fun u hu ↦ by
        rw [uIoc_of_le zero_le_one] at hu
        have hu' := Ioc_subset_Icc_self hu
        rw [Real.norm_eq_abs, abs_mul, ← hL_eq x u hu']
        exact mul_le_mul (L.abs_toFun_le_supBound hx hu') (hxG_sub_const u hu') (abs_nonneg _)
          L.supBound_nonneg
    simpa [Real.norm_eq_abs] using hbd
  rw [mOp_def, integral_mul_sub_piecewiseLegendreProj_eq_of_continuousOn r hn_pos
    (M.continuousOn_slice_right (gridPt_mem_unitIcc hi)) hDx_cont
    (fun t ht ↦ M.abs_toFun_le_supBound (gridPt_mem_unitIcc hi) ht) hDx_bdd]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ (M.toFun (gridPt n i) t -
      piecewiseLegendreProj r n (fun u ↦ M.toFun (gridPt n i) u) t) *
      (Dx t - piecewiseLegendreProj r n Dx t)) (a := 0) (b := 1)
    (C := CM * CDx * (gridStep n) ^ (2 * r + 2)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      have hM_sl := abs_greenKernel_slice_sub_proj_le hr hn_pos hi M ht'
      have hD_sl := hCDx n hn t ht'
      calc |M.toFun (gridPt n i) t -
              piecewiseLegendreProj r n (fun u ↦ M.toFun (gridPt n i) u) t| *
            |Dx t - piecewiseLegendreProj r n Dx t|
          ≤ (CM * (gridStep n) ^ r) * (CDx * (gridStep n) ^ (r + 2)) :=
            mul_le_mul hM_sl hD_sl (abs_nonneg _)
              (mul_nonneg hCM_nn (pow_nonneg (gridStep_nonneg n) r))
        _ = CM * CDx * ((gridStep n) ^ r * (gridStep n) ^ (r + 2)) := by ring
        _ = CM * CDx * (gridStep n) ^ (2 * r + 2) := by
              rw [← pow_add, show r + (r + 2) = 2 * r + 2 by omega]
  simpa [Real.norm_eq_abs] using hbd

/-- **Proposition 3.3 (`prop:3` of Section 3)**:
for $r \ge 1$, $d \ge \max(r + 1, 2)$, $f \in C^d([0, 1])$, and any partition point
$t_i = i/n$ ($0 \le i \le n$),
$$\Bigl|\mathcal{M}(I - \pi_n)\mathcal{K}'(\varphi)(x_n^G - \varphi)(t_i)\Bigr| \le
  C\,h^{2r+2}.$$ -/
theorem prop_3_3_proj_linear_err_partition {d r : ℕ} (hr : 1 ≤ r) (hd : max (r + 1) 2 ≤ d)
    (K : GreenUrysohnKernel d) {f phi : ℝ → ℝ} {xS : ℕ → ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ d f unitIcc)
    (hphi_meas : Measurable phi)
    (hphi_bdd : ∃ B, ∀ t ∈ unitIcc, |phi t| ≤ B)
    (hne : NotEigenvalueOne (fun s t ↦ K.ell s t (phi t)))
    (hsol_phi : IsUrysohnSolution K.κ f phi)
    (hxS_meas : ∀ n, Measurable (xS n))
    (hxS_bdd_all : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B)
    (hsol_xS : ∃ N_sol > 0, ∀ n ≥ N_sol, IsIteratedGalerkinSolution K.κ r n f (xS n))
    (hxS_conv : Tendsto (fun n ↦ supNormIcc (fun t ↦ xS n t - phi t)) atTop (nhds 0)) :
    let hphi_cd := contDiffOn_of_isUrysohnSolution K hf_cd hphi_meas hphi_bdd hsol_phi
    let φt : ℝ → ℝ := extendUnitIcc d phi
    let hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
    let hne' := notEigenvalueOne_ellStar_extendUnitIcc K hphi_cd hne
    let M : GreenKernel2D r := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ i ≤ n,
      let xG := piecewiseLegendreProj r n (xS n)
      let Dx : ℝ → ℝ := fun t ↦ urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
      |mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) (gridPt n i)| ≤
        C * (gridStep n) ^ (2 * r + 2) := by
  intro hphi_cd φt hφt_cd hne' M
  obtain ⟨CS, N₀, hCS_nn, hN₀, hCS⟩ := iteratedGalerkin_supNorm_bound hr (by omega) K hf_cd
    hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  obtain ⟨C, hC_nn, hC⟩ := prop_3_3_proj_linear_err_partition_aux hr hd K hphi_cd hne'
    hxS_meas hxS_bdd_all hCS_nn hN₀ hCS
  exact ⟨C, N₀, hC_nn, hN₀, hC⟩

/-! ### 4. Main Asymptotic Expansion (Theorem 3.4) and Richardson Extrapolation (Eq. (3.17)) -/

/-- Exact leading coefficient $\zeta_{2r}(s) = (\mathcal{A}_{2r}\varphi)(s) -
\frac{1}{2}\mathcal{V}_1(\varphi)(s)$ in the asymptotic expansion
$x_n^S(t_i) - \varphi(t_i) = -\zeta_{2r}(t_i)\,h^{2r} + O(h^{2r+2})$ (Theorem 3.4). -/
@[expose] def zeta2r {d₁ d₂ : ℕ} (r : ℕ) (M : GreenKernel2D d₁) (W₂ : GreenKernel2D d₂)
    (phi : ℝ → ℝ) (s : ℝ) : ℝ :=
  coeffA2r r M phi s - (1 / 2 : ℝ) * coeffV1 r W₂.toFun phi s

lemma zeta2r_def {d₁ d₂ : ℕ} (r : ℕ) (M : GreenKernel2D d₁) (W₂ : GreenKernel2D d₂)
    (phi : ℝ → ℝ) (s : ℝ) :
    zeta2r r M W₂ phi s = coeffA2r r M phi s - (1 / 2 : ℝ) * coeffV1 r W₂.toFun phi s := rfl

/-- Uniform $h$-independent bound on $\zeta_{2r}(s)$ on $[0, 1]$ (`thm:1`, `main.tex:893`). -/
theorem exists_bound_zeta2r {d₁ d₂ d₃ r : ℕ} (hr : 1 ≤ r) (hd₁ : 2 * r ≤ d₁) (hd₃ : 2 * r ≤ d₃)
    (M : GreenKernel2D d₁) (W₂ : GreenKernel2D d₂) {phi : ℝ → ℝ} (hphi : ContDiff ℝ d₃ phi) :
    ∃ C_zeta ≥ 0, ∀ s ∈ unitIcc, |zeta2r r M W₂ phi s| ≤ C_zeta := by
  have hcont_r : Continuous (iteratedDeriv r phi) :=
    hphi.continuous_iteratedDeriv r (by exact_mod_cast (by omega : r ≤ d₃))
  obtain ⟨Mr_raw, hMr_raw⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont_r.abs.continuousOn).bddAbove
  set Mr : ℝ := max Mr_raw 0
  have hMr_nn : 0 ≤ Mr := le_max_right _ _
  have hMr_bdd : ∀ t ∈ unitIcc, |iteratedDeriv r phi t| ≤ Mr := fun t ht ↦
    (hMr_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M2r_raw, hM2r_raw⟩ := (isCompact_Icc.image_of_continuousOn
    (hphi.continuous_iteratedDeriv (2 * r) (by exact_mod_cast hd₃)).abs.continuousOn).bddAbove
  set M2r : ℝ := max M2r_raw 0
  have hM2r_nn : 0 ≤ M2r := le_max_right _ _
  have hM2r_bdd : ∀ t ∈ unitIcc, |iteratedDeriv (2 * r) phi t| ≤ M2r := fun t ht ↦
    (hM2r_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hB_exists : ∀ p ∈ Finset.Icc 1 (2 * r - 1),
      ∃ B ≥ 0, ∀ s ∈ unitIcc, ∀ t ∈ unitIcc,
        |iteratedDeriv (2 * r - p - 1) (fun u ↦ M.lower s u * iteratedDeriv p phi u) t| ≤ B ∧
        |iteratedDeriv (2 * r - p - 1) (fun u ↦ M.upper s u * iteratedDeriv p phi u) t| ≤ B := by
    intro p hp
    have hp_le := (Finset.mem_Icc.mp hp).2
    let k : ℕ := 2 * r - p - 1
    let F₁ : ℝ × ℝ → ℝ := fun q ↦ M.lower q.1 q.2 * iteratedDeriv p phi q.2
    let F₂ : ℝ × ℝ → ℝ := fun q ↦ M.upper q.1 q.2 * iteratedDeriv p phi q.2
    have hphi_p : ContDiff ℝ (k : WithTop ℕ∞) (iteratedDeriv p phi) :=
      contDiff_iteratedDeriv_of_add (hphi.of_le (by norm_cast; omega))
    have hF₁ : ContDiff ℝ (k : ℕ∞) F₁ :=
      (M.contDiff_lower.of_le (Nat.cast_le.mpr (by omega : k ≤ d₁))).mul
        (hphi_p.comp contDiff_snd)
    have hF₂ : ContDiff ℝ (k : ℕ∞) F₂ :=
      (M.contDiff_upper.of_le (Nat.cast_le.mpr (by omega : k ≤ d₁))).mul
        (hphi_p.comp contDiff_snd)
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_iteratedDeriv_prod (le_refl k) hF₁
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_bound_iteratedDeriv_prod (le_refl k) hF₂
    refine ⟨max B₁ B₂, le_max_of_le_left hB₁_nn, fun s hs t ht ↦
      ⟨(hB₁ s hs t ht).trans (le_max_left _ _), (hB₂ s hs t ht).trans (le_max_right _ _)⟩⟩
  choose B hB_nn hB using hB_exists
  set C_chi : ℝ := |∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 2|
  set C_A : ℝ := |bernoulliKernelCoeff r (2 * r) (2 * r)| * (M.supBound * M2r) +
    ∑ p ∈ (Finset.Icc 1 (2 * r - 1)).attach, |bernoulliKernelCoeff r (2 * r) p.1| * (4 * B p.1 p.2)
  set C_V : ℝ := C_chi * (W₂.supBound * Mr ^ 2)
  have hCA_nn : 0 ≤ C_A := add_nonneg
    (mul_nonneg (abs_nonneg _) (mul_nonneg M.supBound_nonneg hM2r_nn))
    (Finset.sum_nonneg fun p _ ↦
      mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (hB_nn p.1 p.2)))
  have hCV_nn : 0 ≤ C_V := mul_nonneg (abs_nonneg _)
    (mul_nonneg W₂.supBound_nonneg (sq_nonneg Mr))
  refine ⟨C_A + (1 / 2 : ℝ) * C_V, by positivity, fun s hs ↦ ?_⟩
  have hA_le : |coeffA2r r M phi s| ≤ C_A := by
    rw [coeffA2r_def, abs_neg]
    have hint_le : |∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv (2 * r) phi t| ≤
        M.supBound * M2r := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ M.toFun s t * iteratedDeriv (2 * r) phi t) (a := 0) (b := 1)
        (C := M.supBound * M2r) fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht
          have ht' := Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (M.abs_toFun_le_supBound hs ht') (hM2r_bdd t ht') (abs_nonneg _)
            M.supBound_nonneg
      simpa [Real.norm_eq_abs] using hbd
    have hsum_le : |∑ p ∈ Finset.Icc 1 (2 * r - 1), bernoulliKernelCoeff r (2 * r) p *
          ((iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) 1 -
              iteratedDeriv (2 * r - p - 1) (fun t ↦ M.lower s t * iteratedDeriv p phi t) 0) -
            (iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) s -
              iteratedDeriv (2 * r - p - 1) (fun t ↦ M.lower s t * iteratedDeriv p phi t) s))| ≤
        ∑ p ∈ (Finset.Icc 1 (2 * r - 1)).attach,
          |bernoulliKernelCoeff r (2 * r) p.1| * (4 * B p.1 p.2) := by
      rw [← Finset.sum_attach (Finset.Icc 1 (2 * r - 1))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := (hB p.1 p.2 s hs 1 ⟨zero_le_one, le_rfl⟩).2
      have h2 := (hB p.1 p.2 s hs 0 ⟨le_rfl, zero_le_one⟩).1
      have h3 := (hB p.1 p.2 s hs s hs).2
      have h4 := (hB p.1 p.2 s hs s hs).1
      set u1 := iteratedDeriv (2 * r - p.1 - 1) (fun t ↦ M.upper s t * iteratedDeriv p.1 phi t) 1
      set l0 := iteratedDeriv (2 * r - p.1 - 1) (fun t ↦ M.lower s t * iteratedDeriv p.1 phi t) 0
      set us := iteratedDeriv (2 * r - p.1 - 1) (fun t ↦ M.upper s t * iteratedDeriv p.1 phi t) s
      set ls := iteratedDeriv (2 * r - p.1 - 1) (fun t ↦ M.lower s t * iteratedDeriv p.1 phi t) s
      calc |(u1 - l0) - (us - ls)|
          ≤ |u1 - l0| + |us - ls| := abs_sub _ _
        _ ≤ (|u1| + |l0|) + (|us| + |ls|) := add_le_add (abs_sub _ _) (abs_sub _ _)
        _ ≤ B p.1 p.2 + B p.1 p.2 + (B p.1 p.2 + B p.1 p.2) := by linarith
        _ = 4 * B p.1 p.2 := by ring
    calc |bernoulliKernelCoeff r (2 * r) (2 * r) *
            (∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv (2 * r) phi t) +
          ∑ p ∈ Finset.Icc 1 (2 * r - 1), bernoulliKernelCoeff r (2 * r) p *
            ((iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) 1 -
                iteratedDeriv (2 * r - p - 1) (fun t ↦ M.lower s t * iteratedDeriv p phi t) 0) -
              (iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) s -
                iteratedDeriv (2 * r - p - 1) (fun t ↦ M.lower s t * iteratedDeriv p phi t) s))|
        ≤ |bernoulliKernelCoeff r (2 * r) (2 * r)| *
            |∫ t in (0 : ℝ)..1, M.toFun s t * iteratedDeriv (2 * r) phi t| +
          |∑ p ∈ Finset.Icc 1 (2 * r - 1), bernoulliKernelCoeff r (2 * r) p *
            ((iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) 1 -
                iteratedDeriv (2 * r - p - 1) (fun t ↦ M.lower s t * iteratedDeriv p phi t) 0) -
              (iteratedDeriv (2 * r - p - 1) (fun t ↦ M.upper s t * iteratedDeriv p phi t) s -
                iteratedDeriv (2 * r - p - 1)
                  (fun t ↦ M.lower s t * iteratedDeriv p phi t) s))| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |bernoulliKernelCoeff r (2 * r) (2 * r)| * (M.supBound * M2r) +
            ∑ p ∈ (Finset.Icc 1 (2 * r - 1)).attach,
              |bernoulliKernelCoeff r (2 * r) p.1| * (4 * B p.1 p.2) :=
          add_le_add (mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)) hsum_le
  have hV_le : |coeffV1 r W₂.toFun phi s| ≤ C_V := by
    rw [coeffV1_def, abs_mul]
    have hint_le : |∫ t in (0 : ℝ)..1, W₂.toFun s t * (iteratedDeriv r phi t) ^ 2| ≤
        W₂.supBound * Mr ^ 2 := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ W₂.toFun s t * (iteratedDeriv r phi t) ^ 2) (a := 0) (b := 1)
        (C := W₂.supBound * Mr ^ 2) fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht
          have ht' := Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_mul (W₂.abs_toFun_le_supBound hs ht')
            (pow_le_pow_left₀ (abs_nonneg _) (hMr_bdd t ht') 2) (sq_nonneg _) W₂.supBound_nonneg
      simpa [Real.norm_eq_abs] using hbd
    exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
  rw [zeta2r_def]
  calc |coeffA2r r M phi s - (1 / 2 : ℝ) * coeffV1 r W₂.toFun phi s|
      ≤ |coeffA2r r M phi s| + |(1 / 2 : ℝ) * coeffV1 r W₂.toFun phi s| := abs_sub _ _
    _ = |coeffA2r r M phi s| + (1 / 2 : ℝ) * |coeffV1 r W₂.toFun phi s| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ C_A + (1 / 2 : ℝ) * C_V := add_le_add hA_le (mul_le_mul_of_nonneg_left hV_le (by norm_num))

/-- **Main Theorem 3.4 (Section 3)**:
for $r \ge 1$, $d \ge 2r + 2$, $f \in C^d([0, 1])$, $\kappa \in \mathscr{G}_4(d, 0)$,
$\varphi \in L^\infty([0, 1])$ solving $\varphi - \mathcal{K}(\varphi) = f$ with $1$ not an
eigenvalue of $\mathcal{K}'(\varphi)$, and $x_n^S \in L^\infty([0, 1])$ eventually solving the
iterated Galerkin equation $x_n^S - \mathcal{K}(\pi_n x_n^S) = f$ with
$\|x_n^S - \varphi\|_\infty \to 0$, at every partition point $t_i = i/n$ ($0 \le i \le n$),
$$x_n^S(t_i) - \varphi(t_i) = -\zeta_{2r}(t_i)\,h^{2r} + O(h^{2r+2}),$$
where $\zeta_{2r} = \mathcal{A}_{2r}\varphi - \frac{1}{2}\mathcal{V}_1(\varphi)$ is bounded
independently of $h$. -/
theorem thm_3_4_iterated_galerkin_asymptotic_expansion {d r : ℕ} (hr : 1 ≤ r) (hd : 2 * r + 2 ≤ d)
    (K : GreenUrysohnKernel d) {f phi : ℝ → ℝ} {xS : ℕ → ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ d f unitIcc)
    (hphi_meas : Measurable phi)
    (hphi_bdd : ∃ B, ∀ t ∈ unitIcc, |phi t| ≤ B)
    (hne : NotEigenvalueOne (fun s t ↦ K.ell s t (phi t)))
    (hsol_phi : IsUrysohnSolution K.κ f phi)
    (hxS_meas : ∀ n, Measurable (xS n))
    (hxS_bdd_all : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B)
    (hsol_xS : ∃ N_sol > 0, ∀ n ≥ N_sol, IsIteratedGalerkinSolution K.κ r n f (xS n))
    (hxS_conv : Tendsto (fun n ↦ supNormIcc (fun t ↦ xS n t - phi t)) atTop (nhds 0)) :
    let hphi_cd := contDiffOn_of_isUrysohnSolution K hf_cd hphi_meas hphi_bdd hsol_phi
    let φt : ℝ → ℝ := extendUnitIcc d phi
    let hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
    let hne' := notEigenvalueOne_ellStar_extendUnitIcc K hphi_cd hne
    let M : GreenKernel2D (2 * r + 2) :=
      (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
    let M2 : GreenKernel2D 2 :=
      (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
    let Q2 : GreenKernel2D 2 := (K.qStar φt hφt_cd).ofLe (by omega : 2 ≤ d)
    let W₂ : GreenKernel2D 2 := composedGreenKernel M2 Q2
    (∃ C_zeta ≥ 0, ∀ s ∈ unitIcc, |zeta2r r M W₂ φt s| ≤ C_zeta) ∧
    (∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ i ≤ n,
      |xS n (gridPt n i) - phi (gridPt n i) -
        (-zeta2r r M W₂ φt (gridPt n i) * (gridStep n) ^ (2 * r))| ≤
      C * (gridStep n) ^ (2 * r + 2)) := by
  intro hphi_cd φt hφt_cd hne' M M2 Q2 W₂
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  refine ⟨exists_bound_zeta2r hr (by omega) (by omega) M W₂ hφt_cd, ?_⟩
  obtain ⟨N_sol, hN_sol, hxS_sol⟩ := hsol_xS
  obtain ⟨C1, N1, hC1_nn, hN1_pos, hC1⟩ := prop_3_1_nonlinear_taylor_expansion hr (by omega) K
    hf_cd hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all ⟨N_sol, hN_sol, hxS_sol⟩ hxS_conv
  obtain ⟨C2, N2, hC2_nn, hN2_pos, hC2⟩ := prop_3_2_proj_nonlinear_rem_partition hr (by omega) K
    hf_cd hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all ⟨N_sol, hN_sol, hxS_sol⟩ hxS_conv
  obtain ⟨C3, N3, hC3_nn, hN3_pos, hC3⟩ := prop_3_3_proj_linear_err_partition hr (by omega) K
    hf_cd hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all ⟨N_sol, hN_sol, hxS_sol⟩ hxS_conv
  obtain ⟨C4, hC4_nn, hC4⟩ := asymptotic_M_sub_proj_partition hr M
    (hφt_cd.of_le (by exact_mod_cast hd))
  dsimp only at hC1 hC2 hC3
  have hsol_φt : IsUrysohnSolution K.κ f φt := by
    intro s hs
    have hK_eq : urysohnOp K.κ φt s = urysohnOp K.κ phi s := by
      rw [urysohnOp_apply, urysohnOp_apply]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht; rw [hφt_eq t ht]
    rw [hφt_eq s hs, hK_eq]; exact hsol_phi s hs
  obtain ⟨M0, hM0⟩ :=
    (isCompact_Icc.image_of_continuousOn hφt_cd.continuous.abs.continuousOn).bddAbove
  refine ⟨C1 + C2 + C3 + C4, max (max (max N_sol N1) N2) N3, by positivity, by omega,
    fun n hn i hi ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_sol : N_sol ≤ n := by omega
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hn3 : N3 ≤ n := by omega
  set s : ℝ := gridPt n i
  have hs : s ∈ unitIcc := gridPt_mem_unitIcc hi
  obtain ⟨Bn, hBn⟩ := hxS_bdd_all n
  let R : ℝ := max (max Bn M0) 0
  have hxS_R : ∀ t ∈ unitIcc, |xS n t| ≤ R := fun t ht ↦
    (hBn t ht).trans ((le_max_left Bn M0).trans (le_max_left (max Bn M0) 0))
  have hφt_R : ∀ t ∈ unitIcc, |φt t| ≤ R := fun t ht ↦
    (hM0 ⟨t, ht, rfl⟩).trans ((le_max_right Bn M0).trans (le_max_left (max Bn M0) 0))
  have hid := iteratedGalerkin_error_identity hr (by omega : 1 ≤ d) hn_pos K hφt_cd hne'
    (hxS_meas n) hxS_R hφt_R hsol_φt (hxS_sol n hn_sol) hs
  dsimp only at hid
  set xG : ℝ → ℝ := piecewiseLegendreProj r n (xS n)
  let N : ℝ → ℝ := fun t ↦
    urysohnOp K.κ xG t - urysohnOp K.κ phi t - urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
  let N_ext : ℝ → ℝ := fun t ↦
    urysohnOp K.κ xG t - urysohnOp K.κ φt t - urysohnDeriv1 K.κ φt (fun u ↦ xG u - φt u) t
  let Dx : ℝ → ℝ := fun t ↦ urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
  let Dx_ext : ℝ → ℝ := fun t ↦ urysohnDeriv1 K.κ φt (fun u ↦ xG u - φt u) t
  have hN_eq : ∀ t ∈ unitIcc, N_ext t = N t := fun t _ ↦ by
    dsimp only [N_ext, N]
    have hK_eq : urysohnOp K.κ φt t = urysohnOp K.κ phi t := by
      rw [urysohnOp_apply, urysohnOp_apply]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le zero_le_one] at hu; rw [hφt_eq u hu]
    have hD_eq : urysohnDeriv1 K.κ φt (fun u ↦ xG u - φt u) t =
        urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t := by
      rw [urysohnDeriv1_apply, urysohnDeriv1_apply]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le zero_le_one] at hu; rw [hφt_eq u hu]
    rw [hK_eq, hD_eq]
  have hDx_eq : ∀ t ∈ unitIcc, Dx_ext t = Dx t := fun t _ ↦ by
    dsimp only [Dx_ext, Dx]; rw [urysohnDeriv1_apply, urysohnDeriv1_apply]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu; rw [hφt_eq u hu]
  have hprojN_eq : piecewiseLegendreProj r n N_ext = piecewiseLegendreProj r n N :=
    funext fun t ↦ piecewiseLegendreProj_congr r n hN_eq t
  have hprojDx_eq : piecewiseLegendreProj r n Dx_ext = piecewiseLegendreProj r n Dx :=
    funext fun t ↦ piecewiseLegendreProj_congr r n hDx_eq t
  have hM_toFun : ∀ a b,
      (resolventGreenKernel ((K.ellStar φt hφt_cd).ofLe (by omega : 1 ≤ d)) hne').toFun a b =
      M.toFun a b := fun a b ↦ by
    dsimp only [φt, M]
    rw [GreenKernel2D.ofLe_toFun,
      resolventGreenKernel_toFun
        ((K.ellStar (extendUnitIcc d phi) hφt_cd).ofLe (by omega : 1 ≤ d)) hne',
      resolventGreenKernel_toFun (K.ellStar (extendUnitIcc d phi) hφt_cd) hne']
    rfl
  have ht1 : resolventOp
      (resolventGreenKernel ((K.ellStar φt hφt_cd).ofLe (by omega : 1 ≤ d)) hne').toFun N_ext s =
      resolventOp M2.toFun N s := by
    rw [resolventOp_congr_unitIcc _ hN_eq hs, resolventOp_def, resolventOp_def]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ congrArg (· * N t) (hM_toFun s t)
  have ht2 : mOp (resolventGreenKernel ((K.ellStar φt hφt_cd).ofLe (by omega : 1 ≤ d)) hne').toFun
      (fun t ↦ N_ext t - piecewiseLegendreProj r n N_ext t) s =
      mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s := by
    rw [hprojN_eq, mOp_congr_unitIcc _ (fun t ht ↦ by rw [hN_eq t ht]) s, mOp_def, mOp_def]
    exact intervalIntegral.integral_congr fun t _ ↦
      congrArg (· * (N t - piecewiseLegendreProj r n N t)) (hM_toFun s t)
  have ht3 : mOp (resolventGreenKernel ((K.ellStar φt hφt_cd).ofLe (by omega : 1 ≤ d)) hne').toFun
      (fun t ↦ Dx_ext t - piecewiseLegendreProj r n Dx_ext t) s =
      mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s := by
    rw [hprojDx_eq, mOp_congr_unitIcc _ (fun t ht ↦ by rw [hDx_eq t ht]) s, mOp_def, mOp_def]
    exact intervalIntegral.integral_congr fun t _ ↦
      congrArg (· * (Dx t - piecewiseLegendreProj r n Dx t)) (hM_toFun s t)
  have ht4 : mOp (resolventGreenKernel ((K.ellStar φt hφt_cd).ofLe (by omega : 1 ≤ d)) hne').toFun
      (fun t ↦ φt t - piecewiseLegendreProj r n φt t) s =
      (∫ t in (0 : ℝ)..1, M.toFun s t * φt t) -
        ∫ t in (0 : ℝ)..1, M.toFun s t * piecewiseLegendreProj r n φt t := by
    have h4eq : mOp
        (resolventGreenKernel ((K.ellStar φt hφt_cd).ofLe (by omega : 1 ≤ d)) hne').toFun
        (fun t ↦ φt t - piecewiseLegendreProj r n φt t) s =
        mOp M.toFun (fun t ↦ φt t - piecewiseLegendreProj r n φt t) s := by
      rw [mOp_def, mOp_def]
      exact intervalIntegral.integral_congr fun t _ ↦
        congrArg (· * (φt t - piecewiseLegendreProj r n φt t)) (hM_toFun s t)
    rw [h4eq, mOp_def]
    have hi1 : IntervalIntegrable (fun t ↦ M.toFun s t * φt t) volume 0 1 :=
      ((M.continuousOn_slice_right hs).mul
        hφt_cd.continuous.continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun t ↦ M.toFun s t * piecewiseLegendreProj r n φt t)
        volume 0 1 :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (M.continuousOn_slice_right hs) (measurable_piecewiseLegendreProj r n φt)
        fun t ht ↦ abs_piecewiseLegendreProj_le r n (fun u hu ↦ hM0 ⟨u, hu, rfl⟩) ht
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have h1 : |resolventOp M2.toFun N s -
      (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)| ≤
      C1 * (gridStep n) ^ (2 * r + 2) := hC1 n hn1 s hs
  have h2 : |mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s| ≤
      C2 * (gridStep n) ^ (2 * r + 2) := hC2 n hn2 i hi
  have h3 : |mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s| ≤
      C3 * (gridStep n) ^ (2 * r + 2) := hC3 n hn3 i hi
  have h4 : |((∫ t in (0 : ℝ)..1, M.toFun s t * φt t) -
      (∫ t in (0 : ℝ)..1, M.toFun s t * piecewiseLegendreProj r n φt t)) -
      coeffA2r r M φt s * (gridStep n) ^ (2 * r)| ≤
      C4 * (gridStep n) ^ (2 * r + 2) := hC4 n hn_pos i hi
  have hdiff_split :
      xS n (gridPt n i) - phi (gridPt n i) -
        (-zeta2r r M W₂ φt (gridPt n i) * (gridStep n) ^ (2 * r)) =
      (resolventOp M2.toFun N s - (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)) -
      mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s -
      mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s -
      (((∫ t in (0 : ℝ)..1, M.toFun s t * φt t) -
          (∫ t in (0 : ℝ)..1, M.toFun s t * piecewiseLegendreProj r n φt t)) -
        coeffA2r r M φt s * (gridStep n) ^ (2 * r)) := by
    have hphi_s : phi (gridPt n i) = φt s := (hφt_eq s hs).symm
    change xS n s - phi (gridPt n i) - (-zeta2r r M W₂ φt s * (gridStep n) ^ (2 * r)) = _
    rw [hphi_s, hid, ht1, ht2, ht3, ht4, zeta2r_def]
    ring
  rw [hdiff_split]
  calc |(resolventOp M2.toFun N s -
            (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)) -
          mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s -
          mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s -
          (((∫ t in (0 : ℝ)..1, M.toFun s t * φt t) -
              (∫ t in (0 : ℝ)..1, M.toFun s t * piecewiseLegendreProj r n φt t)) -
            coeffA2r r M φt s * (gridStep n) ^ (2 * r))|
      ≤ |resolventOp M2.toFun N s -
            (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)| +
          |mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s| +
          |mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s| +
          |((∫ t in (0 : ℝ)..1, M.toFun s t * φt t) -
              (∫ t in (0 : ℝ)..1, M.toFun s t * piecewiseLegendreProj r n φt t)) -
            coeffA2r r M φt s * (gridStep n) ^ (2 * r)| := by
        linarith [abs_sub
          ((resolventOp M2.toFun N s -
              (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)) -
            mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s -
            mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s)
          (((∫ t in (0 : ℝ)..1, M.toFun s t * φt t) -
              (∫ t in (0 : ℝ)..1, M.toFun s t * piecewiseLegendreProj r n φt t)) -
            coeffA2r r M φt s * (gridStep n) ^ (2 * r)),
          abs_sub
            ((resolventOp M2.toFun N s -
                (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)) -
              mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s)
            (mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s),
          abs_sub
            (resolventOp M2.toFun N s -
              (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r))
            (mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s)]
    _ ≤ C1 * (gridStep n) ^ (2 * r + 2) + C2 * (gridStep n) ^ (2 * r + 2) +
          C3 * (gridStep n) ^ (2 * r + 2) + C4 * (gridStep n) ^ (2 * r + 2) := by
        linarith [h1, h2, h3, h4]
    _ = (C1 + C2 + C3 + C4) * (gridStep n) ^ (2 * r + 2) := by ring

/-- One-step Richardson extrapolated iterated Galerkin approximation
$x_n^{EX} = \frac{2^{2r} x_{2n}^S - x_n^S}{2^{2r} - 1}$ (Eq. (3.17) of Section 3). -/
@[expose] def richardsonExtrap (r : ℕ) (xS : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 * r) * xS (2 * n) s - xS n s) / ((2 : ℝ) ^ (2 * r) - 1)

lemma richardsonExtrap_def (r : ℕ) (xS : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :
    richardsonExtrap r xS n s =
      ((2 : ℝ) ^ (2 * r) * xS (2 * n) s - xS n s) / ((2 : ℝ) ^ (2 * r) - 1) := rfl

/-- **Richardson Extrapolation (Eq. (3.17) of Section 3)**:
under the hypotheses of Theorem 3.4, one step of Richardson extrapolation eliminates the
$O(h^{2r})$ leading error term at every coarse partition point $t_i = i/n$ ($0 \le i \le n$),
yielding $O(h^{2r+2})$ superconvergence:
$$\bigl|x_n^{EX}(t_i) - \varphi(t_i)\bigr| \le C\,h^{2r+2}.$$ -/
theorem thm_3_5_richardson_extrapolation {d r : ℕ} (hr : 1 ≤ r) (hd : 2 * r + 2 ≤ d)
    (K : GreenUrysohnKernel d) {f phi : ℝ → ℝ} {xS : ℕ → ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ d f unitIcc)
    (hphi_meas : Measurable phi)
    (hphi_bdd : ∃ B, ∀ t ∈ unitIcc, |phi t| ≤ B)
    (hne : NotEigenvalueOne (fun s t ↦ K.ell s t (phi t)))
    (hsol_phi : IsUrysohnSolution K.κ f phi)
    (hxS_meas : ∀ n, Measurable (xS n))
    (hxS_bdd_all : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B)
    (hsol_xS : ∃ N_sol > 0, ∀ n ≥ N_sol, IsIteratedGalerkinSolution K.κ r n f (xS n))
    (hxS_conv : Tendsto (fun n ↦ supNormIcc (fun t ↦ xS n t - phi t)) atTop (nhds 0)) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ i ≤ n,
      |richardsonExtrap r xS n (gridPt n i) - phi (gridPt n i)| ≤
        C * (gridStep n) ^ (2 * r + 2) := by
  obtain ⟨_, C, N₀, hC_nn, hN₀_pos, hC⟩ := thm_3_4_iterated_galerkin_asymptotic_expansion hr hd K
    hf_cd hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * r) :=
      pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ 2 * r)
    linarith
  have hden_pos : 0 < (2 : ℝ) ^ (2 * r) - 1 := by linarith
  refine ⟨C * (1 + 1 / 4) / ((2 : ℝ) ^ (2 * r) - 1), N₀, by positivity, hN₀_pos,
    fun n hn i hi ↦ ?_⟩
  have hgrid_eq : gridPt (2 * n) (2 * i) = gridPt n i := by
    rw [gridPt_def, gridPt_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_div_mul_left (i : ℝ) (n : ℝ) (by norm_num)
  have hstep_eq : gridStep (2 * n) = gridStep n / 2 := by
    rw [gridStep_def, gridStep_def, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have h1 := hC n hn i hi
  have h2 := hC (2 * n) (by omega) (2 * i) (by omega)
  rw [hgrid_eq, hstep_eq] at h2
  set E1 : ℝ := xS n (gridPt n i) - phi (gridPt n i) -
    (-zeta2r r _ _ (extendUnitIcc d phi) (gridPt n i) * (gridStep n) ^ (2 * r))
  set E2 : ℝ := xS (2 * n) (gridPt n i) - phi (gridPt n i) -
    (-zeta2r r _ _ (extendUnitIcc d phi) (gridPt n i) * (gridStep n / 2) ^ (2 * r))
  have hcancel : (2 : ℝ) ^ (2 * r) * (gridStep n / 2) ^ (2 * r) = (gridStep n) ^ (2 * r) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  have hex_diff :
      richardsonExtrap r xS n (gridPt n i) - phi (gridPt n i) =
      ((2 : ℝ) ^ (2 * r) * E2 - E1) / ((2 : ℝ) ^ (2 * r) - 1) := by
    rw [richardsonExtrap_def]
    have hnum : (2 : ℝ) ^ (2 * r) * xS (2 * n) (gridPt n i) - xS n (gridPt n i) -
        ((2 : ℝ) ^ (2 * r) - 1) * phi (gridPt n i) =
        (2 : ℝ) ^ (2 * r) * E2 - E1 := by
      dsimp only [E1, E2]
      linear_combination -zeta2r r _ _ (extendUnitIcc d phi) (gridPt n i) * hcancel
    rw [div_sub' (ne_of_gt hden_pos), hnum]
  have h2_scaled : (2 : ℝ) ^ (2 * r) * |E2| ≤ C * (1 / 4 : ℝ) * (gridStep n) ^ (2 * r + 2) := by
    have hpow2 : (gridStep n / 2) ^ (2 * r + 2) =
        (gridStep n) ^ (2 * r + 2) / ((2 : ℝ) ^ (2 * r) * 4) := by
      rw [div_pow, pow_add (2 : ℝ) (2 * r) 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
    calc (2 : ℝ) ^ (2 * r) * |E2|
        ≤ (2 : ℝ) ^ (2 * r) * (C * (gridStep n / 2) ^ (2 * r + 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * ((2 : ℝ) ^ (2 * r) * ((gridStep n) ^ (2 * r + 2) / ((2 : ℝ) ^ (2 * r) * 4))) := by
          rw [hpow2]; ring
      _ = C * ((gridStep n) ^ (2 * r + 2) / 4) := by
          congr 1
          rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero (2 * r) (by norm_num))]
      _ = C * (1 / 4 : ℝ) * (gridStep n) ^ (2 * r + 2) := by ring
  rw [hex_diff, abs_div, abs_of_pos hden_pos, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  calc |(2 : ℝ) ^ (2 * r) * E2 - E1|
      ≤ |(2 : ℝ) ^ (2 * r) * E2| + |E1| := abs_sub _ _
    _ = (2 : ℝ) ^ (2 * r) * |E2| + |E1| := by
        rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ C * (1 / 4 : ℝ) * (gridStep n) ^ (2 * r + 2) + C * (gridStep n) ^ (2 * r + 2) :=
        add_le_add h2_scaled h1
    _ = C * (1 + 1 / 4) * (gridStep n) ^ (2 * r + 2) := by ring

end Papers.arxiv_2012_08879
