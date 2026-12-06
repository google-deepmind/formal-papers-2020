module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.APrioriRates

/-!
# Mixed Quadratic Improvement (`eq:2.23`) and Quadratic/Cubic Resolvent Expansions (Lemmas 2.2–2.3)

Proves from first principles under standard Lean axioms Lemmas 2.2 (`lem:1`) and 2.3 (`lem:2`)
of G. Rakshit, A. S. Rane, and K. Patil, *"Richardson extrapolation for the iterated Galerkin
solution of Urysohn integral equations with Green's kernels"* (`arXiv:2012.08879v1`):

1. **Lemma 2.2 (`lem:1`, `eq:2.23`)**: proves the $O(h^4)$ improvement for $r = 1$ in
   $\|\mathcal{K}''(\varphi)(\pi_n(x_n^S - \varphi), (I - \pi_n)\varphi)\|_\infty$ and deduces
   $(I - \mathcal{K}'(\varphi))^{-1}\mathcal{K}''(\varphi)(x_n^G - \varphi)^2(s) =
   \mathcal{V}_1(\varphi)(s) h^{2r} + O(h^{2r + 2})$ uniformly on $[0, 1]$.
2. **Lemma 2.3 (`lem:2`)**: proves
   $(I - \mathcal{K}'(\varphi))^{-1}\mathcal{K}^{(3)}(\varphi)(x_n^G - \varphi)^3(s) = O(h^4)$
   for $r = 1$ and $\mathcal{V}_2(\varphi)(s) h^{3r} + O(h^{3r + 1})$ for $r \ge 2$.

## Main declarations

* `Papers.«arxiv-2012.08879».abs_urysohnDeriv2_proj_sub_le`,
  `Papers.«arxiv-2012.08879».lem_2_2_quadratic_resolvent_expansion`,
  `Papers.«arxiv-2012.08879».lem_2_3_cubic_resolvent_expansion_r1`,
  `Papers.«arxiv-2012.08879».lem_2_3_cubic_resolvent_expansion_ge2`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 2.3 (Lemma 2.2, Lemma 2.3).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Mixed Quadratic Improvement (`eq:2.23`) -/

/-- For `r = 1`, `piecewiseLegendreProj 1 n u` is constant on the open cell `(t_j, t_{j+1})`
and bounded in magnitude by `sup_{unitIcc} |u|`. -/
private lemma cellLegendreProj_r1_const_on_Ioo {n j : ℕ} (hj : j < n) (u : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (gridPt n j) (gridPt n (j + 1))) :
    piecewiseLegendreProj 1 n u t = cellLegendreProj 1 n j u (gridPt n j) := by
  rw [piecewiseLegendreProj_eq_cell_on_Ioo hj u ht]
  simp only [cellLegendreProj_def, Polynomial.legendreProj_apply, Finset.range_one,
    Finset.sum_singleton, Polynomial.shiftedLegendreOrthonormal_zero, mul_one]

/-- Helper extracting uniform `C^0` and `C^r` bounds on `[0, 1]` for `phi` and
`extendUnitIcc d phi`. -/
private lemma exists_phi_and_deriv_bounds {d r : ℕ} (hrd : r ≤ d) {phi : ℝ → ℝ}
    (hphi_cd : ContDiffOn ℝ d phi unitIcc) :
    ∃ M0 Mr : ℝ, 0 ≤ M0 ∧ 0 ≤ Mr ∧
      (∀ t ∈ unitIcc, |phi t| ≤ M0) ∧
      (∀ t ∈ unitIcc, |iteratedDerivWithin r (extendUnitIcc d phi) unitIcc t| ≤ Mr) := by
  let φt : ℝ → ℝ := extendUnitIcc d phi
  have hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
  obtain ⟨M0_raw, hM0_raw⟩ :=
    (isCompact_Icc.image_of_continuousOn hphi_cd.continuousOn.abs).bddAbove
  obtain ⟨Mr_raw, hMr_raw⟩ := (isCompact_Icc.image_of_continuousOn
    (hφt_cd.continuous_iteratedDeriv r (by exact_mod_cast hrd)).abs.continuousOn).bddAbove
  refine ⟨max M0_raw 0, max Mr_raw 0, le_max_right _ _, le_max_right _ _,
    fun t ht ↦ (hM0_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _),
    fun t ht ↦ ?_⟩
  change |iteratedDerivWithin r φt (Set.Icc 0 1) t| ≤ max Mr_raw 0
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (hφt_cd.contDiffAt.of_le (by exact_mod_cast hrd)) ht]
  exact (hMr_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)

/-- Combined `C^0`, `C^r`, and Legendre projection error constants on `[0, 1]` for `phi`. -/
private lemma exists_phi_proj_bounds {d r : ℕ} (hrd : r ≤ d) {phi : ℝ → ℝ}
    (hphi_cd : ContDiffOn ℝ d phi unitIcc) :
    ∃ M0 Mr Cφ : ℝ, 0 ≤ M0 ∧ 0 ≤ Mr ∧ 0 ≤ Cφ ∧
      Cφ = ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr ∧
      (∀ t ∈ unitIcc, |phi t| ≤ M0) ∧
      (∀ t ∈ unitIcc, |iteratedDerivWithin r (extendUnitIcc d phi) unitIcc t| ≤ Mr) := by
  obtain ⟨M0, Mr, hM0_nn, hMr_nn, hphi_bdd, hMr_bdd⟩ := exists_phi_and_deriv_bounds hrd hphi_cd
  refine ⟨M0, Mr, ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr, hM0_nn, hMr_nn,
    by positivity, rfl, hphi_bdd, hMr_bdd⟩

private lemma abs_urysohnDeriv2_proj_sub_le_aux {d r : ℕ} (hr : 1 ≤ r) (hd : max (r + 1) 2 ≤ d)
    (K : GreenUrysohnKernel d) {phi : ℝ → ℝ} {xS : ℕ → ℝ → ℝ}
    (hphi_cd : ContDiffOn ℝ d phi unitIcc)
    (hxS_meas : ∀ n, Measurable (xS n))
    (hxS_bdd_all : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B)
    {CS : ℝ} {N₀ : ℕ} (hCS_nn : 0 ≤ CS) (hN₀ : 0 < N₀)
    (hCS : ∀ n ≥ N₀, ∀ t ∈ unitIcc, |xS n t - phi t| ≤ CS * (gridStep n) ^ min (r + 2) (2 * r)) :
    ∃ C ≥ 0, ∀ n ≥ N₀, ∀ s ∈ unitIcc,
      |urysohnDeriv2 K.κ phi (piecewiseLegendreProj r n (fun t ↦ xS n t - phi t))
        (fun t ↦ phi t - piecewiseLegendreProj r n phi t) s| ≤ C * (gridStep n) ^ (2 * r + 2) := by
  have _ := hxS_meas
  have _ := hxS_bdd_all
  let φt : ℝ → ℝ := extendUnitIcc d phi
  have hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hrd : r ≤ d := by omega
  obtain ⟨M0, Mr, Cφ, hM0_nn, hMr_nn, hCφ_nn, hCφ_eq, hphi_bdd, hMr_bdd⟩ :=
    exists_phi_proj_bounds hrd hphi_cd
  let Q : GreenKernel2D r := (K.qStar φt hφt_cd).ofLe (by omega : r ≤ d)
  have hQ_eq : ∀ s, ∀ t ∈ unitIcc, Q.toFun s t = iteratedDeriv 2 (fun u ↦ K.κ s t u) (phi t) :=
    fun s t ht ↦ by
      have h1 : Q.toFun s t = K.du 2 s t (φt t) := rfl
      rw [h1, GreenUrysohnKernel.du_def, hφt_eq t ht]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · -- Case `r = 1`: cellwise constant factorization
    set CK_cell : ℝ := max (Q.derivTBound 1)
      (((1 + (1 : ℝ) ^ 2) / ((1 - 1)! : ℝ)) * Q.derivTBound 1)
    have hCK_cell_nn : 0 ≤ CK_cell := le_max_of_le_left (Q.derivTBound_nonneg 1)
    refine ⟨CS * (CK_cell * Cφ), by positivity, fun n hn s hs ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    let u_n : ℝ → ℝ := piecewiseLegendreProj 1 n (fun t ↦ xS n t - phi t)
    let w_n : ℝ → ℝ := fun t ↦ phi t - piecewiseLegendreProj 1 n phi t
    have hint : IntervalIntegrable (fun t ↦ Q.toFun s t * u_n t * w_n t) volume 0 1 := by
      refine intervalIntegrable_of_aestronglyMeasurable_bounded
        (M := Q.supBound * ((1 : ℝ) ^ 2 * (CS * (gridStep n) ^ 2)) *
          ((1 + (1 : ℝ) ^ 2) * M0))
        ?_ fun t ht ↦ ?_
      · rw [uIoc_of_le zero_le_one]
        have hQ_ae : AEStronglyMeasurable (fun t ↦ Q.toFun s t)
            (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          ((Q.continuousOn_slice_right hs).aestronglyMeasurable measurableSet_Icc).mono_set
            Ioc_subset_Icc_self
        have hu_ae : AEStronglyMeasurable u_n (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          (measurable_piecewiseLegendreProj 1 n
            (fun t ↦ xS n t - Set.indicator unitIcc phi t)).aestronglyMeasurable.congr
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
              exact piecewiseLegendreProj_congr 1 n (fun u hu ↦ by
                simp only [Set.indicator_of_mem hu]) t)
        have hw_ae : AEStronglyMeasurable w_n (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          ((hphi_cd.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
            Ioc_subset_Icc_self).sub
            ((measurable_piecewiseLegendreProj 1 n
              (Set.indicator unitIcc phi)).aestronglyMeasurable.congr
              (by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
                exact piecewiseLegendreProj_congr 1 n (fun u hu ↦
                  Set.indicator_of_mem hu _) t))
        exact (hQ_ae.mul hu_ae).mul hw_ae
      · rw [uIcc_of_le zero_le_one] at ht
        rw [abs_mul, abs_mul]
        have hCS1 : ∀ u ∈ unitIcc, |xS n u - phi u| ≤ CS * (gridStep n) ^ 2 := fun u hu ↦ by
          simpa using hCS n hn u hu
        have hu1 : |u_n t| ≤ (1 : ℝ) ^ 2 * (CS * (gridStep n) ^ 2) := by
          simpa only [Nat.cast_one] using abs_piecewiseLegendreProj_le 1 n hCS1 ht
        have hp1 : |piecewiseLegendreProj 1 n phi t| ≤ (1 : ℝ) ^ 2 * M0 := by
          simpa only [Nat.cast_one] using abs_piecewiseLegendreProj_le 1 n hphi_bdd ht
        have hw1 : |w_n t| ≤ (1 + (1 : ℝ) ^ 2) * M0 := by
          calc |phi t - piecewiseLegendreProj 1 n phi t| ≤
                |phi t| + |piecewiseLegendreProj 1 n phi t| := abs_sub _ _
            _ ≤ M0 + (1 : ℝ) ^ 2 * M0 := add_le_add (hphi_bdd t ht) hp1
            _ = (1 + (1 : ℝ) ^ 2) * M0 := by ring
        exact mul_le_mul (mul_le_mul (Q.abs_toFun_le_supBound hs ht) hu1 (abs_nonneg _)
          Q.supBound_nonneg) hw1 (abs_nonneg _)
          (mul_nonneg Q.supBound_nonneg (mul_nonneg (sq_nonneg _)
            (mul_nonneg hCS_nn (sq_nonneg _))))
    rw [urysohnDeriv2_apply]
    have hcongr_top : ∫ t in (0 : ℝ)..1,
          iteratedDeriv 2 (fun u ↦ K.κ s t u) (phi t) * u_n t * w_n t =
        ∫ t in (0 : ℝ)..1, Q.toFun s t * u_n t * w_n t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        rw [hQ_eq s t ht]
    rw [hcongr_top, integral_unit_eq_sum_cells hn_pos hint]
    set k₀ : ℕ := cellIdx n s
    have hk₀_lt : k₀ < n := cellIdx_lt hn_pos s
    have hs_cell : s ∈ cellIcc n k₀ := mem_cellIcc_cellIdx hn_pos hs
    have hterm : ∀ j ∈ Finset.range n,
        |∫ t in gridPt n j..gridPt n (j + 1), Q.toFun s t * u_n t * w_n t| ≤
        CS * (CK_cell * Cφ) * (gridStep n) ^ 5 := fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj
      set cj : ℝ := cellLegendreProj 1 n j (fun t ↦ xS n t - phi t) (gridPt n j)
      have hcj_le : |cj| ≤ CS * (gridStep n) ^ 2 := by
        have hCS1 : ∀ u ∈ unitIcc, |xS n u - phi u| ≤ CS * (gridStep n) ^ 2 := fun u hu ↦ by
          simpa using hCS n hn u hu
        have h1 := abs_cellLegendreProj_le (j := j) 1 hn_pos
          (fun u hu ↦ hCS1 u (cellIcc_subset_unitIcc hj_lt hu))
          (left_mem_Icc.mpr (gridPt_mono n (Nat.le_succ j)))
        simpa [cj] using h1
      have hcell_eq : ∫ t in gridPt n j..gridPt n (j + 1), Q.toFun s t * u_n t * w_n t =
          cj * ∫ t in gridPt n j..gridPt n (j + 1),
            Q.toFun s t * (phi t - cellLegendreProj 1 n j phi t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j))
          fun t ht ↦ ?_
        dsimp only [u_n, w_n]
        rw [cellLegendreProj_r1_const_on_Ioo hj_lt _ ht,
          piecewiseLegendreProj_eq_cell_on_Ioo hj_lt phi ht]
        dsimp only [cj]; ring
      rw [hcell_eq, abs_mul]
      have hcell_int_le :
          |∫ t in gridPt n j..gridPt n (j + 1),
            Q.toFun s t * (phi t - cellLegendreProj 1 n j phi t)| ≤
          CK_cell * Cφ * (gridStep n) ^ 3 := by
        have hcell_φt :
            ∫ t in gridPt n j..gridPt n (j + 1),
              Q.toFun s t * (phi t - cellLegendreProj 1 n j phi t) =
            ∫ t in gridPt n j..gridPt n (j + 1),
              Q.toFun s t * (φt t - cellLegendreProj 1 n j φt t) := by
          refine intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j))
            fun t ht ↦ ?_
          have ht_u : t ∈ unitIcc := cellIcc_subset_unitIcc hj_lt (Ioo_subset_Icc_self ht)
          have hcc : cellLegendreProj 1 n j phi t = cellLegendreProj 1 n j φt t := by
            rw [← piecewiseLegendreProj_eq_cell_on_Ioo hj_lt phi ht,
              piecewiseLegendreProj_congr 1 n (fun u hu ↦ (hφt_eq u hu).symm) t,
              piecewiseLegendreProj_eq_cell_on_Ioo hj_lt φt ht]
          rw [← hφt_eq t ht_u, hcc]
        rw [hcell_φt]
        by_cases hjk : j = k₀
        · have hb := abs_cell_integral_greenKernel_mul_sub_proj_le_diag
            (r := 1) le_rfl hn_pos hj_lt Q (hφt_cd.contDiffOn.of_le (by norm_cast)) hMr_bdd hs
          simp only [Nat.cast_one, one_pow] at hb
          have h1 : Q.derivTBound 1 ≤ CK_cell := le_max_left _ _
          have hstep3 : 0 ≤ (gridStep n) ^ 3 := pow_nonneg (gridStep_nonneg n) 3
          refine hb.trans ?_
          calc Q.derivTBound 1 * (((1 + 1) / ((1 - 1)! : ℝ)) * Mr) * (gridStep n) ^ 3
              ≤ CK_cell * (((1 + 1) / ((1 - 1)! : ℝ)) * Mr) * (gridStep n) ^ 3 := by gcongr
            _ = CK_cell * Cφ * (gridStep n) ^ 3 := by
                rw [hCφ_eq]; simp only [Nat.cast_one, one_pow]
        · have hdisj : gridPt n (j + 1) ≤ s ∨ s ≤ gridPt n j := by
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · exact Or.inl ((gridPt_mono n (Nat.succ_le_of_lt hlt)).trans hs_cell.1)
            · exact Or.inr (hs_cell.2.trans (gridPt_mono n (Nat.succ_le_of_lt hgt)))
          have hb := abs_cell_integral_greenKernel_mul_sub_proj_le_of_disjoint
            (r := 1) (k := 1) le_rfl hn_pos hj_lt Q (hφt_cd.contDiffOn.of_le (by norm_cast))
            hMr_bdd hs hdisj
          simp only [Nat.cast_one, one_pow] at hb
          have h1 : (((1 + 1) / ((1 - 1)! : ℝ)) * Q.derivTBound 1) ≤ CK_cell := by
            dsimp only [CK_cell]; simp only [one_pow, le_max_right]
          have hstep3 : 0 ≤ (gridStep n) ^ 3 := pow_nonneg (gridStep_nonneg n) 3
          refine hb.trans ?_
          calc (((1 + 1) / ((1 - 1)! : ℝ)) * Q.derivTBound 1) *
                (((1 + 1) / ((1 - 1)! : ℝ)) * Mr) * (gridStep n) ^ 3
              ≤ CK_cell * (((1 + 1) / ((1 - 1)! : ℝ)) * Mr) * (gridStep n) ^ 3 := by gcongr
            _ = CK_cell * Cφ * (gridStep n) ^ 3 := by
                rw [hCφ_eq]; simp only [Nat.cast_one, one_pow]
      calc |cj| * |∫ t in gridPt n j..gridPt n (j + 1),
              Q.toFun s t * (phi t - cellLegendreProj 1 n j phi t)|
          ≤ (CS * (gridStep n) ^ 2) * (CK_cell * Cφ * (gridStep n) ^ 3) :=
            mul_le_mul hcj_le hcell_int_le (abs_nonneg _) (by positivity)
        _ = CS * (CK_cell * Cφ) * (gridStep n) ^ 5 := by ring
    calc |∑ j ∈ Finset.range n,
            ∫ t in gridPt n j..gridPt n (j + 1), Q.toFun s t * u_n t * w_n t|
        ≤ ∑ j ∈ Finset.range n,
            |∫ t in gridPt n j..gridPt n (j + 1), Q.toFun s t * u_n t * w_n t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, CS * (CK_cell * Cφ) * (gridStep n) ^ 5 :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * (CS * (CK_cell * Cφ) * (gridStep n) ^ 5) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = CS * (CK_cell * Cφ) * (gridStep n) ^ (2 * 1 + 2) := by
          have hstep : (n : ℝ) * gridStep n = 1 := by
            rw [gridStep_def]; exact mul_one_div_cancel hn0
          calc (n : ℝ) * (CS * (CK_cell * Cφ) * (gridStep n) ^ 5)
              = ((n : ℝ) * gridStep n) * (CS * (CK_cell * Cφ) * (gridStep n) ^ 4) := by ring
            _ = CS * (CK_cell * Cφ) * (gridStep n) ^ (2 * 1 + 2) := by rw [hstep]; ring
  · -- Case `r ≥ 2`: direct uniform bound `O(h^{r+2}) * O(h^r) = O(h^{2r+2})`:
    refine ⟨K.duBound M0 * ((r : ℝ) ^ 2 * CS) * Cφ,
      mul_nonneg (mul_nonneg (K.duBound_nonneg M0) (mul_nonneg (sq_nonneg _) hCS_nn)) hCφ_nn,
      fun n hn s hs ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
    have hmin_eq : min (r + 2) (2 * r) = r + 2 := by omega
    have hu_bdd : ∀ t ∈ unitIcc,
        |piecewiseLegendreProj r n (fun u ↦ xS n u - phi u) t| ≤
          (r : ℝ) ^ 2 * CS * (gridStep n) ^ (r + 2) := fun t ht ↦ by
      have h1 := abs_piecewiseLegendreProj_le r n (fun u hu ↦ by
        simpa [hmin_eq] using hCS n hn u hu) ht
      exact h1.trans_eq (by ring)
    have hw_bdd : ∀ t ∈ unitIcc,
        |phi t - piecewiseLegendreProj r n phi t| ≤ Cφ * (gridStep n) ^ r := fun t ht ↦ by
      have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
        piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
      rw [← hφt_eq t ht, hcongr, hCφ_eq]
      exact abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl r) hn_pos
        (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd ht
    have hb := abs_urysohnDeriv2_le K
      (mul_nonneg (mul_nonneg (sq_nonneg _) hCS_nn) (pow_nonneg (gridStep_nonneg n) _))
      (mul_nonneg hCφ_nn (pow_nonneg (gridStep_nonneg n) _)) hphi_bdd hu_bdd hw_bdd hs
    refine hb.trans_eq ?_
    rw [show 2 * r + 2 = (r + 2) + r by omega, pow_add]; ring

/-- **Equation `eq:2.23`**: for $r \ge 1$ and $s \in [0, 1]$,
$\bigl|\mathcal{K}''(\varphi)\bigl(\pi_n(x_n^S - \varphi), \varphi - \pi_n\varphi\bigr)(s)\bigr|
\le C h^{2r + 2}$ (including the $O(h^4)$ cellwise averaging improvement when $r = 1$). -/
theorem abs_urysohnDeriv2_proj_sub_le {d r : ℕ} (hr : 1 ≤ r) (hd : max (r + 1) 2 ≤ d)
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
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ s ∈ unitIcc,
      |urysohnDeriv2 K.κ phi (piecewiseLegendreProj r n (fun t ↦ xS n t - phi t))
        (fun t ↦ phi t - piecewiseLegendreProj r n phi t) s| ≤ C * (gridStep n) ^ (2 * r + 2) := by
  have hphi_cd : ContDiffOn ℝ d phi unitIcc :=
    contDiffOn_of_isUrysohnSolution K hf_cd hphi_meas hphi_bdd hsol_phi
  obtain ⟨CS, N₀, hCS_nn, hN₀, hCS⟩ := iteratedGalerkin_supNorm_bound hr (by omega) K hf_cd
    hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  obtain ⟨C, hC_nn, hC⟩ := abs_urysohnDeriv2_proj_sub_le_aux hr hd K hphi_cd hxS_meas hxS_bdd_all
    hCS_nn hN₀ hCS
  exact ⟨C, N₀, hC_nn, hN₀, hC⟩

/-! ### 2. Quadratic and Cubic Resolvent Expansions (Lemmas 2.2–2.3) -/

/-- **Lemma 2.2 (`lem:1` of Section 2.3, proved directly under standard Lean axioms)**:
for $r \ge 1$, $d \ge \max(r + 2, 3)$, $f \in C^d([0, 1])$, and $s \in [0, 1]$,
$$\Bigl|(I - \mathcal{K}'(\varphi))^{-1}\mathcal{K}''(\varphi)(x_n^G - \varphi)^2(s) -
  \mathcal{V}_1(\varphi)(s)\, h^{2r}\Bigr| \le C\, h^{2r + 2},$$
where $\mathcal{V}_1(\varphi)(s) = \bigl(\int_0^1 [\chi_r(\tau)]^2\,d\tau\bigr)
\int_0^1 w_2(s, t) (\varphi^{(r)}(t))^2\,dt$ with $w_2 = q_* + m \star q_*$. -/
theorem lem_2_2_quadratic_resolvent_expansion {d r : ℕ} (hr : 1 ≤ r) (hd : max (r + 2) 3 ≤ d)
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
    let M : GreenKernel2D 2 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
    let Q : GreenKernel2D 2 := (K.qStar φt hφt_cd).ofLe (by omega : 2 ≤ d)
    let W₂ : GreenKernel2D 2 := composedGreenKernel M Q
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ s ∈ unitIcc,
      let xG := piecewiseLegendreProj r n (xS n)
      |resolventOp M.toFun
          (urysohnDeriv2 K.κ phi (fun t ↦ xG t - phi t) (fun t ↦ xG t - phi t)) s -
        coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)| ≤ C * (gridStep n) ^ (2 * r + 2) := by
  intro hphi_cd φt hφt_cd hne' M Q W₂
  obtain ⟨CS, N₀, hCS_nn, hN₀, hCS⟩ := iteratedGalerkin_supNorm_bound hr (by omega) K hf_cd
    hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hrd : r ≤ d := by omega
  obtain ⟨M0, Mr, Cφ, hM0_nn, hMr_nn, hCφ_nn, hCφ_eq, hphi_bdd_M0, hMr_bdd⟩ :=
    exists_phi_proj_bounds hrd hphi_cd
  have hQ_eq : ∀ s, ∀ t ∈ unitIcc, Q.toFun s t = iteratedDeriv 2 (fun u ↦ K.κ s t u) (phi t) :=
    fun s t ht ↦ by
      have h1 : Q.toFun s t = K.du 2 s t (φt t) := rfl
      rw [h1, GreenUrysohnKernel.du_def, hφt_eq t ht]
  obtain ⟨C12, hC12_nn, hC12⟩ := abs_urysohnDeriv2_proj_sub_le_aux hr (by omega) K hphi_cd
    hxS_meas hxS_bdd_all hCS_nn hN₀ hCS
  obtain ⟨C22, hC22_nn, hC22⟩ := asymptotic_M2_sq hr W₂
    (hφt_cd.of_le (by exact_mod_cast (by omega : r + 2 ≤ d)))
  set C11 : ℝ := K.duBound M0 * ((r : ℝ) ^ 2 * CS) * ((r : ℝ) ^ 2 * CS)
  have hC11_nn : 0 ≤ C11 :=
    mul_nonneg (mul_nonneg (K.duBound_nonneg M0) (mul_nonneg (sq_nonneg _) hCS_nn))
      (mul_nonneg (sq_nonneg _) hCS_nn)
  refine ⟨(1 + M.supBound) * C11 + 2 * ((1 + M.supBound) * C12) + C22, N₀,
    add_nonneg (add_nonneg (mul_nonneg (by linarith [M.supBound_nonneg]) hC11_nn)
      (mul_nonneg (by norm_num) (mul_nonneg (by linarith [M.supBound_nonneg]) hC12_nn)))
      hC22_nn, hN₀,
    fun n hn s hs ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
  dsimp only
  set xG : ℝ → ℝ := piecewiseLegendreProj r n (xS n)
  let u_n : ℝ → ℝ := piecewiseLegendreProj r n (fun t ↦ xS n t - phi t)
  let w_n : ℝ → ℝ := fun t ↦ phi t - piecewiseLegendreProj r n phi t
  obtain ⟨Bn, hBn⟩ := hxS_bdd_all n
  have hxS_int : IntervalIntegrable (xS n) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded (hxS_meas n) fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu; exact hBn u hu
  have hphi_int : IntervalIntegrable phi volume 0 1 :=
    hphi_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hxG_sub_eq : ∀ t : ℝ, xG t - phi t = u_n t - w_n t := fun t ↦
    galerkin_sub_eq hxS_int hphi_int t
  have hu_bdd : ∀ t ∈ unitIcc, |u_n t| ≤ (r : ℝ) ^ 2 * CS * (gridStep n) ^ min (r + 2) (2 * r) :=
    fun t ht ↦ (abs_piecewiseLegendreProj_le r n (hCS n hn) ht).trans_eq (by ring)
  have hw_bdd : ∀ t ∈ unitIcc, |w_n t| ≤ Cφ * (gridStep n) ^ r := fun t ht ↦ by
    have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
      piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
    dsimp only [w_n]
    rw [← hφt_eq t ht, hcongr, hCφ_eq]
    exact abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl r) hn_pos
      (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd ht
  let B11 : ℝ → ℝ := urysohnDeriv2 K.κ phi u_n u_n
  let B12 : ℝ → ℝ := urysohnDeriv2 K.κ phi u_n w_n
  let B22 : ℝ → ℝ := urysohnDeriv2 K.κ phi w_n w_n
  have hB11_bdd : ∀ x ∈ unitIcc, |B11 x| ≤ C11 * (gridStep n) ^ (2 * r + 2) := fun x hx ↦ by
    have hnn : 0 ≤ (r : ℝ) ^ 2 * CS * (gridStep n) ^ min (r + 2) (2 * r) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hCS_nn) (pow_nonneg (gridStep_nonneg n) _)
    have hb := abs_urysohnDeriv2_le K hnn hnn hphi_bdd_M0 hu_bdd hu_bdd hx
    have hp : (gridStep n) ^ (2 * min (r + 2) (2 * r)) ≤ (gridStep n) ^ (2 * r + 2) :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
    calc |B11 x| ≤ K.duBound M0 * ((r : ℝ) ^ 2 * CS * (gridStep n) ^ min (r + 2) (2 * r)) *
            ((r : ℝ) ^ 2 * CS * (gridStep n) ^ min (r + 2) (2 * r)) := hb
      _ = C11 * ((gridStep n) ^ min (r + 2) (2 * r)) ^ 2 := by dsimp only [C11]; ring
      _ = C11 * (gridStep n) ^ (2 * min (r + 2) (2 * r)) := by
          rw [← pow_mul, show min (r + 2) (2 * r) * 2 = 2 * min (r + 2) (2 * r) by omega]
      _ ≤ C11 * (gridStep n) ^ (2 * r + 2) := mul_le_mul_of_nonneg_left hp hC11_nn
  have hB12_bdd : ∀ x ∈ unitIcc, |B12 x| ≤ C12 * (gridStep n) ^ (2 * r + 2) := fun x hx ↦
    hC12 n hn x hx
  have hbilin : ∀ x ∈ unitIcc,
      urysohnDeriv2 K.κ phi (fun t ↦ xG t - phi t) (fun t ↦ xG t - phi t) x =
      B11 x - 2 * B12 x + B22 x := fun x hx ↦ by
    dsimp only [B11, B12, B22]
    rw [urysohnDeriv2_apply, urysohnDeriv2_apply, urysohnDeriv2_apply, urysohnDeriv2_apply]
    have hq_cont : ContinuousOn (fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ x t u) (phi t)) unitIcc :=
      (Q.continuousOn_slice_right hx).congr fun t ht ↦ (hQ_eq x t ht).symm
    have hu_m : Measurable u_n := measurable_piecewiseLegendreProj r n _
    have hw_m_ae : AEStronglyMeasurable w_n (volume.restrict (uIoc (0 : ℝ) 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact ((hphi_cd.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
        Ioc_subset_Icc_self).sub (measurable_piecewiseLegendreProj r n phi).aestronglyMeasurable
    have hq_ae : AEStronglyMeasurable
        (fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ x t u) (phi t))
        (volume.restrict (uIoc (0 : ℝ) 1)) :=
      (hq_cont.aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
    have h_int_fn : ∀ (v₁ v₂ : ℝ → ℝ) (B₁ B₂ : ℝ),
        AEStronglyMeasurable v₁ (volume.restrict (uIoc (0 : ℝ) 1)) →
        AEStronglyMeasurable v₂ (volume.restrict (uIoc (0 : ℝ) 1)) →
        (∀ t ∈ unitIcc, |v₁ t| ≤ B₁) → (∀ t ∈ unitIcc, |v₂ t| ≤ B₂) →
        IntervalIntegrable
          (fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ x t u) (phi t) * v₁ t * v₂ t) volume 0 1 := by
      intro v₁ v₂ B₁ B₂ hv₁_ae hv₂_ae hv₁_b hv₂_b
      refine intervalIntegrable_of_aestronglyMeasurable_bounded
        (M := K.duBound M0 * B₁ * B₂) ((hq_ae.mul hv₁_ae).mul hv₂_ae) fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [abs_mul, abs_mul]
      exact mul_le_mul
        (mul_le_mul (K.abs_du_le_duBound (i := 2) (by omega) hx ht (hphi_bdd_M0 t ht))
          (hv₁_b t ht) (abs_nonneg _) (K.duBound_nonneg M0))
        (hv₂_b t ht) (abs_nonneg _) (mul_nonneg (K.duBound_nonneg M0)
          ((abs_nonneg (v₁ 0)).trans (hv₁_b 0 ⟨le_rfl, zero_le_one⟩)))
    have hi11 := h_int_fn u_n u_n _ _ hu_m.aestronglyMeasurable hu_m.aestronglyMeasurable
      hu_bdd hu_bdd
    have hi12 := h_int_fn u_n w_n _ _ hu_m.aestronglyMeasurable hw_m_ae hu_bdd hw_bdd
    have hi22 := h_int_fn w_n w_n _ _ hw_m_ae hw_m_ae hw_bdd hw_bdd
    have hpt : (fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ x t u) (phi t) *
          (xG t - phi t) * (xG t - phi t)) =
        fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ x t u) (phi t) * u_n t * u_n t -
          2 * (iteratedDeriv 2 (fun u ↦ K.κ x t u) (phi t) * u_n t * w_n t) +
          iteratedDeriv 2 (fun u ↦ K.κ x t u) (phi t) * w_n t * w_n t := by
      ext t; rw [hxG_sub_eq t]; ring
    rw [hpt, intervalIntegral.integral_add (hi11.sub (hi12.const_mul 2)) hi22,
      intervalIntegral.integral_sub hi11 (hi12.const_mul 2),
      intervalIntegral.integral_const_mul]
  have hres_split :
      resolventOp M.toFun
        (urysohnDeriv2 K.κ phi (fun t ↦ xG t - phi t) (fun t ↦ xG t - phi t)) s =
      resolventOp M.toFun B11 s - 2 * resolventOp M.toFun B12 s + resolventOp M.toFun B22 s := by
    rw [resolventOp_congr_unitIcc M.toFun hbilin hs, resolventOp_def, resolventOp_def,
      resolventOp_def, resolventOp_def, mOp_def, mOp_def, mOp_def, mOp_def]
    have hu_m : Measurable u_n := measurable_piecewiseLegendreProj r n _
    have hi11 : IntervalIntegrable (fun x ↦ M.toFun s x * B11 x) volume 0 1 := by
      have hB11_eq : ∀ x ∈ unitIcc, B11 x = ∫ t in (0 : ℝ)..1, Q.toFun x t * (u_n t * u_n t) :=
        fun x hx ↦ by
          dsimp only [B11]; rw [urysohnDeriv2_apply]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le zero_le_one] at ht; rw [hQ_eq x t ht]; ring
      have hc : ContinuousOn B11 unitIcc :=
        (Q.continuousOn_integral_mul (Measurable.mul hu_m hu_m) fun t ht ↦ by
          rw [Pi.mul_apply, abs_mul]
          exact mul_le_mul (hu_bdd t ht) (hu_bdd t ht) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (sq_nonneg _) hCS_nn)
              (pow_nonneg (gridStep_nonneg n) _))).congr fun x hx ↦ hB11_eq x hx
      exact ((M.continuousOn_slice_right hs).mul hc).intervalIntegrable_of_Icc zero_le_one
    have hi12 : IntervalIntegrable (fun x ↦ M.toFun s x * B12 x) volume 0 1 := by
      have hB12_eq : ∀ x ∈ unitIcc, B12 x = ∫ t in (0 : ℝ)..1, Q.toFun x t * (u_n t * w_n t) :=
        fun x hx ↦ by
          dsimp only [B12]; rw [urysohnDeriv2_apply]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le zero_le_one] at ht; rw [hQ_eq x t ht]; ring
      let uw_c : ℝ → ℝ := fun t ↦
        u_n t * (Set.indicator unitIcc phi t - piecewiseLegendreProj r n phi t)
      have huw_meas : Measurable uw_c :=
        hu_m.mul ((measurable_indicator_of_continuousOn hphi_cd.continuousOn).sub
          (measurable_piecewiseLegendreProj r n phi))
      have huw_eq : ∀ t ∈ unitIcc, uw_c t = u_n t * w_n t := fun t ht ↦ by
        dsimp only [uw_c, w_n]; rw [Set.indicator_of_mem ht]
      have hc : ContinuousOn B12 unitIcc :=
        (Q.continuousOn_integral_mul huw_meas fun t ht ↦ by
          rw [huw_eq t ht, abs_mul]
          exact mul_le_mul (hu_bdd t ht) (hw_bdd t ht) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (sq_nonneg _) hCS_nn)
              (pow_nonneg (gridStep_nonneg n) _))).congr fun x hx ↦ by
          rw [hB12_eq x hx]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le zero_le_one] at ht; rw [huw_eq t ht]
      exact ((M.continuousOn_slice_right hs).mul hc).intervalIntegrable_of_Icc zero_le_one
    have hi22 : IntervalIntegrable (fun x ↦ M.toFun s x * B22 x) volume 0 1 := by
      have hB22_eq : ∀ x ∈ unitIcc,
          B22 x = ∫ t in (0 : ℝ)..1, Q.toFun x t * (piecewiseLegendreProj r n φt t - φt t) ^ 2 :=
        fun x hx ↦ by
          dsimp only [B22, w_n]; rw [urysohnDeriv2_apply]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le zero_le_one] at ht
          have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
            piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
          rw [hQ_eq x t ht, ← hφt_eq t ht, hcongr]; ring
      have hc : ContinuousOn B22 unitIcc :=
        (Q.continuousOn_integral_mul
          (((measurable_piecewiseLegendreProj r n φt).sub hφt_cd.continuous.measurable).pow_const 2)
          fun t ht ↦ by
            rw [abs_pow]
            have h1 : |piecewiseLegendreProj r n φt t - φt t| ≤ Cφ * (gridStep n) ^ r := by
              have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
                piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
              have := hw_bdd t ht
              dsimp only [w_n] at this; rw [← hφt_eq t ht, hcongr] at this
              rwa [abs_sub_comm]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2).congr fun x hx ↦ hB22_eq x hx
      exact ((M.continuousOn_slice_right hs).mul hc).intervalIntegrable_of_Icc zero_le_one
    have hexp : (fun x ↦ M.toFun s x * (B11 x - 2 * B12 x + B22 x)) =
        fun x ↦ (M.toFun s x * B11 x - 2 * (M.toFun s x * B12 x)) + M.toFun s x * B22 x := by
      ext x; ring
    rw [hexp, intervalIntegral.integral_add (hi11.sub (hi12.const_mul 2)) hi22,
      intervalIntegral.integral_sub hi11 (hi12.const_mul 2),
      intervalIntegral.integral_const_mul]
    ring
  have hB22_kernel : resolventOp M.toFun B22 s =
      ∫ t in (0 : ℝ)..1, W₂.toFun s t * (piecewiseLegendreProj r n φt t - φt t) ^ 2 := by
    have hB22_eq : ∀ x ∈ unitIcc,
        B22 x = ∫ t in (0 : ℝ)..1, Q.toFun x t * (piecewiseLegendreProj r n φt t - φt t) ^ 2 :=
      fun x hx ↦ by
        dsimp only [B22, w_n]; rw [urysohnDeriv2_apply]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
          piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
        rw [hQ_eq x t ht, ← hφt_eq t ht, hcongr]; ring
    rw [resolventOp_congr_unitIcc M.toFun hB22_eq hs]
    exact resolventOp_integral_kernel_eq M Q
      (((measurable_piecewiseLegendreProj r n φt).sub hφt_cd.continuous.measurable).pow_const 2)
      (fun t ht ↦ by
        rw [abs_pow]
        have h1 : |piecewiseLegendreProj r n φt t - φt t| ≤ Cφ * (gridStep n) ^ r := by
          have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
            piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
          have := hw_bdd t ht
          dsimp only [w_n] at this; rw [← hφt_eq t ht, hcongr] at this
          rwa [abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2) hs
  rw [hres_split, hB22_kernel]
  have h1 := abs_resolventOp_le M hB11_bdd hs
  have h2 := abs_resolventOp_le M hB12_bdd hs
  have h3 := hC22 n hn_pos s hs
  have htri1 := abs_sub_le
    (resolventOp M.toFun B11 s - 2 * resolventOp M.toFun B12 s +
      ∫ t in (0 : ℝ)..1, W₂.toFun s t * (piecewiseLegendreProj r n φt t - φt t) ^ 2)
    (∫ t in (0 : ℝ)..1, W₂.toFun s t * (piecewiseLegendreProj r n φt t - φt t) ^ 2)
    (coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r))
  have hdiff12 : |(resolventOp M.toFun B11 s - 2 * resolventOp M.toFun B12 s +
      ∫ t in (0 : ℝ)..1, W₂.toFun s t * (piecewiseLegendreProj r n φt t - φt t) ^ 2) -
      ∫ t in (0 : ℝ)..1, W₂.toFun s t * (piecewiseLegendreProj r n φt t - φt t) ^ 2| ≤
      ((1 + M.supBound) * C11 + 2 * ((1 + M.supBound) * C12)) * (gridStep n) ^ (2 * r + 2) := by
    rw [add_sub_cancel_right]
    calc |resolventOp M.toFun B11 s - 2 * resolventOp M.toFun B12 s|
        ≤ |resolventOp M.toFun B11 s| + |2 * resolventOp M.toFun B12 s| := abs_sub _ _
      _ = |resolventOp M.toFun B11 s| + 2 * |resolventOp M.toFun B12 s| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (1 + M.supBound) * (C11 * (gridStep n) ^ (2 * r + 2)) +
          2 * ((1 + M.supBound) * (C12 * (gridStep n) ^ (2 * r + 2))) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = ((1 + M.supBound) * C11 + 2 * ((1 + M.supBound) * C12)) *
            (gridStep n) ^ (2 * r + 2) := by ring
  linarith

/-- Shared decomposition of `(I - K'(φ))⁻¹ K^{(3)}(φ)(x_n^G - φ)^3` into the mixed `u_n` remainder
and the leading `(π_n φ - φ)^3` integral against `W₃ = P + M ⋆ P`. -/
private lemma resolventOp_urysohnDeriv3_cube_split {d r n : ℕ} (hr : 1 ≤ r) (hd : r + 1 ≤ d)
    (hn : 0 < n) (K : GreenUrysohnKernel d) {phi : ℝ → ℝ} {xS : ℕ → ℝ → ℝ}
    (hphi_cd : ContDiffOn ℝ d phi unitIcc)
    (hne : NotEigenvalueOne
      (K.ellStar (extendUnitIcc d phi) (contDiff_extendUnitIcc d hphi_cd)).toFun)
    (hxS_meas : ∀ n, Measurable (xS n))
    (hxS_bdd_all : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B)
    {M0 Cu Cw : ℝ} (hM0_nn : 0 ≤ M0) (hCu_nn : 0 ≤ Cu) (hCw_nn : 0 ≤ Cw)
    (hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ M0)
    (hu_bdd : ∀ t ∈ unitIcc, |piecewiseLegendreProj r n (fun t ↦ xS n t - phi t) t| ≤ Cu)
    (hw_bdd : ∀ t ∈ unitIcc, |phi t - piecewiseLegendreProj r n phi t| ≤ Cw)
    {s : ℝ} (hs : s ∈ unitIcc) :
    let φt : ℝ → ℝ := extendUnitIcc d phi
    let hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
    let M : GreenKernel2D 1 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne).ofLe (by omega)
    let P : GreenKernel2D 1 := (K.pStar (by omega) φt hφt_cd).ofLe (by omega)
    let W₃ : GreenKernel2D 1 := composedGreenKernel M P
    let xG := piecewiseLegendreProj r n (xS n)
    |resolventOp M.toFun
        (urysohnDeriv3 K.κ phi (fun t ↦ xG t - phi t) (fun t ↦ xG t - phi t)
          (fun t ↦ xG t - phi t)) s -
      ∫ t in (0 : ℝ)..1, W₃.toFun s t * (piecewiseLegendreProj r n φt t - φt t) ^ 3| ≤
    (1 + M.supBound) * (K.duBound M0 * (Cu ^ 3 + 3 * Cu ^ 2 * Cw + 3 * Cu * Cw ^ 2)) := by
  have _ := hr
  have _ := hn
  have _ := hM0_nn
  have _ := hCw_nn
  intro φt hφt_cd M P W₃ xG
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hP_eq : ∀ x, ∀ t ∈ unitIcc, P.toFun x t = iteratedDeriv 3 (fun u ↦ K.κ x t u) (phi t) :=
    fun x t ht ↦ by
      have h1 : P.toFun x t = K.du 3 x t (φt t) := rfl
      rw [h1, GreenUrysohnKernel.du_def, hφt_eq t ht]
  obtain ⟨Bn, hBn⟩ := hxS_bdd_all n
  have hxS_int : IntervalIntegrable (xS n) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded (hxS_meas n) fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu; exact hBn u hu
  have hphi_int : IntervalIntegrable phi volume 0 1 :=
    hphi_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one
  let u_n : ℝ → ℝ := piecewiseLegendreProj r n (fun t ↦ xS n t - phi t)
  let w_n : ℝ → ℝ := fun t ↦ phi t - piecewiseLegendreProj r n phi t
  let Rmix : ℝ → ℝ := fun t ↦ u_n t ^ 3 - 3 * u_n t ^ 2 * w_n t + 3 * u_n t * w_n t ^ 2
  let Dφ : ℝ → ℝ := fun t ↦ (piecewiseLegendreProj r n φt t - φt t) ^ 3
  have hcube_eq : ∀ t ∈ unitIcc, (xG t - phi t) ^ 3 = Rmix t + Dφ t := fun t ht ↦ by
    dsimp only [xG, Rmix, Dφ]
    rw [galerkin_sub_eq hxS_int hphi_int t]
    have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
      piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
    change (u_n t - w_n t) ^ 3 = _
    have hw_eq : w_n t = -(piecewiseLegendreProj r n φt t - φt t) := by
      dsimp only [w_n]; rw [← hφt_eq t ht, hcongr]; ring
    rw [hw_eq]; ring
  have hRmix_bdd : ∀ t ∈ unitIcc, |Rmix t| ≤ Cu ^ 3 + 3 * Cu ^ 2 * Cw + 3 * Cu * Cw ^ 2 :=
    fun t ht ↦ by
      dsimp only [Rmix]
      have h1 : |u_n t ^ 3| ≤ Cu ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd t ht) 3
      have h2 : |3 * u_n t ^ 2 * w_n t| ≤ 3 * Cu ^ 2 * Cw := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hu_bdd t ht) 2) (by norm_num))
          (hw_bdd t ht) (abs_nonneg _) (by positivity)
      have h3 : |3 * u_n t * w_n t ^ 2| ≤ 3 * Cu * Cw ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hu_bdd t ht) (by norm_num))
          (pow_le_pow_left₀ (abs_nonneg _) (hw_bdd t ht) 2) (sq_nonneg _) (by positivity)
      have ht1 := abs_add_le (u_n t ^ 3 - 3 * u_n t ^ 2 * w_n t) (3 * u_n t * w_n t ^ 2)
      have ht2 := abs_sub (u_n t ^ 3) (3 * u_n t ^ 2 * w_n t)
      linarith
  have hDφ_bdd : ∀ t ∈ unitIcc, |Dφ t| ≤ Cw ^ 3 := fun t ht ↦ by
    dsimp only [Dφ]; rw [abs_pow]
    have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
      piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
    have h1 : |piecewiseLegendreProj r n φt t - φt t| ≤ Cw := by
      have := hw_bdd t ht
      change |phi t - piecewiseLegendreProj r n phi t| ≤ Cw at this
      rw [← hφt_eq t ht, hcongr] at this
      rwa [abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 3
  let Tmix : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, P.toFun x t * Rmix t
  let TDφ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, P.toFun x t * Dφ t
  let Rmix_c : ℝ → ℝ := fun t ↦
    let uc := piecewiseLegendreProj r n (Set.indicator unitIcc (fun u ↦ xS n u - phi u)) t
    let wc := Set.indicator unitIcc phi t -
      piecewiseLegendreProj r n (Set.indicator unitIcc phi) t
    uc ^ 3 - 3 * uc ^ 2 * wc + 3 * uc * wc ^ 2
  have hRmix_c_meas : Measurable Rmix_c := by
    have huc : Measurable (piecewiseLegendreProj r n
        (Set.indicator unitIcc (fun u ↦ xS n u - phi u))) :=
      measurable_piecewiseLegendreProj r n _
    have hwc : Measurable (fun t ↦ Set.indicator unitIcc phi t -
        piecewiseLegendreProj r n (Set.indicator unitIcc phi) t) :=
      (measurable_indicator_of_continuousOn hphi_cd.continuousOn).sub
        (measurable_piecewiseLegendreProj r n _)
    exact ((huc.pow_const 3).sub ((huc.pow_const 2).const_mul 3 |>.mul hwc)).add
      ((huc.const_mul 3).mul (hwc.pow_const 2))
  have hRmix_c_eq : ∀ t ∈ unitIcc, Rmix_c t = Rmix t := fun t ht ↦ by
    have hc1 : piecewiseLegendreProj r n (Set.indicator unitIcc (fun u ↦ xS n u - phi u)) t =
        u_n t := piecewiseLegendreProj_congr r n (fun u hu ↦ Set.indicator_of_mem hu _) t
    have hc2 : Set.indicator unitIcc phi t -
        piecewiseLegendreProj r n (Set.indicator unitIcc phi) t = w_n t := by
      dsimp only [w_n]; rw [Set.indicator_of_mem ht]; congr 1
      exact piecewiseLegendreProj_congr r n (fun u hu ↦ Set.indicator_of_mem hu _) t
    dsimp only [Rmix_c, Rmix]; rw [hc1, hc2]
  have hDφ_meas : Measurable Dφ :=
    ((measurable_piecewiseLegendreProj r n φt).sub hφt_cd.continuous.measurable).pow_const 3
  have hTmix_cont : ContinuousOn Tmix unitIcc :=
    (P.continuousOn_integral_mul hRmix_c_meas fun t ht ↦ by
      rw [hRmix_c_eq t ht]; exact hRmix_bdd t ht).congr fun x _ ↦
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [hRmix_c_eq t ht]
  have hTDφ_cont : ContinuousOn TDφ unitIcc :=
    P.continuousOn_integral_mul hDφ_meas hDφ_bdd
  have hsplit_op : ∀ x ∈ unitIcc,
      urysohnDeriv3 K.κ phi (fun t ↦ xG t - phi t) (fun t ↦ xG t - phi t)
        (fun t ↦ xG t - phi t) x = Tmix x + TDφ x := fun x hx ↦ by
    rw [urysohnDeriv3_apply]
    dsimp only [Tmix, TDφ]
    have hi1 : IntervalIntegrable (fun t ↦ P.toFun x t * Rmix_c t) volume 0 1 :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (P.continuousOn_slice_right hx) hRmix_c_meas fun t ht ↦ by
          rw [hRmix_c_eq t ht]; exact hRmix_bdd t ht
    have hi2 : IntervalIntegrable (fun t ↦ P.toFun x t * Dφ t) volume 0 1 :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (P.continuousOn_slice_right hx) hDφ_meas hDφ_bdd
    have hTmix_eq : (∫ t in (0 : ℝ)..1, P.toFun x t * Rmix t) =
        ∫ t in (0 : ℝ)..1, P.toFun x t * Rmix_c t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [hRmix_c_eq t ht]
    rw [hTmix_eq, ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [hP_eq x t ht, hRmix_c_eq t ht, show iteratedDeriv 3 (fun u ↦ K.κ x t u) (phi t) *
        (xG t - phi t) * (xG t - phi t) * (xG t - phi t) =
      iteratedDeriv 3 (fun u ↦ K.κ x t u) (phi t) * (xG t - phi t) ^ 3 by ring,
      hcube_eq t ht]; ring
  have hres_lin :
      resolventOp M.toFun
        (urysohnDeriv3 K.κ phi (fun t ↦ xG t - phi t) (fun t ↦ xG t - phi t)
          (fun t ↦ xG t - phi t)) s =
      resolventOp M.toFun Tmix s + resolventOp M.toFun TDφ s := by
    rw [resolventOp_congr_unitIcc M.toFun hsplit_op hs, resolventOp_def, resolventOp_def,
      resolventOp_def, mOp_def, mOp_def, mOp_def]
    have hi1 : IntervalIntegrable (fun x ↦ M.toFun s x * Tmix x) volume 0 1 :=
      ((M.continuousOn_slice_right hs).mul hTmix_cont).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun x ↦ M.toFun s x * TDφ x) volume 0 1 :=
      ((M.continuousOn_slice_right hs).mul hTDφ_cont).intervalIntegrable_of_Icc zero_le_one
    have hexp : (fun x ↦ M.toFun s x * (Tmix x + TDφ x)) =
        fun x ↦ M.toFun s x * Tmix x + M.toFun s x * TDφ x := by ext x; ring
    rw [hexp, intervalIntegral.integral_add hi1 hi2]; ring
  have hTDφ_ker : resolventOp M.toFun TDφ s =
      ∫ t in (0 : ℝ)..1, W₃.toFun s t * (piecewiseLegendreProj r n φt t - φt t) ^ 3 :=
    resolventOp_integral_kernel_eq M P hDφ_meas hDφ_bdd hs
  rw [hres_lin, hTDφ_ker, add_sub_cancel_right]
  have hTmix_bdd : ∀ x ∈ unitIcc,
      |Tmix x| ≤ K.duBound M0 * (Cu ^ 3 + 3 * Cu ^ 2 * Cw + 3 * Cu * Cw ^ 2) := fun x hx ↦ by
    dsimp only [Tmix]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ P.toFun x t * Rmix t) (a := 0) (b := 1)
      (C := K.duBound M0 * (Cu ^ 3 + 3 * Cu ^ 2 * Cw + 3 * Cu * Cw ^ 2)) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have ht' := Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs, abs_mul, hP_eq x t ht']
        exact mul_le_mul (K.abs_du_le_duBound (i := 3) (by omega) hx ht' (hphi_bdd t ht'))
          (hRmix_bdd t ht') (abs_nonneg _) (K.duBound_nonneg M0)
    simpa [Real.norm_eq_abs] using hbd
  exact abs_resolventOp_le M hTmix_bdd hs

/-- **Lemma 2.3 (`lem:2` of Section 2.3, case $r = 1$)**:
for $r = 1$, $d \ge 3$, $f \in C^d([0, 1])$, and $s \in [0, 1]$,
$\bigl|(I - \mathcal{K}'(\varphi))^{-1}\mathcal{K}^{(3)}(\varphi)(x_n^G - \varphi)^3(s)\bigr|
\le C h^4$. -/
theorem lem_2_3_cubic_resolvent_expansion_r1 {d : ℕ} (hd : 3 ≤ d)
    (K : GreenUrysohnKernel d) {f phi : ℝ → ℝ} {xS : ℕ → ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ d f unitIcc)
    (hphi_meas : Measurable phi)
    (hphi_bdd : ∃ B, ∀ t ∈ unitIcc, |phi t| ≤ B)
    (hne : NotEigenvalueOne (fun s t ↦ K.ell s t (phi t)))
    (hsol_phi : IsUrysohnSolution K.κ f phi)
    (hxS_meas : ∀ n, Measurable (xS n))
    (hxS_bdd_all : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B)
    (hsol_xS : ∃ N_sol > 0, ∀ n ≥ N_sol, IsIteratedGalerkinSolution K.κ 1 n f (xS n))
    (hxS_conv : Tendsto (fun n ↦ supNormIcc (fun t ↦ xS n t - phi t)) atTop (nhds 0)) :
    let hphi_cd := contDiffOn_of_isUrysohnSolution K hf_cd hphi_meas hphi_bdd hsol_phi
    let φt : ℝ → ℝ := extendUnitIcc d phi
    let hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
    let hne' := notEigenvalueOne_ellStar_extendUnitIcc K hphi_cd hne
    let M : GreenKernel2D 1 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ s ∈ unitIcc,
      let xG := piecewiseLegendreProj 1 n (xS n)
      |resolventOp M.toFun
          (urysohnDeriv3 K.κ phi (fun t ↦ xG t - phi t) (fun t ↦ xG t - phi t)
            (fun t ↦ xG t - phi t)) s| ≤ C * (gridStep n) ^ 4 := by
  intro hphi_cd φt hφt_cd hne' M
  obtain ⟨CS, N₀, hCS_nn, hN₀, hCS⟩ := iteratedGalerkin_supNorm_bound le_rfl (by omega) K hf_cd
    hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  obtain ⟨M0, Mr, hM0_nn, hMr_nn, hphi_bdd_M0, hMr_bdd⟩ :=
    exists_phi_and_deriv_bounds (by omega : 1 ≤ d) hphi_cd
  set Cφ : ℝ := ((1 + (1 : ℝ) ^ 2) / ((1 - 1)! : ℝ)) * Mr
  have hCφ_nn : 0 ≤ Cφ := by positivity
  let P : GreenKernel2D 1 := (K.pStar (by omega) φt hφt_cd).ofLe (by omega)
  let W₃ : GreenKernel2D 1 := composedGreenKernel M P
  obtain ⟨C213, hC213_nn, hC213⟩ := asymptotic_M3_cube_r1 W₃
    (hφt_cd.of_le (by exact_mod_cast (by omega : 2 ≤ d)))
  set Cmix : ℝ := ((1 : ℝ) ^ 2 * CS) ^ 3 + 3 * ((1 : ℝ) ^ 2 * CS) ^ 2 * Cφ +
    3 * ((1 : ℝ) ^ 2 * CS) * Cφ ^ 2
  have hCu0_nn : 0 ≤ (1 : ℝ) ^ 2 * CS := mul_nonneg (sq_nonneg _) hCS_nn
  have hCmix_nn : 0 ≤ Cmix := add_nonneg
    (add_nonneg (pow_nonneg hCu0_nn 3)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCφ_nn))
    (mul_nonneg (mul_nonneg (by norm_num) hCu0_nn) (sq_nonneg Cφ))
  refine ⟨(1 + M.supBound) * (K.duBound M0 * Cmix) + C213, N₀,
    add_nonneg (mul_nonneg (by linarith [M.supBound_nonneg])
      (mul_nonneg (K.duBound_nonneg M0) hCmix_nn)) hC213_nn, hN₀, fun n hn s hs ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
  dsimp only
  have hu_bdd : ∀ t ∈ unitIcc,
      |piecewiseLegendreProj 1 n (fun t ↦ xS n t - phi t) t| ≤
        (1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2 := fun t ht ↦
    (abs_piecewiseLegendreProj_le 1 n (fun u hu ↦ by simpa using hCS n hn u hu) ht).trans_eq
      (by ring)
  have hw_bdd : ∀ t ∈ unitIcc, |phi t - piecewiseLegendreProj 1 n phi t| ≤ Cφ * gridStep n :=
    fun t ht ↦ by
      have hcongr : piecewiseLegendreProj 1 n phi t = piecewiseLegendreProj 1 n φt t :=
        piecewiseLegendreProj_congr 1 n (fun u hu ↦ (hφt_eq u hu).symm) t
      rw [← hφt_eq t ht, hcongr]
      have hb := abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl 1) hn_pos
        (hφt_cd.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ d))) hMr_bdd ht
      refine hb.trans_eq ?_
      dsimp only [Cφ]; simp only [Nat.cast_one, one_pow, pow_one]
  have hsplit := resolventOp_urysohnDeriv3_cube_split (r := 1) (n := n) le_rfl (by omega) hn_pos
    K hphi_cd hne' hxS_meas hxS_bdd_all hM0_nn
    (mul_nonneg (mul_nonneg (sq_nonneg _) hCS_nn) (pow_nonneg (gridStep_nonneg n) _))
    (mul_nonneg hCφ_nn (gridStep_nonneg n)) hphi_bdd_M0 hu_bdd hw_bdd hs
  dsimp only at hsplit
  have hmix_alg :
      ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2) ^ 3 +
      3 * ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2) ^ 2 * (Cφ * gridStep n) +
      3 * ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2) * (Cφ * gridStep n) ^ 2 ≤
      Cmix * (gridStep n) ^ 4 := by
    have hp6 : (gridStep n) ^ 6 ≤ (gridStep n) ^ 4 :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
    have hp5 : (gridStep n) ^ 5 ≤ (gridStep n) ^ 4 :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
    calc ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2) ^ 3 +
          3 * ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2) ^ 2 * (Cφ * gridStep n) +
          3 * ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2) * (Cφ * gridStep n) ^ 2
        = ((1 : ℝ) ^ 2 * CS) ^ 3 * (gridStep n) ^ 6 +
          3 * ((1 : ℝ) ^ 2 * CS) ^ 2 * Cφ * (gridStep n) ^ 5 +
          3 * ((1 : ℝ) ^ 2 * CS) * Cφ ^ 2 * (gridStep n) ^ 4 := by ring
      _ ≤ ((1 : ℝ) ^ 2 * CS) ^ 3 * (gridStep n) ^ 4 +
          3 * ((1 : ℝ) ^ 2 * CS) ^ 2 * Cφ * (gridStep n) ^ 4 +
          3 * ((1 : ℝ) ^ 2 * CS) * Cφ ^ 2 * (gridStep n) ^ 4 := by gcongr
      _ = Cmix * (gridStep n) ^ 4 := by dsimp only [Cmix]; ring
  have h1 : (1 + M.supBound) * (K.duBound M0 *
      (((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2) ^ 3 +
       3 * ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2) ^ 2 * (Cφ * gridStep n) +
       3 * ((1 : ℝ) ^ 2 * CS * (gridStep n) ^ 2) * (Cφ * gridStep n) ^ 2)) ≤
      (1 + M.supBound) * (K.duBound M0 * Cmix) * (gridStep n) ^ 4 := by
    have hnn : 0 ≤ (1 + M.supBound) * K.duBound M0 :=
      mul_nonneg (by linarith [M.supBound_nonneg]) (K.duBound_nonneg M0)
    calc (1 + M.supBound) * (K.duBound M0 * _)
        = ((1 + M.supBound) * K.duBound M0) * _ := by ring
      _ ≤ ((1 + M.supBound) * K.duBound M0) * (Cmix * (gridStep n) ^ 4) :=
          mul_le_mul_of_nonneg_left hmix_alg hnn
      _ = (1 + M.supBound) * (K.duBound M0 * Cmix) * (gridStep n) ^ 4 := by ring
  have h2 := hC213 n hn_pos s hs
  have htri := abs_sub_le
    (resolventOp M.toFun
      (urysohnDeriv3 K.κ phi (fun t ↦ piecewiseLegendreProj 1 n (xS n) t - phi t)
        (fun t ↦ piecewiseLegendreProj 1 n (xS n) t - phi t)
        (fun t ↦ piecewiseLegendreProj 1 n (xS n) t - phi t)) s)
    (∫ t in (0 : ℝ)..1, W₃.toFun s t * (piecewiseLegendreProj 1 n φt t - φt t) ^ 3) 0
  simp only [sub_zero] at htri
  linarith

/-- **Lemma 2.3 (`lem:2` of Section 2.3, case $r \ge 2$)**:
for $r \ge 2$, $d \ge r + 1$, $f \in C^d([0, 1])$, and $s \in [0, 1]$,
$\bigl|(I - \mathcal{K}'(\varphi))^{-1}\mathcal{K}^{(3)}(\varphi)(x_n^G - \varphi)^3(s) -
\mathcal{V}_2(\varphi)(s)\, h^{3r}\bigr| \le C\, h^{3r + 1}$. -/
theorem lem_2_3_cubic_resolvent_expansion_ge2 {d r : ℕ} (hr : 2 ≤ r) (hd : r + 1 ≤ d)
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
    let M : GreenKernel2D 1 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
    let P : GreenKernel2D 1 := (K.pStar (by omega) φt hφt_cd).ofLe (by omega)
    let W₃ : GreenKernel2D 1 := composedGreenKernel M P
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ s ∈ unitIcc,
      let xG := piecewiseLegendreProj r n (xS n)
      |resolventOp M.toFun
          (urysohnDeriv3 K.κ phi (fun t ↦ xG t - phi t) (fun t ↦ xG t - phi t)
            (fun t ↦ xG t - phi t)) s -
        coeffV2 r W₃.toFun φt s * (gridStep n) ^ (3 * r)| ≤ C * (gridStep n) ^ (3 * r + 1) := by
  intro hphi_cd φt hφt_cd hne' M P W₃
  obtain ⟨CS, N₀, hCS_nn, hN₀, hCS⟩ := iteratedGalerkin_supNorm_bound (by omega) (by omega) K
    hf_cd hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hrd : r ≤ d := by omega
  obtain ⟨M0, Mr, Cφ, hM0_nn, hMr_nn, hCφ_nn, hCφ_eq, hphi_bdd_M0, hMr_bdd⟩ :=
    exists_phi_proj_bounds hrd hphi_cd
  obtain ⟨Cv2, hCv2_nn, hCv2⟩ := asymptotic_M3_cube (by omega : 1 ≤ r) W₃
    (hφt_cd.of_le (by exact_mod_cast hd))
  set Cu0 : ℝ := (r : ℝ) ^ 2 * CS
  have hCu0_nn : 0 ≤ Cu0 := mul_nonneg (sq_nonneg _) hCS_nn
  set Cmix : ℝ := Cu0 ^ 3 + 3 * Cu0 ^ 2 * Cφ + 3 * Cu0 * Cφ ^ 2
  have hCmix_nn : 0 ≤ Cmix := add_nonneg
    (add_nonneg (pow_nonneg hCu0_nn 3)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Cu0)) hCφ_nn))
    (mul_nonneg (mul_nonneg (by norm_num) hCu0_nn) (sq_nonneg Cφ))
  refine ⟨(1 + M.supBound) * (K.duBound M0 * Cmix) + Cv2, N₀,
    add_nonneg (mul_nonneg (by linarith [M.supBound_nonneg])
      (mul_nonneg (K.duBound_nonneg M0) hCmix_nn)) hCv2_nn, hN₀, fun n hn s hs ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
  dsimp only
  have hmin_eq : min (r + 2) (2 * r) = r + 2 := by omega
  have hu_bdd : ∀ t ∈ unitIcc,
      |piecewiseLegendreProj r n (fun t ↦ xS n t - phi t) t| ≤
        Cu0 * (gridStep n) ^ (r + 2) := fun t ht ↦ by
    have h1 := abs_piecewiseLegendreProj_le r n (fun u hu ↦ by
      simpa [hmin_eq] using hCS n hn u hu) ht
    exact h1.trans_eq (by dsimp only [Cu0]; ring)
  have hw_bdd : ∀ t ∈ unitIcc,
      |phi t - piecewiseLegendreProj r n phi t| ≤ Cφ * (gridStep n) ^ r := fun t ht ↦ by
      have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
        piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
      rw [← hφt_eq t ht, hcongr, hCφ_eq]
      exact abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl r) hn_pos
        (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd ht
  have hsplit := resolventOp_urysohnDeriv3_cube_split (by omega : 1 ≤ r) hd hn_pos K
    hphi_cd hne' hxS_meas hxS_bdd_all hM0_nn
    (mul_nonneg hCu0_nn (pow_nonneg (gridStep_nonneg n) _))
    (mul_nonneg hCφ_nn (pow_nonneg (gridStep_nonneg n) _)) hphi_bdd_M0 hu_bdd hw_bdd hs
  dsimp only at hsplit
  have hmix_alg :
      (Cu0 * (gridStep n) ^ (r + 2)) ^ 3 +
      3 * (Cu0 * (gridStep n) ^ (r + 2)) ^ 2 * (Cφ * (gridStep n) ^ r) +
      3 * (Cu0 * (gridStep n) ^ (r + 2)) * (Cφ * (gridStep n) ^ r) ^ 2 ≤
      Cmix * (gridStep n) ^ (3 * r + 1) := by
    have hp1 : (gridStep n) ^ (3 * r + 6) ≤ (gridStep n) ^ (3 * r + 1) :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
    have hp2 : (gridStep n) ^ (3 * r + 4) ≤ (gridStep n) ^ (3 * r + 1) :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
    have hp3 : (gridStep n) ^ (3 * r + 2) ≤ (gridStep n) ^ (3 * r + 1) :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
    have he1 : ((gridStep n) ^ (r + 2)) ^ 3 = (gridStep n) ^ (3 * r + 6) := by
      rw [← pow_mul]; congr 1; omega
    have he2 : ((gridStep n) ^ (r + 2)) ^ 2 * (gridStep n) ^ r = (gridStep n) ^ (3 * r + 4) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have he3 : (gridStep n) ^ (r + 2) * ((gridStep n) ^ r) ^ 2 = (gridStep n) ^ (3 * r + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc (Cu0 * (gridStep n) ^ (r + 2)) ^ 3 +
          3 * (Cu0 * (gridStep n) ^ (r + 2)) ^ 2 * (Cφ * (gridStep n) ^ r) +
          3 * (Cu0 * (gridStep n) ^ (r + 2)) * (Cφ * (gridStep n) ^ r) ^ 2
        = Cu0 ^ 3 * (gridStep n) ^ (3 * r + 6) +
          3 * Cu0 ^ 2 * Cφ * (gridStep n) ^ (3 * r + 4) +
          3 * Cu0 * Cφ ^ 2 * (gridStep n) ^ (3 * r + 2) := by
            rw [mul_pow, mul_pow, mul_pow]
            linear_combination Cu0 ^ 3 * he1 + 3 * Cu0 ^ 2 * Cφ * he2 + 3 * Cu0 * Cφ ^ 2 * he3
      _ ≤ Cu0 ^ 3 * (gridStep n) ^ (3 * r + 1) +
          3 * Cu0 ^ 2 * Cφ * (gridStep n) ^ (3 * r + 1) +
          3 * Cu0 * Cφ ^ 2 * (gridStep n) ^ (3 * r + 1) := by gcongr
      _ = Cmix * (gridStep n) ^ (3 * r + 1) := by dsimp only [Cmix]; ring
  have h1 : (1 + M.supBound) * (K.duBound M0 *
      ((Cu0 * (gridStep n) ^ (r + 2)) ^ 3 +
       3 * (Cu0 * (gridStep n) ^ (r + 2)) ^ 2 * (Cφ * (gridStep n) ^ r) +
       3 * (Cu0 * (gridStep n) ^ (r + 2)) * (Cφ * (gridStep n) ^ r) ^ 2)) ≤
      (1 + M.supBound) * (K.duBound M0 * Cmix) * (gridStep n) ^ (3 * r + 1) := by
    have hnn : 0 ≤ (1 + M.supBound) * K.duBound M0 :=
      mul_nonneg (by linarith [M.supBound_nonneg]) (K.duBound_nonneg M0)
    calc (1 + M.supBound) * (K.duBound M0 * _)
        = ((1 + M.supBound) * K.duBound M0) * _ := by ring
      _ ≤ ((1 + M.supBound) * K.duBound M0) * (Cmix * (gridStep n) ^ (3 * r + 1)) :=
          mul_le_mul_of_nonneg_left hmix_alg hnn
      _ = (1 + M.supBound) * (K.duBound M0 * Cmix) * (gridStep n) ^ (3 * r + 1) := by ring
  have h2 := hCv2 n hn_pos s hs
  have htri := abs_sub_le
    (resolventOp M.toFun
      (urysohnDeriv3 K.κ phi (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
        (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
        (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)) s)
    (∫ t in (0 : ℝ)..1, W₃.toFun s t * (piecewiseLegendreProj r n φt t - φt t) ^ 3)
    (coeffV2 r W₃.toFun φt s * (gridStep n) ^ (3 * r))
  linarith

end Papers.arxiv_2012_08879
