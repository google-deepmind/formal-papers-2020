module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.QuadraticCubicLemmas

/-!
# Nonlinear and Projection Remainder Propositions (`prop:1` and `prop:2`)

Proves from first principles under standard Lean axioms Propositions 3.1 and 3.2 of G. Rakshit,
A. S. Rane, and K. Patil, *"Richardson extrapolation for the iterated Galerkin solution of Urysohn
integral equations with Green's kernels"* (`arXiv:2012.08879v1`):

1. **Proposition 3.1 (`prop:1`)**:
   $(I - \mathcal{K}'(\varphi))^{-1}\bigl[\mathcal{K}(x_n^G) - \mathcal{K}(\varphi) -
   \mathcal{K}'(\varphi)(x_n^G - \varphi)\bigr](s) =
   \frac{1}{2}\mathcal{V}_1(\varphi)(s)\,h^{2r} + O(h^{2r+2})$ uniformly on $[0, 1]$.
2. **Proposition 3.2 (`prop:2`)**:
   $\mathcal{M}(I - \pi_n)\bigl[\mathcal{K}(x_n^G) - \mathcal{K}(\varphi) -
   \mathcal{K}'(\varphi)(x_n^G - \varphi)\bigr](t_i) = O(h^{2r+2})$ at every partition point
   $t_i = i/n$.

## Main declarations

* `Papers.«arxiv-2012.08879».prop_3_1_nonlinear_taylor_expansion`,
  `Papers.«arxiv-2012.08879».prop_3_2_proj_nonlinear_rem_partition`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 3 (`prop:1`, `eq:2.7`, `prop:2`, `eq:3.4`–`eq:3.8`).

## Formalization notes

* In Proposition 3.1 (`main.tex:708, 742, 746, 750`), the factor $\frac{1}{2}$ from
  $\frac{1}{2}(I - \mathcal{K}'(\varphi))^{-1}\mathcal{K}''(\varphi)(x_n^G - \varphi)^2$
  (`main.tex:736`) was omitted when substituting Lemma 2.2; the exact leading coefficient is
  $\frac{1}{2}\mathcal{V}_1(\varphi)(s)$.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Shared Helpers -/

lemma exists_phi_bounds_unitIcc {d r : ℕ} (hrd : r ≤ d) {phi : ℝ → ℝ}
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

private lemma abs_resolventOp_unit_le {d : ℕ} (M : GreenKernel2D d) {g : ℝ → ℝ} {B : ℝ}
    (hg : ∀ x ∈ unitIcc, |g x| ≤ B) {s : ℝ} (hs : s ∈ unitIcc) :
    |resolventOp M.toFun g s| ≤ (1 + M.supBound) * B := by
  have hB_nn : 0 ≤ B := (abs_nonneg (g 0)).trans (hg 0 ⟨le_rfl, zero_le_one⟩)
  rw [resolventOp_def, mOp_def]
  have hint_bd : |∫ t in (0 : ℝ)..1, M.toFun s t * g t| ≤ M.supBound * B := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ M.toFun s t * g t) (a := 0) (b := 1) (C := M.supBound * B) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have ht' := Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (M.abs_toFun_le_supBound hs ht') (hg t ht') (abs_nonneg _)
          M.supBound_nonneg
    simpa [Real.norm_eq_abs] using hbd
  calc |g s + ∫ t in (0 : ℝ)..1, M.toFun s t * g t|
      ≤ |g s| + |∫ t in (0 : ℝ)..1, M.toFun s t * g t| := abs_add_le _ _
    _ ≤ B + M.supBound * B := add_le_add (hg s hs) hint_bd
    _ = (1 + M.supBound) * B := by ring

/-- Self-adjointness and idempotence of $I - \pi_n$ on $[0, 1]$ for functions continuous on
$[0, 1]$. -/
lemma integral_mul_sub_piecewiseLegendreProj_eq_of_continuousOn (r : ℕ) {n : ℕ} (hn : 0 < n)
    {x y : ℝ → ℝ} {Mx My : ℝ} (hx_cont : ContinuousOn x unitIcc)
    (hy_cont : ContinuousOn y unitIcc)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ Mx) (hy_bdd : ∀ t ∈ unitIcc, |y t| ≤ My) :
    ∫ t in (0 : ℝ)..1, x t * (y t - piecewiseLegendreProj r n y t) =
      ∫ t in (0 : ℝ)..1, (x t - piecewiseLegendreProj r n x t) *
        (y t - piecewiseLegendreProj r n y t) := by
  let xc : ℝ → ℝ := Set.indicator unitIcc x
  let yc : ℝ → ℝ := Set.indicator unitIcc y
  have hxc_m : Measurable xc := measurable_indicator_of_continuousOn hx_cont
  have hyc_m : Measurable yc := measurable_indicator_of_continuousOn hy_cont
  have hxc_b : ∀ t ∈ unitIcc, |xc t| ≤ Mx := fun t ht ↦ by
    dsimp only [xc]; rw [Set.indicator_of_mem ht]; exact hx_bdd t ht
  have hyc_b : ∀ t ∈ unitIcc, |yc t| ≤ My := fun t ht ↦ by
    dsimp only [yc]; rw [Set.indicator_of_mem ht]; exact hy_bdd t ht
  have hL : ∫ t in (0 : ℝ)..1, x t * (y t - piecewiseLegendreProj r n y t) =
      ∫ t in (0 : ℝ)..1, xc t * (yc t - piecewiseLegendreProj r n yc t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hpy : piecewiseLegendreProj r n yc t = piecewiseLegendreProj r n y t :=
      piecewiseLegendreProj_congr r n (fun u hu ↦ Set.indicator_of_mem (s := unitIcc) hu _) t
    dsimp only [xc, yc]
    rw [Set.indicator_of_mem (s := unitIcc) ht, Set.indicator_of_mem (s := unitIcc) ht, hpy]
  have hR : ∫ t in (0 : ℝ)..1, (x t - piecewiseLegendreProj r n x t) *
        (y t - piecewiseLegendreProj r n y t) =
      ∫ t in (0 : ℝ)..1, (xc t - piecewiseLegendreProj r n xc t) *
        (yc t - piecewiseLegendreProj r n yc t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hpx : piecewiseLegendreProj r n xc t = piecewiseLegendreProj r n x t :=
      piecewiseLegendreProj_congr r n (fun u hu ↦ Set.indicator_of_mem (s := unitIcc) hu _) t
    have hpy : piecewiseLegendreProj r n yc t = piecewiseLegendreProj r n y t :=
      piecewiseLegendreProj_congr r n (fun u hu ↦ Set.indicator_of_mem (s := unitIcc) hu _) t
    dsimp only [xc, yc]
    rw [Set.indicator_of_mem (s := unitIcc) ht, Set.indicator_of_mem (s := unitIcc) ht, hpx, hpy]
  rw [hL, hR]
  exact integral_mul_sub_piecewiseLegendreProj_eq r hn hxc_m hyc_m hxc_b hyc_b

/-- At any partition point $t_i = i/n$ ($0 \le i \le n$), the slice $x \mapsto M(t_i, x)$ is smooth
on every open cell $(j/n, (j+1)/n)$, so $\|(I - \pi_n)(M(t_i, \cdot))\|_\infty \le C_M h^r$. -/
lemma abs_greenKernel_slice_sub_proj_le {r n i : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (hi : i ≤ n) (M : GreenKernel2D r) {x : ℝ} (hx : x ∈ unitIcc) :
    |M.toFun (gridPt n i) x - piecewiseLegendreProj r n (fun t ↦ M.toFun (gridPt n i) t) x| ≤
      ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * M.derivTBound r * (gridStep n) ^ r := by
  have _ := hr
  rw [piecewiseLegendreProj_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  set j := cellIdx n x
  have hj : j < n := cellIdx_lt hn x
  have hx_cell : x ∈ cellIcc n j := mem_cellIcc_cellIdx hn hx
  set s := gridPt n i
  have hs : s ∈ unitIcc := gridPt_mem_unitIcc hi
  have hdisj : gridPt n (j + 1) ≤ s ∨ s ≤ gridPt n j := by
    rcases le_or_gt (j + 1) i with h1 | h2
    · exact Or.inl (gridPt_mono n h1)
    · exact Or.inr (gridPt_mono n (by omega))
  have hM_cd : ContDiffOn ℝ r (fun t ↦ M.toFun s t) (cellIcc n j) := by
    rcases hdisj with hle | hge
    · exact M.contDiffOn_slice_left_of_le hs (gridPt_mem_unitIcc (Nat.le_of_lt hj)).1 hle
    · exact M.contDiffOn_slice_right_of_le hs hge (gridPt_mem_unitIcc (Nat.succ_le_of_lt hj)).2
  exact abs_sub_cellLegendreProj_le_of_contDiffOn (le_refl r) hn hM_cd
    (fun u hu ↦ M.abs_iteratedDerivWithin_slice_le_of_disjoint (le_refl r) hn hj hs hdisj hu)
    hx_cell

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

/-! ### 2. Proposition 3.1 (`prop:1`) -/

private lemma intervalIntegrable_xS_and_phi {d : ℕ} {phi xSn : ℝ → ℝ}
    (hphi_cd : ContDiffOn ℝ d phi unitIcc) (hxSn_meas : Measurable xSn)
    (hxSn_bdd : ∃ B, ∀ t ∈ unitIcc, |xSn t| ≤ B) :
    IntervalIntegrable xSn volume 0 1 ∧ IntervalIntegrable phi volume 0 1 := by
  obtain ⟨Bn, hBn⟩ := hxSn_bdd
  exact ⟨intervalIntegrable_of_measurable_bounded hxSn_meas fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu; exact hBn u hu,
    hphi_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one⟩

private lemma abs_le_add_of_sub_le {a b A B : ℝ} (hab : |a - b| ≤ A) (hb : |b| ≤ B) :
    |a| ≤ A + B := by
  calc |a| = |(a - b) + b| := by ring_nf
    _ ≤ |a - b| + |b| := abs_add_le _ _
    _ ≤ A + B := add_le_add hab hb

private lemma extendUnitIcc_bounds_aux {d : ℕ} {phi xG : ℝ → ℝ} {M0 CG step : ℝ}
    (hCG_nn : 0 ≤ CG) (hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ M0)
    (hxG_sub_bdd : ∀ t ∈ unitIcc, |xG t - phi t| ≤ CG * step)
    (hxG_sub_CG : ∀ t ∈ unitIcc, |xG t - phi t| ≤ CG) :
    (∀ t ∈ unitIcc, |xG t| ≤ M0 + CG) ∧
    (∀ t ∈ unitIcc, |extendUnitIcc d phi t| ≤ M0 + CG) ∧
    (∀ t ∈ unitIcc, |xG t - extendUnitIcc d phi t| ≤ CG * step) ∧
    (∀ t ∈ unitIcc, |xG t - extendUnitIcc d phi t| ≤ CG) :=
  ⟨fun t ht ↦ (abs_le_add_of_sub_le (hxG_sub_CG t ht) (hphi_bdd t ht)).trans_eq (add_comm CG M0),
   fun t ht ↦ by rw [extendUnitIcc_eq_on d phi ht]; linarith [hphi_bdd t ht],
   fun t ht ↦ by rw [extendUnitIcc_eq_on d phi ht]; exact hxG_sub_bdd t ht,
   fun t ht ↦ by rw [extendUnitIcc_eq_on d phi ht]; exact hxG_sub_CG t ht⟩

private lemma urysohnOp_extendUnitIcc (d : ℕ) (κ : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    urysohnOp κ phi x = urysohnOp κ (extendUnitIcc d phi) x := by
  rw [urysohnOp_apply, urysohnOp_apply]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le zero_le_one] at hu; rw [extendUnitIcc_eq_on d phi hu]

private lemma urysohnDeriv1_extendUnitIcc (d : ℕ) (κ : ℝ → ℝ → ℝ → ℝ) (phi xG : ℝ → ℝ) (x : ℝ) :
    urysohnDeriv1 κ phi (fun u ↦ xG u - phi u) x =
      urysohnDeriv1 κ (extendUnitIcc d phi) (fun u ↦ xG u - extendUnitIcc d phi u) x := by
  rw [urysohnDeriv1_apply, urysohnDeriv1_apply]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le zero_le_one] at hu; rw [extendUnitIcc_eq_on d phi hu]

private lemma continuousOn_urysohn_taylor_base {d : ℕ} (hd : 1 ≤ d)
    (K : GreenUrysohnKernel d) {phi xG : ℝ → ℝ} {RG CG : ℝ}
    (hphi_cd : ContDiffOn ℝ d phi unitIcc)
    (hxG_meas : Measurable xG)
    (hxG_bdd : ∀ t ∈ unitIcc, |xG t| ≤ RG)
    (hφt_bdd : ∀ t ∈ unitIcc, |extendUnitIcc d phi t| ≤ RG)
    (hxG_sub_φt_CG : ∀ t ∈ unitIcc, |xG t - extendUnitIcc d phi t| ≤ CG) :
    ContinuousOn (fun x ↦ urysohnOp K.κ xG x - urysohnOp K.κ phi x -
      urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) x) unitIcc := by
  let φt : ℝ → ℝ := extendUnitIcc d phi
  have hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
  have hφt_meas : Measurable φt := hφt_cd.continuous.measurable
  have hKxG : ContinuousOn (urysohnOp K.κ xG) unitIcc :=
    K.continuousOn_urysohnOp hxG_meas hxG_bdd
  have hKphi : ContinuousOn (urysohnOp K.κ phi) unitIcc :=
    (K.continuousOn_urysohnOp hφt_meas hφt_bdd).congr fun x _ ↦
      urysohnOp_extendUnitIcc d K.κ phi x
  have hD1 : ContinuousOn (urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u)) unitIcc := by
    let L_loc : GreenKernel2D 1 := (K.ellStar φt hφt_cd).ofLe hd
    refine (L_loc.continuousOn_integral_mul (hxG_meas.sub hφt_meas) fun u hu ↦
      hxG_sub_φt_CG u hu).congr fun x _ ↦ ?_
    rw [urysohnDeriv1_apply]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have h1 : L_loc.toFun x u = K.du 1 x u (φt u) := rfl
    rw [h1, GreenUrysohnKernel.du_def, Pi.sub_apply]
    dsimp only [φt]
    rw [extendUnitIcc_eq_on d phi hu]
  exact (hKxG.sub hKphi).sub hD1

/-- **Proposition 3.1 (`prop:1` of Section 3)**:
for $r \ge 1$, $d \ge \max(r + 2, 3)$, $f \in C^d([0, 1])$, and $s \in [0, 1]$,
$$\Bigl|(I - \mathcal{K}'(\varphi))^{-1}\bigl[\mathcal{K}(x_n^G) - \mathcal{K}(\varphi) -
  \mathcal{K}'(\varphi)(x_n^G - \varphi)\bigr](s) -
  \frac{1}{2}\mathcal{V}_1(\varphi)(s)\,h^{2r}\Bigr| \le C\,h^{2r+2}.$$ -/
theorem prop_3_1_nonlinear_taylor_expansion {d r : ℕ} (hr : 1 ≤ r) (hd : max (r + 2) 3 ≤ d)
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
          (fun t ↦ urysohnOp K.κ xG t - urysohnOp K.κ phi t -
            urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t) s -
        (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)| ≤
      C * (gridStep n) ^ (2 * r + 2) := by
  intro hphi_cd φt hφt_cd hne' M Q W₂
  obtain ⟨CS, NS, hCS_nn, hNS_pos, hCS⟩ := iteratedGalerkin_supNorm_bound hr (by omega) K hf_cd
    hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hrd : r ≤ d := by omega
  obtain ⟨M0, Mr, hM0_nn, hMr_nn, hphi_bdd_M0, hMr_bdd⟩ := exists_phi_bounds_unitIcc hrd hphi_cd
  set Cφ : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr
  have hCφ_nn : 0 ≤ Cφ := by positivity
  set CG : ℝ := (r : ℝ) ^ 2 * CS + Cφ
  have hCG_nn : 0 ≤ CG := by positivity
  set RG : ℝ := M0 + CG
  have hRG_nn : 0 ≤ RG := by linarith
  obtain ⟨C22, N22, hC22_nn, hN22_pos, hC22⟩ := lem_2_2_quadratic_resolvent_expansion hr hd K
    hf_cd hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  dsimp only at hC22
  set Crem4 : ℝ := (1 + M.supBound) * ((1 / 24 : ℝ) * K.duBound RG * CG ^ 4)
  have hCrem4_nn : 0 ≤ Crem4 := mul_nonneg (by linarith [M.supBound_nonneg])
    (mul_nonneg (mul_nonneg (by norm_num) (K.duBound_nonneg RG)) (pow_nonneg hCG_nn 4))
  have hcubic_exists : ∃ (Ccub : ℝ) (Ncub : ℕ), 0 ≤ Ccub ∧ 0 < Ncub ∧ ∀ n ≥ Ncub, ∀ s ∈ unitIcc,
      let xG := piecewiseLegendreProj r n (xS n)
      |(1 / 6 : ℝ) * resolventOp M.toFun
        (urysohnDeriv3 K.κ phi (fun t ↦ xG t - phi t) (fun t ↦ xG t - phi t)
          (fun t ↦ xG t - phi t)) s| ≤ Ccub * (gridStep n) ^ (2 * r + 2) := by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · obtain ⟨C23, N23, hC23_nn, hN23_pos, hC23⟩ := lem_2_3_cubic_resolvent_expansion_r1
        (by omega) K hf_cd hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
      dsimp only at hC23
      refine ⟨(1 / 6 : ℝ) * C23, N23, by positivity, hN23_pos, fun n hn s hs ↦ ?_⟩
      dsimp only
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have hb := hC23 n hn s hs
      calc (1 / 6 : ℝ) * |resolventOp M.toFun _ s| ≤ (1 / 6 : ℝ) * (C23 * (gridStep n) ^ 4) :=
            mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = (1 / 6 : ℝ) * C23 * (gridStep n) ^ (2 * 1 + 2) := by ring
    · obtain ⟨C23, N23, hC23_nn, hN23_pos, hC23⟩ := lem_2_3_cubic_resolvent_expansion_ge2
        (by omega) (by omega) K hf_cd hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all
        hsol_xS hxS_conv
      dsimp only at hC23
      let M1 : GreenKernel2D 1 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
      let P1 : GreenKernel2D 1 := (K.pStar (by omega) φt hφt_cd).ofLe (by omega)
      let W₃ : GreenKernel2D 1 := composedGreenKernel M1 P1
      set CV2 : ℝ := |∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 3| * (W₃.supBound * Mr ^ 3)
      have hCV2_nn : 0 ≤ CV2 :=
        mul_nonneg (abs_nonneg _) (mul_nonneg W₃.supBound_nonneg (pow_nonneg hMr_nn 3))
      refine ⟨(1 / 6 : ℝ) * (CV2 + C23), N23, by positivity, hN23_pos, fun n hn s hs ↦ ?_⟩
      have hn_pos : 0 < n := lt_of_lt_of_le hN23_pos hn
      dsimp only
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have hV2_le : |coeffV2 r W₃.toFun φt s| ≤ CV2 := by
        rw [coeffV2_def, abs_mul]
        have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ W₃.toFun s t * (iteratedDeriv r φt t) ^ 3) (a := 0) (b := 1)
          (C := W₃.supBound * Mr ^ 3) fun t ht ↦ by
            rw [uIoc_of_le zero_le_one] at ht
            have ht' := Ioc_subset_Icc_self ht
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            have hdr : |iteratedDeriv r φt t| ≤ Mr := by
              have h1 := hMr_bdd t ht'
              change |iteratedDerivWithin r φt (Set.Icc 0 1) t| ≤ Mr at h1
              rwa [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
                (hφt_cd.contDiffAt.of_le (by exact_mod_cast hrd)) ht'] at h1
            exact mul_le_mul (W₃.abs_toFun_le_supBound hs ht')
              (pow_le_pow_left₀ (abs_nonneg _) hdr 3) (pow_nonneg (abs_nonneg _) 3)
              W₃.supBound_nonneg
        have hint_bd' : |∫ t in (0 : ℝ)..1, W₃.toFun s t * (iteratedDeriv r φt t) ^ 3| ≤
            W₃.supBound * Mr ^ 3 := by
          simpa [Real.norm_eq_abs] using hint_bd
        exact mul_le_mul_of_nonneg_left hint_bd' (abs_nonneg _)
      have hp3r : (gridStep n) ^ (3 * r) ≤ (gridStep n) ^ (2 * r + 2) :=
        pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
      have hp3r1 : (gridStep n) ^ (3 * r + 1) ≤ (gridStep n) ^ (2 * r + 2) :=
        pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
      have htri := abs_sub_le
        (resolventOp M1.toFun
          (urysohnDeriv3 K.κ phi (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
            (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
            (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)) s)
        (coeffV2 r W₃.toFun φt s * (gridStep n) ^ (3 * r)) 0
      simp only [sub_zero] at htri
      have hb23 := hC23 n hn s hs
      have hM_eq : ∀ a b, M.toFun a b = M1.toFun a b := fun a b ↦ rfl
      have hres_eq : resolventOp M.toFun
          (urysohnDeriv3 K.κ phi (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
            (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
            (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)) s =
          resolventOp M1.toFun
          (urysohnDeriv3 K.κ phi (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
            (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
            (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)) s := by
        rw [resolventOp_def, resolventOp_def, mOp_def, mOp_def]
        simp_rw [hM_eq]
      rw [hres_eq]
      let D3_loc : ℝ → ℝ := urysohnDeriv3 K.κ phi
        (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
        (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
        (fun t ↦ piecewiseLegendreProj r n (xS n) t - phi t)
      have hbound_tot : |resolventOp M1.toFun D3_loc s| ≤
          (CV2 + C23) * (gridStep n) ^ (2 * r + 2) := by
        calc |resolventOp M1.toFun D3_loc s|
            ≤ |resolventOp M1.toFun D3_loc s - coeffV2 r W₃.toFun φt s * (gridStep n) ^ (3 * r)| +
              |coeffV2 r W₃.toFun φt s * (gridStep n) ^ (3 * r)| := htri
          _ ≤ C23 * (gridStep n) ^ (3 * r + 1) +
              CV2 * (gridStep n) ^ (3 * r) := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg (gridStep_nonneg n) _)]
              exact add_le_add hb23
                (mul_le_mul_of_nonneg_right hV2_le (pow_nonneg (gridStep_nonneg n) _))
          _ ≤ C23 * (gridStep n) ^ (2 * r + 2) + CV2 * (gridStep n) ^ (2 * r + 2) := by gcongr
          _ = (CV2 + C23) * (gridStep n) ^ (2 * r + 2) := by ring
      calc (1 / 6 : ℝ) * |resolventOp M1.toFun D3_loc s|
          ≤ (1 / 6 : ℝ) * ((CV2 + C23) * (gridStep n) ^ (2 * r + 2)) :=
            mul_le_mul_of_nonneg_left hbound_tot (by norm_num)
        _ = (1 / 6 : ℝ) * (CV2 + C23) * (gridStep n) ^ (2 * r + 2) := by ring
  obtain ⟨Ccub, Ncub, hCcub_nn, hNcub_pos, hcub⟩ := hcubic_exists
  refine ⟨(1 / 2 : ℝ) * C22 + Ccub + Crem4, max (max NS N22) Ncub, by positivity, by omega,
    fun n hn s hs ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_S : NS ≤ n := by omega
  have hn_22 : N22 ≤ n := by omega
  have hn_cub : Ncub ≤ n := by omega
  dsimp only
  set xG : ℝ → ℝ := piecewiseLegendreProj r n (xS n)
  obtain ⟨hxS_int, hphi_int⟩ :=
    intervalIntegrable_xS_and_phi hphi_cd (hxS_meas n) (hxS_bdd_all n)
  have hxG_sub_bdd : ∀ t ∈ unitIcc, |xG t - phi t| ≤ CG * (gridStep n) ^ r := fun t ht ↦ by
    rw [galerkin_sub_eq hxS_int hphi_int t]
    have h1 := abs_piecewiseLegendreProj_le r n (hCS n hn_S) ht
    have h2 : |phi t - piecewiseLegendreProj r n phi t| ≤ Cφ * (gridStep n) ^ r := by
      have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
        piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
      rw [← hφt_eq t ht, hcongr]
      exact abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl r) hn_pos
        (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd ht
    have hp_le : (gridStep n) ^ min (r + 2) (2 * r) ≤ (gridStep n) ^ r :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
    calc |piecewiseLegendreProj r n (fun u ↦ xS n u - phi u) t -
            (phi t - piecewiseLegendreProj r n phi t)|
        ≤ |piecewiseLegendreProj r n (fun u ↦ xS n u - phi u) t| +
            |phi t - piecewiseLegendreProj r n phi t| := abs_sub _ _
      _ ≤ (r : ℝ) ^ 2 * (CS * (gridStep n) ^ min (r + 2) (2 * r)) + Cφ * (gridStep n) ^ r :=
            add_le_add h1 h2
      _ ≤ (r : ℝ) ^ 2 * (CS * (gridStep n) ^ r) + Cφ * (gridStep n) ^ r := by gcongr
      _ = CG * (gridStep n) ^ r := by dsimp only [CG]; ring
  have hxG_sub_CG : ∀ t ∈ unitIcc, |xG t - phi t| ≤ CG := fun t ht ↦ by
    have hp1 : (gridStep n) ^ r ≤ 1 := pow_le_one₀ (gridStep_nonneg n) (gridStep_le_one hn_pos)
    calc |xG t - phi t| ≤ CG * (gridStep n) ^ r := hxG_sub_bdd t ht
      _ ≤ CG * 1 := mul_le_mul_of_nonneg_left hp1 hCG_nn
      _ = CG := mul_one CG
  obtain ⟨hxG_bdd_RG, hφt_bdd_RG, hxG_sub_φt_bdd, hxG_sub_φt_CG⟩ :=
    extendUnitIcc_bounds_aux hCG_nn hphi_bdd_M0 hxG_sub_bdd hxG_sub_CG
  have hφt_meas : Measurable φt := hφt_cd.continuous.measurable
  have hxG_meas : Measurable xG := measurable_piecewiseLegendreProj r n (xS n)
  let D2 : ℝ → ℝ := urysohnDeriv2 K.κ phi (fun u ↦ xG u - phi u) (fun u ↦ xG u - phi u)
  let D3 : ℝ → ℝ := urysohnDeriv3 K.κ phi (fun u ↦ xG u - phi u) (fun u ↦ xG u - phi u)
    (fun u ↦ xG u - phi u)
  let R4 : ℝ → ℝ := taylorRem4 K.κ xG phi
  have hR4_eq : ∀ x ∈ unitIcc, R4 x = taylorRem4 K.κ xG φt x := fun x _ ↦ by
    dsimp only [R4]; rw [taylorRem4_def, taylorRem4_def]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    congr 1; rw [urysohnDeriv4_apply, urysohnDeriv4_apply]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [hφt_eq t ht]
  have hR4_bdd : ∀ x ∈ unitIcc, |R4 x| ≤ (1 / 24 : ℝ) * K.duBound RG * CG ^ 4 *
      (gridStep n) ^ (2 * r + 2) := fun x hx ↦ by
    rw [hR4_eq x hx]
    have hb := abs_taylorRem4_le K (mul_nonneg hCG_nn (pow_nonneg (gridStep_nonneg n) r))
      hxG_bdd_RG hφt_bdd_RG hxG_sub_φt_bdd hx
    have hp4 : (gridStep n) ^ (4 * r) ≤ (gridStep n) ^ (2 * r + 2) :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
    have hcoeff_nn : 0 ≤ (1 / 24 : ℝ) * K.duBound RG * CG ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) (K.duBound_nonneg RG)) (pow_nonneg hCG_nn 4)
    calc |taylorRem4 K.κ xG φt x| ≤ (1 / 24 : ℝ) * K.duBound RG * (CG * (gridStep n) ^ r) ^ 4 := hb
      _ = ((1 / 24 : ℝ) * K.duBound RG * CG ^ 4) * ((gridStep n) ^ r) ^ 4 := by ring
      _ = ((1 / 24 : ℝ) * K.duBound RG * CG ^ 4) * (gridStep n) ^ (4 * r) := by
            rw [← pow_mul, mul_comm r 4]
      _ ≤ ((1 / 24 : ℝ) * K.duBound RG * CG ^ 4) * (gridStep n) ^ (2 * r + 2) :=
            mul_le_mul_of_nonneg_left hp4 hcoeff_nn
  have hres_R4 : |resolventOp M.toFun R4 s| ≤ Crem4 * (gridStep n) ^ (2 * r + 2) := by
    have hb := abs_resolventOp_unit_le M hR4_bdd hs
    exact hb.trans_eq (by dsimp only [Crem4]; ring)
  have htay4_eq : ∀ x ∈ unitIcc,
      urysohnOp K.κ xG x - urysohnOp K.κ phi x -
        urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) x =
      (1 / 2 : ℝ) * D2 x + (1 / 6 : ℝ) * D3 x + R4 x := fun x hx ↦ by
    have ht := urysohnOp_taylor_fourth K hxG_meas hφt_meas hxG_bdd_RG hφt_bdd_RG hx
    rw [urysohnOp_extendUnitIcc d K.κ phi x, urysohnDeriv1_extendUnitIcc d K.κ phi xG x]
    have hD2_eq : D2 x = urysohnDeriv2 K.κ φt (fun u ↦ xG u - φt u) (fun u ↦ xG u - φt u) x := by
      dsimp only [D2]; rw [urysohnDeriv2_apply, urysohnDeriv2_apply]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le zero_le_one] at hu; rw [hφt_eq u hu]
    have hD3_eq : D3 x = urysohnDeriv3 K.κ φt (fun u ↦ xG u - φt u)
        (fun u ↦ xG u - φt u) (fun u ↦ xG u - φt u) x := by
      dsimp only [D3]; rw [urysohnDeriv3_apply, urysohnDeriv3_apply]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le zero_le_one] at hu; rw [hφt_eq u hu]
    rw [hD2_eq, hD3_eq, hR4_eq x hx]
    linarith
  have hD2_cont : ContinuousOn D2 unitIcc := by
    let Q_loc : GreenKernel2D 1 := (K.qStar φt hφt_cd).ofLe (by omega : 1 ≤ d)
    have hdiff_c : Measurable (fun u ↦ (xG u - φt u) ^ 2) :=
      (hxG_meas.sub hφt_meas).pow_const 2
    refine (Q_loc.continuousOn_integral_mul (Mv := CG ^ 2) hdiff_c fun u hu ↦ ?_).congr
      fun x _ ↦ ?_
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hxG_sub_φt_CG u hu) 2
    · dsimp only [D2]; rw [urysohnDeriv2_apply]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le zero_le_one] at hu
      have h1 : Q_loc.toFun x u = K.du 2 x u (φt u) := rfl
      rw [h1, GreenUrysohnKernel.du_def, hφt_eq u hu]; ring
  have hD3_cont : ContinuousOn D3 unitIcc := by
    let P_loc : GreenKernel2D 1 := (K.pStar (by omega) φt hφt_cd).ofLe (by omega)
    have hdiff_c : Measurable (fun u ↦ (xG u - φt u) ^ 3) :=
      (hxG_meas.sub hφt_meas).pow_const 3
    refine (P_loc.continuousOn_integral_mul (Mv := CG ^ 3) hdiff_c fun u hu ↦ ?_).congr
      fun x _ ↦ ?_
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hxG_sub_φt_CG u hu) 3
    · dsimp only [D3]; rw [urysohnDeriv3_apply]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le zero_le_one] at hu
      have h1 : P_loc.toFun x u = K.du 3 x u (φt u) := rfl
      rw [h1, GreenUrysohnKernel.du_def, hφt_eq u hu]; ring
  have hR4_cont : ContinuousOn R4 unitIcc := by
    have hbase := continuousOn_urysohn_taylor_base (by omega) K hphi_cd
      hxG_meas hxG_bdd_RG hφt_bdd_RG hxG_sub_φt_CG
    exact (hbase.sub
      (((continuousOn_const (c := (1 / 2 : ℝ))).mul hD2_cont).add
        ((continuousOn_const (c := (1 / 6 : ℝ))).mul hD3_cont))).congr fun x hx ↦ by
      have h1 := htay4_eq x hx
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      linarith
  have hres_split :
      resolventOp M.toFun
        (fun t ↦ urysohnOp K.κ xG t - urysohnOp K.κ phi t -
          urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t) s =
      (1 / 2 : ℝ) * resolventOp M.toFun D2 s + (1 / 6 : ℝ) * resolventOp M.toFun D3 s +
        resolventOp M.toFun R4 s := by
    rw [resolventOp_congr_unitIcc M.toFun htay4_eq hs, resolventOp_def, resolventOp_def,
      resolventOp_def, resolventOp_def, mOp_def, mOp_def, mOp_def, mOp_def]
    have hi2 : IntervalIntegrable (fun x ↦ M.toFun s x * ((1 / 2 : ℝ) * D2 x)) volume 0 1 :=
      ((M.continuousOn_slice_right hs).mul
        (continuousOn_const.mul hD2_cont)).intervalIntegrable_of_Icc zero_le_one
    have hi3 : IntervalIntegrable (fun x ↦ M.toFun s x * ((1 / 6 : ℝ) * D3 x)) volume 0 1 :=
      ((M.continuousOn_slice_right hs).mul
        (continuousOn_const.mul hD3_cont)).intervalIntegrable_of_Icc zero_le_one
    have hi4 : IntervalIntegrable (fun x ↦ M.toFun s x * R4 x) volume 0 1 :=
      ((M.continuousOn_slice_right hs).mul hR4_cont).intervalIntegrable_of_Icc zero_le_one
    have hexp : (fun x ↦ M.toFun s x * ((1 / 2 : ℝ) * D2 x + (1 / 6 : ℝ) * D3 x + R4 x)) =
        fun x ↦ (M.toFun s x * ((1 / 2 : ℝ) * D2 x) + M.toFun s x * ((1 / 6 : ℝ) * D3 x)) +
          M.toFun s x * R4 x := by ext x; ring
    rw [hexp, intervalIntegral.integral_add (hi2.add hi3) hi4,
      intervalIntegral.integral_add hi2 hi3,
      show (fun x ↦ M.toFun s x * ((1 / 2 : ℝ) * D2 x)) =
        fun x ↦ (1 / 2 : ℝ) * (M.toFun s x * D2 x) by ext x; ring,
      show (fun x ↦ M.toFun s x * ((1 / 6 : ℝ) * D3 x)) =
        fun x ↦ (1 / 6 : ℝ) * (M.toFun s x * D3 x) by ext x; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hres_split]
  have h1 : |(1 / 2 : ℝ) * resolventOp M.toFun D2 s -
      (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)| ≤
      (1 / 2 : ℝ) * C22 * (gridStep n) ^ (2 * r + 2) := by
    rw [show (1 / 2 : ℝ) * resolventOp M.toFun D2 s -
        (1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r) =
      (1 / 2 : ℝ) * (resolventOp M.toFun D2 s -
        coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left (hC22 n hn_22 s hs) (by norm_num)).trans_eq (by ring)
  have h2 := hcub n hn_cub s hs
  dsimp only at h2
  have htri1 := abs_sub_le
    ((1 / 2 : ℝ) * resolventOp M.toFun D2 s + (1 / 6 : ℝ) * resolventOp M.toFun D3 s +
      resolventOp M.toFun R4 s)
    ((1 / 2 : ℝ) * resolventOp M.toFun D2 s)
    ((1 / 2 : ℝ) * coeffV1 r W₂.toFun φt s * (gridStep n) ^ (2 * r))
  have hdiff23 : |((1 / 2 : ℝ) * resolventOp M.toFun D2 s +
      (1 / 6 : ℝ) * resolventOp M.toFun D3 s + resolventOp M.toFun R4 s) -
      (1 / 2 : ℝ) * resolventOp M.toFun D2 s| ≤
      (Ccub + Crem4) * (gridStep n) ^ (2 * r + 2) := by
    rw [show ((1 / 2 : ℝ) * resolventOp M.toFun D2 s + (1 / 6 : ℝ) * resolventOp M.toFun D3 s +
        resolventOp M.toFun R4 s) - (1 / 2 : ℝ) * resolventOp M.toFun D2 s =
      (1 / 6 : ℝ) * resolventOp M.toFun D3 s + resolventOp M.toFun R4 s by ring]
    calc |(1 / 6 : ℝ) * resolventOp M.toFun D3 s + resolventOp M.toFun R4 s|
        ≤ |(1 / 6 : ℝ) * resolventOp M.toFun D3 s| + |resolventOp M.toFun R4 s| := abs_add_le _ _
      _ ≤ Ccub * (gridStep n) ^ (2 * r + 2) + Crem4 * (gridStep n) ^ (2 * r + 2) :=
            add_le_add h2 hres_R4
      _ = (Ccub + Crem4) * (gridStep n) ^ (2 * r + 2) := by ring
  linarith

/-! ### 3. Propositions 3.2 and 3.3 (`prop:2` and `prop:3`) -/

private lemma continuous_du_line {d : ℕ} (K : GreenUrysohnKernel d) (i : ℕ) (hi : i ≤ 4)
    {x t : ℝ} (hx : x ∈ unitIcc) (ht : t ∈ unitIcc) (a0 d0 : ℝ) :
    Continuous (fun θ : ℝ ↦ K.du i x t (a0 + θ * d0)) := by
  let f_map : ℝ → ℝ × ℝ × ℝ := fun θ ↦ (x, t, a0 + θ * d0)
  have hmap : Continuous f_map :=
    continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))
  exact continuousOn_univ.mp ((K.continuousOn_du i hi).comp hmap.continuousOn
    fun _ _ ↦ ⟨hx, ht⟩)

private lemma prop_3_2_proj_nonlinear_rem_partition_r1 {d : ℕ} (hd : 2 ≤ d)
    (K : GreenUrysohnKernel d) {phi : ℝ → ℝ} {xS : ℕ → ℝ → ℝ}
    (hphi_cd : ContDiffOn ℝ d phi unitIcc)
    (hne : NotEigenvalueOne
      (K.ellStar (extendUnitIcc d phi) (contDiff_extendUnitIcc d hphi_cd)).toFun)
    (hxS_meas : ∀ n, Measurable (xS n))
    (hxS_bdd_all : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B)
    {CS : ℝ} {N₀ : ℕ} (hCS_nn : 0 ≤ CS) (hN₀ : 0 < N₀)
    (hCS : ∀ n ≥ N₀, ∀ t ∈ unitIcc, |xS n t - phi t| ≤ CS * (gridStep n) ^ min 3 2) :
    let φt : ℝ → ℝ := extendUnitIcc d phi
    let hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
    let M : GreenKernel2D 1 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne).ofLe (by omega)
    ∃ C ≥ 0, ∀ n ≥ N₀, ∀ i ≤ n,
      let xG := piecewiseLegendreProj 1 n (xS n)
      let R₂ : ℝ → ℝ := fun t ↦
        urysohnOp K.κ xG t - urysohnOp K.κ phi t - urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
      |mOp M.toFun (fun t ↦ R₂ t - piecewiseLegendreProj 1 n R₂ t) (gridPt n i)| ≤
        C * (gridStep n) ^ (2 * 1 + 2) := by
  intro φt hφt_cd M
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hrd : 1 ≤ d := by omega
  obtain ⟨M0, Mr, hM0_nn, hMr_nn, hphi_bdd, hMr_bdd⟩ := exists_phi_bounds_unitIcc hrd hphi_cd
  set Cφ : ℝ := ((1 + (1 : ℝ) ^ 2) / ((1 - 1)! : ℝ)) * Mr
  have hCφ_nn : 0 ≤ Cφ := by positivity
  set CG : ℝ := (1 : ℝ) ^ 2 * CS + Cφ
  have hCG_nn : 0 ≤ CG := by positivity
  set RG : ℝ := M0 + CG
  have hRG_nn : 0 ≤ RG := by linarith
  set CM : ℝ := ((1 + (1 : ℝ) ^ 2) / ((1 - 1)! : ℝ)) * M.derivTBound 1
  have hCM_nn : 0 ≤ CM := mul_nonneg (by positivity) (M.derivTBound_nonneg 1)
  set CR2 : ℝ := (1 + (1 : ℝ) ^ 2) * (K.derivSQBound RG * CG ^ 2)
  have hCR2_nn : 0 ≤ CR2 := mul_nonneg (by positivity)
    (mul_nonneg (K.derivSQBound_nonneg RG) (sq_nonneg CG))
  refine ⟨CM * CR2, mul_nonneg hCM_nn hCR2_nn, fun n hn i hi ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
  dsimp only
  set xG : ℝ → ℝ := piecewiseLegendreProj 1 n (xS n)
  let R₂ : ℝ → ℝ := fun t ↦
    urysohnOp K.κ xG t - urysohnOp K.κ phi t - urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
  obtain ⟨hxS_int, hphi_int⟩ :=
    intervalIntegrable_xS_and_phi hphi_cd (hxS_meas n) (hxS_bdd_all n)
  have hxG_sub_bdd : ∀ t ∈ unitIcc, |xG t - phi t| ≤ CG * gridStep n := fun t ht ↦ by
    rw [galerkin_sub_eq hxS_int hphi_int t]
    have h1 : |piecewiseLegendreProj 1 n (fun u ↦ xS n u - phi u) t| ≤
        (1 : ℝ) ^ 2 * (CS * (gridStep n) ^ min (1 + 2) (2 * 1)) := by
      simpa using abs_piecewiseLegendreProj_le 1 n (hCS n hn) ht
    have h2 : |phi t - piecewiseLegendreProj 1 n phi t| ≤ Cφ * gridStep n := by
      have hcongr : piecewiseLegendreProj 1 n phi t = piecewiseLegendreProj 1 n φt t :=
        piecewiseLegendreProj_congr 1 n (fun u hu ↦ (hφt_eq u hu).symm) t
      rw [← hφt_eq t ht, hcongr]
      dsimp only [Cφ]
      simpa using abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl 1) hn_pos
        (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd ht
    have hp_le : (gridStep n) ^ min (1 + 2) (2 * 1) ≤ gridStep n := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega : 1 ≤ min 3 2)
    calc |piecewiseLegendreProj 1 n (fun u ↦ xS n u - phi u) t -
            (phi t - piecewiseLegendreProj 1 n phi t)|
        ≤ |piecewiseLegendreProj 1 n (fun u ↦ xS n u - phi u) t| +
            |phi t - piecewiseLegendreProj 1 n phi t| := abs_sub _ _
      _ ≤ (1 : ℝ) ^ 2 * (CS * (gridStep n) ^ min (1 + 2) (2 * 1)) + Cφ * gridStep n :=
            add_le_add h1 h2
      _ ≤ (1 : ℝ) ^ 2 * (CS * gridStep n) + Cφ * gridStep n := by gcongr
      _ = CG * gridStep n := by dsimp only [CG]; ring
  have hxG_sub_CG : ∀ t ∈ unitIcc, |xG t - phi t| ≤ CG := fun t ht ↦
    (hxG_sub_bdd t ht).trans
      (mul_le_of_le_one_right hCG_nn (by simpa using gridStep_le_one hn_pos))
  obtain ⟨hxG_bdd_RG, hφt_bdd_RG, hxG_sub_φt_bdd, hxG_sub_φt_CG⟩ :=
    extendUnitIcc_bounds_aux hCG_nn hphi_bdd hxG_sub_bdd hxG_sub_CG
  have hφt_meas : Measurable φt := hφt_cd.continuous.measurable
  have hxG_meas : Measurable xG := measurable_piecewiseLegendreProj 1 n (xS n)
  have hR2_eq : ∀ x ∈ unitIcc, R₂ x = taylorRem2 K.κ xG φt x := fun x hx ↦ by
    have ht := urysohnOp_taylor_second K hxG_meas hφt_meas hxG_bdd_RG hφt_bdd_RG hx
    dsimp only [R₂]
    rw [urysohnOp_extendUnitIcc d K.κ phi x, urysohnDeriv1_extendUnitIcc d K.κ phi xG x]
    linarith
  have hR2_cont : ContinuousOn R₂ unitIcc :=
    continuousOn_urysohn_taylor_base (by omega) K hphi_cd
      hxG_meas hxG_bdd_RG hφt_bdd_RG hxG_sub_φt_CG
  have hR2_bdd : ∀ x ∈ unitIcc, |R₂ x| ≤ (1 / 2 : ℝ) * K.duBound RG * CG ^ 2 := fun x hx ↦ by
    rw [hR2_eq x hx]
    exact abs_taylorRem2_le K hCG_nn hxG_bdd_RG hφt_bdd_RG hxG_sub_φt_CG hx
  have hR2_lip : ∀ j < n, ∀ u ∈ cellIcc n j,
      |R₂ u - R₂ (gridPt n j)| ≤ (K.derivSQBound RG * CG ^ 2 * (gridStep n) ^ 2) * gridStep n := by
    intro j hj u hu
    have hu_mem : u ∈ unitIcc := cellIcc_subset_unitIcc hj hu
    have hj_mem : gridPt n j ∈ unitIcc := gridPt_mem_unitIcc (Nat.le_of_lt hj)
    rw [hR2_eq u hu_mem, hR2_eq (gridPt n j) hj_mem, taylorRem2_def, taylorRem2_def]
    let G : ℝ → ℝ → ℝ := fun x θ ↦
      urysohnDeriv2 K.κ (fun t ↦ φt t + θ * (xG t - φt t))
        (fun t ↦ xG t - φt t) (fun t ↦ xG t - φt t) x * (1 - θ)
    have hG_int : ∀ x ∈ unitIcc, IntervalIntegrable (G x) volume 0 1 := by
      intro x hx
      refine Continuous.intervalIntegrable ?_ 0 1
      refine Continuous.mul ?_ (continuous_const.sub continuous_id)
      simp_rw [urysohnDeriv2_apply]
      refine continuous_iff_continuousAt.mpr fun θ₀ ↦ ?_
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ ↦ K.duBound (M0 + (|θ₀| + 2) * CG) * CG * CG)
        (Eventually.of_forall fun θ ↦ ?_) ?_ (continuous_const.intervalIntegrable 0 1) ?_
      · have hy_m : Measurable (fun t ↦ φt t + θ * (xG t - φt t)) :=
          hφt_meas.add (measurable_const.mul (hxG_meas.sub hφt_meas))
        have hd_m : Measurable (fun t ↦ xG t - φt t) := hxG_meas.sub hφt_meas
        exact ((K.aestronglyMeasurable_du_comp (i := 2) (by omega) hx hy_m
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).mul
          hd_m.aestronglyMeasurable).mul hd_m.aestronglyMeasurable
      · rw [Filter.eventually_iff_exists_mem]
        refine ⟨Metric.ball θ₀ 2, Metric.ball_mem_nhds θ₀ (by norm_num), fun θ hθ ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hθ
        have hθ_abs : |θ| ≤ |θ₀| + 2 := by
          calc |θ| = |(θ - θ₀) + θ₀| := by ring_nf
            _ ≤ |θ - θ₀| + |θ₀| := abs_add_le _ _
            _ ≤ 2 + |θ₀| := add_le_add hθ.le le_rfl
            _ = |θ₀| + 2 := by ring
        rw [uIoc_of_le zero_le_one]
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        have ht' := Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have harg : |φt t + θ * (xG t - φt t)| ≤ M0 + (|θ₀| + 2) * CG := by
          rw [hφt_eq t ht']
          calc |phi t + θ * (xG t - phi t)| ≤ |phi t| + |θ * (xG t - phi t)| := abs_add_le _ _
            _ = |phi t| + |θ| * |xG t - phi t| := by rw [abs_mul]
            _ ≤ M0 + (|θ₀| + 2) * CG := add_le_add (hphi_bdd t ht')
                (mul_le_mul hθ_abs (hxG_sub_CG t ht') (abs_nonneg _)
                  (add_nonneg (abs_nonneg _) (by norm_num)))
        exact mul_le_mul
          (mul_le_mul (K.abs_du_le_duBound (i := 2) (by omega) hx ht' harg)
            (hxG_sub_φt_CG t ht') (abs_nonneg _) (K.duBound_nonneg _))
          (hxG_sub_φt_CG t ht') (abs_nonneg _) (mul_nonneg (K.duBound_nonneg _) hCG_nn)
      · rw [uIoc_of_le zero_le_one]
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        have ht' := Ioc_subset_Icc_self ht
        have hcont_du : Continuous (fun θ : ℝ ↦
            K.du 2 x t (φt t + θ * (xG t - φt t))) :=
          continuous_du_line K 2 (by omega) hx ht' (φt t) (xG t - φt t)
        exact ((hcont_du.mul continuous_const).mul continuous_const).continuousAt
    rw [← intervalIntegral.integral_sub (hG_int u hu_mem) (hG_int (gridPt n j) hj_mem)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ ↦ G u θ - G (gridPt n j) θ) (a := 0) (b := 1)
      (C := (K.derivSQBound RG * CG ^ 2 * (gridStep n) ^ 2) * gridStep n) fun θ hθ ↦ by
        rw [uIoc_of_le zero_le_one] at hθ
        have hθ' := Ioc_subset_Icc_self hθ
        dsimp only [G]
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ'.2)]
        let yθ : ℝ → ℝ := fun t ↦ φt t + θ * (xG t - φt t)
        let d_c : ℝ → ℝ := fun t ↦ xG t - φt t
        have hyθ_m : Measurable yθ := hφt_meas.add (measurable_const.mul (hxG_meas.sub hφt_meas))
        have hd_m : Measurable d_c := hxG_meas.sub hφt_meas
        have hyθ_b : ∀ t ∈ unitIcc, |yθ t| ≤ RG := fun t ht ↦ by
          dsimp only [yθ]; rw [show φt t + θ * (xG t - φt t) =
            (1 - θ) * φt t + θ * xG t by ring]
          calc |(1 - θ) * φt t + θ * xG t| ≤ |(1 - θ) * φt t| + |θ * xG t| := abs_add_le _ _
            _ = (1 - θ) * |φt t| + θ * |xG t| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ'.2), abs_of_nonneg hθ'.1]
            _ ≤ (1 - θ) * RG + θ * RG :=
                add_le_add (mul_le_mul_of_nonneg_left (hφt_bdd_RG t ht) (sub_nonneg.mpr hθ'.2))
                  (mul_le_mul_of_nonneg_left (hxG_bdd_RG t ht) hθ'.1)
            _ = RG := by ring
        have hd_b : ∀ t ∈ unitIcc, |d_c t| ≤ CG * gridStep n := fun t ht ↦ hxG_sub_φt_bdd t ht
        have hmv : |urysohnDeriv2 K.κ yθ d_c d_c u - urysohnDeriv2 K.κ yθ d_c d_c (gridPt n j)| ≤
            (K.derivSQBound RG * (CG * gridStep n) * (CG * gridStep n)) * gridStep n := by
          rcases hu.1.eq_or_lt with h_eq | hlt
          · rw [← h_eq, sub_self, abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (K.derivSQBound_nonneg RG)
              (mul_nonneg hCG_nn (gridStep_nonneg n)))
              (mul_nonneg hCG_nn (gridStep_nonneg n))) (gridStep_nonneg n)
          · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
              (urysohnDeriv2 K.κ yθ d_c d_c) (deriv (urysohnDeriv2 K.κ yθ d_c d_c)) hlt
              ((K.continuousOn_urysohnDeriv2 hyθ_m hd_m hd_m hyθ_b hd_b hd_b).mono
                fun s hs ↦ ⟨hj_mem.1.trans hs.1, hs.2.trans hu_mem.2⟩)
              (fun s hs ↦ by
                have hda := K.hasDerivAt_urysohnDeriv2 (by omega) hyθ_m hd_m hd_m hyθ_b hd_b hd_b
                  ⟨lt_of_le_of_lt hj_mem.1 hs.1, lt_of_lt_of_le hs.2 hu_mem.2⟩
                exact hda.deriv ▸ hda)
            have hc_oo : c ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_lt hj_mem.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hu_mem.2⟩
            have hdiff_eq : urysohnDeriv2 K.κ yθ d_c d_c u -
                urysohnDeriv2 K.κ yθ d_c d_c (gridPt n j) =
                deriv (urysohnDeriv2 K.κ yθ d_c d_c) c * (u - gridPt n j) := by
              rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
            have hdist_le : u - gridPt n j ≤ gridStep n := by
              rw [← gridPt_succ_sub n j]; linarith [hu.2]
            rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
            exact mul_le_mul
              (K.abs_deriv_urysohnDeriv2_le (by omega) hyθ_m hd_m hd_m hyθ_b hd_b hd_b hc_oo)
              hdist_le (sub_pos.mpr hlt).le
              (mul_nonneg (mul_nonneg (K.derivSQBound_nonneg RG)
                (mul_nonneg hCG_nn (gridStep_nonneg n)))
                (mul_nonneg hCG_nn (gridStep_nonneg n)))
        calc |urysohnDeriv2 K.κ yθ d_c d_c u - urysohnDeriv2 K.κ yθ d_c d_c (gridPt n j)| *
              (1 - θ)
            ≤ ((K.derivSQBound RG * (CG * gridStep n) * (CG * gridStep n)) * gridStep n) * 1 :=
              mul_le_mul hmv (by linarith [hθ'.1]) (sub_nonneg.mpr hθ'.2)
                (mul_nonneg (mul_nonneg (mul_nonneg (K.derivSQBound_nonneg RG)
                  (mul_nonneg hCG_nn (gridStep_nonneg n)))
                  (mul_nonneg hCG_nn (gridStep_nonneg n))) (gridStep_nonneg n))
          _ = (K.derivSQBound RG * CG ^ 2 * (gridStep n) ^ 2) * gridStep n := by ring
    simpa [Real.norm_eq_abs] using hbd
  have hR2_proj_bdd : ∀ x ∈ unitIcc,
      |R₂ x - piecewiseLegendreProj 1 n R₂ x| ≤ CR2 * (gridStep n) ^ 3 := fun x hx ↦ by
    have hb := abs_sub_piecewiseLegendreProj_of_cell_lip le_rfl hn_pos hR2_cont hR2_lip hx
    refine hb.trans_eq ?_
    dsimp only [CR2]; ring
  rw [mOp_def, integral_mul_sub_piecewiseLegendreProj_eq_of_continuousOn 1 hn_pos
    (M.continuousOn_slice_right (gridPt_mem_unitIcc hi)) hR2_cont
    (fun t ht ↦ M.abs_toFun_le_supBound (gridPt_mem_unitIcc hi) ht) hR2_bdd]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ (M.toFun (gridPt n i) t -
      piecewiseLegendreProj 1 n (fun u ↦ M.toFun (gridPt n i) u) t) *
      (R₂ t - piecewiseLegendreProj 1 n R₂ t)) (a := 0) (b := 1)
    (C := CM * CR2 * (gridStep n) ^ (2 * 1 + 2)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      have hM_sl : |M.toFun (gridPt n i) t -
          piecewiseLegendreProj 1 n (fun u ↦ M.toFun (gridPt n i) u) t| ≤
          CM * (gridStep n) ^ 1 := by
        dsimp only [CM]; simpa using abs_greenKernel_slice_sub_proj_le le_rfl hn_pos hi M ht'
      have hR_sl := hR2_proj_bdd t ht'
      calc |M.toFun (gridPt n i) t -
              piecewiseLegendreProj 1 n (fun u ↦ M.toFun (gridPt n i) u) t| *
            |R₂ t - piecewiseLegendreProj 1 n R₂ t|
          ≤ (CM * (gridStep n) ^ 1) * (CR2 * (gridStep n) ^ 3) :=
            mul_le_mul hM_sl hR_sl (abs_nonneg _)
              (mul_nonneg hCM_nn (pow_nonneg (gridStep_nonneg n) 1))
        _ = CM * CR2 * (gridStep n) ^ (2 * 1 + 2) := by ring
  simpa [Real.norm_eq_abs] using hbd

private lemma prop_3_2_proj_nonlinear_rem_partition_ge2 {d r : ℕ} (hr : 2 ≤ r)
    (hd : max (r + 1) 2 ≤ d)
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
      let R₂ : ℝ → ℝ := fun t ↦
        urysohnOp K.κ xG t - urysohnOp K.κ phi t - urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
      |mOp M.toFun (fun t ↦ R₂ t - piecewiseLegendreProj r n R₂ t) (gridPt n i)| ≤
        C * (gridStep n) ^ (2 * r + 2) := by
  intro φt hφt_cd M
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hrd : r ≤ d := by omega
  obtain ⟨M0, Mr, hM0_nn, hMr_nn, hphi_bdd, hMr_bdd⟩ := exists_phi_bounds_unitIcc hrd hphi_cd
  set Cφ : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr
  have hCφ_nn : 0 ≤ Cφ := by positivity
  set CG : ℝ := (r : ℝ) ^ 2 * CS + Cφ
  have hCG_nn : 0 ≤ CG := by positivity
  set RG : ℝ := M0 + CG
  have hRG_nn : 0 ≤ RG := by linarith
  set CM : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * M.derivTBound r
  have hCM_nn : 0 ≤ CM := mul_nonneg (by positivity) (M.derivTBound_nonneg r)
  set CR2 : ℝ := (1 + (r : ℝ) ^ 2) * ((1 / 2 : ℝ) * K.duBound RG * CG ^ 2)
  have hCR2_nn : 0 ≤ CR2 := mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) (K.duBound_nonneg RG)) (sq_nonneg CG))
  refine ⟨CM * CR2, mul_nonneg hCM_nn hCR2_nn, fun n hn i hi ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
  dsimp only
  set xG : ℝ → ℝ := piecewiseLegendreProj r n (xS n)
  let R₂ : ℝ → ℝ := fun t ↦
    urysohnOp K.κ xG t - urysohnOp K.κ phi t - urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
  obtain ⟨hxS_int, hphi_int⟩ :=
    intervalIntegrable_xS_and_phi hphi_cd (hxS_meas n) (hxS_bdd_all n)
  have hxG_sub_bdd : ∀ t ∈ unitIcc, |xG t - phi t| ≤ CG * (gridStep n) ^ r := fun t ht ↦ by
    rw [galerkin_sub_eq hxS_int hphi_int t]
    have h1 := abs_piecewiseLegendreProj_le r n (hCS n hn) ht
    have h2 : |phi t - piecewiseLegendreProj r n phi t| ≤ Cφ * (gridStep n) ^ r := by
      have hcongr : piecewiseLegendreProj r n phi t = piecewiseLegendreProj r n φt t :=
        piecewiseLegendreProj_congr r n (fun u hu ↦ (hφt_eq u hu).symm) t
      rw [← hφt_eq t ht, hcongr]
      exact abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl r) hn_pos
        (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd ht
    have hp_le : (gridStep n) ^ min (r + 2) (2 * r) ≤ (gridStep n) ^ r :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
    calc |piecewiseLegendreProj r n (fun u ↦ xS n u - phi u) t -
            (phi t - piecewiseLegendreProj r n phi t)|
        ≤ |piecewiseLegendreProj r n (fun u ↦ xS n u - phi u) t| +
            |phi t - piecewiseLegendreProj r n phi t| := abs_sub _ _
      _ ≤ (r : ℝ) ^ 2 * (CS * (gridStep n) ^ min (r + 2) (2 * r)) + Cφ * (gridStep n) ^ r :=
            add_le_add h1 h2
      _ ≤ (r : ℝ) ^ 2 * (CS * (gridStep n) ^ r) + Cφ * (gridStep n) ^ r := by gcongr
      _ = CG * (gridStep n) ^ r := by dsimp only [CG]; ring
  have hxG_sub_CG : ∀ t ∈ unitIcc, |xG t - phi t| ≤ CG := fun t ht ↦ by
    have hp1 : (gridStep n) ^ r ≤ 1 := pow_le_one₀ (gridStep_nonneg n) (gridStep_le_one hn_pos)
    calc |xG t - phi t| ≤ CG * (gridStep n) ^ r := hxG_sub_bdd t ht
      _ ≤ CG * 1 := mul_le_mul_of_nonneg_left hp1 hCG_nn
      _ = CG := mul_one CG
  obtain ⟨hxG_bdd_RG, hφt_bdd_RG, hxG_sub_φt_bdd, hxG_sub_φt_CG⟩ :=
    extendUnitIcc_bounds_aux hCG_nn hphi_bdd hxG_sub_bdd hxG_sub_CG
  have hφt_meas : Measurable φt := hφt_cd.continuous.measurable
  have hxG_meas : Measurable xG := measurable_piecewiseLegendreProj r n (xS n)
  have hR2_eq : ∀ x ∈ unitIcc, R₂ x = taylorRem2 K.κ xG φt x := fun x hx ↦ by
    have ht := urysohnOp_taylor_second K hxG_meas hφt_meas hxG_bdd_RG hφt_bdd_RG hx
    dsimp only [R₂]
    rw [urysohnOp_extendUnitIcc d K.κ phi x, urysohnDeriv1_extendUnitIcc d K.κ phi xG x]
    linarith
  have hR2_bdd : ∀ x ∈ unitIcc,
      |R₂ x| ≤ ((1 / 2 : ℝ) * K.duBound RG * CG ^ 2) * (gridStep n) ^ (2 * r) := fun x hx ↦ by
    rw [hR2_eq x hx]
    have hb := abs_taylorRem2_le K (mul_nonneg hCG_nn (pow_nonneg (gridStep_nonneg n) r))
      hxG_bdd_RG hφt_bdd_RG hxG_sub_φt_bdd hx
    calc |taylorRem2 K.κ xG φt x| ≤ (1 / 2 : ℝ) * K.duBound RG * (CG * (gridStep n) ^ r) ^ 2 := hb
      _ = ((1 / 2 : ℝ) * K.duBound RG * CG ^ 2) * ((gridStep n) ^ r) ^ 2 := by ring
      _ = ((1 / 2 : ℝ) * K.duBound RG * CG ^ 2) * (gridStep n) ^ (2 * r) := by
            rw [← pow_mul, mul_comm r 2]
  have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * K.duBound RG * CG ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (K.duBound_nonneg RG)) (sq_nonneg CG)
  have hR2_bdd_const : ∀ x ∈ unitIcc, |R₂ x| ≤ (1 / 2 : ℝ) * K.duBound RG * CG ^ 2 :=
    fun x hx ↦ (hR2_bdd x hx).trans
      (mul_le_of_le_one_right hcoeff_nn
        (pow_le_one₀ (gridStep_nonneg n) (gridStep_le_one hn_pos)))
  have hR2_proj_bdd : ∀ x ∈ unitIcc,
      |R₂ x - piecewiseLegendreProj r n R₂ x| ≤ CR2 * (gridStep n) ^ (2 * r) := fun x hx ↦ by
    calc |R₂ x - piecewiseLegendreProj r n R₂ x| ≤ |R₂ x| + |piecewiseLegendreProj r n R₂ x| :=
          abs_sub _ _
      _ ≤ ((1 / 2 : ℝ) * K.duBound RG * CG ^ 2) * (gridStep n) ^ (2 * r) +
            (r : ℝ) ^ 2 * (((1 / 2 : ℝ) * K.duBound RG * CG ^ 2) * (gridStep n) ^ (2 * r)) :=
          add_le_add (hR2_bdd x hx) (abs_piecewiseLegendreProj_le r n hR2_bdd hx)
      _ = CR2 * (gridStep n) ^ (2 * r) := by dsimp only [CR2]; ring
  have hR2_cont : ContinuousOn R₂ unitIcc :=
    continuousOn_urysohn_taylor_base (by omega) K hphi_cd
      hxG_meas hxG_bdd_RG hφt_bdd_RG hxG_sub_φt_CG
  rw [mOp_def, integral_mul_sub_piecewiseLegendreProj_eq_of_continuousOn r hn_pos
    (M.continuousOn_slice_right (gridPt_mem_unitIcc hi)) hR2_cont
    (fun t ht ↦ M.abs_toFun_le_supBound (gridPt_mem_unitIcc hi) ht) hR2_bdd_const]
  have hp3r : (gridStep n) ^ (3 * r) ≤ (gridStep n) ^ (2 * r + 2) :=
    pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (by omega)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ (M.toFun (gridPt n i) t -
      piecewiseLegendreProj r n (fun u ↦ M.toFun (gridPt n i) u) t) *
      (R₂ t - piecewiseLegendreProj r n R₂ t)) (a := 0) (b := 1)
    (C := CM * CR2 * (gridStep n) ^ (2 * r + 2)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      have hM_sl := abs_greenKernel_slice_sub_proj_le (by omega) hn_pos hi M ht'
      have hR_sl := hR2_proj_bdd t ht'
      calc |M.toFun (gridPt n i) t -
              piecewiseLegendreProj r n (fun u ↦ M.toFun (gridPt n i) u) t| *
            |R₂ t - piecewiseLegendreProj r n R₂ t|
          ≤ (CM * (gridStep n) ^ r) * (CR2 * (gridStep n) ^ (2 * r)) :=
            mul_le_mul hM_sl hR_sl (abs_nonneg _)
              (mul_nonneg hCM_nn (pow_nonneg (gridStep_nonneg n) r))
        _ = CM * CR2 * ((gridStep n) ^ r * (gridStep n) ^ (2 * r)) := by ring
        _ = CM * CR2 * (gridStep n) ^ (3 * r) := by rw [← pow_add, show r + 2 * r = 3 * r by omega]
        _ ≤ CM * CR2 * (gridStep n) ^ (2 * r + 2) :=
            mul_le_mul_of_nonneg_left hp3r (mul_nonneg hCM_nn hCR2_nn)
  simpa [Real.norm_eq_abs] using hbd

/-- **Proposition 3.2 (`prop:2` of Section 3)**:
for $r \ge 1$, $d \ge \max(r + 1, 2)$, $f \in C^d([0, 1])$, and any partition point
$t_i = i/n$ ($0 \le i \le n$),
$$\Bigl|\mathcal{M}(I - \pi_n)\bigl[\mathcal{K}(x_n^G) - \mathcal{K}(\varphi) -
  \mathcal{K}'(\varphi)(x_n^G - \varphi)\bigr](t_i)\Bigr| \le C\,h^{2r+2}.$$ -/
theorem prop_3_2_proj_nonlinear_rem_partition {d r : ℕ} (hr : 1 ≤ r) (hd : max (r + 1) 2 ≤ d)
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
      let R₂ : ℝ → ℝ := fun t ↦
        urysohnOp K.κ xG t - urysohnOp K.κ phi t - urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
      |mOp M.toFun (fun t ↦ R₂ t - piecewiseLegendreProj r n R₂ t) (gridPt n i)| ≤
        C * (gridStep n) ^ (2 * r + 2) := by
  intro hphi_cd φt hφt_cd hne' M
  obtain ⟨CS, N₀, hCS_nn, hN₀, hCS⟩ := iteratedGalerkin_supNorm_bound hr (by omega) K hf_cd
    hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  rcases eq_or_lt_of_le hr with rfl | hr2
  · obtain ⟨C, hC_nn, hC⟩ := prop_3_2_proj_nonlinear_rem_partition_r1 (by omega) K hphi_cd hne'
      hxS_meas hxS_bdd_all hCS_nn hN₀ (by simpa using hCS)
    exact ⟨C, N₀, hC_nn, hN₀, hC⟩
  · obtain ⟨C, hC_nn, hC⟩ := prop_3_2_proj_nonlinear_rem_partition_ge2 (by omega) hd K hphi_cd hne'
      hxS_meas hxS_bdd_all hCS_nn hN₀ hCS
    exact ⟨C, N₀, hC_nn, hN₀, hC⟩

end Papers.arxiv_2012_08879
