module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.Foundations

/-!
# Leibniz Differentiation Across the Diagonal and Lemma 2.1 Derivative Estimates

Proves differentiability and sharp derivative bounds for Green's-kernel integral operators and the
first and second Fréchet derivatives of Urysohn integral operators (Lemma 2.1 and Eq. (2.15) of
`arXiv:2012.08879v1`):

1. **Two-variable Green's kernels
(`Papers.«arxiv-2012.08879».GreenKernel2D.hasDerivAt_integral_mul`)**:
   for $r \ge 1$ and any bounded measurable $v$ on $[0, 1]$, the integral
   $w(s) = \int_0^1 k(s, t) v(t)\,dt$ is differentiable at every $s \in (0, 1)$ with derivative
   $w'(s) = \int_0^s \partial_s k_1(s, t) v(t)\,dt + \int_s^1 \partial_s k_2(s, t) v(t)\,dt$
   (diagonal boundary terms cancel by continuity of $k$ across $s = t$, without requiring continuity
   of $v$), and $|w'(s)| \le C_4(k)\, \|v\|_\infty$ (Eq. (2.15)).
2. **Second Fréchet derivative of a Green's-type Urysohn operator (Lemma 2.1)**:
   for $r \ge 1$ and bounded measurable $x, v_1, v_2$ with $|x| \le R$ on $[0, 1]$,
   $s \mapsto \mathcal{K}''(x)(v_1, v_2)(s)$ is differentiable on $(0, 1)$ with
   $|(\mathcal{K}''(x)(v_1, v_2))'(s)| \le C_3(R)\, \|v_1\|_\infty \|v_2\|_\infty$.
3. **Continuity of integral operators**: $s \mapsto \int_0^1 k(s, t) v(t)\,dt$ and
   $s \mapsto \mathcal{K}''(x)(v_1, v_2)(s)$ are continuous on $[0, 1]$.

## Main declarations

* `Papers.«arxiv-2012.08879».GreenKernel2D.continuousOn_integral_mul`,
  `Papers.«arxiv-2012.08879».GreenKernel2D.hasDerivAt_integral_mul`,
  `Papers.«arxiv-2012.08879».GreenKernel2D.abs_deriv_integral_mul_le`.
* `Papers.«arxiv-2012.08879».GreenUrysohnKernel.continuousOn_urysohnDeriv2`,
  `Papers.«arxiv-2012.08879».GreenUrysohnKernel.hasDerivAt_urysohnDeriv2`,
  `Papers.«arxiv-2012.08879».GreenUrysohnKernel.abs_deriv_urysohnDeriv2_le`,
  `Papers.«arxiv-2012.08879».GreenUrysohnKernel.abs_deriv_urysohnDeriv1_le`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 2.3 (Lemma 2.1, Eq. (2.15)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

namespace GreenKernel2D

/-- Continuity on $[0, 1]$ of $s \mapsto \int_0^1 k(s, t) v(t)\,dt$ for a Green's kernel $k$ and
bounded measurable $v$. -/
theorem continuousOn_integral_mul {r : ℕ} (K : GreenKernel2D r)
    {v : ℝ → ℝ} {Mv : ℝ} (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ Mv) :
    ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..1, K.toFun s t * v t) unitIcc := by
  have hMv : 0 ≤ Mv := (abs_nonneg (v 0)).trans (hv_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ K.toFun p.1 p.2) (unitIcc ×ˢ unitIcc) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous K.continuousOn_sq
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, huc_δ⟩ := huc (ε / (Mv + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hi_s := intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ (K.continuousOn_slice_right hs) hv_meas hv_bdd
  have hi_s₀ := intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ (K.continuousOn_slice_right hs₀) hv_meas hv_bdd
  rw [← intervalIntegral.integral_sub hi_s hi_s₀]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ K.toFun s t * v t - K.toFun s₀ t * v t) (a := 0) (b := 1)
    (C := (ε / (Mv + 1)) * Mv) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have hp_dist : dist (s, t) (s₀, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      have hkd : |K.toFun s t - K.toFun s₀ t| ≤ ε / (Mv + 1) := by
        simpa [Real.dist_eq] using (huc_δ (s, t) ⟨hs, ht'⟩ (s₀, t) ⟨hs₀, ht'⟩ hp_dist).le
      exact mul_le_mul hkd (hv_bdd t ht') (abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hbd
  calc |∫ t in (0 : ℝ)..1, (K.toFun s t * v t - K.toFun s₀ t * v t)|
      ≤ (ε / (Mv + 1)) * Mv := hbd
    _ < (ε / (Mv + 1)) * (Mv + 1) := mul_lt_mul_of_pos_left (lt_add_one Mv) (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Leibniz differentiation across the diagonal** for a two-variable Green's kernel:
for $r \ge 1$ and bounded measurable $v$ on $[0, 1]$, the integral operator
$w(s) = \int_0^1 k(s, t) v(t)\,dt$ is differentiable on $(0, 1)$ with derivative
$w'(s) = \int_0^s \partial_s k_1(s, t) v(t)\,dt + \int_s^1 \partial_s k_2(s, t) v(t)\,dt$. -/
theorem hasDerivAt_integral_mul {r : ℕ} (hr : 1 ≤ r) (K : GreenKernel2D r)
    {v : ℝ → ℝ} {Mv : ℝ} (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ Mv)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun σ ↦ ∫ t in (0 : ℝ)..1, K.toFun σ t * v t)
      ((∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.lower σ t) s * v t) +
        (∫ t in s..1, deriv (fun σ ↦ K.upper σ t) s * v t)) s := by
  have hMv : 0 ≤ Mv := (abs_nonneg (v 0)).trans (hv_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have hcd1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ K.lower p.1 p.2) :=
    K.contDiff_lower.of_le (by exact_mod_cast hr)
  have hcd2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ K.upper p.1 p.2) :=
    K.contDiff_upper.of_le (by exact_mod_cast hr)
  have hev : (fun σ ↦ ∫ t in (0 : ℝ)..1, K.toFun σ t * v t) =ᶠ[𝓝 s]
      (fun σ ↦ (∫ t in (0 : ℝ)..σ, K.lower σ t * v t) +
        (∫ t in σ..1, K.upper σ t * v t)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
    have hσ_mem : σ ∈ unitIcc := ⟨hσ.1.le, hσ.2.le⟩
    have hint_l : IntervalIntegrable (fun t ↦ K.toFun σ t * v t) volume 0 σ :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ hσ_mem
        (K.continuousOn_slice_right hσ_mem) hv_meas hv_bdd
    have hint_r : IntervalIntegrable (fun t ↦ K.toFun σ t * v t) volume σ 1 :=
      intervalIntegrable_continuousOn_mul_bounded hσ_mem ⟨zero_le_one, le_rfl⟩
        (K.continuousOn_slice_right hσ_mem) hv_meas hv_bdd
    rw [← integral_add_adjacent_intervals hint_l hint_r]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hσ.1.le] at ht
      rw [K.eq_lower ht.1 ht.2 hσ.2.le]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hσ.2.le] at ht
      rw [K.eq_upper hσ.1.le ht.1 ht.2]
  have hε : 0 < min s (1 - s) := lt_min hs.1 (by linarith [hs.2])
  have hball : Metric.ball s (min s (1 - s)) ⊆ Set.Icc (0 : ℝ) 1 := fun σ hσ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ
    exact ⟨by linarith [min_le_left s (1 - s)], by linarith [min_le_right s (1 - s)]⟩
  have hd_left : HasDerivAt (fun σ ↦ ∫ t in (0 : ℝ)..s, K.lower σ t * v t)
      (∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.lower σ t) s * v t) s := by
    have hcont_d1 := K.continuous_deriv_lower hr
    obtain ⟨M1, hM1⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      hcont_d1.abs.continuousOn).bddAbove
    have hM1_nn : 0 ≤ M1 := (abs_nonneg _).trans
      (hM1 ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun σ t ↦ K.lower σ t * v t) (F' := fun σ t ↦ deriv (fun z ↦ K.lower z t) σ * v t)
      (bound := fun _ ↦ M1 * Mv) (Metric.ball_mem_nhds s hε) ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_).2
    · exact Eventually.of_forall fun σ ↦
        ((hcd1.continuous.comp (continuous_const.prodMk continuous_id)).measurable.mul
          hv_meas).aestronglyMeasurable
    · exact intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2.le⟩
        (hcd1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hv_meas hv_bdd
    · exact ((hcont_d1.comp (continuous_const.prodMk continuous_id)).measurable.mul
        hv_meas).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht σ hσ ↦ ?_
      rw [uIoc_of_le hs.1.le] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hs.2.le⟩
      exact mul_le_mul (hM1 ⟨(σ, t), ⟨hball hσ, ht_mem⟩, rfl⟩) (hv_bdd t ht_mem)
        (abs_nonneg _) hM1_nn
    · refine Eventually.of_forall fun t _ σ _ ↦ ?_
      have hd : HasDerivAt (fun z ↦ K.lower z t) (deriv (fun z ↦ K.lower z t) σ) σ :=
        ((hcd1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero σ).hasDerivAt
      exact hd.mul_const (v t)
  have hd_right : HasDerivAt (fun σ ↦ ∫ t in s..1, K.upper σ t * v t)
      (∫ t in s..1, deriv (fun σ ↦ K.upper σ t) s * v t) s := by
    have hcont_d2 := K.continuous_deriv_upper hr
    obtain ⟨M2, hM2⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      hcont_d2.abs.continuousOn).bddAbove
    have hM2_nn : 0 ≤ M2 := (abs_nonneg _).trans
      (hM2 ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun σ t ↦ K.upper σ t * v t) (F' := fun σ t ↦ deriv (fun z ↦ K.upper z t) σ * v t)
      (bound := fun _ ↦ M2 * Mv) (Metric.ball_mem_nhds s hε) ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_).2
    · exact Eventually.of_forall fun σ ↦
        ((hcd2.continuous.comp (continuous_const.prodMk continuous_id)).measurable.mul
          hv_meas).aestronglyMeasurable
    · exact intervalIntegrable_continuousOn_mul_bounded ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩
        (hcd2.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hv_meas hv_bdd
    · exact ((hcont_d2.comp (continuous_const.prodMk continuous_id)).measurable.mul
        hv_meas).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht σ hσ ↦ ?_
      rw [uIoc_of_le hs.2.le] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le.trans ht.1.le, ht.2⟩
      exact mul_le_mul (hM2 ⟨(σ, t), ⟨hball hσ, ht_mem⟩, rfl⟩) (hv_bdd t ht_mem)
        (abs_nonneg _) hM2_nn
    · refine Eventually.of_forall fun t _ σ _ ↦ ?_
      have hd : HasDerivAt (fun z ↦ K.upper z t) (deriv (fun z ↦ K.upper z t) σ) σ :=
        ((hcd2.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero σ).hasDerivAt
      exact hd.mul_const (v t)
  have hd_diag : HasDerivAt
      (fun σ ↦ ∫ t in s..σ, (K.lower σ t - K.upper σ t) * v t) 0 s := by
    have hcd_diff : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ K.lower p.1 p.2 - K.upper p.1 p.2) :=
      hcd1.sub hcd2
    have hcont_dt : Continuous (fun p : ℝ × ℝ ↦
        fderiv ℝ (fun q : ℝ × ℝ ↦ K.lower q.1 q.2 - K.upper q.1 q.2) p (0, 1)) :=
      (hcd_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨L, hL⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      hcont_dt.abs.continuousOn).bddAbove
    have hL_nn : 0 ≤ L := (abs_nonneg _).trans
      (hL ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min (min s (1 - s)) (c / (L * Mv + 1)) :=
      lt_min (lt_min hs.1 (by linarith [hs.2])) (div_pos hc (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hsh_mem : s + h ∈ unitIcc := by
      have h1 : |h| < min s (1 - s) := hh.trans_le (min_le_left _ _)
      rw [abs_lt] at h1
      exact ⟨by linarith [min_le_left s (1 - s)], by linarith [min_le_right s (1 - s)]⟩
    have h_uIcc_sub : uIcc s (s + h) ⊆ unitIcc := fun t ht ↦ by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hs.1.le.trans h1, h2.trans hsh_mem.2⟩
      · exact ⟨hsh_mem.1.trans h1, h2.trans hs.2.le⟩
    have hpt : ∀ t ∈ uIcc s (s + h),
        |(K.lower (s + h) t - K.upper (s + h) t) * v t| ≤ L * Mv * |h| := by
      intro t ht
      have hdiff_zero : K.lower (s + h) (s + h) - K.upper (s + h) (s + h) = 0 :=
        sub_eq_zero.mpr (K.lower_diag_eq_upper_diag hsh_mem)
      have hmv : ‖(K.lower (s + h) t - K.upper (s + h) t) -
          (K.lower (s + h) (s + h) - K.upper (s + h) (s + h))‖ ≤ L * ‖t - (s + h)‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := unitIcc)
          (f := fun τ ↦ K.lower (s + h) τ - K.upper (s + h) τ)
          (f' := fun τ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ K.lower q.1 q.2 - K.upper q.1 q.2)
            (s + h, τ) (0, 1))
          (fun τ _ ↦ by
            have hf := (hcd_diff.differentiable one_ne_zero (s + h, τ)).hasFDerivAt
            have hp : HasDerivAt (fun z : ℝ ↦ (s + h, z)) ((0 : ℝ), (1 : ℝ)) τ :=
              (hasDerivAt_const τ (s + h)).prodMk (hasDerivAt_id τ)
            exact (hf.comp_hasDerivAt τ hp).hasDerivWithinAt)
          (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hL ⟨(s + h, τ), ⟨hsh_mem, hτ⟩, rfl⟩)
          (convex_Icc 0 1) hsh_mem (h_uIcc_sub ht)
      rw [hdiff_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hdist : |t - (s + h)| ≤ |h| := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      rw [abs_mul]
      calc |K.lower (s + h) t - K.upper (s + h) t| * |v t|
          ≤ (L * |t - (s + h)|) * Mv :=
            mul_le_mul hmv (hv_bdd t (h_uIcc_sub ht)) (abs_nonneg _)
              (mul_nonneg hL_nn (abs_nonneg _))
        _ ≤ (L * |h|) * Mv :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hL_nn) hMv
        _ = L * Mv * |h| := by ring
    have hint_bd : ‖∫ t in s..(s + h), (K.lower (s + h) t - K.upper (s + h) t) * v t‖ ≤
        L * Mv * |h| * |(s + h) - s| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Real.norm_eq_abs]
      exact hpt t (Set.uIoc_subset_uIcc ht)
    rw [add_sub_cancel_left] at hint_bd
    have hh_c : |h| < c / (L * Mv + 1) := hh.trans_le (min_le_right _ _)
    have hmul_le : L * Mv * |h| ≤ c := by
      have h1 : (L * Mv + 1) * |h| < c := by
        rwa [lt_div_iff₀' (by positivity : 0 < L * Mv + 1)] at hh_c
      nlinarith [abs_nonneg h]
    calc ‖∫ t in s..(s + h), (K.lower (s + h) t - K.upper (s + h) t) * v t‖
        ≤ L * Mv * |h| * |h| := hint_bd
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hmul_le (abs_nonneg h)
      _ = c * ‖h‖ := by rw [Real.norm_eq_abs]
  have hsum := (hd_left.add hd_right).add hd_diag
  rw [add_zero] at hsum
  have hsum_eq : (fun σ ↦ (∫ t in (0 : ℝ)..s, K.lower σ t * v t) +
        (∫ t in s..1, K.upper σ t * v t) +
        (∫ t in s..σ, (K.lower σ t - K.upper σ t) * v t)) =ᶠ[𝓝 s]
      (fun σ ↦ (∫ t in (0 : ℝ)..σ, K.lower σ t * v t) +
        (∫ t in σ..1, K.upper σ t * v t)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
    have hσm : σ ∈ unitIcc := ⟨hσ.1.le, hσ.2.le⟩
    have hsm : s ∈ unitIcc := ⟨hs.1.le, hs.2.le⟩
    have h0m : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
    have h1m : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩
    have hcont1 : ContinuousOn (fun t ↦ K.lower σ t) unitIcc :=
      (hcd1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hcont2 : ContinuousOn (fun t ↦ K.upper σ t) unitIcc :=
      (hcd2.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hi1_0s := intervalIntegrable_continuousOn_mul_bounded h0m hsm hcont1 hv_meas hv_bdd
    have hi1_sσ := intervalIntegrable_continuousOn_mul_bounded hsm hσm hcont1 hv_meas hv_bdd
    have hi2_sσ := intervalIntegrable_continuousOn_mul_bounded hsm hσm hcont2 hv_meas hv_bdd
    have hi2_σ1 := intervalIntegrable_continuousOn_mul_bounded hσm h1m hcont2 hv_meas hv_bdd
    have hsub_int : ∫ t in s..σ, (K.lower σ t - K.upper σ t) * v t =
        (∫ t in s..σ, K.lower σ t * v t) - (∫ t in s..σ, K.upper σ t * v t) := by
      rw [show (fun t ↦ (K.lower σ t - K.upper σ t) * v t) =
          fun t ↦ K.lower σ t * v t - K.upper σ t * v t by ext t; ring]
      exact intervalIntegral.integral_sub hi1_sσ hi2_sσ
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi1_0s hi1_sσ
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals hi2_sσ hi2_σ1
    linarith
  exact hsum.congr_of_eventuallyEq (hev.trans hsum_eq.symm)

/-- **Uniform derivative bound for a two-variable Green's kernel integral operator** (Eq. (2.15)):
for $r \ge 1$, bounded measurable $v$ on $[0, 1]$ with $|v(t)| \le M_v$, and $s \in (0, 1)$,
$\bigl|\frac{d}{ds}\int_0^1 k(s, t) v(t)\,dt\bigr| \le C_4(k)\, M_v$. -/
theorem abs_deriv_integral_mul_le {r : ℕ} (hr : 1 ≤ r) (K : GreenKernel2D r)
    {v : ℝ → ℝ} {Mv : ℝ} (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ Mv)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun σ ↦ ∫ t in (0 : ℝ)..1, K.toFun σ t * v t) s| ≤ K.derivSBound * Mv := by
  have hMv : 0 ≤ Mv := (abs_nonneg (v 0)).trans (hv_bdd 0 ⟨le_rfl, zero_le_one⟩)
  rw [(K.hasDerivAt_integral_mul hr hv_meas hv_bdd hs).deriv]
  have h1 : |∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.lower σ t) s * v t| ≤
      K.derivSBound * Mv * s := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ deriv (fun σ ↦ K.lower σ t) s * v t) (a := 0) (b := s) (C := K.derivSBound * Mv)
      fun t ht ↦ by
        rw [uIoc_of_le hs.1.le] at ht
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (K.abs_deriv_lower_le hr ht.1.le ht.2 hs.2.le)
          (hv_bdd t ⟨ht.1.le, ht.2.trans hs.2.le⟩) (abs_nonneg _) K.derivSBound_nonneg
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs.1] at hbd
    exact hbd
  have h2 : |∫ t in s..1, deriv (fun σ ↦ K.upper σ t) s * v t| ≤
      K.derivSBound * Mv * (1 - s) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ deriv (fun σ ↦ K.upper σ t) s * v t) (a := s) (b := 1) (C := K.derivSBound * Mv)
      fun t ht ↦ by
        rw [uIoc_of_le hs.2.le] at ht
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (K.abs_deriv_upper_le hr hs.1.le ht.1.le ht.2)
          (hv_bdd t ⟨hs.1.le.trans ht.1.le, ht.2⟩) (abs_nonneg _) K.derivSBound_nonneg
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs.2)] at hbd
    exact hbd
  calc |(∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.lower σ t) s * v t) +
        (∫ t in s..1, deriv (fun σ ↦ K.upper σ t) s * v t)|
      ≤ |∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.lower σ t) s * v t| +
        |∫ t in s..1, deriv (fun σ ↦ K.upper σ t) s * v t| := abs_add_le _ _
    _ ≤ K.derivSBound * Mv * s + K.derivSBound * Mv * (1 - s) := add_le_add h1 h2
    _ = K.derivSBound * Mv := by ring

end GreenKernel2D

namespace GreenUrysohnKernel

/-- Continuity on $[0, 1]$ of $s \mapsto \mathcal{K}(x)(s)$ for bounded measurable $x$. -/
theorem continuousOn_urysohnOp {r : ℕ} (K : GreenUrysohnKernel r)
    {x : ℝ → ℝ} {R : ℝ} (hx_meas : Measurable x) (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ R) :
    ContinuousOn (urysohnOp K.κ x) unitIcc := by
  have h0m : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩
  have hcomp : IsCompact (unitIcc ×ˢ (unitIcc ×ˢ Set.Icc (-R) R)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have huc : UniformContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K.du 0 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ (unitIcc ×ˢ Set.Icc (-R) R)) :=
    hcomp.uniformContinuousOn_of_continuous
      ((K.continuousOn_du 0 (by omega)).mono fun p hp ↦ ⟨hp.1, hp.2.1⟩)
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, huc_δ⟩ := huc (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq, urysohnOp_apply, urysohnOp_apply]
  have hint_fn : ∀ σ ∈ unitIcc, IntervalIntegrable (fun t ↦ K.κ σ t (x t)) volume 0 1 :=
    fun σ hσ ↦
    intervalIntegrable_of_aestronglyMeasurable_bounded
      (K.aestronglyMeasurable_du_comp (i := 0) (by omega) hσ hx_meas h0m h1m)
      (M := K.duBound R) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        simpa [GreenUrysohnKernel.du_zero] using
          K.abs_du_le_duBound (i := 0) (by omega) hσ ht (hx_bdd t ht)
  rw [← intervalIntegral.integral_sub (hint_fn s hs) (hint_fn s₀ hs₀)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ K.κ s t (x t) - K.κ s₀ t (x t)) (a := 0) (b := 1) (C := ε / 2) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      have hp_dist : dist (s, (t, x t)) (s₀, (t, x t)) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      simpa [Real.dist_eq, GreenUrysohnKernel.du_zero] using
        (huc_δ (s, (t, x t)) ⟨hs, ht', abs_le.mp (hx_bdd t ht')⟩
          (s₀, (t, x t)) ⟨hs₀, ht', abs_le.mp (hx_bdd t ht')⟩ hp_dist).le
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hbd
  linarith

/-- Continuity on $[0, 1]$ of $s \mapsto \mathcal{K}''(x)(v_1, v_2)(s)$ for bounded measurable
$x, v_1, v_2$. -/
theorem continuousOn_urysohnDeriv2 {r : ℕ} (K : GreenUrysohnKernel r)
    {x v₁ v₂ : ℝ → ℝ} {R M₁ M₂ : ℝ}
    (hx_meas : Measurable x) (hv₁_meas : Measurable v₁) (hv₂_meas : Measurable v₂)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ R)
    (hv₁_bdd : ∀ t ∈ unitIcc, |v₁ t| ≤ M₁) (hv₂_bdd : ∀ t ∈ unitIcc, |v₂ t| ≤ M₂) :
    ContinuousOn (urysohnDeriv2 K.κ x v₁ v₂) unitIcc := by
  have h0m : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (v₁ 0)).trans (hv₁_bdd 0 h0m)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg (v₂ 0)).trans (hv₂_bdd 0 h0m)
  have hMv : 0 ≤ M₁ * M₂ := mul_nonneg hM₁ hM₂
  have hcomp : IsCompact (unitIcc ×ˢ (unitIcc ×ˢ Set.Icc (-R) R)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have huc : UniformContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K.du 2 p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ (unitIcc ×ˢ Set.Icc (-R) R)) :=
    hcomp.uniformContinuousOn_of_continuous
      ((K.continuousOn_du 2 (by omega)).mono fun p hp ↦ ⟨hp.1, hp.2.1⟩)
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, huc_δ⟩ := huc (ε / (M₁ * M₂ + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq, urysohnDeriv2_apply, urysohnDeriv2_apply]
  have hint_fn : ∀ σ ∈ unitIcc,
      IntervalIntegrable (fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ σ t u) (x t) * v₁ t * v₂ t)
        volume 0 1 := fun σ hσ ↦
    intervalIntegrable_of_aestronglyMeasurable_bounded
      (((K.aestronglyMeasurable_du_comp (i := 2) (by omega) hσ hx_meas h0m h1m).mul
        hv₁_meas.aestronglyMeasurable).mul hv₂_meas.aestronglyMeasurable)
      (M := K.duBound R * M₁ * M₂) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (K.abs_du_le_duBound (i := 2) (by omega) hσ ht (hx_bdd t ht))
          (hv₁_bdd t ht) (abs_nonneg _) (K.duBound_nonneg R))
          (hv₂_bdd t ht) (abs_nonneg _) (mul_nonneg (K.duBound_nonneg R) hM₁)
  rw [← intervalIntegral.integral_sub (hint_fn s hs) (hint_fn s₀ hs₀)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ s t u) (x t) * v₁ t * v₂ t -
      iteratedDeriv 2 (fun u ↦ K.κ s₀ t u) (x t) * v₁ t * v₂ t) (a := 0) (b := 1)
    (C := (ε / (M₁ * M₂ + 1)) * (M₁ * M₂)) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs,
        show iteratedDeriv 2 (fun u ↦ K.κ s t u) (x t) * v₁ t * v₂ t -
            iteratedDeriv 2 (fun u ↦ K.κ s₀ t u) (x t) * v₁ t * v₂ t =
          (K.du 2 s t (x t) - K.du 2 s₀ t (x t)) * (v₁ t * v₂ t) by
            simp only [GreenUrysohnKernel.du_def]; ring, abs_mul, abs_mul]
      have hp_dist : dist (s, (t, x t)) (s₀, (t, x t)) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      have hkd : |K.du 2 s t (x t) - K.du 2 s₀ t (x t)| ≤ ε / (M₁ * M₂ + 1) := by
        simpa [Real.dist_eq] using (huc_δ (s, (t, x t)) ⟨hs, ht', abs_le.mp (hx_bdd t ht')⟩
          (s₀, (t, x t)) ⟨hs₀, ht', abs_le.mp (hx_bdd t ht')⟩ hp_dist).le
      exact mul_le_mul hkd (mul_le_mul (hv₁_bdd t ht') (hv₂_bdd t ht') (abs_nonneg _) hM₁)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hbd
  calc |∫ t in (0 : ℝ)..1, (iteratedDeriv 2 (fun u ↦ K.κ s t u) (x t) * v₁ t * v₂ t -
        iteratedDeriv 2 (fun u ↦ K.κ s₀ t u) (x t) * v₁ t * v₂ t)|
      ≤ (ε / (M₁ * M₂ + 1)) * (M₁ * M₂) := hbd
    _ < (ε / (M₁ * M₂ + 1)) * (M₁ * M₂ + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Lemma 2.1 (differentiability part)**: for $r \ge 1$, $x, v_1, v_2$ measurable and bounded on
$[0, 1]$ with $|x(t)| \le R$, the function $s \mapsto \mathcal{K}''(x)(v_1, v_2)(s)$ is
differentiable on $(0, 1)$ with derivative
$\int_0^s \partial_s q_1(s, t, x(t)) v_1(t) v_2(t)\,dt +
\int_s^1 \partial_s q_2(s, t, x(t)) v_1(t) v_2(t)\,dt$. -/
theorem hasDerivAt_urysohnDeriv2 {r : ℕ} (hr : 1 ≤ r) (K : GreenUrysohnKernel r)
    {x v₁ v₂ : ℝ → ℝ} {R M₁ M₂ : ℝ}
    (hx_meas : Measurable x) (hv₁_meas : Measurable v₁) (hv₂_meas : Measurable v₂)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ R)
    (hv₁_bdd : ∀ t ∈ unitIcc, |v₁ t| ≤ M₁) (hv₂_bdd : ∀ t ∈ unitIcc, |v₂ t| ≤ M₂)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (urysohnDeriv2 K.κ x v₁ v₂)
      ((∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.q₁ σ t (x t)) s * v₁ t * v₂ t) +
        (∫ t in s..1, deriv (fun σ ↦ K.q₂ σ t (x t)) s * v₁ t * v₂ t)) s := by
  have h0m : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
  have hR : 0 ≤ R := (abs_nonneg (x 0)).trans (hx_bdd 0 h0m)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (v₁ 0)).trans (hv₁_bdd 0 h0m)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg (v₂ 0)).trans (hv₂_bdd 0 h0m)
  have hcd1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ K.q₁ p.1 p.2.1 p.2.2) :=
    K.contDiff_q₁.of_le (by exact_mod_cast hr)
  have hcd2 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ K.q₂ p.1 p.2.1 p.2.2) :=
    K.contDiff_q₂.of_le (by exact_mod_cast hr)
  let w : ℝ → ℝ := fun t ↦ v₁ t * v₂ t
  have hw_meas : Measurable w := hv₁_meas.mul hv₂_meas
  have hw_bdd : ∀ t ∈ unitIcc, |w t| ≤ M₁ * M₂ := fun t ht ↦ by
    rw [abs_mul]; exact mul_le_mul (hv₁_bdd t ht) (hv₂_bdd t ht) (abs_nonneg _) hM₁
  have hMv : 0 ≤ M₁ * M₂ := mul_nonneg hM₁ hM₂
  have hint_q : ∀ (F : ℝ → ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) →
      ∀ (σ a b : ℝ), σ ∈ unitIcc → a ∈ unitIcc → b ∈ unitIcc →
      IntervalIntegrable (fun t ↦ F σ t (x t) * w t) volume a b := by
    intro F hF σ a b hσ ha hb
    have hsub : uIcc a b ⊆ unitIcc := fun t ht ↦ by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ha.1.trans h1, h2.trans hb.2⟩
      · exact ⟨hb.1.trans h1, h2.trans ha.2⟩
    have hcomp : IsCompact (unitIcc ×ˢ (unitIcc ×ˢ Set.Icc (-R) R)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨MF, hMF⟩ := (hcomp.image_of_continuousOn hF.abs.continuousOn).bddAbove
    have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans
      (hMF ⟨(0, 0, 0), ⟨h0m, h0m, by constructor <;> linarith⟩, rfl⟩)
    refine intervalIntegrable_of_measurable_bounded
      ((hF.measurable.comp (measurable_const.prodMk (measurable_id.prodMk hx_meas))).mul hw_meas)
      (M := MF * (M₁ * M₂)) fun t ht ↦ ?_
    have ht' := hsub ht
    rw [abs_mul]
    exact mul_le_mul (hMF ⟨(σ, t, x t), ⟨hσ, ht', abs_le.mp (hx_bdd t ht')⟩, rfl⟩)
      (hw_bdd t ht') (abs_nonneg _) hMF_nn
  have hev : urysohnDeriv2 K.κ x v₁ v₂ =ᶠ[𝓝 s]
      (fun σ ↦ (∫ t in (0 : ℝ)..σ, K.q₁ σ t (x t) * w t) +
        (∫ t in σ..1, K.q₂ σ t (x t) * w t)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
    have hσm : σ ∈ unitIcc := ⟨hσ.1.le, hσ.2.le⟩
    have h1m : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩
    have hint_l : IntervalIntegrable
        (fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ σ t u) (x t) * v₁ t * v₂ t) volume 0 σ := by
      refine (hint_q K.q₁ hcd1.continuous σ 0 σ hσm h0m hσm).congr ?_
      intro t ht
      rw [uIoc_of_le hσ.1.le] at ht
      simp only [w, mul_assoc, K.q_eq_q₁ ht.1.le ht.2 hσ.2.le]
    have hint_r : IntervalIntegrable
        (fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ σ t u) (x t) * v₁ t * v₂ t) volume σ 1 := by
      refine (hint_q K.q₂ hcd2.continuous σ σ 1 hσm hσm h1m).congr ?_
      intro t ht
      rw [uIoc_of_le hσ.2.le] at ht
      simp only [w, mul_assoc, K.q_eq_q₂ hσ.1.le ht.1.le ht.2]
    rw [urysohnDeriv2_apply, ← integral_add_adjacent_intervals hint_l hint_r]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hσ.1.le] at ht
      simp only [w, mul_assoc, K.q_eq_q₁ ht.1 ht.2 hσ.2.le]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hσ.2.le] at ht
      simp only [w, mul_assoc, K.q_eq_q₂ hσ.1.le ht.1 ht.2]
  have hε : 0 < min s (1 - s) := lt_min hs.1 (by linarith [hs.2])
  have hball : Metric.ball s (min s (1 - s)) ⊆ unitIcc := fun σ hσ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ
    exact ⟨by linarith [min_le_left s (1 - s)], by linarith [min_le_right s (1 - s)]⟩
  have hcomp_box : IsCompact ((unitIcc ×ˢ unitIcc) ×ˢ Set.Icc (-R) R) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hd_left : HasDerivAt (fun σ ↦ ∫ t in (0 : ℝ)..s, K.q₁ σ t (x t) * w t)
      (∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.q₁ σ t (x t)) s * w t) s := by
    have hcont_d1 := K.continuous_deriv_q₁ hr
    obtain ⟨M_d1, hM_d1⟩ := (hcomp_box.image_of_continuousOn hcont_d1.abs.continuousOn).bddAbove
    have hM_d1_nn : 0 ≤ M_d1 := (abs_nonneg _).trans
      (hM_d1 ⟨((0, 0), 0), ⟨⟨h0m, h0m⟩, by constructor <;> linarith⟩, rfl⟩)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun σ t ↦ K.q₁ σ t (x t) * w t)
      (F' := fun σ t ↦ deriv (fun z ↦ K.q₁ z t (x t)) σ * w t)
      (bound := fun _ ↦ M_d1 * (M₁ * M₂)) (Metric.ball_mem_nhds s hε) ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_).2
    · exact Eventually.of_forall fun σ ↦
        ((hcd1.continuous.measurable.comp
          (measurable_const.prodMk (measurable_id.prodMk hx_meas))).mul
            hw_meas).aestronglyMeasurable
    · exact hint_q K.q₁ hcd1.continuous s 0 s ⟨hs.1.le, hs.2.le⟩ h0m ⟨hs.1.le, hs.2.le⟩
    · exact ((hcont_d1.measurable.comp
        ((measurable_const.prodMk measurable_id).prodMk hx_meas)).mul
          hw_meas).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht σ hσ ↦ ?_
      rw [uIoc_of_le hs.1.le] at ht
      have ht' : t ∈ unitIcc := ⟨ht.1.le, ht.2.trans hs.2.le⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM_d1 ⟨((σ, t), x t), ⟨⟨hball hσ, ht'⟩, abs_le.mp (hx_bdd t ht')⟩, rfl⟩)
        (hw_bdd t ht') (abs_nonneg _) hM_d1_nn
    · refine Eventually.of_forall fun t _ σ _ ↦ ?_
      have hd : HasDerivAt (fun z ↦ K.q₁ z t (x t)) (deriv (fun z ↦ K.q₁ z t (x t)) σ) σ :=
        ((hcd1.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
          one_ne_zero σ).hasDerivAt
      exact hd.mul_const (w t)
  have hd_right : HasDerivAt (fun σ ↦ ∫ t in s..1, K.q₂ σ t (x t) * w t)
      (∫ t in s..1, deriv (fun σ ↦ K.q₂ σ t (x t)) s * w t) s := by
    have hcont_d2 := K.continuous_deriv_q₂ hr
    obtain ⟨M_d2, hM_d2⟩ := (hcomp_box.image_of_continuousOn hcont_d2.abs.continuousOn).bddAbove
    have hM_d2_nn : 0 ≤ M_d2 := (abs_nonneg _).trans
      (hM_d2 ⟨((0, 0), 0), ⟨⟨h0m, h0m⟩, by constructor <;> linarith⟩, rfl⟩)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun σ t ↦ K.q₂ σ t (x t) * w t)
      (F' := fun σ t ↦ deriv (fun z ↦ K.q₂ z t (x t)) σ * w t)
      (bound := fun _ ↦ M_d2 * (M₁ * M₂)) (Metric.ball_mem_nhds s hε) ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_).2
    · exact Eventually.of_forall fun σ ↦
        ((hcd2.continuous.measurable.comp
          (measurable_const.prodMk (measurable_id.prodMk hx_meas))).mul
            hw_meas).aestronglyMeasurable
    · exact hint_q K.q₂ hcd2.continuous s s 1 ⟨hs.1.le, hs.2.le⟩ ⟨hs.1.le, hs.2.le⟩
        ⟨zero_le_one, le_rfl⟩
    · exact ((hcont_d2.measurable.comp
        ((measurable_const.prodMk measurable_id).prodMk hx_meas)).mul
          hw_meas).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht σ hσ ↦ ?_
      rw [uIoc_of_le hs.2.le] at ht
      have ht' : t ∈ unitIcc := ⟨hs.1.le.trans ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM_d2 ⟨((σ, t), x t), ⟨⟨hball hσ, ht'⟩, abs_le.mp (hx_bdd t ht')⟩, rfl⟩)
        (hw_bdd t ht') (abs_nonneg _) hM_d2_nn
    · refine Eventually.of_forall fun t _ σ _ ↦ ?_
      have hd : HasDerivAt (fun z ↦ K.q₂ z t (x t)) (deriv (fun z ↦ K.q₂ z t (x t)) σ) σ :=
        ((hcd2.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
          one_ne_zero σ).hasDerivAt
      exact hd.mul_const (w t)
  have hd_diag : HasDerivAt
      (fun σ ↦ ∫ t in s..σ, (K.q₁ σ t (x t) - K.q₂ σ t (x t)) * w t) 0 s := by
    have hcd_diff : ContDiff ℝ 1
        (fun p : ℝ × ℝ × ℝ ↦ K.q₁ p.1 p.2.1 p.2.2 - K.q₂ p.1 p.2.1 p.2.2) :=
      hcd1.sub hcd2
    have hcont_dt : Continuous (fun p : ℝ × ℝ × ℝ ↦
        fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ K.q₁ q.1 q.2.1 q.2.2 - K.q₂ q.1 q.2.1 q.2.2)
          p (0, 1, 0)) :=
      (hcd_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcomp : IsCompact (unitIcc ×ˢ (unitIcc ×ˢ Set.Icc (-R) R)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨L, hL⟩ := (hcomp.image_of_continuousOn hcont_dt.abs.continuousOn).bddAbove
    have hL_nn : 0 ≤ L := (abs_nonneg _).trans
      (hL ⟨(0, 0, 0), ⟨h0m, h0m, by constructor <;> linarith⟩, rfl⟩)
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min (min s (1 - s)) (c / (L * (M₁ * M₂) + 1)) :=
      lt_min (lt_min hs.1 (by linarith [hs.2])) (div_pos hc (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hsh_mem : s + h ∈ unitIcc := by
      have h1 : |h| < min s (1 - s) := hh.trans_le (min_le_left _ _)
      rw [abs_lt] at h1
      exact ⟨by linarith [min_le_left s (1 - s)], by linarith [min_le_right s (1 - s)]⟩
    have h_uIcc_sub : uIcc s (s + h) ⊆ unitIcc := fun t ht ↦ by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hs.1.le.trans h1, h2.trans hsh_mem.2⟩
      · exact ⟨hsh_mem.1.trans h1, h2.trans hs.2.le⟩
    have hpt : ∀ t ∈ uIcc s (s + h),
        |(K.q₁ (s + h) t (x t) - K.q₂ (s + h) t (x t)) * w t| ≤ L * (M₁ * M₂) * |h| := by
      intro t ht
      have hdiff_zero : K.q₁ (s + h) (s + h) (x t) - K.q₂ (s + h) (s + h) (x t) = 0 :=
        sub_eq_zero.mpr (K.q₁_diag_eq_q₂_diag hsh_mem (x t))
      have hmv : ‖(K.q₁ (s + h) t (x t) - K.q₂ (s + h) t (x t)) -
          (K.q₁ (s + h) (s + h) (x t) - K.q₂ (s + h) (s + h) (x t))‖ ≤ L * ‖t - (s + h)‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := unitIcc)
          (f := fun τ ↦ K.q₁ (s + h) τ (x t) - K.q₂ (s + h) τ (x t))
          (f' := fun τ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦
            K.q₁ q.1 q.2.1 q.2.2 - K.q₂ q.1 q.2.1 q.2.2) (s + h, τ, x t) (0, 1, 0))
          (fun τ _ ↦ by
            have hf := (hcd_diff.differentiable one_ne_zero (s + h, τ, x t)).hasFDerivAt
            have hp : HasDerivAt (fun z : ℝ ↦ (s + h, z, x t))
                ((0 : ℝ), (1 : ℝ), (0 : ℝ)) τ :=
              (hasDerivAt_const τ (s + h)).prodMk
                ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (x t)))
            exact (hf.comp_hasDerivAt τ hp).hasDerivWithinAt)
          (fun τ hτ ↦ by
            rw [Real.norm_eq_abs]
            exact hL ⟨(s + h, τ, x t), ⟨hsh_mem, hτ, abs_le.mp (hx_bdd t (h_uIcc_sub ht))⟩, rfl⟩)
          (convex_Icc 0 1) hsh_mem (h_uIcc_sub ht)
      rw [hdiff_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hdist : |t - (s + h)| ≤ |h| := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      rw [abs_mul]
      calc |K.q₁ (s + h) t (x t) - K.q₂ (s + h) t (x t)| * |w t|
          ≤ (L * |t - (s + h)|) * (M₁ * M₂) :=
            mul_le_mul hmv (hw_bdd t (h_uIcc_sub ht)) (abs_nonneg _)
              (mul_nonneg hL_nn (abs_nonneg _))
        _ ≤ (L * |h|) * (M₁ * M₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hL_nn) hMv
        _ = L * (M₁ * M₂) * |h| := by ring
    have hint_bd : ‖∫ t in s..(s + h), (K.q₁ (s + h) t (x t) - K.q₂ (s + h) t (x t)) * w t‖ ≤
        L * (M₁ * M₂) * |h| * |(s + h) - s| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Real.norm_eq_abs]
      exact hpt t (Set.uIoc_subset_uIcc ht)
    rw [add_sub_cancel_left] at hint_bd
    have hh_c : |h| < c / (L * (M₁ * M₂) + 1) := hh.trans_le (min_le_right _ _)
    have hmul_le : L * (M₁ * M₂) * |h| ≤ c := by
      have h1 : (L * (M₁ * M₂) + 1) * |h| < c := by
        rwa [lt_div_iff₀' (by positivity : 0 < L * (M₁ * M₂) + 1)] at hh_c
      nlinarith [abs_nonneg h]
    calc ‖∫ t in s..(s + h), (K.q₁ (s + h) t (x t) - K.q₂ (s + h) t (x t)) * w t‖
        ≤ L * (M₁ * M₂) * |h| * |h| := hint_bd
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hmul_le (abs_nonneg h)
      _ = c * ‖h‖ := by rw [Real.norm_eq_abs]
  have hsum := ((hd_left.add hd_right).add hd_diag)
  rw [add_zero] at hsum
  have hsum_eq : (fun σ ↦ (∫ t in (0 : ℝ)..s, K.q₁ σ t (x t) * w t) +
        (∫ t in s..1, K.q₂ σ t (x t) * w t) +
        (∫ t in s..σ, (K.q₁ σ t (x t) - K.q₂ σ t (x t)) * w t)) =ᶠ[𝓝 s]
      (fun σ ↦ (∫ t in (0 : ℝ)..σ, K.q₁ σ t (x t) * w t) +
        (∫ t in σ..1, K.q₂ σ t (x t) * w t)) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ
    have hσm : σ ∈ unitIcc := ⟨hσ.1.le, hσ.2.le⟩
    have hsm : s ∈ unitIcc := ⟨hs.1.le, hs.2.le⟩
    have h1m : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩
    have hi1_0s := hint_q K.q₁ hcd1.continuous σ 0 s hσm h0m hsm
    have hi1_sσ := hint_q K.q₁ hcd1.continuous σ s σ hσm hsm hσm
    have hi2_sσ := hint_q K.q₂ hcd2.continuous σ s σ hσm hsm hσm
    have hi2_σ1 := hint_q K.q₂ hcd2.continuous σ σ 1 hσm hσm h1m
    have hsub_int : ∫ t in s..σ, (K.q₁ σ t (x t) - K.q₂ σ t (x t)) * w t =
        (∫ t in s..σ, K.q₁ σ t (x t) * w t) - (∫ t in s..σ, K.q₂ σ t (x t) * w t) := by
      rw [show (fun t ↦ (K.q₁ σ t (x t) - K.q₂ σ t (x t)) * w t) =
          fun t ↦ K.q₁ σ t (x t) * w t - K.q₂ σ t (x t) * w t by ext t; ring]
      exact intervalIntegral.integral_sub hi1_sσ hi2_sσ
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi1_0s hi1_sσ
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals hi2_sσ hi2_σ1
    linarith
  have hres := hsum.congr_of_eventuallyEq (hev.trans hsum_eq.symm)
  simpa only [w, mul_assoc] using hres

/-- **Lemma 2.1 (bound)**: for $r \ge 1$, $x \in \mathcal{B}(\phi, \delta)$ with
$\|x\|_\infty \le R$, and bounded measurable $v_1, v_2$ with $|v_i| \le M_i$ on $[0, 1]$,
$\bigl|\bigl(\mathcal{K}''(x)(v_1, v_2)\bigr)'(s)\bigr| \le C_3(R)\, M_1 M_2$ for all
$s \in (0, 1)$. -/
theorem abs_deriv_urysohnDeriv2_le {r : ℕ} (hr : 1 ≤ r) (K : GreenUrysohnKernel r)
    {x v₁ v₂ : ℝ → ℝ} {R M₁ M₂ : ℝ}
    (hx_meas : Measurable x) (hv₁_meas : Measurable v₁) (hv₂_meas : Measurable v₂)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ R)
    (hv₁_bdd : ∀ t ∈ unitIcc, |v₁ t| ≤ M₁) (hv₂_bdd : ∀ t ∈ unitIcc, |v₂ t| ≤ M₂)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (urysohnDeriv2 K.κ x v₁ v₂) s| ≤ K.derivSQBound R * M₁ * M₂ := by
  have h0m : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (v₁ 0)).trans (hv₁_bdd 0 h0m)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg (v₂ 0)).trans (hv₂_bdd 0 h0m)
  rw [(K.hasDerivAt_urysohnDeriv2 hr hx_meas hv₁_meas hv₂_meas hx_bdd hv₁_bdd hv₂_bdd hs).deriv]
  have h1 : |∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.q₁ σ t (x t)) s * v₁ t * v₂ t| ≤
      K.derivSQBound R * M₁ * M₂ * s := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ deriv (fun σ ↦ K.q₁ σ t (x t)) s * v₁ t * v₂ t)
      (a := 0) (b := s) (C := K.derivSQBound R * M₁ * M₂) fun t ht ↦ by
        rw [uIoc_of_le hs.1.le] at ht
        have ht' : t ∈ unitIcc := ⟨ht.1.le, ht.2.trans hs.2.le⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (K.abs_deriv_q₁_le hr ht.1.le ht.2 hs.2.le (hx_bdd t ht'))
          (hv₁_bdd t ht') (abs_nonneg _) (K.derivSQBound_nonneg R))
          (hv₂_bdd t ht') (abs_nonneg _) (mul_nonneg (K.derivSQBound_nonneg R) hM₁)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs.1] at hbd
    exact hbd
  have h2 : |∫ t in s..1, deriv (fun σ ↦ K.q₂ σ t (x t)) s * v₁ t * v₂ t| ≤
      K.derivSQBound R * M₁ * M₂ * (1 - s) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ deriv (fun σ ↦ K.q₂ σ t (x t)) s * v₁ t * v₂ t)
      (a := s) (b := 1) (C := K.derivSQBound R * M₁ * M₂) fun t ht ↦ by
        rw [uIoc_of_le hs.2.le] at ht
        have ht' : t ∈ unitIcc := ⟨hs.1.le.trans ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (K.abs_deriv_q₂_le hr hs.1.le ht.1.le ht.2 (hx_bdd t ht'))
          (hv₁_bdd t ht') (abs_nonneg _) (K.derivSQBound_nonneg R))
          (hv₂_bdd t ht') (abs_nonneg _) (mul_nonneg (K.derivSQBound_nonneg R) hM₁)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs.2)] at hbd
    exact hbd
  calc |(∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.q₁ σ t (x t)) s * v₁ t * v₂ t) +
        (∫ t in s..1, deriv (fun σ ↦ K.q₂ σ t (x t)) s * v₁ t * v₂ t)|
      ≤ |∫ t in (0 : ℝ)..s, deriv (fun σ ↦ K.q₁ σ t (x t)) s * v₁ t * v₂ t| +
        |∫ t in s..1, deriv (fun σ ↦ K.q₂ σ t (x t)) s * v₁ t * v₂ t| := abs_add_le _ _
    _ ≤ K.derivSQBound R * M₁ * M₂ * s + K.derivSQBound R * M₁ * M₂ * (1 - s) := add_le_add h1 h2
    _ = K.derivSQBound R * M₁ * M₂ := by ring

/-- **Equation (2.15)**: for $r \ge 1$, $\phi \in C^r(\mathbb{R})$, and bounded measurable $v$ on
$[0, 1]$ with $|v(t)| \le M_v$, the derivative of $\mathcal{K}'(\phi) v$ satisfies
$\bigl|\bigl(\mathcal{K}'(\phi) v\bigr)'(s)\bigr| \le C_4\, M_v$ for all $s \in (0, 1)$. -/
theorem abs_deriv_urysohnDeriv1_le {r : ℕ} (hr : 1 ≤ r) (K : GreenUrysohnKernel r)
    {phi v : ℝ → ℝ} {Mv : ℝ} (hphi : ContDiff ℝ r phi)
    (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ Mv)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (urysohnDeriv1 K.κ phi v) s| ≤ (K.ellStar phi hphi).derivSBound * Mv :=
  (K.ellStar phi hphi).abs_deriv_integral_mul_le hr hv_meas hv_bdd hs

end GreenUrysohnKernel

end Papers.arxiv_2012_08879
