module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.Iterations

/-!
# Operator Bounds, Taylor Remainders, and A Priori Convergence Rates (`eq1.5`–`eq:1.5`)

Proves from first principles under standard Lean axioms the Fréchet derivative and Taylor
remainder estimates (`eq:2.7`) and the a priori convergence orders `eq1.5`–`eq:1.5` of
G. Rakshit, A. S. Rane, and K. Patil, *"Richardson extrapolation for the iterated Galerkin solution
of Urysohn integral equations with Green's kernels"* (`arXiv:2012.08879v1`):

1. **Operator and Taylor remainder bounds**: uniform bounds on $\mathcal{K}^{(2)}$,
   $\mathcal{K}^{(3)}$, $\mathcal{R}_2$, and $\mathcal{R}_4$ (`eq:2.7`).
2. **A priori convergence rates (`eq1.5` and `eq:1.5`)**: from the Atkinson–Graham–Sloan
   identity `eq:2.6`, Kulkarni's estimate `eq:2.14`, and uniform convergence
   $\|x_n^S - \varphi\|_\infty \to 0$, establishes
   $\|x_n^S - \varphi\|_\infty = O(h^{\min(r + 2, 2r)})$ (i.e. $O(h^2)$ for $r = 1$ and
   $O(h^{r+2})$ for $r \ge 2$) and $\|x_n^G - \varphi\|_\infty = O(h^r)$.

## Main declarations

* `Papers.«arxiv-2012.08879».abs_urysohnDeriv2_le`,
  `Papers.«arxiv-2012.08879».abs_urysohnDeriv3_le`,
  `Papers.«arxiv-2012.08879».abs_taylorRem2_le`,
  `Papers.«arxiv-2012.08879».abs_taylorRem4_le`.
* `Papers.«arxiv-2012.08879».iteratedGalerkin_supNorm_bound`,
  `Papers.«arxiv-2012.08879».galerkin_supNorm_bound`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 1 (`eq1.5`, `eq:1.5`),
  * Section 3 (`eq:2.7`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Uniform Bounds for Fréchet Derivatives and Taylor Remainders -/

/-- Uniform bound on `|urysohnDeriv2 K.κ y v₁ v₂ s|` for `s ∈ [0, 1]` and bounded `y, v₁, v₂`. -/
lemma abs_urysohnDeriv2_le {d : ℕ} (K : GreenUrysohnKernel d)
    {y v₁ v₂ : ℝ → ℝ} {R M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hy_bdd : ∀ t ∈ unitIcc, |y t| ≤ R)
    (hv₁_bdd : ∀ t ∈ unitIcc, |v₁ t| ≤ M₁) (hv₂_bdd : ∀ t ∈ unitIcc, |v₂ t| ≤ M₂)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |urysohnDeriv2 K.κ y v₁ v₂ s| ≤ K.duBound R * M₁ * M₂ := by
  have _ := hM₂
  rw [urysohnDeriv2_apply]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ iteratedDeriv 2 (fun u ↦ K.κ s t u) (y t) * v₁ t * v₂ t)
    (a := 0) (b := 1) (C := K.duBound R * M₁ * M₂) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (K.abs_du_le_duBound (i := 2) (by omega) hs ht' (hy_bdd t ht'))
        (hv₁_bdd t ht') (abs_nonneg _) (K.duBound_nonneg R))
        (hv₂_bdd t ht') (abs_nonneg _) (mul_nonneg (K.duBound_nonneg R) hM₁)
  simpa [Real.norm_eq_abs] using hbd

/-- Uniform bound on `|urysohnDeriv3 K.κ y v₁ v₂ v₃ s|` for `s ∈ [0, 1]`. -/
lemma abs_urysohnDeriv3_le {d : ℕ} (K : GreenUrysohnKernel d)
    {y v₁ v₂ v₃ : ℝ → ℝ} {R M₁ M₂ M₃ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hy_bdd : ∀ t ∈ unitIcc, |y t| ≤ R)
    (hv₁_bdd : ∀ t ∈ unitIcc, |v₁ t| ≤ M₁) (hv₂_bdd : ∀ t ∈ unitIcc, |v₂ t| ≤ M₂)
    (hv₃_bdd : ∀ t ∈ unitIcc, |v₃ t| ≤ M₃)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |urysohnDeriv3 K.κ y v₁ v₂ v₃ s| ≤ K.duBound R * M₁ * M₂ * M₃ := by
  have _ := hM₃
  rw [urysohnDeriv3_apply]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ iteratedDeriv 3 (fun u ↦ K.κ s t u) (y t) * v₁ t * v₂ t * v₃ t)
    (a := 0) (b := 1) (C := K.duBound R * M₁ * M₂ * M₃) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul
        (K.abs_du_le_duBound (i := 3) (by omega) hs ht' (hy_bdd t ht'))
        (hv₁_bdd t ht') (abs_nonneg _) (K.duBound_nonneg R))
        (hv₂_bdd t ht') (abs_nonneg _) (mul_nonneg (K.duBound_nonneg R) hM₁))
        (hv₃_bdd t ht') (abs_nonneg _)
        (mul_nonneg (mul_nonneg (K.duBound_nonneg R) hM₁) hM₂)
  simpa [Real.norm_eq_abs] using hbd

/-- Uniform bound on the second-order Taylor remainder:
`|taylorRem2 K.κ x phi s| ≤ (1 / 2) * K.duBound R * Md ^ 2`. -/
lemma abs_taylorRem2_le {d : ℕ} (K : GreenUrysohnKernel d)
    {x phi : ℝ → ℝ} {R Md : ℝ} (hMd : 0 ≤ Md)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ R) (hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ R)
    (hdiff_bdd : ∀ t ∈ unitIcc, |x t - phi t| ≤ Md)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |taylorRem2 K.κ x phi s| ≤ (1 / 2 : ℝ) * K.duBound R * Md ^ 2 := by
  rw [taylorRem2_def]
  have hint_one : ∫ θ in (0 : ℝ)..1, (1 - θ) = 1 / 2 := by
    have hftc := integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ ↦ -((1 - θ) ^ 2) / 2) (f' := fun θ : ℝ ↦ 1 - θ) (a := 0) (b := 1)
      (fun θ _ ↦ by
        have hsub : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) θ := by
          simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
        have hp2 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) ^ 2)
            ((-1) * (1 - θ) + (1 - θ) * (-1)) θ := by
          simpa only [sq] using hsub.fun_mul hsub
        convert (hp2.neg.div_const 2) using 1; ring)
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
    norm_num at hftc; exact hftc
  have hdom : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ‖urysohnDeriv2 K.κ (fun t ↦ phi t + θ * (x t - phi t))
          (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) s * (1 - θ)‖ ≤
        (K.duBound R * Md ^ 2) * (1 - θ) := fun θ hθ ↦ by
    have hθ' := Ioc_subset_Icc_self hθ
    have h1m : 0 ≤ 1 - θ := by linarith [hθ'.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1m]
    have hconv : ∀ t ∈ unitIcc, |phi t + θ * (x t - phi t)| ≤ R := fun t ht ↦ by
      rw [show phi t + θ * (x t - phi t) = (1 - θ) * phi t + θ * x t by ring]
      calc |(1 - θ) * phi t + θ * x t| ≤ |(1 - θ) * phi t| + |θ * x t| := abs_add_le _ _
        _ = (1 - θ) * |phi t| + θ * |x t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1m, abs_of_nonneg hθ'.1]
        _ ≤ (1 - θ) * R + θ * R :=
            add_le_add (mul_le_mul_of_nonneg_left (hphi_bdd t ht) h1m)
              (mul_le_mul_of_nonneg_left (hx_bdd t ht) hθ'.1)
        _ = R := by ring
    have hd2 := abs_urysohnDeriv2_le K hMd hMd hconv hdiff_bdd hdiff_bdd hs
    calc |urysohnDeriv2 K.κ (fun t ↦ phi t + θ * (x t - phi t))
            (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) s| * (1 - θ)
        ≤ (K.duBound R * Md * Md) * (1 - θ) := mul_le_mul_of_nonneg_right hd2 h1m
      _ = (K.duBound R * Md ^ 2) * (1 - θ) := by ring
  have hint_rhs : IntervalIntegrable (fun θ : ℝ ↦ (K.duBound R * Md ^ 2) * (1 - θ)) volume 0 1 :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  calc |∫ θ in (0 : ℝ)..1, urysohnDeriv2 K.κ (fun t ↦ phi t + θ * (x t - phi t))
          (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) s * (1 - θ)|
      ≤ ∫ θ in (0 : ℝ)..1, (K.duBound R * Md ^ 2) * (1 - θ) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (.of_forall fun θ hθ ↦ hdom θ hθ) hint_rhs
    _ = (K.duBound R * Md ^ 2) * ∫ θ in (0 : ℝ)..1, (1 - θ) :=
        intervalIntegral.integral_const_mul _ _
    _ = (1 / 2 : ℝ) * K.duBound R * Md ^ 2 := by rw [hint_one]; ring

/-- Uniform bound on the fourth-order Taylor remainder (`eq:2.7`):
`|taylorRem4 K.κ x phi s| ≤ (1 / 24) * K.duBound R * Md ^ 4`. -/
lemma abs_taylorRem4_le {d : ℕ} (K : GreenUrysohnKernel d)
    {x phi : ℝ → ℝ} {R Md : ℝ} (hMd : 0 ≤ Md)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ R) (hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ R)
    (hdiff_bdd : ∀ t ∈ unitIcc, |x t - phi t| ≤ Md)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |taylorRem4 K.κ x phi s| ≤ (1 / 24 : ℝ) * K.duBound R * Md ^ 4 := by
  rw [taylorRem4_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  have hint_cub : ∫ θ in (0 : ℝ)..1, (1 - θ) ^ 3 = 1 / 4 := by
    have hftc := integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ ↦ -((1 - θ) ^ 4) / 4) (f' := fun θ : ℝ ↦ (1 - θ) ^ 3) (a := 0) (b := 1)
      (fun θ _ ↦ by
        have hsub : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) θ := by
          simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
        have hp2 := hsub.fun_mul hsub
        have hp4 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) ^ 4)
            (((-1) * (1 - θ) + (1 - θ) * (-1)) * ((1 - θ) * (1 - θ)) +
              ((1 - θ) * (1 - θ)) * ((-1) * (1 - θ) + (1 - θ) * (-1))) θ := by
          convert hp2.fun_mul hp2 using 1; ext τ; ring
        convert (hp4.neg.div_const 4) using 1; ring)
      (((continuous_const.sub continuous_id).pow 3).intervalIntegrable 0 1)
    norm_num at hftc; exact hftc
  have hdom : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ‖urysohnDeriv4 K.κ (fun t ↦ phi t + θ * (x t - phi t))
          (fun t ↦ x t - phi t) (fun t ↦ x t - phi t)
          (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) s * (1 - θ) ^ 3‖ ≤
        (K.duBound R * Md ^ 4) * (1 - θ) ^ 3 := fun θ hθ ↦ by
    have hθ' := Ioc_subset_Icc_self hθ
    have h1m : 0 ≤ 1 - θ := by linarith [hθ'.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h1m 3)]
    have hconv : ∀ t ∈ unitIcc, |phi t + θ * (x t - phi t)| ≤ R := fun t ht ↦ by
      rw [show phi t + θ * (x t - phi t) = (1 - θ) * phi t + θ * x t by ring]
      calc |(1 - θ) * phi t + θ * x t| ≤ |(1 - θ) * phi t| + |θ * x t| := abs_add_le _ _
        _ = (1 - θ) * |phi t| + θ * |x t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1m, abs_of_nonneg hθ'.1]
        _ ≤ (1 - θ) * R + θ * R :=
            add_le_add (mul_le_mul_of_nonneg_left (hphi_bdd t ht) h1m)
              (mul_le_mul_of_nonneg_left (hx_bdd t ht) hθ'.1)
        _ = R := by ring
    have hd4 : |urysohnDeriv4 K.κ (fun t ↦ phi t + θ * (x t - phi t))
          (fun t ↦ x t - phi t) (fun t ↦ x t - phi t)
          (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) s| ≤ K.duBound R * Md ^ 4 := by
      rw [urysohnDeriv4_apply]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ iteratedDeriv 4 (fun u ↦ K.κ s t u) (phi t + θ * (x t - phi t)) *
          (x t - phi t) * (x t - phi t) * (x t - phi t) * (x t - phi t))
        (a := 0) (b := 1) (C := K.duBound R * Md ^ 4) fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht
          have ht' := Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
          have hd_du := K.abs_du_le_duBound (i := 4) (by omega) hs ht' (hconv t ht')
          have hd_x := hdiff_bdd t ht'
          calc |iteratedDeriv 4 (fun u ↦ K.κ s t u) (phi t + θ * (x t - phi t))| *
                |x t - phi t| * |x t - phi t| * |x t - phi t| * |x t - phi t|
              ≤ K.duBound R * Md * Md * Md * Md :=
                mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hd_du hd_x (abs_nonneg _)
                  (K.duBound_nonneg R)) hd_x (abs_nonneg _) (mul_nonneg (K.duBound_nonneg R) hMd))
                  hd_x (abs_nonneg _) (mul_nonneg (mul_nonneg (K.duBound_nonneg R) hMd) hMd))
                  hd_x (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg (K.duBound_nonneg R) hMd) hMd) hMd)
            _ = K.duBound R * Md ^ 4 := by ring
      simpa [Real.norm_eq_abs] using hbd
    exact mul_le_mul_of_nonneg_right hd4 (pow_nonneg h1m 3)
  have hint_rhs : IntervalIntegrable
      (fun θ : ℝ ↦ (K.duBound R * Md ^ 4) * (1 - θ) ^ 3) volume 0 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 3)).intervalIntegrable 0 1
  have hint_le : |∫ θ in (0 : ℝ)..1, urysohnDeriv4 K.κ (fun t ↦ phi t + θ * (x t - phi t))
        (fun t ↦ x t - phi t) (fun t ↦ x t - phi t)
        (fun t ↦ x t - phi t) (fun t ↦ x t - phi t) s * (1 - θ) ^ 3| ≤
      (1 / 4 : ℝ) * K.duBound R * Md ^ 4 := by
    calc |∫ θ in (0 : ℝ)..1, _|
        ≤ ∫ θ in (0 : ℝ)..1, (K.duBound R * Md ^ 4) * (1 - θ) ^ 3 :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (.of_forall fun θ hθ ↦ hdom θ hθ) hint_rhs
      _ = (K.duBound R * Md ^ 4) * ∫ θ in (0 : ℝ)..1, (1 - θ) ^ 3 :=
          intervalIntegral.integral_const_mul _ _
      _ = (1 / 4 : ℝ) * K.duBound R * Md ^ 4 := by rw [hint_cub]; ring
  calc (1 / 6 : ℝ) * |∫ θ in (0 : ℝ)..1, _|
      ≤ (1 / 6 : ℝ) * ((1 / 4 : ℝ) * K.duBound R * Md ^ 4) :=
        mul_le_mul_of_nonneg_left hint_le (by norm_num)
    _ = (1 / 24 : ℝ) * K.duBound R * Md ^ 4 := by ring

/-! ### 2. A Priori Superconvergence Rates (`eq1.5` and `eq:1.5`) -/

/-- **A priori superconvergence rate for the iterated Galerkin solution (`eq1.5` and `eq:1.5`)**:
if $f \in C^d([0, 1])$ ($d \ge \max(r, 2)$), $\kappa \in \mathscr{G}_4(d, 0)$,
$\varphi \in L^\infty([0, 1])$ solves $\varphi - \mathcal{K}(\varphi) = f$ with
$1 \notin \sigma(\mathcal{K}'(\varphi))$, and $x_n^S \in L^\infty([0, 1])$ eventually solves
$x_n^S - \mathcal{K}(\pi_n x_n^S) = f$ with $\|x_n^S - \varphi\|_\infty \to 0$, then
$\|x_n^S - \varphi\|_\infty = O(h^{\min(r + 2, 2r)})$ (i.e. $O(h^2)$ for $r = 1$ and
$O(h^{r+2})$ for $r \ge 2$). -/
theorem iteratedGalerkin_supNorm_bound {d r : ℕ} (hr : 1 ≤ r) (hd : max r 2 ≤ d)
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
    ∃ (CS : ℝ) (N₀ : ℕ), 0 ≤ CS ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ t ∈ unitIcc,
      |xS n t - phi t| ≤ CS * (gridStep n) ^ min (r + 2) (2 * r) := by
  obtain ⟨N_sol, hN_sol, hxS_sol⟩ := hsol_xS
  have hphi_cd : ContDiffOn ℝ d phi unitIcc :=
    contDiffOn_of_isUrysohnSolution K hf_cd hphi_meas hphi_bdd hsol_phi
  let φt : ℝ → ℝ := extendUnitIcc d phi
  have hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
  have hne' : NotEigenvalueOne (K.ellStar φt hφt_cd).toFun :=
    notEigenvalueOne_ellStar_extendUnitIcc K hphi_cd hne
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hsol_φt : IsUrysohnSolution K.κ f φt := fun s hs ↦ by
    have h0 := hsol_phi s hs
    rw [urysohnOp_apply] at h0 ⊢
    have hint_eq : ∫ t in (0 : ℝ)..1, K.κ s t (φt t) = ∫ t in (0 : ℝ)..1, K.κ s t (phi t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [hφt_eq t ht]
    rw [hφt_eq s hs, hint_eq]; exact h0
  let L : GreenKernel2D 1 := (K.ellStar φt hφt_cd).ofLe (by omega : 1 ≤ d)
  have hneL : NotEigenvalueOne L.toFun := hne'
  let M : GreenKernel2D 1 := resolventGreenKernel L hneL
  obtain ⟨M0_raw, hM0_raw⟩ :=
    (isCompact_Icc.image_of_continuousOn hφt_cd.continuous.abs.continuousOn).bddAbove
  set M0 : ℝ := max M0_raw 0
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have hφt_bdd : ∀ t ∈ unitIcc, |φt t| ≤ M0 := fun t ht ↦
    (hM0_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hrd : r ≤ d := le_trans (le_max_left r 2) hd
  obtain ⟨Mr_raw, hMr_raw⟩ := (isCompact_Icc.image_of_continuousOn
    (hφt_cd.continuous_iteratedDeriv r (by exact_mod_cast hrd)).abs.continuousOn).bddAbove
  set Mr : ℝ := max Mr_raw 0
  have hMr_nn : 0 ≤ Mr := le_max_right _ _
  have hMr_bdd : ∀ t ∈ unitIcc, |iteratedDerivWithin r φt unitIcc t| ≤ Mr := fun t ht ↦ by
    change |iteratedDerivWithin r φt (Set.Icc 0 1) t| ≤ Mr
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hφt_cd.contDiffAt.of_le (by exact_mod_cast hrd)) ht]
    exact (hMr_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  set Cφ : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr
  have hCφ_nn : 0 ≤ Cφ := by positivity
  have hproj_φt : ∀ (n : ℕ) (hn : 0 < n) {t : ℝ}, t ∈ unitIcc →
      |φt t - piecewiseLegendreProj r n φt t| ≤ Cφ * (gridStep n) ^ r := fun n hn _ ht ↦
    abs_sub_piecewiseLegendreProj_le_of_contDiffOn (le_refl r) hn
      (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd ht
  set R : ℝ := M0 + 1
  have hR_nn : 0 ≤ R := by linarith
  set RG : ℝ := (r : ℝ) ^ 2 * R + Cφ
  have hRG_nn : 0 ≤ RG := add_nonneg (mul_nonneg (sq_nonneg _) hR_nn) hCφ_nn
  set CN : ℝ := (1 / 2 : ℝ) * K.duBound RG
  have hCN_nn : 0 ≤ CN := mul_nonneg (by norm_num) (K.duBound_nonneg RG)
  let Mmax : GreenKernel2D (max r 2) := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe hd
  have hMmax_eq : ∀ s t, Mmax.toFun s t = M.toFun s t := fun s t ↦ by
    dsimp only [Mmax, M]
    rw [GreenKernel2D.ofLe_toFun, resolventGreenKernel_toFun, resolventGreenKernel_toFun]
    rfl
  obtain ⟨C214, hC214_nn, hC214⟩ := abs_sub_proj_integral_greenKernel_mul_sub_proj_le hr
    ((K.ellStar φt hφt_cd).ofLe hd) (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd
  set CMφ : ℝ := (((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr) *
    ((((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mmax.derivTBound r) + Mmax.derivTBound 1)
  have hCMφ_nn : 0 ≤ CMφ := mul_nonneg hCφ_nn (add_nonneg
    (mul_nonneg (by positivity) (Mmax.derivTBound_nonneg r)) (Mmax.derivTBound_nonneg 1))
  set C_res_N : ℝ := (1 + M.supBound) + M.supBound * (1 + (r : ℝ) ^ 2)
  have hC_res_N_nn : 0 ≤ C_res_N := add_nonneg
    (add_nonneg zero_le_one M.supBound_nonneg)
    (mul_nonneg M.supBound_nonneg (add_nonneg zero_le_one (sq_nonneg _)))
  set A_quad : ℝ := C_res_N * CN * (2 * (r : ℝ) ^ 4)
  set A_lin : ℝ := M.supBound * ((1 + (r : ℝ) ^ 2) * (L.derivSBound * (r : ℝ) ^ 2))
  set A_rhs : ℝ := C_res_N * CN * (2 * Cφ ^ 2) + M.supBound * C214 + CMφ
  have hA_quad_nn : 0 ≤ A_quad := mul_nonneg (mul_nonneg hC_res_N_nn hCN_nn) (by positivity)
  have hA_lin_nn : 0 ≤ A_lin := mul_nonneg M.supBound_nonneg
    (mul_nonneg (by positivity) (mul_nonneg L.derivSBound_nonneg (sq_nonneg _)))
  have hA_rhs_nn : 0 ≤ A_rhs := add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hC_res_N_nn hCN_nn) (by positivity))
      (mul_nonneg M.supBound_nonneg hC214_nn)) hCMφ_nn
  have h_tend : Tendsto (fun n ↦ A_quad * supNormIcc (fun t ↦ xS n t - phi t) +
      A_lin * gridStep n) atTop (nhds 0) := by
    have hstep_tend : Tendsto gridStep atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa using (hxS_conv.const_mul A_quad).add (hstep_tend.const_mul A_lin)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hxS_conv 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp h_tend (1 / 2) (by norm_num)
  refine ⟨2 * A_rhs, max (max N₁ N₂) N_sol, mul_nonneg (by norm_num) hA_rhs_nn, by omega,
    fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hN_sol_n : N_sol ≤ n := le_trans (le_max_right _ _) hn
  have hN₁n : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hN₂n : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  set en : ℝ := supNormIcc (fun t ↦ xS n t - phi t)
  have hen_nn : 0 ≤ en := supNormIcc_nonneg _
  have hen_le1 : en ≤ 1 := by
    have := hN₁ n hN₁n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hen_nn] at this
    exact this.le
  have hsmall : A_quad * en + A_lin * gridStep n ≤ 1 / 2 := by
    have := hN₂ n hN₂n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (mul_nonneg hA_quad_nn hen_nn)
      (mul_nonneg hA_lin_nn (gridStep_nonneg n)))] at this
    exact this.le
  have hφt_cont : Continuous φt := hφt_cd.continuous
  have hφt_meas : Measurable φt := hφt_cont.measurable
  have hxS_sub_φt_bdd : ∀ t ∈ unitIcc, |xS n t - φt t| ≤ en := fun t ht ↦ by
    rw [hφt_eq t ht]
    obtain ⟨Bn, hBn⟩ := hxS_bdd_all n
    have hbdd : BddAbove ((fun s ↦ |xS n s - phi s|) '' unitIcc) := by
      refine ⟨max Bn 0 + M0, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      calc |xS n s - phi s| ≤ |xS n s| + |phi s| := abs_sub _ _
        _ ≤ max Bn 0 + M0 := add_le_add ((hBn s hs).trans (le_max_left _ _))
            (by rw [← hφt_eq s hs]; exact hφt_bdd s hs)
    exact abs_le_supNormIcc hbdd ht
  have hxS_bdd : ∀ t ∈ unitIcc, |xS n t| ≤ R := fun t ht ↦ by
    calc |xS n t| = |(xS n t - φt t) + φt t| := by ring_nf
      _ ≤ |xS n t - φt t| + |φt t| := abs_add_le _ _
      _ ≤ en + M0 := add_le_add (hxS_sub_φt_bdd t ht) (hφt_bdd t ht)
      _ ≤ R := by dsimp only [R]; linarith
  have hφt_bdd_R : ∀ t ∈ unitIcc, |φt t| ≤ R := fun t ht ↦
    (hφt_bdd t ht).trans (by dsimp only [R]; linarith)
  let xG : ℝ → ℝ := piecewiseLegendreProj r n (xS n)
  let u_n : ℝ → ℝ := piecewiseLegendreProj r n (fun t ↦ xS n t - φt t)
  let w_n : ℝ → ℝ := fun t ↦ φt t - piecewiseLegendreProj r n φt t
  have hxG_meas : Measurable xG := measurable_piecewiseLegendreProj r n (xS n)
  have hu_meas : Measurable u_n :=
    measurable_piecewiseLegendreProj r n (fun t ↦ xS n t - φt t)
  have hw_meas : Measurable w_n := hφt_meas.sub (measurable_piecewiseLegendreProj r n φt)
  have hu_bdd : ∀ t ∈ unitIcc, |u_n t| ≤ (r : ℝ) ^ 2 * en := fun t ht ↦
    abs_piecewiseLegendreProj_le r n hxS_sub_φt_bdd ht
  have hxG_sub_eq : ∀ t : ℝ, xG t - φt t = u_n t - w_n t := fun t ↦
    galerkin_sub_eq
      (intervalIntegrable_of_measurable_bounded (hxS_meas n) fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu; exact hxS_bdd u hu)
      (hφt_cont.intervalIntegrable 0 1) t
  set dg : ℝ := (r : ℝ) ^ 2 * en + Cφ * (gridStep n) ^ r
  have hdg_nn : 0 ≤ dg := add_nonneg (mul_nonneg (sq_nonneg _) hen_nn)
    (mul_nonneg hCφ_nn (pow_nonneg (gridStep_nonneg n) r))
  have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
    exact_mod_cast Nat.one_le_pow 2 r hr
  have hdg_le_RG : dg ≤ (r : ℝ) ^ 2 + Cφ := by
    have hp1 : (gridStep n) ^ r ≤ 1 := pow_le_one₀ (gridStep_nonneg n) (gridStep_le_one hn_pos)
    dsimp only [dg]
    nlinarith [sq_nonneg (r : ℝ)]
  have hxG_sub_bdd : ∀ t ∈ unitIcc, |xG t - φt t| ≤ dg := fun t ht ↦ by
    rw [hxG_sub_eq t]
    calc |u_n t - w_n t| ≤ |u_n t| + |w_n t| := abs_sub _ _
      _ ≤ (r : ℝ) ^ 2 * en + Cφ * (gridStep n) ^ r :=
          add_le_add (hu_bdd t ht) (hproj_φt n hn_pos ht)
  have hxG_bdd_RG : ∀ t ∈ unitIcc, |xG t| ≤ RG := fun t ht ↦ by
    calc |xG t| = |(xG t - φt t) + φt t| := by ring_nf
      _ ≤ |xG t - φt t| + |φt t| := abs_add_le _ _
      _ ≤ dg + M0 := add_le_add (hxG_sub_bdd t ht) (hφt_bdd t ht)
      _ ≤ RG := by
          dsimp only [RG, R]
          nlinarith [hM0_nn, hr1]
  have hφt_bdd_RG : ∀ t ∈ unitIcc, |φt t| ≤ RG := fun t ht ↦ by
    calc |φt t| ≤ M0 := hφt_bdd t ht
      _ ≤ RG := by
          dsimp only [RG, R]
          nlinarith [hM0_nn, hr1]
  have hdg_sq : dg ^ 2 ≤ 2 * (r : ℝ) ^ 4 * en ^ 2 + 2 * Cφ ^ 2 * (gridStep n) ^ (2 * r) := by
    have hsq : 0 ≤ ((r : ℝ) ^ 2 * en - Cφ * (gridStep n) ^ r) ^ 2 := sq_nonneg _
    have hpow : ((gridStep n) ^ r) ^ 2 = (gridStep n) ^ (2 * r) := by rw [← pow_mul, mul_comm]
    dsimp only [dg]
    nlinarith [show ((r : ℝ) ^ 2 * en) ^ 2 = (r : ℝ) ^ 4 * en ^ 2 by ring,
      show (Cφ * (gridStep n) ^ r) ^ 2 = Cφ ^ 2 * ((gridStep n) ^ r) ^ 2 by ring]
  let N : ℝ → ℝ := fun t ↦
    urysohnOp K.κ xG t - urysohnOp K.κ φt t - urysohnDeriv1 K.κ φt (fun u ↦ xG u - φt u) t
  let Dx : ℝ → ℝ := fun t ↦ urysohnDeriv1 K.κ φt (fun u ↦ xG u - φt u) t
  have hN_bdd : ∀ t ∈ unitIcc, |N t| ≤ CN * dg ^ 2 := fun t ht ↦ by
    have htay := urysohnOp_taylor_second K hxG_meas hφt_meas hxG_bdd_RG hφt_bdd_RG ht
    have hN_eq : N t = taylorRem2 K.κ xG φt t := htay
    rw [hN_eq]
    exact abs_taylorRem2_le K hdg_nn hxG_bdd_RG hφt_bdd_RG hxG_sub_bdd ht
  have hdN_bdd : ∀ t ∈ unitIcc, |N t - piecewiseLegendreProj r n N t| ≤
      (1 + (r : ℝ) ^ 2) * (CN * dg ^ 2) := fun t ht ↦ by
    calc |N t - piecewiseLegendreProj r n N t| ≤ |N t| + |piecewiseLegendreProj r n N t| :=
          abs_sub _ _
      _ ≤ CN * dg ^ 2 + (r : ℝ) ^ 2 * (CN * dg ^ 2) :=
          add_le_add (hN_bdd t ht) (abs_piecewiseLegendreProj_le r n hN_bdd ht)
      _ = (1 + (r : ℝ) ^ 2) * (CN * dg ^ 2) := by ring
  have hDx_proj_bdd : ∀ t ∈ unitIcc, |Dx t - piecewiseLegendreProj r n Dx t| ≤
      (1 + (r : ℝ) ^ 2) * (L.derivSBound * ((r : ℝ) ^ 2 * en)) * gridStep n +
        C214 * (gridStep n) ^ (r + 2) := fun t ht ↦ by
    let D_u : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..1, L.toFun x τ * u_n τ
    let D_w : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..1, L.toFun x τ * w_n τ
    have hDx_eq : ∀ x ∈ unitIcc, Dx x = D_u x - D_w x := fun x hx ↦ by
      dsimp only [Dx, D_u, D_w]
      rw [urysohnDeriv1_apply]
      have hL_toFun : ∀ τ, L.toFun x τ = iteratedDeriv 1 (fun u ↦ K.κ x τ u) (φt τ) := fun _ ↦ rfl
      simp_rw [hL_toFun]
      have hi1 : IntervalIntegrable
          (fun τ ↦ iteratedDeriv 1 (fun u ↦ K.κ x τ u) (φt τ) * u_n τ) volume 0 1 :=
        intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          (L.continuousOn_slice_right hx) hu_meas hu_bdd
      have hi2 : IntervalIntegrable
          (fun τ ↦ iteratedDeriv 1 (fun u ↦ K.κ x τ u) (φt τ) * w_n τ) volume 0 1 :=
        intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          (L.continuousOn_slice_right hx) hw_meas fun τ hτ ↦ hproj_φt n hn_pos hτ
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [hxG_sub_eq τ]; ring
    have hD_u_int : IntervalIntegrable D_u volume 0 1 :=
      (L.continuousOn_integral_mul hu_meas hu_bdd).intervalIntegrable_of_Icc zero_le_one
    have hD_w_int : IntervalIntegrable D_w volume 0 1 :=
      (L.continuousOn_integral_mul hw_meas
        fun τ hτ ↦ hproj_φt n hn_pos hτ).intervalIntegrable_of_Icc zero_le_one
    have hproj_Dx : piecewiseLegendreProj r n Dx t =
        piecewiseLegendreProj r n D_u t - piecewiseLegendreProj r n D_w t := by
      rw [piecewiseLegendreProj_congr r n hDx_eq t,
        piecewiseLegendreProj_sub r n hD_u_int hD_w_int t]
    rw [hDx_eq t ht, hproj_Dx,
      show (D_u t - D_w t) - (piecewiseLegendreProj r n D_u t - piecewiseLegendreProj r n D_w t) =
        (D_u t - piecewiseLegendreProj r n D_u t) -
          (D_w t - piecewiseLegendreProj r n D_w t) by ring]
    have h1 := abs_sub_piecewiseLegendreProj_le_of_deriv_bound hr hn_pos
      (mul_nonneg L.derivSBound_nonneg (mul_nonneg (sq_nonneg _) hen_nn))
      (L.continuousOn_integral_mul hu_meas hu_bdd)
      (fun s hs ↦ (L.hasDerivAt_integral_mul (le_refl 1) hu_meas hu_bdd hs).differentiableAt)
      (fun s hs ↦ L.abs_deriv_integral_mul_le (le_refl 1) hu_meas hu_bdd hs) ht
    have h2 : |D_w t - piecewiseLegendreProj r n D_w t| ≤ C214 * (gridStep n) ^ (r + 2) := by
      have hLmax : ∀ x τ, ((K.ellStar φt hφt_cd).ofLe hd).toFun x τ = L.toFun x τ :=
        fun _ _ ↦ rfl
      simpa only [D_w, w_n, hLmax] using hC214 n hn_pos t ht
    calc |(D_u t - piecewiseLegendreProj r n D_u t) - (D_w t - piecewiseLegendreProj r n D_w t)|
        ≤ |D_u t - piecewiseLegendreProj r n D_u t| +
            |D_w t - piecewiseLegendreProj r n D_w t| := abs_sub _ _
      _ ≤ (1 + (r : ℝ) ^ 2) * (L.derivSBound * ((r : ℝ) ^ 2 * en)) * gridStep n +
            C214 * (gridStep n) ^ (r + 2) := add_le_add h1 h2
  have hMφ_bdd : ∀ s ∈ unitIcc, |mOp M.toFun w_n s| ≤ CMφ * (gridStep n) ^ min (r + 2) (2 * r) :=
    fun s hs ↦ by
      rw [mOp_def]
      have hcongr : ∫ t in (0 : ℝ)..1, M.toFun s t * w_n t =
          ∫ t in (0 : ℝ)..1, (Mmax.ofLe (le_max_left r 2)).toFun s t *
            (φt t - piecewiseLegendreProj r n φt t) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          have hM_eq : (Mmax.ofLe (le_max_left r 2)).toFun s t = M.toFun s t := hMmax_eq s t
          rw [hM_eq]
      rw [hcongr]
      have hb := abs_integral_greenKernel_mul_sub_proj_le hr hn_pos (Mmax.ofLe (le_max_left r 2))
        (hφt_cd.contDiffOn.of_le (by exact_mod_cast hrd)) hMr_bdd hs
      have hp1 : (gridStep n) ^ (2 * r) ≤ (gridStep n) ^ min (r + 2) (2 * r) :=
        pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (Nat.min_le_right _ _)
      have hp2 : (gridStep n) ^ (r + 2) ≤ (gridStep n) ^ min (r + 2) (2 * r) :=
        pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (Nat.min_le_left _ _)
      have hK1_nn : 0 ≤ ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mmax.derivTBound r :=
        mul_nonneg (by positivity) (Mmax.derivTBound_nonneg r)
      have hK2_nn : 0 ≤ Mmax.derivTBound 1 := Mmax.derivTBound_nonneg 1
      refine hb.trans ?_
      calc (((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr) *
              ((((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mmax.derivTBound r) *
                (gridStep n) ^ (2 * r) + Mmax.derivTBound 1 * (gridStep n) ^ (r + 2))
          ≤ (((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr) *
              ((((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mmax.derivTBound r) *
                (gridStep n) ^ min (r + 2) (2 * r) +
                Mmax.derivTBound 1 * (gridStep n) ^ min (r + 2) (2 * r)) := by
            gcongr
        _ = CMφ * (gridStep n) ^ min (r + 2) (2 * r) := by dsimp only [CMφ]; ring
  have hpt_bound : ∀ s ∈ unitIcc,
      |xS n s - phi s| ≤ (A_quad * en + A_lin * gridStep n) * en +
        A_rhs * (gridStep n) ^ min (r + 2) (2 * r) := fun s hs ↦ by
    rw [← hφt_eq s hs]
    have hid := iteratedGalerkin_error_identity hr (by omega : 1 ≤ d) hn_pos K hφt_cd hne'
      (hxS_meas n) hxS_bdd hφt_bdd_R hsol_φt (hxS_sol n hN_sol_n) hs
    dsimp only at hid
    rw [hid]
    have h1 := abs_resolventOp_le M hN_bdd hs
    have h2 := abs_mOp_le M hdN_bdd hs
    have h3 := abs_mOp_le M hDx_proj_bdd hs
    have h4 := hMφ_bdd s hs
    have h12 : |resolventOp M.toFun N s| +
        |mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s| ≤
        C_res_N * CN * (2 * (r : ℝ) ^ 4 * en ^ 2 + 2 * Cφ ^ 2 * (gridStep n) ^ (2 * r)) := by
      calc |resolventOp M.toFun N s| +
              |mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s|
          ≤ (1 + M.supBound) * (CN * dg ^ 2) +
              M.supBound * ((1 + (r : ℝ) ^ 2) * (CN * dg ^ 2)) := add_le_add h1 h2
        _ = C_res_N * CN * dg ^ 2 := by dsimp only [C_res_N]; ring
        _ ≤ C_res_N * CN * (2 * (r : ℝ) ^ 4 * en ^ 2 + 2 * Cφ ^ 2 * (gridStep n) ^ (2 * r)) :=
              mul_le_mul_of_nonneg_left hdg_sq (mul_nonneg hC_res_N_nn hCN_nn)
    have hp2r : (gridStep n) ^ (2 * r) ≤ (gridStep n) ^ min (r + 2) (2 * r) :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (Nat.min_le_right _ _)
    have hpr2 : (gridStep n) ^ (r + 2) ≤ (gridStep n) ^ min (r + 2) (2 * r) :=
      pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn_pos) (Nat.min_le_left _ _)
    have htri1 := abs_sub
      (resolventOp M.toFun N s - mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s -
        mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s)
      (mOp M.toFun (fun t ↦ φt t - piecewiseLegendreProj r n φt t) s)
    have htri2 := abs_sub
      (resolventOp M.toFun N s - mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s)
      (mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s)
    have htri3 := abs_sub (resolventOp M.toFun N s)
      (mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s)
    have h_alg :
        C_res_N * CN * (2 * (r : ℝ) ^ 4 * en ^ 2 + 2 * Cφ ^ 2 * (gridStep n) ^ (2 * r)) +
        M.supBound * ((1 + (r : ℝ) ^ 2) * (L.derivSBound * ((r : ℝ) ^ 2 * en)) * gridStep n +
          C214 * (gridStep n) ^ (r + 2)) +
        CMφ * (gridStep n) ^ min (r + 2) (2 * r) ≤
        (A_quad * en + A_lin * gridStep n) * en +
          A_rhs * (gridStep n) ^ min (r + 2) (2 * r) := by
      have hterm1 : C_res_N * CN * (2 * Cφ ^ 2 * (gridStep n) ^ (2 * r)) ≤
          C_res_N * CN * (2 * Cφ ^ 2 * (gridStep n) ^ min (r + 2) (2 * r)) := by
        have hnn : 0 ≤ C_res_N * CN * (2 * Cφ ^ 2) :=
          mul_nonneg (mul_nonneg hC_res_N_nn hCN_nn) (by positivity)
        calc C_res_N * CN * (2 * Cφ ^ 2 * (gridStep n) ^ (2 * r))
            = (C_res_N * CN * (2 * Cφ ^ 2)) * (gridStep n) ^ (2 * r) := by ring
          _ ≤ (C_res_N * CN * (2 * Cφ ^ 2)) * (gridStep n) ^ min (r + 2) (2 * r) :=
                mul_le_mul_of_nonneg_left hp2r hnn
          _ = C_res_N * CN * (2 * Cφ ^ 2 * (gridStep n) ^ min (r + 2) (2 * r)) := by ring
      have hterm2 : M.supBound * (C214 * (gridStep n) ^ (r + 2)) ≤
          M.supBound * (C214 * (gridStep n) ^ min (r + 2) (2 * r)) := by
        have hnn : 0 ≤ M.supBound * C214 := mul_nonneg M.supBound_nonneg hC214_nn
        calc M.supBound * (C214 * (gridStep n) ^ (r + 2))
            = (M.supBound * C214) * (gridStep n) ^ (r + 2) := by ring
          _ ≤ (M.supBound * C214) * (gridStep n) ^ min (r + 2) (2 * r) :=
                mul_le_mul_of_nonneg_left hpr2 hnn
          _ = M.supBound * (C214 * (gridStep n) ^ min (r + 2) (2 * r)) := by ring
      dsimp only [A_quad, A_lin, A_rhs]
      linarith [show C_res_N * CN * (2 * (r : ℝ) ^ 4 * en ^ 2) =
        C_res_N * CN * (2 * (r : ℝ) ^ 4) * en * en by ring,
        show M.supBound * ((1 + (r : ℝ) ^ 2) * (L.derivSBound * ((r : ℝ) ^ 2 * en)) * gridStep n) =
        M.supBound * ((1 + (r : ℝ) ^ 2) * (L.derivSBound * (r : ℝ) ^ 2)) * gridStep n * en by ring]
    linarith
  have hen_le_rhs : en ≤ (A_quad * en + A_lin * gridStep n) * en +
      A_rhs * (gridStep n) ^ min (r + 2) (2 * r) :=
    supNormIcc_le (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hA_quad_nn hen_nn)
      (mul_nonneg hA_lin_nn (gridStep_nonneg n))) hen_nn)
      (mul_nonneg hA_rhs_nn (pow_nonneg (gridStep_nonneg n) _))) hpt_bound
  have hen_final : en ≤ 2 * A_rhs * (gridStep n) ^ min (r + 2) (2 * r) := by
    have hhalf : (A_quad * en + A_lin * gridStep n) * en ≤ (1 / 2) * en :=
      mul_le_mul_of_nonneg_right hsmall hen_nn
    linarith
  intro t ht
  have hb := hxS_sub_φt_bdd t ht
  rw [hφt_eq t ht] at hb
  exact hb.trans hen_final

/-- **A priori convergence rate for the Galerkin solution (`eq1.5` and `eq:1.5`)**:
from `iteratedGalerkin_supNorm_bound` and `galerkin_sub_eq`,
$\|x_n^G - \varphi\|_\infty \le C_G h^r$ for all $n \ge N_0$. -/
theorem galerkin_supNorm_bound {d r : ℕ} (hr : 1 ≤ r) (hd : max r 2 ≤ d)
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
    ∃ (CG : ℝ) (N₀ : ℕ), 0 ≤ CG ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ t ∈ unitIcc,
      |piecewiseLegendreProj r n (xS n) t - phi t| ≤ CG * (gridStep n) ^ r := by
  have hphi_cd : ContDiffOn ℝ d phi unitIcc :=
    contDiffOn_of_isUrysohnSolution K hf_cd hphi_meas hphi_bdd hsol_phi
  obtain ⟨CS, N₀, hCS_nn, hN₀, hCS⟩ := iteratedGalerkin_supNorm_bound hr hd K hf_cd
    hphi_meas hphi_bdd hne hsol_phi hxS_meas hxS_bdd_all hsol_xS hxS_conv
  let φt : ℝ → ℝ := extendUnitIcc d phi
  have hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
  have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on d phi ht
  have hrd : r ≤ d := le_trans (le_max_left r 2) hd
  obtain ⟨Mr_raw, hMr_raw⟩ := (isCompact_Icc.image_of_continuousOn
    (hφt_cd.continuous_iteratedDeriv r (by exact_mod_cast hrd)).abs.continuousOn).bddAbove
  set Mr : ℝ := max Mr_raw 0
  have hMr_nn : 0 ≤ Mr := le_max_right _ _
  have hMr_bdd : ∀ t ∈ unitIcc, |iteratedDerivWithin r φt unitIcc t| ≤ Mr := fun t ht ↦ by
    change |iteratedDerivWithin r φt (Set.Icc 0 1) t| ≤ Mr
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hφt_cd.contDiffAt.of_le (by exact_mod_cast hrd)) ht]
    exact (hMr_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  set Cφ : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mr
  have hCφ_nn : 0 ≤ Cφ := by positivity
  refine ⟨(r : ℝ) ^ 2 * CS + Cφ, N₀, by positivity, hN₀, fun n hn t ht ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
  obtain ⟨Bn, hBn⟩ := hxS_bdd_all n
  have hxS_int : IntervalIntegrable (xS n) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded (hxS_meas n) fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu; exact hBn u hu
  have hphi_int : IntervalIntegrable phi volume 0 1 :=
    (hphi_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one)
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
    _ = ((r : ℝ) ^ 2 * CS + Cφ) * (gridStep n) ^ r := by ring

end Papers.arxiv_2012_08879
