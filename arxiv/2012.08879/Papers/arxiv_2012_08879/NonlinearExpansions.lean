module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.Expansions

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quadratic and Cubic Asymptotic Expansions for Green's Kernels

Proves from first principles under standard Lean axioms the quadratic and cubic asymptotic
expansions (eqs. `asy_exp2`, `asy_exp3`, and `eq:2.13` of Section 2.3) of G. Rakshit,
A. S. Rane, and K. Patil, *"Richardson extrapolation for the iterated Galerkin solution of Urysohn
integral equations with Green's kernels"* (`arXiv:2012.08879v1`):

* **Quadratic expansion (eq. `asy_exp2`)**: for $r \ge 1$, a Green's kernel $W_2$ of order $2$, and
  $\phi \in C^{r + 2}(\mathbb{R})$,
  $$\int_0^1 W_2(s, t)\,\bigl(\pi_n \phi(t) - \phi(t)\bigr)^2\,dt =
    \mathcal{V}_1(\phi)(s)\,h^{2r} + O(h^{2r + 2})$$
  uniformly over $s \in [0, 1]$, where the $O(h^{2r + 1})$ term vanishes identically by reflection
  parity ($\chi_r(1 - \tau) = (-1)^r \chi_r(\tau)$, $\psi_r(1 - \tau) = (-1)^{r+1}\psi_r(\tau)$,
  and $B_1(1 - \tau) = -B_1(\tau)$).
* **Cubic expansion (eq. `asy_exp3` & `eq:2.13`)**: for $r \ge 1$, a Green's kernel $W_3$ of order
  $1$, and $\phi \in C^{r + 1}(\mathbb{R})$,
  $$\int_0^1 W_3(s, t)\,\bigl(\pi_n \phi(t) - \phi(t)\bigr)^3\,dt =
    \mathcal{V}_2(\phi)(s)\,h^{3r} + O(h^{3r + 1})$$
  uniformly over $s \in [0, 1]$; in particular, for $r = 1$, $\mathcal{V}_2(\phi) = 0$, yielding
  the $O(h^4)$ estimate `eq:2.13`.

## Main declarations

* `Papers.«arxiv-2012.08879».GreenKernel2D.ofLe`: downgrading smoothness order of a Green's kernel.
* `Papers.«arxiv-2012.08879».chiFunNext`, `Papers.«arxiv-2012.08879».chiFunNext_one_sub`,
  `Papers.«arxiv-2012.08879».integral_chiFun_sq_mul_bernoulliFun_one`,
  `Papers.«arxiv-2012.08879».integral_chiFun_mul_chiFunNext`: parity identities driving
  $O(h^{2r+2})$
  cancellation.
* `Papers.«arxiv-2012.08879».asymptotic_M2_sq`: proof of eq. `asy_exp2` uniformly in $s \in [0, 1]$.
* `Papers.«arxiv-2012.08879».asymptotic_M3_cube`, `Papers.«arxiv-2012.08879».asymptotic_M3_cube_r1`:
  proofs of eq.
  `asy_exp3` and eq. `eq:2.13` uniformly in $s \in [0, 1]$.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 2.3 (`asy_exp2`, `asy_exp3`, `eq:2.13`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Kernel Order Coercion and Parity Identities -/

/-- Downgrade the smoothness order of a Green's kernel from `d₂` to `d₁ ≤ d₂`. -/
def GreenKernel2D.ofLe {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (K : GreenKernel2D d₂) : GreenKernel2D d₁ where
  toFun := K.toFun
  lower := K.lower
  upper := K.upper
  continuousOn_sq := K.continuousOn_sq
  contDiff_lower := K.contDiff_lower.of_le (Nat.cast_le.mpr h)
  contDiff_upper := K.contDiff_upper.of_le (Nat.cast_le.mpr h)
  eq_lower := K.eq_lower
  eq_upper := K.eq_upper

@[simp]
lemma GreenKernel2D.ofLe_toFun {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (K : GreenKernel2D d₂) :
    (K.ofLe h).toFun = K.toFun := rfl

/-- Sub-leading Legendre–Taylor kernel weight
$\psi_r(\tau) = \int_0^1 \Lambda_r(\sigma, \tau) \frac{(\sigma - \tau)^{r + 1}}{(r + 1)!}\,d\sigma$.
-/
def chiFunNext (r : ℕ) (τ : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ (r + 1) / (((r + 1)! : ℕ) : ℝ))

lemma chiFunNext_def (r : ℕ) (τ : ℝ) :
    chiFunNext r τ =
      ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * ((σ - τ) ^ (r + 1) / ((r + 1)! : ℝ)) := rfl

/-- Continuity of `chiFunNext r` on `ℝ`. -/
lemma continuous_chiFunNext (r : ℕ) : Continuous (chiFunNext r) := by
  have hfun : chiFunNext r = fun τ ↦ ∑ q ∈ Finset.range r,
      Polynomial.shiftedLegendreOrthonormal q τ *
        ∑ k ∈ Finset.range (r + 2),
          (((r + 1).choose k : ℝ) * (-τ) ^ (r + 1 - k) / ((r + 1)! : ℝ)) *
            (∫ σ in (0 : ℝ)..1, Polynomial.shiftedLegendreOrthonormal q σ * σ ^ k) := by
    ext τ
    rw [chiFunNext_def]
    have hexp : (fun σ ↦ legendreKernel r σ τ * ((σ - τ) ^ (r + 1) / ((r + 1)! : ℝ))) =
        fun σ ↦ ∑ q ∈ Finset.range r,
          Polynomial.shiftedLegendreOrthonormal q τ *
            (Polynomial.shiftedLegendreOrthonormal q σ *
              ((σ - τ) ^ (r + 1) / ((r + 1)! : ℝ))) := by
      ext σ; rw [legendreKernel_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint1 : ∀ q ∈ Finset.range r, IntervalIntegrable
        (fun σ ↦ Polynomial.shiftedLegendreOrthonormal q τ *
          (Polynomial.shiftedLegendreOrthonormal q σ *
            ((σ - τ) ^ (r + 1) / ((r + 1)! : ℝ)))) volume 0 1 := fun q _ ↦
      (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal q).mul
        (((continuous_id.sub continuous_const).pow (r + 1)).div_const _))).intervalIntegrable 0 1
    rw [hexp, intervalIntegral.integral_finsetSum hint1]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hbin : ∀ σ : ℝ,
        Polynomial.shiftedLegendreOrthonormal q σ * ((σ - τ) ^ (r + 1) / ((r + 1)! : ℝ)) =
        ∑ k ∈ Finset.range (r + 2),
          (((r + 1).choose k : ℝ) * (-τ) ^ (r + 1 - k) / ((r + 1)! : ℝ)) *
            (Polynomial.shiftedLegendreOrthonormal q σ * σ ^ k) := fun σ ↦ by
      rw [sub_eq_add_neg, add_pow, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hbin]
    have hint2 : ∀ k ∈ Finset.range (r + 2), IntervalIntegrable
        (fun σ ↦ (((r + 1).choose k : ℝ) * (-τ) ^ (r + 1 - k) / ((r + 1)! : ℝ)) *
          (Polynomial.shiftedLegendreOrthonormal q σ * σ ^ k)) volume 0 1 := fun k _ ↦
      (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal q).mul
        (continuous_pow k))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hint2]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hfun]
  exact continuous_finsetSum _ fun q _ ↦
    (Polynomial.continuous_shiftedLegendreOrthonormal q).mul <|
      continuous_finsetSum _ fun k _ ↦
        (((continuous_const.mul (continuous_neg.pow (r + 1 - k))).div_const _).mul continuous_const)

/-- Reflection parity of `chiFunNext r`: `ψ_r(1 - τ) = (-1)^{r + 1} ψ_r(τ)`. -/
lemma chiFunNext_one_sub (r : ℕ) (τ : ℝ) :
    chiFunNext r (1 - τ) = (-1 : ℝ) ^ (r + 1) * chiFunNext r τ := by
  rw [chiFunNext_def, chiFunNext_def, ← intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun σ ↦ legendreKernel r σ (1 - τ) * ((σ - (1 - τ)) ^ (r + 1) / ((r + 1)! : ℝ))) (1 : ℝ)
    (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  rw [legendreKernel_one_sub, show 1 - σ - (1 - τ) = -(σ - τ) by ring, neg_pow]
  ring

/-- Parity cancellation: $\int_0^1 \chi_r(\tau)^2 B_1(\tau)\,d\tau = 0$. -/
lemma integral_chiFun_sq_mul_bernoulliFun_one (r : ℕ) :
    ∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 2 * bernoulliFun 1 τ = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ ↦ (chiFun r τ) ^ 2 * bernoulliFun 1 τ) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  have hneg : ∫ τ in (0 : ℝ)..1, (chiFun r (1 - τ)) ^ 2 * bernoulliFun 1 (1 - τ) =
      -(∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 2 * bernoulliFun 1 τ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [chiFun_one_sub, mul_pow, bernoulliFun_one, bernoulliFun_one]
    have hsq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsq, one_mul]; ring
  linarith

/-- Parity cancellation: $\int_0^1 \chi_r(\tau) \psi_r(\tau)\,d\tau = 0$. -/
lemma integral_chiFun_mul_chiFunNext (r : ℕ) :
    ∫ τ in (0 : ℝ)..1, chiFun r τ * chiFunNext r τ = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ ↦ chiFun r τ * chiFunNext r τ) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  have hneg : ∫ τ in (0 : ℝ)..1, chiFun r (1 - τ) * chiFunNext r (1 - τ) =
      -(∫ τ in (0 : ℝ)..1, chiFun r τ * chiFunNext r τ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [chiFun_one_sub, chiFunNext_one_sub]
    have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 1) = -1 := by
      rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_succ, pow_mul]
      norm_num
    calc (-1 : ℝ) ^ r * chiFun r τ * ((-1 : ℝ) ^ (r + 1) * chiFunNext r τ)
        = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 1)) * (chiFun r τ * chiFunNext r τ) := by ring
      _ = -(chiFun r τ * chiFunNext r τ) := by rw [hsign]; ring
  linarith

/-! ### 2. Shifted Riemann Sum Error Bounds for Lipschitz and Green-Piecewise-$C^2$ Functions -/

/-- First-order shifted Riemann sum error bound for an `L`-Lipschitz function on `[0, 1]`. -/
lemma abs_riemannSum_sub_integral_le_of_lipschitz {u : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hu_cont : ContinuousOn u unitIcc)
    (hu_lip : ∀ x ∈ unitIcc, ∀ y ∈ unitIcc, |u x - u y| ≤ L * |x - y|)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : τ ∈ unitIcc) :
    |gridStep n * (∑ j ∈ Finset.range n, u (cellMap n j τ)) - ∫ t in (0 : ℝ)..1, u t| ≤
      L * gridStep n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [integral_unit_eq_sum_cells hn (hu_cont.intervalIntegrable_of_Icc zero_le_one),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.range n, |gridStep n * u (cellMap n j τ) -
          ∫ t in gridPt n j..gridPt n (j + 1), u t|
      ≤ ∑ _j ∈ Finset.range n, L * (gridStep n) ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt := Finset.mem_range.mp hj
        have hlen : gridPt n (j + 1) - gridPt n j = gridStep n := by
          rw [gridPt_def, gridPt_def, gridStep_def]; push_cast; ring
        have hconst : gridStep n * u (cellMap n j τ) =
            ∫ _t in gridPt n j..gridPt n (j + 1), u (cellMap n j τ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
        have hu_int : IntervalIntegrable u volume (gridPt n j) (gridPt n (j + 1)) :=
          (hu_cont.mono (Icc_subset_Icc (gridPt_mem_unitIcc (Nat.le_of_lt hj_lt)).1
            (gridPt_mem_unitIcc (Nat.succ_le_of_lt hj_lt)).2)).intervalIntegrable_of_Icc
            (gridPt_mono n (Nat.le_succ j))
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hu_int]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ u (cellMap n j τ) - u t) (a := gridPt n j) (b := gridPt n (j + 1))
          (C := L * gridStep n) fun t ht ↦ by
            rw [uIoc_of_le (gridPt_mono n (Nat.le_succ j))] at ht
            have ht' : t ∈ cellIcc n j := Ioc_subset_Icc_self ht
            have ht_u : t ∈ unitIcc := ⟨(gridPt_mem_unitIcc (Nat.le_of_lt hj_lt)).1.trans ht'.1,
              ht'.2.trans (gridPt_mem_unitIcc (Nat.succ_le_of_lt hj_lt)).2⟩
            have hcm := cellMap_mem_cellIcc (j := j) hn hτ
            have hdist : |cellMap n j τ - t| ≤ gridStep n :=
              abs_le.mpr ⟨by linarith [hcm.1, ht'.2, hlen], by linarith [hcm.2, ht'.1, hlen]⟩
            rw [Real.norm_eq_abs]
            exact (hu_lip _ (cellMap_mem_unitIcc hj_lt hτ) _ ht_u).trans
              (mul_le_mul_of_nonneg_left hdist hL)
        rw [Real.norm_eq_abs, hlen, abs_of_nonneg (gridStep_nonneg n)] at hbd
        exact hbd.trans_eq (by ring)
    _ = (n : ℝ) * (L * (gridStep n) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((n : ℝ) * gridStep n) * (L * gridStep n) := by ring
    _ = L * gridStep n := by rw [gridStep_def, mul_one_div_cancel hn0, one_mul]

/-- A piecewise-$C^1$ function whose two branches agree at `s ∈ [0, 1]` with `|gᵢ'| ≤ L` is
`L`-Lipschitz on `[0, 1]`. -/
lemma abs_greenBranch_sub_le {g₁ g₂ : ℝ → ℝ} {s L : ℝ} (hs : s ∈ unitIcc)
    (hdiag : g₁ s = g₂ s) (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂)
    (hL₁ : ∀ t ∈ unitIcc, |deriv g₁ t| ≤ L) (hL₂ : ∀ t ∈ unitIcc, |deriv g₂ t| ≤ L)
    {x y : ℝ} (hx : x ∈ unitIcc) (hy : y ∈ unitIcc) :
    |(if x ≤ s then g₁ x else g₂ x) - (if y ≤ s then g₁ y else g₂ y)| ≤ L * |x - y| := by
  have hmvt : ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → (∀ t ∈ unitIcc, |deriv f t| ≤ L) →
      ∀ a ∈ unitIcc, ∀ b ∈ unitIcc, |f a - f b| ≤ L * |a - b| := fun hf hLf a ha b hb ↦ by
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ hf.differentiable one_ne_zero t)
      (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hLf t ht) hb ha
    simpa [Real.norm_eq_abs] using h1
  by_cases hxs : x ≤ s <;> by_cases hys : y ≤ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxs h, ite_eq_left_iff.mpr fun h ↦ absurd hys h]
    exact hmvt hg₁ hL₁ x hx y hy
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxs h, ite_eq_right_iff.mpr fun h ↦ absurd h hys]
    have hsy : s ≤ y := le_of_not_ge hys
    calc |g₁ x - g₂ y| = |(g₁ x - g₁ s) + (g₂ s - g₂ y)| := by rw [hdiag]; ring_nf
      _ ≤ |g₁ x - g₁ s| + |g₂ s - g₂ y| := abs_add_le _ _
      _ ≤ L * |x - s| + L * |s - y| := add_le_add (hmvt hg₁ hL₁ x hx s hs) (hmvt hg₂ hL₂ s hs y hy)
      _ = L * (s - x) + L * (y - s) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxs), abs_of_nonpos (sub_nonpos.mpr hsy)]; ring
      _ = L * |x - y| := by rw [abs_of_nonpos (sub_nonpos.mpr (hxs.trans hsy))]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxs, ite_eq_left_iff.mpr fun h ↦ absurd hys h]
    have hsx : s ≤ x := le_of_not_ge hxs
    calc |g₂ x - g₁ y| = |(g₂ x - g₂ s) + (g₁ s - g₁ y)| := by rw [hdiag]; ring_nf
      _ ≤ |g₂ x - g₂ s| + |g₁ s - g₁ y| := abs_add_le _ _
      _ ≤ L * |x - s| + L * |s - y| := add_le_add (hmvt hg₂ hL₂ x hx s hs) (hmvt hg₁ hL₁ s hs y hy)
      _ = L * (x - s) + L * (s - y) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hsx), abs_of_nonneg (sub_nonneg.mpr hys)]
      _ = L * |x - y| := by rw [abs_of_nonneg (sub_nonneg.mpr (hys.trans hsx))]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxs, ite_eq_right_iff.mpr fun h ↦ absurd h hys]
    exact hmvt hg₂ hL₂ x hx y hy

/-- Second-order weighted shifted Riemann sum error bound for a Green-piecewise-$C^2$ function
$g$ (continuous at $s \in [0, 1]$, globally $C^2$ branches $g_1, g_2$ with $|g_i'| \le L$,
$|g_i''| \le M$) against a continuous weight $w$ satisfying $\int_0^1 w(\tau) B_1(\tau)\,d\tau = 0$:
$$\Bigl|\int_0^1 w(\tau) \Bigl(h \sum_{j=0}^{n-1} g\Bigl(\frac{j+\tau}{n}\Bigr)\Bigr)\,d\tau -
  \Bigl(\int_0^1 w(\tau)\,d\tau\Bigr) \int_0^1 g(t)\,dt\Bigr|
  \le M_w \Bigl(3 L + \frac{\mathcal{B}_2}{2} M\Bigr) h^2.$$ -/
lemma abs_integral_weight_riemannSum_green_sub_le {w g₁ g₂ : ℝ → ℝ} {s Mw L M : ℝ}
    (hs : s ∈ unitIcc) (hMw : 0 ≤ Mw) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hw_cont : Continuous w) (hw_bd : ∀ τ ∈ unitIcc, |w τ| ≤ Mw)
    (hw_orth : ∫ τ in (0 : ℝ)..1, w τ * bernoulliFun 1 τ = 0)
    (hdiag : g₁ s = g₂ s) (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hL₁ : ∀ t ∈ unitIcc, |deriv g₁ t| ≤ L) (hL₂ : ∀ t ∈ unitIcc, |deriv g₂ t| ≤ L)
    (hM₁ : ∀ t ∈ unitIcc, |iteratedDeriv 2 g₁ t| ≤ M)
    (hM₂ : ∀ t ∈ unitIcc, |iteratedDeriv 2 g₂ t| ≤ M)
    {n : ℕ} (hn : 0 < n) :
    let g : ℝ → ℝ := fun t ↦ if t ≤ s then g₁ t else g₂ t
    |(∫ τ in (0 : ℝ)..1, w τ * (gridStep n * ∑ j ∈ Finset.range n, g (cellMap n j τ))) -
      (∫ τ in (0 : ℝ)..1, w τ) * (∫ t in (0 : ℝ)..1, g t)| ≤
      Mw * (3 * L + (Asymptotics.bernoulliPolyBound 2 / 2) * M) * (gridStep n) ^ 2 := by
  intro g
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hex_k : ∃ k : ℕ, k < n ∧ gridPt n k ≤ s ∧ s ≤ gridPt n (k + 1) := by
    by_cases hs1 : s = 1
    · refine ⟨n - 1, Nat.sub_lt hn zero_lt_one, ?_, ?_⟩
      · rw [hs1]; exact (gridPt_mem_unitIcc (Nat.sub_le n 1)).2
      · rw [show n - 1 + 1 = n by omega, gridPt_self (Nat.ne_of_gt hn), hs1]
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
      refine ⟨Nat.floor ((n : ℝ) * s), ?_, ?_, ?_⟩
      · exact (Nat.floor_lt (mul_nonneg hn_pos.le hs.1)).mpr (by nlinarith)
      · rw [gridPt_def, div_le_iff₀ hn_pos, mul_comm s (n : ℝ)]
        exact Nat.floor_le (mul_nonneg hn_pos.le hs.1)
      · rw [gridPt_def, le_div_iff₀ hn_pos, mul_comm s (n : ℝ)]
        push_cast
        exact (Nat.lt_floor_add_one ((n : ℝ) * s)).le
  obtain ⟨k, hk_lt, hks_l, hks_r⟩ := hex_k
  have hg_lip : ∀ x ∈ unitIcc, ∀ y ∈ unitIcc, |g x - g y| ≤ L * |x - y| := fun x hx y hy ↦
    abs_greenBranch_sub_le hs hdiag (hg₁.of_le one_le_two) (hg₂.of_le one_le_two) hL₁ hL₂ hx hy
  have hg_cont : ContinuousOn g unitIcc := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |g y - g x| ≤ L * |y - x| := hg_lip y hy x hx
      _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
  have htk_mem : gridPt n k ∈ unitIcc := gridPt_mem_unitIcc (Nat.le_of_lt hk_lt)
  have htk1_mem : gridPt n (k + 1) ∈ unitIcc := gridPt_mem_unitIcc (Nat.succ_le_of_lt hk_lt)
  have hg_int_L : IntervalIntegrable g volume 0 (gridPt n k) :=
    (hg_cont.mono (Icc_subset_Icc_right htk_mem.2)).intervalIntegrable_of_Icc htk_mem.1
  have hg_int_M : IntervalIntegrable g volume (gridPt n k) (gridPt n (k + 1)) :=
    (hg_cont.mono (Icc_subset_Icc htk_mem.1 htk1_mem.2)).intervalIntegrable_of_Icc
      (gridPt_mono n (Nat.le_succ k))
  have hg_int_R : IntervalIntegrable g volume (gridPt n (k + 1)) 1 :=
    (hg_cont.mono (Icc_subset_Icc_left htk1_mem.1)).intervalIntegrable_of_Icc htk1_mem.2
  have hint_split : ∫ t in (0 : ℝ)..1, g t =
      (∫ t in (0 : ℝ)..gridPt n k, g₁ t) +
      (∫ t in gridPt n k..gridPt n (k + 1), g t) +
      (∫ t in gridPt n (k + 1)..1, g₂ t) := by
    rw [← integral_add_adjacent_intervals (hg_int_L.trans hg_int_M) hg_int_R,
      ← integral_add_adjacent_intervals hg_int_L hg_int_M]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le htk_mem.1] at ht
      dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (ht.2.trans hks_l) h]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le htk1_mem.2] at ht
      dsimp only [g]
      by_cases hts : t ≤ s
      · have heq : t = s := le_antisymm hts (hks_r.trans ht.1)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h, heq, hdiag]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]
  have hEM_L : ∀ τ ∈ unitIcc,
      gridStep n * ∑ j ∈ Finset.Ico 0 k, g₁ (cellMap n j τ) =
      (∫ t in (0 : ℝ)..gridPt n k, g₁ t) +
      bernoulliFun 1 τ * (g₁ (gridPt n k) - g₁ 0) * gridStep n +
      (bernoulliFun 2 τ / 2) * (deriv g₁ (gridPt n k) - deriv g₁ 0) * (gridStep n) ^ 2 +
      ((-1 : ℝ) ^ (2 + 1) * (gridStep n) ^ 2 / ((2 : ℕ)! : ℝ)) *
        ∫ t in (0 : ℝ)..gridPt n k,
          Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₁ t := by
    intro τ hτ
    have h := shiftedEulerMaclaurin_range (u := g₁) (m := 2) (n := n) (k₁ := 0) (k₂ := k)
      (by omega) hn (Nat.zero_le k) hτ hg₁.contDiffOn
    simp only [gridPt_zero] at h
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.sum_pair (by decide)] at h
    simp only [Nat.sub_self, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
      show 2 - 1 = 1 by rfl, Nat.factorial_two, Nat.cast_ofNat] at h
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [gridPt_zero]
    · have hlt : (0 : ℝ) < gridPt n k := by rw [gridPt_def]; positivity
      have h0_eq : ∀ x ∈ Set.Icc (0 : ℝ) (gridPt n k),
          iteratedDerivWithin 0 g₁ (Set.Icc 0 (gridPt n k)) x = g₁ x := fun x _ ↦ by
        simp [iteratedDerivWithin_zero]
      have h1_eq : ∀ x ∈ Set.Icc (0 : ℝ) (gridPt n k),
          iteratedDerivWithin 1 g₁ (Set.Icc 0 (gridPt n k)) x = deriv g₁ x := fun x hx ↦ by
        rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hlt 1 (hg₁.of_le one_le_two) x hx,
          iteratedDeriv_one]
      have h2_eq : ∀ t ∈ Set.Icc (0 : ℝ) (gridPt n k),
          iteratedDerivWithin 2 g₁ (Set.Icc 0 (gridPt n k)) t = iteratedDeriv 2 g₁ t :=
        fun t ht ↦ iteratedDerivWithin_Icc_eq_iteratedDeriv hlt 2 hg₁ t ht
      rw [h0_eq _ ⟨hlt.le, le_rfl⟩, h0_eq _ ⟨le_rfl, hlt.le⟩,
        h1_eq _ ⟨hlt.le, le_rfl⟩, h1_eq _ ⟨le_rfl, hlt.le⟩] at h
      have hint_eq : ∫ t in (0 : ℝ)..gridPt n k,
            Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) *
              iteratedDerivWithin 2 g₁ (Set.Icc 0 (gridPt n k)) t =
          ∫ t in (0 : ℝ)..gridPt n k,
            Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₁ t :=
        intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hlt.le] at ht; rw [h2_eq t ht]
      rw [hint_eq] at h
      linarith
  have hEM_R : ∀ τ ∈ unitIcc,
      gridStep n * ∑ j ∈ Finset.Ico (k + 1) n, g₂ (cellMap n j τ) =
      (∫ t in gridPt n (k + 1)..1, g₂ t) +
      bernoulliFun 1 τ * (g₂ 1 - g₂ (gridPt n (k + 1))) * gridStep n +
      (bernoulliFun 2 τ / 2) * (deriv g₂ 1 - deriv g₂ (gridPt n (k + 1))) * (gridStep n) ^ 2 +
      ((-1 : ℝ) ^ (2 + 1) * (gridStep n) ^ 2 / ((2 : ℕ)! : ℝ)) *
        ∫ t in gridPt n (k + 1)..1,
          Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₂ t := by
    intro τ hτ
    have h := shiftedEulerMaclaurin_range (u := g₂) (m := 2) (n := n) (k₁ := k + 1) (k₂ := n)
      (by omega) hn (Nat.succ_le_of_lt hk_lt) hτ hg₂.contDiffOn
    rw [gridPt_self (Nat.ne_of_gt hn)] at h
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.sum_pair (by decide)] at h
    simp only [Nat.sub_self, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
      show 2 - 1 = 1 by rfl, Nat.factorial_two, Nat.cast_ofNat] at h
    rcases (Nat.succ_le_of_lt hk_lt).eq_or_lt with hkn | hkn_lt
    · have hkn' : k + 1 = n := hkn
      rw [hkn', gridPt_self (Nat.ne_of_gt hn)]
      simp
    · have hlt : gridPt n (k + 1) < 1 := by
        rw [gridPt_def, div_lt_one hn_pos]; exact_mod_cast hkn_lt
      have h0_eq : ∀ x ∈ Set.Icc (gridPt n (k + 1)) 1,
          iteratedDerivWithin 0 g₂ (Set.Icc (gridPt n (k + 1)) 1) x = g₂ x := fun x _ ↦ by
        simp [iteratedDerivWithin_zero]
      have h1_eq : ∀ x ∈ Set.Icc (gridPt n (k + 1)) 1,
          iteratedDerivWithin 1 g₂ (Set.Icc (gridPt n (k + 1)) 1) x = deriv g₂ x := fun x hx ↦ by
        rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hlt 1 (hg₂.of_le one_le_two) x hx,
          iteratedDeriv_one]
      have h2_eq : ∀ t ∈ Set.Icc (gridPt n (k + 1)) 1,
          iteratedDerivWithin 2 g₂ (Set.Icc (gridPt n (k + 1)) 1) t = iteratedDeriv 2 g₂ t :=
        fun t ht ↦ iteratedDerivWithin_Icc_eq_iteratedDeriv hlt 2 hg₂ t ht
      rw [h0_eq _ ⟨hlt.le, le_rfl⟩, h0_eq _ ⟨le_rfl, hlt.le⟩,
        h1_eq _ ⟨hlt.le, le_rfl⟩, h1_eq _ ⟨le_rfl, hlt.le⟩] at h
      have hint_eq : ∫ t in gridPt n (k + 1)..1,
            Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) *
              iteratedDerivWithin 2 g₂ (Set.Icc (gridPt n (k + 1)) 1) t =
          ∫ t in gridPt n (k + 1)..1,
            Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₂ t :=
        intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hlt.le] at ht; rw [h2_eq t ht]
      rw [hint_eq] at h
      linarith
  -- Split the Riemann sum into `Ico 0 k`, `{k}`, `Ico (k + 1) n`.
  have hsum_split : ∀ τ ∈ unitIcc,
      gridStep n * ∑ j ∈ Finset.range n, g (cellMap n j τ) =
      gridStep n * ∑ j ∈ Finset.Ico 0 k, g₁ (cellMap n j τ) +
      gridStep n * g (cellMap n k τ) +
      gridStep n * ∑ j ∈ Finset.Ico (k + 1) n, g₂ (cellMap n j τ) := by
    intro τ hτ
    have hsplit : Finset.range n = Finset.Ico 0 k ∪ (insert k (Finset.Ico (k + 1) n)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert]
      omega
    have hdisj1 : Disjoint (Finset.Ico 0 k) (insert k (Finset.Ico (k + 1) n)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Ico, Finset.mem_insert] at h1 h2; omega
    have hk_notin : k ∉ Finset.Ico (k + 1) n := by simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hk_notin]
    have hL_eq : ∑ j ∈ Finset.Ico 0 k, g (cellMap n j τ) =
        ∑ j ∈ Finset.Ico 0 k, g₁ (cellMap n j τ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hcm := cellMap_mem_cellIcc (j := j) hn hτ
        have hle : cellMap n j τ ≤ s :=
          (hcm.2.trans (gridPt_mono n (Nat.succ_le_of_lt hj.2))).trans hks_l
        dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hR_eq : ∑ j ∈ Finset.Ico (k + 1) n, g (cellMap n j τ) =
        ∑ j ∈ Finset.Ico (k + 1) n, g₂ (cellMap n j τ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hcm := cellMap_mem_cellIcc (j := j) hn hτ
        have hge : s ≤ cellMap n j τ := hks_r.trans ((gridPt_mono n hj.1).trans hcm.1)
        dsimp only [g]
        by_cases hle : cellMap n j τ ≤ s
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, le_antisymm hle hge, hdiag]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    rw [hL_eq, hR_eq]; ring
  -- Define `C₁ := (g₁ t_k - g₁ 0) + (g₂ 1 - g₂ t_{k+1})` (independent of `τ`!), whose `w τ * B₁(τ)`
  -- integral vanishes identically!
  set C₁ : ℝ := (g₁ (gridPt n k) - g₁ 0) + (g₂ 1 - g₂ (gridPt n (k + 1)))
  set C₂ : ℝ := (deriv g₁ (gridPt n k) - deriv g₁ 0) + (deriv g₂ 1 - deriv g₂ (gridPt n (k + 1)))
  have hC₂_le : |C₂| ≤ 4 * L := by
    have h1 := abs_sub (deriv g₁ (gridPt n k)) (deriv g₁ 0)
    have h2 := abs_sub (deriv g₂ 1) (deriv g₂ (gridPt n (k + 1)))
    have ha := abs_add_le (deriv g₁ (gridPt n k) - deriv g₁ 0)
      (deriv g₂ 1 - deriv g₂ (gridPt n (k + 1)))
    have hb1 := hL₁ _ htk_mem
    have hb2 := hL₁ 0 ⟨le_rfl, zero_le_one⟩
    have hb3 := hL₂ 1 ⟨zero_le_one, le_rfl⟩
    have hb4 := hL₂ _ htk1_mem
    dsimp only [C₂]; linarith
  let E : ℝ → ℝ := fun τ ↦
    (gridStep n * g (cellMap n k τ) - ∫ t in gridPt n k..gridPt n (k + 1), g t) +
    (bernoulliFun 2 τ / 2) * C₂ * (gridStep n) ^ 2 +
    ((-1 : ℝ) ^ (2 + 1) * (gridStep n) ^ 2 / ((2 : ℕ)! : ℝ)) *
      ((∫ t in (0 : ℝ)..gridPt n k,
          Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₁ t) +
        (∫ t in gridPt n (k + 1)..1,
          Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₂ t))
  have hpt : ∀ τ ∈ unitIcc,
      w τ * (gridStep n * ∑ j ∈ Finset.range n, g (cellMap n j τ)) -
        w τ * (∫ t in (0 : ℝ)..1, g t) =
      (C₁ * gridStep n) * (w τ * bernoulliFun 1 τ) + w τ * E τ := by
    intro τ hτ
    have hdiff : gridStep n * ∑ j ∈ Finset.range n, g (cellMap n j τ) - ∫ t in (0 : ℝ)..1, g t =
        bernoulliFun 1 τ * C₁ * gridStep n + E τ := by
      rw [hsum_split τ hτ, hEM_L τ hτ, hEM_R τ hτ, hint_split]
      dsimp only [C₁, C₂, E]; ring
    calc w τ * (gridStep n * ∑ j ∈ Finset.range n, g (cellMap n j τ)) -
          w τ * (∫ t in (0 : ℝ)..1, g t)
        = w τ * (gridStep n * ∑ j ∈ Finset.range n, g (cellMap n j τ) - ∫ t in (0 : ℝ)..1, g t) :=
          by ring
      _ = w τ * (bernoulliFun 1 τ * C₁ * gridStep n + E τ) := by rw [hdiff]
      _ = (C₁ * gridStep n) * (w τ * bernoulliFun 1 τ) + w τ * E τ := by ring
  have hLHS_int : IntervalIntegrable
      (fun τ ↦ w τ * (gridStep n * ∑ j ∈ Finset.range n, g (cellMap n j τ))) volume 0 1 := by
    refine (hw_cont.continuousOn.mul (continuousOn_const.mul
      (continuousOn_finsetSum _ fun j hj ↦ ?_))).intervalIntegrable_of_Icc zero_le_one
    have hcm_cont : Continuous (cellMap n j) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    exact hg_cont.comp hcm_cont.continuousOn
      fun _ hτ ↦ cellMap_mem_unitIcc (Finset.mem_range.mp hj) hτ
  have hRHS_int : IntervalIntegrable (fun τ ↦ w τ * (∫ t in (0 : ℝ)..1, g t)) volume 0 1 :=
    (hw_cont.mul continuous_const).intervalIntegrable 0 1
  have hB1_int : IntervalIntegrable
      (fun τ ↦ (C₁ * gridStep n) * (w τ * bernoulliFun 1 τ)) volume 0 1 :=
    (continuous_const.mul (hw_cont.mul (continuous_bernoulliFun 1))).intervalIntegrable 0 1
  have hE_int : IntervalIntegrable (fun τ ↦ w τ * E τ) volume 0 1 := by
    refine ((hLHS_int.sub hRHS_int).sub hB1_int).congr fun τ hτ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hτ
    linarith [hpt τ (Ioc_subset_Icc_self hτ)]
  have heq_int :
      (∫ τ in (0 : ℝ)..1, w τ * (gridStep n * ∑ j ∈ Finset.range n, g (cellMap n j τ))) -
        (∫ τ in (0 : ℝ)..1, w τ) * (∫ t in (0 : ℝ)..1, g t) =
      ∫ τ in (0 : ℝ)..1, w τ * E τ := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hLHS_int hRHS_int,
      intervalIntegral.integral_congr fun τ hτ ↦ hpt τ (by rwa [uIcc_of_le zero_le_one] at hτ),
      intervalIntegral.integral_add hB1_int hE_int, intervalIntegral.integral_const_mul,
      hw_orth, mul_zero, zero_add]
  rw [heq_int]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun τ ↦ w τ * E τ) (a := 0) (b := 1)
    (C := Mw * (3 * L + (Asymptotics.bernoulliPolyBound 2 / 2) * M) * (gridStep n) ^ 2)
    fun τ hτ ↦ by
      rw [uIoc_of_le zero_le_one] at hτ
      have hτ' := Ioc_subset_Icc_self hτ
      rw [Real.norm_eq_abs, abs_mul]
      -- Bound each of the three pieces of `E τ`:
      have hmid_bd : |gridStep n * g (cellMap n k τ) -
          ∫ t in gridPt n k..gridPt n (k + 1), g t| ≤ L * (gridStep n) ^ 2 := by
        have hlen : gridPt n (k + 1) - gridPt n k = gridStep n := by
          rw [gridPt_def, gridPt_def, gridStep_def]; push_cast; ring
        have hconst : gridStep n * g (cellMap n k τ) =
            ∫ _t in gridPt n k..gridPt n (k + 1), g (cellMap n k τ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hg_int_M]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ g (cellMap n k τ) - g t) (a := gridPt n k) (b := gridPt n (k + 1))
          (C := L * gridStep n) fun t ht ↦ by
            rw [uIoc_of_le (gridPt_mono n (Nat.le_succ k))] at ht
            have ht' : t ∈ cellIcc n k := Ioc_subset_Icc_self ht
            have ht_u : t ∈ unitIcc := ⟨htk_mem.1.trans ht'.1, ht'.2.trans htk1_mem.2⟩
            have hcm := cellMap_mem_cellIcc (j := k) hn hτ'
            have hdist : |cellMap n k τ - t| ≤ gridStep n :=
              abs_le.mpr ⟨by linarith [hcm.1, ht'.2, hlen], by linarith [hcm.2, ht'.1, hlen]⟩
            rw [Real.norm_eq_abs]
            exact (hg_lip _ (cellMap_mem_unitIcc hk_lt hτ') _ ht_u).trans
              (mul_le_mul_of_nonneg_left hdist hL)
        rw [Real.norm_eq_abs, hlen, abs_of_nonneg (gridStep_nonneg n)] at hb
        exact hb.trans_eq (by ring)
      have hB2_bd : |(bernoulliFun 2 τ / 2) * C₂ * (gridStep n) ^ 2| ≤
          2 * L * (gridStep n) ^ 2 := by
        have hb2_le : |bernoulliFun 2 τ| ≤ 1 := by
          rw [bernoulliFun_two]
          exact abs_le.mpr ⟨by nlinarith [hτ'.1, hτ'.2], by nlinarith [hτ'.1, hτ'.2]⟩
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_pow, abs_of_nonneg (gridStep_nonneg n)]
        have h1 : |bernoulliFun 2 τ| / 2 * |C₂| ≤ 1 / 2 * (4 * L) :=
          mul_le_mul (div_le_div_of_nonneg_right hb2_le (by norm_num)) hC₂_le (abs_nonneg _)
            (by norm_num)
        nlinarith [pow_nonneg (gridStep_nonneg n) 2]
      have hRem_bd : |((-1 : ℝ) ^ (2 + 1) * (gridStep n) ^ 2 / ((2 : ℕ)! : ℝ)) *
            ((∫ t in (0 : ℝ)..gridPt n k,
                Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₁ t) +
              (∫ t in gridPt n (k + 1)..1,
                Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₂ t))| ≤
          (Asymptotics.bernoulliPolyBound 2 / 2) * M * (gridStep n) ^ 2 := by
        rw [mul_add]
        have hLrem := abs_shiftedEulerMaclaurin_remainder_le (m := 2) (n := n) (M := M)
          htk_mem.1 τ fun t ht ↦ hM₁ t ⟨ht.1, ht.2.trans htk_mem.2⟩
        have hRrem := abs_shiftedEulerMaclaurin_remainder_le (m := 2) (n := n) (M := M)
          htk1_mem.2 τ fun t ht ↦ hM₂ t ⟨htk1_mem.1.trans ht.1, ht.2⟩
        simp only [Nat.factorial_two, Nat.cast_ofNat, sub_zero] at hLrem hRrem
        have hsum_len : gridPt n k + (1 - gridPt n (k + 1)) ≤ 1 := by
          have := gridPt_mono n (Nat.le_succ k); linarith
        calc |((-1 : ℝ) ^ (2 + 1) * (gridStep n) ^ 2 / ((2 : ℕ)! : ℝ)) *
                (∫ t in (0 : ℝ)..gridPt n k,
                  Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₁ t) +
              ((-1 : ℝ) ^ (2 + 1) * (gridStep n) ^ 2 / ((2 : ℕ)! : ℝ)) *
                (∫ t in gridPt n (k + 1)..1,
                  Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₂ t)|
            ≤ |((-1 : ℝ) ^ (2 + 1) * (gridStep n) ^ 2 / ((2 : ℕ)! : ℝ)) *
                (∫ t in (0 : ℝ)..gridPt n k,
                  Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₁ t)| +
              |((-1 : ℝ) ^ (2 + 1) * (gridStep n) ^ 2 / ((2 : ℕ)! : ℝ)) *
                (∫ t in gridPt n (k + 1)..1,
                  Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₂ t)| :=
              abs_add_le _ _
          _ ≤ (Asymptotics.bernoulliPolyBound 2 / 2) * M * gridPt n k * (gridStep n) ^ 2 +
              (Asymptotics.bernoulliPolyBound 2 / 2) * M * (1 - gridPt n (k + 1)) *
                (gridStep n) ^ 2 := add_le_add hLrem hRrem
          _ = (Asymptotics.bernoulliPolyBound 2 / 2) * M *
                (gridPt n k + (1 - gridPt n (k + 1))) * (gridStep n) ^ 2 := by ring
          _ ≤ (Asymptotics.bernoulliPolyBound 2 / 2) * M * 1 * (gridStep n) ^ 2 := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_len ?_)
                (pow_nonneg (gridStep_nonneg n) 2)
              exact mul_nonneg (div_nonneg (Asymptotics.bernoulliPolyBound_nonneg 2) (by norm_num))
                hM
          _ = (Asymptotics.bernoulliPolyBound 2 / 2) * M * (gridStep n) ^ 2 := by ring
      have hE_le : |E τ| ≤ (3 * L + (Asymptotics.bernoulliPolyBound 2 / 2) * M) *
          (gridStep n) ^ 2 := by
        have h1 := abs_add_le
          ((gridStep n * g (cellMap n k τ) - ∫ t in gridPt n k..gridPt n (k + 1), g t) +
            (bernoulliFun 2 τ / 2) * C₂ * (gridStep n) ^ 2)
          (((-1 : ℝ) ^ (2 + 1) * (gridStep n) ^ 2 / ((2 : ℕ)! : ℝ)) *
            ((∫ t in (0 : ℝ)..gridPt n k,
                Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₁ t) +
              (∫ t in gridPt n (k + 1)..1,
                Asymptotics.periodicBernoulli 2 ((n : ℝ) * t - τ) * iteratedDeriv 2 g₂ t)))
        have h2 := abs_add_le
          (gridStep n * g (cellMap n k τ) - ∫ t in gridPt n k..gridPt n (k + 1), g t)
          ((bernoulliFun 2 τ / 2) * C₂ * (gridStep n) ^ 2)
        dsimp only [E]; linarith
      calc |w τ| * |E τ|
          ≤ Mw * ((3 * L + (Asymptotics.bernoulliPolyBound 2 / 2) * M) * (gridStep n) ^ 2) :=
            mul_le_mul (hw_bd τ hτ') hE_le (abs_nonneg _) hMw
        _ = Mw * (3 * L + (Asymptotics.bernoulliPolyBound 2 / 2) * M) * (gridStep n) ^ 2 := by ring
  simpa [Real.norm_eq_abs] using hbd

/-! ### 3. Quadratic and Cubic Asymptotic Expansions (`asy_exp2`, `asy_exp3`, `eq:2.13`) -/

/-- **Equation `asy_exp2` (Kulkarni–Nidhin Lemma 2.4 for Green's kernels, proved directly in Lean
with standard axioms)**: for $r \ge 1$, a Green's kernel $W_2$ of order $2$, and
$\phi \in C^{r + 2}(\mathbb{R})$, there exists $C \ge 0$ independent of $n$ and $s$ such that for
all $n \ge 1$ and $s \in [0, 1]$,
$$\Bigl|\int_0^1 W_2(s, t)\,\bigl(\pi_n \phi(t) - \phi(t)\bigr)^2\,dt -
  \mathcal{V}_1(\phi)(s)\,h^{2r}\Bigr| \le C\, h^{2r + 2}.$$ -/
theorem asymptotic_M2_sq {r : ℕ} (hr : 1 ≤ r) (W₂ : GreenKernel2D 2)
    {phi : ℝ → ℝ} (hphi : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) phi) :
    ∃ C ≥ 0, ∀ (n : ℕ), 0 < n → ∀ s ∈ unitIcc,
      |(∫ t in (0 : ℝ)..1, W₂.toFun s t * (piecewiseLegendreProj r n phi t - phi t) ^ 2) -
        coeffV1 r W₂.toFun phi s * (gridStep n) ^ (2 * r)| ≤
        C * (gridStep n) ^ (2 * r + 2) := by
  -- Smoothness and uniform bounds on `φ^{(r)}`, `φ^{(r+1)}`, `φ^{(r+2)}`, `χ_r`, `ψ_r`.
  have hphi_r : ContDiff ℝ 2 (iteratedDeriv r phi) :=
    contDiff_iteratedDeriv_of_add (hphi.of_le (by norm_cast; omega))
  have hphi_r1 : ContDiff ℝ 1 (iteratedDeriv (r + 1) phi) :=
    contDiff_iteratedDeriv_of_add (hphi.of_le (by norm_cast; omega))
  have hphi_r2_cont : Continuous (iteratedDeriv (r + 2) phi) :=
    hphi.continuous_iteratedDeriv (r + 2) le_rfl
  obtain ⟨Mr_raw, hMr_raw⟩ := (isCompact_Icc.image_of_continuousOn
    hphi_r.continuous.abs.continuousOn).bddAbove
  obtain ⟨Mr1_raw, hMr1_raw⟩ := (isCompact_Icc.image_of_continuousOn
    hphi_r1.continuous.abs.continuousOn).bddAbove
  obtain ⟨Mr2_raw, hMr2_raw⟩ := (isCompact_Icc.image_of_continuousOn
    hphi_r2_cont.abs.continuousOn).bddAbove
  obtain ⟨Mchi_raw, hMchi_raw⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_chiFun r).abs.continuousOn).bddAbove
  obtain ⟨Mpsi_raw, hMpsi_raw⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_chiFunNext r).abs.continuousOn).bddAbove
  set Mr : ℝ := max Mr_raw 0
  set Mr1 : ℝ := max Mr1_raw 0
  set Mr2 : ℝ := max Mr2_raw 0
  set Mchi : ℝ := max Mchi_raw 0
  set Mpsi : ℝ := max Mpsi_raw 0
  have hMr_nn : 0 ≤ Mr := le_max_right _ _
  have hMr1_nn : 0 ≤ Mr1 := le_max_right _ _
  have hMr2_nn : 0 ≤ Mr2 := le_max_right _ _
  have hMchi_nn : 0 ≤ Mchi := le_max_right _ _
  have hMpsi_nn : 0 ≤ Mpsi := le_max_right _ _
  have hMr : ∀ y ∈ unitIcc, |iteratedDeriv r phi y| ≤ Mr := fun y hy ↦
    (hMr_raw ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hMr1 : ∀ y ∈ unitIcc, |iteratedDeriv (r + 1) phi y| ≤ Mr1 := fun y hy ↦
    (hMr1_raw ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hMr2 : ∀ y ∈ unitIcc, |iteratedDeriv (r + 2) phi y| ≤ Mr2 := fun y hy ↦
    (hMr2_raw ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hMchi : ∀ τ ∈ unitIcc, |chiFun r τ| ≤ Mchi := fun τ hτ ↦
    (hMchi_raw ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  have hMpsi : ∀ τ ∈ unitIcc, |chiFunNext r τ| ≤ Mpsi := fun τ hτ ↦
    (hMpsi_raw ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  -- Uniform derivative bounds for `W₂(s, t) * (φ^{(r)}(t))²` (order 1 & 2) and
  -- `W₂(s, t) * φ^{(r)}(t) * φ^{(r+1)}(t)` (order 1).
  let F₁ : ℝ × ℝ → ℝ := fun q ↦ W₂.lower q.1 q.2 * (iteratedDeriv r phi q.2) ^ 2
  let F₂ : ℝ × ℝ → ℝ := fun q ↦ W₂.upper q.1 q.2 * (iteratedDeriv r phi q.2) ^ 2
  let G₁ : ℝ × ℝ → ℝ :=
    fun q ↦ W₂.lower q.1 q.2 * (iteratedDeriv r phi q.2 * iteratedDeriv (r + 1) phi q.2)
  let G₂ : ℝ × ℝ → ℝ :=
    fun q ↦ W₂.upper q.1 q.2 * (iteratedDeriv r phi q.2 * iteratedDeriv (r + 1) phi q.2)
  have hF₁_cd : ContDiff ℝ 2 F₁ := W₂.contDiff_lower.mul ((hphi_r.comp contDiff_snd).pow 2)
  have hF₂_cd : ContDiff ℝ 2 F₂ := W₂.contDiff_upper.mul ((hphi_r.comp contDiff_snd).pow 2)
  have hG₁_cd : ContDiff ℝ 1 G₁ :=
    (W₂.contDiff_lower.of_le one_le_two).mul
      (((hphi_r.of_le one_le_two).comp contDiff_snd).mul (hphi_r1.comp contDiff_snd))
  have hG₂_cd : ContDiff ℝ 1 G₂ :=
    (W₂.contDiff_upper.of_le one_le_two).mul
      (((hphi_r.of_le one_le_two).comp contDiff_snd).mul (hphi_r1.comp contDiff_snd))
  obtain ⟨L1a, hL1a_nn, hL1a⟩ := exists_bound_iteratedDeriv_prod (by omega : 1 ≤ 2) hF₁_cd
  obtain ⟨L1b, hL1b_nn, hL1b⟩ := exists_bound_iteratedDeriv_prod (by omega : 1 ≤ 2) hF₂_cd
  obtain ⟨M2a, hM2a_nn, hM2a⟩ := exists_bound_iteratedDeriv_prod (le_refl 2) hF₁_cd
  obtain ⟨M2b, hM2b_nn, hM2b⟩ := exists_bound_iteratedDeriv_prod (le_refl 2) hF₂_cd
  obtain ⟨Lga, hLga_nn, hLga⟩ := exists_bound_iteratedDeriv_prod (le_refl 1) hG₁_cd
  obtain ⟨Lgb, hLgb_nn, hLgb⟩ := exists_bound_iteratedDeriv_prod (le_refl 1) hG₂_cd
  set Lf : ℝ := max L1a L1b
  set Mf : ℝ := max M2a M2b
  set Lg : ℝ := max Lga Lgb
  have hLf_nn : 0 ≤ Lf := le_max_of_le_left hL1a_nn
  have hMf_nn : 0 ≤ Mf := le_max_of_le_left hM2a_nn
  have hLg_nn : 0 ≤ Lg := le_max_of_le_left hLga_nn
  set CE : ℝ := ((r : ℝ) ^ 2 / ((r + 1)! : ℝ)) * Mr2
  set CA : ℝ := Mchi * Mr + Mpsi * Mr1
  set C_tay : ℝ := W₂.supBound * ((Mpsi * Mr1) ^ 2 + 2 * CA * CE + CE ^ 2)
  set C_em : ℝ := Mchi ^ 2 * (3 * Lf + (Asymptotics.bernoulliPolyBound 2 / 2) * Mf)
  set C_cross : ℝ := 2 * (Mchi * Mpsi) * Lg
  have hCE_nn : 0 ≤ CE := by positivity
  have hCA_nn : 0 ≤ CA := by positivity
  have hC_tay_nn : 0 ≤ C_tay := mul_nonneg W₂.supBound_nonneg (by positivity)
  have hC_em_nn : 0 ≤ C_em := mul_nonneg (sq_nonneg _) (add_nonneg (by linarith)
    (mul_nonneg (div_nonneg (Asymptotics.bernoulliPolyBound_nonneg 2) (by norm_num)) hMf_nn))
  have hC_cross_nn : 0 ≤ C_cross := by positivity
  refine ⟨C_tay + C_em + C_cross, by linarith, fun n hn s hs ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hh_le1 : gridStep n ≤ 1 := by
    rw [gridStep_def]; exact div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)
  obtain ⟨M0, hM0⟩ :=
    (isCompact_Icc.image_of_continuousOn hphi.continuous.abs.continuousOn).bddAbove
  have hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ M0 := fun t ht ↦ hM0 ⟨t, ht, rfl⟩
  have hint_sq : IntervalIntegrable
      (fun t ↦ W₂.toFun s t * (piecewiseLegendreProj r n phi t - phi t) ^ 2) volume 0 1 := by
    refine intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (W₂.continuousOn_slice_right hs)
      (((measurable_piecewiseLegendreProj r n phi).sub hphi.continuous.measurable).pow_const 2)
      (Mv := ((r : ℝ) ^ 2 * M0 + M0) ^ 2) fun t ht ↦ ?_
    rw [abs_pow]
    have h1 := abs_sub (piecewiseLegendreProj r n phi t) (phi t)
    have h2 := abs_piecewiseLegendreProj_le r n hphi_bdd ht
    have h3 := hphi_bdd t ht
    have hM0_nn : 0 ≤ M0 := (abs_nonneg _).trans (hphi_bdd 0 ⟨le_rfl, zero_le_one⟩)
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hcells_sum :
      ∫ t in (0 : ℝ)..1, W₂.toFun s t * (piecewiseLegendreProj r n phi t - phi t) ^ 2 =
      ∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
        W₂.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 2 := by
    rw [integral_unit_eq_sum_cells hn hint_sq]
    have hcell_eq : ∀ j ∈ Finset.range n,
        ∫ t in gridPt n j..gridPt n (j + 1),
          W₂.toFun s t * (piecewiseLegendreProj r n phi t - phi t) ^ 2 =
        ∫ τ in (0 : ℝ)..1, gridStep n * (W₂.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 2) := fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj
      rw [intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j)) fun t ht ↦ by
            rw [piecewiseLegendreProj_eq_cell_on_Ioo hj_lt phi ht],
        integral_cell_eq_scaled hn, ← intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl hcell_eq, ← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun τ _ ↦ by rw [Finset.mul_sum]
    · intro j hj
      have hj_lt := Finset.mem_range.mp hj
      have hcm_cont : Continuous (cellMap n j) :=
        (continuous_const.add continuous_id).div_const (n : ℝ)
      have hM_c := (W₂.continuousOn_slice_right hs).comp hcm_cont.continuousOn
        fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ
      have hP_c : Continuous (fun τ ↦ cellLegendreProj r n j phi (cellMap n j τ)) :=
        ((Polynomial.continuous_legendreProj r _).comp
          ((continuous_const.mul continuous_id).sub continuous_const)).comp hcm_cont
      exact (continuousOn_const.mul (hM_c.mul ((hP_c.continuousOn.sub
        (hphi.continuous.comp hcm_cont).continuousOn).pow 2))).intervalIntegrable_of_Icc zero_le_one
  let T₁ : ℝ → ℝ := fun τ ↦
    (chiFun r τ) ^ 2 * (gridStep n * ∑ j ∈ Finset.range n,
      W₂.toFun s (cellMap n j τ) * (iteratedDeriv r phi (cellMap n j τ)) ^ 2) *
      (gridStep n) ^ (2 * r)
  let T₂ : ℝ → ℝ := fun τ ↦
    (2 * (chiFun r τ * chiFunNext r τ)) * (gridStep n * ∑ j ∈ Finset.range n,
      W₂.toFun s (cellMap n j τ) * (iteratedDeriv r phi (cellMap n j τ) *
        iteratedDeriv (r + 1) phi (cellMap n j τ))) *
      (gridStep n) ^ (2 * r + 1)
  have hA_cont : ContinuousOn (fun τ ↦ gridStep n * ∑ j ∈ Finset.range n,
        W₂.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 2) unitIcc := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun j hj ↦ ?_)
    have hj_lt := Finset.mem_range.mp hj
    have hcm_cont : Continuous (cellMap n j) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    have hM_c := (W₂.continuousOn_slice_right hs).comp hcm_cont.continuousOn
      fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ
    have hP_c : Continuous (fun τ ↦ cellLegendreProj r n j phi (cellMap n j τ)) :=
      ((Polynomial.continuous_legendreProj r _).comp
        ((continuous_const.mul continuous_id).sub continuous_const)).comp hcm_cont
    exact hM_c.mul ((hP_c.continuousOn.sub (hphi.continuous.comp hcm_cont).continuousOn).pow 2)
  have hT₁_cont : ContinuousOn T₁ unitIcc := by
    refine ((((continuous_chiFun r).pow 2).continuousOn.mul (continuousOn_const.mul
      (continuousOn_finsetSum _ fun j hj ↦ ?_))).mul continuousOn_const)
    have hj_lt := Finset.mem_range.mp hj
    have hcm_cont : Continuous (cellMap n j) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    exact ((W₂.continuousOn_slice_right hs).comp hcm_cont.continuousOn
      fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ).mul
        (((hphi_r.continuous.comp hcm_cont).pow 2).continuousOn)
  have hT₂_cont : ContinuousOn T₂ unitIcc := by
    refine (((continuous_const.mul ((continuous_chiFun r).mul
      (continuous_chiFunNext r))).continuousOn.mul (continuousOn_const.mul
      (continuousOn_finsetSum _ fun j hj ↦ ?_))).mul continuousOn_const)
    have hj_lt := Finset.mem_range.mp hj
    have hcm_cont : Continuous (cellMap n j) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    exact ((W₂.continuousOn_slice_right hs).comp hcm_cont.continuousOn
      fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ).mul
        (((hphi_r.continuous.comp hcm_cont).mul (hphi_r1.continuous.comp hcm_cont)).continuousOn)
  have h_tay_err :
      |(∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
          W₂.toFun s (cellMap n j τ) *
            (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 2) -
        ((∫ τ in (0 : ℝ)..1, T₁ τ) + (∫ τ in (0 : ℝ)..1, T₂ τ))| ≤
      C_tay * (gridStep n) ^ (2 * r + 2) := by
    have hT12_int : IntervalIntegrable (fun τ ↦ T₁ τ + T₂ τ) volume 0 1 :=
      (hT₁_cont.intervalIntegrable_of_Icc zero_le_one).add
        (hT₂_cont.intervalIntegrable_of_Icc zero_le_one)
    rw [← intervalIntegral.integral_add (hT₁_cont.intervalIntegrable_of_Icc zero_le_one)
        (hT₂_cont.intervalIntegrable_of_Icc zero_le_one),
      ← intervalIntegral.integral_sub (hA_cont.intervalIntegrable_of_Icc zero_le_one) hT12_int]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ ↦ gridStep n * ∑ j ∈ Finset.range n, W₂.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 2 -
        (T₁ τ + T₂ τ)) (a := 0) (b := 1) (C := C_tay * (gridStep n) ^ (2 * r + 2)) fun τ hτ ↦ by
        rw [uIoc_of_le zero_le_one] at hτ
        have hτ' := Ioc_subset_Icc_self hτ
        rw [Real.norm_eq_abs]
        have hrew :
            gridStep n * ∑ j ∈ Finset.range n, W₂.toFun s (cellMap n j τ) *
              (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 2 -
            (T₁ τ + T₂ τ) =
            gridStep n * ∑ j ∈ Finset.range n, W₂.toFun s (cellMap n j τ) *
              ((cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 2 -
                ((chiFun r τ) ^ 2 * (iteratedDeriv r phi (cellMap n j τ)) ^ 2 *
                    (gridStep n) ^ (2 * r) +
                  2 * (chiFun r τ * chiFunNext r τ) *
                    (iteratedDeriv r phi (cellMap n j τ) *
                      iteratedDeriv (r + 1) phi (cellMap n j τ)) *
                        (gridStep n) ^ (2 * r + 1))) := by
          dsimp only [T₁, T₂]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hrew, abs_mul, abs_of_nonneg (gridStep_nonneg n)]
        have hsum_le : |∑ j ∈ Finset.range n, W₂.toFun s (cellMap n j τ) *
              ((cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 2 -
                ((chiFun r τ) ^ 2 * (iteratedDeriv r phi (cellMap n j τ)) ^ 2 *
                    (gridStep n) ^ (2 * r) +
                  2 * (chiFun r τ * chiFunNext r τ) *
                    (iteratedDeriv r phi (cellMap n j τ) *
                      iteratedDeriv (r + 1) phi (cellMap n j τ)) * (gridStep n) ^ (2 * r + 1)))| ≤
            (n : ℝ) * (C_tay * (gridStep n) ^ (2 * r + 2)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Finset.range n, |W₂.toFun s (cellMap n j τ) * _|
              ≤ ∑ _j ∈ Finset.range n, C_tay * (gridStep n) ^ (2 * r + 2) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj_lt := Finset.mem_range.mp hj
                rw [abs_mul]
                set t := cellMap n j τ
                have ht : t ∈ unitIcc := cellMap_mem_unitIcc hj_lt hτ'
                have htay := abs_cellProj_sub_taylor_le hr (by omega : r ≤ r + 2) hn hj_lt
                  hphi hMr2 hτ'
                have hIco : Finset.Ico r (r + 2) = {r, r + 1} := by
                  ext p; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
                rw [hIco, Finset.sum_pair (by omega), show r + 2 - 1 = r + 1 by omega] at htay
                set d := cellLegendreProj r n j phi t - phi t
                set a1 := chiFun r τ * iteratedDeriv r phi t * (gridStep n) ^ r
                set a2 := chiFunNext r τ * iteratedDeriv (r + 1) phi t * (gridStep n) ^ (r + 1)
                set E := d - (a1 + a2)
                have hE_le : |E| ≤ CE * (gridStep n) ^ (r + 2) := by
                  simpa [E, d, a1, a2, chiFun_def, chiFunNext_def, CE, t] using htay
                have ha1_le : |a1| ≤ Mchi * Mr * (gridStep n) ^ r := by
                  dsimp only [a1]
                  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (gridStep_nonneg n)]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hMchi τ hτ') (hMr t ht) (abs_nonneg _) hMchi_nn)
                    (pow_nonneg (gridStep_nonneg n) r)
                have ha2_le : |a2| ≤ Mpsi * Mr1 * (gridStep n) ^ (r + 1) := by
                  dsimp only [a2]
                  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (gridStep_nonneg n)]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hMpsi τ hτ') (hMr1 t ht) (abs_nonneg _) hMpsi_nn)
                    (pow_nonneg (gridStep_nonneg n) (r + 1))
                have hA_le : |a1 + a2| ≤ CA * (gridStep n) ^ r := by
                  have hpow1 : (gridStep n) ^ (r + 1) ≤ (gridStep n) ^ r := by
                    rw [pow_succ]; nlinarith [pow_nonneg (gridStep_nonneg n) r]
                  calc |a1 + a2| ≤ |a1| + |a2| := abs_add_le _ _
                    _ ≤ Mchi * Mr * (gridStep n) ^ r + Mpsi * Mr1 * (gridStep n) ^ (r + 1) :=
                        add_le_add ha1_le ha2_le
                    _ ≤ Mchi * Mr * (gridStep n) ^ r + Mpsi * Mr1 * (gridStep n) ^ r := by
                        gcongr
                    _ = CA * (gridStep n) ^ r := by dsimp only [CA]; ring
                have hd_sq : d ^ 2 - ((chiFun r τ) ^ 2 * (iteratedDeriv r phi t) ^ 2 *
                      (gridStep n) ^ (2 * r) +
                    2 * (chiFun r τ * chiFunNext r τ) *
                      (iteratedDeriv r phi t * iteratedDeriv (r + 1) phi t) *
                        (gridStep n) ^ (2 * r + 1)) =
                    a2 ^ 2 + 2 * (a1 + a2) * E + E ^ 2 := by
                  have hd_eq : d = (a1 + a2) + E := by dsimp only [E]; ring
                  rw [hd_eq]
                  dsimp only [a1, a2]
                  have h2r : (gridStep n) ^ r * (gridStep n) ^ r = (gridStep n) ^ (2 * r) := by
                    rw [← pow_add, two_mul]
                  have h2r1 : (gridStep n) ^ r * (gridStep n) ^ (r + 1) =
                      (gridStep n) ^ (2 * r + 1) := by
                    rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega]
                  calc ((chiFun r τ * iteratedDeriv r phi t * gridStep n ^ r +
                          chiFunNext r τ * iteratedDeriv (r + 1) phi t * gridStep n ^ (r + 1)) +
                        E) ^ 2 -
                        (chiFun r τ ^ 2 * iteratedDeriv r phi t ^ 2 * gridStep n ^ (2 * r) +
                          2 * (chiFun r τ * chiFunNext r τ) *
                            (iteratedDeriv r phi t * iteratedDeriv (r + 1) phi t) *
                              gridStep n ^ (2 * r + 1))
                      = (chiFun r τ) ^ 2 * (iteratedDeriv r phi t) ^ 2 *
                          ((gridStep n) ^ r * (gridStep n) ^ r - (gridStep n) ^ (2 * r)) +
                        2 * (chiFun r τ * chiFunNext r τ) *
                          (iteratedDeriv r phi t * iteratedDeriv (r + 1) phi t) *
                          ((gridStep n) ^ r * (gridStep n) ^ (r + 1) - (gridStep n) ^ (2 * r + 1)) +
                        ((chiFunNext r τ * iteratedDeriv (r + 1) phi t * gridStep n ^ (r + 1)) ^ 2 +
                          2 * (chiFun r τ * iteratedDeriv r phi t * gridStep n ^ r +
                            chiFunNext r τ * iteratedDeriv (r + 1) phi t * gridStep n ^ (r + 1)) *
                              E + E ^ 2) := by ring
                    _ = _ := by rw [h2r, h2r1, sub_self, sub_self]; ring
                have hterm_bd : |a2 ^ 2 + 2 * (a1 + a2) * E + E ^ 2| ≤
                    ((Mpsi * Mr1) ^ 2 + 2 * CA * CE + CE ^ 2) * (gridStep n) ^ (2 * r + 2) := by
                  have h1 : |a2 ^ 2| ≤ (Mpsi * Mr1) ^ 2 * (gridStep n) ^ (2 * r + 2) := by
                    rw [abs_pow]
                    calc |a2| ^ 2 ≤ (Mpsi * Mr1 * (gridStep n) ^ (r + 1)) ^ 2 :=
                          pow_le_pow_left₀ (abs_nonneg _) ha2_le 2
                      _ = (Mpsi * Mr1) ^ 2 * (gridStep n) ^ (2 * r + 2) := by
                          rw [mul_pow, ← pow_mul, show (r + 1) * 2 = 2 * r + 2 by omega]
                  have h2 : |2 * (a1 + a2) * E| ≤ 2 * CA * CE * (gridStep n) ^ (2 * r + 2) := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                    calc 2 * |a1 + a2| * |E|
                        ≤ 2 * (CA * (gridStep n) ^ r) * (CE * (gridStep n) ^ (r + 2)) :=
                          mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by norm_num)) hE_le
                            (abs_nonneg _) (mul_nonneg (by norm_num)
                              (mul_nonneg hCA_nn (pow_nonneg (gridStep_nonneg n) r)))
                      _ = 2 * CA * CE * ((gridStep n) ^ r * (gridStep n) ^ (r + 2)) := by ring
                      _ = 2 * CA * CE * (gridStep n) ^ (2 * r + 2) := by
                          rw [← pow_add, show r + (r + 2) = 2 * r + 2 by omega]
                  have h3 : |E ^ 2| ≤ CE ^ 2 * (gridStep n) ^ (2 * r + 2) := by
                    rw [abs_pow]
                    have hsq_le : (gridStep n) ^ 2 ≤ 1 := pow_le_one₀ (gridStep_nonneg n) hh_le1
                    have hpow_le : (gridStep n) ^ (2 * r + 4) ≤ (gridStep n) ^ (2 * r + 2) := by
                      rw [show 2 * r + 4 = (2 * r + 2) + 2 by omega, pow_add]
                      exact mul_le_of_le_one_right (pow_nonneg (gridStep_nonneg n) _) hsq_le
                    calc |E| ^ 2 ≤ (CE * (gridStep n) ^ (r + 2)) ^ 2 :=
                          pow_le_pow_left₀ (abs_nonneg _) hE_le 2
                      _ = CE ^ 2 * (gridStep n) ^ (2 * r + 4) := by
                          rw [mul_pow, ← pow_mul, show (r + 2) * 2 = 2 * r + 4 by omega]
                      _ ≤ CE ^ 2 * (gridStep n) ^ (2 * r + 2) :=
                          mul_le_mul_of_nonneg_left hpow_le (sq_nonneg CE)
                  have ha := abs_add_le (a2 ^ 2 + 2 * (a1 + a2) * E) (E ^ 2)
                  have hb := abs_add_le (a2 ^ 2) (2 * (a1 + a2) * E)
                  linarith
                rw [hd_sq]
                calc |W₂.toFun s t| * |a2 ^ 2 + 2 * (a1 + a2) * E + E ^ 2|
                    ≤ W₂.supBound * (((Mpsi * Mr1) ^ 2 + 2 * CA * CE + CE ^ 2) *
                        (gridStep n) ^ (2 * r + 2)) :=
                      mul_le_mul (W₂.abs_toFun_le_supBound hs ht) hterm_bd (abs_nonneg _)
                        W₂.supBound_nonneg
                  _ = C_tay * (gridStep n) ^ (2 * r + 2) := by dsimp only [C_tay]; ring
            _ = (n : ℝ) * (C_tay * (gridStep n) ^ (2 * r + 2)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc gridStep n * |∑ j ∈ Finset.range n, _|
            ≤ gridStep n * ((n : ℝ) * (C_tay * (gridStep n) ^ (2 * r + 2))) :=
              mul_le_mul_of_nonneg_left hsum_le (gridStep_nonneg n)
          _ = (gridStep n * (n : ℝ)) * (C_tay * (gridStep n) ^ (2 * r + 2)) := by ring
          _ = C_tay * (gridStep n) ^ (2 * r + 2) := by
              rw [gridStep_def, one_div_mul_cancel hn0, one_mul]
    simpa [Real.norm_eq_abs] using hbd
  -- Step 2: Evaluate `∫ T₁` using `abs_integral_weight_riemannSum_green_sub_le` with `w = χ_r²`!
  have hT₁_eval :
      |(∫ τ in (0 : ℝ)..1, T₁ τ) - coeffV1 r W₂.toFun phi s * (gridStep n) ^ (2 * r)| ≤
        C_em * (gridStep n) ^ (2 * r + 2) := by
    let g₁ : ℝ → ℝ := fun t ↦ W₂.lower s t * (iteratedDeriv r phi t) ^ 2
    let g₂ : ℝ → ℝ := fun t ↦ W₂.upper s t * (iteratedDeriv r phi t) ^ 2
    have hbranch : ∀ t ∈ unitIcc,
        W₂.toFun s t * (iteratedDeriv r phi t) ^ 2 = if t ≤ s then g₁ t else g₂ t := fun t ht ↦ by
      by_cases hts : t ≤ s
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]; dsimp only [g₁]
        rw [W₂.eq_lower ht.1 hts hs.2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]; dsimp only [g₂]
        rw [W₂.eq_upper hs.1 (le_of_not_ge hts) ht.2]
    have hT₁_eq : ∫ τ in (0 : ℝ)..1, T₁ τ =
        (∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 2 *
          (gridStep n * ∑ j ∈ Finset.range n, if cellMap n j τ ≤ s then g₁ (cellMap n j τ)
            else g₂ (cellMap n j τ))) * (gridStep n) ^ (2 * r) := by
      dsimp only [T₁]
      rw [intervalIntegral.integral_mul_const]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hτ
      congr 2
      exact Finset.sum_congr rfl fun j hj ↦
        hbranch _ (cellMap_mem_unitIcc (Finset.mem_range.mp hj) hτ)
    have hV1_eq : coeffV1 r W₂.toFun phi s =
        (∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 2) *
          (∫ t in (0 : ℝ)..1, if t ≤ s then g₁ t else g₂ t) := by
      rw [coeffV1_def]; congr 1
      exact intervalIntegral.integral_congr fun t ht ↦
        hbranch t (by rwa [uIcc_of_le zero_le_one] at ht)
    rw [hT₁_eq, hV1_eq, ← sub_mul, abs_mul, abs_pow, abs_of_nonneg (gridStep_nonneg n)]
    have hem := abs_integral_weight_riemannSum_green_sub_le (w := fun τ ↦ (chiFun r τ) ^ 2)
      (g₁ := g₁) (g₂ := g₂) (Mw := Mchi ^ 2) (L := Lf) (M := Mf) hs (sq_nonneg _) hLf_nn hMf_nn
      ((continuous_chiFun r).pow 2)
      (fun τ hτ ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMchi τ hτ) 2)
      (integral_chiFun_sq_mul_bernoulliFun_one r)
      (by dsimp only [g₁, g₂]; rw [W₂.lower_diag_eq_upper_diag hs])
      ((W₂.contDiff_lower.comp (contDiff_const.prodMk contDiff_id)).mul (hphi_r.pow 2))
      ((W₂.contDiff_upper.comp (contDiff_const.prodMk contDiff_id)).mul (hphi_r.pow 2))
      (fun t ht ↦ by
        rw [← iteratedDeriv_one]; exact (hL1a s hs t ht).trans (le_max_left _ _))
      (fun t ht ↦ by
        rw [← iteratedDeriv_one]; exact (hL1b s hs t ht).trans (le_max_right _ _))
      (fun t ht ↦ (hM2a s hs t ht).trans (le_max_left _ _))
      (fun t ht ↦ (hM2b s hs t ht).trans (le_max_right _ _)) hn
    dsimp only at hem
    calc |(∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 2 *
            (gridStep n * ∑ j ∈ Finset.range n,
              if cellMap n j τ ≤ s then g₁ (cellMap n j τ) else g₂ (cellMap n j τ))) -
            (∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 2) *
              (∫ t in (0 : ℝ)..1, if t ≤ s then g₁ t else g₂ t)| * (gridStep n) ^ (2 * r)
        ≤ (C_em * (gridStep n) ^ 2) * (gridStep n) ^ (2 * r) :=
          mul_le_mul_of_nonneg_right hem (pow_nonneg (gridStep_nonneg n) _)
      _ = C_em * ((gridStep n) ^ (2 * r) * (gridStep n) ^ 2) := by ring
      _ = C_em * (gridStep n) ^ (2 * r + 2) := by rw [← pow_add]
  have hT₂_eval : |∫ τ in (0 : ℝ)..1, T₂ τ| ≤ C_cross * (gridStep n) ^ (2 * r + 2) := by
    let u : ℝ → ℝ := fun t ↦
      W₂.toFun s t * (iteratedDeriv r phi t * iteratedDeriv (r + 1) phi t)
    let g₁ : ℝ → ℝ := fun t ↦
      W₂.lower s t * (iteratedDeriv r phi t * iteratedDeriv (r + 1) phi t)
    let g₂ : ℝ → ℝ := fun t ↦
      W₂.upper s t * (iteratedDeriv r phi t * iteratedDeriv (r + 1) phi t)
    have hu_eq : ∀ t ∈ unitIcc, u t = if t ≤ s then g₁ t else g₂ t := fun t ht ↦ by
      by_cases hts : t ≤ s
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]; dsimp only [u, g₁]
        rw [W₂.eq_lower ht.1 hts hs.2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]; dsimp only [u, g₂]
        rw [W₂.eq_upper hs.1 (le_of_not_ge hts) ht.2]
    have hu_lip : ∀ x ∈ unitIcc, ∀ y ∈ unitIcc, |u x - u y| ≤ Lg * |x - y| := fun x hx y hy ↦ by
      rw [hu_eq x hx, hu_eq y hy]
      exact abs_greenBranch_sub_le hs
        (by simp [W₂.lower_diag_eq_upper_diag hs])
        (((W₂.contDiff_lower.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).mul
          ((hphi_r.of_le one_le_two).mul hphi_r1))
        (((W₂.contDiff_upper.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).mul
          ((hphi_r.of_le one_le_two).mul hphi_r1))
        (fun t ht ↦ by rw [← iteratedDeriv_one]; exact (hLga s hs t ht).trans (le_max_left _ _))
        (fun t ht ↦ by rw [← iteratedDeriv_one]; exact (hLgb s hs t ht).trans (le_max_right _ _))
        hx hy
    have hu_cont : ContinuousOn u unitIcc :=
      (W₂.continuousOn_slice_right hs).mul (hphi_r.continuous.mul hphi_r1.continuous).continuousOn
    have hzero_term :
        ∫ τ in (0 : ℝ)..1, (2 * (chiFun r τ * chiFunNext r τ)) * (∫ t in (0 : ℝ)..1, u t) *
          (gridStep n) ^ (2 * r + 1) = 0 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, integral_chiFun_mul_chiFunNext r]
      ring
    have hsub0 : ∫ τ in (0 : ℝ)..1, T₂ τ =
        (∫ τ in (0 : ℝ)..1, T₂ τ) -
          ∫ τ in (0 : ℝ)..1, (2 * (chiFun r τ * chiFunNext r τ)) * (∫ t in (0 : ℝ)..1, u t) *
            (gridStep n) ^ (2 * r + 1) := by
      rw [hzero_term, sub_zero]
    rw [hsub0]
    have hint_z : IntervalIntegrable
        (fun τ ↦ (2 * (chiFun r τ * chiFunNext r τ)) * (∫ t in (0 : ℝ)..1, u t) *
          (gridStep n) ^ (2 * r + 1)) volume 0 1 :=
      (((continuous_const.mul ((continuous_chiFun r).mul (continuous_chiFunNext r))).mul
        continuous_const).mul continuous_const).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub (hT₂_cont.intervalIntegrable_of_Icc zero_le_one) hint_z]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ ↦ T₂ τ - (2 * (chiFun r τ * chiFunNext r τ)) * (∫ t in (0 : ℝ)..1, u t) *
          (gridStep n) ^ (2 * r + 1))
      (a := 0) (b := 1) (C := C_cross * (gridStep n) ^ (2 * r + 2)) fun τ hτ ↦ by
        rw [uIoc_of_le zero_le_one] at hτ
        have hτ' := Ioc_subset_Icc_self hτ
        rw [Real.norm_eq_abs]
        have hfact : T₂ τ - (2 * (chiFun r τ * chiFunNext r τ)) * (∫ t in (0 : ℝ)..1, u t) *
              (gridStep n) ^ (2 * r + 1) =
            (2 * (chiFun r τ * chiFunNext r τ)) *
              (gridStep n * ∑ j ∈ Finset.range n, u (cellMap n j τ) - ∫ t in (0 : ℝ)..1, u t) *
              (gridStep n) ^ (2 * r + 1) := by
          dsimp only [T₂, u]; ring
        rw [hfact, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_mul, abs_pow, abs_of_nonneg (gridStep_nonneg n)]
        have hlip_sum := abs_riemannSum_sub_integral_le_of_lipschitz hLg_nn hu_cont hu_lip hn hτ'
        calc 2 * (|chiFun r τ| * |chiFunNext r τ|) *
              |gridStep n * ∑ j ∈ Finset.range n, u (cellMap n j τ) - ∫ t in (0 : ℝ)..1, u t| *
              (gridStep n) ^ (2 * r + 1)
            ≤ 2 * (Mchi * Mpsi) * (Lg * gridStep n) * (gridStep n) ^ (2 * r + 1) := by
              have h1 : |chiFun r τ| * |chiFunNext r τ| ≤ Mchi * Mpsi :=
                mul_le_mul (hMchi τ hτ') (hMpsi τ hτ') (abs_nonneg _) hMchi_nn
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hlip_sum
                  (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hMchi_nn hMpsi_nn)))
                (pow_nonneg (gridStep_nonneg n) _)
          _ = C_cross * ((gridStep n) ^ (2 * r + 1) * gridStep n) := by dsimp only [C_cross]; ring
          _ = C_cross * (gridStep n) ^ (2 * r + 2) := by rw [← pow_succ]
    simpa [Real.norm_eq_abs] using hbd
  -- Combine Steps 1, 2, 3 via triangle inequality!
  rw [hcells_sum]
  have htri1 := abs_sub_le
    (∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n, W₂.toFun s (cellMap n j τ) *
      (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 2)
    ((∫ τ in (0 : ℝ)..1, T₁ τ) + (∫ τ in (0 : ℝ)..1, T₂ τ))
    (coeffV1 r W₂.toFun phi s * (gridStep n) ^ (2 * r))
  have htri2 : |((∫ τ in (0 : ℝ)..1, T₁ τ) + (∫ τ in (0 : ℝ)..1, T₂ τ)) -
        coeffV1 r W₂.toFun phi s * (gridStep n) ^ (2 * r)| ≤
      |(∫ τ in (0 : ℝ)..1, T₁ τ) - coeffV1 r W₂.toFun phi s * (gridStep n) ^ (2 * r)| +
        |∫ τ in (0 : ℝ)..1, T₂ τ| := by
    rw [show ((∫ τ in (0 : ℝ)..1, T₁ τ) + (∫ τ in (0 : ℝ)..1, T₂ τ)) -
          coeffV1 r W₂.toFun phi s * (gridStep n) ^ (2 * r) =
        ((∫ τ in (0 : ℝ)..1, T₁ τ) - coeffV1 r W₂.toFun phi s * (gridStep n) ^ (2 * r)) +
          (∫ τ in (0 : ℝ)..1, T₂ τ) by ring]
    exact abs_add_le _ _
  linarith

/-- **Equation `asy_exp3` (Kulkarni–Nidhin Lemma 2.4 for cubic Green's kernels, proved directly
under standard Lean axioms)**: for $r \ge 1$, a Green's kernel $W_3$ of order $1$, and
$\phi \in C^{r + 1}(\mathbb{R})$, there exists $C \ge 0$ independent of $n$ and $s$ such that for
all $n \ge 1$ and $s \in [0, 1]$,
$$\Bigl|\int_0^1 W_3(s, t)\,\bigl(\pi_n \phi(t) - \phi(t)\bigr)^3\,dt -
  \mathcal{V}_2(\phi)(s)\,h^{3r}\Bigr| \le C\, h^{3r + 1}.$$ -/
theorem asymptotic_M3_cube {r : ℕ} (hr : 1 ≤ r) (W₃ : GreenKernel2D 1)
    {phi : ℝ → ℝ} (hphi : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) phi) :
    ∃ C ≥ 0, ∀ (n : ℕ), 0 < n → ∀ s ∈ unitIcc,
      |(∫ t in (0 : ℝ)..1, W₃.toFun s t * (piecewiseLegendreProj r n phi t - phi t) ^ 3) -
        coeffV2 r W₃.toFun phi s * (gridStep n) ^ (3 * r)| ≤
        C * (gridStep n) ^ (3 * r + 1) := by
  have hphi_r : ContDiff ℝ 1 (iteratedDeriv r phi) :=
    contDiff_iteratedDeriv_of_add (hphi.of_le (by norm_cast; omega))
  have hphi_r1_cont : Continuous (iteratedDeriv (r + 1) phi) :=
    hphi.continuous_iteratedDeriv (r + 1) le_rfl
  obtain ⟨Mr_raw, hMr_raw⟩ := (isCompact_Icc.image_of_continuousOn
    hphi_r.continuous.abs.continuousOn).bddAbove
  obtain ⟨Mr1_raw, hMr1_raw⟩ := (isCompact_Icc.image_of_continuousOn
    hphi_r1_cont.abs.continuousOn).bddAbove
  obtain ⟨Mchi_raw, hMchi_raw⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_chiFun r).abs.continuousOn).bddAbove
  set Mr : ℝ := max Mr_raw 0
  set Mr1 : ℝ := max Mr1_raw 0
  set Mchi : ℝ := max Mchi_raw 0
  have hMr_nn : 0 ≤ Mr := le_max_right _ _
  have hMr1_nn : 0 ≤ Mr1 := le_max_right _ _
  have hMchi_nn : 0 ≤ Mchi := le_max_right _ _
  have hMr : ∀ y ∈ unitIcc, |iteratedDeriv r phi y| ≤ Mr := fun y hy ↦
    (hMr_raw ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hMr1 : ∀ y ∈ unitIcc, |iteratedDeriv (r + 1) phi y| ≤ Mr1 := fun y hy ↦
    (hMr1_raw ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hMchi : ∀ τ ∈ unitIcc, |chiFun r τ| ≤ Mchi := fun τ hτ ↦
    (hMchi_raw ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  let F₁ : ℝ × ℝ → ℝ := fun q ↦ W₃.lower q.1 q.2 * (iteratedDeriv r phi q.2) ^ 3
  let F₂ : ℝ × ℝ → ℝ := fun q ↦ W₃.upper q.1 q.2 * (iteratedDeriv r phi q.2) ^ 3
  have hF₁_cd : ContDiff ℝ 1 F₁ := W₃.contDiff_lower.mul ((hphi_r.comp contDiff_snd).pow 3)
  have hF₂_cd : ContDiff ℝ 1 F₂ := W₃.contDiff_upper.mul ((hphi_r.comp contDiff_snd).pow 3)
  obtain ⟨La, hLa_nn, hLa⟩ := exists_bound_iteratedDeriv_prod (le_refl 1) hF₁_cd
  obtain ⟨Lb, hLb_nn, hLb⟩ := exists_bound_iteratedDeriv_prod (le_refl 1) hF₂_cd
  set Lf : ℝ := max La Lb
  have hLf_nn : 0 ≤ Lf := le_max_of_le_left hLa_nn
  set CE : ℝ := ((r : ℝ) ^ 2 / (r ! : ℝ)) * Mr1
  set CA : ℝ := Mchi * Mr
  set C_tay : ℝ := W₃.supBound * (CE * (3 * (CA + CE) ^ 2))
  set C_lip : ℝ := Mchi ^ 3 * Lf
  have hCE_nn : 0 ≤ CE := by positivity
  have hCA_nn : 0 ≤ CA := by positivity
  have hC_tay_nn : 0 ≤ C_tay := mul_nonneg W₃.supBound_nonneg (by positivity)
  have hC_lip_nn : 0 ≤ C_lip := by positivity
  refine ⟨C_tay + C_lip, by linarith, fun n hn s hs ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hh_le1 : gridStep n ≤ 1 := by
    rw [gridStep_def]; exact div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)
  obtain ⟨M0, hM0⟩ :=
    (isCompact_Icc.image_of_continuousOn hphi.continuous.abs.continuousOn).bddAbove
  have hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ M0 := fun t ht ↦ hM0 ⟨t, ht, rfl⟩
  have hint_cu : IntervalIntegrable
      (fun t ↦ W₃.toFun s t * (piecewiseLegendreProj r n phi t - phi t) ^ 3) volume 0 1 := by
    refine intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (W₃.continuousOn_slice_right hs)
      (((measurable_piecewiseLegendreProj r n phi).sub hphi.continuous.measurable).pow_const 3)
      (Mv := ((r : ℝ) ^ 2 * M0 + M0) ^ 3) fun t ht ↦ ?_
    rw [abs_pow]
    have h1 := abs_sub (piecewiseLegendreProj r n phi t) (phi t)
    have h2 := abs_piecewiseLegendreProj_le r n hphi_bdd ht
    have h3 := hphi_bdd t ht
    have hM0_nn : 0 ≤ M0 := (abs_nonneg _).trans (hphi_bdd 0 ⟨le_rfl, zero_le_one⟩)
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 3
  have hcells_sum :
      ∫ t in (0 : ℝ)..1, W₃.toFun s t * (piecewiseLegendreProj r n phi t - phi t) ^ 3 =
      ∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
        W₃.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3 := by
    rw [integral_unit_eq_sum_cells hn hint_cu]
    have hcell_eq : ∀ j ∈ Finset.range n,
        ∫ t in gridPt n j..gridPt n (j + 1),
          W₃.toFun s t * (piecewiseLegendreProj r n phi t - phi t) ^ 3 =
        ∫ τ in (0 : ℝ)..1, gridStep n * (W₃.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3) := fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj
      rw [intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j)) fun t ht ↦ by
            rw [piecewiseLegendreProj_eq_cell_on_Ioo hj_lt phi ht],
        integral_cell_eq_scaled hn, ← intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl hcell_eq, ← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun τ _ ↦ by rw [Finset.mul_sum]
    · intro j hj
      have hj_lt := Finset.mem_range.mp hj
      have hcm_cont : Continuous (cellMap n j) :=
        (continuous_const.add continuous_id).div_const (n : ℝ)
      have hM_c := (W₃.continuousOn_slice_right hs).comp hcm_cont.continuousOn
        fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ
      have hP_c : Continuous (fun τ ↦ cellLegendreProj r n j phi (cellMap n j τ)) :=
        ((Polynomial.continuous_legendreProj r _).comp
          ((continuous_const.mul continuous_id).sub continuous_const)).comp hcm_cont
      exact (continuousOn_const.mul (hM_c.mul ((hP_c.continuousOn.sub
        (hphi.continuous.comp hcm_cont).continuousOn).pow 3))).intervalIntegrable_of_Icc zero_le_one
  let u : ℝ → ℝ := fun t ↦ W₃.toFun s t * (iteratedDeriv r phi t) ^ 3
  let T₁ : ℝ → ℝ := fun τ ↦
    (chiFun r τ) ^ 3 * (gridStep n * ∑ j ∈ Finset.range n, u (cellMap n j τ)) *
      (gridStep n) ^ (3 * r)
  have hu_cont : ContinuousOn u unitIcc :=
    (W₃.continuousOn_slice_right hs).mul (hphi_r.continuous.pow 3).continuousOn
  have hA_cont : ContinuousOn (fun τ ↦ gridStep n * ∑ j ∈ Finset.range n,
        W₃.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3) unitIcc := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun j hj ↦ ?_)
    have hj_lt := Finset.mem_range.mp hj
    have hcm_cont : Continuous (cellMap n j) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    have hM_c := (W₃.continuousOn_slice_right hs).comp hcm_cont.continuousOn
      fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ
    have hP_c : Continuous (fun τ ↦ cellLegendreProj r n j phi (cellMap n j τ)) :=
      ((Polynomial.continuous_legendreProj r _).comp
        ((continuous_const.mul continuous_id).sub continuous_const)).comp hcm_cont
    exact hM_c.mul ((hP_c.continuousOn.sub (hphi.continuous.comp hcm_cont).continuousOn).pow 3)
  have hT₁_cont : ContinuousOn T₁ unitIcc := by
    refine ((((continuous_chiFun r).pow 3).continuousOn.mul (continuousOn_const.mul
      (continuousOn_finsetSum _ fun j hj ↦ ?_))).mul continuousOn_const)
    have hj_lt := Finset.mem_range.mp hj
    have hcm_cont : Continuous (cellMap n j) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    exact hu_cont.comp hcm_cont.continuousOn fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ
  -- Step 1: Bound the Taylor cubing error `|∫ A - ∫ T₁| ≤ C_tay * h^{3r + 1}`.
  have h_tay_err :
      |(∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n,
          W₃.toFun s (cellMap n j τ) *
            (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3) -
        (∫ τ in (0 : ℝ)..1, T₁ τ)| ≤ C_tay * (gridStep n) ^ (3 * r + 1) := by
    rw [← intervalIntegral.integral_sub (hA_cont.intervalIntegrable_of_Icc zero_le_one)
      (hT₁_cont.intervalIntegrable_of_Icc zero_le_one)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ ↦ gridStep n * ∑ j ∈ Finset.range n, W₃.toFun s (cellMap n j τ) *
          (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3 - T₁ τ)
      (a := 0) (b := 1) (C := C_tay * (gridStep n) ^ (3 * r + 1)) fun τ hτ ↦ by
        rw [uIoc_of_le zero_le_one] at hτ
        have hτ' := Ioc_subset_Icc_self hτ
        rw [Real.norm_eq_abs]
        have hrew :
            gridStep n * ∑ j ∈ Finset.range n, W₃.toFun s (cellMap n j τ) *
              (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3 - T₁ τ =
            gridStep n * ∑ j ∈ Finset.range n, W₃.toFun s (cellMap n j τ) *
              ((cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3 -
                (chiFun r τ * iteratedDeriv r phi (cellMap n j τ) * (gridStep n) ^ r) ^ 3) := by
          dsimp only [T₁, u]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h3r : ((gridStep n) ^ r) ^ 3 = (gridStep n) ^ (3 * r) := by
            rw [← pow_mul, mul_comm]
          rw [mul_pow, mul_pow, h3r]; ring
        rw [hrew, abs_mul, abs_of_nonneg (gridStep_nonneg n)]
        have hsum_le : |∑ j ∈ Finset.range n, W₃.toFun s (cellMap n j τ) *
              ((cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3 -
                (chiFun r τ * iteratedDeriv r phi (cellMap n j τ) * (gridStep n) ^ r) ^ 3)| ≤
            (n : ℝ) * (C_tay * (gridStep n) ^ (3 * r + 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Finset.range n, |W₃.toFun s (cellMap n j τ) * _|
              ≤ ∑ _j ∈ Finset.range n, C_tay * (gridStep n) ^ (3 * r + 1) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj_lt := Finset.mem_range.mp hj
                rw [abs_mul]
                set t := cellMap n j τ
                have ht : t ∈ unitIcc := cellMap_mem_unitIcc hj_lt hτ'
                have htay := abs_cellProj_sub_taylor_le hr (by omega : r ≤ r + 1) hn hj_lt
                  hphi hMr1 hτ'
                have hIco : Finset.Ico r (r + 1) = {r} := by
                  ext p; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
                rw [hIco, Finset.sum_singleton, Nat.add_sub_cancel] at htay
                set d := cellLegendreProj r n j phi t - phi t
                set a := chiFun r τ * iteratedDeriv r phi t * (gridStep n) ^ r
                have hda_le : |d - a| ≤ CE * (gridStep n) ^ (r + 1) := by
                  simpa [d, a, chiFun_def, CE, t] using htay
                have ha_le : |a| ≤ CA * (gridStep n) ^ r := by
                  dsimp only [a]
                  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (gridStep_nonneg n)]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hMchi τ hτ') (hMr t ht) (abs_nonneg _) hMchi_nn)
                    (pow_nonneg (gridStep_nonneg n) r)
                have hd_le : |d| ≤ (CA + CE) * (gridStep n) ^ r := by
                  have hpow1 : (gridStep n) ^ (r + 1) ≤ (gridStep n) ^ r := by
                    rw [pow_succ]; nlinarith [pow_nonneg (gridStep_nonneg n) r]
                  calc |d| = |a + (d - a)| := by ring_nf
                    _ ≤ |a| + |d - a| := abs_add_le _ _
                    _ ≤ CA * (gridStep n) ^ r + CE * (gridStep n) ^ (r + 1) :=
                        add_le_add ha_le hda_le
                    _ ≤ CA * (gridStep n) ^ r + CE * (gridStep n) ^ r := by gcongr
                    _ = (CA + CE) * (gridStep n) ^ r := by ring
                have ha_le2 : |a| ≤ (CA + CE) * (gridStep n) ^ r :=
                  ha_le.trans (mul_le_mul_of_nonneg_right (by linarith)
                    (pow_nonneg (gridStep_nonneg n) r))
                have hquad : |d ^ 2 + d * a + a ^ 2| ≤
                    3 * (CA + CE) ^ 2 * (gridStep n) ^ (2 * r) := by
                  have h1 : |d ^ 2| ≤ (CA + CE) ^ 2 * (gridStep n) ^ (2 * r) := by
                    rw [abs_pow]
                    calc |d| ^ 2 ≤ ((CA + CE) * (gridStep n) ^ r) ^ 2 :=
                          pow_le_pow_left₀ (abs_nonneg _) hd_le 2
                      _ = (CA + CE) ^ 2 * (gridStep n) ^ (2 * r) := by
                          rw [mul_pow, ← pow_mul, show r * 2 = 2 * r by omega]
                  have h2 : |d * a| ≤ (CA + CE) ^ 2 * (gridStep n) ^ (2 * r) := by
                    rw [abs_mul]
                    calc |d| * |a| ≤ ((CA + CE) * (gridStep n) ^ r) *
                          ((CA + CE) * (gridStep n) ^ r) :=
                          mul_le_mul hd_le ha_le2 (abs_nonneg _)
                            (mul_nonneg (add_nonneg hCA_nn hCE_nn)
                              (pow_nonneg (gridStep_nonneg n) r))
                      _ = (CA + CE) ^ 2 * ((gridStep n) ^ r * (gridStep n) ^ r) := by ring
                      _ = (CA + CE) ^ 2 * (gridStep n) ^ (2 * r) := by rw [← pow_add, two_mul]
                  have h3 : |a ^ 2| ≤ (CA + CE) ^ 2 * (gridStep n) ^ (2 * r) := by
                    rw [abs_pow]
                    calc |a| ^ 2 ≤ ((CA + CE) * (gridStep n) ^ r) ^ 2 :=
                          pow_le_pow_left₀ (abs_nonneg _) ha_le2 2
                      _ = (CA + CE) ^ 2 * (gridStep n) ^ (2 * r) := by
                          rw [mul_pow, ← pow_mul, show r * 2 = 2 * r by omega]
                  have ht1 := abs_add_le (d ^ 2 + d * a) (a ^ 2)
                  have ht2 := abs_add_le (d ^ 2) (d * a)
                  linarith
                have hcube : |d ^ 3 - a ^ 3| ≤
                    CE * (3 * (CA + CE) ^ 2) * (gridStep n) ^ (3 * r + 1) := by
                  rw [show d ^ 3 - a ^ 3 = (d - a) * (d ^ 2 + d * a + a ^ 2) by ring, abs_mul]
                  calc |d - a| * |d ^ 2 + d * a + a ^ 2|
                      ≤ (CE * (gridStep n) ^ (r + 1)) *
                        (3 * (CA + CE) ^ 2 * (gridStep n) ^ (2 * r)) :=
                        mul_le_mul hda_le hquad (abs_nonneg _)
                          (mul_nonneg hCE_nn (pow_nonneg (gridStep_nonneg n) _))
                    _ = CE * (3 * (CA + CE) ^ 2) *
                        ((gridStep n) ^ (r + 1) * (gridStep n) ^ (2 * r)) := by ring
                    _ = CE * (3 * (CA + CE) ^ 2) * (gridStep n) ^ (3 * r + 1) := by
                        rw [← pow_add, show r + 1 + 2 * r = 3 * r + 1 by omega]
                calc |W₃.toFun s t| * |d ^ 3 - a ^ 3|
                    ≤ W₃.supBound * (CE * (3 * (CA + CE) ^ 2) * (gridStep n) ^ (3 * r + 1)) :=
                      mul_le_mul (W₃.abs_toFun_le_supBound hs ht) hcube (abs_nonneg _)
                        W₃.supBound_nonneg
                  _ = C_tay * (gridStep n) ^ (3 * r + 1) := by dsimp only [C_tay]; ring
            _ = (n : ℝ) * (C_tay * (gridStep n) ^ (3 * r + 1)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc gridStep n * |∑ j ∈ Finset.range n, _|
            ≤ gridStep n * ((n : ℝ) * (C_tay * (gridStep n) ^ (3 * r + 1))) :=
              mul_le_mul_of_nonneg_left hsum_le (gridStep_nonneg n)
          _ = (gridStep n * (n : ℝ)) * (C_tay * (gridStep n) ^ (3 * r + 1)) := by ring
          _ = C_tay * (gridStep n) ^ (3 * r + 1) := by
              rw [gridStep_def, one_div_mul_cancel hn0, one_mul]
    simpa [Real.norm_eq_abs] using hbd
  have hT₁_eval :
      |(∫ τ in (0 : ℝ)..1, T₁ τ) - coeffV2 r W₃.toFun phi s * (gridStep n) ^ (3 * r)| ≤
        C_lip * (gridStep n) ^ (3 * r + 1) := by
    let g₁ : ℝ → ℝ := fun t ↦ W₃.lower s t * (iteratedDeriv r phi t) ^ 3
    let g₂ : ℝ → ℝ := fun t ↦ W₃.upper s t * (iteratedDeriv r phi t) ^ 3
    have hu_eq : ∀ t ∈ unitIcc, u t = if t ≤ s then g₁ t else g₂ t := fun t ht ↦ by
      by_cases hts : t ≤ s
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]; dsimp only [u, g₁]
        rw [W₃.eq_lower ht.1 hts hs.2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]; dsimp only [u, g₂]
        rw [W₃.eq_upper hs.1 (le_of_not_ge hts) ht.2]
    have hu_lip : ∀ x ∈ unitIcc, ∀ y ∈ unitIcc, |u x - u y| ≤ Lf * |x - y| := fun x hx y hy ↦ by
      rw [hu_eq x hx, hu_eq y hy]
      exact abs_greenBranch_sub_le hs
        (by simp [W₃.lower_diag_eq_upper_diag hs])
        ((W₃.contDiff_lower.comp (contDiff_const.prodMk contDiff_id)).mul (hphi_r.pow 3))
        ((W₃.contDiff_upper.comp (contDiff_const.prodMk contDiff_id)).mul (hphi_r.pow 3))
        (fun t ht ↦ by rw [← iteratedDeriv_one]; exact (hLa s hs t ht).trans (le_max_left _ _))
        (fun t ht ↦ by rw [← iteratedDeriv_one]; exact (hLb s hs t ht).trans (le_max_right _ _))
        hx hy
    have hV2_int : coeffV2 r W₃.toFun phi s * (gridStep n) ^ (3 * r) =
        ∫ τ in (0 : ℝ)..1, (chiFun r τ) ^ 3 * (∫ t in (0 : ℝ)..1, u t) *
          (gridStep n) ^ (3 * r) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, coeffV2_def]
    have hint_v2 : IntervalIntegrable
        (fun τ ↦ (chiFun r τ) ^ 3 * (∫ t in (0 : ℝ)..1, u t) * (gridStep n) ^ (3 * r))
        volume 0 1 :=
      ((((continuous_chiFun r).pow 3).mul continuous_const).mul continuous_const).intervalIntegrable
        0 1
    rw [hV2_int, ← intervalIntegral.integral_sub (hT₁_cont.intervalIntegrable_of_Icc zero_le_one)
      hint_v2]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ ↦ T₁ τ - (chiFun r τ) ^ 3 * (∫ t in (0 : ℝ)..1, u t) * (gridStep n) ^ (3 * r))
      (a := 0) (b := 1) (C := C_lip * (gridStep n) ^ (3 * r + 1)) fun τ hτ ↦ by
        rw [uIoc_of_le zero_le_one] at hτ
        have hτ' := Ioc_subset_Icc_self hτ
        rw [Real.norm_eq_abs]
        have hfact : T₁ τ - (chiFun r τ) ^ 3 * (∫ t in (0 : ℝ)..1, u t) * (gridStep n) ^ (3 * r) =
            (chiFun r τ) ^ 3 *
              (gridStep n * ∑ j ∈ Finset.range n, u (cellMap n j τ) - ∫ t in (0 : ℝ)..1, u t) *
              (gridStep n) ^ (3 * r) := by
          dsimp only [T₁]; ring
        rw [hfact, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (gridStep_nonneg n)]
        have hlip_sum := abs_riemannSum_sub_integral_le_of_lipschitz hLf_nn hu_cont hu_lip hn hτ'
        calc |chiFun r τ| ^ 3 *
              |gridStep n * ∑ j ∈ Finset.range n, u (cellMap n j τ) - ∫ t in (0 : ℝ)..1, u t| *
              (gridStep n) ^ (3 * r)
            ≤ Mchi ^ 3 * (Lf * gridStep n) * (gridStep n) ^ (3 * r) := by
              have h1 : |chiFun r τ| ^ 3 ≤ Mchi ^ 3 :=
                pow_le_pow_left₀ (abs_nonneg _) (hMchi τ hτ') 3
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul h1 hlip_sum (abs_nonneg _) (pow_nonneg hMchi_nn 3))
                (pow_nonneg (gridStep_nonneg n) _)
          _ = C_lip * ((gridStep n) ^ (3 * r) * gridStep n) := by dsimp only [C_lip]; ring
          _ = C_lip * (gridStep n) ^ (3 * r + 1) := by rw [← pow_succ]
    simpa [Real.norm_eq_abs] using hbd
  rw [hcells_sum]
  calc |(∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n, W₃.toFun s (cellMap n j τ) *
            (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3) -
          coeffV2 r W₃.toFun phi s * (gridStep n) ^ (3 * r)|
      ≤ |(∫ τ in (0 : ℝ)..1, gridStep n * ∑ j ∈ Finset.range n, W₃.toFun s (cellMap n j τ) *
            (cellLegendreProj r n j phi (cellMap n j τ) - phi (cellMap n j τ)) ^ 3) -
          (∫ τ in (0 : ℝ)..1, T₁ τ)| +
        |(∫ τ in (0 : ℝ)..1, T₁ τ) - coeffV2 r W₃.toFun phi s * (gridStep n) ^ (3 * r)| :=
        abs_sub_le _ _ _
    _ ≤ C_tay * (gridStep n) ^ (3 * r + 1) + C_lip * (gridStep n) ^ (3 * r + 1) :=
        add_le_add h_tay_err hT₁_eval
    _ = (C_tay + C_lip) * (gridStep n) ^ (3 * r + 1) := by ring

/-- **Equation `eq:2.13` ($r = 1$ cubic estimate)**: for a Green's kernel $W_3$ of order $1$ and
$\phi \in C^2(\mathbb{R})$,
$$\Bigl|\int_0^1 W_3(s, t)\,\bigl(\pi_n \phi(t) - \phi(t)\bigr)^3\,dt\Bigr| \le C\, h^4$$
uniformly in $s \in [0, 1]$ and $n \ge 1$. -/
theorem asymptotic_M3_cube_r1 (W₃ : GreenKernel2D 1)
    {phi : ℝ → ℝ} (hphi : ContDiff ℝ 2 phi) :
    ∃ C ≥ 0, ∀ (n : ℕ), 0 < n → ∀ s ∈ unitIcc,
      |∫ t in (0 : ℝ)..1, W₃.toFun s t * (piecewiseLegendreProj 1 n phi t - phi t) ^ 3| ≤
        C * (gridStep n) ^ 4 := by
  obtain ⟨C, hC_nn, hC⟩ := asymptotic_M3_cube (r := 1) le_rfl W₃ hphi
  refine ⟨C, hC_nn, fun n hn s hs ↦ ?_⟩
  simpa [coeffV2_r1_eq_zero] using hC n hn s hs

end Papers.arxiv_2012_08879
