module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.NonlinearExpansions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Algebra and Parametric Smoothness of Two-Variable Green's Kernels

Develops the multivariable parametric calculus, oriented triangle Fubini identities, and algebraic
composition of two-variable Green's-function-type kernels (`GreenKernel2D d`) needed to prove
Atkinson–Potra Lemma 5.1 and construct the resolvent kernels of $\mathcal{M}$, $\mathcal{M}_2$,
and $\mathcal{M}_3$ in Section 2.3 of G. Rakshit, A. S. Rane, and K. Patil, *"Richardson
extrapolation for the iterated Galerkin solution of Urysohn integral equations with Green's
kernels"* (`arXiv:2012.08879v1`).

## Main declarations

* `Papers.«arxiv-2012.08879».contDiff_parametric_intervalIntegral_var`: global `C^k` regularity of
  variable-limit parametric interval integrals.
* `Papers.«arxiv-2012.08879».intervalIntegral_swap_continuous`,
  `Papers.«arxiv-2012.08879».intervalIntegral_triangle_swap`:
  oriented rectangle and triangle Fubini identities on `ℝ²`.
* `Papers.«arxiv-2012.08879».contDiff_succ_of_partials`: lifting `C^k` partial derivatives on `ℝ²`
  to
  `ContDiff ℝ (k + 1)`.
* `Papers.«arxiv-2012.08879».branchCompLower`, `Papers.«arxiv-2012.08879».branchCompUpper`,
  `Papers.«arxiv-2012.08879».branchCompLower_assoc`,
  `Papers.«arxiv-2012.08879».branchCompUpper_assoc`: formal triangular
  convolution branches and their exact associativity on all of `ℝ²`.
* `Papers.«arxiv-2012.08879».GreenKernel2D.add`, `Papers.«arxiv-2012.08879».GreenKernel2D.comp`: sum
  and integral
  convolution of `GreenKernel2D d` kernels preserving full order-`d` smoothness.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 2.3 (smoothness inheritance of iterated and resolvent Green's kernels).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Parametric Calculus, Fubini, and Partial-Derivative Regularity Lift -/

/-- Variable-limit affine reparameterization: for any continuous `g : ℝ → ℝ` and any `a b : ℝ`,
`∫ η in a..b, g η = (b - a) * ∫ u in 0..1, g (a + u * (b - a))`. -/
lemma intervalIntegral_eq_sub_mul_unit (g : ℝ → ℝ) (a b : ℝ) :
    ∫ η in a..b, g η = (b - a) * ∫ u in (0 : ℝ)..1, g (a + u * (b - a)) := by
  rcases eq_or_ne b a with rfl | hne
  · simp
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr hne
    have h1 : (fun u : ℝ ↦ g (a + u * (b - a))) = fun u ↦ g ((b - a) * u + a) := by
      ext u; congr 1; ring
    rw [h1]
    have hcomp := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1) hc a
    simp only [mul_zero, zero_add, mul_one, show b - a + a = b by ring, smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- If `F : ℝ × ℝ × ℝ → ℝ` and `a, b : ℝ × ℝ → ℝ` are globally `C^k`, then the variable-limit
parametric integral `p ↦ ∫ η in a p..b p, F (p.1, p.2, η)` is globally `C^k` on `ℝ × ℝ`. -/
lemma contDiff_parametric_intervalIntegral_var {k : ℕ} {F : ℝ × ℝ × ℝ → ℝ}
    {a b : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (k : WithTop ℕ∞) F)
    (ha : ContDiff ℝ (k : WithTop ℕ∞) a) (hb : ContDiff ℝ (k : WithTop ℕ∞) b) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ ∫ η in a p..b p, F (p.1, p.2, η)) := by
  have heq : (fun p : ℝ × ℝ ↦ ∫ η in a p..b p, F (p.1, p.2, η)) =
      fun p : ℝ × ℝ ↦ (b p - a p) * ∫ u in (0 : ℝ)..1, F (p.1, p.2, a p + u * (b p - a p)) := by
    ext p
    exact intervalIntegral_eq_sub_mul_unit (fun η ↦ F (p.1, p.2, η)) (a p) (b p)
  rw [heq]
  have hcomp : ContDiff ℝ (k : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ F (q.1.1, q.1.2, a q.1 + q.2 * (b q.1 - a q.1))) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk
        ((ha.comp contDiff_fst).add (contDiff_snd.mul ((hb.comp contDiff_fst).sub
          (ha.comp contDiff_fst))))))
  exact (hb.sub ha).mul hcomp.parametric_intervalIntegral

/-- Continuous rectangle Fubini for oriented interval integrals for arbitrary `a, b, c, d : ℝ`. -/
lemma intervalIntegral_swap_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  have hle : ∀ a' b' c' d' : ℝ, a' ≤ b' → c' ≤ d' →
      (∫ x in a'..b', ∫ y in c'..d', F (x, y)) = ∫ y in c'..d', ∫ x in a'..b', F (x, y) := by
    intro a' b' c' d' hab hcd
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    have hint : Integrable (Function.uncurry fun x y ↦ F (x, y))
        ((volume.restrict (Ioc a' b')).prod (volume.restrict (Ioc c' d'))) := by
      rw [Measure.prod_restrict]
      have hcomp : IsCompact (Icc a' b' ×ˢ Icc c' d') := isCompact_Icc.prod isCompact_Icc
      exact (hF.continuousOn.integrableOn_compact hcomp).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact hle a b c d hab hcd
  · rw [intervalIntegral.integral_symm d c]
    simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]
    rw [hle a b d c hab hdc]
  · rw [intervalIntegral.integral_symm b a]
    simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    rw [hle b a c d hba hcd]
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm d c]
    simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_symm b a,
      intervalIntegral.integral_neg, neg_neg]
    exact hle b a d c hba hdc

/-- Oriented triangle Fubini for continuous `F : ℝ × ℝ → ℝ` and arbitrary `a, b : ℝ`:
`∫ x in a..b, ∫ y in a..x, F (x, y) = ∫ y in a..b, ∫ x in y..b, F (x, y)`. -/
lemma intervalIntegral_triangle_swap {F : ℝ × ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    (∫ x in a..b, ∫ y in a..x, F (x, y)) = ∫ y in a..b, ∫ x in y..b, F (x, y) := by
  have hle : ∀ {G : ℝ × ℝ → ℝ}, Continuous G → ∀ {u v : ℝ}, u ≤ v →
      (∫ x in u..v, ∫ y in u..x, G (x, y)) = ∫ y in u..v, ∫ x in y..v, G (x, y) := by
    intro G hG u v huv
    let g : ℝ → ℝ → ℝ := fun x y ↦ if y ≤ x then G (x, y) else 0
    have hmeas : Measurable (Function.uncurry g) :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst) hG.measurable measurable_const
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := u) (b := v) |>.prod
      (isCompact_Icc (a := u) (b := v))).image_of_continuousOn hG.abs.continuousOn).bddAbove
    have hint : Integrable (Function.uncurry g)
        ((volume.restrict (Ioc u v)).prod (volume.restrict (Ioc u v))) := by
      rw [Measure.prod_restrict]
      have hfin : (volume.prod volume) (Ioc u v ×ˢ Ioc u v) ≠ ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
      refine Integrable.mono' (integrableOn_const (C := max M 0) hfin) hmeas.aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, g]
      split_ifs
      · exact (hM ⟨p, ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩, rfl⟩).trans
          (le_max_left _ _)
      · rw [abs_zero]; exact le_max_right _ _
    have hswap := MeasureTheory.integral_integral_swap hint
    have hL : (∫ x in u..v, ∫ y in u..x, G (x, y)) =
        ∫ x in Ioc u v, ∫ y in Ioc u v, g x y := by
      rw [intervalIntegral.integral_of_le huv]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [intervalIntegral.integral_of_le hx.1.le]
      have hsplit : Ioc u v = Ioc u x ∪ Ioc x v := (Ioc_union_Ioc_eq_Ioc hx.1.le hx.2).symm
      have hdisj : Disjoint (Ioc u x) (Ioc x v) :=
        Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy1.2 hy2.1
      have hGx : Continuous (fun y ↦ G (x, y)) :=
        hG.comp ((continuous_const (y := x)).prodMk continuous_id)
      have hi1 : IntegrableOn (g x) (Ioc u x) volume :=
        ((hGx.continuousOn.integrableOn_compact (isCompact_Icc (a := u) (b := x))).mono_set
          Ioc_subset_Icc_self).congr_fun
            (fun y hy ↦ by dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h])
            measurableSet_Ioc
      have hi2 : IntegrableOn (g x) (Ioc x v) volume :=
        (integrableOn_zero (μ := volume) (s := Ioc x v)).congr_fun
          (fun y hy ↦ by
            dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr h hy.1).elim])
          measurableSet_Ioc
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
      have h0 : ∫ y in Ioc x v, g x y = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
          dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr h hy.1).elim
      rw [h0, add_zero]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
        dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h]
    have hR : (∫ y in u..v, ∫ x in y..v, G (x, y)) =
        ∫ y in Ioc u v, ∫ x in Ioc u v, g x y := by
      rw [intervalIntegral.integral_of_le huv]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      rw [intervalIntegral.integral_of_le hy.2]
      have hsplit : Ioc u v = Ioc u y ∪ Ioc y v := (Ioc_union_Ioc_eq_Ioc hy.1.le hy.2).symm
      have hdisj : Disjoint (Ioc u y) (Ioc y v) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
      have hzero_ae : ∀ᵐ x ∂volume.restrict (Ioc u y), (0 : ℝ) = g x y := by
        have hne : ∀ᵐ x ∂volume.restrict (Ioc u y), x ≠ y := by
          have : volume ({y} : Set ℝ) = 0 := Real.volume_singleton
          exact ae_restrict_of_ae (compl_mem_ae_iff.mpr this)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with x hx hxy
        dsimp only [g]
        exact (ite_eq_right_iff.mpr fun h ↦ (hxy (le_antisymm hx.2 h)).elim).symm
      have hi1 : IntegrableOn (fun x ↦ g x y) (Ioc u y) volume :=
        Integrable.congr (integrableOn_zero (μ := volume) (s := Ioc u y)) hzero_ae
      have hGy : Continuous (fun x ↦ G (x, y)) :=
        hG.comp (continuous_id.prodMk (continuous_const (y := y)))
      have hi2 : IntegrableOn (fun x ↦ g x y) (Ioc y v) volume :=
        ((hGy.continuousOn.integrableOn_compact (isCompact_Icc (a := y) (b := v))).mono_set
          Ioc_subset_Icc_self).congr_fun
            (fun x hx ↦ by dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.1.le h])
            measurableSet_Ioc
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
      have h0 : ∫ x in Ioc u y, g x y = 0 := by
        rw [← integral_congr_ae hzero_ae, integral_zero]
      rw [h0, zero_add]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.1.le h]
    rw [hL, hR, hswap]
  rcases le_total a b with hab | hba
  · exact hle hF hab
  · rw [intervalIntegral.integral_symm b a]
    have hL : -(∫ x in b..a, ∫ y in a..x, F (x, y)) = ∫ x in b..a, ∫ y in x..a, F (x, y) := by
      simp_rw [intervalIntegral.integral_symm _ a, intervalIntegral.integral_neg, neg_neg]
    have hR : (∫ y in a..b, ∫ x in y..b, F (x, y)) = ∫ y in b..a, ∫ x in b..y, F (x, y) := by
      rw [intervalIntegral.integral_symm b a]
      simp_rw [intervalIntegral.integral_symm b _, intervalIntegral.integral_neg, neg_neg]
    rw [hL, hR]
    exact (hle (hF.comp (continuous_snd.prodMk continuous_fst)) hba).symm

/-- If `H : ℝ × ℝ → ℝ` has everywhere partial derivatives `Hs, Ht : ℝ × ℝ → ℝ` that are both
`ContDiff ℝ k`, then `H` is `ContDiff ℝ (k + 1)` on `ℝ × ℝ`. -/
lemma contDiff_succ_of_partials {k : ℕ} {H Hs Ht : ℝ × ℝ → ℝ}
    (hHs : ContDiff ℝ (k : WithTop ℕ∞) Hs) (hHt : ContDiff ℝ (k : WithTop ℕ∞) Ht)
    (hd1 : ∀ s t : ℝ, HasDerivAt (fun x ↦ H (x, t)) (Hs (s, t)) s)
    (hd2 : ∀ s t : ℝ, HasDerivAt (fun y ↦ H (s, y)) (Ht (s, t)) t) :
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) H := by
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
    Hs p • ContinuousLinearMap.fst ℝ ℝ ℝ + Ht p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : ∀ p : ℝ × ℝ, HasFDerivAt H (L p) p := by
    intro ⟨s, t⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont1 := hHs.continuous.continuousAt (x := (s, t))
    have hcont2 := hHt.continuous.continuousAt (x := (s, t))
    rw [Metric.continuousAt_iff] at hcont1 hcont2
    obtain ⟨δ₁, hδ₁, hb₁⟩ := hcont1 (c / 2) (half_pos hc)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := hcont2 (c / 2) (half_pos hc)
    refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨h₁, h₂⟩ hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    have hh1 : |h₁| < min δ₁ δ₂ := (le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using hh)
    have hh2 : |h₂| < min δ₁ δ₂ := (le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using hh)
    have hmvt1 : ∃ c₁ : ℝ, |c₁ - s| ≤ |h₁| ∧
        H (s + h₁, t + h₂) - H (s, t + h₂) = Hs (c₁, t + h₂) * h₁ := by
      rcases lt_trichotomy h₁ 0 with hneg | rfl | hpos
      · obtain ⟨c₁, hc₁, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ H (x, t + h₂))
          (fun x ↦ Hs (x, t + h₂)) (by linarith : s + h₁ < s)
          (fun x _ ↦ (hd1 x (t + h₂)).continuousAt.continuousWithinAt)
          (fun x _ ↦ hd1 x (t + h₂))
        refine ⟨c₁, abs_le.mpr ⟨by linarith [hc₁.1, abs_of_neg hneg],
          by linarith [hc₁.2, abs_of_neg hneg]⟩, ?_⟩
        have hne : s - (s + h₁) ≠ 0 := by linarith
        have hmul := (div_eq_iff hne).mp hslope.symm
        linarith
      · exact ⟨s, by simp, by simp⟩
      · obtain ⟨c₁, hc₁, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ H (x, t + h₂))
          (fun x ↦ Hs (x, t + h₂)) (by linarith : s < s + h₁)
          (fun x _ ↦ (hd1 x (t + h₂)).continuousAt.continuousWithinAt)
          (fun x _ ↦ hd1 x (t + h₂))
        refine ⟨c₁, abs_le.mpr ⟨by linarith [hc₁.1, abs_of_pos hpos],
          by linarith [hc₁.2, abs_of_pos hpos]⟩, ?_⟩
        have hne : s + h₁ - s ≠ 0 := by linarith
        have hmul := (div_eq_iff hne).mp hslope.symm
        linarith
    have hmvt2 : ∃ c₂ : ℝ, |c₂ - t| ≤ |h₂| ∧ H (s, t + h₂) - H (s, t) = Ht (s, c₂) * h₂ := by
      rcases lt_trichotomy h₂ 0 with hneg | rfl | hpos
      · obtain ⟨c₂, hc₂, hslope⟩ := exists_hasDerivAt_eq_slope (fun y ↦ H (s, y))
          (fun y ↦ Ht (s, y)) (by linarith : t + h₂ < t)
          (fun y _ ↦ (hd2 s y).continuousAt.continuousWithinAt)
          (fun y _ ↦ hd2 s y)
        refine ⟨c₂, abs_le.mpr ⟨by linarith [hc₂.1, abs_of_neg hneg],
          by linarith [hc₂.2, abs_of_neg hneg]⟩, ?_⟩
        have hne : t - (t + h₂) ≠ 0 := by linarith
        have hmul := (div_eq_iff hne).mp hslope.symm
        linarith
      · exact ⟨t, by simp, by simp⟩
      · obtain ⟨c₂, hc₂, hslope⟩ := exists_hasDerivAt_eq_slope (fun y ↦ H (s, y))
          (fun y ↦ Ht (s, y)) (by linarith : t < t + h₂)
          (fun y _ ↦ (hd2 s y).continuousAt.continuousWithinAt)
          (fun y _ ↦ hd2 s y)
        refine ⟨c₂, abs_le.mpr ⟨by linarith [hc₂.1, abs_of_pos hpos],
          by linarith [hc₂.2, abs_of_pos hpos]⟩, ?_⟩
        have hne : t + h₂ - t ≠ 0 := by linarith
        have hmul := (div_eq_iff hne).mp hslope.symm
        linarith
    obtain ⟨c₁, hc₁, heq₁⟩ := hmvt1
    obtain ⟨c₂, hc₂, heq₂⟩ := hmvt2
    have hdist1 : dist (c₁, t + h₂) (s, t) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
      exact max_lt (hc₁.trans_lt (hh1.trans_le (min_le_left _ _)))
        (hh2.trans_le (min_le_left _ _))
    have hdist2 : dist (s, c₂) (s, t) < δ₂ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ₂ (hc₂.trans_lt (hh2.trans_le (min_le_right _ _)))
    have hdiff1 : |Hs (c₁, t + h₂) - Hs (s, t)| < c / 2 := by
      simpa [Real.dist_eq] using hb₁ hdist1
    have hdiff2 : |Ht (s, c₂) - Ht (s, t)| < c / 2 := by
      simpa [Real.dist_eq] using hb₂ hdist2
    have hrem : H ((s, t) + (h₁, h₂)) - H (s, t) - L (s, t) (h₁, h₂) =
        (Hs (c₁, t + h₂) - Hs (s, t)) * h₁ + (Ht (s, c₂) - Ht (s, t)) * h₂ := by
      change H (s + h₁, t + h₂) - H (s, t) - (Hs (s, t) * h₁ + Ht (s, t) * h₂) = _
      linarith
    rw [Real.norm_eq_abs, hrem]
    have h1_le : |h₁| ≤ ‖(h₁, h₂)‖ := by simp [Prod.norm_def]
    have h2_le : |h₂| ≤ ‖(h₁, h₂)‖ := by simp [Prod.norm_def]
    calc |(Hs (c₁, t + h₂) - Hs (s, t)) * h₁ + (Ht (s, c₂) - Ht (s, t)) * h₂|
        ≤ |(Hs (c₁, t + h₂) - Hs (s, t)) * h₁| + |(Ht (s, c₂) - Ht (s, t)) * h₂| := abs_add_le _ _
      _ = |Hs (c₁, t + h₂) - Hs (s, t)| * |h₁| + |Ht (s, c₂) - Ht (s, t)| * |h₂| := by
          rw [abs_mul, abs_mul]
      _ ≤ (c / 2) * ‖(h₁, h₂)‖ + (c / 2) * ‖(h₁, h₂)‖ :=
          add_le_add (mul_le_mul hdiff1.le h1_le (abs_nonneg _) (by positivity))
            (mul_le_mul hdiff2.le h2_le (abs_nonneg _) (by positivity))
      _ = c * ‖(h₁, h₂)‖ := by ring
  have hcast : (((k + 1 : ℕ) : WithTop ℕ∞)) = (k : WithTop ℕ∞) + 1 := by norm_cast
  rw [hcast, contDiff_succ_iff_fderiv]
  refine ⟨fun p ↦ (hfd p).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have hfeq : fderiv ℝ H = L := funext fun p ↦ (hfd p).fderiv
  rw [hfeq]
  exact (hHs.smul contDiff_const).add (hHt.smul contDiff_const)

/-- Leibniz differentiation of `s ↦ ∫ η in a..s, X (s, η) * v η` for `X ∈ C¹(ℝ × ℝ, ℝ)` and
merely continuous `v : ℝ → ℝ`, valid for all `a, s₀ : ℝ`. -/
lemma hasDerivAt_integral_upper_var {X : ℝ × ℝ → ℝ} {v : ℝ → ℝ} (hX : ContDiff ℝ 1 X)
    (hv : Continuous v) (a s₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ η in a..s, X (s, η) * v η)
      ((∫ η in a..s₀, deriv (fun z ↦ X (z, η)) s₀ * v η) + X (s₀, s₀) * v s₀) s₀ := by
  have hXd_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ X (z, p.2)) p.1) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ X p (1, 0)) :=
      (hX.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hcont.congr fun p ↦ ?_
    have hf := (hX.differentiable one_ne_zero p).hasFDerivAt
    have hpair : HasDerivAt (fun z : ℝ ↦ (z, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hf.comp_hasDerivAt p.1 hpair).deriv.symm
  have hX_deriv : ∀ s η : ℝ, HasDerivAt (fun z ↦ X (z, η)) (deriv (fun z ↦ X (z, η)) s) s := by
    intro s η
    have hpair : HasDerivAt (fun z : ℝ ↦ (z, η)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s η)
    exact ((hX.differentiable one_ne_zero (s, η)).hasFDerivAt.comp_hasDerivAt s
      hpair).differentiableAt.hasDerivAt
  have hfixed : HasDerivAt (fun s ↦ ∫ η in a..s₀, X (s, η) * v η)
      (∫ η in a..s₀, deriv (fun z ↦ X (z, η)) s₀ * v η) s₀ := by
    let K_box : Set (ℝ × ℝ) := Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ uIcc a s₀
    have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_uIcc
    obtain ⟨B, hB⟩ := (hK_comp.image_of_continuousOn
      ((hXd_cont.mul (hv.comp continuous_snd)).abs.continuousOn)).bddAbove
    have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
    have hXc : ∀ s : ℝ, Continuous (fun η ↦ X (s, η) * v η) := fun s ↦
      (hX.continuous.comp (continuous_const.prodMk continuous_id)).mul hv
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s η ↦ X (s, η) * v η) (F' := fun s η ↦ deriv (fun z ↦ X (z, η)) s * v η)
      (bound := fun _ ↦ max B 0) (a := a) (b := s₀) (x₀ := s₀) hball
      (Filter.Eventually.of_forall fun s ↦ (hXc s).aestronglyMeasurable)
      ((hXc s₀).intervalIntegrable a s₀)
      ((hXd_cont.comp (continuous_const.prodMk continuous_id)).mul hv).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η hη s hs ↦ by
        rw [Real.norm_eq_abs]
        have hs_mem : s ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          exact ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
        exact (hB ⟨(s, η), ⟨hs_mem, uIoc_subset_uIcc hη⟩, rfl⟩).trans (le_max_left _ _))
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun η _ s _ ↦ (hX_deriv s η).mul_const (v η))
    exact hmain.2
  have hXc₀ : Continuous (fun η ↦ X (s₀, η) * v η) :=
    (hX.continuous.comp (continuous_const.prodMk continuous_id)).mul hv
  have hftc : HasDerivAt (fun s ↦ ∫ η in a..s, X (s₀, η) * v η) (X (s₀, s₀) * v s₀) s₀ :=
    intervalIntegral.integral_hasDerivAt_right (hXc₀.intervalIntegrable a s₀)
      (hXc₀.stronglyMeasurableAtFilter volume (𝓝 s₀)) hXc₀.continuousAt
  have hrem : HasDerivAt (fun s ↦ ∫ η in s₀..s, (X (s, η) - X (s₀, η)) * v η) 0 s₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let K_box : Set (ℝ × ℝ) := Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)
    have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M1, hM1⟩ := (hK_comp.image_of_continuousOn hXd_cont.abs.continuousOn).bddAbove
    obtain ⟨M2, hM2⟩ := ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).image_of_continuousOn
      hv.abs.continuousOn).bddAbove
    set M : ℝ := max M1 0 * max M2 0 + 1
    have hM_pos : 0 < M := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨min 1 (c / M), lt_min zero_lt_one (div_pos hc hM_pos),
      fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [Real.norm_eq_abs] at hh ⊢
    have hh1 : |h| < 1 := hh.trans_le (min_le_left _ _)
    have hhc : |h| < c / M := hh.trans_le (min_le_right _ _)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun η ↦ (X (s₀ + h, η) - X (s₀, η)) * v η) (a := s₀) (b := s₀ + h)
      (C := M * |h|) fun η hη ↦ by
        have hη_mem : η ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
          have h1 := uIoc_subset_uIcc hη
          rw [Set.mem_uIcc] at h1
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            exact ⟨by linarith [(abs_lt.mp hh1).1], by linarith [(abs_lt.mp hh1).2]⟩
        rw [Real.norm_eq_abs, abs_mul]
        have hmvt := (convex_Icc (s₀ - 1) (s₀ + 1)).norm_image_sub_le_of_norm_deriv_le
          (C := max M1 0) (x := s₀) (y := s₀ + h)
          (fun z _ ↦ (hX_deriv z η).differentiableAt)
          (fun z hz ↦ by
            rw [Real.norm_eq_abs]; exact (hM1 ⟨(z, η), ⟨hz, hη_mem⟩, rfl⟩).trans (le_max_left _ _))
          ⟨by linarith, by linarith⟩
          ⟨by linarith [(abs_lt.mp hh1).1], by linarith [(abs_lt.mp hh1).2]⟩
        simp only [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
        have hv_bd : |v η| ≤ max M2 0 := (hM2 ⟨η, hη_mem, rfl⟩).trans (le_max_left _ _)
        calc |X (s₀ + h, η) - X (s₀, η)| * |v η|
            ≤ (max M1 0 * |h|) * max M2 0 :=
              mul_le_mul hmvt hv_bd (abs_nonneg _) (mul_nonneg (le_max_right _ _) (abs_nonneg _))
          _ = (max M1 0 * max M2 0) * |h| := by ring
          _ ≤ M * |h| := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (abs_nonneg _)
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hbd
    calc |∫ η in s₀..s₀ + h, (X (s₀ + h, η) - X (s₀, η)) * v η|
        ≤ M * |h| * |h| := hbd
      _ ≤ M * (c / M) * |h| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhc.le hM_pos.le) (abs_nonneg _)
      _ = c * |h| := by rw [mul_div_cancel₀ _ hM_pos.ne']
  have hsum := ((hfixed.add hftc).sub
    (hasDerivAt_const s₀ (∫ η in a..s₀, X (s₀, η) * v η))).add hrem
  simp only [sub_zero, add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  have hi1 : IntervalIntegrable (fun η ↦ X (s, η) * v η) volume a s₀ :=
    ((hX.continuous.comp (continuous_const.prodMk continuous_id)).mul hv).intervalIntegrable a s₀
  have hi2 : IntervalIntegrable (fun η ↦ X (s, η) * v η) volume s₀ s :=
    ((hX.continuous.comp (continuous_const.prodMk continuous_id)).mul hv).intervalIntegrable s₀ s
  have hi3 : IntervalIntegrable (fun η ↦ X (s₀, η) * v η) volume a s₀ :=
    ((hX.continuous.comp (continuous_const.prodMk continuous_id)).mul hv).intervalIntegrable a s₀
  have hi4 : IntervalIntegrable (fun η ↦ X (s₀, η) * v η) volume s₀ s :=
    ((hX.continuous.comp (continuous_const.prodMk continuous_id)).mul hv).intervalIntegrable s₀ s
  have hsub : ∫ η in s₀..s, (X (s, η) - X (s₀, η)) * v η =
      (∫ η in s₀..s, X (s, η) * v η) - ∫ η in s₀..s, X (s₀, η) * v η := by
    rw [← intervalIntegral.integral_sub hi2 hi4]
    exact intervalIntegral.integral_congr fun η _ ↦ by ring
  rw [← integral_add_adjacent_intervals hi1 hi2, ← integral_add_adjacent_intervals hi3 hi4, hsub]
  ring

/-- Leibniz differentiation of `s ↦ ∫ η in s..b, X (s, η) * v η` for `X ∈ C¹(ℝ × ℝ, ℝ)` and
merely continuous `v : ℝ → ℝ`, valid for all `b, s₀ : ℝ`. -/
lemma hasDerivAt_integral_lower_var {X : ℝ × ℝ → ℝ} {v : ℝ → ℝ} (hX : ContDiff ℝ 1 X)
    (hv : Continuous v) (b s₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ η in s..b, X (s, η) * v η)
      ((∫ η in s₀..b, deriv (fun z ↦ X (z, η)) s₀ * v η) - X (s₀, s₀) * v s₀) s₀ := by
  have h := (hasDerivAt_integral_upper_var hX hv b s₀).neg
  have heq : (fun s ↦ ∫ η in s..b, X (s, η) * v η) = (-fun s ↦ ∫ η in b..s, X (s, η) * v η) :=
    funext fun s ↦ intervalIntegral.integral_symm b s
  rw [heq]
  convert h using 1
  rw [intervalIntegral.integral_symm b s₀]; ring

/-! ### 2. Formal Branch Convolution and Green's-Kernel Algebra -/

/-- Lower-triangle convolution branch `(X ⊙₁ Y)(s, t)` defined globally on `ℝ × ℝ`. -/
def branchCompLower (X₁ X₂ Y₁ Y₂ : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  (∫ η in (0 : ℝ)..t, X₁ s η * Y₂ η t) +
  (∫ η in t..s, X₁ s η * Y₁ η t) +
  (∫ η in s..1, X₂ s η * Y₁ η t)

/-- Upper-triangle convolution branch `(X ⊙₂ Y)(s, t)` defined globally on `ℝ × ℝ`. -/
def branchCompUpper (X₁ X₂ Y₁ Y₂ : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  (∫ η in (0 : ℝ)..s, X₁ s η * Y₂ η t) +
  (∫ η in s..t, X₂ s η * Y₂ η t) +
  (∫ η in t..1, X₂ s η * Y₁ η t)

/-- Exact transpose duality between `branchCompLower` and `branchCompUpper`. -/
lemma branchCompLower_eq_upper_transpose (X₁ X₂ Y₁ Y₂ : ℝ → ℝ → ℝ) (s t : ℝ) :
    branchCompLower X₁ X₂ Y₁ Y₂ s t =
      branchCompUpper (fun a b ↦ Y₂ b a) (fun a b ↦ Y₁ b a)
        (fun a b ↦ X₂ b a) (fun a b ↦ X₁ b a) t s := by
  simp only [branchCompLower, branchCompUpper, mul_comm]

/-- Exact transpose duality between `branchCompUpper` and `branchCompLower`. -/
lemma branchCompUpper_eq_lower_transpose (X₁ X₂ Y₁ Y₂ : ℝ → ℝ → ℝ) (s t : ℝ) :
    branchCompUpper X₁ X₂ Y₁ Y₂ s t =
      branchCompLower (fun a b ↦ Y₂ b a) (fun a b ↦ Y₁ b a)
        (fun a b ↦ X₂ b a) (fun a b ↦ X₁ b a) t s := by
  simp only [branchCompLower, branchCompUpper, mul_comm]

/-- `C^k` preservation for `branchCompLower`. -/
lemma contDiff_branchCompLower {k : ℕ} {X₁ X₂ Y₁ Y₂ : ℝ → ℝ → ℝ}
    (hX₁ : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ X₁ p.1 p.2))
    (hX₂ : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ X₂ p.1 p.2))
    (hY₁ : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Y₁ p.1 p.2))
    (hY₂ : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Y₂ p.1 p.2)) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ branchCompLower X₁ X₂ Y₁ Y₂ p.1 p.2) := by
  have h1 := contDiff_parametric_intervalIntegral_var (k := k)
    (F := fun q : ℝ × ℝ × ℝ ↦ X₁ q.1 q.2.2 * Y₂ q.2.2 q.2.1)
    (a := fun _ ↦ (0 : ℝ)) (b := fun p ↦ p.2)
    ((hX₁.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).mul
      (hY₂.comp ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))))
    contDiff_const contDiff_snd
  have h2 := contDiff_parametric_intervalIntegral_var (k := k)
    (F := fun q : ℝ × ℝ × ℝ ↦ X₁ q.1 q.2.2 * Y₁ q.2.2 q.2.1)
    (a := fun p ↦ p.2) (b := fun p ↦ p.1)
    ((hX₁.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).mul
      (hY₁.comp ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))))
    contDiff_snd contDiff_fst
  have h3 := contDiff_parametric_intervalIntegral_var (k := k)
    (F := fun q : ℝ × ℝ × ℝ ↦ X₂ q.1 q.2.2 * Y₁ q.2.2 q.2.1)
    (a := fun p ↦ p.1) (b := fun _ ↦ (1 : ℝ))
    ((hX₂.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).mul
      (hY₁.comp ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))))
    contDiff_fst contDiff_const
  exact (h1.add h2).add h3

/-- `C^k` preservation for `branchCompUpper`. -/
lemma contDiff_branchCompUpper {k : ℕ} {X₁ X₂ Y₁ Y₂ : ℝ → ℝ → ℝ}
    (hX₁ : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ X₁ p.1 p.2))
    (hX₂ : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ X₂ p.1 p.2))
    (hY₁ : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Y₁ p.1 p.2))
    (hY₂ : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ Y₂ p.1 p.2)) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ branchCompUpper X₁ X₂ Y₁ Y₂ p.1 p.2) := by
  have hswap : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have h := contDiff_branchCompLower (k := k)
    (X₁ := fun a b ↦ Y₂ b a) (X₂ := fun a b ↦ Y₁ b a)
    (Y₁ := fun a b ↦ X₂ b a) (Y₂ := fun a b ↦ X₁ b a)
    (hY₂.comp hswap) (hY₁.comp hswap) (hX₂.comp hswap) (hX₁.comp hswap)
  have heq : (fun p : ℝ × ℝ ↦ branchCompUpper X₁ X₂ Y₁ Y₂ p.1 p.2) =
      (fun p : ℝ × ℝ ↦ branchCompLower (fun a b ↦ Y₂ b a) (fun a b ↦ Y₁ b a)
        (fun a b ↦ X₂ b a) (fun a b ↦ X₁ b a) p.1 p.2) ∘ fun p ↦ (p.2, p.1) :=
    funext fun p ↦ branchCompUpper_eq_lower_transpose X₁ X₂ Y₁ Y₂ p.1 p.2
  rw [heq]; exact h.comp hswap

/-- First `s`-partial derivative formula for `branchCompLower` when `X₁, X₂ ∈ C¹` and
`Y₁, Y₂ ∈ C⁰`. -/
lemma hasDerivAt_s_branchCompLower {X₁ X₂ Y₁ Y₂ : ℝ → ℝ → ℝ}
    (hX₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X₁ p.1 p.2))
    (hX₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X₂ p.1 p.2))
    (hY₁ : Continuous (fun p : ℝ × ℝ ↦ Y₁ p.1 p.2))
    (hY₂ : Continuous (fun p : ℝ × ℝ ↦ Y₂ p.1 p.2)) (s t : ℝ) :
    HasDerivAt (fun x ↦ branchCompLower X₁ X₂ Y₁ Y₂ x t)
      (branchCompLower (fun x η ↦ deriv (fun z ↦ X₁ z η) x)
        (fun x η ↦ deriv (fun z ↦ X₂ z η) x) Y₁ Y₂ s t + (X₁ s s - X₂ s s) * Y₁ s t) s := by
  have hY₁_t : Continuous (fun η ↦ Y₁ η t) := hY₁.comp (continuous_id.prodMk continuous_const)
  have hY₂_t : Continuous (fun η ↦ Y₂ η t) := hY₂.comp (continuous_id.prodMk continuous_const)
  have hd1 : HasDerivAt (fun x ↦ ∫ η in (0 : ℝ)..t, X₁ x η * Y₂ η t)
      (∫ η in (0 : ℝ)..t, deriv (fun z ↦ X₁ z η) s * Y₂ η t) s := by
    have hX₁d : Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ X₁ z p.2) p.1) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ X₁ q.1 q.2) p (1, 0)) :=
        (hX₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
      refine hc.congr fun p ↦ ?_
      have hpair : HasDerivAt (fun z : ℝ ↦ (z, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hX₁.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 hpair).deriv.symm
    obtain ⟨B, hB⟩ :=
      (((isCompact_Icc (a := s - 1) (b := s + 1)).prod isCompact_uIcc).image_of_continuousOn
        ((hX₁d.mul (hY₂_t.comp continuous_snd)).abs.continuousOn)).bddAbove
    have hX₁_c : ∀ x : ℝ, Continuous (fun η ↦ X₁ x η * Y₂ η t) := fun x ↦
      (hX₁.continuous.comp (continuous_const.prodMk continuous_id)).mul hY₂_t
    have hm := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x η ↦ X₁ x η * Y₂ η t) (F' := fun x η ↦ deriv (fun z ↦ X₁ z η) x * Y₂ η t)
      (bound := fun _ ↦ max B 0) (a := (0 : ℝ)) (b := t) (x₀ := s)
      (Metric.ball_mem_nhds s zero_lt_one)
      (Filter.Eventually.of_forall fun x ↦ (hX₁_c x).aestronglyMeasurable)
      ((hX₁_c s).intervalIntegrable 0 t)
      ((hX₁d.comp (continuous_const.prodMk continuous_id)).mul hY₂_t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η hη x hx ↦ by
        rw [Real.norm_eq_abs]; rw [Metric.mem_ball, Real.dist_eq] at hx
        exact (hB ⟨(x, η), ⟨⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩,
          uIoc_subset_uIcc hη⟩, rfl⟩).trans (le_max_left _ _))
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun η _ x _ ↦ by
        have hpair : HasDerivAt (fun z : ℝ ↦ (z, η)) ((1 : ℝ), (0 : ℝ)) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x η)
        exact (((hX₁.differentiable one_ne_zero (x, η)).hasFDerivAt.comp_hasDerivAt x
          hpair).differentiableAt.hasDerivAt).mul_const _)
    exact hm.2
  have hd2 := hasDerivAt_integral_upper_var hX₁ hY₁_t t s
  have hd3 := hasDerivAt_integral_lower_var hX₂ hY₁_t 1 s
  have hsum := (hd1.add hd2).add hd3
  have hval : (∫ η in (0 : ℝ)..t, deriv (fun z ↦ X₁ z η) s * Y₂ η t) +
        ((∫ η in t..s, deriv (fun z ↦ X₁ z η) s * Y₁ η t) + X₁ s s * Y₁ s t) +
      ((∫ η in s..1, deriv (fun z ↦ X₂ z η) s * Y₁ η t) - X₂ s s * Y₁ s t) =
      branchCompLower (fun x η ↦ deriv (fun z ↦ X₁ z η) x)
        (fun x η ↦ deriv (fun z ↦ X₂ z η) x) Y₁ Y₂ s t + (X₁ s s - X₂ s s) * Y₁ s t := by
    dsimp only [branchCompLower]; ring
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [branchCompLower, Pi.add_apply])

/-- First `s`-partial derivative formula for `branchCompUpper` when `X₁, X₂ ∈ C¹` and
`Y₁, Y₂ ∈ C⁰`. -/
lemma hasDerivAt_s_branchCompUpper {X₁ X₂ Y₁ Y₂ : ℝ → ℝ → ℝ}
    (hX₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X₁ p.1 p.2))
    (hX₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X₂ p.1 p.2))
    (hY₁ : Continuous (fun p : ℝ × ℝ ↦ Y₁ p.1 p.2))
    (hY₂ : Continuous (fun p : ℝ × ℝ ↦ Y₂ p.1 p.2)) (s t : ℝ) :
    HasDerivAt (fun x ↦ branchCompUpper X₁ X₂ Y₁ Y₂ x t)
      (branchCompUpper (fun x η ↦ deriv (fun z ↦ X₁ z η) x)
        (fun x η ↦ deriv (fun z ↦ X₂ z η) x) Y₁ Y₂ s t + (X₁ s s - X₂ s s) * Y₂ s t) s := by
  have hY₁_t : Continuous (fun η ↦ Y₁ η t) := hY₁.comp (continuous_id.prodMk continuous_const)
  have hY₂_t : Continuous (fun η ↦ Y₂ η t) := hY₂.comp (continuous_id.prodMk continuous_const)
  have hd1 := hasDerivAt_integral_upper_var hX₁ hY₂_t 0 s
  have hd2 := hasDerivAt_integral_lower_var hX₂ hY₂_t t s
  have hd3 : HasDerivAt (fun x ↦ ∫ η in t..1, X₂ x η * Y₁ η t)
      (∫ η in t..1, deriv (fun z ↦ X₂ z η) s * Y₁ η t) s := by
    have hX₂d : Continuous (fun p : ℝ × ℝ ↦ deriv (fun z ↦ X₂ z p.2) p.1) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ X₂ q.1 q.2) p (1, 0)) :=
        (hX₂.continuous_fderiv one_ne_zero).clm_apply continuous_const
      refine hc.congr fun p ↦ ?_
      have hpair : HasDerivAt (fun z : ℝ ↦ (z, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hX₂.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 hpair).deriv.symm
    obtain ⟨B, hB⟩ :=
      (((isCompact_Icc (a := s - 1) (b := s + 1)).prod isCompact_uIcc).image_of_continuousOn
        ((hX₂d.mul (hY₁_t.comp continuous_snd)).abs.continuousOn)).bddAbove
    have hX₂_c : ∀ x : ℝ, Continuous (fun η ↦ X₂ x η * Y₁ η t) := fun x ↦
      (hX₂.continuous.comp (continuous_const.prodMk continuous_id)).mul hY₁_t
    have hm := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x η ↦ X₂ x η * Y₁ η t) (F' := fun x η ↦ deriv (fun z ↦ X₂ z η) x * Y₁ η t)
      (bound := fun _ ↦ max B 0) (a := t) (b := (1 : ℝ)) (x₀ := s)
      (Metric.ball_mem_nhds s zero_lt_one)
      (Filter.Eventually.of_forall fun x ↦ (hX₂_c x).aestronglyMeasurable)
      ((hX₂_c s).intervalIntegrable t 1)
      ((hX₂d.comp (continuous_const.prodMk continuous_id)).mul hY₁_t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η hη x hx ↦ by
        rw [Real.norm_eq_abs]; rw [Metric.mem_ball, Real.dist_eq] at hx
        exact (hB ⟨(x, η), ⟨⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩,
          uIoc_subset_uIcc hη⟩, rfl⟩).trans (le_max_left _ _))
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun η _ x _ ↦ by
        have hpair : HasDerivAt (fun z : ℝ ↦ (z, η)) ((1 : ℝ), (0 : ℝ)) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x η)
        exact (((hX₂.differentiable one_ne_zero (x, η)).hasFDerivAt.comp_hasDerivAt x
          hpair).differentiableAt.hasDerivAt).mul_const _)
    exact hm.2
  have hsum := (hd1.add hd2).add hd3
  have hval : ((∫ η in (0 : ℝ)..s, deriv (fun z ↦ X₁ z η) s * Y₂ η t) + X₁ s s * Y₂ s t) +
        ((∫ η in s..t, deriv (fun z ↦ X₂ z η) s * Y₂ η t) - X₂ s s * Y₂ s t) +
      (∫ η in t..1, deriv (fun z ↦ X₂ z η) s * Y₁ η t) =
      branchCompUpper (fun x η ↦ deriv (fun z ↦ X₁ z η) x)
        (fun x η ↦ deriv (fun z ↦ X₂ z η) x) Y₁ Y₂ s t + (X₁ s s - X₂ s s) * Y₂ s t := by
    dsimp only [branchCompUpper]; ring
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [branchCompUpper, Pi.add_apply])

/-- **Formal associativity of `branchCompLower`** on all of `ℝ × ℝ` for continuous branches. -/
lemma branchCompLower_assoc {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : ℝ → ℝ → ℝ}
    (hX₁ : Continuous (fun p : ℝ × ℝ ↦ X₁ p.1 p.2))
    (hX₂ : Continuous (fun p : ℝ × ℝ ↦ X₂ p.1 p.2))
    (hY₁ : Continuous (fun p : ℝ × ℝ ↦ Y₁ p.1 p.2))
    (hY₂ : Continuous (fun p : ℝ × ℝ ↦ Y₂ p.1 p.2))
    (hZ₁ : Continuous (fun p : ℝ × ℝ ↦ Z₁ p.1 p.2))
    (hZ₂ : Continuous (fun p : ℝ × ℝ ↦ Z₂ p.1 p.2)) (s t : ℝ) :
    branchCompLower (branchCompLower X₁ X₂ Y₁ Y₂) (branchCompUpper X₁ X₂ Y₁ Y₂) Z₁ Z₂ s t =
    branchCompLower X₁ X₂ (branchCompLower Y₁ Y₂ Z₁ Z₂) (branchCompUpper Y₁ Y₂ Z₁ Z₂) s t := by
  have hcont3 : ∀ (A B C : ℝ → ℝ → ℝ),
      Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ B p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ C p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ A s p.1 * B p.1 p.2 * C p.2 t) := fun A B C hA hB hC ↦
    ((hA.comp (continuous_const.prodMk continuous_fst)).mul hB).mul
      (hC.comp (continuous_snd.prodMk continuous_const))
  have hint_inner : ∀ (A B C : ℝ → ℝ → ℝ),
      Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ B p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ C p.1 p.2) →
      ∀ (a b : ℝ → ℝ), Continuous a → Continuous b →
      Continuous (fun ξ : ℝ ↦ (∫ η in a ξ..b ξ, A s η * B η ξ) * C ξ t) := by
    intro A B C hA hB hC a b ha hb
    have h1 : ContDiff ℝ (0 : WithTop ℕ∞)
        (fun p : ℝ × ℝ ↦ ∫ η in a p.2..b p.2, A p.1 η * B η p.2) :=
      contDiff_parametric_intervalIntegral_var (k := 0)
        (F := fun q : ℝ × ℝ × ℝ ↦ A q.1 q.2.2 * B q.2.2 q.2.1)
        (a := fun p ↦ a p.2) (b := fun p ↦ b p.2)
        (contDiff_zero.mpr
          ((hA.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).mul
            (hB.comp ((continuous_snd.comp continuous_snd).prodMk
              (continuous_fst.comp continuous_snd)))))
        (contDiff_zero.mpr (ha.comp continuous_snd))
        (contDiff_zero.mpr (hb.comp continuous_snd))
    exact (h1.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hC.comp (continuous_id.prodMk continuous_const))
  have hint_outer : ∀ (A B C : ℝ → ℝ → ℝ),
      Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ B p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ C p.1 p.2) →
      ∀ (a b : ℝ → ℝ), Continuous a → Continuous b →
      Continuous (fun η : ℝ ↦ A s η * ∫ ξ in a η..b η, B η ξ * C ξ t) := by
    intro A B C hA hB hC a b ha hb
    have h1 : ContDiff ℝ (0 : WithTop ℕ∞)
        (fun p : ℝ × ℝ ↦ ∫ ξ in a p.1..b p.1, B p.1 ξ * C ξ p.2) :=
      contDiff_parametric_intervalIntegral_var (k := 0)
        (F := fun q : ℝ × ℝ × ℝ ↦ B q.1 q.2.2 * C q.2.2 q.2.1)
        (a := fun p ↦ a p.1) (b := fun p ↦ b p.1)
        (contDiff_zero.mpr
          ((hB.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).mul
            (hC.comp ((continuous_snd.comp continuous_snd).prodMk
              (continuous_fst.comp continuous_snd)))))
        (contDiff_zero.mpr (ha.comp continuous_fst))
        (contDiff_zero.mpr (hb.comp continuous_fst))
    exact (hA.comp (continuous_const.prodMk continuous_id)).mul
      (h1.continuous.comp (continuous_id.prodMk continuous_const))
  have hsplit3 : ∀ {f g h : ℝ → ℝ} {u v : ℝ},
      Continuous f → Continuous g → Continuous h →
      ∫ x in u..v, (f x + g x) + h x =
        (∫ x in u..v, f x) + (∫ x in u..v, g x) + ∫ x in u..v, h x := fun hf hg hh ↦ by
    rw [intervalIntegral.integral_add ((hf.intervalIntegrable _ _).add (hg.intervalIntegrable _ _))
        (hh.intervalIntegrable _ _),
      intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hLHS :
      branchCompLower (branchCompLower X₁ X₂ Y₁ Y₂) (branchCompUpper X₁ X₂ Y₁ Y₂) Z₁ Z₂ s t =
      (∫ ξ in (0 : ℝ)..t, ∫ η in (0 : ℝ)..ξ, X₁ s η * Y₂ η ξ * Z₂ ξ t) +
      (∫ ξ in (0 : ℝ)..t, ∫ η in ξ..s, X₁ s η * Y₁ η ξ * Z₂ ξ t) +
      (∫ ξ in (0 : ℝ)..t, ∫ η in s..1, X₂ s η * Y₁ η ξ * Z₂ ξ t) +
      (∫ ξ in t..s, ∫ η in (0 : ℝ)..ξ, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
      (∫ ξ in t..s, ∫ η in ξ..s, X₁ s η * Y₁ η ξ * Z₁ ξ t) +
      (∫ ξ in t..s, ∫ η in s..1, X₂ s η * Y₁ η ξ * Z₁ ξ t) +
      (∫ ξ in s..1, ∫ η in (0 : ℝ)..s, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
      (∫ ξ in s..1, ∫ η in s..ξ, X₂ s η * Y₂ η ξ * Z₁ ξ t) +
      (∫ ξ in s..1, ∫ η in ξ..1, X₂ s η * Y₁ η ξ * Z₁ ξ t) := by
    dsimp only [branchCompLower, branchCompUpper]
    simp_rw [add_mul]
    rw [hsplit3
        (hint_inner X₁ Y₂ Z₂ hX₁ hY₂ hZ₂ (fun _ ↦ 0) (fun x ↦ x) continuous_const continuous_id)
        (hint_inner X₁ Y₁ Z₂ hX₁ hY₁ hZ₂ (fun x ↦ x) (fun _ ↦ s) continuous_id continuous_const)
        (hint_inner X₂ Y₁ Z₂ hX₂ hY₁ hZ₂ (fun _ ↦ s) (fun _ ↦ 1) continuous_const continuous_const),
      hsplit3
        (hint_inner X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ 0) (fun x ↦ x) continuous_const continuous_id)
        (hint_inner X₁ Y₁ Z₁ hX₁ hY₁ hZ₁ (fun x ↦ x) (fun _ ↦ s) continuous_id continuous_const)
        (hint_inner X₂ Y₁ Z₁ hX₂ hY₁ hZ₁ (fun _ ↦ s) (fun _ ↦ 1) continuous_const continuous_const),
      hsplit3
        (hint_inner X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ 0) (fun _ ↦ s) continuous_const continuous_const)
        (hint_inner X₂ Y₂ Z₁ hX₂ hY₂ hZ₁ (fun _ ↦ s) (fun x ↦ x) continuous_const continuous_id)
        (hint_inner X₂ Y₁ Z₁ hX₂ hY₁ hZ₁ (fun x ↦ x) (fun _ ↦ 1) continuous_id continuous_const)]
    simp_rw [← intervalIntegral.integral_mul_const]
    ring
  have hRHS :
      branchCompLower X₁ X₂ (branchCompLower Y₁ Y₂ Z₁ Z₂) (branchCompUpper Y₁ Y₂ Z₁ Z₂) s t =
      (∫ η in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..η, X₁ s η * Y₁ η ξ * Z₂ ξ t) +
      (∫ η in (0 : ℝ)..t, ∫ ξ in η..t, X₁ s η * Y₂ η ξ * Z₂ ξ t) +
      (∫ η in (0 : ℝ)..t, ∫ ξ in t..1, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
      (∫ η in t..s, ∫ ξ in (0 : ℝ)..t, X₁ s η * Y₁ η ξ * Z₂ ξ t) +
      (∫ η in t..s, ∫ ξ in t..η, X₁ s η * Y₁ η ξ * Z₁ ξ t) +
      (∫ η in t..s, ∫ ξ in η..1, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
      (∫ η in s..1, ∫ ξ in (0 : ℝ)..t, X₂ s η * Y₁ η ξ * Z₂ ξ t) +
      (∫ η in s..1, ∫ ξ in t..η, X₂ s η * Y₁ η ξ * Z₁ ξ t) +
      (∫ η in s..1, ∫ ξ in η..1, X₂ s η * Y₂ η ξ * Z₁ ξ t) := by
    dsimp only [branchCompLower, branchCompUpper]
    simp_rw [mul_add]
    rw [hsplit3
        (hint_outer X₁ Y₁ Z₂ hX₁ hY₁ hZ₂ (fun _ ↦ 0) (fun x ↦ x) continuous_const continuous_id)
        (hint_outer X₁ Y₂ Z₂ hX₁ hY₂ hZ₂ (fun x ↦ x) (fun _ ↦ t) continuous_id continuous_const)
        (hint_outer X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ t) (fun _ ↦ 1) continuous_const continuous_const),
      hsplit3
        (hint_outer X₁ Y₁ Z₂ hX₁ hY₁ hZ₂ (fun _ ↦ 0) (fun _ ↦ t) continuous_const continuous_const)
        (hint_outer X₁ Y₁ Z₁ hX₁ hY₁ hZ₁ (fun _ ↦ t) (fun x ↦ x) continuous_const continuous_id)
        (hint_outer X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun x ↦ x) (fun _ ↦ 1) continuous_id continuous_const),
      hsplit3
        (hint_outer X₂ Y₁ Z₂ hX₂ hY₁ hZ₂ (fun _ ↦ 0) (fun _ ↦ t) continuous_const continuous_const)
        (hint_outer X₂ Y₁ Z₁ hX₂ hY₁ hZ₁ (fun _ ↦ t) (fun x ↦ x) continuous_const continuous_id)
        (hint_outer X₂ Y₂ Z₁ hX₂ hY₂ hZ₁ (fun x ↦ x) (fun _ ↦ 1) continuous_id continuous_const)]
    simp_rw [← intervalIntegral.integral_const_mul, mul_assoc]
    ring
  have hsw : Continuous (fun p : ℝ × ℝ ↦ (p.2, p.1)) := continuous_snd.prodMk continuous_fst
  have hcont3_sw : ∀ (A B C : ℝ → ℝ → ℝ),
      Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ B p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ C p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ A s p.2 * B p.2 p.1 * C p.1 t) := fun A B C hA hB hC ↦
    (hcont3 A B C hA hB hC).comp hsw
  have hm1 : (∫ ξ in (0 : ℝ)..t, ∫ η in (0 : ℝ)..ξ, X₁ s η * Y₂ η ξ * Z₂ ξ t) =
      ∫ η in (0 : ℝ)..t, ∫ ξ in η..t, X₁ s η * Y₂ η ξ * Z₂ ξ t :=
    intervalIntegral_triangle_swap (hcont3_sw X₁ Y₂ Z₂ hX₁ hY₂ hZ₂) 0 t
  have hm2 : (∫ ξ in (0 : ℝ)..t, ∫ η in ξ..s, X₁ s η * Y₁ η ξ * Z₂ ξ t) =
      (∫ η in (0 : ℝ)..t, ∫ ξ in (0 : ℝ)..η, X₁ s η * Y₁ η ξ * Z₂ ξ t) +
      (∫ η in t..s, ∫ ξ in (0 : ℝ)..t, X₁ s η * Y₁ η ξ * Z₂ ξ t) := by
    have hsp : ∀ ξ : ℝ, (∫ η in ξ..s, X₁ s η * Y₁ η ξ * Z₂ ξ t) =
        (∫ η in ξ..t, X₁ s η * Y₁ η ξ * Z₂ ξ t) + ∫ η in t..s, X₁ s η * Y₁ η ξ * Z₂ ξ t :=
      fun ξ ↦ (integral_add_adjacent_intervals
        (((hcont3 X₁ Y₁ Z₂ hX₁ hY₁ hZ₂).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        (((hcont3 X₁ Y₁ Z₂ hX₁ hY₁ hZ₂).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
    simp_rw [hsp]
    have hiA : IntervalIntegrable (fun ξ ↦ ∫ η in ξ..t, X₁ s η * Y₁ η ξ * Z₂ ξ t) volume 0 t := by
      have hc := hint_inner X₁ Y₁ Z₂ hX₁ hY₁ hZ₂ (fun x ↦ x) (fun _ ↦ t)
        continuous_id continuous_const
      refine (hc.intervalIntegrable 0 t).congr fun ξ _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
    have hiB : IntervalIntegrable (fun ξ ↦ ∫ η in t..s, X₁ s η * Y₁ η ξ * Z₂ ξ t) volume 0 t := by
      have hc := hint_inner X₁ Y₁ Z₂ hX₁ hY₁ hZ₂ (fun _ ↦ t) (fun _ ↦ s)
        continuous_const continuous_const
      refine (hc.intervalIntegrable 0 t).congr fun ξ _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_add hiA hiB,
      ← intervalIntegral_triangle_swap (hcont3 X₁ Y₁ Z₂ hX₁ hY₁ hZ₂) 0 t,
      intervalIntegral_swap_continuous (hcont3_sw X₁ Y₁ Z₂ hX₁ hY₁ hZ₂) 0 t t s]
  have hm3 : (∫ ξ in (0 : ℝ)..t, ∫ η in s..1, X₂ s η * Y₁ η ξ * Z₂ ξ t) =
      ∫ η in s..1, ∫ ξ in (0 : ℝ)..t, X₂ s η * Y₁ η ξ * Z₂ ξ t :=
    intervalIntegral_swap_continuous (hcont3_sw X₂ Y₁ Z₂ hX₂ hY₁ hZ₂) 0 t s 1
  have hm4 : (∫ ξ in t..s, ∫ η in (0 : ℝ)..ξ, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
      (∫ ξ in s..1, ∫ η in (0 : ℝ)..s, X₁ s η * Y₂ η ξ * Z₁ ξ t) =
      (∫ η in (0 : ℝ)..t, ∫ ξ in t..1, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
      (∫ η in t..s, ∫ ξ in η..1, X₁ s η * Y₂ η ξ * Z₁ ξ t) := by
    have hspL : ∀ ξ : ℝ, (∫ η in (0 : ℝ)..ξ, X₁ s η * Y₂ η ξ * Z₁ ξ t) =
        (∫ η in (0 : ℝ)..t, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
        (∫ η in t..ξ, X₁ s η * Y₂ η ξ * Z₁ ξ t) := fun ξ ↦
      (integral_add_adjacent_intervals
        (((hcont3 X₁ Y₂ Z₁ hX₁ hY₂ hZ₁).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        (((hcont3 X₁ Y₂ Z₁ hX₁ hY₂ hZ₁).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
    have hspL2 : ∀ ξ : ℝ, (∫ η in (0 : ℝ)..s, X₁ s η * Y₂ η ξ * Z₁ ξ t) =
        (∫ η in (0 : ℝ)..t, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
        (∫ η in t..s, X₁ s η * Y₂ η ξ * Z₁ ξ t) := fun ξ ↦
      (integral_add_adjacent_intervals
        (((hcont3 X₁ Y₂ Z₁ hX₁ hY₂ hZ₁).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        (((hcont3 X₁ Y₂ Z₁ hX₁ hY₂ hZ₁).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
    have hi_0t_ts :
        IntervalIntegrable (fun ξ ↦ ∫ η in (0 : ℝ)..t, X₁ s η * Y₂ η ξ * Z₁ ξ t) volume t s := by
      refine ((hint_inner X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ 0) (fun _ ↦ t) continuous_const
        continuous_const).intervalIntegrable t s).congr fun ξ _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
    have hi_tξ_ts :
        IntervalIntegrable (fun ξ ↦ ∫ η in t..ξ, X₁ s η * Y₂ η ξ * Z₁ ξ t) volume t s := by
      refine ((hint_inner X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ t) (fun x ↦ x) continuous_const
        continuous_id).intervalIntegrable t s).congr fun ξ _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
    have hi_0t_s1 :
        IntervalIntegrable (fun ξ ↦ ∫ η in (0 : ℝ)..t, X₁ s η * Y₂ η ξ * Z₁ ξ t) volume s 1 := by
      refine ((hint_inner X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ 0) (fun _ ↦ t) continuous_const
        continuous_const).intervalIntegrable s 1).congr fun ξ _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
    have hi_ts_s1 :
        IntervalIntegrable (fun ξ ↦ ∫ η in t..s, X₁ s η * Y₂ η ξ * Z₁ ξ t) volume s 1 := by
      refine ((hint_inner X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ t) (fun _ ↦ s) continuous_const
        continuous_const).intervalIntegrable s 1).congr fun ξ _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
    simp_rw [hspL, hspL2]
    rw [intervalIntegral.integral_add hi_0t_ts hi_tξ_ts,
      intervalIntegral.integral_add hi_0t_s1 hi_ts_s1,
      intervalIntegral_triangle_swap (hcont3_sw X₁ Y₂ Z₁ hX₁ hY₂ hZ₁) t s,
      intervalIntegral_swap_continuous (hcont3_sw X₁ Y₂ Z₁ hX₁ hY₂ hZ₁) t s 0 t,
      intervalIntegral_swap_continuous (hcont3_sw X₁ Y₂ Z₁ hX₁ hY₂ hZ₁) s 1 0 t,
      intervalIntegral_swap_continuous (hcont3_sw X₁ Y₂ Z₁ hX₁ hY₂ hZ₁) s 1 t s]
    have hcomb1 : (∫ η in (0 : ℝ)..t, ∫ ξ in t..s, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
        (∫ η in (0 : ℝ)..t, ∫ ξ in s..1, X₁ s η * Y₂ η ξ * Z₁ ξ t) =
        ∫ η in (0 : ℝ)..t, ∫ ξ in t..1, X₁ s η * Y₂ η ξ * Z₁ ξ t := by
      rw [← intervalIntegral.integral_add
        (((hint_outer X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ t) (fun _ ↦ s) continuous_const
          continuous_const).intervalIntegrable 0 t).congr
            fun η _ ↦ by rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring)
        (((hint_outer X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ s) (fun _ ↦ 1) continuous_const
          continuous_const).intervalIntegrable 0 t).congr
            fun η _ ↦ by rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring)]
      exact intervalIntegral.integral_congr fun η _ ↦ integral_add_adjacent_intervals
        (((hcont3 X₁ Y₂ Z₁ hX₁ hY₂ hZ₁).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (((hcont3 X₁ Y₂ Z₁ hX₁ hY₂ hZ₁).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    have hcomb2 : (∫ η in t..s, ∫ ξ in η..s, X₁ s η * Y₂ η ξ * Z₁ ξ t) +
        (∫ η in t..s, ∫ ξ in s..1, X₁ s η * Y₂ η ξ * Z₁ ξ t) =
        ∫ η in t..s, ∫ ξ in η..1, X₁ s η * Y₂ η ξ * Z₁ ξ t := by
      rw [← intervalIntegral.integral_add
        (((hint_outer X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun x ↦ x) (fun _ ↦ s) continuous_id
          continuous_const).intervalIntegrable t s).congr
            fun η _ ↦ by rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring)
        (((hint_outer X₁ Y₂ Z₁ hX₁ hY₂ hZ₁ (fun _ ↦ s) (fun _ ↦ 1) continuous_const
          continuous_const).intervalIntegrable t s).congr
            fun η _ ↦ by rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring)]
      exact intervalIntegral.integral_congr fun η _ ↦ integral_add_adjacent_intervals
        (((hcont3 X₁ Y₂ Z₁ hX₁ hY₂ hZ₁).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (((hcont3 X₁ Y₂ Z₁ hX₁ hY₂ hZ₁).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    linarith
  have hm5 : (∫ ξ in t..s, ∫ η in ξ..s, X₁ s η * Y₁ η ξ * Z₁ ξ t) =
      ∫ η in t..s, ∫ ξ in t..η, X₁ s η * Y₁ η ξ * Z₁ ξ t :=
    (intervalIntegral_triangle_swap (hcont3 X₁ Y₁ Z₁ hX₁ hY₁ hZ₁) t s).symm
  have hm6 : (∫ ξ in t..s, ∫ η in s..1, X₂ s η * Y₁ η ξ * Z₁ ξ t) +
      (∫ ξ in s..1, ∫ η in ξ..1, X₂ s η * Y₁ η ξ * Z₁ ξ t) =
      ∫ η in s..1, ∫ ξ in t..η, X₂ s η * Y₁ η ξ * Z₁ ξ t := by
    rw [intervalIntegral_swap_continuous (hcont3_sw X₂ Y₁ Z₁ hX₂ hY₁ hZ₁) t s s 1,
      ← intervalIntegral_triangle_swap (hcont3 X₂ Y₁ Z₁ hX₂ hY₁ hZ₁) s 1,
      ← intervalIntegral.integral_add
        (((hint_outer X₂ Y₁ Z₁ hX₂ hY₁ hZ₁ (fun _ ↦ t) (fun _ ↦ s) continuous_const
          continuous_const).intervalIntegrable s 1).congr
            fun η _ ↦ by rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring)
        (((hint_outer X₂ Y₁ Z₁ hX₂ hY₁ hZ₁ (fun _ ↦ s) (fun x ↦ x) continuous_const
          continuous_id).intervalIntegrable s 1).congr
            fun η _ ↦ by rw [← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring)]
    exact intervalIntegral.integral_congr fun η _ ↦ integral_add_adjacent_intervals
      (((hcont3 X₂ Y₁ Z₁ hX₂ hY₁ hZ₁).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (((hcont3 X₂ Y₁ Z₁ hX₂ hY₁ hZ₁).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hm7 : (∫ ξ in s..1, ∫ η in s..ξ, X₂ s η * Y₂ η ξ * Z₁ ξ t) =
      ∫ η in s..1, ∫ ξ in η..1, X₂ s η * Y₂ η ξ * Z₁ ξ t :=
    intervalIntegral_triangle_swap (hcont3_sw X₂ Y₂ Z₁ hX₂ hY₂ hZ₁) s 1
  rw [hLHS, hRHS]; linarith

/-- **Formal associativity of `branchCompUpper`** on all of `ℝ × ℝ` (by transpose duality). -/
lemma branchCompUpper_assoc {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : ℝ → ℝ → ℝ}
    (hX₁ : Continuous (fun p : ℝ × ℝ ↦ X₁ p.1 p.2))
    (hX₂ : Continuous (fun p : ℝ × ℝ ↦ X₂ p.1 p.2))
    (hY₁ : Continuous (fun p : ℝ × ℝ ↦ Y₁ p.1 p.2))
    (hY₂ : Continuous (fun p : ℝ × ℝ ↦ Y₂ p.1 p.2))
    (hZ₁ : Continuous (fun p : ℝ × ℝ ↦ Z₁ p.1 p.2))
    (hZ₂ : Continuous (fun p : ℝ × ℝ ↦ Z₂ p.1 p.2)) (s t : ℝ) :
    branchCompUpper (branchCompLower X₁ X₂ Y₁ Y₂) (branchCompUpper X₁ X₂ Y₁ Y₂) Z₁ Z₂ s t =
    branchCompUpper X₁ X₂ (branchCompLower Y₁ Y₂ Z₁ Z₂) (branchCompUpper Y₁ Y₂ Z₁ Z₂) s t := by
  have hsw : Continuous (fun p : ℝ × ℝ ↦ (p.2, p.1)) := continuous_snd.prodMk continuous_fst
  have hL := branchCompLower_assoc
    (X₁ := fun a b ↦ Z₂ b a) (X₂ := fun a b ↦ Z₁ b a)
    (Y₁ := fun a b ↦ Y₂ b a) (Y₂ := fun a b ↦ Y₁ b a)
    (Z₁ := fun a b ↦ X₂ b a) (Z₂ := fun a b ↦ X₁ b a)
    (hZ₂.comp hsw) (hZ₁.comp hsw) (hY₂.comp hsw) (hY₁.comp hsw) (hX₂.comp hsw) (hX₁.comp hsw) t s
  have h1 : branchCompUpper (branchCompLower X₁ X₂ Y₁ Y₂) (branchCompUpper X₁ X₂ Y₁ Y₂) Z₁ Z₂ s t =
      branchCompLower (fun a b ↦ Z₂ b a) (fun a b ↦ Z₁ b a)
        (branchCompLower (fun a b ↦ Y₂ b a) (fun a b ↦ Y₁ b a)
          (fun a b ↦ X₂ b a) (fun a b ↦ X₁ b a))
        (branchCompUpper (fun a b ↦ Y₂ b a) (fun a b ↦ Y₁ b a)
          (fun a b ↦ X₂ b a) (fun a b ↦ X₁ b a)) t s := by
    rw [branchCompUpper_eq_lower_transpose]
    congr 1
    · ext a b; exact branchCompUpper_eq_lower_transpose X₁ X₂ Y₁ Y₂ b a
    · ext a b; exact branchCompLower_eq_upper_transpose X₁ X₂ Y₁ Y₂ b a
  have h2 : branchCompUpper X₁ X₂ (branchCompLower Y₁ Y₂ Z₁ Z₂) (branchCompUpper Y₁ Y₂ Z₁ Z₂) s t =
      branchCompLower
        (branchCompLower (fun a b ↦ Z₂ b a) (fun a b ↦ Z₁ b a)
          (fun a b ↦ Y₂ b a) (fun a b ↦ Y₁ b a))
        (branchCompUpper (fun a b ↦ Z₂ b a) (fun a b ↦ Z₁ b a)
          (fun a b ↦ Y₂ b a) (fun a b ↦ Y₁ b a))
        (fun a b ↦ X₂ b a) (fun a b ↦ X₁ b a) t s := by
    rw [branchCompUpper_eq_lower_transpose]
    congr 1
    · ext a b; exact branchCompUpper_eq_lower_transpose Y₁ Y₂ Z₁ Z₂ b a
    · ext a b; exact branchCompLower_eq_upper_transpose Y₁ Y₂ Z₁ Z₂ b a
  rw [h1, h2, hL]

/-- Sum of two Green's kernels of order `d`. -/
def GreenKernel2D.add {d : ℕ} (K₁ K₂ : GreenKernel2D d) : GreenKernel2D d where
  toFun s t := K₁.toFun s t + K₂.toFun s t
  lower s t := K₁.lower s t + K₂.lower s t
  upper s t := K₁.upper s t + K₂.upper s t
  continuousOn_sq := K₁.continuousOn_sq.add K₂.continuousOn_sq
  contDiff_lower := K₁.contDiff_lower.add K₂.contDiff_lower
  contDiff_upper := K₁.contDiff_upper.add K₂.contDiff_upper
  eq_lower _ _ ht hts hs := by rw [K₁.eq_lower ht hts hs, K₂.eq_lower ht hts hs]
  eq_upper _ _ hs hst ht := by rw [K₁.eq_upper hs hst ht, K₂.eq_upper hs hst ht]

lemma comp_eq_branchCompLower {d : ℕ} (K₁ K₂ : GreenKernel2D d) {s t : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    ∫ η in (0 : ℝ)..1, K₁.toFun s η * K₂.toFun η t =
      branchCompLower K₁.lower K₁.upper K₂.lower K₂.upper s t := by
  have hc : ContinuousOn (fun η ↦ K₁.toFun s η * K₂.toFun η t) unitIcc :=
    (K₁.continuousOn_slice_right ⟨ht.trans hts, hs⟩).mul
      (K₂.continuousOn_sq.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hη ↦ ⟨hη, ⟨ht, hts.trans hs⟩⟩)
  have hi1 : IntervalIntegrable (fun η ↦ K₁.toFun s η * K₂.toFun η t) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right (hts.trans hs))).intervalIntegrable_of_Icc ht
  have hi2 : IntervalIntegrable (fun η ↦ K₁.toFun s η * K₂.toFun η t) volume t s :=
    (hc.mono (Icc_subset_Icc ht hs)).intervalIntegrable_of_Icc hts
  have hi3 : IntervalIntegrable (fun η ↦ K₁.toFun s η * K₂.toFun η t) volume s 1 :=
    (hc.mono (Icc_subset_Icc_left (ht.trans hts))).intervalIntegrable_of_Icc hs
  rw [← integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← integral_add_adjacent_intervals hi1 hi2]
  dsimp only [branchCompLower]
  congr 1
  · congr 1
    · refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le ht] at hη
      rw [K₁.eq_lower hη.1 (hη.2.trans hts) hs, K₂.eq_upper hη.1 hη.2 (hts.trans hs)]
    · refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le hts] at hη
      rw [K₁.eq_lower (ht.trans hη.1) hη.2 hs, K₂.eq_lower ht hη.1 (hη.2.trans hs)]
  · refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_of_le hs] at hη
    rw [K₁.eq_upper (ht.trans hts) hη.1 hη.2, K₂.eq_lower ht (hts.trans hη.1) hη.2]

lemma comp_eq_branchCompUpper {d : ℕ} (K₁ K₂ : GreenKernel2D d) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ∫ η in (0 : ℝ)..1, K₁.toFun s η * K₂.toFun η t =
      branchCompUpper K₁.lower K₁.upper K₂.lower K₂.upper s t := by
  have hc : ContinuousOn (fun η ↦ K₁.toFun s η * K₂.toFun η t) unitIcc :=
    (K₁.continuousOn_slice_right ⟨hs, hst.trans ht⟩).mul
      (K₂.continuousOn_sq.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hη ↦ ⟨hη, ⟨hs.trans hst, ht⟩⟩)
  have hi1 : IntervalIntegrable (fun η ↦ K₁.toFun s η * K₂.toFun η t) volume 0 s :=
    (hc.mono (Icc_subset_Icc_right (hst.trans ht))).intervalIntegrable_of_Icc hs
  have hi2 : IntervalIntegrable (fun η ↦ K₁.toFun s η * K₂.toFun η t) volume s t :=
    (hc.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst
  have hi3 : IntervalIntegrable (fun η ↦ K₁.toFun s η * K₂.toFun η t) volume t 1 :=
    (hc.mono (Icc_subset_Icc_left (hs.trans hst))).intervalIntegrable_of_Icc ht
  rw [← integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← integral_add_adjacent_intervals hi1 hi2]
  dsimp only [branchCompUpper]
  congr 1
  · congr 1
    · refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le hs] at hη
      rw [K₁.eq_lower hη.1 hη.2 (hst.trans ht), K₂.eq_upper hη.1 (hη.2.trans hst) ht]
    · refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le hst] at hη
      rw [K₁.eq_upper hs hη.1 (hη.2.trans ht), K₂.eq_upper (hs.trans hη.1) hη.2 ht]
  · refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_of_le ht] at hη
    rw [K₁.eq_upper hs (hst.trans hη.1) hη.2, K₂.eq_lower (hs.trans hst) hη.1 hη.2]

/-- Convolution composition `(K₁ ⋆ K₂)(s, t) = ∫_0^1 K₁(s, η) K₂(η, t) dη` of two Green's kernels
of order `d`, yielding a `GreenKernel2D d`. -/
def GreenKernel2D.comp {d : ℕ} (K₁ K₂ : GreenKernel2D d) : GreenKernel2D d where
  toFun s t := ∫ η in (0 : ℝ)..1, K₁.toFun s η * K₂.toFun η t
  lower := branchCompLower K₁.lower K₁.upper K₂.lower K₂.upper
  upper := branchCompUpper K₁.lower K₁.upper K₂.lower K₂.upper
  continuousOn_sq := by
    have heq : EqOn (fun p : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..1, K₁.toFun p.1 η * K₂.toFun η p.2)
        (fun p : ℝ × ℝ ↦
          if p.2 ≤ p.1 then branchCompLower K₁.lower K₁.upper K₂.lower K₂.upper p.1 p.2
          else branchCompUpper K₁.lower K₁.upper K₂.lower K₂.upper p.1 p.2)
        (unitIcc ×ˢ unitIcc) := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      dsimp only
      by_cases hts : t ≤ s
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]
        exact comp_eq_branchCompLower K₁ K₂ ht.1 hts hs.2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts]
        exact comp_eq_branchCompUpper K₁ K₂ hs.1 (le_of_not_ge hts) ht.2
    have hc_lo := (contDiff_branchCompLower K₁.contDiff_lower K₁.contDiff_upper
      K₂.contDiff_lower K₂.contDiff_upper).continuous
    have hc_up := (contDiff_branchCompUpper K₁.contDiff_lower K₁.contDiff_upper
      K₂.contDiff_lower K₂.contDiff_upper).continuous
    have hdiag : ∀ p : ℝ × ℝ, p.2 = p.1 →
        branchCompLower K₁.lower K₁.upper K₂.lower K₂.upper p.1 p.2 =
        branchCompUpper K₁.lower K₁.upper K₂.lower K₂.upper p.1 p.2 := by
      rintro ⟨s, t⟩ h
      change t = s at h; subst h; simp [branchCompLower, branchCompUpper]
    have hpiece : Continuous (fun p : ℝ × ℝ ↦
        if p.2 ≤ p.1 then branchCompLower K₁.lower K₁.upper K₂.lower K₂.upper p.1 p.2
        else branchCompUpper K₁.lower K₁.upper K₂.lower K₂.upper p.1 p.2) :=
      Continuous.if_le hc_lo hc_up continuous_snd continuous_fst hdiag
    exact hpiece.continuousOn.congr heq
  contDiff_lower := contDiff_branchCompLower K₁.contDiff_lower K₁.contDiff_upper
    K₂.contDiff_lower K₂.contDiff_upper
  contDiff_upper := contDiff_branchCompUpper K₁.contDiff_lower K₁.contDiff_upper
    K₂.contDiff_lower K₂.contDiff_upper
  eq_lower _ _ ht hts hs := comp_eq_branchCompLower K₁ K₂ ht hts hs
  eq_upper _ _ hs hst ht := comp_eq_branchCompUpper K₁ K₂ hs hst ht

@[simp, grind =]
lemma GreenKernel2D.add_toFun {d : ℕ} (K₁ K₂ : GreenKernel2D d) (s t : ℝ) :
    (K₁.add K₂).toFun s t = K₁.toFun s t + K₂.toFun s t := rfl

@[simp, grind =]
lemma GreenKernel2D.comp_toFun {d : ℕ} (K₁ K₂ : GreenKernel2D d) (s t : ℝ) :
    (K₁.comp K₂).toFun s t = ∫ η in (0 : ℝ)..1, K₁.toFun s η * K₂.toFun η t := rfl

end Papers.arxiv_2012_08879
