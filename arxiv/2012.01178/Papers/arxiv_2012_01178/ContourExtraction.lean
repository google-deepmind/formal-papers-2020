module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "An elementary approach to solve recursions relative to the
   enumeration of S-Motzkin paths", arXiv:2012.01178v2, https://arxiv.org/abs/2012.01178.
   Copyright © 2020 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2012_01178.AnalyticEvaluation
public import Papers.arxiv_2012_01178.Coefficients
public import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
public import TauCeti.Analysis.Contour.Residue.Theorem

import Mathlib.Analysis.Analytic.ChangeOrigin
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Complex Contour Integration and Residue Change of Variables for Coefficient Extraction

Complex-analytic formalization of the contour integral and residue change-of-variables derivations
in Section 4 of Helmut Prodinger, *An elementary approach to solve recursions relative to the
enumeration of S-Motzkin paths* (`arXiv:2012.01178v2`), connecting the formal generating functions
and binomial coefficient formulas to `circleIntegral` and `TauCeti.Contour.residue` along small
circles centered at the origin in `ℂ`.

## Main declarations

* `Papers.arxiv_2012_01178.onOpenDisc_tSeries_complex`, `Papers.arxiv_2012_01178.tComplex`,
  `Papers.arxiv_2012_01178.analyticOnNhd_tComplex`,
  `Papers.arxiv_2012_01178.tComplex_mul_one_sub_sq`,
  `Papers.arxiv_2012_01178.tComplex_comp_mul_one_sub_sq`: holomorphic branch $t(x)$ on the open
  disc $|x| < 4 / 27$ in `ℂ`, functional equation $t(x)(1 - t(x))^2 = x$, and local inverse
  identity $t(w(1 - w)^2) = w$ on $|w| < 1 / 12$.
* `Papers.arxiv_2012_01178.coeff_tSeries_pow_eq_circleIntegral`,
  `Papers.arxiv_2012_01178.coeff_tSeries_pow_eq_circleIntegral_changeVar`: Cauchy contour integral
  and $x = t(1 - t)^2$ contour change-of-variables formulas for $[x^n] t(x)^k$
  (`main.tex:433–435`).
* `Papers.arxiv_2012_01178.aSeq_eq_circleIntegral`,
  `Papers.arxiv_2012_01178.aSeq_eq_circleIntegral_changeVar`: Cauchy contour integral and
  $x = t(1 - t)^2$ change-of-variables formulas for $a_{n,k}$ (`main.tex:443–445`).
* `Papers.arxiv_2012_01178.bSeq_eq_circleIntegral`,
  `Papers.arxiv_2012_01178.bSeq_eq_circleIntegral_changeVar`: Cauchy contour integral and
  $x = t(1 - t)^2$ change-of-variables formulas for $b_{n,k}$ (`main.tex:453–455`).
* `Papers.arxiv_2012_01178.coeff_tSeriesZ_pow_mul_sub_one_zpow_eq_circleIntegral`,
  `Papers.arxiv_2012_01178.coeff_tSeriesZ_pow_mul_sub_one_zpow_eq_circleIntegral_changeVar`:
  Cauchy contour integral and $x = t(1 - t)^2$ change-of-variables formulas for
  $[z^{n+2k+1}] t^{k+1} (t - 1)^M$ (`main.tex:481–484`).

## Source correspondence

Section 4 (`Computing coefficients`, `lines 431–458, 480–486`) of
`main.tex` (`arXiv:2012.01178v2`):
* `lines 433–435`: `coeff_tSeries_pow_eq_circleIntegral`,
  `coeff_tSeries_pow_eq_circleIntegral_changeVar`.
* `lines 443–445`: `aSeq_eq_circleIntegral`, `aSeq_eq_circleIntegral_changeVar`.
* `lines 453–455`: `bSeq_eq_circleIntegral`, `bSeq_eq_circleIntegral_changeVar`.
* `lines 481–484`: `coeff_tSeriesZ_pow_mul_sub_one_zpow_eq_circleIntegral`,
  `coeff_tSeriesZ_pow_mul_sub_one_zpow_eq_circleIntegral_changeVar`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01178

open scoped PowerSeries Topology NNReal ENNReal
open Filter Metric TauCeti.Contour

section HolomorphicTComplex

/-- `tSeries ℂ` lies on the open disc of radius `4 / 27` in `ℂ`. -/
theorem onOpenDisc_tSeries_complex : (tSeries ℂ).OnOpenDisc (4 / 27 : ℝ) := by
  have hmap : (tSeries ℝ).map Complex.ofRealHom = tSeries ℂ := map_tSeries Complex.ofRealHom
  rw [← hmap]
  exact onOpenDisc_tSeries.map Complex.ofRealHom (C := 1) fun x ↦ by simp

/-- The holomorphic branch $t(x) = \sum_{n \ge 0} ([X^n] t(X)) x^n$ on $\{x \in \mathbb{C} :
|x| < 4 / 27\}$. -/
noncomputable def tComplex (x : ℂ) : ℂ := (tSeries ℂ).evalAt x

theorem tComplex_def (x : ℂ) : tComplex x = (tSeries ℂ).evalAt x := rfl

@[simp] theorem tComplex_zero : tComplex 0 = 0 := by
  rw [tComplex_def, PowerSeries.evalAt_at_zero, Algebra.algebraMap_self, RingHom.id_apply,
    constantCoeff_tSeries]

/-- Formal power series expansion of `tComplex` on the open ball of radius `4 / 27` in `ℂ`. -/
theorem hasFPowerSeriesOnBall_tComplex :
    HasFPowerSeriesOnBall tComplex
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n (tSeries ℂ))
      0 ((4 / 27 : ℝ≥0) : ℝ≥0∞) := by
  have hrad : ((4 / 27 : ℝ≥0) : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n (tSeries ℂ)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_real : (r : ℝ) < 4 / 27 := by exact_mod_cast hr
    have hres : (tSeries ℂ).IsRestricted (r : ℝ) := by
      rcases eq_or_lt_of_le (NNReal.coe_nonneg r) with hr0 | hrpos
      · rw [← hr0, PowerSeries.isRestricted_iff']
        exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
          rw [zero_pow (by omega), mul_zero]
      · exact onOpenDisc_tSeries_complex.isRestricted (by rwa [abs_of_pos hrpos])
    obtain ⟨C, _, hC⟩ := hres.exists_nonneg_norm_coeff_mul_pow_le
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm] using hC n
  have hrad_pos : 0 < (FormalMultilinearSeries.ofScalars ℂ
      fun n ↦ PowerSeries.coeff n (tSeries ℂ)).radius :=
    lt_of_lt_of_le (by positivity) hrad
  have hps := ((FormalMultilinearSeries.ofScalars ℂ
    fun n ↦ PowerSeries.coeff n (tSeries ℂ)).hasFPowerSeriesOnBall hrad_pos).mono
    (by positivity) hrad
  refine ⟨hps.r_le, hps.r_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add, tComplex_def, PowerSeries.evalAt_eq_ofScalarsSum,
    FormalMultilinearSeries.ofScalarsSum]
  simpa only [zero_add] using hps.hasSum hy

/-- `tComplex` is complex-analytic on `Metric.ball 0 (4 / 27)`. -/
theorem analyticOnNhd_tComplex : AnalyticOnNhd ℂ tComplex (Metric.ball 0 (4 / 27)) := by
  intro y hy
  have hy' : y ∈ Metric.eball (0 : ℂ) ((4 / 27 : ℝ≥0) : ℝ≥0∞) := by
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by simpa using hy)
  exact hasFPowerSeriesOnBall_tComplex.analyticAt_of_mem hy'

/-- `tComplex` is complex-analytic at any `x : ℂ` with `‖x‖ < 4 / 27`. -/
theorem analyticAt_tComplex {x : ℂ} (hx : ‖x‖ < 4 / 27) : AnalyticAt ℂ tComplex x :=
  analyticOnNhd_tComplex x (by simpa [Metric.mem_ball, dist_zero_right] using hx)

/-- Functional equation $t(x)(1 - t(x))^2 = x$ for all $x \in \mathbb{C}$ with $\|x\| < 4 / 27$. -/
theorem tComplex_mul_one_sub_sq {x : ℂ} (hx : ‖x‖ < 4 / 27) :
    tComplex x * (1 - tComplex x) ^ 2 = x := by
  let S := PowerSeries.OnOpenDisc.subring ℂ (4 / 27)
  let tEl : S := ⟨tSeries ℂ, PowerSeries.OnOpenDisc.mem_subring.mpr onOpenDisc_tSeries_complex⟩
  have hid : tEl * (1 - tEl) ^ 2 = PowerSeries.OnOpenDisc.polynomialHom Polynomial.X :=
    Subtype.ext (by simpa using tSeries_mul_one_sub_sq ℂ)
  have hev := congrArg (PowerSeries.OnOpenDisc.evalAtHom ℂ (R₀ := 4 / 27) (b := x) hx) hid
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.OnOpenDisc.evalAtHom_apply,
    PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X, PowerSeries.evalAt_X] at hev
  exact hev

/-- Inside `‖x‖ < 4 / 27`, `tComplex x ≠ 1`. -/
theorem tComplex_ne_one {x : ℂ} (hx : ‖x‖ < 4 / 27) : tComplex x ≠ 1 := by
  intro h1
  have hpol := tComplex_mul_one_sub_sq hx
  rw [h1, sub_self, zero_pow (by decide), mul_zero] at hpol
  subst hpol
  exact zero_ne_one (tComplex_zero.symm.trans h1)

/-- Inside `‖x‖ < 4 / 27`, `tComplex x = 0 ↔ x = 0`. -/
theorem tComplex_eq_zero_iff {x : ℂ} (hx : ‖x‖ < 4 / 27) : tComplex x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx0 ↦ hx0 ▸ tComplex_zero⟩
  have hpol := tComplex_mul_one_sub_sq hx
  rw [h0, zero_mul] at hpol
  exact hpol.symm

/-- Local inverse property $t(w(1 - w)^2) = w$ whenever $\|w\| < 1 / 12$ and
$\|t(w(1 - w)^2)\| < 1 / 12$, proved algebraically from the cubic difference factorization without
appealing to an inverse function theorem. -/
theorem tComplex_comp_mul_one_sub_sq {w : ℂ} (hw : ‖w‖ < 1 / 12)
    (htw : ‖tComplex (w * (1 - w) ^ 2)‖ < 1 / 12) :
    tComplex (w * (1 - w) ^ 2) = w := by
  have hw_img : ‖w * (1 - w) ^ 2‖ < 4 / 27 := by
    have h1w : ‖1 - w‖ ≤ 1 + ‖w‖ := (norm_sub_le 1 w).trans (by simp)
    have h1w_lt : ‖1 - w‖ < 13 / 12 := by linarith
    have hsq : ‖(1 - w) ^ 2‖ < 169 / 144 := by
      rw [norm_pow, show (169 / 144 : ℝ) = (13 / 12 : ℝ) ^ 2 by norm_num]
      exact pow_lt_pow_left₀ h1w_lt (norm_nonneg _) (by decide)
    have hprod : ‖w * (1 - w) ^ 2‖ ≤ 169 / 1728 := by
      rw [norm_mul, show (169 / 1728 : ℝ) = (1 / 12 : ℝ) * (169 / 144 : ℝ) by norm_num]
      exact mul_le_mul hw.le hsq.le (norm_nonneg _) (by positivity)
    linarith
  set u := tComplex (w * (1 - w) ^ 2)
  have hu_eq : u * (1 - u) ^ 2 = w * (1 - w) ^ 2 := tComplex_mul_one_sub_sq hw_img
  have hfac : (u - w) * (1 - 2 * u - 2 * w + u ^ 2 + u * w + w ^ 2) = 0 := by
    linear_combination hu_eq
  rcases mul_eq_zero.mp hfac with h0 | hquad
  · exact sub_eq_zero.mp h0
  · exfalso
    have hrem_eq : 2 * u + 2 * w - u ^ 2 - u * w - w ^ 2 = 1 := by
      linear_combination -hquad
    have hnorm_one : (1 : ℝ) ≤ 2 * ‖u‖ + 2 * ‖w‖ + ‖u‖ ^ 2 + ‖u‖ * ‖w‖ + ‖w‖ ^ 2 := by
      have h1 : ‖2 * u + 2 * w - u ^ 2 - u * w - w ^ 2‖ = 1 := by rw [hrem_eq, norm_one]
      have htri : ‖2 * u + 2 * w - u ^ 2 - u * w - w ^ 2‖ ≤
          ‖2 * u‖ + ‖2 * w‖ + ‖u ^ 2‖ + ‖u * w‖ + ‖w ^ 2‖ := by
        calc ‖2 * u + 2 * w - u ^ 2 - u * w - w ^ 2‖
            ≤ ‖2 * u + 2 * w - u ^ 2 - u * w‖ + ‖w ^ 2‖ := norm_sub_le _ _
          _ ≤ ‖2 * u + 2 * w - u ^ 2‖ + ‖u * w‖ + ‖w ^ 2‖ := by
              linarith [norm_sub_le (2 * u + 2 * w - u ^ 2) (u * w)]
          _ ≤ ‖2 * u + 2 * w‖ + ‖u ^ 2‖ + ‖u * w‖ + ‖w ^ 2‖ := by
              linarith [norm_sub_le (2 * u + 2 * w) (u ^ 2)]
          _ ≤ ‖2 * u‖ + ‖2 * w‖ + ‖u ^ 2‖ + ‖u * w‖ + ‖w ^ 2‖ := by
              linarith [norm_add_le (2 * u) (2 * w)]
      rw [← h1]
      refine htri.trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, le_refl]
    have hu_lt : ‖u‖ < 1 / 12 := htw
    have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
    have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith

/-- Local inverse property $t(w(1 - w)^2) = w$ on a neighborhood of $0 \in \mathbb{C}$. -/
theorem eventually_tComplex_comp_mul_one_sub_sq :
    ∀ᶠ w : ℂ in 𝓝 0, tComplex (w * (1 - w) ^ 2) = w := by
  have hcont_cub : Continuous (fun w : ℂ ↦ w * (1 - w) ^ 2) := by fun_prop
  have hcub0 : (0 : ℂ) * (1 - 0) ^ 2 = 0 := by ring
  have hcont_comp : ContinuousAt (fun w : ℂ ↦ tComplex (w * (1 - w) ^ 2)) 0 := by
    refine ContinuousAt.comp ?_ hcont_cub.continuousAt
    rw [hcub0]
    exact (analyticAt_tComplex (by norm_num)).continuousAt
  have hcomp0 : tComplex ((0 : ℂ) * (1 - 0) ^ 2) = 0 := by rw [hcub0, tComplex_zero]
  have hev1 : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < 1 / 12 := by
    have hball : Metric.ball (0 : ℂ) (1 / 12) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hball] with w hw
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hev2 : ∀ᶠ w : ℂ in 𝓝 0, ‖tComplex (w * (1 - w) ^ 2)‖ < 1 / 12 := by
    have hball : Metric.ball (0 : ℂ) (1 / 12) ∈ 𝓝 (tComplex ((0 : ℂ) * (1 - 0) ^ 2)) := by
      rw [hcomp0]
      exact Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hcont_comp.eventually hball] with w hw
    simpa [Metric.mem_ball, dist_zero_right] using hw
  filter_upwards [hev1, hev2] with w hw1 hw2
  exact tComplex_comp_mul_one_sub_sq hw1 hw2

end HolomorphicTComplex

section ComplexTaylorAndContourHelpers

private lemma coeff_pow_eq_sum_composition {q : ℂ⟦X⟧}
    (hq0 : PowerSeries.constantCoeff q = 0) (d n : ℕ) :
    PowerSeries.coeff n (q ^ d) =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, ↓reduceIte]
      have hu : Finset.univ.filter (fun c : Composition 0 ↦ c.length = 0) =
          {⟨[], by simp, by simp⟩} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Composition.ext (List.eq_nil_of_length_eq_zero h),
          fun h ↦ by subst h; rfl⟩
      rw [hu, Finset.sum_singleton]
      simp
    | succ n =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      refine (Finset.sum_eq_zero fun c hc ↦ ?_).symm
      have hs := c.blocks_sum
      rw [List.eq_nil_of_length_eq_zero (Finset.mem_filter.mp hc).2] at hs
      simp at hs
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hterm : ∑ x ∈ Finset.antidiagonal n,
        PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun x ↦ 0 < x.2),
          PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_).symm
      have hx0 : x.2 = 0 := by
        simpa only [Finset.mem_filter, hx, true_and, not_lt, Nat.le_zero] using hnot
      rw [hx0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0, mul_zero]
    rw [hterm]
    simp_rw [ih, Finset.sum_mul, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun s hs ↦
        { blocks := s.2.blocks ++ [s.1.2]
          blocks_pos := fun {i} hi ↦ by
            rcases List.mem_append.mp hi with h1 | h2
            · exact s.2.blocks_pos h1
            · rw [List.mem_singleton.mp h2]
              exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
          blocks_sum := by
            rw [List.sum_append, List.sum_singleton, s.2.blocks_sum]
            exact Finset.mem_antidiagonal.mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).1 })
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (s.2.blocks ++ [s.1.2]).length = d + 1
        rw [List.length_append, List.length_singleton]
        exact congrArg (· + 1) (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hb : s₁.2.blocks ++ [s₁.1.2] = s₂.2.blocks ++ [s₂.1.2] :=
          congrArg Composition.blocks heq
        have hb1 : s₁.2.blocks = s₂.2.blocks := List.append_inj_left' hb rfl
        have hs12 : s₁.1.2 = s₂.1.2 := List.singleton_inj.mp (List.append_inj_right' hb rfl)
        have hsum1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₁).1).1
        have hsum2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₂).1).1
        have hfst : s₁.1 = s₂.1 := Prod.ext (by omega) hs12
        cases s₁; cases s₂; dsimp only at hfst hb1; subst hfst
        exact congrArg _ (Composition.ext hb1)) ?_ ?_
    · intro c hc
      have hlen : c.length = d + 1 := (Finset.mem_filter.mp hc).2
      have hne : c.blocks ≠ [] := fun hnil ↦ by simp [Composition.length, hnil] at hlen
      let a := c.blocks.dropLast
      let b := c.blocks.getLast hne
      have hblocks : c.blocks = a ++ [b] := (List.dropLast_append_getLast hne).symm
      have hasum : a.sum + b = n := by simpa [hblocks, List.sum_append] using c.blocks_sum
      refine ⟨⟨(a.sum, b),
          ⟨a, fun hi ↦ c.blocks_pos (hblocks ▸ List.mem_append_left _ hi), rfl⟩⟩, ?_,
        Composition.ext hblocks.symm⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hasum,
        c.blocks_pos (List.getLast_mem hne)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hl := congrArg List.length hblocks
      simp only [List.length_append, List.length_singleton] at hl
      change a.length = d; change c.blocks.length = d + 1 at hlen; omega
    · intro s _
      have h1 (m : List ℕ) : (∏ i : Fin m.length, PowerSeries.coeff (m.get i) q) =
          (m.map fun k ↦ PowerSeries.coeff k q).prod := by
        rw [← List.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have hprod : (∏ i : Fin (s.2.blocks ++ [s.1.2]).length,
            PowerSeries.coeff ((s.2.blocks ++ [s.1.2]).get i) q) =
          (∏ i : Fin s.2.blocks.length, PowerSeries.coeff (s.2.blocks.get i) q) *
            PowerSeries.coeff s.1.2 q := by
        rw [h1, h1, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      simpa [Composition.blocksFun, Composition.length] using hprod.symm

private lemma hasFPowerSeriesAt_taylorSeries_complex {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      fun n ↦ PowerSeries.coeff n (TauCeti.taylorSeries f 0)) 0 := by
  convert hf.hasFPowerSeriesAt using 2
  ext n
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

private lemma taylorSeries_comp_zero_complex {g u : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (g ∘ u) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries u 0) := by
  let p := TauCeti.taylorSeries g 0
  let q := TauCeti.taylorSeries u 0
  have hq := hasFPowerSeriesAt_taylorSeries_complex hu
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hq.coeff_taylorSeries,
      FormalMultilinearSeries.coeff, hq.coeff_zero, hu0]
  have hp : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n p) (u 0) :=
    hu0.symm ▸ hasFPowerSeriesAt_taylorSeries_complex hg
  have hcomp := hp.comp hq
  rw [FormalMultilinearSeries.ofScalars_comp_ofScalars] at hcomp
  ext n
  rw [hcomp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  change ∑ c : Composition n, PowerSeries.coeff c.length p *
      ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q = PowerSeries.coeff n (p.subst q)
  rw [PowerSeries.coeff_subst_eq_sum_range p hq0 n,
    ← Finset.sum_fiberwise_of_maps_to (g := fun c : Composition n ↦ c.length)
      (t := Finset.range (n + 1))
      (fun c _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hcongr : ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
      PowerSeries.coeff c.length p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        PowerSeries.coeff d p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q :=
    Finset.sum_congr rfl fun c hc ↦ congrArg (fun k ↦ PowerSeries.coeff k p * _)
      (Finset.mem_filter.mp hc).2
  rw [hcongr, ← Finset.mul_sum, coeff_pow_eq_sum_composition hq0 d n, smul_eq_mul]

private lemma taylorSeries_tComplex_zero : TauCeti.taylorSeries tComplex 0 = tSeries ℂ := by
  ext n
  rw [hasFPowerSeriesOnBall_tComplex.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]

private lemma taylorSeries_one_sub_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ 1 - w) 0 = 1 - PowerSeries.X := by
  have hsub : (fun w : ℂ ↦ 1 - w) = (fun _ : ℂ ↦ (1 : ℂ)) +
      ((fun _ : ℂ ↦ (-1 : ℂ)) * fun w : ℂ ↦ w - 0) := by
    ext w; simp [sub_eq_add_neg]
  rw [hsub, TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul (by fun_prop)),
    TauCeti.taylorSeries_mul analyticAt_const (by fun_prop), TauCeti.taylorSeries_const,
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const, map_one, map_neg, map_one]
  ring

private lemma taylorSeries_inv_one_sub_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ (1 - w)⁻¹) 0 = PowerSeries.mk 1 := by
  have han1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) 0 := by fun_prop
  have han2 : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w)⁻¹) 0 := han1.inv (by norm_num)
  have hprod : ((fun w : ℂ ↦ 1 - w) * (fun w : ℂ ↦ (1 - w)⁻¹)) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hball] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hne : 1 - w ≠ 0 := fun h0 ↦ by
      have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
      rw [hw1, norm_one] at hw
      linarith
    simp [mul_inv_cancel₀ hne]
  have hts := TauCeti.taylorSeries_congr hprod
  rw [TauCeti.taylorSeries_mul han1 han2, taylorSeries_one_sub_zero,
    TauCeti.taylorSeries_const, map_one] at hts
  calc TauCeti.taylorSeries (fun w : ℂ ↦ (1 - w)⁻¹) 0
      = (PowerSeries.mk 1 : ℂ⟦X⟧) *
          ((1 - PowerSeries.X) * TauCeti.taylorSeries (fun w : ℂ ↦ (1 - w)⁻¹) 0) := by
        rw [← mul_assoc, PowerSeries.mk_one_mul_one_sub_eq_one, one_mul]
    _ = PowerSeries.mk 1 := by rw [hts, mul_one]

private lemma taylorSeries_zpow_sub_one_zero (M : ℤ) :
    TauCeti.taylorSeries (fun w : ℂ ↦ (w - 1) ^ M) 0 =
      (((PowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit (PowerSeries.constantCoeff
        (PowerSeries.X - 1 : ℂ⟦X⟧)))).unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
  let u : (ℂ⟦X⟧)ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp : IsUnit (PowerSeries.constantCoeff (PowerSeries.X - 1 : ℂ⟦X⟧)))).unit
  have hu_val : (u : ℂ⟦X⟧) = PowerSeries.X - 1 := IsUnit.unit_spec _
  have hXsub1 : TauCeti.taylorSeries (fun w : ℂ ↦ w - 1) 0 = PowerSeries.X - 1 := by
    have h : (fun w : ℂ ↦ w - 1) = (fun w : ℂ ↦ w - 0) + fun _ : ℂ ↦ (-1 : ℂ) := by
      ext w; simp [sub_eq_add_neg]
    rw [h, TauCeti.taylorSeries_add (by fun_prop) analyticAt_const,
      TauCeti.taylorSeries_sub_const, TauCeti.taylorSeries_const, map_neg, map_one]
    ring
  cases M with
  | ofNat d =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hu_val]
    have hfn : (fun w : ℂ ↦ (w - 1) ^ (d : ℤ)) = ((fun w : ℂ ↦ w - 1) ^ d) := by
      ext w; simp
    rw [hfn, TauCeti.taylorSeries_pow (by fun_prop) d, hXsub1]
  | negSucc d =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]
    have han1 : AnalyticAt ℂ (fun w : ℂ ↦ w - 1) 0 := by fun_prop
    have han_inv : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1)⁻¹) 0 := han1.inv (by norm_num)
    have hinv_ts : TauCeti.taylorSeries (fun w : ℂ ↦ (w - 1)⁻¹) 0 = (↑(u⁻¹) : ℂ⟦X⟧) := by
      have hprod : ((fun w : ℂ ↦ w - 1) * (fun w : ℂ ↦ (w - 1)⁻¹)) =ᶠ[𝓝 (0 : ℂ)]
          fun _ ↦ (1 : ℂ) := by
        have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
          Metric.ball_mem_nhds 0 (by positivity)
        filter_upwards [hball] with w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        have hne : w - 1 ≠ 0 := fun h0 ↦ by
          have hw1 : w = 1 := sub_eq_zero.mp h0
          rw [hw1, norm_one] at hw
          linarith
        simp [mul_inv_cancel₀ hne]
      have hts := TauCeti.taylorSeries_congr hprod
      rw [TauCeti.taylorSeries_mul han1 han_inv, hXsub1, TauCeti.taylorSeries_const, map_one,
        ← hu_val] at hts
      calc TauCeti.taylorSeries (fun w : ℂ ↦ (w - 1)⁻¹) 0
          = (↑(u⁻¹) : ℂ⟦X⟧) * ((u : ℂ⟦X⟧) * TauCeti.taylorSeries (fun w : ℂ ↦ (w - 1)⁻¹) 0) := by
            rw [← mul_assoc, u.inv_mul, one_mul]
        _ = (↑(u⁻¹) : ℂ⟦X⟧) := by rw [hts, mul_one]
    have hfn : (fun w : ℂ ↦ (w - 1) ^ (-((d + 1 : ℕ) : ℤ))) =
        ((fun w : ℂ ↦ (w - 1)⁻¹) ^ (d + 1)) := by
      ext w
      rw [zpow_neg, zpow_natCast, ← inv_pow, Pi.pow_apply]
    rw [hfn, TauCeti.taylorSeries_pow han_inv (d + 1), hinv_ts]

private lemma coeff_taylorSeries_eq_iteratedDeriv_div {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    PowerSeries.coeff m (TauCeti.taylorSeries g 0) =
      iteratedDeriv m g 0 / (m.factorial : ℂ) := by
  rw [hg.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Cauchy contour extraction on `Metric.closedBall 0 R`: if `g` is analytic on a neighborhood of
`closedBall 0 R` (`0 < R`), then `(2πi)⁻¹ ∮_{|x| = R} g(x) / x^{m+1} dx =
[X^m] (taylorSeries g 0)`. -/
private lemma circleIntegral_div_pow_eq_coeff_taylorSeries {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 R)) (m : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ x in C(0, R), g x / x ^ (m + 1)) =
      PowerSeries.coeff m (TauCeti.taylorSeries g 0) := by
  let f : ℂ → ℂ := fun x ↦ g x / (x - 0) ^ (m + 1)
  have hf_eq : (fun x ↦ g x / x ^ (m + 1)) = f := by ext x; simp [f]
  have hf_mero : MeromorphicOn f (Metric.closedBall 0 R) := fun x hx ↦
    (hg x hx).meromorphicAt.div ((analyticAt_id.sub analyticAt_const).meromorphicAt.pow (m + 1))
  have hS : (({0} : Finset ℂ) : Set ℂ) ⊆ Metric.ball 0 R := by
    simp [Metric.mem_ball, hR]
  have hsupp : ∀ z ∈ Metric.closedBall 0 R, meromorphicOrderAt f z < 0 → z ∈ ({0} : Finset ℂ) := by
    intro z hz hlt
    by_contra hz0
    have hzne : z ≠ 0 := by simpa using hz0
    have han : AnalyticAt ℂ f z :=
      (hg z hz).div ((analyticAt_id.sub analyticAt_const).pow (m + 1))
        (pow_ne_zero (m + 1) (sub_ne_zero.mpr hzne))
    exact not_lt_of_ge han.meromorphicOrderAt_nonneg hlt
  have hthm := classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR {0} hf_mero hS hsupp
  rw [hf_eq, hthm, Finset.sum_singleton, inv_mul_cancel_left₀ two_pi_I_ne_zero]
  have hg0 : AnalyticAt ℂ g 0 := hg 0 (Metric.mem_closedBall_self hR.le)
  rw [show f = fun x ↦ g x / (x - 0) ^ (m + 1) from rfl,
    residue_div_sub_pow_of_analyticAt hg0 m, coeff_taylorSeries_eq_iteratedDeriv_div hg0 m]

/-- Change of variables `x = φ(t) = t * (1 - t) ^ 2` for contour integrals around `0`:
if `g(x) = H(tComplex x)` near `0` where `H` is analytic on `closedBall 0 r` with `0 < r < 1 / 3`,
then `(2πi)⁻¹ ∮_{|t|=r} H(t) * (1 - t) * (1 - 3 * t) / (t^{m+1} * (1 - t)^{2m+2}) dt` equals
`residue (fun x ↦ g x / (x - 0) ^ (m + 1)) 0`. -/
private lemma residue_changeVar_cubic {g H : ℂ → ℂ} {m : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1 / 3)
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 0 r))
    (hcomp : ∀ᶠ w : ℂ in 𝓝 0, g (w * (1 - w) ^ 2) = H w) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ t in C(0, r),
          (1 - t) * (1 - 3 * t) * H t / (t ^ (m + 1) * (1 - t) ^ (2 * m + 2))) =
      residue (fun x ↦ g x / (x - 0) ^ (m + 1)) 0 := by
  let φ : ℂ → ℂ := fun t ↦ t * (1 - t) ^ 2
  have hφ_an : AnalyticAt ℂ φ 0 := by dsimp [φ]; fun_prop
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hderiv_φ : ∀ t : ℂ, deriv φ t = (1 - t) * (1 - 3 * t) := fun t ↦ by
    have hd : HasDerivAt φ (1 * (1 - t) ^ 2 + t * (2 * (1 - t) ^ (2 - 1) * (0 - 1))) t := by
      dsimp [φ]
      exact (hasDerivAt_id t).mul (((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_id t)).pow 2)
    rw [hd.deriv]
    ring
  have hφ'_0 : deriv φ 0 ≠ 0 := by rw [hderiv_φ]; norm_num
  let F : ℂ → ℂ := fun x ↦ g x / (x - 0) ^ (m + 1)
  let I : ℂ → ℂ := fun t ↦
    (1 - t) * (1 - 3 * t) * H t / (t ^ (m + 1) * (1 - t) ^ (2 * m + 2))
  have hI_mero : MeromorphicOn I (Metric.closedBall 0 r) := fun z hz ↦ by
    dsimp [I]
    exact (((analyticAt_const.sub analyticAt_id).mul
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).mul (hH z hz)).meromorphicAt.div
      (((analyticAt_id.pow (m + 1)).mul
        ((analyticAt_const.sub analyticAt_id).pow (2 * m + 2))).meromorphicAt)
  have hS : (({0} : Finset ℂ) : Set ℂ) ⊆ Metric.ball 0 r := by
    simp [Metric.mem_ball, hr0]
  have hsupp : ∀ z ∈ Metric.closedBall 0 r, meromorphicOrderAt I z < 0 → z ∈ ({0} : Finset ℂ) := by
    intro z hz hlt
    by_contra hz0
    have hzne : z ≠ 0 := by simpa using hz0
    have hz_norm : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have h1z_ne : 1 - z ≠ 0 := fun h0 ↦ by
      have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz1, norm_one] at hz_norm
      linarith
    have han : AnalyticAt ℂ I z := by
      dsimp [I]
      exact (((analyticAt_const.sub analyticAt_id).mul
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).mul (hH z hz)).div
        ((analyticAt_id.pow (m + 1)).mul ((analyticAt_const.sub analyticAt_id).pow (2 * m + 2)))
        (mul_ne_zero (pow_ne_zero _ hzne) (pow_ne_zero _ h1z_ne))
    exact not_lt_of_ge han.meromorphicOrderAt_nonneg hlt
  have hthm := classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hr0 {0} hI_mero hS hsupp
  rw [hthm, Finset.sum_singleton, inv_mul_cancel_left₀ two_pi_I_ne_zero]
  have hpull_eq : I =ᶠ[𝓝[≠] (0 : ℂ)] fun t ↦ F (φ t) * deriv φ t := by
    filter_upwards [nhdsWithin_le_nhds hcomp] with t ht
    dsimp [I, F, φ]
    rw [hderiv_φ, sub_zero, ht, mul_pow, ← pow_mul,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    ring
  have hres := residue_comp_mul_deriv (f := F) hφ_an hφ'_0
  rw [hφ0] at hres
  rw [residue_congr_nhdsNE hpull_eq, hres]

private lemma analyticAt_zpow_sub {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hne : f z - 1 ≠ 0) (M : ℤ) :
    AnalyticAt ℂ (fun x ↦ (f x - 1) ^ M) z := by
  have hsub : AnalyticAt ℂ (fun x ↦ f x - 1) z := hf.sub analyticAt_const
  cases M with
  | ofNat d =>
    have hfn : (fun x : ℂ ↦ (f x - 1) ^ Int.ofNat d) = ((fun x ↦ f x - 1) ^ d) := by
      ext x; simp
    rw [hfn]
    exact hsub.pow d
  | negSucc d =>
    have hfn : (fun x : ℂ ↦ (f x - 1) ^ Int.negSucc d) =
        (((fun x ↦ (f x - 1)⁻¹)) ^ (d + 1)) := by
      ext x
      rw [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_natCast, ← inv_pow, Pi.pow_apply]
    rw [hfn]
    exact (hsub.inv hne).pow (d + 1)

end ComplexTaylorAndContourHelpers

section Section4ContourIntegrals

/-- Cauchy contour integral formula for $[x^n] t(x)^k$ (`main.tex:433`):
for every circle radius `0 < R < 4 / 27`,
$(2\pi i)^{-1} \oint_{|x| = R} t(x)^k x^{-(n+1)}\, dx = [x^n] t(x)^k$. -/
theorem coeff_tSeries_pow_eq_circleIntegral (n k : ℕ) {R : ℝ} (hR0 : 0 < R) (hR : R < 4 / 27) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ x in C(0, R), tComplex x ^ k / x ^ (n + 1)) =
      PowerSeries.coeff n (tSeries ℂ ^ k) := by
  have han : AnalyticOnNhd ℂ (fun x ↦ tComplex x ^ k) (Metric.closedBall 0 R) := fun z hz ↦ by
    have hzn : ‖z‖ < 4 / 27 :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hR
    exact (analyticAt_tComplex hzn).pow k
  have hts : TauCeti.taylorSeries (fun x ↦ tComplex x ^ k) 0 = tSeries ℂ ^ k := by
    change TauCeti.taylorSeries (tComplex ^ k) 0 = tSeries ℂ ^ k
    rw [TauCeti.taylorSeries_pow (analyticAt_tComplex (by norm_num)) k, taylorSeries_tComplex_zero]
  rw [← hts]
  exact circleIntegral_div_pow_eq_coeff_taylorSeries hR0 han n

/-- Contour change-of-variables formula for $[x^n] t(x)^k$ (`main.tex:434`):
for every circle radius `0 < r < 1 / 3`,
$(2\pi i)^{-1} \oint_{|t| = r} \frac{(1 - t)(1 - 3t) t^k}{t^{n+1}(1 - t)^{2n+2}}\, dt =
[x^n] t(x)^k$. -/
theorem coeff_tSeries_pow_eq_circleIntegral_changeVar (n k : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1 / 3) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ t in C(0, r),
          (1 - t) * (1 - 3 * t) * t ^ k / (t ^ (n + 1) * (1 - t) ^ (2 * n + 2))) =
      PowerSeries.coeff n (tSeries ℂ ^ k) := by
  let g : ℂ → ℂ := fun x ↦ tComplex x ^ k
  have hg0 : AnalyticAt ℂ g 0 := (analyticAt_tComplex (by norm_num)).pow k
  have hH : AnalyticOnNhd ℂ (fun t : ℂ ↦ t ^ k) (Metric.closedBall 0 r) :=
    fun z _ ↦ analyticAt_id.pow k
  have hcomp : ∀ᶠ w : ℂ in 𝓝 0, g (w * (1 - w) ^ 2) = w ^ k := by
    filter_upwards [eventually_tComplex_comp_mul_one_sub_sq] with w hw
    simp [g, hw]
  have hts : TauCeti.taylorSeries g 0 = tSeries ℂ ^ k := by
    change TauCeti.taylorSeries (tComplex ^ k) 0 = tSeries ℂ ^ k
    rw [TauCeti.taylorSeries_pow (analyticAt_tComplex (by norm_num)) k, taylorSeries_tComplex_zero]
  rw [residue_changeVar_cubic hr0 hr1 hH hcomp,
    residue_div_sub_pow_of_analyticAt hg0 n, ← coeff_taylorSeries_eq_iteratedDeriv_div hg0 n, hts]

/-- Cauchy contour integral formula for $a_{n,k}$ (`main.tex:443`):
when `3 ∣ n + k`, for every `0 < R < 4 / 27`,
$a_{n,k} = (2\pi i)^{-1} \oint_{|x| = R} \frac{t(x)^k}{(1 - t(x))\, x^{(n+k)/3 + 1}}\, dx$. -/
theorem aSeq_eq_circleIntegral {n k : ℕ} (hdvd : 3 ∣ (n + k)) {R : ℝ} (hR0 : 0 < R)
    (hR : R < 4 / 27) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ x in C(0, R), tComplex x ^ k / (1 - tComplex x) / x ^ ((n + k) / 3 + 1)) =
      (aSeq n k : ℂ) := by
  obtain ⟨m, hm⟩ := hdvd
  let g : ℂ → ℂ := fun x ↦ tComplex x ^ k / (1 - tComplex x)
  have han : AnalyticOnNhd ℂ g (Metric.closedBall 0 R) := fun z hz ↦ by
    have hzn : ‖z‖ < 4 / 27 :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hR
    have ht_an := analyticAt_tComplex hzn
    exact (ht_an.pow k).div (analyticAt_const.sub ht_an)
      (sub_ne_zero.mpr (tComplex_ne_one hzn).symm)
  have hts : TauCeti.taylorSeries g 0 = tSeries ℂ ^ k * invOneSubTSeries ℂ := by
    have ht0 : AnalyticAt ℂ tComplex 0 := analyticAt_tComplex (by norm_num)
    have han_inv : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w)⁻¹) 0 := by
      have h1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) 0 := analyticAt_const.sub analyticAt_id
      exact h1.inv (by norm_num)
    have hinv_comp : AnalyticAt ℂ ((fun w : ℂ ↦ (1 - w)⁻¹) ∘ tComplex) 0 :=
      AnalyticAt.comp_of_eq han_inv ht0 tComplex_zero
    have hge : g = (tComplex ^ k) * ((fun w : ℂ ↦ (1 - w)⁻¹) ∘ tComplex) := by
      ext x; simp [g, div_eq_mul_inv]
    have hmk_sub : (PowerSeries.mk 1 : ℂ⟦X⟧).subst (tSeries ℂ) = invOneSubTSeries ℂ := by
      have hT := hasSubst_tSeries ℂ
      have hmul : (1 - tSeries ℂ) * (PowerSeries.mk 1 : ℂ⟦X⟧).subst (tSeries ℂ) = 1 := by
        have h1 : (1 - PowerSeries.X : ℂ⟦X⟧) * PowerSeries.mk 1 = 1 := by
          rw [mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]
        have hs := congrArg (PowerSeries.substAlgHom hT) h1
        simpa only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom,
          PowerSeries.subst_X hT] using hs
      apply (isUnit_one_sub_tSeries ℂ).mul_left_cancel
      rw [hmul, one_sub_tSeries_mul_invOneSubTSeries]
    rw [hge, TauCeti.taylorSeries_mul (ht0.pow k) hinv_comp, TauCeti.taylorSeries_pow ht0 k,
      taylorSeries_comp_zero_complex han_inv ht0 tComplex_zero,
      taylorSeries_tComplex_zero, taylorSeries_inv_one_sub_zero, hmk_sub]
  have hcoeff : PowerSeries.coeff ((n + k) / 3) (tSeries ℂ ^ k * invOneSubTSeries ℂ) =
      (aSeq n k : ℂ) := by
    have hmul_x : PowerSeries.X ^ k * fSeries ℂ k = tSeriesZ ℂ ^ k * invOneSubTSeriesZ ℂ := by
      have h1 := congrArg (· * invOneSubTSeriesZ ℂ) (fSeries_eq_closed ℂ k).2
      calc PowerSeries.X ^ k * fSeries ℂ k
          = PowerSeries.X ^ k * fSeries ℂ k * ((1 - tSeriesZ ℂ) * invOneSubTSeriesZ ℂ) := by
            rw [one_sub_tSeriesZ_mul_invOneSubTSeriesZ, mul_one]
        _ = (PowerSeries.X ^ k * (1 - tSeriesZ ℂ) * fSeries ℂ k) * invOneSubTSeriesZ ℂ := by ring
        _ = tSeriesZ ℂ ^ k * invOneSubTSeriesZ ℂ := h1
    have hc := congrArg (PowerSeries.coeff (n + k)) hmul_x
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : k ≤ n + k),
      Nat.add_sub_cancel, coeff_fSeries] at hc
    have hsub : tSeriesZ ℂ ^ k * invOneSubTSeriesZ ℂ =
        (tSeries ℂ ^ k * invOneSubTSeries ℂ).subst (PowerSeries.X ^ 3) := by
      have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : ℂ⟦X⟧) := .X_pow (by decide)
      rw [← PowerSeries.coe_substAlgHom hX3, map_mul, map_pow, PowerSeries.coe_substAlgHom,
        ← tSeriesZ_def, ← invOneSubTSeriesZ_eq_subst]
    rw [hsub, PowerSeries.coeff_subst_X_pow (by decide), ite_eq_left ⟨m, hm⟩,
      Algebra.algebraMap_self, RingHom.id_apply] at hc
    exact hc.symm
  rw [circleIntegral_div_pow_eq_coeff_taylorSeries hR0 han ((n + k) / 3), hts, hcoeff]

/-- Contour change-of-variables formula for $a_{n,k}$ (`main.tex:444`):
when `3 ∣ n + k`, for every `0 < r < 1 / 3`,
$a_{n,k} = (2\pi i)^{-1} \oint_{|t| = r}
\frac{(1 - t)(1 - 3t)}{t^{(n+k)/3 + 1}(1 - t)^{2(n+k)/3 + 2}} \frac{t^k}{1 - t}\, dt$. -/
theorem aSeq_eq_circleIntegral_changeVar {n k : ℕ} (hdvd : 3 ∣ (n + k)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1 / 3) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ t in C(0, r),
          (1 - t) * (1 - 3 * t) * (t ^ k / (1 - t)) /
            (t ^ ((n + k) / 3 + 1) * (1 - t) ^ (2 * ((n + k) / 3) + 2))) =
      (aSeq n k : ℂ) := by
  let g : ℂ → ℂ := fun x ↦ tComplex x ^ k / (1 - tComplex x)
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall 0 (1 / 10)) := fun z hz ↦ by
    have hzn : ‖z‖ < 4 / 27 :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) (by norm_num)
    have ht_an := analyticAt_tComplex hzn
    exact (ht_an.pow k).div (analyticAt_const.sub ht_an)
      (sub_ne_zero.mpr (tComplex_ne_one hzn).symm)
  have hg0 : AnalyticAt ℂ g 0 := hg_an 0 (Metric.mem_closedBall_self (by positivity))
  have hH : AnalyticOnNhd ℂ (fun t : ℂ ↦ t ^ k / (1 - t)) (Metric.closedBall 0 r) := fun z hz ↦ by
    have hzn : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have h1z : 1 - z ≠ 0 := fun h0 ↦ by
      have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz1, norm_one] at hzn
      linarith
    exact (analyticAt_id.pow k).div (analyticAt_const.sub analyticAt_id) h1z
  have hcomp : ∀ᶠ w : ℂ in 𝓝 0, g (w * (1 - w) ^ 2) = w ^ k / (1 - w) := by
    filter_upwards [eventually_tComplex_comp_mul_one_sub_sq] with w hw
    simp [g, hw]
  rw [residue_changeVar_cubic hr0 hr1 hH hcomp,
    residue_div_sub_pow_of_analyticAt hg0 ((n + k) / 3),
    ← coeff_taylorSeries_eq_iteratedDeriv_div hg0 ((n + k) / 3),
    ← circleIntegral_div_pow_eq_coeff_taylorSeries (R := 1 / 10) (by positivity) hg_an
      ((n + k) / 3),
    aSeq_eq_circleIntegral hdvd (R := 1 / 10) (by positivity) (by norm_num)]

/-- Cauchy contour integral formula for $b_{n,k}$ (`main.tex:453`):
when `3 ∣ n + k + 2`, for every `0 < R < 4 / 27`,
$b_{n,k} = (2\pi i)^{-1} \oint_{|x| = R} \frac{t(x)^{k+1}}{x^{(n+k+2)/3 + 1}}\, dx$. -/
theorem bSeq_eq_circleIntegral {n k : ℕ} (hdvd : 3 ∣ (n + k + 2)) {R : ℝ} (hR0 : 0 < R)
    (hR : R < 4 / 27) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ x in C(0, R), tComplex x ^ (k + 1) / x ^ ((n + k + 2) / 3 + 1)) =
      (bSeq n k : ℂ) := by
  obtain ⟨m, hm⟩ := hdvd
  rw [coeff_tSeries_pow_eq_circleIntegral ((n + k + 2) / 3) (k + 1) hR0 hR]
  have hc := congrArg (PowerSeries.coeff (n + k + 2)) (gSeries_eq_closed ℂ k).2
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : k + 2 ≤ n + k + 2),
    show n + k + 2 - (k + 2) = n by omega, coeff_gSeries] at hc
  have hsub : tSeriesZ ℂ ^ (k + 1) = (tSeries ℂ ^ (k + 1)).subst (PowerSeries.X ^ 3) := by
    have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : ℂ⟦X⟧) := .X_pow (by decide)
    rw [← PowerSeries.coe_substAlgHom hX3, map_pow, PowerSeries.coe_substAlgHom, ← tSeriesZ_def]
  rw [hsub, PowerSeries.coeff_subst_X_pow (by decide), ite_eq_left ⟨m, hm⟩,
    Algebra.algebraMap_self, RingHom.id_apply] at hc
  exact hc.symm

/-- Contour change-of-variables formula for $b_{n,k}$ (`main.tex:454`):
when `3 ∣ n + k + 2`, for every `0 < r < 1 / 3`,
$b_{n,k} = (2\pi i)^{-1} \oint_{|t| = r}
\frac{(1 - t)(1 - 3t) t^{k+1}}{t^{(n+k+2)/3 + 1}(1 - t)^{2(n+k+2)/3 + 2}}\, dt$. -/
theorem bSeq_eq_circleIntegral_changeVar {n k : ℕ} (hdvd : 3 ∣ (n + k + 2)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ t in C(0, r),
          (1 - t) * (1 - 3 * t) * t ^ (k + 1) /
            (t ^ ((n + k + 2) / 3 + 1) * (1 - t) ^ (2 * ((n + k + 2) / 3) + 2))) =
      (bSeq n k : ℂ) := by
  rw [coeff_tSeries_pow_eq_circleIntegral_changeVar ((n + k + 2) / 3) (k + 1) hr0 hr1,
    ← coeff_tSeries_pow_eq_circleIntegral ((n + k + 2) / 3) (k + 1) (R := 1 / 10)
      (by positivity) (by norm_num),
    bSeq_eq_circleIntegral hdvd (R := 1 / 10) (by positivity) (by norm_num)]

/-- Cauchy contour integral formula for $[z^{n+2k+1}] t(z^3)^{k+1}(t(z^3) - 1)^M$
(`main.tex:481–482`): when `3 ∣ n + 2 * k + 1`, for every `M : ℤ` and `0 < R < 4 / 27`,
$[z^{n+2k+1}] t(z^3)^{k+1}(t(z^3) - 1)^M =
(2\pi i)^{-1} \oint_{|x| = R} \frac{t(x)^{k+1}(t(x) - 1)^M}{x^{(n+2k+1)/3 + 1}}\, dx$. -/
theorem coeff_tSeriesZ_pow_mul_sub_one_zpow_eq_circleIntegral {n k : ℕ}
    (hdvd : 3 ∣ (n + 2 * k + 1)) (M : ℤ) {R : ℝ} (hR0 : 0 < R) (hR : R < 4 / 27) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ x in C(0, R),
          tComplex x ^ (k + 1) * (tComplex x - 1) ^ M / x ^ ((n + 2 * k + 1) / 3 + 1)) =
      PowerSeries.coeff (n + 2 * k + 1)
        (tSeriesZ ℂ ^ (k + 1) * (((isUnit_tSeriesZ_sub_one ℂ).unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) := by
  obtain ⟨m, hm⟩ := hdvd
  let g : ℂ → ℂ := fun x ↦ tComplex x ^ (k + 1) * (tComplex x - 1) ^ M
  have han : AnalyticOnNhd ℂ g (Metric.closedBall 0 R) := fun z hz ↦ by
    have hzn : ‖z‖ < 4 / 27 :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hR
    exact ((analyticAt_tComplex hzn).pow (k + 1)).mul
      (analyticAt_zpow_sub (analyticAt_tComplex hzn) (sub_ne_zero.mpr (tComplex_ne_one hzn)) M)
  have isU_tSub1 : IsUnit (tSeries ℂ - 1) := by
    rw [show tSeries ℂ - 1 = -(1 - tSeries ℂ) by ring]
    exact (isUnit_one_sub_tSeries ℂ).neg
  have hts : TauCeti.taylorSeries g 0 =
      tSeries ℂ ^ (k + 1) * ((isU_tSub1.unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
    have ht0 : AnalyticAt ℂ tComplex 0 := analyticAt_tComplex (by norm_num)
    have hzm_an : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1) ^ M) 0 :=
      analyticAt_zpow_sub analyticAt_id (by norm_num) M
    have hge : g = (tComplex ^ (k + 1)) * ((fun w : ℂ ↦ (w - 1) ^ M) ∘ tComplex) := by
      ext x; simp [g]
    have hsub_unit :
        (((PowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit (PowerSeries.constantCoeff
          (PowerSeries.X - 1 : ℂ⟦X⟧)))).unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧).subst (tSeries ℂ) =
          ((isU_tSub1.unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
      have hT := hasSubst_tSeries ℂ
      let u0 : (ℂ⟦X⟧)ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr
        (by simp : IsUnit (PowerSeries.constantCoeff (PowerSeries.X - 1 : ℂ⟦X⟧)))).unit
      have hu0 : (u0 : ℂ⟦X⟧) = PowerSeries.X - 1 := IsUnit.unit_spec _
      have h1 : (u0 : ℂ⟦X⟧).subst (tSeries ℂ) = (isU_tSub1.unit : ℂ⟦X⟧) := by
        rw [hu0, ← PowerSeries.coe_substAlgHom hT, map_sub, map_one,
          PowerSeries.coe_substAlgHom, PowerSeries.subst_X hT, IsUnit.unit_spec]
      have hhom : Units.map (PowerSeries.substAlgHom hT).toRingHom.toMonoidHom u0 =
          isU_tSub1.unit :=
        Units.ext (by simpa [PowerSeries.coe_substAlgHom] using h1)
      have hzpow := congrArg (fun u : (ℂ⟦X⟧)ˣ ↦ ((u ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) hhom
      simpa [← map_zpow, PowerSeries.coe_substAlgHom] using hzpow
    rw [hge, TauCeti.taylorSeries_mul (ht0.pow (k + 1))
        (AnalyticAt.comp_of_eq hzm_an ht0 tComplex_zero),
      TauCeti.taylorSeries_pow ht0 (k + 1),
      taylorSeries_comp_zero_complex hzm_an ht0 tComplex_zero,
      taylorSeries_tComplex_zero, taylorSeries_zpow_sub_one_zero M, hsub_unit]
  have hsubst_X3 :
      (tSeries ℂ ^ (k + 1) * ((isU_tSub1.unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)).subst
        (PowerSeries.X ^ 3) =
        tSeriesZ ℂ ^ (k + 1) * (((isUnit_tSeriesZ_sub_one ℂ).unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
    have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : ℂ⟦X⟧) := .X_pow (by decide)
    have h1 : (tSeries ℂ - 1).subst (PowerSeries.X ^ 3) = tSeriesZ ℂ - 1 := by
      rw [← PowerSeries.coe_substAlgHom hX3, map_sub, map_one, PowerSeries.coe_substAlgHom,
        ← tSeriesZ_def]
    have hhom : Units.map (PowerSeries.substAlgHom hX3).toRingHom.toMonoidHom isU_tSub1.unit =
        (isUnit_tSeriesZ_sub_one ℂ).unit :=
      Units.ext (by simpa [PowerSeries.coe_substAlgHom] using h1)
    have hzpow := congrArg (fun u : (ℂ⟦X⟧)ˣ ↦ ((u ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) hhom
    have hsubM : (((isU_tSub1.unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)).subst (PowerSeries.X ^ 3) =
        (((isUnit_tSeriesZ_sub_one ℂ).unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) := by
      simpa [← map_zpow, PowerSeries.coe_substAlgHom] using hzpow
    rw [← PowerSeries.coe_substAlgHom hX3, map_mul, map_pow, PowerSeries.coe_substAlgHom,
      ← tSeriesZ_def, hsubM]
  rw [circleIntegral_div_pow_eq_coeff_taylorSeries hR0 han ((n + 2 * k + 1) / 3), hts,
    ← hsubst_X3, PowerSeries.coeff_subst_X_pow (by decide), ite_eq_left ⟨m, hm⟩,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Contour change-of-variables formula for $[z^{n+2k+1}] t(z^3)^{k+1}(t(z^3) - 1)^M$
(`main.tex:483`): when `3 ∣ n + 2 * k + 1`, for every `M : ℤ` and `0 < r < 1 / 3`,
$[z^{n+2k+1}] t(z^3)^{k+1}(t(z^3) - 1)^M =
(2\pi i)^{-1} \oint_{|t| = r}
\frac{(1 - t)(1 - 3t) t^{k+1}(t - 1)^M}{t^{(n+2k+1)/3 + 1}(1 - t)^{2(n+2k+1)/3 + 2}}\, dt$. -/
theorem coeff_tSeriesZ_pow_mul_sub_one_zpow_eq_circleIntegral_changeVar {n k : ℕ}
    (hdvd : 3 ∣ (n + 2 * k + 1)) (M : ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ t in C(0, r),
          (1 - t) * (1 - 3 * t) * (t ^ (k + 1) * (t - 1) ^ M) /
            (t ^ ((n + 2 * k + 1) / 3 + 1) * (1 - t) ^ (2 * ((n + 2 * k + 1) / 3) + 2))) =
      PowerSeries.coeff (n + 2 * k + 1)
        (tSeriesZ ℂ ^ (k + 1) * (((isUnit_tSeriesZ_sub_one ℂ).unit ^ M : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) := by
  let g : ℂ → ℂ := fun x ↦ tComplex x ^ (k + 1) * (tComplex x - 1) ^ M
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall 0 (1 / 10)) := fun z hz ↦ by
    have hzn : ‖z‖ < 4 / 27 :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) (by norm_num)
    exact ((analyticAt_tComplex hzn).pow (k + 1)).mul
      (analyticAt_zpow_sub (analyticAt_tComplex hzn) (sub_ne_zero.mpr (tComplex_ne_one hzn)) M)
  have hg0 : AnalyticAt ℂ g 0 := hg_an 0 (Metric.mem_closedBall_self (by positivity))
  have hH : AnalyticOnNhd ℂ (fun t : ℂ ↦ t ^ (k + 1) * (t - 1) ^ M) (Metric.closedBall 0 r) :=
    fun z hz ↦ by
      have hzn : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsub_ne : z - 1 ≠ 0 := fun h0 ↦ by
        have hz1 : z = 1 := sub_eq_zero.mp h0
        rw [hz1, norm_one] at hzn
        linarith
      exact (analyticAt_id.pow (k + 1)).mul (analyticAt_zpow_sub analyticAt_id hsub_ne M)
  have hcomp : ∀ᶠ w : ℂ in 𝓝 0, g (w * (1 - w) ^ 2) = w ^ (k + 1) * (w - 1) ^ M := by
    filter_upwards [eventually_tComplex_comp_mul_one_sub_sq] with w hw
    simp [g, hw]
  rw [residue_changeVar_cubic hr0 hr1 hH hcomp,
    residue_div_sub_pow_of_analyticAt hg0 ((n + 2 * k + 1) / 3),
    ← coeff_taylorSeries_eq_iteratedDeriv_div hg0 ((n + 2 * k + 1) / 3),
    ← circleIntegral_div_pow_eq_coeff_taylorSeries (R := 1 / 10) (by positivity) hg_an
      ((n + 2 * k + 1) / 3),
    coeff_tSeriesZ_pow_mul_sub_one_zpow_eq_circleIntegral hdvd M (R := 1 / 10)
      (by positivity) (by norm_num)]

end Section4ContourIntegrals

end Papers.arxiv_2012_01178
