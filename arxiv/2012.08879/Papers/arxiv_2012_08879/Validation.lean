module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.Witnesses

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.ZetaValues

/-!
# Formal Integral-Equation Counterexamples to Source Discrepancies (`README.md#formalization-notes`)

Establishes compiling, genuine Urysohn integral-equation disproofs under standard Lean axioms for
all six source discrepancies documented in `README.md#formalization-notes`:

1. `erratum_1_missing_half_in_prop_1` (Proposition 3.1, `main.tex:708, 742, 746, 750`): refutes the
   un-halved $\mathcal{V}_1(\varphi)(s)\,h^{2r}$ formula on `quadraticRankOneKernel`.
2. `erratum_2_sign_and_half_in_zeta2r` (Theorem 3.4 proof, `main.tex:906`): refutes
   $\zeta_{2r} = \mathcal{A}_{2r}\varphi + \mathcal{V}_1(\varphi)$ on `quadraticRankOneKernel`.
3. `erratum_3_richardson_exponent_2r_vs_4r` (Eq. (3.17), `main.tex:916`): refutes the $2^{4r}$
   Richardson extrapolation weight on `quadraticRankOneKernel`.
4. `erratum_4_insufficient_regularity_G4_r` (Theorem 3.4 & Eq. (3.17), `main.tex:889, 916`):
constructs
   $\kappa(s, t, u) = \frac{1}{2}|t|^{3/2} u \in \mathscr{G}_4(1, 0)$ with $\varphi(t) = t$ and
   $f(s) = s - \frac{1}{7} \in C^\infty([0, 1])$, refuting both the $O(h^4)$ remainder of
   Theorem 3.4 and the $O(h^4)$ Richardson extrapolation rate of Eq. (3.17) under $d = r = 1$.
5. `erratum_5_coeffA2r_sign_and_spurious_factor` (`main.tex:412-415`): refutes both the missing
   outer minus sign and the extraneous $(t)$ factor in the displayed formula for
   $\mathcal{A}_{2r}\varphi(s)$.
6. `erratum_6_transposed_operator_norm_bounds` (Eq. (2.9), `main.tex:386, 389`): refutes both
   transposed $s \leftrightarrow t$ column-sum operator-norm bounds on $L^\infty([0, 1])$.

## Main declarations

* `Papers.«arxiv-2012.08879».erratum_1_missing_half_in_prop_1`,
  `Papers.«arxiv-2012.08879».erratum_2_sign_and_half_in_zeta2r`,
  `Papers.«arxiv-2012.08879».erratum_3_richardson_exponent_2r_vs_4r`,
  `Papers.«arxiv-2012.08879».erratum_4_insufficient_regularity_G4_r`,
  `Papers.«arxiv-2012.08879».erratum_5_coeffA2r_sign_and_spurious_factor`,
  `Papers.«arxiv-2012.08879».erratum_6_transposed_operator_norm_bounds`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 2.3 (Eq. (2.9), Eq. (2.10)),
  * Section 3 (Proposition 3.1, Theorem 3.4, Eq. (3.17)).

## Formalization notes

* Formally refutes Items 1–6 in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal NNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Asymptotic Refutations of Errata 1, 2, and 3 on `quadraticRankOneKernel` -/

/-- **Note 1 (Proposition 3.1, `main.tex:708, 742, 746, 750`)**:
on the genuine nonlinear Urysohn integral equation $\kappa(s, t, u) = \frac{1}{8} u^2$,
$\varphi(t) = t$, $f(s) = s - \frac{1}{24}$, $r = 1$, all hypotheses of Proposition 3.1 hold with
$\mathcal{V}_1(\varphi)(0) = \frac{1}{42} \neq 0$, whereas the un-halved expansion claimed in
`main.tex:708` fails at order $O(h^{2r+2}) = O(h^4)$. -/
theorem erratum_1_missing_half_in_prop_1 :
    let K := quadraticRankOneKernel 4
    let f := quadraticRankOneRhs
    let phi := quadraticRankOneSol
    let xS := quadraticRankOneIterSol
    let hphi_cd := (contDiffOn_of_isUrysohnSolution K (quadraticRankOneRhs_contDiffOn 4)
      quadraticRankOneSol_measurable quadraticRankOneSol_bdd (quadraticRankOne_isUrysohnSolution 4))
    let φt : ℝ → ℝ := extendUnitIcc 4 phi
    let hφt_cd : ContDiff ℝ 4 φt := contDiff_extendUnitIcc 4 hphi_cd
    let hne' := (notEigenvalueOne_ellStar_extendUnitIcc K hphi_cd
      (quadraticRankOne_notEigenvalueOne 4))
    let M : GreenKernel2D 2 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
    let Q : GreenKernel2D 2 := (K.qStar φt hφt_cd).ofLe (by omega)
    let W₂ : GreenKernel2D 2 := composedGreenKernel M Q
    IsUrysohnSolution K.κ f phi ∧
    (∀ n ≥ 1, IsIteratedGalerkinSolution K.κ 1 n f (xS n)) ∧
    coeffV1 1 W₂.toFun φt 0 = 1 / 42 ∧
    ¬ ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ s ∈ unitIcc,
        let xG := piecewiseLegendreProj 1 n (xS n)
        |resolventOp M.toFun
            (fun t ↦ urysohnOp K.κ xG t - urysohnOp K.κ phi t -
              urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t) s -
          coeffV1 1 W₂.toFun φt s * (gridStep n) ^ 2| ≤ C * (gridStep n) ^ 4 := by
  intro K f phi xS hphi_cd φt hφt_cd hne' M Q W₂
  have hrc := quadraticRankOne_resolvent_and_coeffs 4 le_rfl
  have hV1_0 : coeffV1 1 W₂.toFun φt 0 = 1 / 42 := hrc.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨quadraticRankOne_isUrysohnSolution 4,
    fun n hn ↦ quadraticRankOne_isIteratedGalerkinSolution 4 hn, hV1_0, ?_⟩
  rintro ⟨C_bad, N_bad, _, _, hbad⟩
  obtain ⟨C_true, N_true, _, _, htrue⟩ :=
    prop_3_1_nonlinear_taylor_expansion (d := 4) (r := 1) le_rfl (by omega) K
      (quadraticRankOneRhs_contDiffOn 4) quadraticRankOneSol_measurable quadraticRankOneSol_bdd
      (quadraticRankOne_notEigenvalueOne 4) (quadraticRankOne_isUrysohnSolution 4)
      quadraticRankOneIterSol_measurable quadraticRankOneIterSol_bdd
      ⟨1, Nat.one_pos, fun n hn ↦ quadraticRankOne_isIteratedGalerkinSolution 4 hn⟩
      quadraticRankOne_conv
  have heq := eq_of_abs_sub_mul_gridStep_sq_le
    (a := (1 / 2 : ℝ) * coeffV1 1 W₂.toFun φt 0) (b := coeffV1 1 W₂.toFun φt 0)
    (C := C_true + C_bad) (N₀ := max N_true N_bad) fun n hn ↦ by
      have h0 : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
      have h1 := htrue n (le_trans (le_max_left _ _) hn) 0 h0
      have h2 := hbad n (le_trans (le_max_right _ _) hn) 0 h0
      set val := resolventOp M.toFun
        (fun t ↦ urysohnOp K.κ (piecewiseLegendreProj 1 n (xS n)) t - urysohnOp K.κ phi t -
          urysohnDeriv1 K.κ phi (fun u ↦ piecewiseLegendreProj 1 n (xS n) u - phi u) t) 0
      have h1' : |val - (1 / 2 : ℝ) * coeffV1 1 W₂.toFun φt 0 * (gridStep n) ^ 2| ≤
          C_true * (gridStep n) ^ 4 := by
        simpa only [Nat.reduceMul, Nat.reduceAdd] using h1
      have h2' : |val - coeffV1 1 W₂.toFun φt 0 * (gridStep n) ^ 2| ≤ C_bad * (gridStep n) ^ 4 :=
        h2
      rw [abs_sub_comm] at h1'
      have htri := abs_sub_le ((1 / 2 : ℝ) * coeffV1 1 W₂.toFun φt 0 * (gridStep n) ^ 2) val
        (coeffV1 1 W₂.toFun φt 0 * (gridStep n) ^ 2)
      linarith
  rw [hV1_0] at heq; norm_num at heq

/-- **Note 2 (Theorem 3.4 proof, `main.tex:906`)**:
on the genuine nonlinear Urysohn integral equation $\kappa(s, t, u) = \frac{1}{8} u^2$,
$\varphi(t) = t$, $f(s) = s - \frac{1}{24}$, $r = 1$, all hypotheses of Theorem 3.4 hold, whereas
the printed leading coefficient $\zeta_{2r}^{\text{paper}} = \mathcal{A}_{2r}\varphi +
\mathcal{V}_1(\varphi) = \frac{1}{21}$ (`main.tex:906`) fails the $O(h^4)$ asymptotic expansion
(the true coefficient is $\zeta_2 = \mathcal{A}_2\varphi - \frac{1}{2}\mathcal{V}_1(\varphi) =
\frac{1}{84}$). -/
theorem erratum_2_sign_and_half_in_zeta2r :
    let K := quadraticRankOneKernel 4
    let f := quadraticRankOneRhs
    let phi := quadraticRankOneSol
    let xS := quadraticRankOneIterSol
    let hphi_cd := (contDiffOn_of_isUrysohnSolution K (quadraticRankOneRhs_contDiffOn 4)
      quadraticRankOneSol_measurable quadraticRankOneSol_bdd (quadraticRankOne_isUrysohnSolution 4))
    let φt : ℝ → ℝ := extendUnitIcc 4 phi
    let hφt_cd : ContDiff ℝ 4 φt := contDiff_extendUnitIcc 4 hphi_cd
    let hne' := (notEigenvalueOne_ellStar_extendUnitIcc K hphi_cd
      (quadraticRankOne_notEigenvalueOne 4))
    let M : GreenKernel2D 4 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe le_rfl
    let M2 : GreenKernel2D 2 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
    let Q2 : GreenKernel2D 2 := (K.qStar φt hφt_cd).ofLe (by omega)
    let W₂ : GreenKernel2D 2 := composedGreenKernel M2 Q2
    IsUrysohnSolution K.κ f phi ∧
    (∀ n ≥ 1, IsIteratedGalerkinSolution K.κ 1 n f (xS n)) ∧
    zeta2r 1 M W₂ φt 0 = 1 / 84 ∧
    ¬ ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ i ≤ n,
        |xS n (gridPt n i) - phi (gridPt n i) -
          (-(coeffA2r 1 M φt (gridPt n i) + coeffV1 1 W₂.toFun φt (gridPt n i)) *
            (gridStep n) ^ 2)| ≤ C * (gridStep n) ^ 4 := by
  intro K f phi xS hphi_cd φt hφt_cd hne' M M2 Q2 W₂
  have hrc := quadraticRankOne_resolvent_and_coeffs 4 le_rfl
  have hA2_0 : coeffA2r 1 M φt 0 = 1 / 42 := hrc.2.2.2.1
  have hV1_0 : coeffV1 1 W₂.toFun φt 0 = 1 / 42 := hrc.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨quadraticRankOne_isUrysohnSolution 4,
    fun n hn ↦ quadraticRankOne_isIteratedGalerkinSolution 4 hn, hrc.2.2.2.2, ?_⟩
  rintro ⟨C_bad, N_bad, _, _, hbad⟩
  have heq := eq_of_abs_sub_mul_gridStep_sq_le
    (a := -(1 / 84 : ℝ)) (b := -(coeffA2r 1 M φt 0 + coeffV1 1 W₂.toFun φt 0))
    (C := 1 + C_bad) (N₀ := max 1 N_bad) fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn_bad : N_bad ≤ n := le_trans (le_max_right _ _) hn
      have h1 := quadraticRankOneErr_asymptotic hn1
      have h2 := hbad n hn_bad 0 (Nat.zero_le n)
      rw [gridPt_zero] at h2
      have hx0 : xS n 0 - phi 0 = quadraticRankOneErr n := by
        simp [xS, quadraticRankOneIterSol_def, phi, quadraticRankOneSol_def]
      rw [hx0] at h2
      have htri := abs_sub_le (-(1 / 84 : ℝ) * (gridStep n) ^ 2) (quadraticRankOneErr n)
        (-(coeffA2r 1 M φt 0 + coeffV1 1 W₂.toFun φt 0) * (gridStep n) ^ 2)
      rw [abs_sub_comm] at h1
      linarith
  rw [hA2_0, hV1_0] at heq
  norm_num at heq

/-- **Note 3 (Eq. (3.17), `main.tex:916-920`)**:
on the genuine nonlinear Urysohn integral equation $\kappa(s, t, u) = \frac{1}{8} u^2$,
$\varphi(t) = t$, $f(s) = s - \frac{1}{24}$, $r = 1$, Richardson extrapolation with the sharp
weight $2^{2r} = 4$ (`richardsonExtrap 1`) achieves $O(h^4)$, whereas the printed weight
$2^{4r} = 16$ in `main.tex:916` leaves a non-vanishing $-\frac{1}{420} h^2$ error and fails
$O(h^4)$. -/
theorem erratum_3_richardson_exponent_2r_vs_4r :
    let K := quadraticRankOneKernel 4
    let f := quadraticRankOneRhs
    let phi := quadraticRankOneSol
    let xS := quadraticRankOneIterSol
    IsUrysohnSolution K.κ f phi ∧
    (∀ n ≥ 1, IsIteratedGalerkinSolution K.κ 1 n f (xS n)) ∧
    (∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ i ≤ n,
      |richardsonExtrap 1 xS n (gridPt n i) - phi (gridPt n i)| ≤ C * (gridStep n) ^ 4) ∧
    ¬ ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ i ≤ n,
        |((2 : ℝ) ^ (4 * 1) * xS (2 * n) (gridPt n i) - xS n (gridPt n i)) /
            ((2 : ℝ) ^ (4 * 1) - 1) - phi (gridPt n i)| ≤ C * (gridStep n) ^ 4 := by
  intro K f phi xS
  have hgood := thm_3_5_richardson_extrapolation (d := 4) (r := 1) le_rfl le_rfl K
    (quadraticRankOneRhs_contDiffOn 4) quadraticRankOneSol_measurable quadraticRankOneSol_bdd
    (quadraticRankOne_notEigenvalueOne 4) (quadraticRankOne_isUrysohnSolution 4)
    quadraticRankOneIterSol_measurable quadraticRankOneIterSol_bdd
    ⟨1, Nat.one_pos, fun n hn ↦ quadraticRankOne_isIteratedGalerkinSolution 4 hn⟩
    quadraticRankOne_conv
  refine ⟨quadraticRankOne_isUrysohnSolution 4,
    fun n hn ↦ quadraticRankOne_isIteratedGalerkinSolution 4 hn, hgood, ?_⟩
  rintro ⟨C_bad, N_bad, _, _, hbad⟩
  have heq := eq_of_abs_sub_mul_gridStep_sq_le
    (a := -(1 / 420 : ℝ)) (b := 0) (C := 1 + C_bad) (N₀ := max 1 N_bad) fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : 1 ≤ 2 * n := by omega
      have hn_bad : N_bad ≤ n := le_trans (le_max_right _ _) hn
      have h_n := quadraticRankOneErr_asymptotic hn1
      have h_2n := quadraticRankOneErr_asymptotic hn2
      have hstep_2n : gridStep (2 * n) = gridStep n / 2 := by
        rw [gridStep_def, gridStep_def]; push_cast; ring
      rw [hstep_2n] at h_2n
      have hb0 := hbad n hn_bad 0 (Nat.zero_le n)
      rw [gridPt_zero] at hb0
      set ex_bad : ℝ :=
        ((2 : ℝ) ^ (4 * 1) * xS (2 * n) 0 - xS n 0) / ((2 : ℝ) ^ (4 * 1) - 1) - phi 0
      have hb0' : |ex_bad| ≤ C_bad * (gridStep n) ^ 4 := hb0
      have hex_eq : ex_bad - (-(1 / 420 : ℝ) * (gridStep n) ^ 2) =
          (16 * (quadraticRankOneErr (2 * n) - (-(1 / 84 : ℝ) * (gridStep n / 2) ^ 2)) -
            (quadraticRankOneErr n - (-(1 / 84 : ℝ) * (gridStep n) ^ 2))) / 15 := by
        dsimp only [ex_bad, xS, phi]
        rw [quadraticRankOneIterSol_def, quadraticRankOneIterSol_def, quadraticRankOneSol_def]
        norm_num; ring
      have hex_rem : |-(1 / 420 : ℝ) * (gridStep n) ^ 2 - ex_bad| ≤ (gridStep n) ^ 4 := by
        rw [abs_sub_comm, hex_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 15)]
        have htri1 := abs_sub_le
          (16 * (quadraticRankOneErr (2 * n) - (-(1 / 84 : ℝ) * (gridStep n / 2) ^ 2))) 0
          (quadraticRankOneErr n - (-(1 / 84 : ℝ) * (gridStep n) ^ 2))
        rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at htri1
        have h_2n' : 16 * |quadraticRankOneErr (2 * n) - (-(1 / 84 : ℝ) * (gridStep n / 2) ^ 2)| ≤
            (gridStep n) ^ 4 := by
          have : 16 * (gridStep n / 2) ^ 4 = (gridStep n) ^ 4 := by ring
          linarith
        have hp4_nn : 0 ≤ (gridStep n) ^ 4 := pow_nonneg (gridStep_nonneg n) 4
        linarith
      have htri2 := abs_sub_le (-(1 / 420 : ℝ) * (gridStep n) ^ 2) ex_bad (0 * (gridStep n) ^ 2)
      simp only [zero_mul, sub_zero] at htri2 ⊢
      linarith
  norm_num at heq

/-! ### 2. Counterexample to Theorem 3.4 & Eq. (3.17) under $C^{2r}$ / $\mathscr{G}_4(r, 0)$ -/

/-- The $C^1(\mathbb{R})$ function $|t|^{3/2} = |t|\sqrt{|t|}$, whose second derivative is
unbounded near $t = 0$ ($|t|^{-1/2} \notin C^0$). -/
def absPowThreeHalves (t : ℝ) : ℝ := |t| * Real.sqrt |t|

lemma absPowThreeHalves_def (t : ℝ) : absPowThreeHalves t = |t| * Real.sqrt |t| := rfl

/-- Exact first derivative $\frac{3}{2}\,\mathrm{sgn}(t)\sqrt{|t|}$ of `absPowThreeHalves`. -/
def absPowThreeHalvesDeriv (t : ℝ) : ℝ :=
  if 0 ≤ t then (3 / 2 : ℝ) * Real.sqrt t else -(3 / 2 : ℝ) * Real.sqrt (-t)

lemma absPowThreeHalvesDeriv_def (t : ℝ) :
    absPowThreeHalvesDeriv t =
      if 0 ≤ t then (3 / 2 : ℝ) * Real.sqrt t else -(3 / 2 : ℝ) * Real.sqrt (-t) := rfl

lemma hasDerivAt_absPowThreeHalves (t : ℝ) :
    HasDerivAt absPowThreeHalves (absPowThreeHalvesDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : absPowThreeHalves =ᶠ[𝓝 t] fun x ↦ (-x) * Real.sqrt (-x) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun x hx ↦ by
        rw [absPowThreeHalves_def, abs_of_neg hx]
    have hneg_pos : 0 < -t := neg_pos.mpr ht
    have hsq_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr hneg_pos
    have hd1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (-x))
        ((1 / (2 * Real.sqrt (-t))) * (-1)) t :=
      (Real.hasDerivAt_sqrt hneg_pos.ne').comp t hd1
    have hd_prod := (hd1.mul hd2).congr_of_eventuallyEq hev
    refine hd_prod.congr_deriv ?_
    rw [absPowThreeHalvesDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]
    have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt hneg_pos.le
    field_simp [hsq_pos.ne']
    ring_nf; linarith [hsq]
  · rw [absPowThreeHalvesDeriv_def, ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn),
      Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm_tend : Tendsto (fun x : ℝ ↦ Real.sqrt |x|) (𝓝 0) (𝓝 0) :=
      (Real.continuous_sqrt.comp continuous_abs).tendsto' 0 0 (by simp)
    refine squeeze_zero_norm (fun x ↦ ?_) (hnorm_tend.mono_left nhdsWithin_le_nhds)
    rw [zero_add, absPowThreeHalves_def, absPowThreeHalves_def, abs_zero, zero_mul, sub_zero,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hax : |x| ≠ 0 := abs_ne_zero.mpr hx
      rw [← mul_assoc, inv_mul_cancel₀ hax, one_mul]
  · have hev : absPowThreeHalves =ᶠ[𝓝 t] fun x ↦ x * Real.sqrt x :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x hx ↦ by
        have hx0 : 0 < x := hx
        rw [absPowThreeHalves_def, abs_of_pos hx0]
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hd_prod := ((hasDerivAt_id t).mul (Real.hasDerivAt_sqrt ht.ne')).congr_of_eventuallyEq hev
    refine hd_prod.congr_deriv ?_
    rw [absPowThreeHalvesDeriv_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ht.le hn)]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    dsimp only [id]
    field_simp [hsq_pos.ne']
    ring_nf; linarith [hsq]

lemma continuous_absPowThreeHalvesDeriv : Continuous absPowThreeHalvesDeriv := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : absPowThreeHalvesDeriv =ᶠ[𝓝 x] fun y ↦ -(3 / 2 : ℝ) * Real.sqrt (-y) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by
        have hy0 : y < 0 := hy
        rw [absPowThreeHalvesDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy0))]
    exact ((continuous_const.mul (Real.continuous_sqrt.comp continuous_neg)).continuousAt).congr
      hev.symm
  · rw [ContinuousAt, absPowThreeHalvesDeriv_def, ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn),
      Real.sqrt_zero, mul_zero]
    have hnorm_tend : Tendsto (fun y : ℝ ↦ (3 / 2 : ℝ) * Real.sqrt |y|) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).tendsto' 0 0 (by simp)
    refine squeeze_zero_norm (fun y ↦ ?_) hnorm_tend
    rw [absPowThreeHalvesDeriv_def, Real.norm_eq_abs]
    split_ifs with hy
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hy]
    · push Not at hy
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg hy]
  · have hev : absPowThreeHalvesDeriv =ᶠ[𝓝 x] fun y ↦ (3 / 2 : ℝ) * Real.sqrt y :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
        have hy0 : 0 < y := hy
        rw [absPowThreeHalvesDeriv_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hy0.le hn)]
    exact ((continuous_const.mul Real.continuous_sqrt).continuousAt).congr hev.symm

lemma contDiff_one_absPowThreeHalves : ContDiff ℝ 1 absPowThreeHalves := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_absPowThreeHalves x).differentiableAt, ?_⟩
  have hderiv : deriv absPowThreeHalves = absPowThreeHalvesDeriv :=
    funext fun x ↦ (hasDerivAt_absPowThreeHalves x).deriv
  rw [hderiv]
  exact continuous_absPowThreeHalvesDeriv

private lemma iteratedDeriv_lin_1 (c u : ℝ) :
    iteratedDeriv 1 (fun v : ℝ ↦ c * v) u = c := by
  rw [iteratedDeriv_one]
  exact (((hasDerivAt_id u).const_mul c).congr_deriv (mul_one c)).deriv

private lemma iteratedDeriv_lin_2 (c u : ℝ) :
    iteratedDeriv 2 (fun v : ℝ ↦ c * v) u = 0 := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_lin_1 c)]; simp

private lemma iteratedDeriv_lin_3 (c u : ℝ) :
    iteratedDeriv 3 (fun v : ℝ ↦ c * v) u = 0 := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_lin_2 c)]; simp

private lemma iteratedDeriv_lin_4 (c u : ℝ) :
    iteratedDeriv 4 (fun v : ℝ ↦ c * v) u = 0 := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_lin_3 c)]; simp

/-- Genuine `GreenUrysohnKernel 1` ($\kappa \in \mathscr{G}_4(1, 0)$) given by
$\kappa(s, t, u) = \frac{1}{2}|t|^{3/2} u$, satisfying the literal regularity hypothesis of
Theorem 3.4 (`main.tex:889`) for $r = 1$, while failing $\kappa \in \mathscr{G}_4(4, 0)$. -/
def c1GreenUrysohnKernel : GreenUrysohnKernel 1 where
  κ _ t u := ((1 / 2 : ℝ) * absPowThreeHalves t) * u
  κ₁ _ t u := ((1 / 2 : ℝ) * absPowThreeHalves t) * u
  κ₂ _ t u := ((1 / 2 : ℝ) * absPowThreeHalves t) * u
  ℓ₁ _ t _ := (1 / 2 : ℝ) * absPowThreeHalves t
  ℓ₂ _ t _ := (1 / 2 : ℝ) * absPowThreeHalves t
  q₁ _ _ _ := 0
  q₂ _ _ _ := 0
  contDiff_u _ _ _ _ := (contDiff_const.mul contDiff_id).of_le le_top
  continuousOn_du i hi := by
    have hc_abs : Continuous absPowThreeHalves := contDiff_one_absPowThreeHalves.continuous
    interval_cases i
    · simp only [iteratedDeriv_zero]
      exact ((continuous_const.mul (hc_abs.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_snd.comp continuous_snd)).continuousOn
    · simp_rw [iteratedDeriv_lin_1]
      exact (continuous_const.mul (hc_abs.comp (continuous_fst.comp continuous_snd))).continuousOn
    · simp_rw [iteratedDeriv_lin_2]; exact continuousOn_const
    · simp_rw [iteratedDeriv_lin_3]; exact continuousOn_const
    · simp_rw [iteratedDeriv_lin_4]; exact continuousOn_const
  contDiff_κ₁ :=
    ((contDiff_const.mul (contDiff_one_absPowThreeHalves.comp
      (contDiff_fst.comp contDiff_snd))).mul (contDiff_snd.comp contDiff_snd))
  contDiff_κ₂ :=
    ((contDiff_const.mul (contDiff_one_absPowThreeHalves.comp
      (contDiff_fst.comp contDiff_snd))).mul (contDiff_snd.comp contDiff_snd))
  contDiff_ℓ₁ :=
    contDiff_const.mul (contDiff_one_absPowThreeHalves.comp (contDiff_fst.comp contDiff_snd))
  contDiff_ℓ₂ :=
    contDiff_const.mul (contDiff_one_absPowThreeHalves.comp (contDiff_fst.comp contDiff_snd))
  contDiff_q₁ := contDiff_const
  contDiff_q₂ := contDiff_const
  κ_eq_κ₁ _ _ _ _ _ _ := rfl
  κ_eq_κ₂ _ _ _ _ _ _ := rfl
  ℓ_eq_ℓ₁ _ _ _ _ _ _ := by rw [iteratedDeriv_lin_1]
  ℓ_eq_ℓ₂ _ _ _ _ _ _ := by rw [iteratedDeriv_lin_1]
  q_eq_q₁ _ _ _ _ _ _ := by rw [iteratedDeriv_lin_2]
  q_eq_q₂ _ _ _ _ _ _ := by rw [iteratedDeriv_lin_2]

/-- Exact constant error
$\varepsilon_n = -\frac{5}{8} \int_0^1 t\sqrt{t}(t - (\pi_n \mathrm{id})(t))\,dt$
for `c1GreenUrysohnKernel` with $r = 1$, $\varphi(t) = t$, $f(s) = s - \frac{1}{7}$. -/
def c1GreenErr (n : ℕ) : ℝ :=
  if n = 0 then 0
  else -(5 / 8 : ℝ) * ∫ t in (0 : ℝ)..1,
    absPowThreeHalves t * (t - piecewiseLegendreProj 1 n id t)

lemma c1GreenErr_def (n : ℕ) :
    c1GreenErr n =
      if n = 0 then 0
      else -(5 / 8 : ℝ) * ∫ t in (0 : ℝ)..1,
        absPowThreeHalves t * (t - piecewiseLegendreProj 1 n id t) := rfl

/-- Exact iterated Galerkin solution $x_n^S(s) = s + \varepsilon_n$ for `c1GreenUrysohnKernel`. -/
def c1GreenIterSol (n : ℕ) (s : ℝ) : ℝ := s + c1GreenErr n

lemma c1GreenIterSol_def (n : ℕ) (s : ℝ) : c1GreenIterSol n s = s + c1GreenErr n := rfl

private lemma integral_absPowThreeHalves_unit :
    ∫ t in (0 : ℝ)..1, absPowThreeHalves t = 2 / 5 := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (2 / 5 : ℝ) * (t * absPowThreeHalves t))
    (f' := absPowThreeHalves) (a := 0) (b := 1)
    (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hd := ((hasDerivAt_id t).mul (hasDerivAt_absPowThreeHalves t)).const_mul (2 / 5 : ℝ)
      refine hd.congr_deriv ?_
      rw [absPowThreeHalves_def, absPowThreeHalvesDeriv_def,
        ite_eq_left_iff.mpr (fun hn ↦ absurd ht.1 hn), abs_of_nonneg ht.1]
      dsimp only [id]; ring)
    (contDiff_one_absPowThreeHalves.continuous.intervalIntegrable 0 1)
  rw [hftc, absPowThreeHalves_def]; norm_num

private lemma integral_absPowThreeHalves_mul_id_unit :
    ∫ t in (0 : ℝ)..1, absPowThreeHalves t * t = 2 / 7 := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (2 / 7 : ℝ) * (t ^ 2 * absPowThreeHalves t))
    (f' := fun t : ℝ ↦ absPowThreeHalves t * t) (a := 0) (b := 1)
    (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hd := ((hasDerivAt_pow 2 t).mul (hasDerivAt_absPowThreeHalves t)).const_mul (2 / 7 : ℝ)
      refine hd.congr_deriv ?_
      rw [absPowThreeHalves_def, absPowThreeHalvesDeriv_def,
        ite_eq_left_iff.mpr (fun hn ↦ absurd ht.1 hn), abs_of_nonneg ht.1]
      ring)
    ((contDiff_one_absPowThreeHalves.continuous.mul continuous_id).intervalIntegrable 0 1)
  rw [hftc, absPowThreeHalves_def]; norm_num

private def c1CellRem (j : ℕ) : ℝ :=
  if j = 0 then 1 / 420
  else (1 / 64 : ℝ) * ∫ τ in (0 : ℝ)..1,
    (τ ^ 2 * (1 - τ) ^ 2) / (((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ))

private lemma c1CellIntegral_eq (j : ℕ) :
    ∫ τ in (0 : ℝ)..1, ((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ) * (τ - 1 / 2) =
      (1 / 12 : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) -
        (j : ℝ) * Real.sqrt (j : ℝ)) + c1CellRem j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.sqrt_zero, Real.sqrt_one, mul_zero,
      mul_one, sub_zero, c1CellRem, ↓reduceIte]
    have hcongr : ∫ τ in (0 : ℝ)..1, τ * Real.sqrt τ * (τ - 1 / 2) =
        ∫ τ in (0 : ℝ)..1, (absPowThreeHalves τ * τ - (1 / 2 : ℝ) * absPowThreeHalves τ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le zero_le_one] at hτ
        rw [absPowThreeHalves_def, abs_of_nonneg hτ.1]; ring
    have hi1 : IntervalIntegrable (fun τ ↦ absPowThreeHalves τ * τ) volume 0 1 :=
      (contDiff_one_absPowThreeHalves.continuous.mul continuous_id).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) * absPowThreeHalves τ) volume 0 1 :=
      (continuous_const.mul contDiff_one_absPowThreeHalves.continuous).intervalIntegrable 0 1
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_absPowThreeHalves_mul_id_unit, integral_absPowThreeHalves_unit]
    norm_num
  · have hj_ne : j ≠ 0 := hj_pos.ne'
    have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
    let s : ℝ → ℝ := fun τ ↦ Real.sqrt ((j : ℝ) + τ)
    let P₁ : ℝ → ℝ := fun τ ↦ 1 / 12 + (1 / 2 : ℝ) * τ ^ 2 - (1 / 2 : ℝ) * τ
    let P₂ : ℝ → ℝ := fun τ ↦ -(1 / 8 : ℝ) * (τ - 3 * τ ^ 2 + 2 * τ ^ 3)
    let P₃ : ℝ → ℝ := fun τ ↦ (1 / 32 : ℝ) * (τ ^ 2 - 2 * τ ^ 3 + τ ^ 4)
    let G : ℝ → ℝ := fun τ ↦ P₁ τ * (s τ) ^ 3 + P₂ τ * s τ + P₃ τ * (s τ)⁻¹
    let g' : ℝ → ℝ := fun τ ↦ (τ - 1 / 2) * (s τ) ^ 3 -
      (1 / 64 : ℝ) * ((τ ^ 2 * (1 - τ) ^ 2) / (s τ) ^ 3)
    have hs_pos : ∀ τ ∈ unitIcc, 0 < s τ := fun τ hτ ↦
      Real.sqrt_pos.mpr (by linarith [hτ.1])
    have hs_sq : ∀ τ ∈ unitIcc, (s τ) ^ 2 = (j : ℝ) + τ := fun τ hτ ↦
      Real.sq_sqrt (by linarith [hτ.1])
    have hs_cube : ∀ τ ∈ unitIcc, (s τ) ^ 3 = ((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ) :=
      fun τ hτ ↦ by
        calc (s τ) ^ 3 = (s τ) ^ 2 * s τ := by ring
          _ = ((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ) := by rw [hs_sq τ hτ]
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g' τ) τ := fun τ hτ ↦ by
      rw [uIcc_of_le zero_le_one] at hτ
      have hjp_pos : 0 < (j : ℝ) + τ := by linarith [hτ.1]
      have hs_ne : s τ ≠ 0 := (hs_pos τ hτ).ne'
      have hds : HasDerivAt s (1 / (2 * s τ)) τ := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (j : ℝ) + x) 1 τ :=
          ((hasDerivAt_const τ (j : ℝ)).add (hasDerivAt_id τ)).congr_deriv (zero_add 1)
        exact ((Real.hasDerivAt_sqrt hjp_pos.ne').comp τ h1).congr_deriv (mul_one _)
      have hds3 : HasDerivAt (fun x ↦ (s x) ^ 3) (3 * (s τ) ^ 2 * (1 / (2 * s τ))) τ :=
        (hasDerivAt_pow 3 (s τ)).comp τ hds
      have hdsi : HasDerivAt (fun x ↦ (s x)⁻¹) (-(1 / (2 * s τ)) / (s τ) ^ 2) τ :=
        hds.inv hs_ne
      have hdP₁ : HasDerivAt P₁ (τ - 1 / 2) τ :=
        (((hasDerivAt_const τ (1 / 12 : ℝ)).add
          ((hasDerivAt_pow 2 τ).const_mul (1 / 2 : ℝ))).sub
          ((hasDerivAt_id τ).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
      have hdP₂ : HasDerivAt P₂ (-(1 / 8 : ℝ) * (1 - 6 * τ + 6 * τ ^ 2)) τ :=
        ((((hasDerivAt_id τ).sub ((hasDerivAt_pow 2 τ).const_mul 3)).add
          ((hasDerivAt_pow 3 τ).const_mul 2)).const_mul (-(1 / 8 : ℝ))).congr_deriv (by ring)
      have hdP₃ : HasDerivAt P₃ ((1 / 32 : ℝ) * (2 * τ - 6 * τ ^ 2 + 4 * τ ^ 3)) τ :=
        ((((hasDerivAt_pow 2 τ).sub ((hasDerivAt_pow 3 τ).const_mul 2)).add
          (hasDerivAt_pow 4 τ)).const_mul (1 / 32 : ℝ)).congr_deriv (by ring)
      have hdG := ((hdP₁.mul hds3).add (hdP₂.mul hds)).add (hdP₃.mul hdsi)
      refine hdG.congr_deriv ?_
      dsimp only [g', P₁, P₂, P₃]
      field_simp [hs_ne]; ring
    have hs_cont : ContinuousOn s unitIcc :=
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousOn
    have hg'_cont : ContinuousOn g' unitIcc := by
      refine ((continuousOn_id.sub continuousOn_const).mul (hs_cont.pow 3)).sub
        (continuousOn_const.mul (((continuousOn_id.pow 2).mul
          ((continuousOn_const.sub continuousOn_id).pow 2)).div (hs_cont.pow 3) ?_))
      intro τ hτ
      exact pow_ne_zero 3 (hs_pos τ hτ).ne'
    have hftc := integral_eq_sub_of_hasDerivAt hderiv
      (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
    have hG_diff : G 1 - G 0 =
        (1 / 12 : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) -
          (j : ℝ) * Real.sqrt (j : ℝ)) := by
      have h0 : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩
      dsimp only [G, P₁, P₂, P₃]
      rw [hs_cube 1 h1, hs_cube 0 h0]
      norm_num; ring
    have hi_lhs : IntervalIntegrable
        (fun τ ↦ ((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ) * (τ - 1 / 2)) volume 0 1 :=
      (((continuous_const.add continuous_id).mul
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).mul
        (continuous_id.sub continuous_const)).intervalIntegrable 0 1
    have hi_rem : IntervalIntegrable
        (fun τ ↦ (1 / 64 : ℝ) *
          ((τ ^ 2 * (1 - τ) ^ 2) / (((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ)))) volume 0 1 := by
      refine (continuousOn_const.mul (((continuousOn_id.pow 2).mul
        ((continuousOn_const.sub continuousOn_id).pow 2)).div
          ((continuousOn_const.add continuousOn_id).mul hs_cont) ?_)).intervalIntegrable_of_Icc
        zero_le_one
      intro τ hτ
      have hp : 0 < (j : ℝ) + τ := by linarith [hτ.1]
      exact mul_ne_zero hp.ne' (hs_pos τ hτ).ne'
    have hg'_split : ∫ τ in (0 : ℝ)..1, g' τ =
        (∫ τ in (0 : ℝ)..1, ((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ) * (τ - 1 / 2)) -
          (1 / 64 : ℝ) * ∫ τ in (0 : ℝ)..1,
            (τ ^ 2 * (1 - τ) ^ 2) / (((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ)) := by
      have hcg : ∫ τ in (0 : ℝ)..1, g' τ =
          ∫ τ in (0 : ℝ)..1,
            (((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ) * (τ - 1 / 2) -
              (1 / 64 : ℝ) *
                ((τ ^ 2 * (1 - τ) ^ 2) / (((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ)))) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le zero_le_one] at hτ
          dsimp only [g']
          rw [hs_cube τ hτ]; ring
      rw [hcg, intervalIntegral.integral_sub hi_lhs hi_rem, intervalIntegral.integral_const_mul]
    rw [c1CellRem, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne)]
    linarith

private lemma c1CellRem_nonneg (j : ℕ) : 0 ≤ c1CellRem j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp [c1CellRem]
  · rw [c1CellRem, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_pos.ne')]
    refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦ ?_)
    have hjp : 0 ≤ (j : ℝ) + τ := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith [hτ.1]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg hjp (Real.sqrt_nonneg _))

private lemma integral_tau_sq_mul_one_sub_sq :
    ∫ τ in (0 : ℝ)..1, τ ^ 2 * (1 - τ) ^ 2 = 1 / 30 := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ τ ^ 3 / 3 - τ ^ 4 / 2 + τ ^ 5 / 5)
    (f' := fun τ : ℝ ↦ τ ^ 2 * (1 - τ) ^ 2) (a := 0) (b := 1)
    (fun τ _ ↦ ((((hasDerivAt_pow 3 τ).div_const 3).sub
      ((hasDerivAt_pow 4 τ).div_const 2)).add
      ((hasDerivAt_pow 5 τ).div_const 5)).congr_deriv (by ring))
    (((continuous_pow 2).mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable 0 1)
  rw [hftc]; norm_num

private lemma c1CellRem_le_inv_j {j : ℕ} (hj : 1 ≤ j) :
    c1CellRem j ≤ (1 / 1920 : ℝ) * (1 / ((j : ℝ) * Real.sqrt (j : ℝ))) := by
  rw [c1CellRem, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hden0_pos : 0 < (j : ℝ) * Real.sqrt (j : ℝ) :=
    mul_pos hj_pos (Real.sqrt_pos.mpr hj_pos)
  have hi_lhs : IntervalIntegrable
      (fun τ ↦ (τ ^ 2 * (1 - τ) ^ 2) / (((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ))) volume 0 1 := by
    refine (((continuousOn_id.pow 2).mul ((continuousOn_const.sub continuousOn_id).pow 2)).div
      ((continuousOn_const.add continuousOn_id).mul
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousOn)
      fun τ hτ ↦ ?_).intervalIntegrable_of_Icc zero_le_one
    have hp : 0 < (j : ℝ) + τ := by linarith [hτ.1]
    exact mul_ne_zero hp.ne' (Real.sqrt_pos.mpr hp).ne'
  have hi_rhs : IntervalIntegrable
      (fun τ ↦ (1 / ((j : ℝ) * Real.sqrt (j : ℝ))) * (τ ^ 2 * (1 - τ) ^ 2)) volume 0 1 :=
    (continuous_const.mul ((continuous_pow 2).mul
      ((continuous_const.sub continuous_id).pow 2))).intervalIntegrable 0 1
  have hmono : ∫ τ in (0 : ℝ)..1,
        (τ ^ 2 * (1 - τ) ^ 2) / (((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ)) ≤
      ∫ τ in (0 : ℝ)..1,
        (1 / ((j : ℝ) * Real.sqrt (j : ℝ))) * (τ ^ 2 * (1 - τ) ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_rhs fun τ hτ ↦ ?_
    have hden_ge : (j : ℝ) * Real.sqrt (j : ℝ) ≤ ((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ) :=
      mul_le_mul (by linarith [hτ.1]) (Real.sqrt_le_sqrt (by linarith [hτ.1]))
        (Real.sqrt_nonneg _) (by linarith [hτ.1])
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hden0_pos hden_ge)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul, integral_tau_sq_mul_one_sub_sq] at hmono
  linarith

private lemma sum_c1CellRem_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 / 420 : ℝ) ≤ ∑ j ∈ Finset.range n, c1CellRem j ∧
      ∑ j ∈ Finset.range n, c1CellRem j ≤ 53 / 13440 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ']
  have h0 : c1CellRem 0 = 1 / 420 := by simp [c1CellRem]
  rw [h0]
  constructor
  · have hnn : 0 ≤ ∑ k ∈ Finset.range m, c1CellRem (k + 1) :=
      Finset.sum_nonneg fun k _ ↦ c1CellRem_nonneg (k + 1)
    linarith
  · have htail_le : ∑ k ∈ Finset.range m, c1CellRem (k + 1) ≤ 1 / 640 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
        rw [Finset.sum_range_succ']
        have hd1 : c1CellRem 1 ≤ 1 / 1920 := by
          have h1 := c1CellRem_le_inv_j le_rfl
          norm_num at h1; exact h1
        have hstep_tele : ∀ r : ℕ,
            c1CellRem (r + 2) ≤
              (1 / 960 : ℝ) *
                (1 / Real.sqrt ((r + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((r + 2 : ℕ) : ℝ)) := fun r ↦ by
          have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
          have hs1_pos : 0 < Real.sqrt ((r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hr1_pos
          have hs2_pos : 0 < Real.sqrt ((r + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hr2_pos
          have hs_le : Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ Real.sqrt ((r + 2 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (r + 1))
          have hprod_le : Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ) *
              (Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ)) ≤
              2 * ((r + 2 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ) := by
            have hp1 : Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ) ≤
                ((r + 2 : ℕ) : ℝ) := by
              calc Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ)
                  ≤ Real.sqrt ((r + 2 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_right hs_le hs2_pos.le
                _ = ((r + 2 : ℕ) : ℝ) := Real.mul_self_sqrt hr2_pos.le
            have hp2 : Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ) ≤
                2 * Real.sqrt ((r + 2 : ℕ) : ℝ) := by linarith
            calc Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ) *
                  (Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ))
                ≤ ((r + 2 : ℕ) : ℝ) * (2 * Real.sqrt ((r + 2 : ℕ) : ℝ)) :=
                  mul_le_mul hp1 hp2 (by positivity) hr2_pos.le
              _ = 2 * ((r + 2 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ) := by ring
          have hdiff_id : 1 / Real.sqrt ((r + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((r + 2 : ℕ) : ℝ) =
              1 / (Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ) *
                (Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ))) := by
            have hconj : (Real.sqrt ((r + 2 : ℕ) : ℝ) - Real.sqrt ((r + 1 : ℕ) : ℝ)) *
                (Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ)) = 1 := by
              calc (Real.sqrt ((r + 2 : ℕ) : ℝ) - Real.sqrt ((r + 1 : ℕ) : ℝ)) *
                    (Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ))
                  = Real.sqrt ((r + 2 : ℕ) : ℝ) ^ 2 - Real.sqrt ((r + 1 : ℕ) : ℝ) ^ 2 := by ring
                _ = ((r + 2 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) := by
                    rw [Real.sq_sqrt hr2_pos.le, Real.sq_sqrt hr1_pos.le]
                _ = 1 := by push_cast; ring
            have hsum_ne : Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ) ≠ 0 := by
              positivity
            field_simp [hs1_pos.ne', hs2_pos.ne', hsum_ne]
            linear_combination hconj
          have hinv_le : 1 / (((r + 2 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ)) ≤
              2 * (1 / Real.sqrt ((r + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((r + 2 : ℕ) : ℝ)) := by
            rw [hdiff_id, show 2 * (1 / (Real.sqrt ((r + 1 : ℕ) : ℝ) *
                Real.sqrt ((r + 2 : ℕ) : ℝ) *
                (Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ)))) =
              2 / (Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ) *
                (Real.sqrt ((r + 2 : ℕ) : ℝ) + Real.sqrt ((r + 1 : ℕ) : ℝ))) by ring]
            have h1 : 1 / (((r + 2 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ)) =
                2 / (2 * ((r + 2 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ)) := by
              field_simp [hr2_pos.ne', hs2_pos.ne']
            rw [h1]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod_le
          calc c1CellRem (r + 2)
              ≤ (1 / 1920 : ℝ) * (1 / (((r + 2 : ℕ) : ℝ) * Real.sqrt ((r + 2 : ℕ) : ℝ))) :=
                c1CellRem_le_inv_j (by omega)
            _ ≤ (1 / 1920 : ℝ) *
                  (2 * (1 / Real.sqrt ((r + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((r + 2 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv_le (by norm_num)
            _ = (1 / 960 : ℝ) *
                  (1 / Real.sqrt ((r + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((r + 2 : ℕ) : ℝ)) := by ring
        have htele_sum : ∀ Q : ℕ,
            ∑ r ∈ Finset.range Q,
              (1 / Real.sqrt ((r + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((r + 2 : ℕ) : ℝ)) =
            1 - 1 / Real.sqrt ((Q + 1 : ℕ) : ℝ) := fun Q ↦ by
          induction Q with
          | zero => simp
          | succ p ih => rw [Finset.sum_range_succ, ih]; ring
        have hsum_q : ∑ r ∈ Finset.range q, c1CellRem (r + 1 + 1) ≤ 1 / 960 := by
          calc ∑ r ∈ Finset.range q, c1CellRem (r + 2)
              ≤ ∑ r ∈ Finset.range q, (1 / 960 : ℝ) *
                  (1 / Real.sqrt ((r + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((r + 2 : ℕ) : ℝ)) :=
                Finset.sum_le_sum fun r _ ↦ hstep_tele r
            _ = (1 / 960 : ℝ) * (1 - 1 / Real.sqrt ((q + 1 : ℕ) : ℝ)) := by
                rw [← Finset.mul_sum, htele_sum]
            _ ≤ (1 / 960 : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left
                  (sub_le_self 1 (one_div_nonneg.mpr (Real.sqrt_nonneg _))) (by norm_num)
            _ = 1 / 960 := mul_one _
        linarith
    linarith

private lemma c1GreenErr_decomp {n : ℕ} (hn : 1 ≤ n) :
    c1GreenErr n = -(5 / 96 : ℝ) * (gridStep n) ^ 2 -
      (5 / 8 : ℝ) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) *
        ∑ j ∈ Finset.range n, c1CellRem j := by
  have hn_pos : 0 < n := hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgs_pos : 0 < gridStep n := gridStep_pos hn_pos
  rw [c1GreenErr_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  have hp_bdd : ∀ t ∈ unitIcc, |piecewiseLegendreProj 1 n id t| ≤ 1 := fun t ht ↦
    (abs_piecewiseLegendreProj_le 1 n (x := id) (M := 1)
      (fun u hu ↦ by dsimp only [id]; rw [abs_of_nonneg hu.1]; exact hu.2) ht).trans_eq
      (by norm_num)
  have hint : IntervalIntegrable
      (fun t ↦ absPowThreeHalves t * (t - piecewiseLegendreProj 1 n id t)) volume 0 1 :=
    intervalIntegrable_continuousOn_mul_bounded (Mv := 2) ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ contDiff_one_absPowThreeHalves.continuous.continuousOn
      (measurable_id.sub (measurable_piecewiseLegendreProj 1 n id))
      fun t ht ↦ (abs_sub _ _).trans
        (by rw [abs_of_nonneg ht.1]; linarith [ht.2, hp_bdd t ht])
  rw [integral_unit_eq_sum_cells hn_pos hint]
  have hcell : ∀ j ∈ Finset.range n,
      ∫ t in gridPt n j..gridPt n (j + 1),
        absPowThreeHalves t * (t - piecewiseLegendreProj 1 n id t) =
      ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) *
        ∫ τ in (0 : ℝ)..1, ((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ) * (τ - 1 / 2) := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    rw [intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j)) fun t ht ↦ by
          rw [piecewiseLegendreProj_eq_cell_on_Ioo hj_lt id ht],
      integral_cell_eq_scaled hn_pos,
      ← intervalIntegral.integral_const_mul (gridStep n),
      ← intervalIntegral.integral_const_mul ((gridStep n) ^ 3 * Real.sqrt (gridStep n))]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    have haff : (id : ℝ → ℝ) = fun u ↦ 1 * u + 0 := by ext u; simp
    rw [haff, cellLegendreProj_r1_affine, cellMap_def, absPowThreeHalves_def]
    have hjp_nn : 0 ≤ (j : ℝ) + τ := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith [hτ.1]
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hdiv_nn : 0 ≤ ((j : ℝ) + τ) / (n : ℝ) := div_nonneg hjp_nn hnr_pos.le
    rw [abs_of_nonneg hdiv_nn, gridStep_def, Real.sqrt_div hjp_nn,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [hn0, (Real.sqrt_pos.mpr hnr_pos).ne']; ring
  have htele_main : ∀ m : ℕ, ∑ j ∈ Finset.range m,
        (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) - (j : ℝ) * Real.sqrt (j : ℝ)) =
      (m : ℝ) * Real.sqrt (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum]
  have hsum_cells : ∑ j ∈ Finset.range n,
        (∫ τ in (0 : ℝ)..1, ((j : ℝ) + τ) * Real.sqrt ((j : ℝ) + τ) * (τ - 1 / 2)) =
      (1 / 12 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) + ∑ j ∈ Finset.range n, c1CellRem j := by
    simp_rw [c1CellIntegral_eq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele_main n]
  rw [hsum_cells]
  have hcancel_n : ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) * ((n : ℝ) * Real.sqrt (n : ℝ)) =
      (gridStep n) ^ 2 := by
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [gridStep_def, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [hn0, (Real.sqrt_pos.mpr hnr_pos).ne']
  linear_combination -(5 / 96 : ℝ) * hcancel_n

/-- **Note 4 (Theorem 3.4 & Eq. (3.17), `main.tex:889, 916`)**:
under the literal regularity hypothesis $f \in C^{2r}[0, 1]$ and $\kappa \in \mathscr{G}_4(r, 0)$
of Theorem 3.4 (`main.tex:889`) for $r = 1$, the concrete Urysohn integral equation with
$\kappa(s, t, u) = \frac{1}{2}|t|^{3/2} u \in \mathscr{G}_4(1, 0)$, $\varphi(t) = t$, and
$f(s) = s - \frac{1}{7} \in C^\infty([0, 1])$ satisfies all standing hypotheses (`NotEigenvalueOne`,
`IsUrysohnSolution`, `IsIteratedGalerkinSolution`, and $\|x_n^S - \varphi\|_\infty \to 0$), yet
**both** the $O(h^{2r+2}) = O(h^4)$ Richardson extrapolation rate (Eq. (3.17)) and ANY $O(h^4)$
leading-term expansion $x_n^S(0) - \varphi(0) = -\zeta_0 h^2 + O(h^4)$ (Theorem 3.4) fail. -/
theorem erratum_4_insufficient_regularity_G4_r :
    let K : GreenUrysohnKernel 1 := c1GreenUrysohnKernel
    let f : ℝ → ℝ := fun s ↦ s - 1 / 7
    let phi : ℝ → ℝ := id
    let xS : ℕ → ℝ → ℝ := c1GreenIterSol
    ContDiffOn ℝ (2 * 1 : ℕ) f unitIcc ∧
    NotEigenvalueOne (fun s t ↦ K.ell s t (phi t)) ∧
    IsUrysohnSolution K.κ f phi ∧
    (∀ n, Measurable (xS n)) ∧
    (∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B) ∧
    (∀ n ≥ 1, IsIteratedGalerkinSolution K.κ 1 n f (xS n)) ∧
    Tendsto (fun n ↦ supNormIcc (fun t ↦ xS n t - phi t)) atTop (nhds 0) ∧
    (¬ ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ i ≤ n,
        |richardsonExtrap 1 xS n (gridPt n i) - phi (gridPt n i)| ≤ C * (gridStep n) ^ 4) ∧
    (¬ ∃ (ζ₀ C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀,
        |xS n 0 - phi 0 - (-ζ₀ * (gridStep n) ^ 2)| ≤ C * (gridStep n) ^ 4) := by
  intro K f phi xS
  have hf_cd : ContDiffOn ℝ (2 * 1 : ℕ) f unitIcc :=
    ((contDiff_id.sub contDiff_const).of_le le_top).contDiffOn
  have hne : NotEigenvalueOne (fun s t ↦ K.ell s t (phi t)) := by
    intro v hv_cont hv_eig
    set Mv : ℝ := supNormIcc v
    have hMv_nn : 0 ≤ Mv := supNormIcc_nonneg v
    have hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ Mv := fun t ht ↦
      abs_le_supNormIcc (bddAbove_abs_image_of_continuousOn hv_cont) ht
    have hv_half : ∀ s ∈ unitIcc, |v s| ≤ (1 / 2 : ℝ) * Mv := fun s hs ↦ by
      rw [hv_eig s hs]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ K.ell s t (phi t) * v t) (a := 0) (b := 1) (C := (1 / 2 : ℝ) * Mv)
        fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht
          have ht' := Ioc_subset_Icc_self ht
          have hell : K.ell s t (phi t) = (1 / 2 : ℝ) * absPowThreeHalves t := by
            change iteratedDeriv 1 (fun u ↦ ((1 / 2 : ℝ) * absPowThreeHalves t) * u) (phi t) = _
            exact iteratedDeriv_lin_1 _ _
          rw [Real.norm_eq_abs, abs_mul, hell, absPowThreeHalves_def, abs_of_nonneg ht'.1]
          have h1 : |(1 / 2 : ℝ) * (t * Real.sqrt t)| ≤ 1 / 2 := by
            rw [abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg ht'.1 (Real.sqrt_nonneg _)))]
            have hsq1 : Real.sqrt t ≤ 1 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht'.2
            have hmul1 : t * Real.sqrt t ≤ 1 := by nlinarith [ht'.1, ht'.2, Real.sqrt_nonneg t]
            linarith
          exact mul_le_mul h1 (hv_bdd t ht') (abs_nonneg _) (by norm_num)
      simpa [Real.norm_eq_abs] using hbd
    have hMv_le : Mv ≤ (1 / 2 : ℝ) * Mv := supNormIcc_le (by positivity) hv_half
    intro s hs
    exact abs_nonpos_iff.mp ((hv_bdd s hs).trans_eq (by linarith))
  have hsol_phi : IsUrysohnSolution K.κ f phi := fun s _ ↦ by
    simp only [f, phi, id, urysohnOp_apply]
    have hc : ∫ t in (0 : ℝ)..1, K.κ s t t =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, absPowThreeHalves t * t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        change ((1 / 2 : ℝ) * absPowThreeHalves t) * t = _; ring
    rw [hc, integral_absPowThreeHalves_mul_id_unit]; ring
  have hxS_meas : ∀ n, Measurable (xS n) := fun n ↦ measurable_id.add_const _
  have hxS_bdd : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B := fun n ↦
    ⟨1 + |c1GreenErr n|, fun t ht ↦ by
      dsimp only [xS]; rw [c1GreenIterSol_def]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg ht.1]; linarith [ht.2])⟩
  have hxS_sol : ∀ n ≥ 1, IsIteratedGalerkinSolution K.κ 1 n f (xS n) := fun n hn s _ ↦ by
    have hn_pos : 0 < n := hn
    dsimp only [f, xS]
    rw [urysohnOp_apply, c1GreenIterSol_def]
    have hp_eq : ∀ t ∈ unitIcc, piecewiseLegendreProj 1 n (c1GreenIterSol n) t =
        piecewiseLegendreProj 1 n id t + c1GreenErr n := fun t ht ↦ by
      rw [piecewiseLegendreProj_def, piecewiseLegendreProj_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      have haff1 : c1GreenIterSol n = fun u ↦ 1 * u + c1GreenErr n := by
        ext u; simp [c1GreenIterSol_def]
      have haff2 : (id : ℝ → ℝ) = fun u ↦ 1 * u + 0 := by ext u; simp
      rw [haff1, haff2, cellLegendreProj_r1_affine, cellLegendreProj_r1_affine]; ring
    have hp_id_bdd : ∀ t ∈ unitIcc, |piecewiseLegendreProj 1 n id t| ≤ 1 := fun t ht ↦
      (abs_piecewiseLegendreProj_le 1 n (x := id) (M := 1)
        (fun u hu ↦ by dsimp only [id]; rw [abs_of_nonneg hu.1]; exact hu.2) ht).trans_eq
        (by norm_num)
    have hc_abs : Continuous absPowThreeHalves := contDiff_one_absPowThreeHalves.continuous
    have hi_id : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * (absPowThreeHalves t * t)) volume 0 1 :=
      (continuous_const.mul (hc_abs.mul continuous_id)).intervalIntegrable 0 1
    have hi_diff : IntervalIntegrable
        (fun t ↦ (1 / 2 : ℝ) * (absPowThreeHalves t * (t - piecewiseLegendreProj 1 n id t)))
        volume 0 1 :=
      (intervalIntegrable_continuousOn_mul_bounded
        (F := fun t ↦ (1 / 2 : ℝ) * absPowThreeHalves t)
        (v := fun t ↦ t - piecewiseLegendreProj 1 n id t) (Mv := 2)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (continuous_const.mul hc_abs).continuousOn
        (measurable_id.sub (measurable_piecewiseLegendreProj 1 n id))
        fun t ht ↦ (abs_sub _ _).trans
          (by rw [abs_of_nonneg ht.1]; linarith [ht.2, hp_id_bdd t ht])).congr fun _ _ ↦ by ring
    have hi_const : IntervalIntegrable
        (fun t ↦ ((1 / 2 : ℝ) * c1GreenErr n) * absPowThreeHalves t) volume 0 1 :=
      (continuous_const.mul hc_abs).intervalIntegrable 0 1
    have hint_eq : ∫ t in (0 : ℝ)..1, K.κ s t (piecewiseLegendreProj 1 n (c1GreenIterSol n) t) =
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, absPowThreeHalves t * t) -
        ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
          absPowThreeHalves t * (t - piecewiseLegendreProj 1 n id t)) +
        ((1 / 2 : ℝ) * c1GreenErr n) * ∫ t in (0 : ℝ)..1, absPowThreeHalves t := by
      have hcongr : ∫ t in (0 : ℝ)..1, K.κ s t (piecewiseLegendreProj 1 n (c1GreenIterSol n) t) =
          ∫ t in (0 : ℝ)..1,
            (((1 / 2 : ℝ) * (absPowThreeHalves t * t) -
              (1 / 2 : ℝ) * (absPowThreeHalves t * (t - piecewiseLegendreProj 1 n id t))) +
              ((1 / 2 : ℝ) * c1GreenErr n) * absPowThreeHalves t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht
          change ((1 / 2 : ℝ) * absPowThreeHalves t) *
            piecewiseLegendreProj 1 n (c1GreenIterSol n) t = _
          rw [hp_eq t ht]; ring
      rw [hcongr, intervalIntegral.integral_add (hi_id.sub hi_diff) hi_const,
        intervalIntegral.integral_sub hi_id hi_diff,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hint_eq, integral_absPowThreeHalves_mul_id_unit, integral_absPowThreeHalves_unit]
    set I_n : ℝ := ∫ t in (0 : ℝ)..1, absPowThreeHalves t * (t - piecewiseLegendreProj 1 n id t)
    have herr_def : c1GreenErr n = -(5 / 8 : ℝ) * I_n := by
      rw [c1GreenErr_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rw [herr_def]; ring
  have hxS_conv : Tendsto (fun n ↦ supNormIcc (fun t ↦ xS n t - phi t)) atTop (nhds 0) := by
    have hgs_tend : Tendsto gridStep atTop (nhds 0) := by
      rw [show gridStep = fun n : ℕ ↦ 1 / (n : ℝ) from funext gridStep_def]
      exact tendsto_one_div_atTop_nhds_zero_nat
    refine squeeze_zero' (Eventually.of_forall fun n ↦ supNormIcc_nonneg _)
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) hgs_tend
    refine supNormIcc_le (gridStep_nonneg n) fun t _ ↦ ?_
    dsimp only [xS, phi, id]
    rw [c1GreenIterSol_def, add_sub_cancel_left, c1GreenErr_decomp hn]
    have hb := sum_c1CellRem_bounds hn
    have hgs_nn : 0 ≤ gridStep n := gridStep_nonneg n
    have hgs_le1 : gridStep n ≤ 1 := gridStep_le_one hn
    have hsq_le1 : Real.sqrt (gridStep n) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hgs_le1
    have hp2 : (gridStep n) ^ 2 ≤ gridStep n := by nlinarith
    have hp3 : (gridStep n) ^ 3 * Real.sqrt (gridStep n) ≤ gridStep n := by
      have hp3_1 : (gridStep n) ^ 3 ≤ gridStep n := by nlinarith
      calc (gridStep n) ^ 3 * Real.sqrt (gridStep n)
          ≤ gridStep n * 1 := mul_le_mul hp3_1 hsq_le1 (Real.sqrt_nonneg _) hgs_nn
        _ = gridStep n := mul_one _
    have hval_nonpos : -(5 / 96 : ℝ) * (gridStep n) ^ 2 -
        (5 / 8 : ℝ) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) *
          ∑ j ∈ Finset.range n, c1CellRem j ≤ 0 := by
      have : 0 ≤ (5 / 8 : ℝ) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) *
          ∑ j ∈ Finset.range n, c1CellRem j :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hgs_nn 3)
          (Real.sqrt_nonneg _))) (by linarith [hb.1])
      nlinarith [sq_nonneg (gridStep n)]
    rw [abs_of_nonpos hval_nonpos]
    have hrem_prod : ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) *
        ∑ j ∈ Finset.range n, c1CellRem j ≤ (53 / 13440 : ℝ) * gridStep n := by
      calc ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) * ∑ j ∈ Finset.range n, c1CellRem j
          ≤ gridStep n * (53 / 13440) :=
            mul_le_mul hp3 hb.2 (by linarith [hb.1]) hgs_nn
        _ = (53 / 13440 : ℝ) * gridStep n := mul_comm _ _
    linarith
  have hno_rich : ¬ ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ i ≤ n,
      |richardsonExtrap 1 xS n (gridPt n i) - phi (gridPt n i)| ≤ C * (gridStep n) ^ 4 := by
    rintro ⟨C, N₀, hC_nn, _, hC⟩
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((17920 / 3 : ℝ) * C) ^ 2)
    let n : ℕ := max (max N₀ 1) N₁
    have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hn2 : 1 ≤ 2 * n := by omega
    have hn_N₁ : N₁ ≤ n := le_max_right _ _
    have hnr_gt : (((17920 / 3 : ℝ) * C) ^ 2) < (n : ℝ) :=
      hN₁.trans_le (Nat.cast_le.mpr hn_N₁)
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hgs_pos : 0 < gridStep n := gridStep_pos hn1
    have hsq_gs_pos : 0 < Real.sqrt (gridStep n) := Real.sqrt_pos.mpr hgs_pos
    have hb0 := hC n hn_N₀ 0 (Nat.zero_le n)
    rw [gridPt_zero] at hb0
    have hstep_2n : gridStep (2 * n) = gridStep n / 2 := by
      rw [gridStep_def, gridStep_def]; push_cast; ring
    have hsq_2n : Real.sqrt (gridStep (2 * n)) = Real.sqrt (gridStep n) / Real.sqrt 2 := by
      rw [hstep_2n, Real.sqrt_div hgs_pos.le]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_ge : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hd_n := sum_c1CellRem_bounds hn1
    have hd_2n := sum_c1CellRem_bounds hn2
    set D_n := ∑ j ∈ Finset.range n, c1CellRem j
    set D_2n := ∑ j ∈ Finset.range (2 * n), c1CellRem j
    have hex_val : richardsonExtrap 1 xS n 0 - phi 0 =
        (5 / 24 : ℝ) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) *
          (D_n - D_2n / (2 * Real.sqrt 2)) := by
      rw [richardsonExtrap_def]
      dsimp only [xS, phi, id]
      rw [c1GreenIterSol_def, c1GreenIterSol_def, zero_add, zero_add, sub_zero,
        c1GreenErr_decomp hn1, c1GreenErr_decomp hn2, hsq_2n, hstep_2n]
      norm_num
      field_simp [hs2_pos.ne']; ring
    have hD_gap : (9 / 11200 : ℝ) ≤ D_n - D_2n / (2 * Real.sqrt 2) := by
      have hdiv_le : D_2n / (2 * Real.sqrt 2) ≤ D_2n / (5 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by linarith [hd_2n.1]) (by norm_num) (by linarith)
      linarith [hd_n.1, hd_2n.2]
    have hex_ge : (3 / 17920 : ℝ) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) ≤
        richardsonExtrap 1 xS n 0 - phi 0 := by
      rw [hex_val]
      have hfac_nn : 0 ≤ (gridStep n) ^ 3 * Real.sqrt (gridStep n) := by positivity
      calc (3 / 17920 : ℝ) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n))
          = (5 / 24 : ℝ) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) * (9 / 11200 : ℝ) := by
              ring
        _ ≤ (5 / 24 : ℝ) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) *
              (D_n - D_2n / (2 * Real.sqrt 2)) :=
            mul_le_mul_of_nonneg_left hD_gap (by positivity)
    have hpow4_split : (gridStep n) ^ 4 =
        ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) * Real.sqrt (gridStep n) := by
      have hsq : Real.sqrt (gridStep n) * Real.sqrt (gridStep n) = gridStep n :=
        Real.mul_self_sqrt hgs_pos.le
      calc (gridStep n) ^ 4 = (gridStep n) ^ 3 * gridStep n := by ring
        _ = (gridStep n) ^ 3 * (Real.sqrt (gridStep n) * Real.sqrt (gridStep n)) := by rw [hsq]
        _ = ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) * Real.sqrt (gridStep n) := by ring
    have hfac_pos : 0 < (gridStep n) ^ 3 * Real.sqrt (gridStep n) := by positivity
    have hineq1 : (3 / 17920 : ℝ) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) ≤
        (C * Real.sqrt (gridStep n)) * ((gridStep n) ^ 3 * Real.sqrt (gridStep n)) := by
      have habs : richardsonExtrap 1 xS n 0 - phi 0 ≤
          |richardsonExtrap 1 xS n 0 - phi 0| := le_abs_self _
      have hle4 := (hex_ge.trans habs).trans hb0
      rw [hpow4_split] at hle4
      linarith
    have hsq_le : 3 / 17920 ≤ C * Real.sqrt (gridStep n) :=
      le_of_mul_le_mul_right hineq1 hfac_pos
    have hsq_n_le : Real.sqrt (n : ℝ) ≤ (17920 / 3 : ℝ) * C := by
      rw [gridStep_def, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsq_le
      have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr_pos
      have h1 : (3 / 17920 : ℝ) * Real.sqrt (n : ℝ) ≤ C := by
        calc (3 / 17920 : ℝ) * Real.sqrt (n : ℝ)
            ≤ (C * (1 / Real.sqrt (n : ℝ))) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_right hsq_le hsn_pos.le
          _ = C := by field_simp [hsn_pos.ne']
      linarith
    have hn_le_sq : (n : ℝ) ≤ ((17920 / 3 : ℝ) * C) ^ 2 := by
      have hsq_eq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnr_pos.le
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_n_le 2
      linarith
    linarith
  have hno_zeta : ¬ ∃ (ζ₀ C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀,
      |xS n 0 - phi 0 - (-ζ₀ * (gridStep n) ^ 2)| ≤ C * (gridStep n) ^ 4 := by
    rintro ⟨ζ₀, C, N₀, hC_nn, hN₀_pos, hζ⟩
    refine hno_rich ⟨(5 / 12 : ℝ) * C, N₀, by positivity, hN₀_pos, fun n hn i _ ↦ ?_⟩
    -- Because `xS m s - phi s = c1GreenErr m` is spatially constant, the Richardson error is
    -- identical across all partition points `gridPt n i`:
    have hn2 : N₀ ≤ 2 * n := by omega
    have h_n := hζ n hn
    have h_2n := hζ (2 * n) hn2
    have hstep_2n : gridStep (2 * n) = gridStep n / 2 := by
      rw [gridStep_def, gridStep_def]; push_cast; ring
    rw [hstep_2n] at h_2n
    have hconst_err : ∀ m (s : ℝ), xS m s - phi s = xS m 0 - phi 0 := fun m s ↦ by
      dsimp only [xS, phi, id]
      rw [c1GreenIterSol_def, c1GreenIterSol_def]; ring
    have hrich_eq : richardsonExtrap 1 xS n (gridPt n i) - phi (gridPt n i) =
        (4 * (xS (2 * n) 0 - phi 0 - (-ζ₀ * (gridStep n / 2) ^ 2)) -
          (xS n 0 - phi 0 - (-ζ₀ * (gridStep n) ^ 2))) / 3 := by
      rw [richardsonExtrap_def]
      have h1 := hconst_err n (gridPt n i)
      have h2 := hconst_err (2 * n) (gridPt n i)
      norm_num; linarith
    rw [hrich_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have htri := abs_sub_le
      (4 * (xS (2 * n) 0 - phi 0 - (-ζ₀ * (gridStep n / 2) ^ 2))) 0
      (xS n 0 - phi 0 - (-ζ₀ * (gridStep n) ^ 2))
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    have h4_2n : 4 * |xS (2 * n) 0 - phi 0 - (-ζ₀ * (gridStep n / 2) ^ 2)| ≤
        (1 / 4 : ℝ) * C * (gridStep n) ^ 4 := by
      have : 4 * (C * (gridStep n / 2) ^ 4) = (1 / 4 : ℝ) * C * (gridStep n) ^ 4 := by ring
      linarith
    linarith
  exact ⟨hf_cd, hne, hsol_phi, hxS_meas, hxS_bdd, hxS_sol, hxS_conv, hno_rich, hno_zeta⟩

/-! ### 3. Refutation of Missing Sign and Spurious $(t)$ Factor in `main.tex:412-415` -/

/-- **Note 5 (`main.tex:412-415` vs Eq. (2.10) on `main.tex:408`)**:
1. Omitting the overall minus sign in `coeffA2r` (`main.tex:412-415`) fails the linear partition
   expansion Eq. (2.10) (`main.tex:408`) for $r = 1$, $m(s, t) = \frac{2}{7} t$, $\varphi(t) = t$ at
   $s = 0$.
2. Including the extraneous $(t)$ factor printed in $\int_0^1 m(s, t)(t)\varphi^{(2r)}(t)\,dt$ on
   `main.tex:412` fails Eq. (2.10) for $r = 1$, $m(s, t) = 1$, $\varphi(t) = t^2$ at $s = 0$. -/
theorem erratum_5_coeffA2r_sign_and_spurious_factor :
    let M_lin : GreenKernel2D 4 :=
      ({ toFun := fun _ t ↦ (2 / 7 : ℝ) * t
         lower := fun _ t ↦ (2 / 7 : ℝ) * t
         upper := fun _ t ↦ (2 / 7 : ℝ) * t
         continuousOn_sq := (continuous_const.mul continuous_snd).continuousOn
         contDiff_lower := (contDiff_const.mul contDiff_snd).of_le le_top
         contDiff_upper := (contDiff_const.mul contDiff_snd).of_le le_top
         eq_lower := fun _ _ _ _ _ ↦ rfl
         eq_upper := fun _ _ _ _ _ ↦ rfl })
    let M_const : GreenKernel2D 4 :=
      ({ toFun := fun _ _ ↦ 1
         lower := fun _ _ ↦ 1
         upper := fun _ _ ↦ 1
         continuousOn_sq := continuousOn_const
         contDiff_lower := contDiff_const.of_le le_top
         contDiff_upper := contDiff_const.of_le le_top
         eq_lower := fun _ _ _ _ _ ↦ rfl
         eq_upper := fun _ _ _ _ _ ↦ rfl })
    let rawA2_lin : ℝ := -coeffA2r 1 M_lin id 0
    let phi_sq : ℝ → ℝ := fun u ↦ u ^ 2
    let spuriousT_A2_quad : ℝ :=
      (-(bernoulliKernelCoeff 1 2 2 *
          (∫ t in (0 : ℝ)..1, M_const.toFun 0 t * t * iteratedDeriv 2 phi_sq t) +
        ∑ p ∈ Finset.Icc 1 1, bernoulliKernelCoeff 1 2 p *
          ((iteratedDeriv 0 (fun t ↦ M_const.upper 0 t * iteratedDeriv p phi_sq t) 1 -
              iteratedDeriv 0 (fun t ↦ M_const.lower 0 t * iteratedDeriv p phi_sq t) 0) -
            (iteratedDeriv 0 (fun t ↦ M_const.upper 0 t * iteratedDeriv p phi_sq t) 0 -
              iteratedDeriv 0 (fun t ↦ M_const.lower 0 t * iteratedDeriv p phi_sq t) 0))))
    (¬ ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀,
        |((∫ t in (0 : ℝ)..1, M_lin.toFun 0 t * id t) -
            (∫ t in (0 : ℝ)..1, M_lin.toFun 0 t * piecewiseLegendreProj 1 n id t)) -
          rawA2_lin * (gridStep n) ^ 2| ≤ C * (gridStep n) ^ 4) ∧
    (¬ ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀,
        |((∫ t in (0 : ℝ)..1, M_const.toFun 0 t * phi_sq t) -
            (∫ t in (0 : ℝ)..1, M_const.toFun 0 t * piecewiseLegendreProj 1 n phi_sq t)) -
          spuriousT_A2_quad * (gridStep n) ^ 2| ≤ C * (gridStep n) ^ 4) := by
  intro M_lin M_const rawA2_lin phi_sq spuriousT_A2_quad
  have hb21 : bernoulliKernelCoeff 1 2 1 = -(1 / 12) := by
    rw [bernoulliKernelCoeff_def]
    have hinner : ∀ τ : ℝ,
        (∫ σ in (0 : ℝ)..1, legendreKernel 1 σ τ * ((σ - τ) ^ 1 / (1 ! : ℝ)) *
          (bernoulliFun 1 τ / (1 ! : ℝ))) = -((τ - 1 / 2) ^ 2) := fun τ ↦ by
      rw [intervalIntegral.integral_mul_const]
      have hsimp : (fun σ : ℝ ↦ legendreKernel 1 σ τ * ((σ - τ) ^ 1 / (1 ! : ℝ))) =
          fun σ ↦ σ - τ := by
        ext σ; simp [legendreKernel_def, Polynomial.shiftedLegendreOrthonormal_zero]
      have hint : ∫ σ in (0 : ℝ)..1, (σ - τ) = 1 / 2 - τ := by
        have hftc := integral_eq_sub_of_hasDerivAt
          (f := fun σ : ℝ ↦ σ ^ 2 / 2 - τ * σ) (f' := fun σ : ℝ ↦ σ - τ) (a := 0) (b := 1)
          (fun σ _ ↦ (((hasDerivAt_pow 2 σ).div_const 2).sub
            ((hasDerivAt_id σ).const_mul τ)).congr_deriv (by ring))
          ((continuous_id.sub continuous_const).intervalIntegrable 0 1)
        rw [hftc]; ring
      rw [hsimp, hint, bernoulliFun_one]; norm_num; ring
    simp_rw [show 2 - 1 = 1 from rfl, hinner]
    have hftc := integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ -((τ - 1 / 2) ^ 3) / 3) (f' := fun τ : ℝ ↦ -((τ - 1 / 2) ^ 2))
      (a := 0) (b := 1)
      (fun τ _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 τ := (hasDerivAt_id τ).sub_const (1 / 2)
        have h3 := (hasDerivAt_pow 3 (τ - 1 / 2)).comp τ h1
        exact (h3.neg.div_const 3).congr_deriv (by ring))
      ((((continuous_id.sub continuous_const).pow 2).neg).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  constructor
  · rintro ⟨C_bad, N_bad, _, _, hbad⟩
    obtain ⟨C_true, _, htrue⟩ := asymptotic_M_sub_proj_partition (r := 1) le_rfl M_lin
      (phi := id) (contDiff_id.of_le le_top)
    have hA_val : coeffA2r 1 M_lin id 0 = 1 / 42 := by
      rw [coeffA2r_def]
      have hd2 : iteratedDeriv 2 (id : ℝ → ℝ) = fun _ ↦ 0 := by
        ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_id]; simp
      have hd1 : iteratedDeriv 1 (id : ℝ → ℝ) = fun _ ↦ 1 := by
        ext t; rw [iteratedDeriv_one, deriv_id]
      simp only [Nat.reduceSub, hd2, mul_zero, intervalIntegral.integral_zero,
        zero_add, Finset.Icc_self, Finset.sum_singleton, iteratedDeriv_zero, hd1, mul_one, hb21]
      dsimp only [M_lin]; norm_num
    have heq := eq_of_abs_sub_mul_gridStep_sq_le
      (a := coeffA2r 1 M_lin id 0) (b := rawA2_lin)
      (C := C_true + C_bad) (N₀ := max 1 N_bad) fun n hn ↦ by
        have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
        have hn_bad : N_bad ≤ n := le_trans (le_max_right _ _) hn
        have h1 := htrue n hn1 0 (Nat.zero_le n)
        rw [gridPt_zero] at h1
        have h1' : |((∫ t in (0 : ℝ)..1, M_lin.toFun 0 t * id t) -
              (∫ t in (0 : ℝ)..1, M_lin.toFun 0 t * piecewiseLegendreProj 1 n id t)) -
            coeffA2r 1 M_lin id 0 * (gridStep n) ^ 2| ≤ C_true * (gridStep n) ^ 4 := by
          simpa only [Nat.reduceMul, Nat.reduceAdd] using h1
        have h2 := hbad n hn_bad
        rw [abs_sub_comm] at h1'
        have htri := abs_sub_le (coeffA2r 1 M_lin id 0 * (gridStep n) ^ 2)
          ((∫ t in (0 : ℝ)..1, M_lin.toFun 0 t * id t) -
            (∫ t in (0 : ℝ)..1, M_lin.toFun 0 t * piecewiseLegendreProj 1 n id t))
          (rawA2_lin * (gridStep n) ^ 2)
        linarith
    dsimp only [rawA2_lin] at heq
    rw [hA_val] at heq; norm_num at heq
  · rintro ⟨C_bad, N_bad, _, _, hbad⟩
    obtain ⟨C_true, _, htrue⟩ := asymptotic_M_sub_proj_partition (r := 1) le_rfl M_const
      (phi := phi_sq) (((contDiff_id.pow 2).of_le le_top))
    have hb22 : bernoulliKernelCoeff 1 2 2 = 1 / 12 := by
      rw [bernoulliKernelCoeff_def]
      have hinner : ∀ τ : ℝ,
          (∫ σ in (0 : ℝ)..1, legendreKernel 1 σ τ * ((σ - τ) ^ 2 / (2 ! : ℝ)) *
            (bernoulliFun 0 τ / (0 ! : ℝ))) = (1 / 6 : ℝ) - τ / 2 + τ ^ 2 / 2 := fun τ ↦ by
        rw [intervalIntegral.integral_mul_const]
        have hsimp : (fun σ : ℝ ↦ legendreKernel 1 σ τ * ((σ - τ) ^ 2 / (2 ! : ℝ))) =
            fun σ ↦ (σ - τ) ^ 2 / 2 := by
          ext σ; simp [legendreKernel_def, Polynomial.shiftedLegendreOrthonormal_zero]
        have hint : ∫ σ in (0 : ℝ)..1, (σ - τ) ^ 2 / 2 = (1 / 6 : ℝ) - τ / 2 + τ ^ 2 / 2 := by
          have hftc := integral_eq_sub_of_hasDerivAt
            (f := fun σ : ℝ ↦ (σ - τ) ^ 3 / 6) (f' := fun σ : ℝ ↦ (σ - τ) ^ 2 / 2)
            (a := 0) (b := 1)
            (fun σ _ ↦ by
              have h1 := (hasDerivAt_pow 3 (σ - τ)).comp σ ((hasDerivAt_id σ).sub_const τ)
              exact (h1.div_const 6).congr_deriv (by ring))
            ((((continuous_id.sub continuous_const).pow 2).div_const 2).intervalIntegrable 0 1)
          rw [hftc]; ring
        rw [hsimp, hint, bernoulliFun_zero]; norm_num
      simp_rw [Nat.sub_self, hinner]
      have hftc := integral_eq_sub_of_hasDerivAt
        (f := fun τ : ℝ ↦ (1 / 6 : ℝ) * τ - τ ^ 2 / 4 + τ ^ 3 / 6)
        (f' := fun τ : ℝ ↦ (1 / 6 : ℝ) - τ / 2 + τ ^ 2 / 2) (a := 0) (b := 1)
        (fun τ _ ↦ ((((hasDerivAt_id τ).const_mul (1 / 6 : ℝ)).sub
          ((hasDerivAt_pow 2 τ).div_const 4)).add
          ((hasDerivAt_pow 3 τ).div_const 6)).congr_deriv (by ring))
        (((continuous_const.sub (continuous_id.div_const 2)).add
          ((continuous_pow 2).div_const 2)).intervalIntegrable 0 1)
      rw [hftc]; norm_num
    have hd1_sq : iteratedDeriv 1 phi_sq = fun u ↦ 2 * u := by
      ext u
      have h1 : phi_sq = fun v ↦ 1 * v ^ 2 := by ext v; simp [phi_sq]
      rw [h1, iteratedDeriv_quad_1]; ring
    have hd2_sq : iteratedDeriv 2 phi_sq = fun _ ↦ 2 := by
      ext u
      have h1 : phi_sq = fun v ↦ 1 * v ^ 2 := by ext v; simp [phi_sq]
      rw [h1, iteratedDeriv_quad_2]; ring
    have hA_zero : coeffA2r 1 M_const phi_sq 0 = 0 := by
      rw [coeffA2r_def]
      simp only [Nat.reduceMul, Nat.reduceSub, hd2_sq, Finset.Icc_self, Finset.sum_singleton,
        iteratedDeriv_zero, hd1_sq, hb22, hb21]
      dsimp only [M_const]; simp
    have hsp_val : spuriousT_A2_quad = 1 / 12 := by
      dsimp only [spuriousT_A2_quad]
      simp only [hd2_sq, Finset.Icc_self, Finset.sum_singleton, iteratedDeriv_zero, hd1_sq,
        hb22, hb21]
      have hint2 : ∫ t in (0 : ℝ)..1, M_const.toFun 0 t * t * 2 = 1 := by
        have hc : (fun t : ℝ ↦ M_const.toFun 0 t * t * 2) = fun t ↦ 2 * t := by
          ext t; dsimp only [M_const]; ring
        have hftc := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2)
          (f' := fun t : ℝ ↦ 2 * t) (a := 0) (b := 1)
          (fun t _ ↦ (hasDerivAt_pow 2 t).congr_deriv (by ring))
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
        rw [hc, hftc]; norm_num
      rw [hint2]; dsimp only [M_const]; norm_num
    have heq := eq_of_abs_sub_mul_gridStep_sq_le
      (a := coeffA2r 1 M_const phi_sq 0) (b := spuriousT_A2_quad)
      (C := C_true + C_bad) (N₀ := max 1 N_bad) fun n hn ↦ by
        have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
        have hn_bad : N_bad ≤ n := le_trans (le_max_right _ _) hn
        have h1 := htrue n hn1 0 (Nat.zero_le n)
        rw [gridPt_zero] at h1
        have h1' : |((∫ t in (0 : ℝ)..1, M_const.toFun 0 t * phi_sq t) -
              (∫ t in (0 : ℝ)..1, M_const.toFun 0 t * piecewiseLegendreProj 1 n phi_sq t)) -
            coeffA2r 1 M_const phi_sq 0 * (gridStep n) ^ 2| ≤ C_true * (gridStep n) ^ 4 := by
          simpa only [Nat.reduceMul, Nat.reduceAdd] using h1
        have h2 := hbad n hn_bad
        rw [abs_sub_comm] at h1'
        have htri := abs_sub_le (coeffA2r 1 M_const phi_sq 0 * (gridStep n) ^ 2)
          ((∫ t in (0 : ℝ)..1, M_const.toFun 0 t * phi_sq t) -
            (∫ t in (0 : ℝ)..1, M_const.toFun 0 t * piecewiseLegendreProj 1 n phi_sq t))
          (spuriousT_A2_quad * (gridStep n) ^ 2)
        linarith
    rw [hA_zero, hsp_val] at heq; norm_num at heq

/-! ### 4. Refutation of Transposed $s \leftrightarrow t$ Operator-Norm Bounds (`eq:2.9`) -/

/-- Smooth Urysohn kernel $\kappa(s, t, u) = s u + s u^2 \in \mathscr{G}_4(d, 0)$ whose first and
second $u$-derivatives at $u = 0$ are $\ell(s, t, 0) = s$ and $q(s, t, 0) = 2s$. -/
def linearRowUrysohnKernel (d : ℕ) : GreenUrysohnKernel d where
  κ s _ u := s * u + s * u ^ 2
  κ₁ s _ u := s * u + s * u ^ 2
  κ₂ s _ u := s * u + s * u ^ 2
  ℓ₁ s _ u := s + 2 * s * u
  ℓ₂ s _ u := s + 2 * s * u
  q₁ s _ _ := 2 * s
  q₂ s _ _ := 2 * s
  contDiff_u _ _ _ _ :=
    ((contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))).of_le le_top
  continuousOn_du i hi := by
    have hd1 : ∀ s u : ℝ, iteratedDeriv 1 (fun v : ℝ ↦ s * v + s * v ^ 2) u = s + 2 * s * u :=
      fun s u ↦ by
        rw [iteratedDeriv_one]
        exact ((((hasDerivAt_id u).const_mul s).add
          ((hasDerivAt_pow 2 u).const_mul s)).congr_deriv (by ring)).deriv
    have hd2 : ∀ s u : ℝ, iteratedDeriv 2 (fun v : ℝ ↦ s * v + s * v ^ 2) u = 2 * s :=
      fun s u ↦ by
        rw [iteratedDeriv_succ, funext (hd1 s)]
        exact (((hasDerivAt_const u s).add
          ((hasDerivAt_id u).const_mul (2 * s))).congr_deriv (by ring)).deriv
    have hd3 : ∀ s u : ℝ, iteratedDeriv 3 (fun v : ℝ ↦ s * v + s * v ^ 2) u = 0 := fun s u ↦ by
      rw [iteratedDeriv_succ, funext (hd2 s)]; simp
    have hd4 : ∀ s u : ℝ, iteratedDeriv 4 (fun v : ℝ ↦ s * v + s * v ^ 2) u = 0 := fun s u ↦ by
      rw [iteratedDeriv_succ, funext (hd3 s)]; simp
    interval_cases i
    · simp only [iteratedDeriv_zero]
      exact ((continuous_fst.mul (continuous_snd.comp continuous_snd)).add
        (continuous_fst.mul ((continuous_snd.comp continuous_snd).pow 2))).continuousOn
    · simp_rw [hd1]
      exact (continuous_fst.add
        ((continuous_const.mul continuous_fst).mul
          (continuous_snd.comp continuous_snd))).continuousOn
    · simp_rw [hd2]
      exact (continuous_const.mul continuous_fst).continuousOn
    · simp_rw [hd3]; exact continuousOn_const
    · simp_rw [hd4]; exact continuousOn_const
  contDiff_κ₁ :=
    ((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).add
      (contDiff_fst.mul ((contDiff_snd.comp contDiff_snd).pow 2))).of_le le_top
  contDiff_κ₂ :=
    ((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).add
      (contDiff_fst.mul ((contDiff_snd.comp contDiff_snd).pow 2))).of_le le_top
  contDiff_ℓ₁ :=
    (contDiff_fst.add ((contDiff_const.mul contDiff_fst).mul
      (contDiff_snd.comp contDiff_snd))).of_le le_top
  contDiff_ℓ₂ :=
    (contDiff_fst.add ((contDiff_const.mul contDiff_fst).mul
      (contDiff_snd.comp contDiff_snd))).of_le le_top
  contDiff_q₁ := (contDiff_const.mul contDiff_fst).of_le le_top
  contDiff_q₂ := (contDiff_const.mul contDiff_fst).of_le le_top
  κ_eq_κ₁ _ _ _ _ _ _ := rfl
  κ_eq_κ₂ _ _ _ _ _ _ := rfl
  ℓ_eq_ℓ₁ s _ u _ _ _ := by
    rw [iteratedDeriv_one]
    exact ((((hasDerivAt_id u).const_mul s).add
      ((hasDerivAt_pow 2 u).const_mul s)).congr_deriv (by ring)).deriv
  ℓ_eq_ℓ₂ s _ u _ _ _ := by
    rw [iteratedDeriv_one]
    exact ((((hasDerivAt_id u).const_mul s).add
      ((hasDerivAt_pow 2 u).const_mul s)).congr_deriv (by ring)).deriv
  q_eq_q₁ s _ u _ _ _ := by
    have hd1 : ∀ v : ℝ, iteratedDeriv 1 (fun w : ℝ ↦ s * w + s * w ^ 2) v = s + 2 * s * v :=
      fun v ↦ by
        rw [iteratedDeriv_one]
        exact ((((hasDerivAt_id v).const_mul s).add
          ((hasDerivAt_pow 2 v).const_mul s)).congr_deriv (by ring)).deriv
    rw [iteratedDeriv_succ, funext hd1]
    exact (((hasDerivAt_const u s).add
      ((hasDerivAt_id u).const_mul (2 * s))).congr_deriv (by ring)).deriv
  q_eq_q₂ s _ u _ _ _ := by
    have hd1 : ∀ v : ℝ, iteratedDeriv 1 (fun w : ℝ ↦ s * w + s * w ^ 2) v = s + 2 * s * v :=
      fun v ↦ by
        rw [iteratedDeriv_one]
        exact ((((hasDerivAt_id v).const_mul s).add
          ((hasDerivAt_pow 2 v).const_mul s)).congr_deriv (by ring)).deriv
    rw [iteratedDeriv_succ, funext hd1]
    exact (((hasDerivAt_const u s).add
      ((hasDerivAt_id u).const_mul (2 * s))).congr_deriv (by ring)).deriv

/-- **Note 6 (Eq. (2.9), `main.tex:386, 389`)**:
refutes the literal transposed $s \leftrightarrow t$ column-sum bounds
$\|\mathcal{K}'(\varphi)v\|_\infty \le \sup_{0 \le t \le 1} (\int_0^1 |\ell(s, t, \varphi(t))|\,ds)
\|v\|_\infty$ and
$\|\mathcal{K}''(\varphi)(v_1, v_2)\|_\infty \le
\sup_{0 \le t \le 1} (\int_0^1 |q(s, t, \varphi(t))|\,ds)\|v_1\|_\infty \|v_2\|_\infty$
on `linearRowUrysohnKernel d` with $\varphi \equiv 0$ and $v_1 \equiv v_2 \equiv 1$. -/
theorem erratum_6_transposed_operator_norm_bounds (d : ℕ) :
    let K := linearRowUrysohnKernel d
    let phi : ℝ → ℝ := fun _ ↦ 0
    let v : ℝ → ℝ := fun _ ↦ 1
    ContDiffOn ℝ d phi unitIcc ∧
    ContinuousOn v unitIcc ∧
    supNormIcc v = 1 ∧
    ¬ (supNormIcc (urysohnDeriv1 K.κ phi v) ≤
        supNormIcc (fun t ↦ ∫ s in (0 : ℝ)..1, |K.ell s t (phi t)|) * supNormIcc v) ∧
    ¬ (supNormIcc (urysohnDeriv2 K.κ phi v v) ≤
        supNormIcc (fun t ↦ ∫ s in (0 : ℝ)..1, |K.q s t (phi t)|) *
          supNormIcc v * supNormIcc v) := by
  intro K phi v
  have hphi_cd : ContDiffOn ℝ d phi unitIcc := (contDiff_const.of_le le_top).contDiffOn
  have hv_cont : ContinuousOn v unitIcc := continuousOn_const
  have h1_mem : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩
  have hv_norm : supNormIcc v = 1 := by
    refine le_antisymm (supNormIcc_le zero_le_one fun _ _ ↦ by dsimp only [v]; norm_num) ?_
    have hle := abs_le_supNormIcc (bddAbove_abs_image_of_continuousOn hv_cont) h1_mem
    dsimp only [v] at hle; norm_num at hle; exact hle
  have hell_eq : ∀ s t : ℝ, K.ell s t 0 = s := fun s _ ↦ by
    change iteratedDeriv 1 (fun u : ℝ ↦ s * u + s * u ^ 2) 0 = s
    rw [iteratedDeriv_one]
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul s).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul s)).congr_deriv (by ring)).deriv
  have hq_eq : ∀ s t : ℝ, K.q s t 0 = 2 * s := fun s _ ↦ by
    change iteratedDeriv 2 (fun u : ℝ ↦ s * u + s * u ^ 2) 0 = 2 * s
    have hd1 : ∀ w : ℝ, iteratedDeriv 1 (fun u : ℝ ↦ s * u + s * u ^ 2) w = s + 2 * s * w :=
      fun w ↦ by
        rw [iteratedDeriv_one]
        exact ((((hasDerivAt_id w).const_mul s).add
          ((hasDerivAt_pow 2 w).const_mul s)).congr_deriv (by ring)).deriv
    rw [iteratedDeriv_succ, funext hd1]
    exact (((hasDerivAt_const (0 : ℝ) s).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s))).congr_deriv (by ring)).deriv
  have hcol1 : supNormIcc (fun t ↦ ∫ s in (0 : ℝ)..1, |K.ell s t (phi t)|) ≤ 1 / 2 := by
    refine supNormIcc_le (by norm_num) fun t _ ↦ ?_
    have hc : (∫ s in (0 : ℝ)..1, |K.ell s t (phi t)|) = ∫ s in (0 : ℝ)..1, s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        dsimp only [phi]; rw [hell_eq s t, abs_of_nonneg hs.1]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2 / 2)
      (f' := fun s : ℝ ↦ s) (a := 0) (b := 1)
      (fun s _ ↦ ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
      (continuous_id.intervalIntegrable 0 1)
    rw [hc, hftc]; norm_num
  have hcol2 : supNormIcc (fun t ↦ ∫ s in (0 : ℝ)..1, |K.q s t (phi t)|) ≤ 1 := by
    refine supNormIcc_le (by norm_num) fun t _ ↦ ?_
    have hc : (∫ s in (0 : ℝ)..1, |K.q s t (phi t)|) = ∫ s in (0 : ℝ)..1, 2 * s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        dsimp only [phi]
        rw [hq_eq s t, abs_of_nonneg (by linarith [hs.1])]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2)
      (f' := fun s : ℝ ↦ 2 * s) (a := 0) (b := 1)
      (fun s _ ↦ (hasDerivAt_pow 2 s).congr_deriv (by ring))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [hc, hftc]; norm_num
  have hrow1 : 1 ≤ supNormIcc (urysohnDeriv1 K.κ phi v) := by
    have heq : urysohnDeriv1 K.κ phi v = fun s ↦ s := by
      ext s; rw [urysohnDeriv1_apply]
      have hc : ∫ t in (0 : ℝ)..1, iteratedDeriv 1 (fun u ↦ K.κ s t u) (phi t) * v t =
          ∫ _t in (0 : ℝ)..1, s :=
        intervalIntegral.integral_congr fun t _ ↦ by
          change K.ell s t (phi t) * v t = s
          dsimp only [phi, v]; rw [hell_eq s t]; ring
      rw [hc, intervalIntegral.integral_const]; simp
    rw [heq]
    have hle := abs_le_supNormIcc (bddAbove_abs_image_of_continuousOn continuousOn_id) h1_mem
    norm_num at hle; exact hle
  have hrow2 : 2 ≤ supNormIcc (urysohnDeriv2 K.κ phi v v) := by
    have heq : urysohnDeriv2 K.κ phi v v = fun s ↦ 2 * s := by
      ext s; rw [urysohnDeriv2_apply]
      have hc : ∫ t in (0 : ℝ)..1, iteratedDeriv 2 (fun u ↦ K.κ s t u) (phi t) * v t * v t =
          ∫ _t in (0 : ℝ)..1, (2 * s) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          change K.q s t (phi t) * v t * v t = 2 * s
          dsimp only [phi, v]; rw [hq_eq s t]; ring
      rw [hc, intervalIntegral.integral_const]; simp
    rw [heq]
    have hle := abs_le_supNormIcc (x := fun s : ℝ ↦ 2 * s)
      (bddAbove_abs_image_of_continuousOn
        ((continuous_const.mul continuous_id : Continuous fun s : ℝ ↦ 2 * s).continuousOn))
      h1_mem
    norm_num at hle; exact hle
  refine ⟨hphi_cd, hv_cont, hv_norm, ?_, ?_⟩
  · rw [hv_norm, mul_one]; linarith
  · rw [hv_norm, mul_one, mul_one]; linarith

end Papers.arxiv_2012_08879
