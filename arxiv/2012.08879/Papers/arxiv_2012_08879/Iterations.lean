module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.Resolvent
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Galerkin Identities, Kulkarni Superconvergence, and Function Extensions

Proves from first principles under standard Lean axioms the Galerkin / iterated Galerkin
identities, Kulkarni's superconvergence estimate `eq:2.14`, and the $L^\infty([0, 1])$ and
$C^k([0, 1])$ bridge lemmas for G. Rakshit, A. S. Rane, and K. Patil, *"Richardson extrapolation
for the iterated Galerkin solution of Urysohn integral equations with Green's kernels"*
(`arXiv:2012.08879v1`):

1. **Galerkin and iterated Galerkin equations (`eq:1.2`, `eq:Gal`, `eq:It_Gal`, `rel:1`,
   `eq:2.6`)**: defines `IsUrysohnSolution`, `IsGalerkinSolution`, `IsIteratedGalerkinSolution`,
   and proves the fundamental link $x_n^G - \phi = \pi_n(x_n^S - \phi) - (I - \pi_n)\phi$
   (`rel:1`) as well as the exact Atkinson–Graham–Sloan identity `eq:2.6` for $x_n^S - \phi$.
2. **Kulkarni `eq:2.14` (`abs_sub_proj_integral_greenKernel_mul_sub_proj_r1_le` and general $r$)**:
   proves $\|(I - \pi_n) K (I - \pi_n)\phi\|_\infty = O(h^{r+2})$ for $r \ge 1$.
3. **Canonical $L^\infty([0, 1])$ bridge (`toLInfUnit`) and $C^k([0, 1])$ extension
   (`extendUnitIcc`)**: embeds $C([0, 1])$ into `LInfUnit` and extends $C^k([0, 1])$ functions
   to $C^k(\mathbb{R})$ preserving all derivatives up to order $k$ on $[0, 1]$.

## Main declarations

* `Papers.«arxiv-2012.08879».IsUrysohnSolution`, `Papers.«arxiv-2012.08879».IsGalerkinSolution`,
  `Papers.«arxiv-2012.08879».IsIteratedGalerkinSolution`.
* `Papers.«arxiv-2012.08879».galerkin_sub_eq`,
  `Papers.«arxiv-2012.08879».isGalerkinSolution_of_iterated`,
  `Papers.«arxiv-2012.08879».iteratedGalerkin_error_identity`.
* `Papers.«arxiv-2012.08879».abs_sub_proj_integral_greenKernel_mul_sub_proj_r1_le`,
  `Papers.«arxiv-2012.08879».abs_sub_proj_integral_greenKernel_mul_sub_proj_le` (Kulkarni
  `eq:2.14`).
* `Papers.«arxiv-2012.08879».mkClampBCF`, `Papers.«arxiv-2012.08879».toLInfUnit`,
  `Papers.«arxiv-2012.08879».norm_toLInfUnit_le_supNormIcc`.
* `Papers.«arxiv-2012.08879».unitTaylorPoly`, `Papers.«arxiv-2012.08879».extendUnitIcc`,
  `Papers.«arxiv-2012.08879».contDiff_extendUnitIcc`,
  `Papers.«arxiv-2012.08879».iteratedDeriv_extendUnitIcc_eq`,
  `Papers.«arxiv-2012.08879».contDiffOn_of_isUrysohnSolution`,
  `Papers.«arxiv-2012.08879».notEigenvalueOne_ellStar_extendUnitIcc`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 1 (`eq:1.2`, `eq:Gal`, `eq:It_Gal`),
  * Section 2.3 (`eq:2.14`, `rel:1`),
  * Section 3 (`eq:2.6`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Galerkin Equations, Cutoff Helpers, Relation (2.15), and Exact Error Identity (3.1) -/

/-- Exact Urysohn integral equation $\phi(s) - \mathcal{K}(\phi)(s) = f(s)$ on $[0, 1]$
(`eq:1.2`). -/
def IsUrysohnSolution (κ : ℝ → ℝ → ℝ → ℝ) (f phi : ℝ → ℝ) : Prop :=
  ∀ s ∈ unitIcc, phi s - urysohnOp κ phi s = f s

/-- Galerkin equation $x_n^G - \pi_n \mathcal{K}(x_n^G) = \pi_n f$ on $[0, 1]$ (`eq:Gal`). -/
def IsGalerkinSolution (κ : ℝ → ℝ → ℝ → ℝ) (r n : ℕ) (f xG : ℝ → ℝ) : Prop :=
  ∀ s ∈ unitIcc,
    xG s - piecewiseLegendreProj r n (urysohnOp κ xG) s = piecewiseLegendreProj r n f s

/-- Iterated Galerkin (Sloan) equation $x_n^S = \mathcal{K}(\pi_n x_n^S) + f$ on $[0, 1]$
(`eq:It_Gal`). -/
def IsIteratedGalerkinSolution (κ : ℝ → ℝ → ℝ → ℝ) (r n : ℕ) (f xS : ℝ → ℝ) : Prop :=
  ∀ s ∈ unitIcc, xS s - urysohnOp κ (piecewiseLegendreProj r n xS) s = f s

lemma isUrysohnSolution_def (κ : ℝ → ℝ → ℝ → ℝ) (f phi : ℝ → ℝ) :
    IsUrysohnSolution κ f phi = (∀ s ∈ unitIcc, phi s - urysohnOp κ phi s = f s) := rfl

lemma isGalerkinSolution_def (κ : ℝ → ℝ → ℝ → ℝ) (r n : ℕ) (f xG : ℝ → ℝ) :
    IsGalerkinSolution κ r n f xG =
      (∀ s ∈ unitIcc,
        xG s - piecewiseLegendreProj r n (urysohnOp κ xG) s = piecewiseLegendreProj r n f s) :=
  rfl

lemma isIteratedGalerkinSolution_def (κ : ℝ → ℝ → ℝ → ℝ) (r n : ℕ) (f xS : ℝ → ℝ) :
    IsIteratedGalerkinSolution κ r n f xS =
      (∀ s ∈ unitIcc, xS s - urysohnOp κ (piecewiseLegendreProj r n xS) s = f s) := rfl

/-- Measurable cutoff of `u` onto `unitIcc` (`Set.indicator unitIcc u`), giving global
measurability from `ContinuousOn u unitIcc`. -/
lemma measurable_indicator_of_continuousOn {u : ℝ → ℝ} (hu : ContinuousOn u unitIcc) :
    Measurable (Set.indicator unitIcc u) := by
  have hc : Continuous (fun y : unitIcc ↦ u y.1) :=
    continuousOn_iff_continuous_domRestrict.mp hu
  have heq : Set.indicator unitIcc u =
      Set.indicator unitIcc (fun t ↦ u (Set.projIcc 0 1 zero_le_one t : ℝ)) := by
    ext t
    by_cases ht : t ∈ unitIcc
    · simp [Set.indicator_of_mem ht, Set.projIcc_of_mem zero_le_one ht]
    · simp [Set.indicator_of_notMem ht]
  rw [heq]
  have hcomp : Continuous (fun t : ℝ ↦ u (Set.projIcc 0 1 zero_le_one t : ℝ)) :=
    hc.comp continuous_projIcc
  exact hcomp.measurable.indicator measurableSet_Icc

/-- Cutoff preserves integral operators `mOp M.toFun` on `unitIcc`. -/
lemma mOp_congr_unitIcc (m : ℝ → ℝ → ℝ) {u v : ℝ → ℝ} (huv : ∀ t ∈ unitIcc, u t = v t)
    (s : ℝ) : mOp m u s = mOp m v s := by
  rw [mOp_def, mOp_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [huv t ht]

/-- Cutoff preserves `resolventOp M.toFun` on `unitIcc`. -/
lemma resolventOp_congr_unitIcc (m : ℝ → ℝ → ℝ) {u v : ℝ → ℝ} (huv : ∀ t ∈ unitIcc, u t = v t)
    {s : ℝ} (hs : s ∈ unitIcc) : resolventOp m u s = resolventOp m v s := by
  rw [resolventOp_def, resolventOp_def, huv s hs, mOp_congr_unitIcc m huv s]

/-- Linearity of `piecewiseLegendreProj r n` for additions. -/
lemma piecewiseLegendreProj_add (r n : ℕ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1) (hv : IntervalIntegrable v volume 0 1) :
    ∀ s, piecewiseLegendreProj r n (fun t ↦ u t + v t) s =
      piecewiseLegendreProj r n u s + piecewiseLegendreProj r n v s := by
  intro s
  by_cases hn0 : n = 0
  · subst hn0; simp [piecewiseLegendreProj_def]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [piecewiseLegendreProj_def, hn0, ↓reduceIte]
    set j := cellIdx n s
    have hj : j < n := cellIdx_lt hn s
    simp only [cellLegendreProj_def]
    exact legendreProj_add r (intervalIntegrable_comp_cellMap hj hu)
      (intervalIntegrable_comp_cellMap hj hv) _

/-- Linearity of `piecewiseLegendreProj r n` for subtractions. -/
lemma piecewiseLegendreProj_sub (r n : ℕ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1) (hv : IntervalIntegrable v volume 0 1) :
    ∀ s, piecewiseLegendreProj r n (fun t ↦ u t - v t) s =
      piecewiseLegendreProj r n u s - piecewiseLegendreProj r n v s := by
  intro s
  by_cases hn0 : n = 0
  · subst hn0; simp [piecewiseLegendreProj_def]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [piecewiseLegendreProj_def, hn0, ↓reduceIte]
    set j := cellIdx n s
    have hj : j < n := cellIdx_lt hn s
    simp only [cellLegendreProj_def]
    exact legendreProj_sub r (intervalIntegrable_comp_cellMap hj hu)
      (intervalIntegrable_comp_cellMap hj hv) _

/-- Congruence of `piecewiseLegendreProj r n` for functions equal on `[0, 1]`. -/
lemma piecewiseLegendreProj_congr (r n : ℕ) {u v : ℝ → ℝ}
    (huv : ∀ t ∈ unitIcc, u t = v t) (s : ℝ) :
    piecewiseLegendreProj r n u s = piecewiseLegendreProj r n v s := by
  by_cases hn0 : n = 0
  · subst hn0; simp [piecewiseLegendreProj_def]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [piecewiseLegendreProj_def, hn0, ↓reduceIte]
    set j := cellIdx n s
    have hj : j < n := cellIdx_lt hn s
    simp only [cellLegendreProj_def, Polynomial.legendreProj_apply, Polynomial.legendreCoeff_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hσ
    rw [huv _ (cellMap_mem_unitIcc hj hσ)]

/-- **Equation (`rel:1`)**: if $x_n^G = \pi_n x_n^S$ on $[0, 1]$, then
$$x_n^G(t) - \phi(t) = \pi_n(x_n^S - \phi)(t) - (\phi(t) - \pi_n \phi(t)).$$ -/
lemma galerkin_sub_eq {r n : ℕ} {phi xS : ℝ → ℝ}
    (hxS : IntervalIntegrable xS volume 0 1) (hphi : IntervalIntegrable phi volume 0 1)
    (t : ℝ) :
    piecewiseLegendreProj r n xS t - phi t =
      piecewiseLegendreProj r n (fun u ↦ xS u - phi u) t -
        (phi t - piecewiseLegendreProj r n phi t) := by
  rw [piecewiseLegendreProj_sub r n hxS hphi t]; ring

/-- If $x_n^S$ solves `IsIteratedGalerkinSolution κ r n f xS` and $x_n^G := \pi_n x_n^S$, then
`xG` solves `eq:Gal`. -/
lemma isGalerkinSolution_of_iterated {r n : ℕ} {κ : ℝ → ℝ → ℝ → ℝ} {f xS : ℝ → ℝ}
    (hxS : IsIteratedGalerkinSolution κ r n f xS)
    (hKx : IntervalIntegrable (urysohnOp κ (piecewiseLegendreProj r n xS)) volume 0 1)
    (hf : IntervalIntegrable f volume 0 1) :
    IsGalerkinSolution κ r n f (piecewiseLegendreProj r n xS) := by
  intro s _
  have heq : piecewiseLegendreProj r n xS s =
      piecewiseLegendreProj r n (fun t ↦ urysohnOp κ (piecewiseLegendreProj r n xS) t + f t) s :=
    piecewiseLegendreProj_congr r n (fun t ht ↦ by linarith [hxS t ht]) s
  rw [heq, piecewiseLegendreProj_add r n hKx hf s]; ring

/-- **Atkinson–Graham–Sloan exact error identity (`eq:2.6`)**:
for any solution $\phi = \mathcal{K}(\phi) + f$ and any $x_n^S = \mathcal{K}(x_n^G) + f$ with
$x_n^G = \pi_n x_n^S$ (both measurable and bounded by $R$ on $[0, 1]$),
$$\begin{aligned}
x_n^S - \phi &= (I - \mathcal{K}'(\phi))^{-1}\bigl[\mathcal{K}(x_n^G) - \mathcal{K}(\phi) -
  \mathcal{K}'(\phi)(x_n^G - \phi)\bigr] \\
&\quad - \mathcal{M}(I - \pi_n)\bigl[\mathcal{K}(x_n^G) - \mathcal{K}(\phi) -
  \mathcal{K}'(\phi)(x_n^G - \phi)\bigr] \\
&\quad - \mathcal{M}(I - \pi_n)\mathcal{K}'(\phi)(x_n^G - \phi) -
  \mathcal{M}(I - \pi_n)\phi.
\end{aligned}$$ -/
theorem iteratedGalerkin_error_identity {d r n : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hn : 0 < n)
    (K : GreenUrysohnKernel d) {f phi xS : ℝ → ℝ} {R : ℝ}
    (hphi_cd : ContDiff ℝ (d : WithTop ℕ∞) phi)
    (hne : NotEigenvalueOne (K.ellStar phi hphi_cd).toFun)
    (hxS_meas : Measurable xS)
    (hxS_bdd : ∀ t ∈ unitIcc, |xS t| ≤ R)
    (hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ R)
    (hsol_phi : IsUrysohnSolution K.κ f phi)
    (hsol_xS : IsIteratedGalerkinSolution K.κ r n f xS)
    {s : ℝ} (hs : s ∈ unitIcc) :
    let xG := piecewiseLegendreProj r n xS
    let M := resolventGreenKernel ((K.ellStar phi hphi_cd).ofLe hd) hne
    let N : ℝ → ℝ := fun t ↦
      urysohnOp K.κ xG t - urysohnOp K.κ phi t - urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
    let Dx : ℝ → ℝ := fun t ↦ urysohnDeriv1 K.κ phi (fun u ↦ xG u - phi u) t
    xS s - phi s =
      resolventOp M.toFun N s -
      mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s -
      mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s -
      mOp M.toFun (fun t ↦ phi t - piecewiseLegendreProj r n phi t) s := by
  classical
  have _ := hr
  have _ := hn
  intro xG M N Dx
  let L : GreenKernel2D 1 := (K.ellStar phi hphi_cd).ofLe hd
  have hxG_meas : Measurable xG := measurable_piecewiseLegendreProj r n xS
  let RG : ℝ := (r : ℝ) ^ 2 * R
  have hRG_le : R ≤ (1 + (r : ℝ) ^ 2) * R := by
    have hR_nn : 0 ≤ R := (abs_nonneg (phi 0)).trans (hphi_bdd 0 ⟨le_rfl, zero_le_one⟩)
    nlinarith [sq_nonneg (r : ℝ)]
  have hxG_bdd : ∀ t ∈ unitIcc, |xG t| ≤ max R RG := fun t ht ↦
    (abs_piecewiseLegendreProj_le r n hxS_bdd ht).trans (le_max_right _ _)
  have hphi_bdd' : ∀ t ∈ unitIcc, |phi t| ≤ max R RG := fun t ht ↦
    (hphi_bdd t ht).trans (le_max_left _ _)
  have hphi_cont : Continuous phi := hphi_cd.continuous
  have hphi_meas : Measurable phi := hphi_cont.measurable
  have hxG_sub_bdd : ∀ t ∈ unitIcc, |xG t - phi t| ≤ 2 * max R RG := fun t ht ↦
    (abs_sub _ _).trans (by linarith [hxG_bdd t ht, hphi_bdd' t ht])
  have hL_eq : ∀ u : ℝ → ℝ, ∀ x : ℝ,
      urysohnDeriv1 K.κ phi u x = ∫ t in (0 : ℝ)..1, L.toFun x t * u t := fun u x ↦ rfl
  have hN_cont : ContinuousOn N unitIcc := by
    have hKxG := K.continuousOn_urysohnOp hxG_meas hxG_bdd
    have hKphi := K.continuousOn_urysohnOp hphi_meas hphi_bdd'
    have hDx := L.continuousOn_integral_mul (hxG_meas.sub hphi_meas) hxG_sub_bdd
    exact (hKxG.sub hKphi).sub hDx
  have hDx_cont : ContinuousOn Dx unitIcc :=
    L.continuousOn_integral_mul (hxG_meas.sub hphi_meas) hxG_sub_bdd
  -- Measurable cutoffs onto `unitIcc` for `N`, `Dx`, and `xS - phi`:
  let N_c : ℝ → ℝ := fun t ↦ if t ∈ unitIcc then N t else 0
  let Dx_c : ℝ → ℝ := fun t ↦ if t ∈ unitIcc then Dx t else 0
  let Err_c : ℝ → ℝ := fun t ↦ if t ∈ unitIcc then xS t - phi t else 0
  have hN_meas : Measurable N_c := measurable_indicator_of_continuousOn hN_cont
  have hDx_meas : Measurable Dx_c := measurable_indicator_of_continuousOn hDx_cont
  have hErr_meas : Measurable Err_c :=
    Measurable.ite measurableSet_Icc (hxS_meas.sub hphi_meas) measurable_const
  obtain ⟨MN, hMN⟩ := (isCompact_Icc.image_of_continuousOn hN_cont.abs).bddAbove
  obtain ⟨MDx, hMDx⟩ := (isCompact_Icc.image_of_continuousOn hDx_cont.abs).bddAbove
  have hN_bdd : ∀ t ∈ unitIcc, |N_c t| ≤ max MN 0 := fun t ht ↦ by
    dsimp only [N_c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    exact (hMN ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hDx_bdd : ∀ t ∈ unitIcc, |Dx_c t| ≤ max MDx 0 := fun t ht ↦ by
    dsimp only [Dx_c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    exact (hMDx ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hErr_bdd : ∀ t ∈ unitIcc, |Err_c t| ≤ 2 * R := fun t ht ↦ by
    dsimp only [Err_c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    exact (abs_sub _ _).trans (by linarith [hxS_bdd t ht, hphi_bdd t ht])
  have hdiff_eq : ∀ t ∈ unitIcc, xS t - phi t = N t + Dx t := fun t ht ↦ by
    have h1 := hsol_xS t ht
    have h2 := hsol_phi t ht
    dsimp only [N, Dx, xG]; linarith
  -- Auxiliary: `(I - π_n) N_c`, `(I - π_n) Dx_c`, and `(I - π_n) φ` are measurable and bounded:
  let dN : ℝ → ℝ := fun t ↦ N_c t - piecewiseLegendreProj r n N_c t
  let dDx : ℝ → ℝ := fun t ↦ Dx_c t - piecewiseLegendreProj r n Dx_c t
  let dPhi : ℝ → ℝ := fun t ↦ phi t - piecewiseLegendreProj r n phi t
  have hdN_meas : Measurable dN := hN_meas.sub (measurable_piecewiseLegendreProj r n N_c)
  have hdDx_meas : Measurable dDx := hDx_meas.sub (measurable_piecewiseLegendreProj r n Dx_c)
  have hdPhi_meas : Measurable dPhi := hphi_meas.sub (measurable_piecewiseLegendreProj r n phi)
  have hdN_bdd : ∀ t ∈ unitIcc, |dN t| ≤ (1 + (r : ℝ) ^ 2) * max MN 0 := fun t ht ↦ by
    have h1 := hN_bdd t ht
    have h2 := abs_piecewiseLegendreProj_le r n hN_bdd ht
    calc |N_c t - piecewiseLegendreProj r n N_c t|
        ≤ |N_c t| + |piecewiseLegendreProj r n N_c t| := abs_sub _ _
      _ ≤ max MN 0 + (r : ℝ) ^ 2 * max MN 0 := add_le_add h1 h2
      _ = (1 + (r : ℝ) ^ 2) * max MN 0 := by ring
  have hdDx_bdd : ∀ t ∈ unitIcc, |dDx t| ≤ (1 + (r : ℝ) ^ 2) * max MDx 0 := fun t ht ↦ by
    have h1 := hDx_bdd t ht
    have h2 := abs_piecewiseLegendreProj_le r n hDx_bdd ht
    calc |Dx_c t - piecewiseLegendreProj r n Dx_c t|
        ≤ |Dx_c t| + |piecewiseLegendreProj r n Dx_c t| := abs_sub _ _
      _ ≤ max MDx 0 + (r : ℝ) ^ 2 * max MDx 0 := add_le_add h1 h2
      _ = (1 + (r : ℝ) ^ 2) * max MDx 0 := by ring
  have hdPhi_bdd : ∀ t ∈ unitIcc, |dPhi t| ≤ (1 + (r : ℝ) ^ 2) * R := fun t ht ↦ by
    have h1 := hphi_bdd t ht
    have h2 := abs_piecewiseLegendreProj_le r n hphi_bdd ht
    calc |phi t - piecewiseLegendreProj r n phi t|
        ≤ |phi t| + |piecewiseLegendreProj r n phi t| := abs_sub _ _
      _ ≤ R + (r : ℝ) ^ 2 * R := add_le_add h1 h2
      _ = (1 + (r : ℝ) ^ 2) * R := by ring
  -- Pointwise decomposition of `(I - L)(Err_c)` on `unitIcc`:
  have honeSub_Err : ∀ x ∈ unitIcc,
      (Err_c x - ∫ t in (0 : ℝ)..1, L.toFun x t * Err_c t) =
      N_c x - (∫ t in (0 : ℝ)..1, L.toFun x t * dN t) -
        (∫ t in (0 : ℝ)..1, L.toFun x t * dDx t) -
        (∫ t in (0 : ℝ)..1, L.toFun x t * dPhi t) := by
    intro x hx
    have hN_int : IntervalIntegrable N_c volume 0 1 :=
      intervalIntegrable_of_measurable_bounded hN_meas fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; exact hN_bdd t ht
    have hDx_int : IntervalIntegrable Dx_c volume 0 1 :=
      intervalIntegrable_of_measurable_bounded hDx_meas fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; exact hDx_bdd t ht
    have hxS_int : IntervalIntegrable xS volume 0 1 :=
      intervalIntegrable_of_measurable_bounded hxS_meas fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; exact hxS_bdd t ht
    have hphi_int : IntervalIntegrable phi volume 0 1 :=
      intervalIntegrable_of_measurable_bounded hphi_meas fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; exact hphi_bdd t ht
    have hpt_comb : ∀ t ∈ unitIcc, (xG t - phi t) + (dN t + dDx t + dPhi t) = Err_c t := by
      intro t ht
      have hdiff_t := hdiff_eq t ht
      have hproj_sum : piecewiseLegendreProj r n N_c t + piecewiseLegendreProj r n Dx_c t =
          piecewiseLegendreProj r n xS t - piecewiseLegendreProj r n phi t := by
        rw [← piecewiseLegendreProj_add r n hN_int hDx_int t,
          ← piecewiseLegendreProj_sub r n hxS_int hphi_int t]
        refine piecewiseLegendreProj_congr r n (fun u hu ↦ ?_) t
        dsimp only [N_c, Dx_c]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
        exact (hdiff_eq u hu).symm
      dsimp only [dN, dDx, dPhi, N_c, Dx_c, Err_c, xG]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      linarith
    have hi_Err : IntervalIntegrable (fun t ↦ L.toFun x t * Err_c t) volume 0 1 :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (L.continuousOn_slice_right hx) hErr_meas hErr_bdd
    have hi_xG : IntervalIntegrable (fun t ↦ L.toFun x t * (xG t - phi t)) volume 0 1 :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (L.continuousOn_slice_right hx) (hxG_meas.sub hphi_meas) hxG_sub_bdd
    have hi_dN : IntervalIntegrable (fun t ↦ L.toFun x t * dN t) volume 0 1 :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (L.continuousOn_slice_right hx) hdN_meas hdN_bdd
    have hi_dDx : IntervalIntegrable (fun t ↦ L.toFun x t * dDx t) volume 0 1 :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (L.continuousOn_slice_right hx) hdDx_meas hdDx_bdd
    have hi_dPhi : IntervalIntegrable (fun t ↦ L.toFun x t * dPhi t) volume 0 1 :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (L.continuousOn_slice_right hx) hdPhi_meas hdPhi_bdd
    have hL_comb : (∫ t in (0 : ℝ)..1, L.toFun x t * Err_c t) =
        Dx x + (∫ t in (0 : ℝ)..1, L.toFun x t * dN t) +
          (∫ t in (0 : ℝ)..1, L.toFun x t * dDx t) +
          (∫ t in (0 : ℝ)..1, L.toFun x t * dPhi t) := by
      have heq_int : ∫ t in (0 : ℝ)..1, L.toFun x t * Err_c t =
          ∫ t in (0 : ℝ)..1,
            (L.toFun x t * (xG t - phi t) +
              (L.toFun x t * dN t + L.toFun x t * dDx t) + L.toFun x t * dPhi t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [← hpt_comb t ht]; ring
      rw [heq_int, intervalIntegral.integral_add ((hi_xG.add (hi_dN.add hi_dDx))) hi_dPhi,
        intervalIntegral.integral_add hi_xG (hi_dN.add hi_dDx),
        intervalIntegral.integral_add hi_dN hi_dDx]
      rw [← hL_eq]
      ring
    have hErr_x : Err_c x = N x + Dx x := by
      dsimp only [Err_c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]; exact hdiff_eq x hx
    have hN_x : N_c x = N x := by dsimp only [N_c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    linarith
  -- Apply `resolventOp_oneSub_eq` to `Err_c` and expand by linearity of `mOp`:
  have hinv := resolventOp_oneSub_eq L hne hErr_meas hErr_bdd hs
  have hcong1 : resolventOp M.toFun (fun x ↦ Err_c x - ∫ t in (0 : ℝ)..1, L.toFun x t * Err_c t) s =
      resolventOp M.toFun (fun x ↦
        N_c x - (∫ t in (0 : ℝ)..1, L.toFun x t * dN t) -
          (∫ t in (0 : ℝ)..1, L.toFun x t * dDx t) -
          (∫ t in (0 : ℝ)..1, L.toFun x t * dPhi t)) s :=
    resolventOp_congr_unitIcc M.toFun honeSub_Err hs
  have hRHS_split :
      resolventOp M.toFun (fun x ↦
        N_c x - (∫ t in (0 : ℝ)..1, L.toFun x t * dN t) -
          (∫ t in (0 : ℝ)..1, L.toFun x t * dDx t) -
          (∫ t in (0 : ℝ)..1, L.toFun x t * dPhi t)) s =
      resolventOp M.toFun N_c s -
      resolventOp M.toFun (fun x ↦ ∫ t in (0 : ℝ)..1, L.toFun x t * dN t) s -
      resolventOp M.toFun (fun x ↦ ∫ t in (0 : ℝ)..1, L.toFun x t * dDx t) s -
      resolventOp M.toFun (fun x ↦ ∫ t in (0 : ℝ)..1, L.toFun x t * dPhi t) s := by
    have hi_N : IntervalIntegrable (fun t ↦ M.toFun s t * N_c t) volume 0 1 :=
      intervalIntegrable_continuousOn_mul_bounded ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (M.continuousOn_slice_right hs) hN_meas hN_bdd
    have hi_LdN : IntervalIntegrable
        (fun x ↦ M.toFun s x * ∫ t in (0 : ℝ)..1, L.toFun x t * dN t) volume 0 1 :=
      ((M.continuousOn_slice_right hs).mul
        (L.continuousOn_integral_mul hdN_meas hdN_bdd)).intervalIntegrable_of_Icc zero_le_one
    have hi_LdDx : IntervalIntegrable
        (fun x ↦ M.toFun s x * ∫ t in (0 : ℝ)..1, L.toFun x t * dDx t) volume 0 1 :=
      ((M.continuousOn_slice_right hs).mul
        (L.continuousOn_integral_mul hdDx_meas hdDx_bdd)).intervalIntegrable_of_Icc zero_le_one
    have hi_LdPhi : IntervalIntegrable
        (fun x ↦ M.toFun s x * ∫ t in (0 : ℝ)..1, L.toFun x t * dPhi t) volume 0 1 :=
      ((M.continuousOn_slice_right hs).mul
        (L.continuousOn_integral_mul hdPhi_meas hdPhi_bdd)).intervalIntegrable_of_Icc zero_le_one
    simp only [resolventOp_def, mOp_def]
    have hexp : (fun x ↦ M.toFun s x *
          (((N_c x - ∫ t in (0 : ℝ)..1, L.toFun x t * dN t) -
            ∫ t in (0 : ℝ)..1, L.toFun x t * dDx t) -
            ∫ t in (0 : ℝ)..1, L.toFun x t * dPhi t)) =
        fun x ↦ (((M.toFun s x * N_c x -
          M.toFun s x * ∫ t in (0 : ℝ)..1, L.toFun x t * dN t) -
          M.toFun s x * ∫ t in (0 : ℝ)..1, L.toFun x t * dDx t) -
          M.toFun s x * ∫ t in (0 : ℝ)..1, L.toFun x t * dPhi t) := by
      ext x; ring
    rw [hexp, intervalIntegral.integral_sub ((hi_N.sub hi_LdN).sub hi_LdDx) hi_LdPhi,
      intervalIntegral.integral_sub (hi_N.sub hi_LdN) hi_LdDx,
      intervalIntegral.integral_sub hi_N hi_LdN]
    ring
  rw [hcong1, hRHS_split,
    resolventOp_kernelOp_eq_mOp L hne hdN_meas hdN_bdd hs,
    resolventOp_kernelOp_eq_mOp L hne hdDx_meas hdDx_bdd hs,
    resolventOp_kernelOp_eq_mOp L hne hdPhi_meas hdPhi_bdd hs] at hinv
  have hErr_s : Err_c s = xS s - phi s := by
    dsimp only [Err_c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  have hrN : resolventOp M.toFun N_c s = resolventOp M.toFun N s :=
    resolventOp_congr_unitIcc M.toFun (fun t ht ↦ by
      dsimp only [N_c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]) hs
  have hmdN : mOp M.toFun dN s = mOp M.toFun (fun t ↦ N t - piecewiseLegendreProj r n N t) s :=
    mOp_congr_unitIcc M.toFun (fun t ht ↦ by
      have h1 : N_c t = N t := by dsimp only [N_c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      have h2 : piecewiseLegendreProj r n N_c t = piecewiseLegendreProj r n N t :=
        piecewiseLegendreProj_congr r n (fun u hu ↦ by
          dsimp only [N_c]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h) t
      dsimp only [dN]; rw [h1, h2]) s
  have hmdDx : mOp M.toFun dDx s = mOp M.toFun (fun t ↦ Dx t - piecewiseLegendreProj r n Dx t) s :=
    mOp_congr_unitIcc M.toFun (fun t ht ↦ by
      have h1 : Dx_c t = Dx t := by dsimp only [Dx_c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      have h2 : piecewiseLegendreProj r n Dx_c t = piecewiseLegendreProj r n Dx t :=
        piecewiseLegendreProj_congr r n (fun u hu ↦ by
          dsimp only [Dx_c]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h) t
      dsimp only [dDx]; rw [h1, h2]) s
  linarith

/-! ### 2. Kulkarni `eq:2.14` for $r = 1$: $\|(I - \pi_n) K (I - \pi_n)\phi\|_\infty = O(h^3)$ -/

private lemma contDiff_deriv_fst_branch {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ F σ p.2) p.1) := by
  have h1 : ContDiff ℝ ((1 : ℕ∞) + 1) (fun p : ℝ × ℝ ↦ F p.1 p.2) := hF.of_le (by norm_cast)
  have hfd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ F q.1 q.2) p (1, 0)) :=
    ((contDiff_succ_iff_fderiv.mp h1).2.2).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ F σ p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ F q.1 q.2) p (1, 0) := funext fun p ↦ by
    have hp : HasDerivAt (fun σ : ℝ ↦ (σ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hF.of_le (by norm_cast) |>.differentiable one_ne_zero
      p).hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
  rw [heq]; exact hfd

private lemma derivSKernelBounds (K : GreenKernel2D 2) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ s ∈ unitIcc, ∀ t ∈ unitIcc,
        |deriv (fun z ↦ deriv (fun σ ↦ K.lower σ z) s) t| ≤ B₁) ∧
      (∀ s ∈ unitIcc, ∀ t ∈ unitIcc,
        |deriv (fun z ↦ deriv (fun σ ↦ K.upper σ z) s) t| ≤ B₂) := by
  have hds_lo : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ K.lower σ p.2) p.1) :=
    contDiff_deriv_fst_branch K.contDiff_lower
  have hds_up : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ K.upper σ p.2) p.1) :=
    contDiff_deriv_fst_branch K.contDiff_upper
  have hdt_lo : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun z ↦ deriv (fun σ ↦ K.lower σ z) p.1) p.2) := by
    have hfd : Continuous (fun p : ℝ × ℝ ↦
        fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (fun σ ↦ K.lower σ q.2) q.1) p (0, 1)) :=
      (hds_lo.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hfd.congr fun p ↦ ?_
    have hp : HasDerivAt (fun z : ℝ ↦ (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hds_lo.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv.symm
  have hdt_up : Continuous (fun p : ℝ × ℝ ↦
      deriv (fun z ↦ deriv (fun σ ↦ K.upper σ z) p.1) p.2) := by
    have hfd : Continuous (fun p : ℝ × ℝ ↦
        fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (fun σ ↦ K.upper σ q.2) q.1) p (0, 1)) :=
      (hds_up.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hfd.congr fun p ↦ ?_
    have hp : HasDerivAt (fun z : ℝ ↦ (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hds_up.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv.symm
  obtain ⟨B₁, hB₁⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hdt_lo.abs.continuousOn).bddAbove
  obtain ⟨B₂, hB₂⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hdt_up.abs.continuousOn).bddAbove
  refine ⟨max B₁ 0, max B₂ 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro s hs t ht; exact (hB₁ ⟨(s, t), ⟨hs, ht⟩, rfl⟩).trans (le_max_left _ _)
  · intro s hs t ht; exact (hB₂ ⟨(s, t), ⟨hs, ht⟩, rfl⟩).trans (le_max_left _ _)

/-- **Equation (`eq:2.14`, Kulkarni Theorem 3.1 for $r = 1$)**: for a Green's kernel
$K : \mathrm{GreenKernel2D}\;2$ and $\phi \in C^1([0, 1])$, there exists a constant $C \ge 0$
independent of $n \ge 1$ such that for all $s \in [0, 1]$,
$$\bigl|(I - \pi_n) K (I - \pi_n)\phi(s)\bigr| \le C h^3.$$ -/
theorem abs_sub_proj_integral_greenKernel_mul_sub_proj_r1_le
    (K : GreenKernel2D 2) {phi : ℝ → ℝ} {Mphi : ℝ} (hphi : ContDiffOn ℝ 1 phi unitIcc)
    (hMphi : ∀ t ∈ unitIcc, |iteratedDerivWithin 1 phi unitIcc t| ≤ Mphi) :
    ∃ C ≥ 0, ∀ (n : ℕ), 0 < n → ∀ s ∈ unitIcc,
      let g : ℝ → ℝ :=
        fun x ↦ ∫ t in (0 : ℝ)..1, K.toFun x t * (phi t - piecewiseLegendreProj 1 n phi t)
      |g s - piecewiseLegendreProj 1 n g s| ≤ C * (gridStep n) ^ 3 := by
  have hMphi_nn : 0 ≤ Mphi := (abs_nonneg _).trans (hMphi 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨B₁, B₂, hB₁_nn, hB₂_nn, hB₁, hB₂⟩ := derivSKernelBounds K
  set Bmix : ℝ := max B₁ B₂
  have hBmix_nn : 0 ≤ Bmix := le_max_of_le_left hB₁_nn
  have hds_lo_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ K.lower σ p.2) p.1) :=
    contDiff_deriv_fst_branch K.contDiff_lower
  have hds_up_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ K.upper σ p.2) p.1) :=
    contDiff_deriv_fst_branch K.contDiff_upper
  set C_g' : ℝ := (4 * Bmix + 2 * K.derivSBound) * Mphi
  have hC_g'_nn : 0 ≤ C_g' :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hBmix_nn)
      (mul_nonneg (by norm_num) K.derivSBound_nonneg)) hMphi_nn
  refine ⟨2 * C_g', mul_nonneg (by norm_num) hC_g'_nn, fun n hn s hs ↦ ?_⟩
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hstep_pos : 0 < gridStep n := gridStep_pos hn
  have hstep_nn : 0 ≤ gridStep n := gridStep_nonneg n
  let v_c : ℝ → ℝ := Set.indicator unitIcc (fun t ↦ phi t - piecewiseLegendreProj 1 n phi t)
  have hv_meas : Measurable v_c := by
    have heq : v_c = fun t ↦ Set.indicator unitIcc phi t -
        Set.indicator unitIcc (piecewiseLegendreProj 1 n phi) t := by
      ext t
      by_cases ht : t ∈ unitIcc
      · simp [v_c, Set.indicator_of_mem ht]
      · simp [v_c, Set.indicator_of_notMem ht]
    rw [heq]
    exact (measurable_indicator_of_continuousOn hphi.continuousOn).sub
      ((measurable_piecewiseLegendreProj 1 n phi).indicator measurableSet_Icc)
  have hv_err : ∀ t ∈ unitIcc, |v_c t| ≤ 2 * Mphi * gridStep n := fun t ht ↦ by
    rw [show v_c t = phi t - piecewiseLegendreProj 1 n phi t from Set.indicator_of_mem ht _]
    have hb := abs_sub_piecewiseLegendreProj_le_of_contDiffOn (r := 1) (β := 1) le_rfl hn hphi
      hMphi ht
    simp only [Nat.cast_one, Nat.sub_self, Nat.factorial_zero, div_one, pow_one] at hb
    exact hb.trans_eq (by ring)
  let g_c : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, K.toFun x t * v_c t
  have hg_eq : ∀ x : ℝ,
      (∫ t in (0 : ℝ)..1, K.toFun x t * (phi t - piecewiseLegendreProj 1 n phi t)) = g_c x :=
    fun x ↦ by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [show v_c t = phi t - piecewiseLegendreProj 1 n phi t from Set.indicator_of_mem ht _]
  simp_rw [hg_eq]
  have hg_cont : ContinuousOn g_c unitIcc := K.continuousOn_integral_mul hv_meas hv_err
  have hg_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g_c x := fun x hx ↦
    (K.hasDerivAt_integral_mul (by omega) hv_meas hv_err hx).differentiableAt
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv g_c x| ≤ C_g' * (gridStep n) ^ 2 := by
    intro x hx
    have hx_mem : x ∈ unitIcc := ⟨hx.1.le, hx.2.le⟩
    rw [(K.hasDerivAt_integral_mul (by omega) hv_meas hv_err hx).deriv]
    let ψ : ℝ → ℝ := fun t ↦ if t ≤ x then deriv (fun σ ↦ K.lower σ t) x else
      deriv (fun σ ↦ K.upper σ t) x
    have hψ_meas : Measurable ψ := by
      have hc1 : Continuous (fun t ↦ deriv (fun σ ↦ K.lower σ t) x) :=
        hds_lo_cd.continuous.comp (continuous_const.prodMk continuous_id)
      have hc2 : Continuous (fun t ↦ deriv (fun σ ↦ K.upper σ t) x) :=
        hds_up_cd.continuous.comp (continuous_const.prodMk continuous_id)
      exact Measurable.ite measurableSet_Iic hc1.measurable hc2.measurable
    have hψ_bdd : ∀ t ∈ unitIcc, |ψ t| ≤ K.derivSBound := fun t ht ↦ by
      dsimp only [ψ]
      split_ifs with htx
      · exact K.abs_deriv_lower_le (by omega) ht.1 htx hx.2.le
      · exact K.abs_deriv_upper_le (by omega) hx.1.le (le_of_not_ge htx) ht.2
    have h_ψ_int : IntervalIntegrable (fun t ↦ ψ t * v_c t) volume 0 1 :=
      intervalIntegrable_of_measurable_bounded (hψ_meas.mul hv_meas)
        (M := K.derivSBound * (2 * Mphi * gridStep n)) fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul]
          exact mul_le_mul (hψ_bdd t ht) (hv_err t ht) (abs_nonneg _) K.derivSBound_nonneg
    have h_l_ψ : IntervalIntegrable (fun t ↦ ψ t * v_c t) volume 0 x :=
      h_ψ_int.mono_set (by
        rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2.le)
    have h_r_ψ : IntervalIntegrable (fun t ↦ ψ t * v_c t) volume x 1 :=
      h_ψ_int.mono_set (by
        rw [uIcc_of_le hx.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hx.1.le)
    have h_eq_l : ∫ t in (0 : ℝ)..x, deriv (fun σ ↦ K.lower σ t) x * v_c t =
        ∫ t in (0 : ℝ)..x, ψ t * v_c t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1.le] at ht
      dsimp only [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
    have h_eq_r : ∫ t in x..1, deriv (fun σ ↦ K.upper σ t) x * v_c t =
        ∫ t in x..1, ψ t * v_c t := by
      refine intervalIntegral.integral_congr_Ioo_of_le hx.2.le fun t ht ↦ ?_
      dsimp only [ψ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1)]
    have h_sum_eq : (∫ t in (0 : ℝ)..x, deriv (fun σ ↦ K.lower σ t) x * v_c t) +
          (∫ t in x..1, deriv (fun σ ↦ K.upper σ t) x * v_c t) =
        ∑ j ∈ Finset.range n, ∫ t in gridPt n j..gridPt n (j + 1), ψ t * v_c t := by
      rw [h_eq_l, h_eq_r, integral_add_adjacent_intervals h_l_ψ h_r_ψ,
        integral_unit_eq_sum_cells hn h_ψ_int]
    rw [h_sum_eq]
    set k₀ : ℕ := cellIdx n x
    have hk₀_lt : k₀ < n := cellIdx_lt hn x
    have hx_cell : x ∈ cellIcc n k₀ := mem_cellIcc_cellIdx hn hx_mem
    have hterm : ∀ j ∈ Finset.range n,
        |∫ t in gridPt n j..gridPt n (j + 1), ψ t * v_c t| ≤
          (if j = k₀ then 2 * K.derivSBound * Mphi * (gridStep n) ^ 2 else 0) +
            4 * Bmix * Mphi * (gridStep n) ^ 3 := by
      intro j hj
      have hj_lt := Finset.mem_range.mp hj
      have hsub := cellIcc_subset_unitIcc hj_lt
      have hlt : gridPt n j < gridPt n (j + 1) := by
        rw [gridPt_def, gridPt_def]
        exact div_lt_div_of_pos_right (by push_cast; linarith) (Nat.cast_pos.mpr hn)
      have hderiv1_cell : ∀ u ∈ cellIcc n j,
          |iteratedDerivWithin 1 phi (cellIcc n j) u| ≤ Mphi := fun u hu ↦ by
        have hd_eq : EqOn (derivWithin phi (cellIcc n j)) (derivWithin phi unitIcc)
            (cellIcc n j) := fun y hy ↦
          ((hphi.differentiableOn (by simp) y (hsub hy)).hasDerivWithinAt.mono hsub).derivWithin
            (uniqueDiffOn_Icc hlt y hy)
        rw [iteratedDerivWithin_one, hd_eq hu, ← iteratedDerivWithin_one]
        exact hMphi u (hsub hu)
      have hcell_ψv : ∫ t in gridPt n j..gridPt n (j + 1), ψ t * v_c t =
          ∫ t in gridPt n j..gridPt n (j + 1), ψ t * (phi t - cellLegendreProj 1 n j phi t) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t : ℝ, t ≠ gridPt n (j + 1) := compl_mem_ae_iff.mpr Real.volume_singleton
        filter_upwards [hne] with t hne_t ht
        rw [uIoc_of_le hlt.le] at ht
        have ht_oo : t ∈ Set.Ioo (gridPt n j) (gridPt n (j + 1)) :=
          ⟨ht.1, lt_of_le_of_ne ht.2 hne_t⟩
        have ht_u : t ∈ unitIcc := hsub (Ioo_subset_Icc_self ht_oo)
        rw [show v_c t = phi t - piecewiseLegendreProj 1 n phi t from Set.indicator_of_mem ht_u _,
          piecewiseLegendreProj_eq_cell_on_Ioo hj_lt phi ht_oo]
      rw [hcell_ψv]
      split_ifs with hjk
      · have h_int_bd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ ψ t * (phi t - cellLegendreProj 1 n j phi t))
          (a := gridPt n j) (b := gridPt n (j + 1))
          (C := K.derivSBound * (2 * Mphi * gridStep n)) fun t ht ↦ by
            rw [uIoc_of_le hlt.le] at ht
            have ht' : t ∈ cellIcc n j := Ioc_subset_Icc_self ht
            have ht_u : t ∈ unitIcc := hsub ht'
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := hψ_bdd t ht_u
            have h2 := abs_sub_cellLegendreProj_le_of_contDiffOn (r := 1) (β := 1) le_rfl hn
              (hphi.mono hsub) hderiv1_cell ht'
            simp only [Nat.cast_one, Nat.sub_self, Nat.factorial_zero, div_one, pow_one] at h2
            norm_num at h2
            exact mul_le_mul h1 h2 (abs_nonneg _) K.derivSBound_nonneg
        rw [Real.norm_eq_abs, gridPt_succ_sub, abs_of_nonneg hstep_nn] at h_int_bd
        have hnn : 0 ≤ 4 * Bmix * Mphi * (gridStep n) ^ 3 := by positivity
        linarith [show K.derivSBound * (2 * Mphi * gridStep n) * gridStep n =
          2 * K.derivSBound * Mphi * (gridStep n) ^ 2 by ring]
      · rw [zero_add]
        have hdisj : gridPt n (j + 1) ≤ x ∨ x ≤ gridPt n j := by
          rcases lt_or_gt_of_ne hjk with hlt_j | hgt_j
          · exact Or.inl ((gridPt_mono n (Nat.succ_le_of_lt hlt_j)).trans hx_cell.1)
          · exact Or.inr (hx_cell.2.trans (gridPt_mono n (Nat.succ_le_of_lt hgt_j)))
        let c : ℝ := if gridPt n (j + 1) ≤ x
          then deriv (fun σ ↦ K.lower σ (gridPt n j)) x
          else deriv (fun σ ↦ K.upper σ (gridPt n j)) x
        have hc_eq : ∀ t ∈ Set.Ioo (gridPt n j) (gridPt n (j + 1)),
            |ψ t - c| ≤ Bmix * gridStep n := fun t ht ↦ by
          have ht_cell : t ∈ cellIcc n j := ⟨ht.1.le, ht.2.le⟩
          have hj_cell : gridPt n j ∈ cellIcc n j := ⟨le_rfl, hlt.le⟩
          rcases hdisj with hle | hge
          · have hψ_t : ψ t = deriv (fun σ ↦ K.lower σ t) x := by
              dsimp only [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (ht_cell.2.trans hle) h]
            have hψ_j : c = deriv (fun σ ↦ K.lower σ (gridPt n j)) x := by
              dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
            rw [hψ_t, hψ_j]
            have hcd1 : ContDiff ℝ 1 (fun τ ↦ deriv (fun σ ↦ K.lower σ τ) x) :=
              hds_lo_cd.comp (contDiff_const.prodMk contDiff_id)
            have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := unitIcc)
              (f := fun τ ↦ deriv (fun σ ↦ K.lower σ τ) x)
              (f' := fun τ ↦ deriv (fun z ↦ deriv (fun σ ↦ K.lower σ z) x) τ)
              (C := Bmix)
              (fun τ _ ↦ (hcd1.differentiable one_ne_zero τ).hasDerivAt.hasDerivWithinAt)
              (fun τ hτ ↦ by
                rw [Real.norm_eq_abs]; exact (hB₁ x hx_mem τ hτ).trans (le_max_left _ _))
              (convex_Icc 0 1) (hsub hj_cell) (hsub ht_cell)
            rw [Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hmv
            have hdist : t - gridPt n j ≤ gridStep n := by
              rw [← gridPt_succ_sub n j]; linarith [ht.2]
            exact hmv.trans (mul_le_mul_of_nonneg_left hdist hBmix_nn)
          · have hψ_t : ψ t = deriv (fun σ ↦ K.upper σ t) x := by
              dsimp only [ψ]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_le_of_lt hge ht.1) (not_lt.mpr h)]
            have hnot : ¬ (gridPt n (j + 1) ≤ x) := by linarith
            have hψ_j : c = deriv (fun σ ↦ K.upper σ (gridPt n j)) x := by
              dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
            rw [hψ_t, hψ_j]
            have hcd1 : ContDiff ℝ 1 (fun τ ↦ deriv (fun σ ↦ K.upper σ τ) x) :=
              hds_up_cd.comp (contDiff_const.prodMk contDiff_id)
            have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := unitIcc)
              (f := fun τ ↦ deriv (fun σ ↦ K.upper σ τ) x)
              (f' := fun τ ↦ deriv (fun z ↦ deriv (fun σ ↦ K.upper σ z) x) τ)
              (C := Bmix)
              (fun τ _ ↦ (hcd1.differentiable one_ne_zero τ).hasDerivAt.hasDerivWithinAt)
              (fun τ hτ ↦ by
                rw [Real.norm_eq_abs]; exact (hB₂ x hx_mem τ hτ).trans (le_max_right _ _))
              (convex_Icc 0 1) (hsub hj_cell) (hsub ht_cell)
            rw [Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hmv
            have hdist : t - gridPt n j ≤ gridStep n := by
              rw [← gridPt_succ_sub n j]; linarith [ht.2]
            exact hmv.trans (mul_le_mul_of_nonneg_left hdist hBmix_nn)
        have horth_c : ∫ t in gridPt n j..gridPt n (j + 1),
            c * (phi t - cellLegendreProj 1 n j phi t) = 0 := by
          rw [intervalIntegral.integral_const_mul, integral_cell_eq_scaled hn]
          have hsimp : ∀ τ : ℝ, cellLegendreProj 1 n j phi (cellMap n j τ) =
              Polynomial.legendreProj 1 (fun σ ↦ phi (cellMap n j σ)) τ := fun τ ↦ by
            rw [cellLegendreProj_def, cellMap_def, mul_div_cancel₀ _ hn0, add_sub_cancel_left]
          simp_rw [hsimp]
          have hg_int : IntervalIntegrable (fun τ ↦ phi (cellMap n j τ)) volume 0 1 :=
            (hphi.continuousOn.comp
              (((continuous_const.add continuous_id).div_const (n : ℝ)).continuousOn)
              fun _ hτ ↦ cellMap_mem_unitIcc hj_lt hτ).intervalIntegrable_of_Icc zero_le_one
          have hdeg1 : ((Polynomial.C (1 : ℝ))).degree < ((1 : ℕ) : WithBot ℕ) :=
            Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.one_pos)
          have h1 := Polynomial.integral_sub_legendreProj_mul_eval hg_int hdeg1
          simp only [Polynomial.eval_C, mul_one] at h1
          rw [h1, mul_zero, mul_zero]
        have hi_ψ : IntervalIntegrable (fun t ↦ ψ t * (phi t - cellLegendreProj 1 n j phi t))
            volume (gridPt n j) (gridPt n (j + 1)) := by
          have hsub_int := h_ψ_int.mono_set (by
            rw [uIcc_of_le hlt.le, uIcc_of_le zero_le_one]; exact hsub)
          refine hsub_int.congr_ae ?_
          have hne : ∀ᵐ t ∂volume.restrict (uIoc (gridPt n j) (gridPt n (j + 1))),
              t ≠ gridPt n (j + 1) :=
            ae_restrict_of_ae (compl_mem_ae_iff.mpr Real.volume_singleton)
          filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with t ht hne_t
          rw [uIoc_of_le hlt.le] at ht
          have ht_oo : t ∈ Set.Ioo (gridPt n j) (gridPt n (j + 1)) :=
            ⟨ht.1, lt_of_le_of_ne ht.2 hne_t⟩
          rw [show v_c t = phi t - piecewiseLegendreProj 1 n phi t from
              Set.indicator_of_mem (hsub (Ioo_subset_Icc_self ht_oo)) _,
            piecewiseLegendreProj_eq_cell_on_Ioo hj_lt phi ht_oo]
        have hi_c : IntervalIntegrable (fun t ↦ c * (phi t - cellLegendreProj 1 n j phi t))
            volume (gridPt n j) (gridPt n (j + 1)) :=
          (continuousOn_const.mul ((hphi.continuousOn.mono hsub).sub
            ((Polynomial.continuous_legendreProj 1 _).comp
              ((continuous_const.mul continuous_id).sub
                continuous_const)).continuousOn)).intervalIntegrable_of_Icc hlt.le
        have hrew :
            ∫ t in gridPt n j..gridPt n (j + 1), ψ t * (phi t - cellLegendreProj 1 n j phi t) =
            ∫ t in gridPt n j..gridPt n (j + 1),
              (ψ t - c) * (phi t - cellLegendreProj 1 n j phi t) := by
          have heq : (fun t ↦ (ψ t - c) * (phi t - cellLegendreProj 1 n j phi t)) =
              fun t ↦ ψ t * (phi t - cellLegendreProj 1 n j phi t) -
                c * (phi t - cellLegendreProj 1 n j phi t) := by ext t; ring
          rw [heq, intervalIntegral.integral_sub hi_ψ hi_c, horth_c, sub_zero]
        rw [hrew]
        have h_int_bd : ‖∫ t in gridPt n j..gridPt n (j + 1),
              (ψ t - c) * (phi t - cellLegendreProj 1 n j phi t)‖ ≤
            (Bmix * gridStep n) * (2 * Mphi * gridStep n) *
              |(gridPt n (j + 1)) - (gridPt n j)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
          have hne : ∀ᵐ t : ℝ, t ≠ gridPt n (j + 1) := compl_mem_ae_iff.mpr Real.volume_singleton
          filter_upwards [hne] with t hne_t ht
          rw [uIoc_of_le hlt.le] at ht
          have ht_oo : t ∈ Set.Ioo (gridPt n j) (gridPt n (j + 1)) :=
            ⟨ht.1, lt_of_le_of_ne ht.2 hne_t⟩
          have ht' : t ∈ cellIcc n j := Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := hc_eq t ht_oo
          have h2 := abs_sub_cellLegendreProj_le_of_contDiffOn (r := 1) (β := 1) le_rfl hn
            (hphi.mono hsub) hderiv1_cell ht'
          simp only [Nat.cast_one, Nat.sub_self, Nat.factorial_zero, div_one, pow_one] at h2
          norm_num at h2
          exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hBmix_nn hstep_nn)
        rw [Real.norm_eq_abs, gridPt_succ_sub, abs_of_nonneg hstep_nn] at h_int_bd
        refine h_int_bd.trans (by
          have hnn : 0 ≤ Bmix * Mphi * (gridStep n) ^ 3 := by positivity
          linarith [show Bmix * gridStep n * (2 * Mphi * gridStep n) * gridStep n =
            2 * Bmix * Mphi * (gridStep n) ^ 3 by ring])
    calc |∑ j ∈ Finset.range n, ∫ t in gridPt n j..gridPt n (j + 1), ψ t * v_c t|
        ≤ ∑ j ∈ Finset.range n, |∫ t in gridPt n j..gridPt n (j + 1), ψ t * v_c t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range n,
          ((if j = k₀ then 2 * K.derivSBound * Mphi * (gridStep n) ^ 2 else 0) +
            4 * Bmix * Mphi * (gridStep n) ^ 3) := Finset.sum_le_sum hterm
      _ = 2 * K.derivSBound * Mphi * (gridStep n) ^ 2 +
          (n : ℝ) * (4 * Bmix * Mphi * (gridStep n) ^ 3) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) k₀,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hk₀_lt) h,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = C_g' * (gridStep n) ^ 2 := by
          have hstep : (n : ℝ) * gridStep n = 1 := by
            rw [gridStep_def]; exact mul_one_div_cancel hn0
          calc 2 * K.derivSBound * Mphi * (gridStep n) ^ 2 +
                (n : ℝ) * (4 * Bmix * Mphi * (gridStep n) ^ 3)
              = 2 * K.derivSBound * Mphi * (gridStep n) ^ 2 +
                ((n : ℝ) * gridStep n) * (4 * Bmix * Mphi * (gridStep n) ^ 2) := by ring
            _ = C_g' * (gridStep n) ^ 2 := by rw [hstep]; dsimp only [C_g']; ring
  have hres := abs_sub_piecewiseLegendreProj_le_of_deriv_bound (r := 1) le_rfl hn
    (mul_nonneg hC_g'_nn (pow_nonneg hstep_nn 2)) hg_cont hg_diff hg_deriv hs
  have hfin : (1 + ((1 : ℕ) : ℝ) ^ 2) * (C_g' * gridStep n ^ 2) * gridStep n =
      2 * C_g' * (gridStep n) ^ 3 := by
    norm_num; ring
  exact hres.trans_eq hfin

/-- **General Kulkarni `eq:2.14` for all $r \ge 1$**:
for $K : \mathrm{GreenKernel2D}\;(\max r\;2)$ and $\phi \in C^r([0, 1])$,
$\|(I - \pi_n) K (I - \pi_n)\phi\|_\infty \le C h^{r+2}$. -/
theorem abs_sub_proj_integral_greenKernel_mul_sub_proj_le {r : ℕ} (hr : 1 ≤ r)
    (K : GreenKernel2D (max r 2)) {phi : ℝ → ℝ} {Mphi : ℝ} (hphi : ContDiffOn ℝ r phi unitIcc)
    (hMphi : ∀ t ∈ unitIcc, |iteratedDerivWithin r phi unitIcc t| ≤ Mphi) :
    ∃ C ≥ 0, ∀ (n : ℕ), 0 < n → ∀ s ∈ unitIcc,
      let g : ℝ → ℝ :=
        fun x ↦ ∫ t in (0 : ℝ)..1, K.toFun x t * (phi t - piecewiseLegendreProj r n phi t)
      |g s - piecewiseLegendreProj r n g s| ≤ C * (gridStep n) ^ (r + 2) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact abs_sub_proj_integral_greenKernel_mul_sub_proj_r1_le (K.ofLe (by omega)) hphi hMphi
  · have hMphi_nn : 0 ≤ Mphi := (abs_nonneg _).trans (hMphi 0 ⟨le_rfl, zero_le_one⟩)
    set Kr : GreenKernel2D r := K.ofLe (le_max_left r 2)
    set C0 : ℝ := (((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mphi) *
      ((((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Kr.derivTBound r) + Kr.derivTBound 1)
    have hC0_nn : 0 ≤ C0 := mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (by positivity) (Kr.derivTBound_nonneg r)) (Kr.derivTBound_nonneg 1))
    refine ⟨(1 + (r : ℝ) ^ 2) * C0, by positivity, fun n hn s hs ↦ ?_⟩
    dsimp only
    let g : ℝ → ℝ :=
      fun x ↦ ∫ t in (0 : ℝ)..1, K.toFun x t * (phi t - piecewiseLegendreProj r n phi t)
    have hg_bdd : ∀ x ∈ unitIcc, |g x| ≤ C0 * (gridStep n) ^ (r + 2) := fun x hx ↦ by
      have hb := abs_integral_greenKernel_mul_sub_proj_le hr hn Kr hphi hMphi hx
      have hpow : (gridStep n) ^ (2 * r) ≤ (gridStep n) ^ (r + 2) :=
        pow_le_pow_of_le_one (gridStep_nonneg n) (gridStep_le_one hn) (by omega)
      have hstep : ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Kr.derivTBound r *
            (gridStep n) ^ (2 * r) + Kr.derivTBound 1 * (gridStep n) ^ (r + 2) ≤
          ((((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Kr.derivTBound r) + Kr.derivTBound 1) *
            (gridStep n) ^ (r + 2) := by
        have hnn : 0 ≤ ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Kr.derivTBound r :=
          mul_nonneg (by positivity) (Kr.derivTBound_nonneg r)
        nlinarith
      have h1 : (((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mphi) *
          ((((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Kr.derivTBound r) * (gridStep n) ^ (2 * r) +
            Kr.derivTBound 1 * (gridStep n) ^ (r + 2)) ≤ C0 * (gridStep n) ^ (r + 2) := by
        have hle := mul_le_mul_of_nonneg_left hstep (by positivity :
          0 ≤ ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mphi)
        exact hle.trans_eq (by dsimp only [C0]; ring)
      exact hb.trans h1
    calc |g s - piecewiseLegendreProj r n g s|
        ≤ |g s| + |piecewiseLegendreProj r n g s| := abs_sub _ _
      _ ≤ C0 * (gridStep n) ^ (r + 2) + (r : ℝ) ^ 2 * (C0 * (gridStep n) ^ (r + 2)) :=
          add_le_add (hg_bdd s hs) (abs_piecewiseLegendreProj_le r n hg_bdd hs)
      _ = (1 + (r : ℝ) ^ 2) * C0 * (gridStep n) ^ (r + 2) := by ring

/-! ### 3. Canonical $L^\infty([0, 1])$ Embedding and $C^k([0, 1]) \to C^k(\mathbb{R})$ Extension -/

instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure := by
  rw [unitMeasure_def, unitIcc_def]; exact inferInstance

/-- Clamped bounded continuous function on `ℝ` representing a function continuous on `[0, 1]`. -/
def mkClampBCF (x : ℝ → ℝ) (hx : ContinuousOn x unitIcc) :
    BoundedContinuousFunction ℝ ℝ :=
  let hc : Continuous (fun y : Set.Icc (0 : ℝ) 1 ↦ x y.1) :=
    continuousOn_iff_continuous_domRestrict.mp (by simpa [unitIcc_def] using hx)
  let f : C(ℝ, ℝ) := ⟨fun t ↦ x (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ),
    hc.comp continuous_projIcc⟩
  BoundedContinuousFunction.mkOfBound f (2 * supNormIcc x) fun s t ↦ by
    have hbdd := bddAbove_abs_image_of_continuousOn hx
    have hs : (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ∈ unitIcc :=
      (Set.projIcc 0 1 zero_le_one s).2
    have ht : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ unitIcc :=
      (Set.projIcc 0 1 zero_le_one t).2
    have hsb := abs_le_supNormIcc hbdd hs
    have htb := abs_le_supNormIcc hbdd ht
    change dist (x (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ))
      (x (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) ≤ 2 * supNormIcc x
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith)

/-- Canonical embedding of a continuous function on `unitIcc` into
`LInfUnit = Lp ℝ ⊤ unitMeasure`, extending `x` outside `[0, 1]` by clamping to `[0, 1]`. -/
def toLInfUnit (x : ℝ → ℝ) (hx : ContinuousOn x unitIcc) : LInfUnit :=
  BoundedContinuousFunction.toLp (p := (⊤ : ℝ≥0∞)) (μ := unitMeasure) (𝕜 := ℝ) (mkClampBCF x hx)

/-- Norm bound `‖toLInfUnit x hx‖ ≤ supNormIcc x` linking the canonical `LInfUnit` norm to
`supNormIcc`. -/
theorem norm_toLInfUnit_le_supNormIcc {x : ℝ → ℝ} (hx : ContinuousOn x unitIcc) :
    ‖toLInfUnit x hx‖ ≤ supNormIcc x := by
  have hbdd := bddAbove_abs_image_of_continuousOn hx
  have hle : ‖toLInfUnit x hx‖ ≤
      (measureUnivNNReal unitMeasure : ℝ) ^ (⊤ : ℝ≥0∞).toReal⁻¹ * supNormIcc x := by
    refine Lp.norm_le_of_ae_bound (supNormIcc_nonneg x) ?_
    have hae : (toLInfUnit x hx : ℝ → ℝ) =ᵐ[unitMeasure] (mkClampBCF x hx : ℝ → ℝ) :=
      BoundedContinuousFunction.coeFn_toLp (p := (⊤ : ℝ≥0∞)) (μ := unitMeasure) (𝕜 := ℝ)
        (mkClampBCF x hx)
    filter_upwards [hae] with t ht
    rw [ht, Real.norm_eq_abs]
    have htp : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ unitIcc :=
      (Set.projIcc 0 1 zero_le_one t).2
    exact abs_le_supNormIcc hbdd htp
  refine hle.trans_eq ?_
  simp

/-- Taylor polynomial of degree `< k` of `g` within `unitIcc` centered at `a`. -/
def unitTaylorPoly (k : ℕ) (g : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, iteratedDerivWithin j g unitIcc a / (j ! : ℝ) * (x - a) ^ j

/-- Global $C^k(\mathbb{R})$ extension of a $C^k([0, 1])$ function using degree-$\le k$ Taylor
polynomials on `(-∞, 0)` and `(1, +∞)`. -/
def extendUnitIcc (k : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then unitTaylorPoly (k + 1) g 0 x
  else if 1 < x then unitTaylorPoly (k + 1) g 1 x
  else g x

lemma extendUnitIcc_eq_on (k : ℕ) (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ unitIcc) :
    extendUnitIcc k g x = g x := by
  dsimp only [extendUnitIcc]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd hx.1 (not_le.mpr h)),
    ite_eq_right_iff.mpr (fun h ↦ absurd hx.2 (not_le.mpr h))]

private lemma unitTaylorPoly_self (k : ℕ) (g : ℝ → ℝ) (a : ℝ) :
    unitTaylorPoly (k + 1) g a a = g a := by
  dsimp only [unitTaylorPoly]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [zero_pow hj])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h)]
  simp [iteratedDerivWithin_zero]

private lemma continuous_unitTaylorPoly (k : ℕ) (g : ℝ → ℝ) (a : ℝ) :
    Continuous (unitTaylorPoly k g a) := by
  unfold unitTaylorPoly
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_id.sub continuous_const).pow j)

private lemma hasDerivAt_unitTaylorPoly_succ (k : ℕ) (g : ℝ → ℝ) (a x : ℝ) :
    HasDerivAt (unitTaylorPoly (k + 2) g a)
      (unitTaylorPoly (k + 1) (derivWithin g unitIcc) a x) x := by
  dsimp only [unitTaylorPoly]
  have hsum_eq : (fun y ↦ ∑ j ∈ Finset.range (k + 2),
        iteratedDerivWithin j g unitIcc a / (j ! : ℝ) * (y - a) ^ j) =
      fun y ↦ iteratedDerivWithin 0 g unitIcc a + ∑ j ∈ Finset.range (k + 1),
        iteratedDerivWithin (j + 1) g unitIcc a / ((j + 1)! : ℝ) * (y - a) ^ (j + 1) := by
    ext y
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  rw [show unitTaylorPoly (k + 2) g a = fun y ↦ iteratedDerivWithin 0 g unitIcc a +
      ∑ j ∈ Finset.range (k + 1),
        iteratedDerivWithin (j + 1) g unitIcc a / ((j + 1)! : ℝ) * (y - a) ^ (j + 1) by
      exact hsum_eq]
  have hderiv_sum : HasDerivAt (fun y : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        iteratedDerivWithin (j + 1) g unitIcc a / ((j + 1)! : ℝ) * (y - a) ^ (j + 1))
      (∑ j ∈ Finset.range (k + 1),
        iteratedDerivWithin (j + 1) g unitIcc a / ((j + 1)! : ℝ) * ((j + 1 : ℝ) * (x - a) ^ j))
      x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (j + 1)) ((j + 1 : ℝ) * (x - a) ^ j) x := by
      have hp := (hasDerivAt_pow (j + 1) (x - a)).comp x hsub
      simpa [Function.comp_def, mul_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hp
    exact hpow.const_mul (iteratedDerivWithin (j + 1) g unitIcc a / ((j + 1)! : ℝ))
  refine (hderiv_sum.const_add _).congr_deriv ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hne : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

/-- Global $C^k(\mathbb{R})$ regularity of `extendUnitIcc k g` from `ContDiffOn ℝ k g unitIcc`,
together with exact derivative preservation on `[0, 1]`. -/
theorem contDiff_extendUnitIcc : ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiffOn ℝ k g unitIcc →
    ContDiff ℝ (k : WithTop ℕ∞) (extendUnitIcc k g)
  | 0, g, hg => by
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    have h_l : ContinuousOn (extendUnitIcc 0 g) (Set.Iic 0) :=
      (continuous_unitTaylorPoly 1 g 0).continuousOn.congr fun x hx ↦ by
        rcases lt_or_eq_of_le hx with hlt | rfl
        · dsimp only [extendUnitIcc]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        · rw [extendUnitIcc_eq_on 0 g ⟨le_rfl, zero_le_one⟩, unitTaylorPoly_self]
    have h_m : ContinuousOn (extendUnitIcc 0 g) unitIcc :=
      hg.continuousOn.congr fun x hx ↦ extendUnitIcc_eq_on 0 g hx
    have h_r : ContinuousOn (extendUnitIcc 0 g) (Set.Ici 1) :=
      (continuous_unitTaylorPoly 1 g 1).continuousOn.congr fun x hx ↦ by
        rcases lt_or_eq_of_le hx with hlt | rfl
        · dsimp only [extendUnitIcc]
          rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        · rw [extendUnitIcc_eq_on 0 g ⟨zero_le_one, le_rfl⟩, unitTaylorPoly_self]
    have h_lm : ContinuousOn (extendUnitIcc 0 g) (Set.Iic 0 ∪ unitIcc) :=
      h_l.union_of_isClosed h_m isClosed_Iic isClosed_Icc
    have h_all : ContinuousOn (extendUnitIcc 0 g) ((Set.Iic 0 ∪ unitIcc) ∪ Set.Ici 1) :=
      h_lm.union_of_isClosed h_r (isClosed_Iic.union isClosed_Icc) isClosed_Ici
    have huniv : (Set.Iic 0 ∪ unitIcc) ∪ Set.Ici 1 = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, unitIcc_def, Set.mem_Icc, Set.mem_Ici,
        Set.mem_univ, iff_true]
      rcases le_total x 0 with h0 | h0
      · exact Or.inl (Or.inl h0)
      · rcases le_total x 1 with h1 | h1
        · exact Or.inl (Or.inr ⟨h0, h1⟩)
        · exact Or.inr h1
    rw [huniv, continuousOn_univ] at h_all
    exact h_all
  | k + 1, g, hg => by
    have hg_d : ContDiffOn ℝ k (derivWithin g unitIcc) unitIcc :=
      hg.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast)
    have ih := contDiff_extendUnitIcc k hg_d
    have hd_all : ∀ x : ℝ, HasDerivAt (extendUnitIcc (k + 1) g)
        (extendUnitIcc k (derivWithin g unitIcc) x) x := by
      intro x
      have h_l_eq : Set.EqOn (extendUnitIcc (k + 1) g) (unitTaylorPoly (k + 2) g 0) (Set.Iic 0) :=
        fun y hy ↦ by
          rcases lt_or_eq_of_le hy with hlt | rfl
          · dsimp only [extendUnitIcc]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          · rw [extendUnitIcc_eq_on (k + 1) g ⟨le_rfl, zero_le_one⟩, unitTaylorPoly_self]
      have h_r_eq : Set.EqOn (extendUnitIcc (k + 1) g) (unitTaylorPoly (k + 2) g 1) (Set.Ici 1) :=
        fun y hy ↦ by
          rcases lt_or_eq_of_le hy with hlt | rfl
          · dsimp only [extendUnitIcc]
            rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
              ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          · rw [extendUnitIcc_eq_on (k + 1) g ⟨zero_le_one, le_rfl⟩, unitTaylorPoly_self]
      rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · have hev : extendUnitIcc (k + 1) g =ᶠ[𝓝 x] unitTaylorPoly (k + 2) g 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hx0) fun y hy ↦ h_l_eq hy.le
        have hd0 : HasDerivAt (unitTaylorPoly (k + 2) g 0)
            (unitTaylorPoly (k + 1) (derivWithin g unitIcc) 0 x) x :=
          hasDerivAt_unitTaylorPoly_succ k g 0 x
        have heq_v : extendUnitIcc k (derivWithin g unitIcc) x =
            unitTaylorPoly (k + 1) (derivWithin g unitIcc) 0 x := by
          dsimp only [extendUnitIcc]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
        rw [heq_v]
        exact hd0.congr_of_eventuallyEq hev
      · have hd_l : HasDerivWithinAt (extendUnitIcc (k + 1) g) (derivWithin g unitIcc 0)
            (Set.Iic 0) 0 := by
          have hd0 := (hasDerivAt_unitTaylorPoly_succ k g 0 0).hasDerivWithinAt (s := Set.Iic 0)
          rw [unitTaylorPoly_self] at hd0
          exact hd0.congr (fun y hy ↦ h_l_eq hy) (h_l_eq le_rfl)
        have hd_m : HasDerivWithinAt (extendUnitIcc (k + 1) g) (derivWithin g unitIcc 0)
            unitIcc 0 := by
          have hg0 := (hg.differentiableOn (by simp) 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
          exact hg0.congr (fun y hy ↦ extendUnitIcc_eq_on (k + 1) g hy)
            (extendUnitIcc_eq_on (k + 1) g ⟨le_rfl, zero_le_one⟩)
        have h_union := (hd_l.union hd_m).hasDerivAt (by
          refine mem_nhds_iff.mpr ⟨Set.Iio 1, fun y hy ↦ ?_, isOpen_Iio, zero_lt_one⟩
          rcases le_or_gt y 0 with hy0 | hy0
          · exact Or.inl hy0
          · exact Or.inr ⟨hy0.le, hy.le⟩)
        rwa [extendUnitIcc_eq_on k (derivWithin g unitIcc) ⟨le_rfl, zero_le_one⟩]
      · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
        · have hev : extendUnitIcc (k + 1) g =ᶠ[𝓝 x] g :=
            Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) fun y hy ↦
              extendUnitIcc_eq_on (k + 1) g ⟨hy.1.le, hy.2.le⟩
          have hgx :=
            (hg.differentiableOn (by simp) x ⟨hx0.le, hx1.le⟩).hasDerivWithinAt.hasDerivAt
              (Icc_mem_nhds hx0 hx1)
          rw [extendUnitIcc_eq_on k (derivWithin g unitIcc) ⟨hx0.le, hx1.le⟩]
          exact hgx.congr_of_eventuallyEq hev
        · have hd_m : HasDerivWithinAt (extendUnitIcc (k + 1) g) (derivWithin g unitIcc 1)
              unitIcc 1 := by
            have hg1 := (hg.differentiableOn (by simp) 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
            exact hg1.congr (fun y hy ↦ extendUnitIcc_eq_on (k + 1) g hy)
              (extendUnitIcc_eq_on (k + 1) g ⟨zero_le_one, le_rfl⟩)
          have hd_r : HasDerivWithinAt (extendUnitIcc (k + 1) g) (derivWithin g unitIcc 1)
              (Set.Ici 1) 1 := by
            have hd1 := (hasDerivAt_unitTaylorPoly_succ k g 1 1).hasDerivWithinAt (s := Set.Ici 1)
            rw [unitTaylorPoly_self] at hd1
            exact hd1.congr (fun y hy ↦ h_r_eq hy) (h_r_eq le_rfl)
          have h_union := (hd_m.union hd_r).hasDerivAt (by
            refine mem_nhds_iff.mpr ⟨Set.Ioi 0, fun y hy ↦ ?_, isOpen_Ioi, zero_lt_one⟩
            rcases le_or_gt y 1 with hy1 | hy1
            · exact Or.inl ⟨hy.le, hy1⟩
            · exact Or.inr hy1.le)
          rwa [extendUnitIcc_eq_on k (derivWithin g unitIcc) ⟨zero_le_one, le_rfl⟩]
        · have hev : extendUnitIcc (k + 1) g =ᶠ[𝓝 x] unitTaylorPoly (k + 2) g 1 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hx1) fun y hy ↦ h_r_eq hy.le
          have hd1 : HasDerivAt (unitTaylorPoly (k + 2) g 1)
              (unitTaylorPoly (k + 1) (derivWithin g unitIcc) 1 x) x :=
            hasDerivAt_unitTaylorPoly_succ k g 1 x
          have heq_v : extendUnitIcc k (derivWithin g unitIcc) x =
              unitTaylorPoly (k + 1) (derivWithin g unitIcc) 1 x := by
            dsimp only [extendUnitIcc]
            rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
              ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
          rw [heq_v]
          exact hd1.congr_of_eventuallyEq hev
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd_all x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    have hderiv_eq : deriv (extendUnitIcc (k + 1) g) = extendUnitIcc k (derivWithin g unitIcc) :=
      funext fun x ↦ (hd_all x).deriv
    rw [hderiv_eq]
    exact ih

/-- On `[0, 1]`, `iteratedDeriv j (extendUnitIcc k g) x = iteratedDerivWithin j g unitIcc x`
for all `j ≤ k`. -/
theorem iteratedDeriv_extendUnitIcc_eq (k : ℕ) {g : ℝ → ℝ} (hg : ContDiffOn ℝ k g unitIcc) :
    ∀ j ≤ k, ∀ x ∈ unitIcc,
      iteratedDeriv j (extendUnitIcc k g) x = iteratedDerivWithin j g unitIcc x := by
  intro j hj x hx
  have hcd : ContDiff ℝ (j : WithTop ℕ∞) (extendUnitIcc k g) :=
    (contDiff_extendUnitIcc k hg).of_le (Nat.cast_le.mpr hj)
  have h_eq : EqOn (extendUnitIcc k g) g unitIcc := fun y hy ↦ extendUnitIcc_eq_on k g hy
  rw [← iteratedDerivWithin_congr h_eq hx]
  exact (iteratedDerivWithin_Icc_eq_iteratedDeriv zero_lt_one j hcd x hx).symm

/-! ### 4. Atkinson–Potra Corollary 3.2: Smoothness Bootstrap for Urysohn Solutions -/

/-- Leibniz differentiation of `s ↦ ∫ η in a..s, Y (s, η)` for continuous `Y, Ys : ℝ × ℝ → ℝ`
with `∀ s η, HasDerivAt (fun z ↦ Y (z, η)) (Ys (s, η)) s`. -/
private lemma hasDerivAt_integral_upper_var_of_hasDerivAt {Y Ys : ℝ × ℝ → ℝ}
    (hY : Continuous Y) (hYs : Continuous Ys)
    (hd : ∀ s η : ℝ, HasDerivAt (fun z ↦ Y (z, η)) (Ys (s, η)) s) (a s₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ η in a..s, Y (s, η))
      ((∫ η in a..s₀, Ys (s₀, η)) + Y (s₀, s₀)) s₀ := by
  have hfixed : HasDerivAt (fun s ↦ ∫ η in a..s₀, Y (s, η))
      (∫ η in a..s₀, Ys (s₀, η)) s₀ := by
    let K_box : Set (ℝ × ℝ) := Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ uIcc a s₀
    have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_uIcc
    obtain ⟨B, hB⟩ := (hK_comp.image_of_continuousOn hYs.abs.continuousOn).bddAbove
    have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
    have hYc : ∀ s : ℝ, Continuous (fun η ↦ Y (s, η)) := fun s ↦
      hY.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s η ↦ Y (s, η)) (F' := fun s η ↦ Ys (s, η))
      (bound := fun _ ↦ max B 0) (a := a) (b := s₀) (x₀ := s₀) hball
      (Filter.Eventually.of_forall fun s ↦ (hYc s).aestronglyMeasurable)
      ((hYc s₀).intervalIntegrable a s₀)
      (hYs.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η hη s hs ↦ by
        rw [Real.norm_eq_abs]
        have hs_mem : s ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          exact ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
        exact (hB ⟨(s, η), ⟨hs_mem, uIoc_subset_uIcc hη⟩, rfl⟩).trans (le_max_left _ _))
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun η _ s _ ↦ hd s η)).2
  have hYc₀ : Continuous (fun η ↦ Y (s₀, η)) :=
    hY.comp (continuous_const.prodMk continuous_id)
  have hftc : HasDerivAt (fun s ↦ ∫ η in a..s, Y (s₀, η)) (Y (s₀, s₀)) s₀ :=
    intervalIntegral.integral_hasDerivAt_right (hYc₀.intervalIntegrable a s₀)
      (hYc₀.stronglyMeasurableAtFilter volume (𝓝 s₀)) hYc₀.continuousAt
  have hrem : HasDerivAt (fun s ↦ ∫ η in s₀..s, (Y (s, η) - Y (s₀, η))) 0 s₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let K_box : Set (ℝ × ℝ) := Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)
    have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M1, hM1⟩ := (hK_comp.image_of_continuousOn hYs.abs.continuousOn).bddAbove
    set M : ℝ := max M1 0 + 1
    have hM_pos : 0 < M := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨min 1 (c / M), lt_min zero_lt_one (div_pos hc hM_pos),
      fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [Real.norm_eq_abs] at hh ⊢
    have hh1 : |h| < 1 := hh.trans_le (min_le_left _ _)
    have hhc : |h| < c / M := hh.trans_le (min_le_right _ _)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun η ↦ Y (s₀ + h, η) - Y (s₀, η)) (a := s₀) (b := s₀ + h)
      (C := M * |h|) fun η hη ↦ by
        have hη_mem : η ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
          have h1 := uIoc_subset_uIcc hη
          rw [Set.mem_uIcc] at h1
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            exact ⟨by linarith [(abs_lt.mp hh1).1], by linarith [(abs_lt.mp hh1).2]⟩
        rw [Real.norm_eq_abs]
        have hmvt := (convex_Icc (s₀ - 1) (s₀ + 1)).norm_image_sub_le_of_norm_deriv_le
          (C := max M1 0) (x := s₀) (y := s₀ + h)
          (fun z _ ↦ (hd z η).differentiableAt)
          (fun z hz ↦ by
            rw [Real.norm_eq_abs, (hd z η).deriv]
            exact (hM1 ⟨(z, η), ⟨hz, hη_mem⟩, rfl⟩).trans (le_max_left _ _))
          ⟨by linarith, by linarith⟩
          ⟨by linarith [(abs_lt.mp hh1).1], by linarith [(abs_lt.mp hh1).2]⟩
        simp only [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
        exact hmvt.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (abs_nonneg _))
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hbd
    calc |∫ η in s₀..s₀ + h, (Y (s₀ + h, η) - Y (s₀, η))|
        ≤ M * |h| * |h| := hbd
      _ ≤ M * (c / M) * |h| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhc.le hM_pos.le) (abs_nonneg _)
      _ = c * |h| := by rw [mul_div_cancel₀ _ hM_pos.ne']
  have hsum := ((hfixed.add hftc).sub
    (hasDerivAt_const s₀ (∫ η in a..s₀, Y (s₀, η)))).add hrem
  simp only [sub_zero, add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  have hi1 : IntervalIntegrable (fun η ↦ Y (s, η)) volume a s₀ :=
    (hY.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a s₀
  have hi2 : IntervalIntegrable (fun η ↦ Y (s, η)) volume s₀ s :=
    (hY.comp (continuous_const.prodMk continuous_id)).intervalIntegrable s₀ s
  have hi3 : IntervalIntegrable (fun η ↦ Y (s₀, η)) volume a s₀ :=
    (hY.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a s₀
  have hi4 : IntervalIntegrable (fun η ↦ Y (s₀, η)) volume s₀ s :=
    (hY.comp (continuous_const.prodMk continuous_id)).intervalIntegrable s₀ s
  have hsub : ∫ η in s₀..s, (Y (s, η) - Y (s₀, η)) =
      (∫ η in s₀..s, Y (s, η)) - ∫ η in s₀..s, Y (s₀, η) :=
    intervalIntegral.integral_sub hi2 hi4
  rw [← integral_add_adjacent_intervals hi1 hi2, ← integral_add_adjacent_intervals hi3 hi4, hsub]
  ring

/-- Leibniz differentiation of `s ↦ ∫ η in s..b, Y (s, η)` for continuous `Y, Ys : ℝ × ℝ → ℝ`
with `∀ s η, HasDerivAt (fun z ↦ Y (z, η)) (Ys (s, η)) s`. -/
private lemma hasDerivAt_integral_lower_var_of_hasDerivAt {Y Ys : ℝ × ℝ → ℝ}
    (hY : Continuous Y) (hYs : Continuous Ys)
    (hd : ∀ s η : ℝ, HasDerivAt (fun z ↦ Y (z, η)) (Ys (s, η)) s) (b s₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ η in s..b, Y (s, η))
      ((∫ η in s₀..b, Ys (s₀, η)) - Y (s₀, s₀)) s₀ := by
  have h := (hasDerivAt_integral_upper_var_of_hasDerivAt hY hYs hd b s₀).neg
  have heq : (fun s ↦ ∫ η in s..b, Y (s, η)) = (-fun s ↦ ∫ η in b..s, Y (s, η)) :=
    funext fun s ↦ intervalIntegral.integral_symm b s
  rw [heq]
  convert h using 1
  rw [intervalIntegral.integral_symm b s₀]; ring

/-- **Atkinson–Potra Corollary 3.2 (`main.tex:321`)**:
if $f \in C^d([0, 1])$, $\kappa \in \mathscr{G}_4(d, 0)$, and $\varphi \in L^\infty([0, 1])$
solves the Urysohn integral equation $\varphi(s) - \mathcal{K}(\varphi)(s) = f(s)$ on $[0, 1]$,
then $\varphi \in C^d([0, 1])$. -/
theorem contDiffOn_of_isUrysohnSolution {d : ℕ} (K : GreenUrysohnKernel d)
    {f phi : ℝ → ℝ} (hf_cd : ContDiffOn ℝ d f unitIcc)
    (hphi_meas : Measurable phi)
    (hphi_bdd : ∃ B, ∀ t ∈ unitIcc, |phi t| ≤ B)
    (hsol_phi : IsUrysohnSolution K.κ f phi) :
    ContDiffOn ℝ d phi unitIcc := by
  have hphi_eq : ∀ s ∈ unitIcc, phi s = f s + urysohnOp K.κ phi s := fun s hs ↦ by
    linarith [hsol_phi s hs]
  suffices hmain : ∀ k ≤ d, ContDiffOn ℝ (k : WithTop ℕ∞) phi unitIcc from
    hmain d le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    obtain ⟨B, hB⟩ := hphi_bdd
    exact (hf_cd.continuousOn.add (K.continuousOn_urysohnOp hphi_meas hB)).congr
      fun s hs ↦ hphi_eq s hs
  | succ k ih =>
    have hk_phi : ContDiffOn ℝ (k : WithTop ℕ∞) phi unitIcc := ih (Nat.le_of_succ_le hk)
    let φt : ℝ → ℝ := extendUnitIcc k phi
    have hφt_cd : ContDiff ℝ (k : WithTop ℕ∞) φt := contDiff_extendUnitIcc k hk_phi
    have hφt_cont : Continuous φt := hφt_cd.continuous
    have hφt_eq : ∀ t ∈ unitIcc, φt t = phi t := fun t ht ↦ extendUnitIcc_eq_on k phi ht
    have hκ₁_1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ K.κ₁ q.1 q.2.1 q.2.2) :=
      K.contDiff_κ₁.of_le (by norm_cast; omega)
    have hκ₂_1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ K.κ₂ q.1 q.2.1 q.2.2) :=
      K.contDiff_κ₂.of_le (by norm_cast; omega)
    have hκ₁_k1 : ContDiff ℝ ((k : ℕ∞) + 1) (fun q : ℝ × ℝ × ℝ ↦ K.κ₁ q.1 q.2.1 q.2.2) :=
      K.contDiff_κ₁.of_le (by norm_cast)
    have hκ₂_k1 : ContDiff ℝ ((k : ℕ∞) + 1) (fun q : ℝ × ℝ × ℝ ↦ K.κ₂ q.1 q.2.1 q.2.2) :=
      K.contDiff_κ₂.of_le (by norm_cast)
    let Y₁ : ℝ × ℝ → ℝ := fun p ↦ K.κ₁ p.1 p.2 (φt p.2)
    let Y₂ : ℝ × ℝ → ℝ := fun p ↦ K.κ₂ p.1 p.2 (φt p.2)
    let Y₁s : ℝ × ℝ → ℝ := fun p ↦
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ K.κ₁ q.1 q.2.1 q.2.2) (p.1, p.2, φt p.2) (1, 0, 0)
    let Y₂s : ℝ × ℝ → ℝ := fun p ↦
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ K.κ₂ q.1 q.2.1 q.2.2) (p.1, p.2, φt p.2) (1, 0, 0)
    have hmap_k : ContDiff ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (p.1, p.2, φt p.2)) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk (hφt_cd.comp contDiff_snd))
    have hY₁_cont : Continuous Y₁ :=
      hκ₁_1.continuous.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (hφt_cont.comp continuous_snd)))
    have hY₂_cont : Continuous Y₂ :=
      hκ₂_1.continuous.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (hφt_cont.comp continuous_snd)))
    have hY₁s_cd : ContDiff ℝ (k : WithTop ℕ∞) Y₁s :=
      (((contDiff_succ_iff_fderiv.mp hκ₁_k1).2.2).clm_apply contDiff_const).comp hmap_k
    have hY₂s_cd : ContDiff ℝ (k : WithTop ℕ∞) Y₂s :=
      (((contDiff_succ_iff_fderiv.mp hκ₂_k1).2.2).clm_apply contDiff_const).comp hmap_k
    have hd₁ : ∀ s η : ℝ, HasDerivAt (fun z ↦ Y₁ (z, η)) (Y₁s (s, η)) s := fun s η ↦ by
      have hf := (hκ₁_1.differentiable one_ne_zero (s, η, φt η)).hasFDerivAt
      have hp : HasDerivAt (fun z : ℝ ↦ (z, η, φt η)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk ((hasDerivAt_const s η).prodMk (hasDerivAt_const s (φt η)))
      exact hf.comp_hasDerivAt s hp
    have hd₂ : ∀ s η : ℝ, HasDerivAt (fun z ↦ Y₂ (z, η)) (Y₂s (s, η)) s := fun s η ↦ by
      have hf := (hκ₂_1.differentiable one_ne_zero (s, η, φt η)).hasFDerivAt
      have hp : HasDerivAt (fun z : ℝ ↦ (z, η, φt η)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk ((hasDerivAt_const s η).prodMk (hasDerivAt_const s (φt η)))
      exact hf.comp_hasDerivAt s hp
    let G : ℝ → ℝ := fun s ↦ (∫ η in (0 : ℝ)..s, Y₁ (s, η)) + (∫ η in s..1, Y₂ (s, η))
    let Gs : ℝ → ℝ := fun s ↦ (∫ η in (0 : ℝ)..s, Y₁s (s, η)) + (∫ η in s..1, Y₂s (s, η))
    have hGs_cd : ContDiff ℝ (k : WithTop ℕ∞) Gs := by
      have h1 : ContDiff ℝ (k : WithTop ℕ∞)
          (fun p : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..p.1, Y₁s (p.1, η)) :=
        contDiff_parametric_intervalIntegral_var
          (F := fun q : ℝ × ℝ × ℝ ↦ Y₁s (q.1, q.2.2))
          (hY₁s_cd.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
          contDiff_const contDiff_fst
      have h2 : ContDiff ℝ (k : WithTop ℕ∞)
          (fun p : ℝ × ℝ ↦ ∫ η in p.1..1, Y₂s (p.1, η)) :=
        contDiff_parametric_intervalIntegral_var
          (F := fun q : ℝ × ℝ × ℝ ↦ Y₂s (q.1, q.2.2))
          (hY₂s_cd.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
          contDiff_fst contDiff_const
      exact (h1.add h2).comp (contDiff_id.prodMk contDiff_id)
    have hGs_cont : Continuous Gs := hGs_cd.continuous
    have hG_deriv : ∀ s ∈ unitIcc, HasDerivAt G (Gs s) s := fun s hs ↦ by
      have h1 := hasDerivAt_integral_upper_var_of_hasDerivAt hY₁_cont hY₁s_cd.continuous hd₁ 0 s
      have h2 := hasDerivAt_integral_lower_var_of_hasDerivAt hY₂_cont hY₂s_cd.continuous hd₂ 1 s
      have hdiag : Y₁ (s, s) = Y₂ (s, s) := by
        dsimp only [Y₁, Y₂]
        rw [← K.κ_eq_κ₁ hs.1 le_rfl hs.2, K.κ_eq_κ₂ hs.1 le_rfl hs.2]
      convert h1.add h2 using 1
      dsimp only [Gs]
      linarith
    let H : ℝ → ℝ := fun s ↦ G 0 + ∫ τ in (0 : ℝ)..s, Gs τ
    have hH_deriv : ∀ s : ℝ, HasDerivAt H (Gs s) s := fun s ↦ by
      dsimp only [H]
      exact ((hasDerivAt_const s (G 0)).fun_add
        (intervalIntegral.integral_hasDerivAt_right (hGs_cont.intervalIntegrable 0 s)
          (hGs_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hGs_cont.continuousAt)).congr_deriv
        (zero_add (Gs s))
    have hH_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) H := by
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hH_deriv s).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      have hdeq : deriv H = Gs := funext fun s ↦ (hH_deriv s).deriv
      rw [hdeq]; exact hGs_cd
    have hK_eq_H : ∀ s ∈ unitIcc, urysohnOp K.κ phi s = H s := fun s hs ↦ by
      have hG_eq_H : G s = H s := by
        have hftc := integral_eq_sub_of_hasDerivAt
          (f := G) (f' := Gs) (a := 0) (b := s)
          (fun τ hτ ↦ hG_deriv τ (by
            rw [uIcc_of_le hs.1] at hτ
            exact ⟨hτ.1, hτ.2.trans hs.2⟩))
          (hGs_cont.intervalIntegrable 0 s)
        dsimp only [H]; linarith
      rw [← hG_eq_H, urysohnOp_apply]
      have hcongr : ∫ t in (0 : ℝ)..1, K.κ s t (phi t) = ∫ t in (0 : ℝ)..1, K.κ s t (φt t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; rw [hφt_eq t ht]
      rw [hcongr]
      have hslice_cont : ContinuousOn (fun t ↦ K.κ s t (φt t)) unitIcc := by
        have h0 := K.continuousOn_du 0 (by omega)
        have hmp : Continuous (fun t : ℝ ↦ (s, t, φt t)) :=
          continuous_const.prodMk (continuous_id.prodMk hφt_cont)
        exact (h0.comp hmp.continuousOn fun t ht ↦ ⟨hs, ht⟩).congr fun t _ ↦ by
          simp [iteratedDeriv_zero]
      have hi_l : IntervalIntegrable (fun t ↦ K.κ s t (φt t)) volume 0 s :=
        (hslice_cont.mono fun t ht ↦ by
          rw [uIcc_of_le hs.1] at ht; exact ⟨ht.1, ht.2.trans hs.2⟩).intervalIntegrable
      have hi_r : IntervalIntegrable (fun t ↦ K.κ s t (φt t)) volume s 1 :=
        (hslice_cont.mono fun t ht ↦ by
          rw [uIcc_of_le hs.2] at ht; exact ⟨hs.1.trans ht.1, ht.2⟩).intervalIntegrable
      rw [← integral_add_adjacent_intervals hi_l hi_r]
      dsimp only [G, Y₁, Y₂]
      congr 1
      · refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hs.1] at ht
        exact K.κ_eq_κ₁ ht.1 ht.2 hs.2
      · refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hs.2] at ht
        exact K.κ_eq_κ₂ hs.1 ht.1 ht.2
    have hK_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (urysohnOp K.κ phi) unitIcc :=
      hH_cd.contDiffOn.congr hK_eq_H
    have hf_k1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f unitIcc :=
      hf_cd.of_le (Nat.cast_le.mpr hk)
    exact (hf_k1.add hK_cd).congr fun s hs ↦ hphi_eq s hs

/-- Equivalence of `NotEigenvalueOne` for the raw linearized kernel `K.ell s t (phi t)` and for
the extended `GreenKernel2D` `(K.ellStar (extendUnitIcc d phi) ...).toFun`. -/
lemma notEigenvalueOne_ellStar_extendUnitIcc {d : ℕ} (K : GreenUrysohnKernel d)
    {phi : ℝ → ℝ} (hphi_cd : ContDiffOn ℝ d phi unitIcc)
    (hne : NotEigenvalueOne (fun s t ↦ K.ell s t (phi t))) :
    NotEigenvalueOne
      (K.ellStar (extendUnitIcc d phi) (contDiff_extendUnitIcc d hphi_cd)).toFun := by
  intro v hv_cont hv_eig
  refine hne v hv_cont fun s hs ↦ ?_
  rw [hv_eig s hs]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  change (K.ell s t (extendUnitIcc d phi t)) * v t = K.ell s t (phi t) * v t
  rw [extendUnitIcc_eq_on d phi ht]

end Papers.arxiv_2012_08879

