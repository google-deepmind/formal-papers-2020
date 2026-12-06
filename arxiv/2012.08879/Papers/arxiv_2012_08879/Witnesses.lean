module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_08879.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Non-Degenerate Domain Instantiation and Closed-Form Nonlinear Urysohn Witnesses

Provides concrete, non-degenerate Urysohn integral equations with Green's kernels demonstrating:

1. **Non-degenerate Sturm–Liouville / Hammerstein kernels (`hammersteinCubicKernel` and
   `sturmLiouvilleQuadKernel`)**:
   - `GreenUrysohnKernel d` is inhabited for every $d \in \mathbb{N}$ by genuinely non-smooth
     Green's kernels whose linearized kernel $\ell_*$ has a nonzero derivative jump across the
     diagonal $s = t$ and whose quadratic derivative kernel $q_*$ is non-vanishing.
   - All hypotheses of `thm_3_4_iterated_galerkin_asymptotic_expansion` and
     `thm_3_5_richardson_extrapolation` hold jointly for a **non-zero** solution $\varphi(t) = t$
     and genuine iterated Galerkin approximations $x_n^S \to \varphi$ constructed via Banach's
     contraction mapping theorem (`sturmLiouvilleQuad_joint_hypotheses_and_main_theorem`).
2. **Closed-form nonlinear Urysohn integral equation (`quadraticRankOneKernel`)**:
   - For $\kappa(s, t, u) = \frac{1}{8} u^2$, $\varphi(t) = t$, $f(s) = s - \frac{1}{24}$, and
     $r = 1$, constructs the exact closed-form iterated Galerkin solution
     $x_n^S(s) = s + \delta_n$ for every $n \ge 1$, proves $\mathcal{V}_1(\varphi)(0) = \frac{1}{42}
     \neq 0$, $(\mathcal{A}_2\varphi)(0) = \frac{1}{42}$, and $\zeta_2(0) = \frac{1}{84} \neq 0$,
     providing the exact integral-equation witness used in `Validation.lean` to refute the
     source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2012.08879».sturmLiouvilleGreen`,
  `Papers.«arxiv-2012.08879».hammersteinCubicKernel`,
  `Papers.«arxiv-2012.08879».hammersteinCubicKernel_diagonal_jump_ne_zero`,
  `Papers.«arxiv-2012.08879».hammersteinCubicKernel_nonlinear_qStar_ne_zero`.
* `Papers.«arxiv-2012.08879».sturmLiouvilleQuadKernel`,
  `Papers.«arxiv-2012.08879».sturmLiouvilleQuad_joint_hypotheses_and_main_theorem`.
* `Papers.«arxiv-2012.08879».quadraticRankOneKernel`,
  `Papers.«arxiv-2012.08879».quadraticRankOneErr`,
  `Papers.«arxiv-2012.08879».quadraticRankOneIterSol`,
  `Papers.«arxiv-2012.08879».quadraticRankOne_resolvent_and_coeffs`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 3 (Proposition 3.1, Theorem 3.4, Eq. (3.17)),
  * Section 4 (Eq. (4.1), Sturm–Liouville Hammerstein model).
-/

@[expose] public section

noncomputable section

open Function MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal NNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Non-Degenerate Sturm–Liouville Green's Kernels and Non-Zero Solution Witness -/

/-- Sturm–Liouville Green's function $G(s, t) = \min(s, t)(1 - \max(s, t))$ for
$-y'' = g$, $y(0) = y(1) = 0$. -/
def sturmLiouvilleGreen (s t : ℝ) : ℝ :=
  if t ≤ s then t * (1 - s) else s * (1 - t)

lemma sturmLiouvilleGreen_def (s t : ℝ) :
    sturmLiouvilleGreen s t = if t ≤ s then t * (1 - s) else s * (1 - t) := rfl

lemma sturmLiouvilleGreen_eq_lower {s t : ℝ} (hts : t ≤ s) :
    sturmLiouvilleGreen s t = t * (1 - s) :=
  ite_eq_left_iff.mpr fun hn ↦ absurd hts hn

lemma sturmLiouvilleGreen_eq_upper {s t : ℝ} (hst : s ≤ t) :
    sturmLiouvilleGreen s t = s * (1 - t) := by
  rw [sturmLiouvilleGreen_def]; split_ifs with h
  · have heq : s = t := le_antisymm hst h
    subst heq; ring
  · rfl

lemma continuous_sturmLiouvilleGreen :
    Continuous (fun p : ℝ × ℝ ↦ sturmLiouvilleGreen p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ sturmLiouvilleGreen p.1 p.2) =
      fun p : ℝ × ℝ ↦ min p.1 p.2 * (1 - max p.1 p.2) := by
    ext p; rcases p with ⟨s, t⟩
    rw [sturmLiouvilleGreen_def]
    split_ifs with h
    · rw [min_eq_right h, max_eq_left h]
    · push Not at h
      rw [min_eq_left h.le, max_eq_right h.le]
  rw [heq]
  exact (continuous_fst.min continuous_snd).mul
    (continuous_const.sub (continuous_fst.max continuous_snd))

lemma sturmLiouvilleGreen_nonneg {s t : ℝ} (hs : s ∈ unitIcc) (ht : t ∈ unitIcc) :
    0 ≤ sturmLiouvilleGreen s t := by
  rw [sturmLiouvilleGreen_def]; split_ifs
  · exact mul_nonneg ht.1 (sub_nonneg.mpr hs.2)
  · exact mul_nonneg hs.1 (sub_nonneg.mpr ht.2)

lemma sturmLiouvilleGreen_le_quarter {s t : ℝ} (hs : s ∈ unitIcc) (ht : t ∈ unitIcc) :
    sturmLiouvilleGreen s t ≤ 1 / 4 := by
  rw [sturmLiouvilleGreen_def]; split_ifs with h
  · calc t * (1 - s) ≤ s * (1 - s) :=
          mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hs.2)
      _ ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  · push Not at h
    calc s * (1 - t) ≤ t * (1 - t) :=
          mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr ht.2)
      _ ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]

private lemma iteratedDeriv_cubic_1 (c u : ℝ) :
    iteratedDeriv 1 (fun v : ℝ ↦ c * (v - v ^ 3)) u = c * (1 - 3 * u ^ 2) := by
  rw [iteratedDeriv_one]
  exact (((hasDerivAt_id u).sub (hasDerivAt_pow 3 u)).const_mul c
    |>.congr_deriv (by ring)).deriv

private lemma iteratedDeriv_cubic_2 (c u : ℝ) :
    iteratedDeriv 2 (fun v : ℝ ↦ c * (v - v ^ 3)) u = c * (-6 * u) := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_cubic_1 c)]
  exact (((hasDerivAt_const u (1 : ℝ)).sub
    ((hasDerivAt_pow 2 u).const_mul 3)).const_mul c |>.congr_deriv (by ring)).deriv

private lemma iteratedDeriv_cubic_3 (c u : ℝ) :
    iteratedDeriv 3 (fun v : ℝ ↦ c * (v - v ^ 3)) u = c * (-6) := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_cubic_2 c)]
  exact (((hasDerivAt_id u).const_mul (-6 : ℝ)).const_mul c |>.congr_deriv (by ring)).deriv

private lemma iteratedDeriv_cubic_4 (c u : ℝ) :
    iteratedDeriv 4 (fun v : ℝ ↦ c * (v - v ^ 3)) u = 0 := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_cubic_3 c)]
  simp

/-- Concrete non-degenerate `GreenUrysohnKernel d` (for every $d \in \mathbb{N}$) given by the
Hammerstein Urysohn kernel $\kappa(s, t, u) = G(s, t)(u - u^3)$ with Sturm–Liouville Green's
function $G(s, t)$. -/
def hammersteinCubicKernel (d : ℕ) : GreenUrysohnKernel d where
  κ s t u := sturmLiouvilleGreen s t * (u - u ^ 3)
  κ₁ s t u := t * (1 - s) * (u - u ^ 3)
  κ₂ s t u := s * (1 - t) * (u - u ^ 3)
  ℓ₁ s t u := t * (1 - s) * (1 - 3 * u ^ 2)
  ℓ₂ s t u := s * (1 - t) * (1 - 3 * u ^ 2)
  q₁ s t u := t * (1 - s) * (-6 * u)
  q₂ s t u := s * (1 - t) * (-6 * u)
  contDiff_u _ _ _ _ :=
    (contDiff_const.mul (contDiff_id.sub (contDiff_id.pow 3))).of_le le_top
  continuousOn_du i hi := by
    interval_cases i
    · simp only [iteratedDeriv_zero]
      exact ((continuous_sturmLiouvilleGreen.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
        ((continuous_snd.comp continuous_snd).sub
          ((continuous_snd.comp continuous_snd).pow 3))).continuousOn
    · simp_rw [iteratedDeriv_cubic_1]
      exact ((continuous_sturmLiouvilleGreen.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
        (continuous_const.sub (continuous_const.mul
          ((continuous_snd.comp continuous_snd).pow 2)))).continuousOn
    · simp_rw [iteratedDeriv_cubic_2]
      exact ((continuous_sturmLiouvilleGreen.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
        (continuous_const.mul (continuous_snd.comp continuous_snd))).continuousOn
    · simp_rw [iteratedDeriv_cubic_3]
      exact ((continuous_sturmLiouvilleGreen.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
        continuous_const).continuousOn
    · simp_rw [iteratedDeriv_cubic_4]
      exact continuousOn_const
  contDiff_κ₁ :=
    (((contDiff_fst.comp contDiff_snd).mul (contDiff_const.sub contDiff_fst)).mul
      ((contDiff_snd.comp contDiff_snd).sub ((contDiff_snd.comp contDiff_snd).pow 3))).of_le le_top
  contDiff_κ₂ :=
    ((contDiff_fst.mul (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).mul
      ((contDiff_snd.comp contDiff_snd).sub ((contDiff_snd.comp contDiff_snd).pow 3))).of_le le_top
  contDiff_ℓ₁ :=
    (((contDiff_fst.comp contDiff_snd).mul (contDiff_const.sub contDiff_fst)).mul
      (contDiff_const.sub (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)))).of_le
      le_top
  contDiff_ℓ₂ :=
    ((contDiff_fst.mul (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).mul
      (contDiff_const.sub (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)))).of_le
      le_top
  contDiff_q₁ :=
    (((contDiff_fst.comp contDiff_snd).mul (contDiff_const.sub contDiff_fst)).mul
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).of_le le_top
  contDiff_q₂ :=
    ((contDiff_fst.mul (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).mul
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).of_le le_top
  κ_eq_κ₁ _ _ _ _ hts _ := by rw [sturmLiouvilleGreen_eq_lower hts]
  κ_eq_κ₂ _ _ _ _ hst _ := by rw [sturmLiouvilleGreen_eq_upper hst]
  ℓ_eq_ℓ₁ _ _ _ _ hts _ := by rw [iteratedDeriv_cubic_1, sturmLiouvilleGreen_eq_lower hts]
  ℓ_eq_ℓ₂ _ _ _ _ hst _ := by rw [iteratedDeriv_cubic_1, sturmLiouvilleGreen_eq_upper hst]
  q_eq_q₁ _ _ _ _ hts _ := by rw [iteratedDeriv_cubic_2, sturmLiouvilleGreen_eq_lower hts]
  q_eq_q₂ _ _ _ _ hst _ := by rw [iteratedDeriv_cubic_2, sturmLiouvilleGreen_eq_upper hst]

/-- Non-degeneracy of the diagonal derivative jump of `hammersteinCubicKernel`:
$\partial_s \ell_1(1/2, 1/2) - \partial_s \ell_2(1/2, 1/2) = -1 \neq 0$, confirming the kernel is
not globally $C^1$ across $s = t$. -/
theorem hammersteinCubicKernel_diagonal_jump_ne_zero (d : ℕ) :
    let L := (hammersteinCubicKernel d).ellStar 0 contDiff_const
    deriv (fun s ↦ L.lower s (1 / 2)) (1 / 2) - deriv (fun s ↦ L.upper s (1 / 2)) (1 / 2) ≠ 0 := by
  intro L
  have h1 : (fun s : ℝ ↦ L.lower s (1 / 2)) = fun s : ℝ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * s := by
    ext s
    have hlow : L.lower s (1 / 2) = (hammersteinCubicKernel d).ℓ₁ s (1 / 2) 0 := rfl
    rw [hlow]; change (1 / 2 : ℝ) * (1 - s) * (1 - 3 * (0 : ℝ) ^ 2) = _; ring
  have h2 : (fun s : ℝ ↦ L.upper s (1 / 2)) = fun s : ℝ ↦ (1 / 2 : ℝ) * s := by
    ext s
    have hupp : L.upper s (1 / 2) = (hammersteinCubicKernel d).ℓ₂ s (1 / 2) 0 := rfl
    rw [hupp]; change s * (1 - (1 / 2 : ℝ)) * (1 - 3 * (0 : ℝ) ^ 2) = _; ring
  have hd1 : deriv (fun s ↦ L.lower s (1 / 2)) (1 / 2) = -(1 / 2) := by
    rw [h1]
    exact (((hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).sub
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun s ↦ L.upper s (1 / 2)) (1 / 2) = 1 / 2 := by
    rw [h2]
    exact (((hasDerivAt_id (1 / 2 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
  rw [hd1, hd2]; norm_num

/-- Non-degeneracy of the nonlinear second derivative kernel $q_*$ at $\phi \equiv 1$:
$q_*(1/2, 1/2) = -3/2 \neq 0$. -/
theorem hammersteinCubicKernel_nonlinear_qStar_ne_zero (d : ℕ) :
    ((hammersteinCubicKernel d).qStar (fun _ ↦ 1) contDiff_const).toFun (1 / 2) (1 / 2) ≠ 0 := by
  change iteratedDeriv 2 (fun v ↦ sturmLiouvilleGreen (1 / 2) (1 / 2) * (v - v ^ 3)) 1 ≠ 0
  rw [iteratedDeriv_cubic_2, sturmLiouvilleGreen_eq_lower le_rfl]
  norm_num

lemma iteratedDeriv_quad_1 (c u : ℝ) :
    iteratedDeriv 1 (fun v : ℝ ↦ c * v ^ 2) u = 2 * c * u := by
  rw [iteratedDeriv_one]
  exact (((hasDerivAt_pow 2 u).const_mul c).congr_deriv (by ring)).deriv

lemma iteratedDeriv_quad_2 (c u : ℝ) :
    iteratedDeriv 2 (fun v : ℝ ↦ c * v ^ 2) u = 2 * c := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_quad_1 c)]
  exact (((hasDerivAt_id u).const_mul (2 * c)).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_quad_3 (c u : ℝ) :
    iteratedDeriv 3 (fun v : ℝ ↦ c * v ^ 2) u = 0 := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_quad_2 c)]; simp

private lemma iteratedDeriv_quad_4 (c u : ℝ) :
    iteratedDeriv 4 (fun v : ℝ ↦ c * v ^ 2) u = 0 := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_quad_3 c)]; simp

/-- Scaling factor $c_r = \frac{1}{8(r+1)^4}$ ensuring global contraction of $\pi_n$-projected
nonlinear Sturm–Liouville Hammerstein operators on $\{u \in C([0, 1]) : \|u\|_\infty \le 2\}$
for arbitrary polynomial degree $r - 1$. -/
def sturmLiouvilleQuadScale (r : ℕ) : ℝ := 1 / (8 * ((r : ℝ) + 1) ^ 4)

lemma sturmLiouvilleQuadScale_def (r : ℕ) :
    sturmLiouvilleQuadScale r = 1 / (8 * ((r : ℝ) + 1) ^ 4) := rfl

lemma sturmLiouvilleQuadScale_pos (r : ℕ) : 0 < sturmLiouvilleQuadScale r := by
  rw [sturmLiouvilleQuadScale_def]; positivity

/-- Non-degenerate quadratic Sturm–Liouville Urysohn kernel
$\kappa(s, t, u) = c_r G(s, t) u^2 \in \mathscr{G}_4(d, 0)$ with genuine diagonal jump across
$s = t$ and non-vanishing nonlinear curvature $q_*$. -/
def sturmLiouvilleQuadKernel (d r : ℕ) : GreenUrysohnKernel d :=
  let c := sturmLiouvilleQuadScale r
  { κ s t u := c * sturmLiouvilleGreen s t * u ^ 2
    κ₁ s t u := c * (t * (1 - s)) * u ^ 2
    κ₂ s t u := c * (s * (1 - t)) * u ^ 2
    ℓ₁ s t u := 2 * (c * (t * (1 - s))) * u
    ℓ₂ s t u := 2 * (c * (s * (1 - t))) * u
    q₁ s t _ := 2 * (c * (t * (1 - s)))
    q₂ s t _ := 2 * (c * (s * (1 - t)))
    contDiff_u _ _ _ _ := (contDiff_const.mul (contDiff_id.pow 2)).of_le le_top
    continuousOn_du i hi := by
      interval_cases i
      · simp only [iteratedDeriv_zero]
        exact ((continuous_const.mul (continuous_sturmLiouvilleGreen.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).mul
          ((continuous_snd.comp continuous_snd).pow 2)).continuousOn
      · simp_rw [iteratedDeriv_quad_1]
        exact ((continuous_const.mul (continuous_const.mul (continuous_sturmLiouvilleGreen.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))).mul
          (continuous_snd.comp continuous_snd)).continuousOn
      · simp_rw [iteratedDeriv_quad_2]
        exact (continuous_const.mul (continuous_const.mul (continuous_sturmLiouvilleGreen.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))).continuousOn
      · simp_rw [iteratedDeriv_quad_3]; exact continuousOn_const
      · simp_rw [iteratedDeriv_quad_4]; exact continuousOn_const
    contDiff_κ₁ :=
      ((contDiff_const.mul ((contDiff_fst.comp contDiff_snd).mul
        (contDiff_const.sub contDiff_fst))).mul
        ((contDiff_snd.comp contDiff_snd).pow 2)).of_le le_top
    contDiff_κ₂ :=
      ((contDiff_const.mul (contDiff_fst.mul
        (contDiff_const.sub (contDiff_fst.comp contDiff_snd)))).mul
        ((contDiff_snd.comp contDiff_snd).pow 2)).of_le le_top
    contDiff_ℓ₁ :=
      ((contDiff_const.mul (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).mul
        (contDiff_const.sub contDiff_fst)))).mul
        (contDiff_snd.comp contDiff_snd)).of_le le_top
    contDiff_ℓ₂ :=
      ((contDiff_const.mul (contDiff_const.mul (contDiff_fst.mul
        (contDiff_const.sub (contDiff_fst.comp contDiff_snd))))).mul
        (contDiff_snd.comp contDiff_snd)).of_le le_top
    contDiff_q₁ :=
      (contDiff_const.mul (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).mul
        (contDiff_const.sub contDiff_fst)))).of_le le_top
    contDiff_q₂ :=
      (contDiff_const.mul (contDiff_const.mul (contDiff_fst.mul
        (contDiff_const.sub (contDiff_fst.comp contDiff_snd))))).of_le le_top
    κ_eq_κ₁ _ _ _ _ hts _ := by rw [sturmLiouvilleGreen_eq_lower hts]
    κ_eq_κ₂ _ _ _ _ hst _ := by rw [sturmLiouvilleGreen_eq_upper hst]
    ℓ_eq_ℓ₁ _ _ _ _ hts _ := by rw [iteratedDeriv_quad_1, sturmLiouvilleGreen_eq_lower hts]
    ℓ_eq_ℓ₂ _ _ _ _ hst _ := by rw [iteratedDeriv_quad_1, sturmLiouvilleGreen_eq_upper hst]
    q_eq_q₁ _ _ _ _ hts _ := by rw [iteratedDeriv_quad_2, sturmLiouvilleGreen_eq_lower hts]
    q_eq_q₂ _ _ _ _ hst _ := by rw [iteratedDeriv_quad_2, sturmLiouvilleGreen_eq_upper hst] }

private lemma integral_sturmLiouvilleGreen_mul_sq {s : ℝ} (hs : s ∈ unitIcc) :
    ∫ t in (0 : ℝ)..1, sturmLiouvilleGreen s t * t ^ 2 = (s - s ^ 4) / 12 := by
  have hcont : ContinuousOn (fun t ↦ sturmLiouvilleGreen s t * t ^ 2) unitIcc :=
    ((continuous_sturmLiouvilleGreen.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_pow 2)).continuousOn
  have hi_l : IntervalIntegrable (fun t ↦ sturmLiouvilleGreen s t * t ^ 2) volume 0 s :=
    (hcont.mono fun t ht ↦ by
      rw [uIcc_of_le hs.1] at ht; exact ⟨ht.1, ht.2.trans hs.2⟩).intervalIntegrable
  have hi_r : IntervalIntegrable (fun t ↦ sturmLiouvilleGreen s t * t ^ 2) volume s 1 :=
    (hcont.mono fun t ht ↦ by
      rw [uIcc_of_le hs.2] at ht; exact ⟨hs.1.trans ht.1, ht.2⟩).intervalIntegrable
  rw [← integral_add_adjacent_intervals hi_l hi_r]
  have hl_eq : ∫ t in (0 : ℝ)..s, sturmLiouvilleGreen s t * t ^ 2 =
      ∫ t in (0 : ℝ)..s, (1 - s) * t ^ 3 :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hs.1] at ht; rw [sturmLiouvilleGreen_eq_lower ht.2]; ring
  have hr_eq : ∫ t in s..1, sturmLiouvilleGreen s t * t ^ 2 =
      ∫ t in s..1, s * (t ^ 2 - t ^ 3) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hs.2] at ht; rw [sturmLiouvilleGreen_eq_upper ht.1]; ring
  have hl_val : ∫ t in (0 : ℝ)..s, (1 - s) * t ^ 3 = (1 - s) * s ^ 4 / 4 := by
    have hftc := integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (1 - s) * t ^ 4 / 4) (f' := fun t : ℝ ↦ (1 - s) * t ^ 3) (a := 0) (b := s)
      (fun t _ ↦ (((hasDerivAt_pow 4 t).const_mul (1 - s)).div_const 4).congr_deriv (by ring))
      ((continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 s)
    rw [hftc]; ring
  have hr_val : ∫ t in s..1, s * (t ^ 2 - t ^ 3) =
      s * ((1 / 3 - 1 / 4) - (s ^ 3 / 3 - s ^ 4 / 4)) := by
    have hftc := integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ s * (t ^ 3 / 3 - t ^ 4 / 4))
      (f' := fun t : ℝ ↦ s * (t ^ 2 - t ^ 3)) (a := s) (b := 1)
      (fun t _ ↦ ((((hasDerivAt_pow 3 t).div_const 3).sub
        ((hasDerivAt_pow 4 t).div_const 4)).const_mul s).congr_deriv (by ring))
      ((continuous_const.mul
        ((continuous_pow 2).sub (continuous_pow 3))).intervalIntegrable s 1)
    rw [hftc]; ring
  rw [hl_eq, hr_eq, hl_val, hr_val]; ring

/-- Joint satisfaction of all hypotheses and conclusions of Theorem 3.4 (`thm:1`) and
Theorem 3.5 (`eq:3.9`) on the non-degenerate Sturm–Liouville Green's kernel
`sturmLiouvilleQuadKernel d r` ($d \ge 2r + 2$) with **non-zero** exact solution $\varphi(t) = t$,
non-zero diagonal derivative jump across $s = t$, and genuine iterated Galerkin solutions
$x_n^S \to \varphi$ constructed via Banach's contraction mapping theorem. -/
theorem sturmLiouvilleQuad_joint_hypotheses_and_main_theorem {d r : ℕ} (hr : 1 ≤ r)
    (hd : 2 * r + 2 ≤ d) :
    let c := sturmLiouvilleQuadScale r
    let K := sturmLiouvilleQuadKernel d r
    let f : ℝ → ℝ := fun s ↦ s - c * ((s - s ^ 4) / 12)
    let phi : ℝ → ℝ := fun t ↦ t
    let L := K.ellStar phi contDiff_id
    phi 1 ≠ 0 ∧
    deriv (fun s ↦ L.lower s (1 / 2)) (1 / 2) - deriv (fun s ↦ L.upper s (1 / 2)) (1 / 2) ≠ 0 ∧
    (K.qStar phi contDiff_id).toFun (1 / 2) (1 / 2) ≠ 0 ∧
    ContDiffOn ℝ d f unitIcc ∧
    NotEigenvalueOne (fun s t ↦ K.ell s t (phi t)) ∧
    IsUrysohnSolution K.κ f phi ∧
    ∃ xS : ℕ → ℝ → ℝ,
      (∀ n, Measurable (xS n)) ∧
      (∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B) ∧
      (∀ n ≥ 1, IsIteratedGalerkinSolution K.κ r n f (xS n)) ∧
      Tendsto (fun n ↦ supNormIcc (fun t ↦ xS n t - phi t)) atTop (nhds 0) ∧
      ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ n ≥ N₀, ∀ i ≤ n,
        |richardsonExtrap r xS n (gridPt n i) - phi (gridPt n i)| ≤
          C * (gridStep n) ^ (2 * r + 2) := by
  intro c K f phi L
  have hc_pos : 0 < c := sturmLiouvilleQuadScale_pos r
  have hc_le : c ≤ 1 / 128 := by
    dsimp only [c, sturmLiouvilleQuadScale]
    have hr1 : (2 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hr
    have hp4 : (16 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ ((r : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hr1 4
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcr4_le : c * (r : ℝ) ^ 4 ≤ 1 / 8 := by
    dsimp only [c, sturmLiouvilleQuadScale]
    have hr_lt : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
    have hp : (r : ℝ) ^ 4 ≤ ((r : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_lt 4
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hphi_ne : phi 1 ≠ 0 := by norm_num [phi]
  have hjump_ne :
      deriv (fun s ↦ L.lower s (1 / 2)) (1 / 2) -
        deriv (fun s ↦ L.upper s (1 / 2)) (1 / 2) ≠ 0 := by
    have h1 : (fun s : ℝ ↦ L.lower s (1 / 2)) = fun s : ℝ ↦ (c / 2) - (c / 2) * s := by
      ext s; change 2 * (c * ((1 / 2 : ℝ) * (1 - s))) * (1 / 2 : ℝ) = _; ring
    have h2 : (fun s : ℝ ↦ L.upper s (1 / 2)) = fun s : ℝ ↦ (c / 2) * s := by
      ext s; change 2 * (c * (s * (1 - (1 / 2 : ℝ)))) * (1 / 2 : ℝ) = _; ring
    have hd1 : deriv (fun s ↦ L.lower s (1 / 2)) (1 / 2) = -(c / 2) := by
      rw [h1]
      exact (((hasDerivAt_const (1 / 2 : ℝ) (c / 2)).sub
        ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (c / 2))).congr_deriv (by ring)).deriv
    have hd2 : deriv (fun s ↦ L.upper s (1 / 2)) (1 / 2) = c / 2 := by
      rw [h2]
      exact ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (c / 2) |>.congr_deriv (by ring)).deriv
    rw [hd1, hd2]; linarith
  have hq_ne : (K.qStar phi contDiff_id).toFun (1 / 2) (1 / 2) ≠ 0 := by
    have h1 : (K.qStar phi contDiff_id).toFun (1 / 2) (1 / 2) =
        iteratedDeriv 2 (fun v ↦ c * sturmLiouvilleGreen (1 / 2) (1 / 2) * v ^ 2) (1 / 2) := rfl
    rw [h1, iteratedDeriv_quad_2, sturmLiouvilleGreen_eq_lower le_rfl]
    linarith
  have hf_cd : ContDiffOn ℝ d f unitIcc :=
    ((contDiff_id.sub (contDiff_const.mul
      ((contDiff_id.sub (contDiff_id.pow 4)).div_const 12))).of_le le_top).contDiffOn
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
          have ht0 : 0 ≤ t := ht'.1
          have ht1 : t ≤ 1 := ht'.2
          have hell : K.ell s t (phi t) = 2 * (c * sturmLiouvilleGreen s t) * t := by
            change iteratedDeriv 1 (fun u ↦ c * sturmLiouvilleGreen s t * u ^ 2) t = _
            exact iteratedDeriv_quad_1 (c * sturmLiouvilleGreen s t) t
          rw [Real.norm_eq_abs, abs_mul, hell]
          have hg_nn := sturmLiouvilleGreen_nonneg hs ht'
          have hg_le := sturmLiouvilleGreen_le_quarter hs ht'
          have hcg_le : c * sturmLiouvilleGreen s t ≤ (1 / 128) * (1 / 4) :=
            mul_le_mul hc_le hg_le hg_nn (by norm_num)
          have hk_nn : 0 ≤ 2 * (c * sturmLiouvilleGreen s t) * t :=
            mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hc_pos.le hg_nn)) ht0
          rw [abs_of_nonneg hk_nn]
          have hk_le : 2 * (c * sturmLiouvilleGreen s t) * t ≤ 1 / 2 := by nlinarith
          exact mul_le_mul hk_le (hv_bdd t ht') (abs_nonneg _) (by norm_num)
      simpa [Real.norm_eq_abs] using hbd
    have hMv_le : Mv ≤ (1 / 2 : ℝ) * Mv := supNormIcc_le (by positivity) hv_half
    have hMv_zero : Mv = 0 := by linarith
    intro s hs
    exact abs_nonpos_iff.mp ((hv_bdd s hs).trans_eq hMv_zero)
  have hsol_phi : IsUrysohnSolution K.κ f phi := fun s hs ↦ by
    dsimp only [f, phi]; rw [urysohnOp_apply]
    have hpull : ∫ t in (0 : ℝ)..1, K.κ s t t =
        c * ∫ t in (0 : ℝ)..1, sturmLiouvilleGreen s t * t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦
        mul_assoc c (sturmLiouvilleGreen s t) (t ^ 2)
    rw [hpull, integral_sturmLiouvilleGreen_mul_sq hs]
  -- Contraction mapping construction of `xS n` on `{u ∈ C(unitIcc, ℝ) | ‖u‖ ≤ 2}` for `n ≥ 1`:
  let extC : C(unitIcc, ℝ) → ℝ → ℝ := fun u t ↦ u (Set.projIcc 0 1 zero_le_one t)
  have hextC_meas : ∀ u : C(unitIcc, ℝ), Measurable (extC u) := fun u ↦
    (u.continuous.comp continuous_projIcc).measurable
  have hextC_bdd : ∀ (u : C(unitIcc, ℝ)) (t : ℝ), |extC u t| ≤ ‖u‖ := fun u t ↦ by
    simpa [extC, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u
      (Set.projIcc 0 1 zero_le_one t)
  have hextC_eq : ∀ (u : C(unitIcc, ℝ)) {t : ℝ} (ht : t ∈ unitIcc), extC u t = u ⟨t, ht⟩ :=
    fun u {_} ht ↦ congrArg u (Set.projIcc_of_mem zero_le_one ht)
  let ballS : Set C(unitIcc, ℝ) := {u | ‖u‖ ≤ 2}
  have hball_complete : IsComplete ballS :=
    (isClosed_le continuous_norm continuous_const).isComplete
  let fC : C(unitIcc, ℝ) := ⟨fun y ↦ f y.1, hf_cd.continuousOn.comp_continuous
    continuous_subtype_val fun y ↦ y.2⟩
  let phiC : C(unitIcc, ℝ) := ⟨fun y ↦ y.1, continuous_subtype_val⟩
  have hphiC_mem : phiC ∈ ballS := by
    change ‖phiC‖ ≤ 2
    rw [ContinuousMap.norm_le _ (by norm_num)]
    intro y; change |y.1| ≤ 2; rw [abs_of_nonneg y.2.1]; linarith [y.2.2]
  have hf_bdd : ∀ s ∈ unitIcc, |f s| ≤ 1 + 1 / 96 := fun s hs ↦ by
    dsimp only [f]
    have h1 : |s - s ^ 4| ≤ 1 := by
      have hp4_le : s ^ 4 ≤ s := by
        calc s ^ 4 = s * s ^ 3 := by ring
          _ ≤ s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1 hs.2) hs.1
          _ = s := mul_one s
      rw [abs_of_nonneg (sub_nonneg.mpr hp4_le)]
      linarith [hs.2, pow_nonneg hs.1 4]
    calc |s - c * ((s - s ^ 4) / 12)|
        ≤ |s| + |c * ((s - s ^ 4) / 12)| := abs_sub _ _
      _ = s + c * (|s - s ^ 4| / 12) := by
          rw [abs_of_nonneg hs.1, abs_mul, abs_of_pos hc_pos, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      _ ≤ 1 + (1 / 128) * (1 / 12) := by nlinarith [hs.2]
      _ ≤ 1 + 1 / 96 := by norm_num
  let Tn : ℕ → C(unitIcc, ℝ) → C(unitIcc, ℝ) := fun n u ↦
    let pu := piecewiseLegendreProj r n (extC u)
    let hpu_meas := measurable_piecewiseLegendreProj r n (extC u)
    let hpu_bdd : ∀ t ∈ unitIcc, |pu t| ≤ (r : ℝ) ^ 2 * ‖u‖ := fun t ht ↦
      abs_piecewiseLegendreProj_le r n (fun v _ ↦ hextC_bdd u v) ht
    fC + ⟨fun y ↦ urysohnOp K.κ pu y.1,
      (K.continuousOn_urysohnOp hpu_meas hpu_bdd).comp_continuous
        continuous_subtype_val fun y ↦ y.2⟩
  have hTn_maps : ∀ n ≥ 1, MapsTo (Tn n) ballS ballS := fun n _ u hu ↦ by
    change ‖Tn n u‖ ≤ 2
    rw [ContinuousMap.norm_le _ (by norm_num)]
    intro y
    change |f y.1 + urysohnOp K.κ (piecewiseLegendreProj r n (extC u)) y.1| ≤ 2
    have hu_le2 : ‖u‖ ≤ 2 := hu
    have hpu_bdd : ∀ t ∈ unitIcc, |piecewiseLegendreProj r n (extC u) t| ≤ 2 * (r : ℝ) ^ 2 :=
      fun t ht ↦ (abs_piecewiseLegendreProj_le r n (fun v _ ↦ (hextC_bdd u v).trans hu_le2)
        ht).trans_eq (by ring)
    have hK_le : |urysohnOp K.κ (piecewiseLegendreProj r n (extC u)) y.1| ≤ 1 / 8 := by
      rw [urysohnOp_apply]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ K.κ y.1 t (piecewiseLegendreProj r n (extC u) t))
        (a := 0) (b := 1) (C := 1 / 8) fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht
          have ht' := Ioc_subset_Icc_self ht
          change ‖c * sturmLiouvilleGreen y.1 t * (piecewiseLegendreProj r n (extC u) t) ^ 2‖ ≤ _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc_pos,
            abs_of_nonneg (sturmLiouvilleGreen_nonneg y.2 ht'), abs_pow]
          have hsq : |piecewiseLegendreProj r n (extC u) t| ^ 2 ≤ 4 * (r : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hpu_bdd t ht') 2
            linarith [show (2 * (r : ℝ) ^ 2) ^ 2 = 4 * (r : ℝ) ^ 4 by ring]
          have hg := sturmLiouvilleGreen_le_quarter y.2 ht'
          calc c * sturmLiouvilleGreen y.1 t * |piecewiseLegendreProj r n (extC u) t| ^ 2
              ≤ c * (1 / 4) * (4 * (r : ℝ) ^ 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hg hc_pos.le) hsq (sq_nonneg _)
                  (by positivity)
            _ = c * (r : ℝ) ^ 4 := by ring
            _ ≤ 1 / 8 := hcr4_le
      simpa [Real.norm_eq_abs] using hbd
    calc |f y.1 + urysohnOp K.κ (piecewiseLegendreProj r n (extC u)) y.1|
        ≤ |f y.1| + |urysohnOp K.κ (piecewiseLegendreProj r n (extC u)) y.1| := abs_add_le _ _
      _ ≤ (1 + 1 / 96) + 1 / 8 := add_le_add (hf_bdd y.1 y.2) hK_le
      _ ≤ 2 := by norm_num
  have hTn_lip : ∀ (n : ℕ) (hn : 1 ≤ n) (u v : ballS),
      dist ((hTn_maps n hn).restrict (Tn n) ballS ballS u)
        ((hTn_maps n hn).restrict (Tn n) ballS ballS v) ≤ (1 / 8 : ℝ) * dist u v := by
    intro n _ u v
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖Tn n u.1 - Tn n v.1‖ ≤ (1 / 8 : ℝ) * ‖u.1 - v.1‖
    rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))]
    intro y
    change |(f y.1 + urysohnOp K.κ (piecewiseLegendreProj r n (extC u.1)) y.1) -
        (f y.1 + urysohnOp K.κ (piecewiseLegendreProj r n (extC v.1)) y.1)| ≤ _
    rw [show (f y.1 + urysohnOp K.κ (piecewiseLegendreProj r n (extC u.1)) y.1) -
        (f y.1 + urysohnOp K.κ (piecewiseLegendreProj r n (extC v.1)) y.1) =
      urysohnOp K.κ (piecewiseLegendreProj r n (extC u.1)) y.1 -
        urysohnOp K.κ (piecewiseLegendreProj r n (extC v.1)) y.1 by ring,
      urysohnOp_apply, urysohnOp_apply]
    set pu := piecewiseLegendreProj r n (extC u.1)
    set pv := piecewiseLegendreProj r n (extC v.1)
    have hpu_bdd : ∀ t ∈ unitIcc, |pu t| ≤ 2 * (r : ℝ) ^ 2 := fun t ht ↦
      (abs_piecewiseLegendreProj_le r n (fun w _ ↦ (hextC_bdd u.1 w).trans u.2) ht).trans_eq
        (by ring)
    have hpv_bdd : ∀ t ∈ unitIcc, |pv t| ≤ 2 * (r : ℝ) ^ 2 := fun t ht ↦
      (abs_piecewiseLegendreProj_le r n (fun w _ ↦ (hextC_bdd v.1 w).trans v.2) ht).trans_eq
        (by ring)
    have hpdiff_bdd : ∀ t ∈ unitIcc, |pu t - pv t| ≤ (r : ℝ) ^ 2 * ‖u.1 - v.1‖ := fun t ht ↦ by
      have hu_int : IntervalIntegrable (extC u.1) volume 0 1 :=
        (u.1.continuous.comp continuous_projIcc).intervalIntegrable 0 1
      have hv_int : IntervalIntegrable (extC v.1) volume 0 1 :=
        (v.1.continuous.comp continuous_projIcc).intervalIntegrable 0 1
      dsimp only [pu, pv]
      rw [← piecewiseLegendreProj_sub r n hu_int hv_int t]
      exact abs_piecewiseLegendreProj_le r n (fun w _ ↦ hextC_bdd (u.1 - v.1) w) ht
    have hi_u : IntervalIntegrable (fun t ↦ K.κ y.1 t (pu t)) volume 0 1 :=
      intervalIntegrable_of_aestronglyMeasurable_bounded
        (M := c * (1 / 4) * (2 * (r : ℝ) ^ 2) ^ 2)
        (((continuous_const.mul (continuous_sturmLiouvilleGreen.comp
          (continuous_const.prodMk continuous_id))).measurable.mul
          ((measurable_piecewiseLegendreProj r n _).pow_const 2)).aestronglyMeasurable)
        fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht
          change |c * sturmLiouvilleGreen y.1 t * (pu t) ^ 2| ≤ _
          rw [abs_mul, abs_mul, abs_of_pos hc_pos,
            abs_of_nonneg (sturmLiouvilleGreen_nonneg y.2 ht), abs_pow]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (sturmLiouvilleGreen_le_quarter y.2 ht)
            hc_pos.le) (pow_le_pow_left₀ (abs_nonneg _) (hpu_bdd t ht) 2) (sq_nonneg _)
            (by positivity)
    have hi_v : IntervalIntegrable (fun t ↦ K.κ y.1 t (pv t)) volume 0 1 :=
      intervalIntegrable_of_aestronglyMeasurable_bounded
        (M := c * (1 / 4) * (2 * (r : ℝ) ^ 2) ^ 2)
        (((continuous_const.mul (continuous_sturmLiouvilleGreen.comp
          (continuous_const.prodMk continuous_id))).measurable.mul
          ((measurable_piecewiseLegendreProj r n _).pow_const 2)).aestronglyMeasurable)
        fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht
          change |c * sturmLiouvilleGreen y.1 t * (pv t) ^ 2| ≤ _
          rw [abs_mul, abs_mul, abs_of_pos hc_pos,
            abs_of_nonneg (sturmLiouvilleGreen_nonneg y.2 ht), abs_pow]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (sturmLiouvilleGreen_le_quarter y.2 ht)
            hc_pos.le) (pow_le_pow_left₀ (abs_nonneg _) (hpv_bdd t ht) 2) (sq_nonneg _)
            (by positivity)
    rw [← intervalIntegral.integral_sub hi_u hi_v]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ K.κ y.1 t (pu t) - K.κ y.1 t (pv t))
      (a := 0) (b := 1) (C := (1 / 8 : ℝ) * ‖u.1 - v.1‖) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have ht' := Ioc_subset_Icc_self ht
        change ‖c * sturmLiouvilleGreen y.1 t * (pu t) ^ 2 -
          c * sturmLiouvilleGreen y.1 t * (pv t) ^ 2‖ ≤ _
        rw [Real.norm_eq_abs,
          show c * sturmLiouvilleGreen y.1 t * (pu t) ^ 2 -
              c * sturmLiouvilleGreen y.1 t * (pv t) ^ 2 =
            c * sturmLiouvilleGreen y.1 t * (pu t + pv t) * (pu t - pv t) by ring,
          abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
          abs_of_nonneg (sturmLiouvilleGreen_nonneg y.2 ht')]
        have hsum_le : |pu t + pv t| ≤ 4 * (r : ℝ) ^ 2 :=
          (abs_add_le _ _).trans (by linarith [hpu_bdd t ht', hpv_bdd t ht'])
        have hg_le := sturmLiouvilleGreen_le_quarter y.2 ht'
        have hprod1 : c * sturmLiouvilleGreen y.1 t * |pu t + pv t| ≤ c * (r : ℝ) ^ 2 := by
          calc c * sturmLiouvilleGreen y.1 t * |pu t + pv t|
              ≤ c * (1 / 4) * (4 * (r : ℝ) ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hg_le hc_pos.le) hsum_le (abs_nonneg _)
                  (by positivity)
            _ = c * (r : ℝ) ^ 2 := by ring
        calc c * sturmLiouvilleGreen y.1 t * |pu t + pv t| * |pu t - pv t|
            ≤ (c * (r : ℝ) ^ 2) * ((r : ℝ) ^ 2 * ‖u.1 - v.1‖) :=
              mul_le_mul hprod1 (hpdiff_bdd t ht') (abs_nonneg _) (by positivity)
          _ = (c * (r : ℝ) ^ 4) * ‖u.1 - v.1‖ := by ring
          _ ≤ (1 / 8 : ℝ) * ‖u.1 - v.1‖ :=
              mul_le_mul_of_nonneg_right hcr4_le (norm_nonneg _)
    simpa [Real.norm_eq_abs] using hbd
  have hTn_contr : ∀ (n : ℕ) (hn : 1 ≤ n),
      ContractingWith (1 / 8 : ℝ≥0) ((hTn_maps n hn).restrict (Tn n) ballS ballS) :=
    fun n hn ↦ ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa using hTn_lip n hn u v⟩
  have hex_fp : ∀ (n : ℕ) (hn : 1 ≤ n), ∃ u ∈ ballS, IsFixedPt (Tn n) u ∧
      ‖phiC - u‖ ≤ (8 / 7 : ℝ) * ‖phiC - Tn n phiC‖ := by
    intro n hn
    have hcontr := hTn_contr n hn
    obtain ⟨u, hu_mem, hu_fp, _, _⟩ := hcontr.exists_fixedPoint' hball_complete (hTn_maps n hn)
      hphiC_mem (edist_ne_top _ _)
    have hsub_fp : IsFixedPt ((hTn_maps n hn).restrict (Tn n) ballS ballS) ⟨u, hu_mem⟩ :=
      Subtype.ext hu_fp
    have hdist := hcontr.dist_le_of_fixedPoint ⟨phiC, hphiC_mem⟩ hsub_fp
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
    change ‖phiC - u‖ ≤ ‖phiC - Tn n phiC‖ / (1 - ((1 / 8 : ℝ≥0) : ℝ)) at hdist
    push_cast at hdist; norm_num at hdist
    exact ⟨u, hu_mem, hu_fp, by linarith⟩
  let u_fp : ∀ n : ℕ, 1 ≤ n → C(unitIcc, ℝ) := fun n hn ↦ Classical.choose (hex_fp n hn)
  let xS : ℕ → ℝ → ℝ := fun n ↦
    if hn : 1 ≤ n then extC (u_fp n hn) else phi
  have hxS_meas : ∀ n, Measurable (xS n) := fun n ↦ by
    dsimp only [xS]; split_ifs with hn
    · exact hextC_meas (u_fp n hn)
    · exact measurable_id
  have hxS_bdd : ∀ n, ∃ B, ∀ t ∈ unitIcc, |xS n t| ≤ B := fun n ↦ by
    refine ⟨2, fun t ht ↦ ?_⟩
    dsimp only [xS]; split_ifs with hn
    · have hspec := Classical.choose_spec (hex_fp n hn)
      exact (hextC_bdd (u_fp n hn) t).trans hspec.1
    · dsimp only [phi]; rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have hxS_sol : ∀ n ≥ 1, IsIteratedGalerkinSolution K.κ r n f (xS n) := fun n hn s hs ↦ by
    have hspec := Classical.choose_spec (hex_fp n hn)
    have hfp : Tn n (u_fp n hn) = u_fp n hn := hspec.2.1
    have hxS_eq : ∀ t ∈ unitIcc, xS n t = extC (u_fp n hn) t := fun t _ ↦ by simp [xS, hn]
    have hproj_eq : piecewiseLegendreProj r n (xS n) =
        piecewiseLegendreProj r n (extC (u_fp n hn)) :=
      funext fun t ↦ piecewiseLegendreProj_congr r n hxS_eq t
    rw [hxS_eq s hs, hextC_eq (u_fp n hn) hs, hproj_eq]
    have hpt := congrArg (fun g : C(unitIcc, ℝ) ↦ g ⟨s, hs⟩) hfp
    change f s + urysohnOp K.κ (piecewiseLegendreProj r n (extC (u_fp n hn))) s =
      (u_fp n hn) ⟨s, hs⟩ at hpt
    linarith
  have hxS_conv : Tendsto (fun n ↦ supNormIcc (fun t ↦ xS n t - phi t)) atTop (nhds 0) := by
    let C_conv : ℝ := (8 / 7 : ℝ) * (c * (1 / 4) * (1 + (r : ℝ) ^ 2) ^ 2)
    have hC_conv_nn : 0 ≤ C_conv := by positivity
    have hbound : ∀ n ≥ 1, supNormIcc (fun t ↦ xS n t - phi t) ≤ C_conv * gridStep n := by
      intro n hn
      have hn_pos : 0 < n := hn
      have hgs_nn : 0 ≤ gridStep n := gridStep_nonneg n
      have hspec := Classical.choose_spec (hex_fp n hn)
      have hres_le : ‖phiC - Tn n phiC‖ ≤
          (c * (1 / 4) * (1 + (r : ℝ) ^ 2) ^ 2) * gridStep n := by
        rw [ContinuousMap.norm_le _ (mul_nonneg (by positivity) hgs_nn)]
        intro y
        have hsol_y := hsol_phi y.1 y.2
        have hpt_eq : (phiC - Tn n phiC) y =
            urysohnOp K.κ phi y.1 -
              urysohnOp K.κ (piecewiseLegendreProj r n (extC phiC)) y.1 := by
          change y.1 - (f y.1 + urysohnOp K.κ (piecewiseLegendreProj r n (extC phiC)) y.1) = _
          linarith
        rw [hpt_eq, Real.norm_eq_abs]
        have hproj_phi : piecewiseLegendreProj r n (extC phiC) = piecewiseLegendreProj r n phi :=
          funext fun t ↦ piecewiseLegendreProj_congr r n
            (fun u hu ↦ hextC_eq phiC hu) t
        rw [hproj_phi, urysohnOp_apply, urysohnOp_apply]
        have hi1 : IntervalIntegrable (fun t ↦ K.κ y.1 t (phi t)) volume 0 1 :=
          ((continuous_const.mul (continuous_sturmLiouvilleGreen.comp
            (continuous_const.prodMk continuous_id))).mul
            (continuous_pow 2)).intervalIntegrable 0 1
        have hp_bdd : ∀ t ∈ unitIcc, |piecewiseLegendreProj r n phi t| ≤ (r : ℝ) ^ 2 := fun t ht ↦
          (abs_piecewiseLegendreProj_le r n
            (fun u hu ↦ by dsimp only [phi]; rw [abs_of_nonneg hu.1]; exact hu.2) ht).trans_eq
            (mul_one _)
        have hi2 : IntervalIntegrable
            (fun t ↦ K.κ y.1 t (piecewiseLegendreProj r n phi t)) volume 0 1 :=
          intervalIntegrable_of_aestronglyMeasurable_bounded
            (M := c * (1 / 4) * ((r : ℝ) ^ 2) ^ 2)
            (((continuous_const.mul (continuous_sturmLiouvilleGreen.comp
              (continuous_const.prodMk continuous_id))).measurable.mul
              ((measurable_piecewiseLegendreProj r n phi).pow_const 2)).aestronglyMeasurable)
            fun t ht ↦ by
              rw [uIcc_of_le zero_le_one] at ht
              change |c * sturmLiouvilleGreen y.1 t * (piecewiseLegendreProj r n phi t) ^ 2| ≤ _
              rw [abs_mul, abs_mul, abs_of_pos hc_pos,
                abs_of_nonneg (sturmLiouvilleGreen_nonneg y.2 ht), abs_pow]
              exact mul_le_mul (mul_le_mul_of_nonneg_left
                (sturmLiouvilleGreen_le_quarter y.2 ht) hc_pos.le)
                (pow_le_pow_left₀ (abs_nonneg _) (hp_bdd t ht) 2) (sq_nonneg _) (by positivity)
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hp_err : ∀ t ∈ unitIcc,
            |phi t - piecewiseLegendreProj r n phi t| ≤
              (1 + (r : ℝ) ^ 2) * gridStep n := fun t ht ↦
          (abs_sub_piecewiseLegendreProj_le_of_deriv_bound (w := phi) (M := 1)
            hr hn_pos zero_le_one continuousOn_id (fun _ _ ↦ differentiableAt_id)
            (fun x _ ↦ by change |deriv (fun t ↦ t) x| ≤ 1; rw [deriv_id'']; norm_num)
            ht).trans_eq (by ring)
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ K.κ y.1 t (phi t) - K.κ y.1 t (piecewiseLegendreProj r n phi t))
          (a := 0) (b := 1) (C := (c * (1 / 4) * (1 + (r : ℝ) ^ 2) ^ 2) * gridStep n)
          fun t ht ↦ by
            rw [uIoc_of_le zero_le_one] at ht
            have ht' := Ioc_subset_Icc_self ht
            change ‖c * sturmLiouvilleGreen y.1 t * (phi t) ^ 2 -
              c * sturmLiouvilleGreen y.1 t * (piecewiseLegendreProj r n phi t) ^ 2‖ ≤ _
            rw [Real.norm_eq_abs,
              show c * sturmLiouvilleGreen y.1 t * (phi t) ^ 2 -
                  c * sturmLiouvilleGreen y.1 t * (piecewiseLegendreProj r n phi t) ^ 2 =
                c * sturmLiouvilleGreen y.1 t *
                  (phi t + piecewiseLegendreProj r n phi t) *
                  (phi t - piecewiseLegendreProj r n phi t) by ring,
              abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
              abs_of_nonneg (sturmLiouvilleGreen_nonneg y.2 ht')]
            have hsum : |phi t + piecewiseLegendreProj r n phi t| ≤ 1 + (r : ℝ) ^ 2 :=
              (abs_add_le _ _).trans (add_le_add (by
                dsimp only [phi]; rw [abs_of_nonneg ht'.1]; exact ht'.2) (hp_bdd t ht'))
            have hg := sturmLiouvilleGreen_le_quarter y.2 ht'
            have hp1 : c * sturmLiouvilleGreen y.1 t *
                |phi t + piecewiseLegendreProj r n phi t| ≤
                c * (1 / 4) * (1 + (r : ℝ) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg hc_pos.le) hsum (abs_nonneg _)
                (by positivity)
            calc c * sturmLiouvilleGreen y.1 t *
                  |phi t + piecewiseLegendreProj r n phi t| *
                  |phi t - piecewiseLegendreProj r n phi t|
                ≤ (c * (1 / 4) * (1 + (r : ℝ) ^ 2)) * ((1 + (r : ℝ) ^ 2) * gridStep n) :=
                  mul_le_mul hp1 (hp_err t ht') (abs_nonneg _) (by positivity)
              _ = (c * (1 / 4) * (1 + (r : ℝ) ^ 2) ^ 2) * gridStep n := by ring
        simpa [Real.norm_eq_abs] using hbd
      refine supNormIcc_le (mul_nonneg hC_conv_nn hgs_nn) fun t ht ↦ ?_
      have h1 : xS n t - phi t = -(phiC - u_fp n hn) ⟨t, ht⟩ := by
        simp only [xS, hn, ↓reduceDIte]
        rw [hextC_eq (u_fp n hn) ht]
        change u_fp n hn ⟨t, ht⟩ - t = -(t - u_fp n hn ⟨t, ht⟩); ring
      rw [h1, abs_neg]
      calc |(phiC - u_fp n hn) ⟨t, ht⟩|
          ≤ ‖phiC - u_fp n hn‖ := by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (phiC - u_fp n hn) ⟨t, ht⟩
        _ ≤ (8 / 7 : ℝ) * ‖phiC - Tn n phiC‖ := hspec.2.2
        _ ≤ (8 / 7 : ℝ) * ((c * (1 / 4) * (1 + (r : ℝ) ^ 2) ^ 2) * gridStep n) :=
            mul_le_mul_of_nonneg_left hres_le (by norm_num)
        _ = C_conv * gridStep n := by dsimp only [C_conv]; ring
    have hgs_tend : Tendsto (fun n ↦ C_conv * gridStep n) atTop (nhds 0) := by
      simpa [gridStep_def] using (tendsto_one_div_atTop_nhds_zero_nat.const_mul C_conv)
    exact squeeze_zero' (Eventually.of_forall fun n ↦ supNormIcc_nonneg _)
      (eventually_ge_atTop 1 |>.mono hbound) hgs_tend
  refine ⟨hphi_ne, hjump_ne, hq_ne, hf_cd, hne, hsol_phi, xS, hxS_meas, hxS_bdd, hxS_sol,
    hxS_conv, ?_⟩
  exact thm_3_5_richardson_extrapolation (phi := phi) hr hd K hf_cd measurable_id
    ⟨1, fun t ht ↦ by dsimp only [phi]; rw [abs_of_nonneg ht.1]; exact ht.2⟩
    hne hsol_phi hxS_meas hxS_bdd ⟨1, Nat.one_pos, hxS_sol⟩ hxS_conv

/-! ### 2. Closed-Form Nonlinear Urysohn Model (`quadraticRankOneKernel`) -/

/-- Uniqueness of leading $O(h^2)$ asymptotic coefficients: if $|a h^2 - b h^2| \le C h^4$ for all
$n \ge N_0$ ($h = 1/n$), then $a = b$. -/
lemma eq_of_abs_sub_mul_gridStep_sq_le {a b C : ℝ} {N₀ : ℕ}
    (h : ∀ n ≥ N₀, |a * (gridStep n) ^ 2 - b * (gridStep n) ^ 2| ≤ C * (gridStep n) ^ 4) :
    a = b := by
  by_contra hab
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max C 0 / |a - b|)
  let n : ℕ := max (max N₀ 1) N₁
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_N₁ : N₁ ≤ n := le_max_right _ _
  have hn_gt : max C 0 / |a - b| < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr hn_N₁)
  have hstep_pos : 0 < gridStep n := gridStep_pos hn_pos
  have hb := h n hn_N₀
  rw [← sub_mul, abs_mul, abs_of_pos (pow_pos hstep_pos 2)] at hb
  have hdiv : |a - b| ≤ C * (gridStep n) ^ 2 := by
    have hpow : (gridStep n) ^ 4 = (gridStep n) ^ 2 * (gridStep n) ^ 2 := by ring
    rw [hpow] at hb
    nlinarith [pow_pos hstep_pos 2]
  have hle_n : |a - b| ≤ max C 0 / (n : ℝ) := by
    have h1 : (gridStep n) ^ 2 ≤ gridStep n := by
      simpa using pow_le_pow_of_le_one hstep_pos.le (gridStep_le_one hn_pos) (by omega : 1 ≤ 2)
    calc |a - b| ≤ C * (gridStep n) ^ 2 := hdiv
      _ ≤ max C 0 * (gridStep n) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ max C 0 * gridStep n := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = max C 0 / (n : ℝ) := by rw [gridStep_def]; ring
  have hmul1 : |a - b| * (n : ℝ) ≤ max C 0 := (le_div_iff₀ hnr_pos).mp hle_n
  have hmul2 : max C 0 < (n : ℝ) * |a - b| := (div_lt_iff₀ hpos).mp hn_gt
  linarith

/-- Closed-form nonlinear Urysohn kernel $\kappa(s, t, u) = \frac{1}{8} u^2 \in
\mathscr{G}_4(d, 0)$. -/
def quadraticRankOneKernel (d : ℕ) : GreenUrysohnKernel d where
  κ _ _ u := (1 / 8 : ℝ) * u ^ 2
  κ₁ _ _ u := (1 / 8 : ℝ) * u ^ 2
  κ₂ _ _ u := (1 / 8 : ℝ) * u ^ 2
  ℓ₁ _ _ u := (1 / 4 : ℝ) * u
  ℓ₂ _ _ u := (1 / 4 : ℝ) * u
  q₁ _ _ _ := 1 / 4
  q₂ _ _ _ := 1 / 4
  contDiff_u _ _ _ _ := (contDiff_const.mul (contDiff_id.pow 2)).of_le le_top
  continuousOn_du i hi := by
    interval_cases i
    · simp only [iteratedDeriv_zero]
      exact (continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2)).continuousOn
    · simp_rw [iteratedDeriv_quad_1]
      exact (continuous_const.mul (continuous_snd.comp continuous_snd)).continuousOn
    · simp_rw [iteratedDeriv_quad_2]; exact continuousOn_const
    · simp_rw [iteratedDeriv_quad_3]; exact continuousOn_const
    · simp_rw [iteratedDeriv_quad_4]; exact continuousOn_const
  contDiff_κ₁ := (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)).of_le le_top
  contDiff_κ₂ := (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)).of_le le_top
  contDiff_ℓ₁ := (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).of_le le_top
  contDiff_ℓ₂ := (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).of_le le_top
  contDiff_q₁ := contDiff_const.of_le le_top
  contDiff_q₂ := contDiff_const.of_le le_top
  κ_eq_κ₁ _ _ _ _ _ _ := rfl
  κ_eq_κ₂ _ _ _ _ _ _ := rfl
  ℓ_eq_ℓ₁ _ _ _ _ _ _ := by rw [iteratedDeriv_quad_1]; ring
  ℓ_eq_ℓ₂ _ _ _ _ _ _ := by rw [iteratedDeriv_quad_1]; ring
  q_eq_q₁ _ _ _ _ _ _ := by rw [iteratedDeriv_quad_2]; ring
  q_eq_q₂ _ _ _ _ _ _ := by rw [iteratedDeriv_quad_2]; ring

/-- Right-hand side $f(s) = s - \frac{1}{24}$ for the closed-form quadratic Urysohn model. -/
def quadraticRankOneRhs (s : ℝ) : ℝ := s - 1 / 24

lemma quadraticRankOneRhs_def (s : ℝ) : quadraticRankOneRhs s = s - 1 / 24 := rfl

/-- Exact solution $\varphi(t) = t$ for the closed-form quadratic Urysohn model. -/
def quadraticRankOneSol (t : ℝ) : ℝ := t

lemma quadraticRankOneSol_def (t : ℝ) : quadraticRankOneSol t = t := rfl

/-- Exact constant error $\delta_n = -\frac{1}{6 n^2 (7 + \sqrt{49 + 1/(3n^2)})}$ of the iterated
Galerkin solution $x_n^S(s) = s + \delta_n$ for `quadraticRankOneKernel`. -/
def quadraticRankOneErr (n : ℕ) : ℝ :=
  if n = 0 then 0
  else -(1 / (6 * (n : ℝ) ^ 2 * (7 + Real.sqrt (49 + 1 / (3 * (n : ℝ) ^ 2)))))

lemma quadraticRankOneErr_def (n : ℕ) :
    quadraticRankOneErr n =
      if n = 0 then 0
      else -(1 / (6 * (n : ℝ) ^ 2 * (7 + Real.sqrt (49 + 1 / (3 * (n : ℝ) ^ 2))))) := rfl

/-- Exact iterated Galerkin solution $x_n^S(s) = s + \delta_n$ for `quadraticRankOneKernel`. -/
def quadraticRankOneIterSol (n : ℕ) (s : ℝ) : ℝ :=
  s + quadraticRankOneErr n

lemma quadraticRankOneIterSol_def (n : ℕ) (s : ℝ) :
    quadraticRankOneIterSol n s = s + quadraticRankOneErr n := rfl

lemma sum_midpoints_one (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) = (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_midpoints_sq (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) ^ 2 =
      (1 / 3 : ℝ) * (n : ℝ) ^ 3 - (1 / 12 : ℝ) * (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma cellLegendreProj_r1_affine (n j : ℕ) (a b t : ℝ) :
    cellLegendreProj 1 n j (fun u ↦ a * u + b) t =
      a * (((j : ℝ) + 1 / 2) / (n : ℝ)) + b := by
  rw [cellLegendreProj_def, Polynomial.legendreProj_apply, Finset.range_one, Finset.sum_singleton,
    Polynomial.shiftedLegendreOrthonormal_zero, mul_one, Polynomial.legendreCoeff_def]
  simp only [Polynomial.shiftedLegendreOrthonormal_zero, mul_one, cellMap_def]
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ a * (((j : ℝ) * τ + τ ^ 2 / 2) / (n : ℝ)) + b * τ)
    (f' := fun τ : ℝ ↦ a * (((j : ℝ) + τ) / (n : ℝ)) + b) (a := 0) (b := 1)
    (fun τ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (j : ℝ) * x + x ^ 2 / 2) ((j : ℝ) + τ) τ :=
        (((hasDerivAt_id τ).const_mul (j : ℝ)).add
          ((hasDerivAt_pow 2 τ).div_const 2)).congr_deriv (by ring)
      exact (((h1.div_const (n : ℝ)).const_mul a).add
        ((hasDerivAt_id τ).const_mul b)).congr_deriv (by ring))
    (((continuous_const.mul ((continuous_const.add continuous_id).div_const _)).add
      continuous_const).intervalIntegrable 0 1)
  rw [hftc]; ring

private lemma quadraticRankOneErr_quad_eq {n : ℕ} (hn : 1 ≤ n) :
    (quadraticRankOneErr n) ^ 2 - 7 * quadraticRankOneErr n - 1 / (12 * (n : ℝ) ^ 2) = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hrad_nn : 0 ≤ 49 + 1 / (3 * (n : ℝ) ^ 2) := by positivity
  set R := Real.sqrt (49 + 1 / (3 * (n : ℝ) ^ 2))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 49 + 1 / (3 * (n : ℝ) ^ 2) := Real.sq_sqrt hrad_nn
  have hR_sq' : 3 * (n : ℝ) ^ 2 * R ^ 2 = 147 * (n : ℝ) ^ 2 + 1 := by
    rw [hR_sq]; field_simp [hn2_ne]; ring
  set S : ℝ := 7 + R
  have hS_pos : 0 < S := by linarith
  have hS_sq' : 3 * (n : ℝ) ^ 2 * (S ^ 2 - 14 * S) = 1 := by
    dsimp only [S]; linear_combination hR_sq'
  have herr : quadraticRankOneErr n = -(1 / (6 * (n : ℝ) ^ 2 * S)) := by
    simp [quadraticRankOneErr_def, hn0, S, R]
  have hnum : 1 + 42 * (n : ℝ) ^ 2 * S - 3 * (n : ℝ) ^ 2 * S ^ 2 = 0 := by
    linear_combination -hS_sq'
  rw [herr]
  calc (-(1 / (6 * (n : ℝ) ^ 2 * S))) ^ 2 -
        7 * (-(1 / (6 * (n : ℝ) ^ 2 * S))) - 1 / (12 * (n : ℝ) ^ 2)
      = (1 + 42 * (n : ℝ) ^ 2 * S - 3 * (n : ℝ) ^ 2 * S ^ 2) /
          (36 * (n : ℝ) ^ 4 * S ^ 2) := by
          field_simp [hS_pos.ne', hn2_ne]; ring
    _ = 0 := by rw [hnum, zero_div]

lemma quadraticRankOneErr_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    |quadraticRankOneErr n - (-(1 / 84 : ℝ) * (gridStep n) ^ 2)| ≤ (gridStep n) ^ 4 := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfrac_nn : (0 : ℝ) ≤ 1 / (3 * (n : ℝ) ^ 2) := by positivity
  have hrad_nn : 0 ≤ 49 + 1 / (3 * (n : ℝ) ^ 2) := by positivity
  set R := Real.sqrt (49 + 1 / (3 * (n : ℝ) ^ 2))
  have hR_ge : 7 ≤ R := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_le_sqrt (by linarith)
  set S : ℝ := 7 + R
  have hS_ge : 14 ≤ S := by dsimp only [S]; linarith
  have hS_pos : 0 < S := by linarith
  have hR_sq : R ^ 2 = 49 + 1 / (3 * (n : ℝ) ^ 2) := Real.sq_sqrt hrad_nn
  have hS_rel : 3 * S * (S - 14) = (gridStep n) ^ 2 := by
    rw [gridStep_def]
    have h1 : 3 * S * (S - 14) = 3 * R ^ 2 - 147 := by dsimp only [S]; ring
    rw [h1, hR_sq]; field_simp [hnr.ne']; ring
  have herr : quadraticRankOneErr n = -((gridStep n) ^ 2 / (6 * S)) := by
    simp only [quadraticRankOneErr_def, hn0, ↓reduceIte, gridStep_def, S, R]
    field_simp [hnr.ne', hS_pos.ne']
  have hnum :
      -42 * S * (gridStep n) ^ 2 + 3 * S ^ 2 * (gridStep n) ^ 2 - (gridStep n) ^ 4 = 0 := by
    linear_combination (gridStep n) ^ 2 * hS_rel
  have hdiff : quadraticRankOneErr n - (-(1 / 84 : ℝ) * (gridStep n) ^ 2) =
      (gridStep n) ^ 4 / (252 * S ^ 2) := by
    rw [herr]
    have h1 : -((gridStep n) ^ 2 / (6 * S)) - (-(1 / 84 : ℝ) * (gridStep n) ^ 2) -
        (gridStep n) ^ 4 / (252 * S ^ 2) =
        (-42 * S * (gridStep n) ^ 2 + 3 * S ^ 2 * (gridStep n) ^ 2 - (gridStep n) ^ 4) /
          (252 * S ^ 2) := by
      field_simp [hS_pos.ne']; ring
    have h2 : (-42 * S * (gridStep n) ^ 2 + 3 * S ^ 2 * (gridStep n) ^ 2 - (gridStep n) ^ 4) /
        (252 * S ^ 2) = 0 := by rw [hnum, zero_div]
    linarith
  rw [hdiff, abs_of_nonneg (by positivity)]
  have hden_ge : (1 : ℝ) ≤ 252 * S ^ 2 := by nlinarith
  exact div_le_self (pow_nonneg (gridStep_nonneg n) 4) hden_ge

lemma quadraticRankOne_isUrysohnSolution (d : ℕ) :
    IsUrysohnSolution (quadraticRankOneKernel d).κ quadraticRankOneRhs quadraticRankOneSol := by
  intro s _
  rw [urysohnOp_apply, quadraticRankOneRhs_def, quadraticRankOneSol_def]
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (1 / 24 : ℝ) * t ^ 3) (f' := fun t : ℝ ↦ (1 / 8 : ℝ) * t ^ 2)
    (a := 0) (b := 1)
    (fun t _ ↦ (((hasDerivAt_pow 3 t).const_mul (1 / 24 : ℝ)).congr_deriv (by ring)))
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)
  change s - ∫ t in (0 : ℝ)..1, (1 / 8 : ℝ) * t ^ 2 = s - 1 / 24
  rw [hftc]; ring

lemma quadraticRankOne_notEigenvalueOne (d : ℕ) :
    NotEigenvalueOne (fun s t ↦ (quadraticRankOneKernel d).ell s t (quadraticRankOneSol t)) := by
  intro v hv_cont hv_eig
  set Mv : ℝ := supNormIcc v
  have hMv_nn : 0 ≤ Mv := supNormIcc_nonneg v
  have hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ Mv := fun t ht ↦
    abs_le_supNormIcc (bddAbove_abs_image_of_continuousOn hv_cont) ht
  have hv_quarter : ∀ s ∈ unitIcc, |v s| ≤ (1 / 4 : ℝ) * Mv := fun s hs ↦ by
    rw [hv_eig s hs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ (quadraticRankOneKernel d).ell s t (quadraticRankOneSol t) * v t)
      (a := 0) (b := 1) (C := (1 / 4 : ℝ) * Mv) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have ht' := Ioc_subset_Icc_self ht
        have hell : (quadraticRankOneKernel d).ell s t (quadraticRankOneSol t) =
            (1 / 4 : ℝ) * t := by
          change iteratedDeriv 1 (fun u : ℝ ↦ (1 / 8 : ℝ) * u ^ 2) t = _
          rw [iteratedDeriv_quad_1]; ring
        rw [Real.norm_eq_abs, abs_mul, hell, abs_of_nonneg (by linarith [ht'.1])]
        exact mul_le_mul (by linarith [ht'.2]) (hv_bdd t ht') (abs_nonneg _) (by norm_num)
    simpa [Real.norm_eq_abs] using hbd
  have hMv_le : Mv ≤ (1 / 4 : ℝ) * Mv := supNormIcc_le (by positivity) hv_quarter
  intro s hs
  exact abs_nonpos_iff.mp ((hv_bdd s hs).trans_eq (by linarith))

lemma quadraticRankOne_isIteratedGalerkinSolution (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsIteratedGalerkinSolution (quadraticRankOneKernel d).κ 1 n quadraticRankOneRhs
      (quadraticRankOneIterSol n) := by
  intro s _
  have hn_pos : 0 < n := hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [urysohnOp_apply, quadraticRankOneRhs_def]
  set δ := quadraticRankOneErr n
  set p := piecewiseLegendreProj 1 n (quadraticRankOneIterSol n)
  have hp_bdd : ∀ t ∈ unitIcc, |p t| ≤ 1 + |δ| := fun t ht ↦ by
    have h1 := abs_piecewiseLegendreProj_le 1 n (x := quadraticRankOneIterSol n) (M := 1 + |δ|)
      (fun u hu ↦ by
        rw [quadraticRankOneIterSol_def]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hu.1]; linarith [hu.2])) ht
    simpa using h1
  have hint : IntervalIntegrable (fun t ↦ (1 / 8 : ℝ) * (p t) ^ 2) volume 0 1 :=
    intervalIntegrable_of_aestronglyMeasurable_bounded
      (M := (1 / 8 : ℝ) * (1 + |δ|) ^ 2)
      ((measurable_const.mul ((measurable_piecewiseLegendreProj 1 n _).pow_const
        2)).aestronglyMeasurable)
      fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hp_bdd t ht) 2)
          (by norm_num)
  change quadraticRankOneIterSol n s - ∫ t in (0 : ℝ)..1, (1 / 8 : ℝ) * (p t) ^ 2 = s - 1 / 24
  rw [integral_unit_eq_sum_cells hn_pos hint]
  have hcell : ∀ j ∈ Finset.range n,
      ∫ t in gridPt n j..gridPt n (j + 1), (1 / 8 : ℝ) * (p t) ^ 2 =
        (1 / 8 : ℝ) * gridStep n * (((j : ℝ) + 1 / 2) / (n : ℝ) + δ) ^ 2 := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    have hcongr : ∫ t in gridPt n j..gridPt n (j + 1), (1 / 8 : ℝ) * (p t) ^ 2 =
        ∫ _t in gridPt n j..gridPt n (j + 1),
          (1 / 8 : ℝ) * (((j : ℝ) + 1 / 2) / (n : ℝ) + δ) ^ 2 := by
      refine intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j))
        fun t ht ↦ ?_
      dsimp only [p]
      rw [piecewiseLegendreProj_eq_cell_on_Ioo hj_lt _ ht]
      have haff : quadraticRankOneIterSol n = fun u ↦ 1 * u + δ := by
        ext u; simp [quadraticRankOneIterSol_def, δ]
      rw [haff, cellLegendreProj_r1_affine]; ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, gridPt_succ_sub]; ring
  rw [Finset.sum_congr rfl hcell]
  have hsum_expand :
      ∑ j ∈ Finset.range n,
        (1 / 8 : ℝ) * gridStep n * (((j : ℝ) + 1 / 2) / (n : ℝ) + δ) ^ 2 =
      (1 / 8 : ℝ) * (1 / 3 - 1 / (12 * (n : ℝ) ^ 2) + δ + δ ^ 2) := by
    have hexp : ∀ j ∈ Finset.range n,
        (1 / 8 : ℝ) * gridStep n * (((j : ℝ) + 1 / 2) / (n : ℝ) + δ) ^ 2 =
        ((1 / 8 : ℝ) * gridStep n / (n : ℝ) ^ 2) * ((j : ℝ) + 1 / 2) ^ 2 +
        ((1 / 4 : ℝ) * gridStep n * δ / (n : ℝ)) * ((j : ℝ) + 1 / 2) +
        (1 / 8 : ℝ) * gridStep n * δ ^ 2 := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_midpoints_sq, sum_midpoints_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, gridStep_def]
    field_simp [hn0]
    ring
  rw [hsum_expand, quadraticRankOneIterSol_def]
  have hq := quadraticRankOneErr_quad_eq hn
  dsimp only [δ]
  linarith

lemma quadraticRankOneSol_measurable : Measurable quadraticRankOneSol := measurable_id

lemma quadraticRankOneSol_bdd : ∃ M₀, ∀ t ∈ unitIcc, |quadraticRankOneSol t| ≤ M₀ :=
  ⟨1, fun t ht ↦ by rw [quadraticRankOneSol_def, abs_of_nonneg ht.1]; exact ht.2⟩

lemma quadraticRankOneRhs_contDiffOn (d : ℕ) : ContDiffOn ℝ d quadraticRankOneRhs unitIcc :=
  ((contDiff_id.sub contDiff_const).of_le le_top).contDiffOn

lemma quadraticRankOneIterSol_measurable (n : ℕ) : Measurable (quadraticRankOneIterSol n) :=
  measurable_id.add_const _

lemma quadraticRankOneIterSol_bdd (n : ℕ) :
    ∃ B, ∀ t ∈ unitIcc, |quadraticRankOneIterSol n t| ≤ B :=
  ⟨1 + |quadraticRankOneErr n|, fun t ht ↦ by
    rw [quadraticRankOneIterSol_def]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg ht.1]; linarith [ht.2])⟩

lemma quadraticRankOne_conv :
    Tendsto (fun n ↦ supNormIcc (fun t ↦ quadraticRankOneIterSol n t - quadraticRankOneSol t))
      atTop (nhds 0) := by
  have hgs_tend : Tendsto gridStep atTop (nhds 0) := by
    rw [show gridStep = fun n : ℕ ↦ 1 / (n : ℝ) from funext gridStep_def]
    exact tendsto_one_div_atTop_nhds_zero_nat
  refine squeeze_zero' (Eventually.of_forall fun n ↦ supNormIcc_nonneg _)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) hgs_tend
  refine supNormIcc_le (gridStep_nonneg n) fun t _ ↦ ?_
  rw [quadraticRankOneIterSol_def, quadraticRankOneSol_def, add_sub_cancel_left,
    quadraticRankOneErr_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), abs_neg]
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS_pos : 0 < 7 + Real.sqrt (49 + 1 / (3 * (n : ℝ) ^ 2)) :=
    add_pos_of_pos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hden_pos : 0 < 6 * (n : ℝ) ^ 2 * (7 + Real.sqrt (49 + 1 / (3 * (n : ℝ) ^ 2))) := by
    positivity
  rw [abs_of_pos (one_div_pos.mpr hden_pos), gridStep_def, one_div_le_one_div hden_pos hnr]
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hS_ge7 : (7 : ℝ) ≤ 7 + Real.sqrt (49 + 1 / (3 * (n : ℝ) ^ 2)) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  nlinarith

/-- Explicit resolvent kernel $M(s, t) = \frac{2}{7} t$, composed nonlinear kernel
$w_2(s, t) = \frac{2}{7}$, and non-vanishing leading asymptotic coefficients
$\mathcal{V}_1(\varphi)(s) = \frac{1}{42}$, $(\mathcal{A}_2\varphi)(0) = \frac{1}{42}$, and
$\zeta_2(0) = \frac{1}{84}$ for `quadraticRankOneKernel`. -/
lemma quadraticRankOne_resolvent_and_coeffs (d : ℕ) (hd : 4 ≤ d) :
    let K := quadraticRankOneKernel d
    let hphi_cd := contDiffOn_of_isUrysohnSolution K (quadraticRankOneRhs_contDiffOn d)
      quadraticRankOneSol_measurable quadraticRankOneSol_bdd (quadraticRankOne_isUrysohnSolution d)
    let φt : ℝ → ℝ := extendUnitIcc d quadraticRankOneSol
    let hφt_cd : ContDiff ℝ d φt := contDiff_extendUnitIcc d hphi_cd
    let hne' := notEigenvalueOne_ellStar_extendUnitIcc K hphi_cd
      (quadraticRankOne_notEigenvalueOne d)
    let M : GreenKernel2D 4 := (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe hd
    let M2 : GreenKernel2D 2 :=
      (resolventGreenKernel (K.ellStar φt hφt_cd) hne').ofLe (by omega)
    let Q2 : GreenKernel2D 2 := (K.qStar φt hφt_cd).ofLe (by omega)
    let W₂ : GreenKernel2D 2 := composedGreenKernel M2 Q2
    (∀ s ∈ unitIcc, ∀ t ∈ unitIcc, M.toFun s t = (2 / 7 : ℝ) * t) ∧
    (∀ s ∈ unitIcc, ∀ t ∈ unitIcc, W₂.toFun s t = 2 / 7) ∧
    (∀ s ∈ unitIcc, coeffV1 1 W₂.toFun φt s = 1 / 42) ∧
    coeffA2r 1 M φt 0 = 1 / 42 ∧
    zeta2r 1 M W₂ φt 0 = 1 / 84 := by
  intro K hphi_cd φt hφt_cd hne' M M2 Q2 W₂
  have hφt_eq : ∀ t ∈ unitIcc, φt t = t := fun t ht ↦ extendUnitIcc_eq_on d quadraticRankOneSol ht
  have hL_toFun : ∀ s, ∀ t ∈ unitIcc, (K.ellStar φt hφt_cd).toFun s t = (1 / 4 : ℝ) * t :=
    fun s t ht ↦ by
      have h1 : (K.ellStar φt hφt_cd).toFun s t = K.du 1 s t (φt t) := rfl
      rw [h1, GreenUrysohnKernel.du_def, hφt_eq t ht]
      change iteratedDeriv 1 (fun u : ℝ ↦ (1 / 8 : ℝ) * u ^ 2) t = _
      rw [iteratedDeriv_quad_1]; ring
  have hM_eq : ∀ s ∈ unitIcc, ∀ t ∈ unitIcc, M.toFun s t = (2 / 7 : ℝ) * t := by
    intro s hs t ht
    let L := K.ellStar φt hφt_cd
    let v : ℝ → ℝ := fun x ↦ resolventKernelFun L hne' x t - (2 / 7 : ℝ) * t
    have hv_cont : ContinuousOn v unitIcc :=
      ((continuousOn_resolventKernelFun L hne').comp
        (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩).sub continuousOn_const
    have hv_eig : ∀ x ∈ unitIcc, v x = ∫ ξ in (0 : ℝ)..1, L.toFun x ξ * v ξ := fun x hx ↦ by
      have hl := resolventKernelFun_left_eq L hne' hx ht
      have hi1 : IntervalIntegrable (fun ξ ↦ L.toFun x ξ * resolventKernelFun L hne' ξ t)
          volume 0 1 :=
        ((L.continuousOn_slice_right hx).mul
          ((continuousOn_resolventKernelFun L hne').comp
            (continuousOn_id.prodMk continuousOn_const)
            fun _ hξ ↦ ⟨hξ, ht⟩)).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable (fun ξ ↦ L.toFun x ξ * ((2 / 7 : ℝ) * t)) volume 0 1 :=
        ((L.continuousOn_slice_right hx).mul continuousOn_const).intervalIntegrable_of_Icc
          zero_le_one
      have hsub : ∫ ξ in (0 : ℝ)..1, L.toFun x ξ * v ξ =
          (∫ ξ in (0 : ℝ)..1, L.toFun x ξ * resolventKernelFun L hne' ξ t) -
            ∫ ξ in (0 : ℝ)..1, L.toFun x ξ * ((2 / 7 : ℝ) * t) := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp only [v]; ring
      have hc_int : ∫ ξ in (0 : ℝ)..1, L.toFun x ξ * ((2 / 7 : ℝ) * t) = (1 / 28 : ℝ) * t := by
        have hc1 : ∫ ξ in (0 : ℝ)..1, L.toFun x ξ * ((2 / 7 : ℝ) * t) =
            ∫ ξ in (0 : ℝ)..1, ((1 / 14 : ℝ) * t) * ξ :=
          intervalIntegral.integral_congr fun ξ hξ ↦ by
            rw [uIcc_of_le zero_le_one] at hξ; rw [hL_toFun x ξ hξ]; ring
        have hftc := integral_eq_sub_of_hasDerivAt
          (f := fun ξ : ℝ ↦ ((1 / 28 : ℝ) * t) * ξ ^ 2)
          (f' := fun ξ : ℝ ↦ ((1 / 14 : ℝ) * t) * ξ) (a := 0) (b := 1)
          (fun ξ _ ↦ (((hasDerivAt_pow 2 ξ).const_mul ((1 / 28 : ℝ) * t)).congr_deriv (by ring)))
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
        rw [hc1, hftc]; ring
      rw [hsub, hc_int]
      have hL_xt := hL_toFun x t ht
      dsimp only [v, L] at hl hL_xt ⊢; linarith
    have hv0 := hne' v hv_cont hv_eig s hs
    have hM_def : M.toFun s t = resolventKernelFun L hne' s t := by
      dsimp only [M, L]; rw [GreenKernel2D.ofLe_toFun, resolventGreenKernel_toFun]
    rw [hM_def]; dsimp only [v] at hv0; linarith
  have hW₂_eq : ∀ s ∈ unitIcc, ∀ t ∈ unitIcc, W₂.toFun s t = 2 / 7 := by
    intro s hs t ht
    have hQ_eq : ∀ a, ∀ b ∈ unitIcc, Q2.toFun a b = 1 / 4 := fun a b hb ↦ by
      have h1 : Q2.toFun a b = K.du 2 a b (φt b) := rfl
      rw [h1, GreenUrysohnKernel.du_def, hφt_eq b hb]
      change iteratedDeriv 2 (fun u : ℝ ↦ (1 / 8 : ℝ) * u ^ 2) b = _
      rw [iteratedDeriv_quad_2]; ring
    have hM2_eq : ∀ a ∈ unitIcc, ∀ b ∈ unitIcc, M2.toFun a b = (2 / 7 : ℝ) * b := fun a ha b hb ↦
      hM_eq a ha b hb
    have hW_def : W₂.toFun s t = Q2.toFun s t + ∫ ξ in (0 : ℝ)..1, M2.toFun s ξ * Q2.toFun ξ t :=
      rfl
    rw [hW_def, hQ_eq s t ht]
    have hint_eq : ∫ ξ in (0 : ℝ)..1, M2.toFun s ξ * Q2.toFun ξ t =
        ∫ ξ in (0 : ℝ)..1, (1 / 14 : ℝ) * ξ :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [uIcc_of_le zero_le_one] at hξ
        rw [hM2_eq s hs ξ hξ, hQ_eq ξ t ht]; ring
    have hftc := integral_eq_sub_of_hasDerivAt
      (f := fun ξ : ℝ ↦ (1 / 28 : ℝ) * ξ ^ 2) (f' := fun ξ : ℝ ↦ (1 / 14 : ℝ) * ξ)
      (a := 0) (b := 1)
      (fun ξ _ ↦ (((hasDerivAt_pow 2 ξ).const_mul (1 / 28 : ℝ)).congr_deriv (by ring)))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [hint_eq, hftc]; ring
  have hV1_eq : ∀ s ∈ unitIcc, coeffV1 1 W₂.toFun φt s = 1 / 42 := by
    intro s hs
    rw [coeffV1_def]
    have hchi : ∫ τ in (0 : ℝ)..1, (chiFun 1 τ) ^ 2 = 1 / 12 := by
      simp_rw [chiFun_one]
      have hftc := integral_eq_sub_of_hasDerivAt
        (f := fun τ : ℝ ↦ -((1 / 2 - τ) ^ 3) / 3) (f' := fun τ : ℝ ↦ (1 / 2 - τ) ^ 2)
        (a := 0) (b := 1)
        (fun τ _ ↦ by
          have h1 : HasDerivAt (fun x : ℝ ↦ 1 / 2 - x) (-1) τ :=
            ((hasDerivAt_const τ (1 / 2 : ℝ)).sub (hasDerivAt_id τ)).congr_deriv (by ring)
          have h3 := (hasDerivAt_pow 3 (1 / 2 - τ)).comp τ h1
          exact (h3.neg.div_const 3).congr_deriv (by ring))
        (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1)
      rw [hftc]; norm_num
    have hd1_φt : ∀ t ∈ unitIcc, iteratedDeriv 1 φt t = 1 := fun t ht ↦ by
      dsimp only [φt]
      rw [iteratedDeriv_extendUnitIcc_eq d hphi_cd 1 (by omega) t ht, iteratedDerivWithin_one]
      have hcongr : EqOn quadraticRankOneSol id unitIcc := fun _ _ ↦ rfl
      rw [derivWithin_congr hcongr rfl]
      exact (hasDerivWithinAt_id t unitIcc).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have hint_w : ∫ t in (0 : ℝ)..1, W₂.toFun s t * (iteratedDeriv 1 φt t) ^ 2 = 2 / 7 := by
      have hc : ∫ t in (0 : ℝ)..1, W₂.toFun s t * (iteratedDeriv 1 φt t) ^ 2 =
          ∫ _t in (0 : ℝ)..1, (2 / 7 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht
          rw [hW₂_eq s hs t ht, hd1_φt t ht]; ring
      rw [hc, intervalIntegral.integral_const]; norm_num
    rw [hchi, hint_w]; norm_num
  have hA2_eq : coeffA2r 1 M φt 0 = 1 / 42 := by
    obtain ⟨C4, _, hC4⟩ := asymptotic_M_sub_proj_partition (r := 1) le_rfl M
      (hφt_cd.of_le (by exact_mod_cast hd))
    refine (eq_of_abs_sub_mul_gridStep_sq_le (C := C4) (N₀ := 1) fun n hn ↦ ?_).symm
    have h4 := hC4 n hn 0 (Nat.zero_le n)
    rw [gridPt_zero] at h4
    have h0m : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩
    have hexact : (∫ t in (0 : ℝ)..1, M.toFun 0 t * φt t) -
        (∫ t in (0 : ℝ)..1, M.toFun 0 t * piecewiseLegendreProj 1 n φt t) =
        (1 / 42 : ℝ) * (gridStep n) ^ 2 := by
      have hi1 : ∫ t in (0 : ℝ)..1, M.toFun 0 t * φt t = (2 / 7 : ℝ) * (1 / 3) := by
        have hc : ∫ t in (0 : ℝ)..1, M.toFun 0 t * φt t = ∫ t in (0 : ℝ)..1, (2 / 7 : ℝ) * t ^ 2 :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le zero_le_one] at ht; rw [hM_eq 0 h0m t ht, hφt_eq t ht]; ring
        have hftc := integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ (2 / 21 : ℝ) * t ^ 3) (f' := fun t : ℝ ↦ (2 / 7 : ℝ) * t ^ 2)
          (a := 0) (b := 1)
          (fun t _ ↦ (((hasDerivAt_pow 3 t).const_mul (2 / 21 : ℝ)).congr_deriv (by ring)))
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)
        rw [hc, hftc]; ring
      have hi2 : ∫ t in (0 : ℝ)..1, M.toFun 0 t * piecewiseLegendreProj 1 n φt t =
          (2 / 7 : ℝ) * (1 / 3 - 1 / (12 * (n : ℝ) ^ 2)) := by
        have hcongr_p : piecewiseLegendreProj 1 n φt =
            piecewiseLegendreProj 1 n quadraticRankOneSol :=
          funext fun t ↦ piecewiseLegendreProj_congr 1 n hφt_eq t
        rw [hcongr_p]
        have hp_bdd : ∀ t ∈ unitIcc, |piecewiseLegendreProj 1 n quadraticRankOneSol t| ≤ 1 :=
          fun t ht ↦
            (abs_piecewiseLegendreProj_le 1 n
              (fun u hu ↦ by rw [quadraticRankOneSol_def, abs_of_nonneg hu.1]; exact hu.2)
              ht).trans_eq (by norm_num)
        have hint : IntervalIntegrable
            (fun t ↦ M.toFun 0 t * piecewiseLegendreProj 1 n quadraticRankOneSol t) volume 0 1 :=
          intervalIntegrable_continuousOn_mul_bounded h0m ⟨zero_le_one, le_rfl⟩
            (M.continuousOn_slice_right h0m)
            (measurable_piecewiseLegendreProj 1 n quadraticRankOneSol) hp_bdd
        rw [integral_unit_eq_sum_cells hn hint]
        have hcell : ∀ j ∈ Finset.range n,
            ∫ t in gridPt n j..gridPt n (j + 1),
              M.toFun 0 t * piecewiseLegendreProj 1 n quadraticRankOneSol t =
              ((2 / 7 : ℝ) / (n : ℝ) ^ 3) * ((j : ℝ) + 1 / 2) ^ 2 := by
          intro j hj
          have hj_lt := Finset.mem_range.mp hj
          have hc : ∫ t in gridPt n j..gridPt n (j + 1),
                M.toFun 0 t * piecewiseLegendreProj 1 n quadraticRankOneSol t =
              ∫ t in gridPt n j..gridPt n (j + 1),
                ((2 / 7 : ℝ) * (((j : ℝ) + 1 / 2) / (n : ℝ))) * t := by
            refine intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j))
              fun t ht ↦ ?_
            have ht_u := cellIcc_subset_unitIcc hj_lt (Ioo_subset_Icc_self ht)
            rw [hM_eq 0 h0m t ht_u,
              piecewiseLegendreProj_eq_cell_on_Ioo hj_lt quadraticRankOneSol ht]
            have haff : quadraticRankOneSol = fun u ↦ 1 * u + 0 := by
              ext u; simp [quadraticRankOneSol_def]
            rw [haff, cellLegendreProj_r1_affine]; ring
          have hftc := integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ ↦ ((1 / 7 : ℝ) * (((j : ℝ) + 1 / 2) / (n : ℝ))) * t ^ 2)
            (f' := fun t : ℝ ↦ ((2 / 7 : ℝ) * (((j : ℝ) + 1 / 2) / (n : ℝ))) * t)
            (a := gridPt n j) (b := gridPt n (j + 1))
            (fun t _ ↦ (((hasDerivAt_pow 2 t).const_mul
              ((1 / 7 : ℝ) * (((j : ℝ) + 1 / 2) / (n : ℝ)))).congr_deriv (by ring)))
            ((continuous_const.mul continuous_id).intervalIntegrable _ _)
          rw [hc, hftc, gridPt_def, gridPt_def]; push_cast
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]; ring
        rw [Finset.sum_congr rfl hcell, ← Finset.mul_sum, sum_midpoints_sq]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      rw [hi1, hi2, gridStep_def]; ring
    rw [hexact] at h4
    simpa using h4
  have hzeta_eq : zeta2r 1 M W₂ φt 0 = 1 / 84 := by
    rw [zeta2r_def, hA2_eq, hV1_eq 0 ⟨le_rfl, zero_le_one⟩]; norm_num
  exact ⟨hM_eq, hW₂_eq, hV1_eq, hA2_eq, hzeta_eq⟩

end Papers.arxiv_2012_08879
