module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gobinda Rakshit, Akshay S. Rane, and Kshitij Patil, "Richardson extrapolation for the iterated
Galerkin solution of Urysohn integral equations with Green's kernels", arXiv:2012.08879 (v1),
https://arxiv.org/abs/2012.08879v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Papers.arxiv_2012_08879.Leibniz

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Piecewise Polynomial Orthogonal Projections, Stability, and Superconvergence Bounds

Develops the uniform partition $\Delta$ of $[0, 1]$, the finite-dimensional approximating space
$\mathscr{X}_n$ of piecewise polynomials of degree $\le r - 1$, and the $L^2([0, 1])$-orthogonal
projection $\pi_n$ restricted to bounded measurable functions on $[0, 1]$ (Section 2.2 of
`arXiv:2012.08879v1`):

1. **Uniform partition and cellwise Legendre projection**:
   `Papers.«arxiv-2012.08879».gridPt`, `Papers.«arxiv-2012.08879».gridStep`,
   `Papers.«arxiv-2012.08879».cellIcc`,
   `Papers.«arxiv-2012.08879».cellMap`, `Papers.«arxiv-2012.08879».cellLegendreProj`, and
   `Papers.«arxiv-2012.08879».piecewiseLegendreProj`.
2. **Uniform $L^\infty$ stability (eq. (2.3))**:
   $\|\pi_n x\|_\infty \le r^2 \|x\|_\infty$ for every $n \ge 1$ and bounded measurable $x$.
3. **Self-adjointness and idempotence**:
   $\int_0^1 (\pi_n x)(t) y(t)\,dt = \int_0^1 x(t) (\pi_n y)(t)\,dt$ and
   $\int_0^1 x(t) ((I - \pi_n) y)(t)\,dt = \int_0^1 ((I - \pi_n) x)(t) ((I - \pi_n) y)(t)\,dt$.
4. **Cellwise and global approximation bounds (Eqs. (2.7), (2.14), (2.16))**:
   for $x \in C^\beta(\Delta_j)$ with $\beta \le r$,
   $\|(I - \pi_{n, j}) x\|_{\Delta_j, \infty} \le (1 + r^2) / (\beta - 1)! \cdot
   \|x^{(\beta)}\|_{\Delta_j, \infty} h^\beta$,
   and for $C^1$ functions (including $\mathcal{K}''(x)(v_1, v_2)$ and $\mathcal{K}'(\phi) v$),
   $\|(I - \pi_n) w\|_\infty \le (1 + r^2) M_1 h$.
5. **Cellwise Green's-kernel superconvergence (Chatelin–Lebbar Lemma 9 & Eq. (2.18))**:
   for a Green's kernel $K$ of order $r \ge 1$, $\phi \in C^r([0, 1])$, and $s \in [0, 1]$,
   establishes the cellwise superconvergence bound
   $\bigl|\int_{t_{j-1}}^{t_j} k(s, t) (I - \pi_{n, j})\phi(t)\,dt\bigr| \le C h^{2r + 1}$
   on non-diagonal cells (in particular $O(h^3)$ for $r = 1$, needed in Lemma 2.2),
   the global bound $\|K (I - \pi_n)\phi\|_\infty = O(h^{\min(2r, r + 2)})$ (Eq. (2.17)), and
   the projected bound $\|(I - \pi_n) K (I - \pi_n)\phi\|_\infty = O(h^{r + 2})$ (Eq. (2.18)).

## Main declarations

* `Papers.«arxiv-2012.08879».gridPt`, `Papers.«arxiv-2012.08879».gridStep`,
  `Papers.«arxiv-2012.08879».cellIcc`,
  `Papers.«arxiv-2012.08879».cellMap`, `Papers.«arxiv-2012.08879».legendreKernel`,
  `Papers.«arxiv-2012.08879».cellLegendreProj`, `Papers.«arxiv-2012.08879».piecewiseLegendreProj`.
* `Papers.«arxiv-2012.08879».abs_legendreProj_le`,
  `Papers.«arxiv-2012.08879».abs_piecewiseLegendreProj_le`,
  `Papers.«arxiv-2012.08879».integral_piecewiseLegendreProj_mul`,
  `Papers.«arxiv-2012.08879».integral_mul_sub_piecewiseLegendreProj_eq`.
* `Papers.«arxiv-2012.08879».abs_sub_cellLegendreProj_le_of_contDiffOn`,
  `Papers.«arxiv-2012.08879».abs_sub_piecewiseLegendreProj_le_of_contDiffOn`,
  `Papers.«arxiv-2012.08879».abs_sub_piecewiseLegendreProj_le_of_deriv_bound`,
  `Papers.«arxiv-2012.08879».abs_sub_piecewiseLegendreProj_urysohnDeriv2_le`,
  `Papers.«arxiv-2012.08879».abs_sub_piecewiseLegendreProj_urysohnDeriv1_le`.
* `Papers.«arxiv-2012.08879».abs_cell_integral_greenKernel_mul_sub_proj_le`,
  `Papers.«arxiv-2012.08879».abs_integral_greenKernel_mul_sub_proj_le`,
  `Papers.«arxiv-2012.08879».abs_sub_proj_integral_greenKernel_mul_sub_proj_le`.

## Source correspondence

* `main.tex` (`arXiv:2012.08879v1`):
  * Section 2.2 (`eq:2.2`, `partition_points`, `eq:2.3`, `eq2.4`, `eq:2.4`).
  * Section 2.3 (Eqs. (2.14), (2.16), (2.17), (2.18)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2012_08879

/-! ### 1. Uniform Partition and Piecewise Legendre Projection -/

/-- The uniform partition points $t_j = j / n$ ($j = 0, 1, \ldots, n$) of $[0, 1]$ (eq. (2.2)). -/
def gridPt (n j : ℕ) : ℝ := (j : ℝ) / (n : ℝ)

lemma gridPt_def (n j : ℕ) : gridPt n j = (j : ℝ) / (n : ℝ) := rfl

@[simp, grind =]
lemma gridPt_zero (n : ℕ) : gridPt n 0 = 0 := by simp [gridPt]

lemma gridPt_self {n : ℕ} (hn : n ≠ 0) : gridPt n n = 1 := by
  rw [gridPt, div_self (Nat.cast_ne_zero.mpr hn)]

lemma gridPt_mono (n : ℕ) {i j : ℕ} (hij : i ≤ j) : gridPt n i ≤ gridPt n j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg n)

lemma gridPt_mem_unitIcc {n j : ℕ} (hj : j ≤ n) : gridPt n j ∈ unitIcc := by
  rw [unitIcc_def, Set.mem_Icc, gridPt]
  refine ⟨div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg n), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast hj

/-- The mesh step size $h = 1 / n$. -/
def gridStep (n : ℕ) : ℝ := 1 / (n : ℝ)

lemma gridStep_def (n : ℕ) : gridStep n = 1 / (n : ℝ) := rfl

lemma gridStep_pos {n : ℕ} (hn : 0 < n) : 0 < gridStep n := by
  rw [gridStep]; positivity

lemma gridStep_nonneg (n : ℕ) : 0 ≤ gridStep n := by
  rw [gridStep]; positivity

lemma gridStep_le_one {n : ℕ} (hn : 0 < n) : gridStep n ≤ 1 := by
  rw [gridStep, div_le_one (Nat.cast_pos.mpr hn)]
  exact_mod_cast hn

lemma gridPt_succ_sub (n j : ℕ) : gridPt n (j + 1) - gridPt n j = gridStep n := by
  rw [gridPt, gridPt, gridStep]; push_cast; ring

/-- The $(j+1)$-th subinterval $\Delta_{j+1} = [j/n, (j+1)/n]$ (0-indexed by `j < n`). -/
def cellIcc (n j : ℕ) : Set ℝ := Set.Icc (gridPt n j) (gridPt n (j + 1))

lemma cellIcc_def (n j : ℕ) : cellIcc n j = Set.Icc (gridPt n j) (gridPt n (j + 1)) := rfl

lemma cellIcc_subset_unitIcc {n j : ℕ} (hj : j < n) : cellIcc n j ⊆ unitIcc := fun _ ht ↦
  ⟨(gridPt_mem_unitIcc (Nat.zero_le n)).1.trans ((gridPt_mono n (Nat.zero_le j)).trans ht.1),
    ht.2.trans (gridPt_mem_unitIcc (Nat.succ_le_of_lt hj)).2⟩

/-- The affine chart $\tau \mapsto (j + \tau)/n$ mapping $[0, 1]$ onto $\Delta_{j+1}$. -/
def cellMap (n j : ℕ) (τ : ℝ) : ℝ := ((j : ℝ) + τ) / (n : ℝ)

lemma cellMap_def (n j : ℕ) (τ : ℝ) : cellMap n j τ = ((j : ℝ) + τ) / (n : ℝ) := rfl

lemma cellMap_mem_cellIcc {n j : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : τ ∈ unitIcc) :
    cellMap n j τ ∈ cellIcc n j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [cellIcc, Set.mem_Icc, cellMap, gridPt, gridPt]
  refine ⟨div_le_div_of_nonneg_right (by linarith [hτ.1]) hn_pos.le,
    div_le_div_of_nonneg_right (by push_cast; linarith [hτ.2]) hn_pos.le⟩

lemma cellMap_mem_unitIcc {n j : ℕ} (hj : j < n) {τ : ℝ} (hτ : τ ∈ unitIcc) :
    cellMap n j τ ∈ unitIcc :=
  cellIcc_subset_unitIcc hj (cellMap_mem_cellIcc (Nat.zero_lt_of_lt hj) hτ)

/-- Reproducing kernel $\Lambda_r(\sigma, \tau) = \sum_{q=0}^{r-1} e_q(\sigma) e_q(\tau)$ of the
degree-$\le r - 1$ Legendre projection on $[0, 1]$ (Section 2.3). -/
def legendreKernel (r : ℕ) (σ τ : ℝ) : ℝ :=
  ∑ q ∈ Finset.range r,
    Polynomial.shiftedLegendreOrthonormal q σ * Polynomial.shiftedLegendreOrthonormal q τ

lemma legendreKernel_def (r : ℕ) (σ τ : ℝ) :
    legendreKernel r σ τ =
      ∑ q ∈ Finset.range r,
        Polynomial.shiftedLegendreOrthonormal q σ *
          Polynomial.shiftedLegendreOrthonormal q τ := rfl

/-- Local $L^2$-orthogonal projection $\pi_{n, j+1} x$ of degree $\le r - 1$ on subinterval
$\Delta_{j+1} = [j/n, (j+1)/n]$, expressed via the shifted Legendre orthonormal basis on $[0, 1]$.
-/
def cellLegendreProj (r n j : ℕ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  Polynomial.legendreProj r (fun τ ↦ x (cellMap n j τ)) ((n : ℝ) * t - (j : ℝ))

lemma cellLegendreProj_def (r n j : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    cellLegendreProj r n j x t =
      Polynomial.legendreProj r (fun τ ↦ x (cellMap n j τ)) ((n : ℝ) * t - (j : ℝ)) := rfl

/-- Cell index function `cellIdx n t = min (n - 1) ⌊n t⌋_+` selecting the subinterval containing
`t ∈ [0, 1]`. -/
def cellIdx (n : ℕ) (t : ℝ) : ℕ := min (n - 1) (Int.toNat ⌊(n : ℝ) * t⌋)

lemma cellIdx_def (n : ℕ) (t : ℝ) : cellIdx n t = min (n - 1) (Int.toNat ⌊(n : ℝ) * t⌋) := rfl

/-- Global piecewise polynomial $L^2$-orthogonal projection
$\pi_n : L^\infty[0, 1] \to \mathscr{X}_n$ of degree $\le r - 1$ on the uniform partition of
$[0, 1]$ into $n$ subintervals. -/
def piecewiseLegendreProj (r n : ℕ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  if n = 0 then 0 else cellLegendreProj r n (cellIdx n t) x t

lemma piecewiseLegendreProj_def (r n : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    piecewiseLegendreProj r n x t =
      if n = 0 then 0 else cellLegendreProj r n (cellIdx n t) x t := rfl

lemma cellIdx_lt {n : ℕ} (hn : 0 < n) (t : ℝ) : cellIdx n t < n :=
  lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn Nat.one_pos)

lemma mem_cellIcc_cellIdx {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ unitIcc) :
    t ∈ cellIcc n (cellIdx n t) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnt_nn : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht.1
  have hnt_le : (n : ℝ) * t ≤ (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n)
  have hfl_nn : 0 ≤ ⌊(n : ℝ) * t⌋ := Int.floor_nonneg.mpr hnt_nn
  rw [cellIcc, Set.mem_Icc, gridPt, gridPt, le_div_iff₀ hn_pos, div_le_iff₀ hn_pos, cellIdx_def]
  by_cases hcmp : n - 1 ≤ Int.toNat ⌊(n : ℝ) * t⌋
  · rw [min_eq_left hcmp]
    have h1 : ((n - 1 : ℕ) : ℤ) ≤ ⌊(n : ℝ) * t⌋ := by omega
    have hge : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) * t := (Int.cast_le.mpr h1).trans (Int.floor_le _)
    have hadd : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    constructor <;> linarith
  · rw [min_eq_right (le_of_not_ge hcmp)]
    have hcast : ((Int.toNat ⌊(n : ℝ) * t⌋ : ℕ) : ℝ) = (⌊(n : ℝ) * t⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    push_cast; rw [hcast]
    exact ⟨by linarith [Int.floor_le ((n : ℝ) * t)],
      by linarith [Int.lt_floor_add_one ((n : ℝ) * t)]⟩

lemma cellIdx_eq_of_mem_Ioo {n j : ℕ} (hj : j < n) {t : ℝ}
    (ht : t ∈ Set.Ioo (gridPt n j) (gridPt n (j + 1))) : cellIdx n t = j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  rw [gridPt, gridPt] at ht
  have h1 : (j : ℝ) < (n : ℝ) * t := by
    have := (div_lt_iff₀ hn_pos).mp ht.1; linarith
  have h2 : (n : ℝ) * t < (j : ℝ) + 1 := by
    have := (lt_div_iff₀ hn_pos).mp ht.2; push_cast at this; linarith
  have hfl : ⌊(n : ℝ) * t⌋ = (j : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1.le, by
    exact_mod_cast h2⟩
  rw [cellIdx, hfl, Int.toNat_natCast]
  exact min_eq_right (by omega)

lemma piecewiseLegendreProj_eq_cell_on_Ioo {r n j : ℕ} (hj : j < n) (x : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (gridPt n j) (gridPt n (j + 1))) :
    piecewiseLegendreProj r n x t = cellLegendreProj r n j x t := by
  rw [piecewiseLegendreProj_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    cellIdx_eq_of_mem_Ioo hj ht]

lemma measurable_piecewiseLegendreProj (r n : ℕ) (x : ℝ → ℝ) :
    Measurable (piecewiseLegendreProj r n x) := by
  unfold piecewiseLegendreProj
  split_ifs with hn
  · exact measurable_const
  · have hidx : Measurable (cellIdx n) := by
      unfold cellIdx
      have htoNat : Measurable (Int.toNat : ℤ → ℕ) := measurable_of_countable _
      exact measurable_const.min
        (htoNat.comp (measurable_const.mul measurable_id).floor)
    have hcell : ∀ j : ℕ, Measurable (cellLegendreProj r n j x) := fun j ↦
      ((Polynomial.continuous_legendreProj r _).comp
        ((continuous_const.mul continuous_id).sub continuous_const)).measurable
    have hfun : (fun t ↦ cellLegendreProj r n (cellIdx n t) x t) =
        fun t ↦ ∑ j ∈ Finset.range n,
          (Set.indicator {u : ℝ | cellIdx n u = j} (cellLegendreProj r n j x)) t := by
      ext t
      have hlt : cellIdx n t < n := cellIdx_lt (Nat.pos_of_ne_zero hn) t
      rw [Finset.sum_eq_single (cellIdx n t)
        (fun j _ hne ↦ Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
        (fun hm ↦ absurd (Finset.mem_range.mpr hlt) hm),
        Set.indicator_of_mem rfl]
    rw [hfun]
    refine Finset.measurable_sum (Finset.range n) fun j _ ↦ ?_
    exact (hcell j).indicator (hidx (measurableSet_singleton j))

/-! ### 2. Uniform $L^\infty$ Stability (eq. (2.3)), Self-Adjointness, and Idempotence -/

private lemma sum_two_mul_add_one (r : ℕ) :
    ∑ m ∈ Finset.range r, (2 * (m : ℝ) + 1) = (r : ℝ) ^ 2 := by
  induction r with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Uniform $L^\infty$ stability of the Legendre projection on $[0, 1]$:
for any function $f$ bounded by $M$ on $[0, 1]$,
$|\mathrm{legendreProj}\, r\, f\, x| \le r^2 M$ for all $x \in [0, 1]$. -/
theorem abs_legendreProj_le (r : ℕ) {f : ℝ → ℝ} {M : ℝ}
    (hf_bdd : ∀ τ ∈ unitIcc, |f τ| ≤ M) {x : ℝ} (hx : x ∈ unitIcc) :
    |Polynomial.legendreProj r f x| ≤ (r : ℝ) ^ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0 ⟨le_rfl, zero_le_one⟩)
  rw [Polynomial.legendreProj_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range r, |Polynomial.legendreCoeff f m *
          Polynomial.shiftedLegendreOrthonormal m x|
      ≤ ∑ m ∈ Finset.range r, (2 * (m : ℝ) + 1) * M := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [abs_mul, Polynomial.legendreCoeff_def]
        have hc : |∫ t in (0 : ℝ)..1, f t * Polynomial.shiftedLegendreOrthonormal m t| ≤
            M * Real.sqrt (2 * (m : ℝ) + 1) := by
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun t ↦ f t * Polynomial.shiftedLegendreOrthonormal m t) (a := 0) (b := 1)
            (C := M * Real.sqrt (2 * (m : ℝ) + 1)) fun t ht ↦ by
              rw [uIoc_of_le zero_le_one] at ht
              have ht' := Ioc_subset_Icc_self ht
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hf_bdd t ht') (Polynomial.abs_shiftedLegendreOrthonormal_le m ht')
                (abs_nonneg _) hM
          simpa [Real.norm_eq_abs] using hbd
        calc |∫ t in (0 : ℝ)..1, f t * Polynomial.shiftedLegendreOrthonormal m t| *
              |Polynomial.shiftedLegendreOrthonormal m x|
            ≤ (M * Real.sqrt (2 * (m : ℝ) + 1)) * Real.sqrt (2 * (m : ℝ) + 1) :=
              mul_le_mul hc (Polynomial.abs_shiftedLegendreOrthonormal_le m hx) (abs_nonneg _)
                (mul_nonneg hM (Real.sqrt_nonneg _))
          _ = M * (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) := by ring
          _ = M * (2 * (m : ℝ) + 1) := by rw [Real.mul_self_sqrt (by positivity)]
          _ = (2 * (m : ℝ) + 1) * M := mul_comm _ _
    _ = (∑ m ∈ Finset.range r, (2 * (m : ℝ) + 1)) * M := (Finset.sum_mul _ _ _).symm
    _ = (r : ℝ) ^ 2 * M := by rw [sum_two_mul_add_one]

/-- Local cellwise stability bound `|cellLegendreProj r n j x t| ≤ r^2 * M` for `t ∈ Δ_{j+1}`. -/
theorem abs_cellLegendreProj_le (r : ℕ) {n j : ℕ} (hn : 0 < n) {x : ℝ → ℝ} {M : ℝ}
    (hx_bdd : ∀ τ ∈ cellIcc n j, |x τ| ≤ M) {t : ℝ} (ht : t ∈ cellIcc n j) :
    |cellLegendreProj r n j x t| ≤ (r : ℝ) ^ 2 * M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [cellLegendreProj_def]
  have hloc : (n : ℝ) * t - (j : ℝ) ∈ unitIcc := by
    rw [cellIcc, Set.mem_Icc, gridPt, gridPt] at ht
    have h1 : (j : ℝ) ≤ (n : ℝ) * t := by have := (div_le_iff₀ hn_pos).mp ht.1; linarith
    have h2 : (n : ℝ) * t ≤ (j : ℝ) + 1 := by
      have := (le_div_iff₀ hn_pos).mp ht.2; push_cast at this; linarith
    exact ⟨by linarith, by linarith⟩
  exact abs_legendreProj_le r (fun τ hτ ↦ hx_bdd _ (cellMap_mem_cellIcc hn hτ)) hloc

/-- **Equation (2.3)**: uniform $L^\infty$ stability of the piecewise polynomial projection $\pi_n$:
$\sup_{n \ge 1} \|\pi_n\|_\infty \le r^2 < \infty$. -/
theorem abs_piecewiseLegendreProj_le (r n : ℕ) {x : ℝ → ℝ} {M : ℝ}
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ M) {t : ℝ} (ht : t ∈ unitIcc) :
    |piecewiseLegendreProj r n x t| ≤ (r : ℝ) ^ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg (x 0)).trans (hx_bdd 0 ⟨le_rfl, zero_le_one⟩)
  rw [piecewiseLegendreProj_def]
  split_ifs with hn
  · rw [abs_zero]; positivity
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hj : cellIdx n t < n := cellIdx_lt hn_pos t
    exact abs_cellLegendreProj_le r hn_pos
      (fun τ hτ ↦ hx_bdd τ (cellIcc_subset_unitIcc hj hτ))
      (mem_cellIcc_cellIdx hn_pos ht)

/-- Linearity of `legendreProj`: addition. -/
theorem legendreProj_add (r : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) (x : ℝ) :
    Polynomial.legendreProj r (fun t ↦ f t + g t) x =
      Polynomial.legendreProj r f x + Polynomial.legendreProj r g x := by
  simp only [Polynomial.legendreProj_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← add_mul, Polynomial.legendreCoeff_def, Polynomial.legendreCoeff_def,
    Polynomial.legendreCoeff_def,
    show (fun t ↦ (f t + g t) * Polynomial.shiftedLegendreOrthonormal m t) =
      fun t ↦ f t * Polynomial.shiftedLegendreOrthonormal m t +
        g t * Polynomial.shiftedLegendreOrthonormal m t by ext t; ring,
    intervalIntegral.integral_add
      (hf.mul_continuousOn (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn)
      (hg.mul_continuousOn (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn)]

/-- Linearity of `legendreProj`: subtraction. -/
theorem legendreProj_sub (r : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) (x : ℝ) :
    Polynomial.legendreProj r (fun t ↦ f t - g t) x =
      Polynomial.legendreProj r f x - Polynomial.legendreProj r g x := by
  simp only [Polynomial.legendreProj_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← sub_mul, Polynomial.legendreCoeff_def, Polynomial.legendreCoeff_def,
    Polynomial.legendreCoeff_def,
    show (fun t ↦ (f t - g t) * Polynomial.shiftedLegendreOrthonormal m t) =
      fun t ↦ f t * Polynomial.shiftedLegendreOrthonormal m t -
        g t * Polynomial.shiftedLegendreOrthonormal m t by ext t; ring,
    intervalIntegral.integral_sub
      (hf.mul_continuousOn (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn)
      (hg.mul_continuousOn (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn)]

/-- Linearity of `legendreProj`: scalar multiplication. -/
theorem legendreProj_const_mul (r : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    Polynomial.legendreProj r (fun t ↦ c * f t) x = c * Polynomial.legendreProj r f x := by
  simp only [Polynomial.legendreProj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.legendreCoeff_def, Polynomial.legendreCoeff_def,
    show (fun t ↦ c * f t * Polynomial.shiftedLegendreOrthonormal m t) =
      fun t ↦ c * (f t * Polynomial.shiftedLegendreOrthonormal m t) by ext t; ring,
    intervalIntegral.integral_const_mul]; ring

/-- Reproducing-kernel representation of `legendreProj r`:
`(legendreProj r f) τ = ∫ σ in 0..1, legendreKernel r σ τ * f σ`. -/
theorem legendreProj_eq_integral_kernel (r : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (τ : ℝ) :
    Polynomial.legendreProj r f τ = ∫ σ in (0 : ℝ)..1, legendreKernel r σ τ * f σ := by
  rw [Polynomial.legendreProj_apply]
  have hfun : (fun σ ↦ legendreKernel r σ τ * f σ) =
      fun σ ↦ ∑ q ∈ Finset.range r,
        (f σ * Polynomial.shiftedLegendreOrthonormal q σ) *
          Polynomial.shiftedLegendreOrthonormal q τ := by
    ext σ; rw [legendreKernel_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_q : ∀ q ∈ Finset.range r, IntervalIntegrable
      (fun σ ↦ (f σ * Polynomial.shiftedLegendreOrthonormal q σ) *
        Polynomial.shiftedLegendreOrthonormal q τ) volume 0 1 := fun q _ ↦
    (hf.mul_continuousOn
      (Polynomial.continuous_shiftedLegendreOrthonormal q).continuousOn).mul_const _
  rw [hfun, intervalIntegral.integral_finsetSum hint_q]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [intervalIntegral.integral_mul_const, Polynomial.legendreCoeff_def]

/-- Cellwise $L^2$-self-adjointness of `legendreProj r` on `[0, 1]`. -/
theorem integral_legendreProj_mul (r : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    ∫ τ in (0 : ℝ)..1, Polynomial.legendreProj r f τ * g τ =
      ∫ τ in (0 : ℝ)..1, f τ * Polynomial.legendreProj r g τ := by
  have hsum : ∀ (u v : ℝ → ℝ), IntervalIntegrable u volume 0 1 → IntervalIntegrable v volume 0 1 →
      ∫ τ in (0 : ℝ)..1, Polynomial.legendreProj r u τ * v τ =
        ∑ m ∈ Finset.range r, Polynomial.legendreCoeff u m * Polynomial.legendreCoeff v m := by
    intro u v hu hv
    have hint_m : ∀ m ∈ Finset.range r, IntervalIntegrable
        (fun τ ↦ Polynomial.legendreCoeff u m *
          (v τ * Polynomial.shiftedLegendreOrthonormal m τ)) volume 0 1 := fun m _ ↦
      (hv.mul_continuousOn
        (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn).const_mul _
    rw [show (fun τ ↦ Polynomial.legendreProj r u τ * v τ) =
        fun τ ↦ ∑ m ∈ Finset.range r,
          Polynomial.legendreCoeff u m * (v τ * Polynomial.shiftedLegendreOrthonormal m τ) by
        ext τ; rw [Polynomial.legendreProj_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum hint_m]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [intervalIntegral.integral_const_mul, ← Polynomial.legendreCoeff_def]
  rw [hsum f g hf hg,
    show (fun τ ↦ f τ * Polynomial.legendreProj r g τ) =
      fun τ ↦ Polynomial.legendreProj r g τ * f τ by ext τ; ring,
    hsum g f hg hf]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Idempotence of `legendreProj r` on `[0, 1]`. -/
theorem legendreProj_idempotent (r : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    Polynomial.legendreProj r (Polynomial.legendreProj r f) x = Polynomial.legendreProj r f x := by
  rw [Polynomial.legendreProj_apply, Polynomial.legendreProj_apply]
  refine Finset.sum_congr rfl fun m hm ↦ congrArg (· * _) ?_
  have hint_k : ∀ k ∈ Finset.range r, IntervalIntegrable
      (fun τ ↦ Polynomial.legendreCoeff f k *
        (Polynomial.shiftedLegendreOrthonormal k τ *
          Polynomial.shiftedLegendreOrthonormal m τ)) volume 0 1 := fun k _ ↦
    (((Polynomial.continuous_shiftedLegendreOrthonormal k).mul
      (Polynomial.continuous_shiftedLegendreOrthonormal m)).const_mul _).intervalIntegrable 0 1
  rw [Polynomial.legendreCoeff_def,
    show (fun τ ↦ Polynomial.legendreProj r f τ * Polynomial.shiftedLegendreOrthonormal m τ) =
      fun τ ↦ ∑ k ∈ Finset.range r, Polynomial.legendreCoeff f k *
        (Polynomial.shiftedLegendreOrthonormal k τ * Polynomial.shiftedLegendreOrthonormal m τ) by
      ext τ; rw [Polynomial.legendreProj_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum hint_k]
  simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_shiftedLegendreOrthonormal_mul]
  rw [Finset.sum_eq_single m (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hm h)]
  simp

/-- Splitting an integral on $[0, 1]$ into the sum over the $n$ uniform subintervals $\Delta_{j+1}$.
-/
theorem integral_unit_eq_sum_cells {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ t in (0 : ℝ)..1, f t =
      ∑ j ∈ Finset.range n, ∫ t in gridPt n j..gridPt n (j + 1), f t := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j ↦ gridPt n j) (n := n) (f := f) (μ := volume) fun j hj ↦ by
      refine hf.mono_set ?_
      rw [uIcc_of_le (gridPt_mono n (Nat.le_succ j)), uIcc_of_le zero_le_one]
      exact cellIcc_subset_unitIcc hj
  rw [gridPt_zero, gridPt_self (Nat.ne_of_gt hn)] at h
  exact h.symm

/-- Change of variables on subinterval $\Delta_{j+1}$:
$\int_{j/n}^{(j+1)/n} f(t)\,dt = \frac{1}{n} \int_0^1 f\bigl(\frac{j+\tau}{n}\bigr)\,d\tau$. -/
theorem integral_cell_eq_scaled {n j : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    ∫ t in gridPt n j..gridPt n (j + 1), f t =
      gridStep n * ∫ τ in (0 : ℝ)..1, f (cellMap n j τ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsub : (fun τ : ℝ ↦ f (cellMap n j τ)) =
      fun τ ↦ f (gridPt n j + τ / (n : ℝ)) := by
    ext τ; simp only [cellMap, gridPt, add_div]
  rw [hsub, intervalIntegral.integral_comp_add_div f hn0 (gridPt n j), smul_eq_mul,
    gridStep_def, show gridPt n j + 0 / (n : ℝ) = gridPt n j by ring,
    show gridPt n j + 1 / (n : ℝ) = gridPt n (j + 1) by rw [gridPt, gridPt]; push_cast; ring,
    ← mul_assoc, one_div_mul_cancel hn0, one_mul]

/-- Cellwise pullback of `IntervalIntegrable` along `cellMap n j`. -/
theorem intervalIntegrable_comp_cellMap {n j : ℕ} (hj : j < n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun τ ↦ f (cellMap n j τ)) volume 0 1 := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hj
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have hcell : IntervalIntegrable f volume (gridPt n j) (gridPt n (j + 1)) :=
    hf.mono_set (by
      rw [uIcc_of_le (gridPt_mono n (Nat.le_succ j)), uIcc_of_le zero_le_one]
      exact cellIcc_subset_unitIcc hj)
  have hmul : IntervalIntegrable (fun τ ↦ f (gridPt n j + (n : ℝ)⁻¹ * τ)) volume
      ((gridPt n j - gridPt n j) / (n : ℝ)⁻¹)
      ((gridPt n (j + 1) - gridPt n j) / (n : ℝ)⁻¹) :=
    (hcell.comp_add_left (gridPt n j)).comp_mul_left (c := (n : ℝ)⁻¹)
  have ha' : (gridPt n j - gridPt n j) / (n : ℝ)⁻¹ = 0 := by simp
  have hb' : (gridPt n (j + 1) - gridPt n j) / (n : ℝ)⁻¹ = 1 := by
    rw [gridPt_succ_sub, gridStep_def, one_div, div_self (inv_ne_zero hn0)]
  rw [ha', hb'] at hmul
  exact hmul.congr fun τ _ ↦ by
    congr 1; rw [cellMap, gridPt]; field_simp [hn0]

/-- **Self-adjointness of $\pi_n$ in $L^2([0, 1])$**: for any $n \ge 1$ and bounded measurable
$x, y$ on $[0, 1]$,
$\int_0^1 (\pi_n x)(t) y(t)\,dt = \int_0^1 x(t) (\pi_n y)(t)\,dt$. -/
theorem integral_piecewiseLegendreProj_mul (r : ℕ) {n : ℕ} (hn : 0 < n) {x y : ℝ → ℝ}
    {Mx My : ℝ} (hx_meas : Measurable x) (hy_meas : Measurable y)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ Mx) (hy_bdd : ∀ t ∈ unitIcc, |y t| ≤ My) :
    ∫ t in (0 : ℝ)..1, piecewiseLegendreProj r n x t * y t =
      ∫ t in (0 : ℝ)..1, x t * piecewiseLegendreProj r n y t := by
  have hMx : 0 ≤ Mx := (abs_nonneg (x 0)).trans (hx_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have hMy : 0 ≤ My := (abs_nonneg (y 0)).trans (hy_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have hpx_int : IntervalIntegrable (fun t ↦ piecewiseLegendreProj r n x t * y t) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded ((measurable_piecewiseLegendreProj r n x).mul hy_meas)
      (M := (r : ℝ) ^ 2 * Mx * My) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul]
        exact mul_le_mul (abs_piecewiseLegendreProj_le r n hx_bdd ht) (hy_bdd t ht)
          (abs_nonneg _) (by positivity)
  have hpy_int : IntervalIntegrable (fun t ↦ x t * piecewiseLegendreProj r n y t) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded (hx_meas.mul (measurable_piecewiseLegendreProj r n y))
      (M := Mx * ((r : ℝ) ^ 2 * My)) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul]
        exact mul_le_mul (hx_bdd t ht) (abs_piecewiseLegendreProj_le r n hy_bdd ht)
          (abs_nonneg _) hMx
  have hx_int : IntervalIntegrable x volume 0 1 :=
    intervalIntegrable_of_measurable_bounded hx_meas (M := Mx) fun t ht ↦
      hx_bdd t (by rwa [uIcc_of_le zero_le_one] at ht)
  have hy_int : IntervalIntegrable y volume 0 1 :=
    intervalIntegrable_of_measurable_bounded hy_meas (M := My) fun t ht ↦
      hy_bdd t (by rwa [uIcc_of_le zero_le_one] at ht)
  rw [integral_unit_eq_sum_cells hn hpx_int, integral_unit_eq_sum_cells hn hpy_int]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hle : gridPt n j ≤ gridPt n (j + 1) := gridPt_mono n (Nat.le_succ j)
  have hL : ∫ t in gridPt n j..gridPt n (j + 1), piecewiseLegendreProj r n x t * y t =
      ∫ t in gridPt n j..gridPt n (j + 1), cellLegendreProj r n j x t * y t :=
    intervalIntegral.integral_congr_Ioo_of_le hle fun t ht ↦
      congrArg (· * y t) (piecewiseLegendreProj_eq_cell_on_Ioo hj_lt x ht)
  have hR : ∫ t in gridPt n j..gridPt n (j + 1), x t * piecewiseLegendreProj r n y t =
      ∫ t in gridPt n j..gridPt n (j + 1), x t * cellLegendreProj r n j y t :=
    intervalIntegral.integral_congr_Ioo_of_le hle fun t ht ↦
      congrArg (x t * ·) (piecewiseLegendreProj_eq_cell_on_Ioo hj_lt y ht)
  rw [hL, hR, integral_cell_eq_scaled hn, integral_cell_eq_scaled hn]
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsimp : ∀ (u : ℝ → ℝ) (τ : ℝ),
      cellLegendreProj r n j u (cellMap n j τ) =
        Polynomial.legendreProj r (fun σ ↦ u (cellMap n j σ)) τ := fun u τ ↦ by
    rw [cellLegendreProj_def, cellMap, mul_div_cancel₀ _ hn0, add_sub_cancel_left]
  simp_rw [hsimp]
  exact integral_legendreProj_mul r (intervalIntegrable_comp_cellMap hj_lt hx_int)
    (intervalIntegrable_comp_cellMap hj_lt hy_int)

/-- **Self-adjointness and idempotence of $I - \pi_n$ in $L^2([0, 1])$** (used in Propositions 3.2
and 3.3, eqs. (3.7) and (3.13)):
$\int_0^1 x(t) (y(t) - \pi_n y(t))\,dt = \int_0^1 (x(t) - \pi_n x(t)) (y(t) - \pi_n y(t))\,dt$. -/
theorem integral_mul_sub_piecewiseLegendreProj_eq (r : ℕ) {n : ℕ} (hn : 0 < n) {x y : ℝ → ℝ}
    {Mx My : ℝ} (hx_meas : Measurable x) (hy_meas : Measurable y)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ Mx) (hy_bdd : ∀ t ∈ unitIcc, |y t| ≤ My) :
    ∫ t in (0 : ℝ)..1, x t * (y t - piecewiseLegendreProj r n y t) =
      ∫ t in (0 : ℝ)..1, (x t - piecewiseLegendreProj r n x t) *
        (y t - piecewiseLegendreProj r n y t) := by
  have hMx : 0 ≤ Mx := (abs_nonneg (x 0)).trans (hx_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have hMy : 0 ≤ My := (abs_nonneg (y 0)).trans (hy_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have hp_meas_x := measurable_piecewiseLegendreProj r n x
  have hp_meas_y := measurable_piecewiseLegendreProj r n y
  let z : ℝ → ℝ := fun u ↦ y u - piecewiseLegendreProj r n y u
  have hz_meas : Measurable z := hy_meas.sub hp_meas_y
  have hz_bdd : ∀ t ∈ unitIcc, |z t| ≤ (1 + (r : ℝ) ^ 2) * My :=
    fun t ht ↦ (abs_sub _ _).trans (by
      have := hy_bdd t ht
      have := abs_piecewiseLegendreProj_le r n hy_bdd ht
      linarith)
  have hint1 : IntervalIntegrable (fun t ↦ x t * z t) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded (hx_meas.mul hz_meas)
      (M := Mx * ((1 + (r : ℝ) ^ 2) * My)) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul]
        exact mul_le_mul (hx_bdd t ht) (hz_bdd t ht) (abs_nonneg _) hMx
  have hint2 : IntervalIntegrable (fun t ↦ piecewiseLegendreProj r n x t * z t) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded (hp_meas_x.mul hz_meas)
      (M := (r : ℝ) ^ 2 * Mx * ((1 + (r : ℝ) ^ 2) * My)) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul]
        exact mul_le_mul (abs_piecewiseLegendreProj_le r n hx_bdd ht) (hz_bdd t ht)
          (abs_nonneg _) (by positivity)
  have hzero : ∫ t in (0 : ℝ)..1, piecewiseLegendreProj r n x t * z t = 0 := by
    rw [integral_piecewiseLegendreProj_mul r hn hx_meas hz_meas hx_bdd hz_bdd]
    have hy_int : IntervalIntegrable y volume 0 1 :=
      intervalIntegrable_of_measurable_bounded hy_meas (M := My) fun t ht ↦
        hy_bdd t (by rwa [uIcc_of_le zero_le_one] at ht)
    have hint_all : IntervalIntegrable (fun t ↦ x t * piecewiseLegendreProj r n z t)
        volume 0 1 :=
      intervalIntegrable_of_measurable_bounded
        (hx_meas.mul (measurable_piecewiseLegendreProj r n z))
        (M := Mx * ((r : ℝ) ^ 2 * ((1 + (r : ℝ) ^ 2) * My))) fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul]
          exact mul_le_mul (hx_bdd t ht) (abs_piecewiseLegendreProj_le r n hz_bdd ht)
            (abs_nonneg _) hMx
    rw [integral_unit_eq_sum_cells hn hint_all]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hle := gridPt_mono n (Nat.le_succ j)
    rw [intervalIntegral.integral_congr_Ioo_of_le hle fun t ht ↦
        congrArg (x t * ·) (piecewiseLegendreProj_eq_cell_on_Ioo hj_lt z ht),
      integral_cell_eq_scaled hn]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hproj_zero : ∀ τ ∈ unitIcc, cellLegendreProj r n j z (cellMap n j τ) = 0 := by
      intro τ _
      rw [cellLegendreProj_def, cellMap, mul_div_cancel₀ _ hn0, add_sub_cancel_left]
      have hae : (fun σ ↦ z (cellMap n j σ)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          (fun σ ↦ y (cellMap n j σ) -
            Polynomial.legendreProj r (fun s ↦ y (cellMap n j s)) σ) := by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with σ hσ
        have hmem : cellMap n j σ ∈ Set.Ioo (gridPt n j) (gridPt n (j + 1)) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          rw [Set.mem_Ioo, cellMap, gridPt, gridPt]
          exact ⟨div_lt_div_of_pos_right (by linarith [hσ.1]) hn_pos,
            div_lt_div_of_pos_right (by push_cast; linarith [hσ.2]) hn_pos⟩
        dsimp only [z]
        rw [piecewiseLegendreProj_eq_cell_on_Ioo hj_lt y hmem, cellLegendreProj_def, cellMap,
          mul_div_cancel₀ _ hn0, add_sub_cancel_left]
      rw [Polynomial.legendreProj_congr_ae hae,
        legendreProj_sub r (intervalIntegrable_comp_cellMap hj_lt hy_int)
          ((Polynomial.continuous_legendreProj r _).intervalIntegrable 0 1),
        legendreProj_idempotent, sub_self]
    have hzero_int : ∫ τ in (0 : ℝ)..1, x (cellMap n j τ) *
        cellLegendreProj r n j z (cellMap n j τ) = ∫ _τ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le zero_le_one] at hτ
        rw [hproj_zero τ hτ, mul_zero]
    rw [hzero_int, intervalIntegral.integral_zero, mul_zero]
  change ∫ t in (0 : ℝ)..1, x t * z t =
      ∫ t in (0 : ℝ)..1, (x t - piecewiseLegendreProj r n x t) * z t
  rw [show (fun t ↦ (x t - piecewiseLegendreProj r n x t) * z t) =
      fun t ↦ x t * z t - piecewiseLegendreProj r n x t * z t by ext t; ring,
    intervalIntegral.integral_sub hint1 hint2, hzero, sub_zero]

/-! ### 3. Cellwise and Global Approximation Bounds (Eqs. (2.7), (2.14), (2.16)) -/

/-- Taylor polynomial approximation on $[0, 1]$: if $g \in C^\beta([0, 1])$ with $\beta \le r$ and
$|g^{(\beta)}(\tau)| \le M$ on $[0, 1]$, then
$|g(\tau) - \mathrm{legendreProj}\, r\, g\, \tau| \le \frac{1 + r^2}{(\beta - 1)!} M$ for all
$\tau \in [0, 1]$. -/
theorem abs_sub_legendreProj_le_of_contDiffOn {r β : ℕ} (hβr : β ≤ r) {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiffOn ℝ β g unitIcc)
    (hM : ∀ τ ∈ unitIcc, |iteratedDerivWithin β g unitIcc τ| ≤ M)
    {τ : ℝ} (hτ : τ ∈ unitIcc) :
    |g τ - Polynomial.legendreProj r g τ| ≤ ((1 + (r : ℝ) ^ 2) / ((β - 1)! : ℝ)) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  cases β with
  | zero =>
    simp only [Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, div_one]
    have hg0 : ∀ u ∈ unitIcc, |g u| ≤ M := fun u hu ↦ by
      simpa [iteratedDerivWithin_zero] using hM u hu
    calc |g τ - Polynomial.legendreProj r g τ|
        ≤ |g τ| + |Polynomial.legendreProj r g τ| := abs_sub _ _
      _ ≤ M + (r : ℝ) ^ 2 * M := add_le_add (hg0 τ hτ) (abs_legendreProj_le r hg0 hτ)
      _ = (1 + (r : ℝ) ^ 2) * M := by ring
  | succ k =>
    simp only [Nat.add_sub_cancel]
    let T : Polynomial ℝ :=
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.C ((i ! : ℝ)⁻¹ * iteratedDerivWithin i g unitIcc 0) * Polynomial.X ^ i
    have hT_deg : T.degree < (r : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun i hi ↦ ?_
      have hir : i < r := lt_of_lt_of_le (Finset.mem_range.mp hi) hβr
      by_cases hc : (i ! : ℝ)⁻¹ * iteratedDerivWithin i g unitIcc 0 = 0
      · simp [hc, WithBot.bot_lt_coe]
      · rw [Polynomial.degree_C_mul_X_pow i hc]; exact WithBot.coe_lt_coe.mpr hir
    have hT_eval : ∀ u : ℝ, T.eval u = taylorWithinEval g k unitIcc 0 u := fun u ↦ by
      rw [taylor_within_apply, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        sub_zero, smul_eq_mul]
      ring
    have hrem : ∀ u ∈ unitIcc, |g u - T.eval u| ≤ M / (k ! : ℝ) := fun u hu ↦ by
      rw [hT_eval u]
      have htb := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (n := k) (C := M)
        (f := g) (x := u) hg hu fun y hy ↦ by
          rw [Real.norm_eq_abs]; exact hM y hy
      rw [Real.norm_eq_abs, sub_zero] at htb
      have hpow : u ^ (k + 1) ≤ 1 := pow_le_one₀ hu.1 hu.2
      calc |g u - taylorWithinEval g k unitIcc 0 u|
          ≤ M * u ^ (k + 1) / (k ! : ℝ) := htb
        _ ≤ M * 1 / (k ! : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM_nn) (by positivity)
        _ = M / (k ! : ℝ) := by ring
    have hproj_T : Polynomial.legendreProj r (fun u ↦ T.eval u) τ = T.eval τ :=
      Polynomial.legendreProj_eval_eq_of_degree_lt hT_deg τ
    have hT_cont : Continuous (fun u : ℝ ↦ T.eval u) := by
      rw [show (fun u : ℝ ↦ T.eval u) = fun u ↦ ∑ i ∈ Finset.range (k + 1),
          ((i ! : ℝ)⁻¹ * iteratedDerivWithin i g unitIcc 0) * u ^ i by
        ext u; rw [Polynomial.eval_finsetSum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_pow i)
    have hsplit : g τ - Polynomial.legendreProj r g τ =
        (g τ - T.eval τ) - Polynomial.legendreProj r (fun u ↦ g u - T.eval u) τ := by
      rw [legendreProj_sub r (hg.continuousOn.intervalIntegrable_of_Icc zero_le_one)
        (hT_cont.intervalIntegrable 0 1), hproj_T]
      ring
    rw [hsplit]
    calc |(g τ - T.eval τ) - Polynomial.legendreProj r (fun u ↦ g u - T.eval u) τ|
        ≤ |g τ - T.eval τ| + |Polynomial.legendreProj r (fun u ↦ g u - T.eval u) τ| := abs_sub _ _
      _ ≤ M / (k ! : ℝ) + (r : ℝ) ^ 2 * (M / (k ! : ℝ)) :=
          add_le_add (hrem τ hτ) (abs_legendreProj_le r hrem hτ)
      _ = ((1 + (r : ℝ) ^ 2) / (k ! : ℝ)) * M := by ring

/-- Chain rule for `iteratedDerivWithin` under an affine rescaling `cellMap n j`. -/
private lemma iteratedDerivWithin_comp_cellMap {n j : ℕ} (hn : 0 < n) {x : ℝ → ℝ} :
    ∀ (k : ℕ), ContDiffOn ℝ k x (cellIcc n j) →
      ∀ τ ∈ unitIcc,
        iteratedDerivWithin k (fun u ↦ x (cellMap n j u)) unitIcc τ =
          (gridStep n) ^ k * iteratedDerivWithin k x (cellIcc n j) (cellMap n j τ)
  | 0, _, _, _ => by simp [iteratedDerivWithin_zero]
  | k + 1, hx, τ, hτ => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt : gridPt n j < gridPt n (j + 1) := by
      rw [gridPt, gridPt]; exact div_lt_div_of_pos_right (by push_cast; linarith) hn_pos
    have hcd_k : ContDiffOn ℝ k (derivWithin x (cellIcc n j)) (cellIcc n j) :=
      hx.derivWithin (uniqueDiffOn_Icc hlt) (by norm_cast)
    have hderiv_eq : EqOn (derivWithin (fun u ↦ x (cellMap n j u)) unitIcc)
        (fun u ↦ gridStep n * derivWithin x (cellIcc n j) (cellMap n j u)) unitIcc := by
      intro u hu
      have haff : HasDerivWithinAt (cellMap n j) (gridStep n) unitIcc u := by
        have h1 : HasDerivAt (fun v : ℝ ↦ ((j : ℝ) + v) / (n : ℝ)) (1 / (n : ℝ)) u := by
          simpa using ((hasDerivAt_id u).const_add (j : ℝ)).div_const (n : ℝ)
        exact h1.hasDerivWithinAt
      have hxd : HasDerivWithinAt x (derivWithin x (cellIcc n j) (cellMap n j u))
          (cellIcc n j) (cellMap n j u) :=
        (hx.differentiableOn (by simp) (cellMap n j u)
          (cellMap_mem_cellIcc hn hu)).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun v ↦ x (cellMap n j v))
          (derivWithin x (cellIcc n j) (cellMap n j u) * gridStep n) unitIcc u :=
        hxd.comp u haff fun _ hv ↦ cellMap_mem_cellIcc hn hv
      rw [hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu), mul_comm]
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv_eq hτ,
      iteratedDerivWithin_const_mul_field (gridStep n)
        (fun u ↦ derivWithin x (cellIcc n j) (cellMap n j u)),
      iteratedDerivWithin_comp_cellMap hn k hcd_k τ hτ, ← mul_assoc, ← pow_succ',
      ← iteratedDerivWithin_succ']

/-- Restriction invariance of `iteratedDerivWithin` on a subinterval `[a, b] ⊆ [c, d]` with
`a < b`. -/
private lemma iteratedDerivWithin_Icc_subset {a b c d : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ Set.Icc c d) {x : ℝ → ℝ} :
    ∀ (k : ℕ), ContDiffOn ℝ k x (Set.Icc c d) →
      ∀ u ∈ Set.Icc a b,
        iteratedDerivWithin k x (Set.Icc a b) u = iteratedDerivWithin k x (Set.Icc c d) u
  | 0, _, _, _ => by simp [iteratedDerivWithin_zero]
  | k + 1, hx, u, hu => by
    have hcd : c < d := lt_of_le_of_lt (hsub ⟨le_rfl, hab.le⟩).1
      (lt_of_lt_of_le hab (hsub ⟨hab.le, le_rfl⟩).2)
    have hderiv_eq : EqOn (derivWithin x (Set.Icc a b)) (derivWithin x (Set.Icc c d))
        (Set.Icc a b) := fun v hv ↦ by
      have hd := (hx.differentiableOn (by simp) v (hsub hv)).hasDerivWithinAt
      exact (hd.mono hsub).derivWithin (uniqueDiffOn_Icc hab v hv)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv_eq hu,
      iteratedDerivWithin_Icc_subset hab hsub k
        (hx.derivWithin (uniqueDiffOn_Icc hcd) (by norm_cast)) u hu,
      ← iteratedDerivWithin_succ']

/-- Restriction invariance of `iteratedDerivWithin` on a cell `cellIcc n j ⊆ unitIcc`. -/
private lemma iteratedDerivWithin_cellIcc_eq {n j : ℕ} (hn : 0 < n) (hj : j < n) {x : ℝ → ℝ}
    (k : ℕ) (hx : ContDiffOn ℝ k x unitIcc) {u : ℝ} (hu : u ∈ cellIcc n j) :
    iteratedDerivWithin k x (cellIcc n j) u = iteratedDerivWithin k x unitIcc u := by
  have hlt : gridPt n j < gridPt n (j + 1) := by
    rw [gridPt, gridPt]
    exact div_lt_div_of_pos_right (by push_cast; linarith) (Nat.cast_pos.mpr hn)
  exact iteratedDerivWithin_Icc_subset hlt (cellIcc_subset_unitIcc hj) k hx u hu

/-- **Cellwise approximation error bound (eq. (2.4))**: for $n \ge 1$, $j < n$, $\beta \le r$,
and $x \in C^\beta(\Delta_{j+1})$ with $|x^{(\beta)}| \le M$ on $\Delta_{j+1}$,
$\|(I - \pi_{n, j+1}) x\|_{\Delta_{j+1}, \infty} \le \frac{1 + r^2}{(\beta - 1)!} M h^\beta$. -/
theorem abs_sub_cellLegendreProj_le_of_contDiffOn {r β n j : ℕ} (hβr : β ≤ r) (hn : 0 < n)
    {x : ℝ → ℝ} {M : ℝ} (hx : ContDiffOn ℝ β x (cellIcc n j))
    (hM : ∀ t ∈ cellIcc n j, |iteratedDerivWithin β x (cellIcc n j) t| ≤ M)
    {t : ℝ} (ht : t ∈ cellIcc n j) :
    |x t - cellLegendreProj r n j x t| ≤
      ((1 + (r : ℝ) ^ 2) / ((β - 1)! : ℝ)) * M * (gridStep n) ^ β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set τ : ℝ := (n : ℝ) * t - (j : ℝ)
  have hτ : τ ∈ unitIcc := by
    rw [cellIcc, Set.mem_Icc, gridPt, gridPt] at ht
    have h1 : (j : ℝ) ≤ (n : ℝ) * t := by have := (div_le_iff₀ hn_pos).mp ht.1; linarith
    have h2 : (n : ℝ) * t ≤ (j : ℝ) + 1 := by
      have := (le_div_iff₀ hn_pos).mp ht.2; push_cast at this; linarith
    exact ⟨by linarith, by linarith⟩
  have hcm : cellMap n j τ = t := by
    simp only [cellMap, τ]; field_simp [hn0]; ring
  have hcomp_cd : ContDiffOn ℝ β (fun u ↦ x (cellMap n j u)) unitIcc :=
    hx.comp (((contDiff_const.add contDiff_id).div_const (n : ℝ)).contDiffOn)
      fun _ hu ↦ cellMap_mem_cellIcc hn hu
  have hcomp_bd : ∀ u ∈ unitIcc,
      |iteratedDerivWithin β (fun v ↦ x (cellMap n j v)) unitIcc u| ≤ M * (gridStep n) ^ β := by
    intro u hu
    rw [iteratedDerivWithin_comp_cellMap hn β hx u hu, abs_mul, abs_pow,
      abs_of_nonneg (gridStep_nonneg n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ (cellMap_mem_cellIcc hn hu))
      (pow_nonneg (gridStep_nonneg n) β)
  have hres := abs_sub_legendreProj_le_of_contDiffOn hβr hcomp_cd hcomp_bd hτ
  rw [hcm] at hres
  simpa only [cellLegendreProj_def, τ, mul_assoc] using hres

/-- **Global approximation error bound (eq. (2.4))**: for $n \ge 1$, $\beta \le r$, and
$x \in C^\beta([0, 1])$ with $|x^{(\beta)}| \le M$ on $[0, 1]$,
$\|(I - \pi_n) x\|_\infty \le \frac{1 + r^2}{(\beta - 1)!} M h^\beta$. -/
theorem abs_sub_piecewiseLegendreProj_le_of_contDiffOn {r β n : ℕ} (hβr : β ≤ r) (hn : 0 < n)
    {x : ℝ → ℝ} {M : ℝ} (hx : ContDiffOn ℝ β x unitIcc)
    (hM : ∀ t ∈ unitIcc, |iteratedDerivWithin β x unitIcc t| ≤ M)
    {t : ℝ} (ht : t ∈ unitIcc) :
    |x t - piecewiseLegendreProj r n x t| ≤
      ((1 + (r : ℝ) ^ 2) / ((β - 1)! : ℝ)) * M * (gridStep n) ^ β := by
  rw [piecewiseLegendreProj_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  set j := cellIdx n t
  have hj : j < n := cellIdx_lt hn t
  have ht_cell : t ∈ cellIcc n j := mem_cellIcc_cellIdx hn ht
  have hsub := cellIcc_subset_unitIcc hj
  refine abs_sub_cellLegendreProj_le_of_contDiffOn hβr hn (hx.mono hsub) (fun u hu ↦ ?_) ht_cell
  rw [iteratedDerivWithin_cellIcc_eq hn hj β hx hu]
  exact hM u (hsub hu)

/-- **First-order approximation bound via MVT** (directly covers Eqs. (2.14) and (2.16)):
for $r \ge 1$, $n \ge 1$, $w$ continuous on $[0, 1]$ and differentiable on $(0, 1)$ with
$|w'(s)| \le M$ on $(0, 1)$, $\|(I - \pi_n) w\|_\infty \le (1 + r^2) M h$. -/
theorem abs_sub_piecewiseLegendreProj_le_of_deriv_bound {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    {w : ℝ → ℝ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hw_cont : ContinuousOn w unitIcc)
    (hw_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ w s)
    (hw_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |deriv w s| ≤ M)
    {t : ℝ} (ht : t ∈ unitIcc) :
    |w t - piecewiseLegendreProj r n w t| ≤ (1 + (r : ℝ) ^ 2) * M * gridStep n := by
  rw [piecewiseLegendreProj_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  set j := cellIdx n t
  have hj : j < n := cellIdx_lt hn t
  have ht_cell : t ∈ cellIcc n j := mem_cellIcc_cellIdx hn ht
  have hlip : ∀ u ∈ cellIcc n j, |w u - w (gridPt n j)| ≤ M * gridStep n := by
    intro u hu
    have hu_mem : u ∈ unitIcc := cellIcc_subset_unitIcc hj hu
    have hj_mem : gridPt n j ∈ unitIcc := gridPt_mem_unitIcc (Nat.le_of_lt hj)
    rcases hu.1.eq_or_lt with rfl | hlt
    · rw [sub_self, abs_zero]; exact mul_nonneg hM_nn (gridStep_nonneg n)
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope w (deriv w) hlt
        (hw_cont.mono fun s hs ↦ ⟨hj_mem.1.trans hs.1, hs.2.trans hu_mem.2⟩)
        (fun s hs ↦ (hw_diff s ⟨lt_of_le_of_lt hj_mem.1 hs.1,
          lt_of_lt_of_le hs.2 hu_mem.2⟩).hasDerivAt)
      have hc_oo : c ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt hj_mem.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hu_mem.2⟩
      have hdiff_eq : w u - w (gridPt n j) = deriv w c * (u - gridPt n j) := by
        rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      have hdist_le : u - gridPt n j ≤ gridStep n := by
        rw [← gridPt_succ_sub n j]; linarith [hu.2]
      rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul (hw_deriv c hc_oo) hdist_le (sub_pos.mpr hlt).le hM_nn
  set c : ℝ := w (gridPt n j)
  have hproj_c : cellLegendreProj r n j (fun _ ↦ c) t = c := by
    rw [cellLegendreProj_def]
    have hdeg : (Polynomial.C c).degree < (r : WithBot ℕ) :=
      Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr hr)
    simpa [Polynomial.eval_C] using
      Polynomial.legendreProj_eval_eq_of_degree_lt hdeg ((n : ℝ) * t - (j : ℝ))
  have hsplit : w t - cellLegendreProj r n j w t =
      (w t - c) - cellLegendreProj r n j (fun u ↦ w u - c) t := by
    rw [cellLegendreProj_def, cellLegendreProj_def,
      legendreProj_sub r
        (intervalIntegrable_comp_cellMap hj (hw_cont.intervalIntegrable_of_Icc zero_le_one))
        intervalIntegrable_const]
    have hc_eq : Polynomial.legendreProj r (fun _ ↦ c) ((n : ℝ) * t - (j : ℝ)) = c := hproj_c
    rw [hc_eq]; ring
  rw [hsplit]
  calc |(w t - c) - cellLegendreProj r n j (fun u ↦ w u - c) t|
      ≤ |w t - c| + |cellLegendreProj r n j (fun u ↦ w u - c) t| := abs_sub _ _
    _ ≤ M * gridStep n + (r : ℝ) ^ 2 * (M * gridStep n) :=
        add_le_add (hlip t ht_cell) (abs_cellLegendreProj_le r hn hlip ht_cell)
    _ = (1 + (r : ℝ) ^ 2) * M * gridStep n := by ring

/-- **Equation (2.14)**: for $r \ge 1$, $n \ge 1$, and bounded measurable $x, v_1, v_2$ on $[0, 1]$
with $|x| \le R$, $|v_i| \le M_i$,
$\|(I - \pi_n)(\mathcal{K}''(x)(v_1, v_2))\|_\infty \le (1 + r^2) C_3(R) M_1 M_2 h$. -/
theorem abs_sub_piecewiseLegendreProj_urysohnDeriv2_le {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (K : GreenUrysohnKernel r) {x v₁ v₂ : ℝ → ℝ} {R M₁ M₂ : ℝ}
    (hx_meas : Measurable x) (hv₁_meas : Measurable v₁) (hv₂_meas : Measurable v₂)
    (hx_bdd : ∀ t ∈ unitIcc, |x t| ≤ R)
    (hv₁_bdd : ∀ t ∈ unitIcc, |v₁ t| ≤ M₁) (hv₂_bdd : ∀ t ∈ unitIcc, |v₂ t| ≤ M₂)
    {t : ℝ} (ht : t ∈ unitIcc) :
    |urysohnDeriv2 K.κ x v₁ v₂ t -
        piecewiseLegendreProj r n (urysohnDeriv2 K.κ x v₁ v₂) t| ≤
      (1 + (r : ℝ) ^ 2) * (K.derivSQBound R * M₁ * M₂) * gridStep n := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (v₁ 0)).trans (hv₁_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg (v₂ 0)).trans (hv₂_bdd 0 ⟨le_rfl, zero_le_one⟩)
  refine abs_sub_piecewiseLegendreProj_le_of_deriv_bound hr hn
    (mul_nonneg (mul_nonneg (K.derivSQBound_nonneg R) hM₁) hM₂)
    (K.continuousOn_urysohnDeriv2 hx_meas hv₁_meas hv₂_meas hx_bdd hv₁_bdd hv₂_bdd)
    (fun s hs ↦ (K.hasDerivAt_urysohnDeriv2 hr hx_meas hv₁_meas hv₂_meas
      hx_bdd hv₁_bdd hv₂_bdd hs).differentiableAt)
    (fun s hs ↦ K.abs_deriv_urysohnDeriv2_le hr hx_meas hv₁_meas hv₂_meas
      hx_bdd hv₁_bdd hv₂_bdd hs) ht

/-- **Equation (2.16)**: for $r \ge 1$, $n \ge 1$, $\phi \in C^r(\mathbb{R})$, and bounded
measurable $v$ on $[0, 1]$ with $|v| \le M_v$,
$\|(I - \pi_n)(\mathcal{K}'(\phi) v)\|_\infty \le (1 + r^2) C_4 M_v h$. -/
theorem abs_sub_piecewiseLegendreProj_urysohnDeriv1_le {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (K : GreenUrysohnKernel r) {phi v : ℝ → ℝ} {Mv : ℝ} (hphi : ContDiff ℝ r phi)
    (hv_meas : Measurable v) (hv_bdd : ∀ t ∈ unitIcc, |v t| ≤ Mv)
    {t : ℝ} (ht : t ∈ unitIcc) :
    |urysohnDeriv1 K.κ phi v t - piecewiseLegendreProj r n (urysohnDeriv1 K.κ phi v) t| ≤
      (1 + (r : ℝ) ^ 2) * ((K.ellStar phi hphi).derivSBound * Mv) * gridStep n := by
  have hMv : 0 ≤ Mv := (abs_nonneg (v 0)).trans (hv_bdd 0 ⟨le_rfl, zero_le_one⟩)
  refine abs_sub_piecewiseLegendreProj_le_of_deriv_bound hr hn
    (mul_nonneg (K.ellStar phi hphi).derivSBound_nonneg hMv)
    ((K.ellStar phi hphi).continuousOn_integral_mul hv_meas hv_bdd)
    (fun s hs ↦
      ((K.ellStar phi hphi).hasDerivAt_integral_mul hr hv_meas hv_bdd hs).differentiableAt)
    (fun s hs ↦ K.abs_deriv_urysohnDeriv1_le hr hphi hv_meas hv_bdd hs) ht

/-! ### 4. Cellwise Green's-Kernel Superconvergence (Chatelin–Lebbar Lemma 9 & Eq. (2.18)) -/

/-- Uniform bound on the $k$-th $t$-partial derivative of the branches of a `GreenKernel2D r`
for $k \le r$. -/
def GreenKernel2D.derivTBound {r : ℕ} (K : GreenKernel2D r) (k : ℕ) : ℝ :=
  max (sSup ((fun p : ℝ × ℝ ↦ |iteratedDeriv k (fun t ↦ K.lower p.1 t) p.2|) '' lowerTri2))
      (sSup ((fun p : ℝ × ℝ ↦ |iteratedDeriv k (fun t ↦ K.upper p.1 t) p.2|) '' upperTri2))

lemma GreenKernel2D.derivTBound_nonneg {r : ℕ} (K : GreenKernel2D r) (k : ℕ) :
    0 ≤ K.derivTBound k := by
  unfold GreenKernel2D.derivTBound
  exact le_max_of_le_left <| Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

/-- Continuity of `(s, t) ↦ iteratedDeriv k (fun τ ↦ F (s, τ)) t` for `F ∈ C^r(ℝ × ℝ, ℝ)` and
`k ≤ r`. -/
private lemma continuous_iteratedDeriv_snd {r k : ℕ} (hkr : k ≤ r) {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ r F) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun t ↦ F (p.1, t)) p.2) := by
  induction k generalizing F r with
  | zero => simpa [iteratedDeriv_zero] using hF.continuous
  | succ k ih =>
    have hr1 : 1 ≤ r := by omega
    have hcd1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast hr1)
    let G : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q (0, 1)
    have hG_cd : ContDiff ℝ (r - 1) G := by
      have hfd : ContDiff ℝ ((r - 1 : ℕ) : ℕ∞) (fderiv ℝ F) := by
        have hle : ((r - 1 : ℕ) : WithTop ℕ∞) + 1 ≤ (r : WithTop ℕ∞) := by
          norm_cast; omega
        exact hF.fderiv_right hle
      exact hfd.clm_apply contDiff_const
    have hderiv_eq : ∀ s : ℝ, deriv (fun t ↦ F (s, t)) = fun t ↦ G (s, t) := fun s ↦ by
      ext t
      have hf := (hcd1.differentiable one_ne_zero (s, t)).hasFDerivAt
      have hp : HasDerivAt (fun z : ℝ ↦ (s, z)) ((0 : ℝ), (1 : ℝ)) t :=
        (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
      exact (hf.comp_hasDerivAt t hp).deriv
    have hcongr : (fun p : ℝ × ℝ ↦ iteratedDeriv (k + 1) (fun t ↦ F (p.1, t)) p.2) =
        fun p : ℝ × ℝ ↦ iteratedDeriv k (fun t ↦ G (p.1, t)) p.2 := by
      ext p; rw [iteratedDeriv_succ', hderiv_eq p.1]
    rw [hcongr]
    exact ih (by omega) hG_cd

/-- On any `UniqueDiffOn` set `s`, `iteratedDerivWithin k f s x = iteratedDeriv k f x` when `f` is
globally `C^k`. -/
private lemma iteratedDerivWithin_eq_iteratedDeriv_of_contDiff {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    ∀ (k : ℕ), ContDiff ℝ k f → ∀ x ∈ s, iteratedDerivWithin k f s x = iteratedDeriv k f x
  | 0, _, _, _ => by simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | k + 1, hf, x, hx => by
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast; omega)
    have hderiv_eq : EqOn (derivWithin f s) (deriv f) s := fun y hy ↦
      (hf1.differentiable one_ne_zero y).hasDerivAt.hasDerivWithinAt.derivWithin (hs y hy)
    have hfk : ContDiff ℝ k (deriv f) := by
      have hf' : ContDiff ℝ ((k : ℕ∞) + 1) f := by exact_mod_cast hf
      exact (contDiff_succ_iff_deriv.mp hf').2.2
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv_eq hx,
      iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hs k hfk x hx, ← iteratedDeriv_succ']

/-- Pointwise bound on `|iteratedDerivWithin k (fun t ↦ K.toFun s t) (cellIcc n j) t|` on a
cell `Δ_{j+1}` not containing `s` in its interior. -/
theorem GreenKernel2D.abs_iteratedDerivWithin_slice_le_of_disjoint {r k n j : ℕ}
    (hkr : k ≤ r) (hn : 0 < n) (hj : j < n) (K : GreenKernel2D r) {s : ℝ} (hs : s ∈ unitIcc)
    (hdisj : gridPt n (j + 1) ≤ s ∨ s ≤ gridPt n j) {t : ℝ} (ht : t ∈ cellIcc n j) :
    |iteratedDerivWithin k (fun τ ↦ K.toFun s τ) (cellIcc n j) t| ≤ K.derivTBound k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : gridPt n j < gridPt n (j + 1) := by
    rw [gridPt, gridPt]; exact div_lt_div_of_pos_right (by push_cast; linarith) hn_pos
  have hud : UniqueDiffOn ℝ (cellIcc n j) := uniqueDiffOn_Icc hlt
  have hsub := cellIcc_subset_unitIcc hj
  rcases hdisj with hle | hge
  · have hlower_cd : ContDiff ℝ k (fun τ ↦ K.lower s τ) :=
      (K.contDiff_lower.of_le (by exact_mod_cast hkr)).comp (contDiff_const.prodMk contDiff_id)
    have hcongr : EqOn (fun τ ↦ K.toFun s τ) (fun τ ↦ K.lower s τ) (cellIcc n j) := fun τ hτ ↦
      K.eq_lower (hsub hτ).1 (hτ.2.trans hle) hs.2
    rw [iteratedDerivWithin_congr hcongr ht,
      iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hud k hlower_cd t ht]
    unfold GreenKernel2D.derivTBound
    refine le_max_of_le_left ?_
    have hcont := continuous_iteratedDeriv_snd hkr K.contDiff_lower
    have hbdd := (isCompact_lowerTri2.image_of_continuousOn hcont.abs.continuousOn).bddAbove
    exact le_csSup hbdd ⟨(s, t), ⟨(hsub ht).1, ht.2.trans hle, hs.2⟩, rfl⟩
  · have hupper_cd : ContDiff ℝ k (fun τ ↦ K.upper s τ) :=
      (K.contDiff_upper.of_le (by exact_mod_cast hkr)).comp (contDiff_const.prodMk contDiff_id)
    have hcongr : EqOn (fun τ ↦ K.toFun s τ) (fun τ ↦ K.upper s τ) (cellIcc n j) := fun τ hτ ↦
      K.eq_upper hs.1 (hge.trans hτ.1) (hsub hτ).2
    rw [iteratedDerivWithin_congr hcongr ht,
      iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hud k hupper_cd t ht]
    unfold GreenKernel2D.derivTBound
    refine le_max_of_le_right ?_
    have hcont := continuous_iteratedDeriv_snd hkr K.contDiff_upper
    have hbdd := (isCompact_upperTri2.image_of_continuousOn hcont.abs.continuousOn).bddAbove
    exact le_csSup hbdd ⟨(s, t), ⟨hs.1, hge.trans ht.1, (hsub ht).2⟩, rfl⟩

/-- **Cellwise $L^2$-orthogonality superconvergence** (Chatelin–Lebbar Lemma 9 on a smooth cell):
if $s \notin (t_j, t_{j+1})$, then for any $k \le r$ and $\phi \in C^r([0, 1])$,
$\bigl|\int_{t_j}^{t_{j+1}} K(s, t) (\phi(t) - \pi_{n, j+1}\phi(t))\,dt\bigr| \le
C(r, k)\, \|D^{(0, k)} K\|_\infty \|\phi^{(r)}\|_\infty\, h^{r + k + 1}$. -/
theorem abs_cell_integral_greenKernel_mul_sub_proj_le_of_disjoint {r k n j : ℕ}
    (hkr : k ≤ r) (hn : 0 < n) (hj : j < n) (K : GreenKernel2D r)
    {phi : ℝ → ℝ} {Mphi : ℝ} (hphi : ContDiffOn ℝ r phi unitIcc)
    (hMphi : ∀ t ∈ unitIcc, |iteratedDerivWithin r phi unitIcc t| ≤ Mphi)
    {s : ℝ} (hs : s ∈ unitIcc) (hdisj : gridPt n (j + 1) ≤ s ∨ s ≤ gridPt n j) :
    |∫ t in gridPt n j..gridPt n (j + 1),
        K.toFun s t * (phi t - cellLegendreProj r n j phi t)| ≤
      (((1 + (r : ℝ) ^ 2) / ((k - 1)! : ℝ)) * K.derivTBound k) *
        (((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mphi) *
        (gridStep n) ^ (r + k + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hMphi_nn : 0 ≤ Mphi := (abs_nonneg _).trans (hMphi 0 ⟨le_rfl, zero_le_one⟩)
  have hsub := cellIcc_subset_unitIcc hj
  have hlt : gridPt n j < gridPt n (j + 1) := by
    rw [gridPt, gridPt]
    exact div_lt_div_of_pos_right (by push_cast; linarith) (Nat.cast_pos.mpr hn)
  have hK_cd : ContDiffOn ℝ k (fun t ↦ K.toFun s t) (cellIcc n j) := by
    rcases hdisj with hle | hge
    · exact (K.contDiffOn_slice_left_of_le hs (gridPt_mem_unitIcc (Nat.le_of_lt hj)).1 hle).of_le
        (by exact_mod_cast hkr)
    · exact (K.contDiffOn_slice_right_of_le hs hge
        (gridPt_mem_unitIcc (Nat.succ_le_of_lt hj)).2).of_le (by exact_mod_cast hkr)
  have horth : ∫ t in gridPt n j..gridPt n (j + 1),
        K.toFun s t * (phi t - cellLegendreProj r n j phi t) =
      ∫ t in gridPt n j..gridPt n (j + 1),
        (K.toFun s t - cellLegendreProj r n j (fun τ ↦ K.toFun s τ) t) *
          (phi t - cellLegendreProj r n j phi t) := by
    rw [integral_cell_eq_scaled hn, integral_cell_eq_scaled hn]
    congr 1
    have hsimp : ∀ (u : ℝ → ℝ) (τ : ℝ),
        cellLegendreProj r n j u (cellMap n j τ) =
          Polynomial.legendreProj r (fun σ ↦ u (cellMap n j σ)) τ := fun u τ ↦ by
      rw [cellLegendreProj_def, cellMap, mul_div_cancel₀ _ hn0, add_sub_cancel_left]
    simp_rw [hsimp]
    let f : ℝ → ℝ := fun τ ↦ K.toFun s (cellMap n j τ)
    let g : ℝ → ℝ := fun τ ↦ phi (cellMap n j τ)
    have hf_int : IntervalIntegrable f volume 0 1 :=
      ((K.continuousOn_slice_right hs).comp
        (((continuous_const.add continuous_id).div_const (n : ℝ)).continuousOn)
        fun _ hτ ↦ cellMap_mem_unitIcc hj hτ).intervalIntegrable_of_Icc zero_le_one
    have hg_int : IntervalIntegrable g volume 0 1 :=
      (hphi.continuousOn.comp
        (((continuous_const.add continuous_id).div_const (n : ℝ)).continuousOn)
        fun _ hτ ↦ cellMap_mem_unitIcc hj hτ).intervalIntegrable_of_Icc zero_le_one
    have hpg_int : IntervalIntegrable (Polynomial.legendreProj r g) volume 0 1 :=
      (Polynomial.continuous_legendreProj r g).intervalIntegrable 0 1
    have hzero : ∫ τ in (0 : ℝ)..1,
        Polynomial.legendreProj r f τ * (g τ - Polynomial.legendreProj r g τ) = 0 := by
      rw [integral_legendreProj_mul r hf_int (hg_int.sub hpg_int)]
      have hzero_p : ∀ τ : ℝ, Polynomial.legendreProj r
          (fun u ↦ g u - Polynomial.legendreProj r g u) τ = 0 := fun τ ↦ by
        rw [legendreProj_sub r hg_int hpg_int, legendreProj_idempotent, sub_self]
      simp_rw [hzero_p, mul_zero, intervalIntegral.integral_zero]
    have hmul1 : IntervalIntegrable (fun τ ↦ f τ * (g τ - Polynomial.legendreProj r g τ))
        volume 0 1 :=
      ((K.continuousOn_slice_right hs).comp
        (((continuous_const.add continuous_id).div_const (n : ℝ)).continuousOn)
        fun _ hτ ↦ cellMap_mem_unitIcc hj hτ).mul
          ((hphi.continuousOn.comp
            (((continuous_const.add continuous_id).div_const (n : ℝ)).continuousOn)
            fun _ hτ ↦ cellMap_mem_unitIcc hj hτ).sub
            (Polynomial.continuous_legendreProj r g).continuousOn)
        |>.intervalIntegrable_of_Icc zero_le_one
    have hmul2 : IntervalIntegrable
        (fun τ ↦ Polynomial.legendreProj r f τ * (g τ - Polynomial.legendreProj r g τ))
        volume 0 1 :=
      ((Polynomial.continuous_legendreProj r f).continuousOn.mul
        ((hphi.continuousOn.comp
          (((continuous_const.add continuous_id).div_const (n : ℝ)).continuousOn)
          fun _ hτ ↦ cellMap_mem_unitIcc hj hτ).sub
          (Polynomial.continuous_legendreProj r g).continuousOn)).intervalIntegrable_of_Icc
        zero_le_one
    change ∫ τ in (0 : ℝ)..1, f τ * (g τ - Polynomial.legendreProj r g τ) =
      ∫ τ in (0 : ℝ)..1, (f τ - Polynomial.legendreProj r f τ) *
        (g τ - Polynomial.legendreProj r g τ)
    rw [show (fun τ ↦ (f τ - Polynomial.legendreProj r f τ) *
          (g τ - Polynomial.legendreProj r g τ)) =
        fun τ ↦ f τ * (g τ - Polynomial.legendreProj r g τ) -
          Polynomial.legendreProj r f τ * (g τ - Polynomial.legendreProj r g τ) by ext τ; ring,
      intervalIntegral.integral_sub hmul1 hmul2, hzero, sub_zero]
  rw [horth]
  set CK : ℝ := ((1 + (r : ℝ) ^ 2) / ((k - 1)! : ℝ)) * K.derivTBound k
  set Cphi : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mphi
  have hCK_nn : 0 ≤ CK := mul_nonneg (by positivity) (K.derivTBound_nonneg k)
  have hCphi_nn : 0 ≤ Cphi := mul_nonneg (by positivity) hMphi_nn
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ (K.toFun s t - cellLegendreProj r n j (fun τ ↦ K.toFun s τ) t) *
      (phi t - cellLegendreProj r n j phi t))
    (a := gridPt n j) (b := gridPt n (j + 1))
    (C := CK * (gridStep n) ^ k * (Cphi * (gridStep n) ^ r)) fun t ht ↦ by
      rw [uIoc_of_le hlt.le] at ht
      have ht' : t ∈ cellIcc n j := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_sub_cellLegendreProj_le_of_contDiffOn hkr hn hK_cd
        (fun u hu ↦ K.abs_iteratedDerivWithin_slice_le_of_disjoint hkr hn hj hs hdisj hu) ht'
      have h2 := abs_sub_cellLegendreProj_le_of_contDiffOn (le_refl r) hn (hphi.mono hsub)
        (fun u hu ↦ by
          rw [iteratedDerivWithin_cellIcc_eq hn hj r hphi hu]
          exact hMphi u (hsub hu)) ht'
      exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCK_nn (pow_nonneg (gridStep_nonneg n) k))
  rw [Real.norm_eq_abs, gridPt_succ_sub, abs_of_nonneg (gridStep_nonneg n)] at hbd
  refine hbd.trans_eq ?_
  rw [show r + k + 1 = k + r + 1 by omega, pow_succ, pow_add]; ring

/-- **Cellwise diagonal bound** on the single cell containing $s$:
for $r \ge 1$, the diagonal cell contributes at most $C h^{r + 2}$. -/
theorem abs_cell_integral_greenKernel_mul_sub_proj_le_diag {r n j : ℕ}
    (hr : 1 ≤ r) (hn : 0 < n) (hj : j < n) (K : GreenKernel2D r)
    {phi : ℝ → ℝ} {Mphi : ℝ} (hphi : ContDiffOn ℝ r phi unitIcc)
    (hMphi : ∀ t ∈ unitIcc, |iteratedDerivWithin r phi unitIcc t| ≤ Mphi)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |∫ t in gridPt n j..gridPt n (j + 1),
        K.toFun s t * (phi t - cellLegendreProj r n j phi t)| ≤
      (K.derivTBound 1) * (((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mphi) *
        (gridStep n) ^ (r + 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hMphi_nn : 0 ≤ Mphi := (abs_nonneg _).trans (hMphi 0 ⟨le_rfl, zero_le_one⟩)
  have hsub := cellIcc_subset_unitIcc hj
  have hlt : gridPt n j < gridPt n (j + 1) := by
    rw [gridPt, gridPt]
    exact div_lt_div_of_pos_right (by push_cast; linarith) (Nat.cast_pos.mpr hn)
  set c : ℝ := K.toFun s (gridPt n j)
  have horth_c : ∫ t in gridPt n j..gridPt n (j + 1),
      c * (phi t - cellLegendreProj r n j phi t) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_cell_eq_scaled hn]
    have hsimp : ∀ τ : ℝ, cellLegendreProj r n j phi (cellMap n j τ) =
        Polynomial.legendreProj r (fun σ ↦ phi (cellMap n j σ)) τ := fun τ ↦ by
      rw [cellLegendreProj_def, cellMap, mul_div_cancel₀ _ hn0, add_sub_cancel_left]
    simp_rw [hsimp]
    have hg_int : IntervalIntegrable (fun τ ↦ phi (cellMap n j τ)) volume 0 1 :=
      (hphi.continuousOn.comp
        (((continuous_const.add continuous_id).div_const (n : ℝ)).continuousOn)
        fun _ hτ ↦ cellMap_mem_unitIcc hj hτ).intervalIntegrable_of_Icc zero_le_one
    have hdeg1 : ((1 : Polynomial ℝ)).degree < (r : WithBot ℕ) := by
      rw [Polynomial.degree_one]; exact_mod_cast hr
    have h1 := Polynomial.integral_sub_legendreProj_mul_eval hg_int hdeg1
    simp only [Polynomial.eval_one, mul_one] at h1
    rw [h1, mul_zero, mul_zero]
  have hint_sub : IntervalIntegrable
      (fun t ↦ (K.toFun s t - c) * (phi t - cellLegendreProj r n j phi t))
      volume (gridPt n j) (gridPt n (j + 1)) :=
    (((K.continuousOn_slice_right hs).mono hsub).sub continuousOn_const).mul
      ((hphi.continuousOn.mono hsub).sub
        ((Polynomial.continuous_legendreProj r _).comp
          ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn)
      |>.intervalIntegrable_of_Icc hlt.le
  have hint_c : IntervalIntegrable (fun t ↦ c * (phi t - cellLegendreProj r n j phi t))
      volume (gridPt n j) (gridPt n (j + 1)) :=
    (continuousOn_const.mul ((hphi.continuousOn.mono hsub).sub
      ((Polynomial.continuous_legendreProj r _).comp
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn))
      |>.intervalIntegrable_of_Icc hlt.le
  have hrewrite : ∫ t in gridPt n j..gridPt n (j + 1),
        K.toFun s t * (phi t - cellLegendreProj r n j phi t) =
      ∫ t in gridPt n j..gridPt n (j + 1),
        (K.toFun s t - c) * (phi t - cellLegendreProj r n j phi t) := by
    have heq : (fun t ↦ K.toFun s t * (phi t - cellLegendreProj r n j phi t)) =
        fun t ↦ (K.toFun s t - c) * (phi t - cellLegendreProj r n j phi t) +
          c * (phi t - cellLegendreProj r n j phi t) := by ext t; ring
    rw [heq, intervalIntegral.integral_add hint_sub hint_c, horth_c, add_zero]
  have hlip_half_l : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ s →
      |K.toFun s v - K.toFun s u| ≤ K.derivTBound 1 * (v - u) := by
    intro u v hu huv hvs
    rw [K.eq_lower hu (huv.trans hvs) hs.2, K.eq_lower (hu.trans huv) hvs hs.2]
    have hcd1 : ContDiff ℝ 1 (fun τ ↦ K.lower s τ) :=
      (K.contDiff_lower.of_le (by exact_mod_cast hr)).comp (contDiff_const.prodMk contDiff_id)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc u v)
      (f := fun τ ↦ K.lower s τ) (f' := fun τ ↦ deriv (fun z ↦ K.lower s z) τ)
      (C := K.derivTBound 1)
      (fun τ _ ↦ (hcd1.differentiable one_ne_zero τ).hasDerivAt.hasDerivWithinAt)
      (fun τ hτ ↦ by
        rw [Real.norm_eq_abs, ← iteratedDeriv_one]
        unfold GreenKernel2D.derivTBound
        refine le_max_of_le_left ?_
        have hcont := continuous_iteratedDeriv_snd hr K.contDiff_lower
        have hbdd := (isCompact_lowerTri2.image_of_continuousOn hcont.abs.continuousOn).bddAbove
        exact le_csSup hbdd ⟨(s, τ), ⟨hu.trans hτ.1, hτ.2.trans hvs, hs.2⟩, rfl⟩)
      (convex_Icc u v) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hmv
    exact hmv
  have hlip_half_r : ∀ u v : ℝ, s ≤ u → u ≤ v → v ≤ 1 →
      |K.toFun s v - K.toFun s u| ≤ K.derivTBound 1 * (v - u) := by
    intro u v hsu huv hv1
    rw [K.eq_upper hs.1 hsu (huv.trans hv1), K.eq_upper hs.1 (hsu.trans huv) hv1]
    have hcd1 : ContDiff ℝ 1 (fun τ ↦ K.upper s τ) :=
      (K.contDiff_upper.of_le (by exact_mod_cast hr)).comp (contDiff_const.prodMk contDiff_id)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc u v)
      (f := fun τ ↦ K.upper s τ) (f' := fun τ ↦ deriv (fun z ↦ K.upper s z) τ)
      (C := K.derivTBound 1)
      (fun τ _ ↦ (hcd1.differentiable one_ne_zero τ).hasDerivAt.hasDerivWithinAt)
      (fun τ hτ ↦ by
        rw [Real.norm_eq_abs, ← iteratedDeriv_one]
        unfold GreenKernel2D.derivTBound
        refine le_max_of_le_right ?_
        have hcont := continuous_iteratedDeriv_snd hr K.contDiff_upper
        have hbdd := (isCompact_upperTri2.image_of_continuousOn hcont.abs.continuousOn).bddAbove
        exact le_csSup hbdd ⟨(s, τ), ⟨hs.1, hsu.trans hτ.1, hτ.2.trans hv1⟩, rfl⟩)
      (convex_Icc u v) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hmv
    exact hmv
  have hlip : ∀ u v : ℝ, u ∈ unitIcc → v ∈ unitIcc → u ≤ v →
      |K.toFun s v - K.toFun s u| ≤ K.derivTBound 1 * (v - u) := by
    intro u v hu hv huv
    rcases le_total v s with hvs | hsv
    · exact hlip_half_l u v hu.1 huv hvs
    · rcases le_total s u with hsu | hus
      · exact hlip_half_r u v hsu huv hv.2
      · have h1 := hlip_half_l u s hu.1 hus le_rfl
        have h2 := hlip_half_r s v le_rfl hsv hv.2
        have htri : |K.toFun s v - K.toFun s u| ≤
            |K.toFun s v - K.toFun s s| + |K.toFun s s - K.toFun s u| := abs_sub_le _ _ _
        linarith
  rw [hrewrite]
  set Cphi : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mphi
  have hCphi_nn : 0 ≤ Cphi := mul_nonneg (by positivity) hMphi_nn
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ (K.toFun s t - c) * (phi t - cellLegendreProj r n j phi t))
    (a := gridPt n j) (b := gridPt n (j + 1))
    (C := (K.derivTBound 1 * gridStep n) * (Cphi * (gridStep n) ^ r)) fun t ht ↦ by
      rw [uIoc_of_le hlt.le] at ht
      have ht' : t ∈ cellIcc n j := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |K.toFun s t - c| ≤ K.derivTBound 1 * gridStep n := by
        have hl := hlip (gridPt n j) t (gridPt_mem_unitIcc (Nat.le_of_lt hj)) (hsub ht') ht'.1
        have hdiff : t - gridPt n j ≤ gridStep n := by rw [← gridPt_succ_sub n j]; linarith [ht'.2]
        exact hl.trans (mul_le_mul_of_nonneg_left hdiff (K.derivTBound_nonneg 1))
      have h2 := abs_sub_cellLegendreProj_le_of_contDiffOn (le_refl r) hn (hphi.mono hsub)
        (fun u hu ↦ by
          rw [iteratedDerivWithin_cellIcc_eq hn hj r hphi hu]
          exact hMphi u (hsub hu)) ht'
      exact mul_le_mul h1 h2 (abs_nonneg _)
        (mul_nonneg (K.derivTBound_nonneg 1) (gridStep_nonneg n))
  rw [Real.norm_eq_abs, gridPt_succ_sub, abs_of_nonneg (gridStep_nonneg n)] at hbd
  refine hbd.trans_eq ?_
  rw [pow_succ, pow_succ]; ring

/-- **Equation (2.17) / Chatelin–Lebbar Lemma 9**: for a Green's kernel $K$ of order $r \ge 1$ and
$\phi \in C^r([0, 1])$,
- for $r = 1$: $\|K (I - \pi_n)\phi\|_\infty \le C h^2$,
- for $r \ge 2$: $\|K (I - \pi_n)\phi\|_\infty \le C h^{r + 2}$. -/
theorem abs_integral_greenKernel_mul_sub_proj_le {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (K : GreenKernel2D r) {phi : ℝ → ℝ} {Mphi : ℝ} (hphi : ContDiffOn ℝ r phi unitIcc)
    (hMphi : ∀ t ∈ unitIcc, |iteratedDerivWithin r phi unitIcc t| ≤ Mphi)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |∫ t in (0 : ℝ)..1, K.toFun s t * (phi t - piecewiseLegendreProj r n phi t)| ≤
      (((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mphi) *
        ((((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * K.derivTBound r) * (gridStep n) ^ (2 * r) +
          K.derivTBound 1 * (gridStep n) ^ (r + 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hMphi_nn : 0 ≤ Mphi := (abs_nonneg _).trans (hMphi 0 ⟨le_rfl, zero_le_one⟩)
  set Cphi : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * Mphi
  have hCphi_nn : 0 ≤ Cphi := mul_nonneg (by positivity) hMphi_nn
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.image_of_continuousOn hphi.continuousOn.abs).bddAbove
  have hM0_nn : 0 ≤ M0 := (abs_nonneg _).trans (hM0 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hphi_bdd : ∀ t ∈ unitIcc, |phi t| ≤ M0 := fun t ht ↦ hM0 ⟨t, ht, rfl⟩
  have hint : IntervalIntegrable
      (fun t ↦ K.toFun s t * (phi t - piecewiseLegendreProj r n phi t)) volume 0 1 := by
    refine intervalIntegrable_of_aestronglyMeasurable_bounded
      (M := K.supBound * ((1 + (r : ℝ) ^ 2) * M0)) ?_ fun t ht ↦ ?_
    · have hK_ae : AEStronglyMeasurable (fun t ↦ K.toFun s t) (volume.restrict (uIoc (0 : ℝ) 1)) :=
        ((K.continuousOn_slice_right hs).aestronglyMeasurable measurableSet_Icc).mono_set
          (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
      have hphi_ae : AEStronglyMeasurable phi (volume.restrict (uIoc (0 : ℝ) 1)) :=
        (hphi.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
          (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
      exact hK_ae.mul (hphi_ae.sub (measurable_piecewiseLegendreProj r n phi).aestronglyMeasurable)
    · rw [uIcc_of_le zero_le_one] at ht; rw [abs_mul]
      refine mul_le_mul (K.abs_toFun_le_supBound hs ht) ?_ (abs_nonneg _) K.supBound_nonneg
      exact (abs_sub _ _).trans (by
        have := hphi_bdd t ht
        have := abs_piecewiseLegendreProj_le r n hphi_bdd ht
        linarith)
  rw [integral_unit_eq_sum_cells hn hint]
  set k₀ : ℕ := cellIdx n s
  have hk₀_lt : k₀ < n := cellIdx_lt hn s
  have hs_cell : s ∈ cellIcc n k₀ := mem_cellIcc_cellIdx hn hs
  have hcell_eq : ∀ j ∈ Finset.range n,
      ∫ t in gridPt n j..gridPt n (j + 1),
        K.toFun s t * (phi t - piecewiseLegendreProj r n phi t) =
      ∫ t in gridPt n j..gridPt n (j + 1),
        K.toFun s t * (phi t - cellLegendreProj r n j phi t) := fun j hj ↦ by
    have hj_lt := Finset.mem_range.mp hj
    exact intervalIntegral.integral_congr_Ioo_of_le (gridPt_mono n (Nat.le_succ j)) fun t ht ↦ by
      rw [piecewiseLegendreProj_eq_cell_on_Ioo hj_lt phi ht]
  rw [Finset.sum_congr rfl hcell_eq]
  set CK : ℝ := ((1 + (r : ℝ) ^ 2) / ((r - 1)! : ℝ)) * K.derivTBound r
  have hCK_nn : 0 ≤ CK := mul_nonneg (by positivity) (K.derivTBound_nonneg r)
  have hterm : ∀ j ∈ Finset.range n,
      |∫ t in gridPt n j..gridPt n (j + 1),
        K.toFun s t * (phi t - cellLegendreProj r n j phi t)| ≤
      (if j = k₀ then K.derivTBound 1 * Cphi * (gridStep n) ^ (r + 2) else 0) +
        CK * Cphi * (gridStep n) ^ (2 * r + 1) := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    split_ifs with hjk
    · have hb := abs_cell_integral_greenKernel_mul_sub_proj_le_diag hr hn hj_lt K hphi hMphi hs
      have hnn : 0 ≤ CK * Cphi * (gridStep n) ^ (2 * r + 1) :=
        mul_nonneg (mul_nonneg hCK_nn hCphi_nn) (pow_nonneg (gridStep_nonneg n) _)
      linarith
    · rw [zero_add]
      have hdisj : gridPt n (j + 1) ≤ s ∨ s ≤ gridPt n j := by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact Or.inl ((gridPt_mono n (Nat.succ_le_of_lt hlt)).trans hs_cell.1)
        · exact Or.inr (hs_cell.2.trans (gridPt_mono n (Nat.succ_le_of_lt hgt)))
      have hb := abs_cell_integral_greenKernel_mul_sub_proj_le_of_disjoint
        (le_refl r) hn hj_lt K hphi hMphi hs hdisj
      simpa only [show r + r + 1 = 2 * r + 1 by omega] using hb
  calc |∑ j ∈ Finset.range n, ∫ t in gridPt n j..gridPt n (j + 1),
        K.toFun s t * (phi t - cellLegendreProj r n j phi t)|
      ≤ ∑ j ∈ Finset.range n, |∫ t in gridPt n j..gridPt n (j + 1),
        K.toFun s t * (phi t - cellLegendreProj r n j phi t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n,
        ((if j = k₀ then K.derivTBound 1 * Cphi * (gridStep n) ^ (r + 2) else 0) +
          CK * Cphi * (gridStep n) ^ (2 * r + 1)) := Finset.sum_le_sum hterm
    _ = K.derivTBound 1 * Cphi * (gridStep n) ^ (r + 2) +
        (∑ _j ∈ Finset.range n, CK * Cphi * (gridStep n) ^ (2 * r + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) k₀,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hk₀_lt) h]
    _ = Cphi * (CK * (gridStep n) ^ (2 * r) + K.derivTBound 1 * (gridStep n) ^ (r + 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ (gridStep n) (2 * r)]
          have hstep : (n : ℝ) * gridStep n = 1 := by
            rw [gridStep_def]; exact mul_one_div_cancel hn0
          calc K.derivTBound 1 * Cphi * gridStep n ^ (r + 2) +
                (n : ℝ) * (CK * Cphi * (gridStep n ^ (2 * r) * gridStep n))
              = K.derivTBound 1 * Cphi * gridStep n ^ (r + 2) +
                ((n : ℝ) * gridStep n) * (CK * Cphi * gridStep n ^ (2 * r)) := by ring
            _ = Cphi * (CK * gridStep n ^ (2 * r) + K.derivTBound 1 * gridStep n ^ (r + 2)) := by
                rw [hstep]; ring

end Papers.arxiv_2012_08879
