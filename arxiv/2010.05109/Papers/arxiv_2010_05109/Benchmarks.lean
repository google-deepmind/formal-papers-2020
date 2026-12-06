module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Xuping Tian, "AEGD: Adaptive
   Gradient Descent with Energy", arXiv:2010.05109, https://arxiv.org/abs/2010.05109. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05109.ElementwiseAEGD
public import Papers.arxiv_2010_05109.GlobalAEGD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Benchmark Problems, K-Means Formulation, and Intended-Domain Witnesses

Formalization of the concrete optimization benchmarks, clustering formulation, and intended-domain
non-vacuity and sharpness witnesses for Adaptive Gradient Descent with Energy (AEGD), proved in
standard Lean axioms.

## Main declarations

* Bounded-gradient stationary-hit witnesses: `cosineScalarBenchmark`, `cosineScalarGlobalEta`,
  `cosineScalarBenchmark_globalAEGD_stationary_hit`, `cosineBenchmark`, `cosineBenchmarkInit`,
  `cosineBenchmarkElemEta`, `cosineBenchmark_elemAEGD_stationary_hit`.
* Non-convex Polyak–Łojasiewicz witness (`TauCeti.plNonconvexWitness`):
  `hasGradientAt_plNonconvexWitness`, `gradient_plNonconvexWitness`,
  `hasLipschitzGrad_plNonconvexWitness`, `globalAEGDStepSize_plNonconvexWitness_le`,
  `plNonconvexWitness_globalAEGD_convergence`.
* 100D ill-conditioned quadratic benchmark: `quadBenchmarkWeight`, `quadBenchmark`,
  `quadBenchmarkInit`, `quadBenchmark_eq_even_add_odd`, `strongConvexOn_quadBenchmark`,
  `convexOn_quadBenchmark`, `hasLipschitzGrad_quadBenchmark`,
  `not_strongConvexOn_quadBenchmark_of_gt`, `not_hasLipschitzGrad_quadBenchmark_of_lt`,
  `quadBenchmark_globalAEGD_strongConvex_rate`, `quadBenchmark_globalAEGD_convex_rate`,
  `quadBenchmark_elemAEGD_convex_rate`, `quadBenchmark_elemAEGD_separable_strongConvex_rate`,
  `quadBenchmark_elemAEGD_strongConvex_rate`.
* 2D Rosenbrock benchmark: `rosenbrock`, `rosenbrockMin`, `rosenbrockInit`,
  `hasGradientAt_rosenbrock`, `differentiable_rosenbrock`, `rosenbrock_eq_zero_iff`,
  `gradient_rosenbrock_eq_zero_iff`, `not_convexOn_rosenbrock`,
  `not_exists_hasLipschitzGrad_rosenbrock`, `exists_lipschitzOnWith_gradient_rosenbrock_closedBall`,
  `locallyLipschitz_gradient_rosenbrock`, `rosenbrock_globalAEGD_unconditional`,
  `rosenbrock_elemAEGD_unconditional`.
* K-means quantization loss and Bottou–Bengio pseudo-gradient: `KMeansSpace`, `kmeansLoss`,
  `kmeansAssignedLoss`, `kmeansPseudoGrad`, `kmeansLoss_le_kmeansAssignedLoss`,
  `kmeansLoss_eq_kmeansAssignedLoss`, `hasGradientAt_kmeansAssignedLoss`,
  `kmeansLoss_eventuallyEq_of_strict_nearest`, `hasGradientAt_kmeansLoss_of_strict_nearest`,
  `gradient_kmeansLoss_of_strict_nearest`.

## Source correspondence

From `AEGD_article_revised.tex` (`arXiv:2010.05109`):

* Bounded-gradient stationary-hit witnesses for (i)–(ii), , and
   (Sections 3.1, 3.3, and 3.4).
* Section 3.2 non-convex Polyak–Łojasiewicz example `x^2 + 3 \sin^2(x)`.
* Section 5.1 performance testing problems: 100D quadratic  from `(1, 1, ..., 1)`
  and 2D Rosenbrock  from `(-3, -4)`.
* Section 5.2 and Appendix B.1 k-means clustering objective  and pseudo-gradient
  .

## Formalization Notes

* Bounded-gradient non-strict energy monotonicity ((i)–(ii), , and
  ): the separable objective `f(θ) = ∑_i (1 - \cos θ_i)` is `1`-smooth, bounded
  below by `0` (`0 < f(θ) + 1`), and has globally bounded gradient `‖∇f(θ)‖ ≤ \sqrt{n}`. From the
  non-stationary initial point `θ_0 = (π / 2, ..., π / 2)` (`∂_i f(θ_0) = 1` for every `i`), an
  explicit positive step size `η > 0` lands at `θ_1 = 0` in one step, so `r_2 = r_1 = r^*` in
  global AEGD and `r_{2,i} = r_{1,i} = r_i^*` in element-wise AEGD while the strict positivity
  lower bounds `g(θ^*)(1 - η / τ) < r^*` and `g(θ^*)(1 - η / \tilde τ) < r_i^*` continue to hold.
* Local vs. global `L`-smoothness of the 2D Rosenbrock function: Section
  5.1 describes `f(x_1, x_2) = (1 - x_1)^2 + 100 (x_2 - x_1^2)^2` parenthetically as non-convex
  and `L`-smooth. Because `f` is quartic along `(t, 0)`, `∇f` is not globally Lipschitz on `ℝ^2`
  (`¬ ∃ L, HasLipschitzGrad L rosenbrock (gradient rosenbrock)`), though `∇f` is locally Lipschitz
  on `ℝ^2` (hence Lipschitz on every compact ball `Metric.closedBall 0 R`), and AEGD's energy
  stability and `O(1 / k)` mean-square gradient bounds hold unconditionally without global
  `L`-smoothness.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2010_05109

/-! ### Private Calculus Helpers on `ℝ` and `EuclideanSpace ℝ (Fin n)` -/

private lemma hasGradientAt_of_hasDerivAt_real {f : ℝ → ℝ} {f' t : ℝ} (hd : HasDerivAt f f' t) :
    HasGradientAt f f' t := by
  have heq : innerSL ℝ f' = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f' :=
    ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
  exact PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (heq ▸ hd.hasFDerivAt)

private lemma hasGradientAt_separable_euclidean {n : ℕ} {φ φ' : Fin n → ℝ → ℝ}
    (hd : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t) (θ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, φ i (x i))
      (WithLp.toLp 2 (fun i : Fin n ↦ φ' i (θ i))) θ := by
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, φ i (x i))
      (∑ i : Fin n, (φ' i (θ i)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) θ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    refine ((hd i (θ i)).hasFDerivAt.comp θ
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply]
  change φ' i (θ i) * v i = ⟪φ' i (θ i), v i⟫
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-! ### Part 1: Bounded-Gradient Stationary-Hit Witnesses -/

section BoundedGradientCounterexample

/-- Scalar bounded-gradient smooth objective `t ↦ 1 - \cos t` on `ℝ`. -/
def cosineScalarBenchmark (t : ℝ) : ℝ := 1 - Real.cos t

/-- Definitional formula for `cosineScalarBenchmark`. -/
theorem cosineScalarBenchmark_def (t : ℝ) : cosineScalarBenchmark t = 1 - Real.cos t := rfl

/-- Value of `cosineScalarBenchmark` at `0` is `0`. -/
@[simp, grind =]
theorem cosineScalarBenchmark_zero : cosineScalarBenchmark 0 = 0 := by
  simp [cosineScalarBenchmark_def]

/-- Exact gradient `∇cosineScalarBenchmark t = \sin t` on `ℝ`. -/
theorem hasGradientAt_cosineScalarBenchmark (t : ℝ) :
    HasGradientAt cosineScalarBenchmark (Real.sin t) t := by
  have hd := (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t)
  rw [zero_sub, neg_neg] at hd
  exact hasGradientAt_of_hasDerivAt_real hd

/-- Gradient formula `gradient cosineScalarBenchmark t = \sin t`. -/
@[simp, grind =]
theorem gradient_cosineScalarBenchmark (t : ℝ) :
    gradient cosineScalarBenchmark t = Real.sin t :=
  (hasGradientAt_cosineScalarBenchmark t).gradient

/-- `cosineScalarBenchmark` has `1`-Lipschitz gradient on `ℝ`. -/
theorem hasLipschitzGrad_cosineScalarBenchmark :
    TauCeti.HasLipschitzGrad 1 cosineScalarBenchmark (gradient cosineScalarBenchmark) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦
    PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (gradient_cosineScalarBenchmark x ▸ hasGradientAt_cosineScalarBenchmark x), fun x y ↦ ?_⟩
  simp only [gradient_cosineScalarBenchmark, Real.norm_eq_abs, one_mul]
  exact Real.abs_sin_sub_sin_le x y

/-- Global minimum bound `cosineScalarBenchmark 0 ≤ cosineScalarBenchmark t`. -/
theorem cosineScalarBenchmark_zero_le (t : ℝ) :
    cosineScalarBenchmark 0 ≤ cosineScalarBenchmark t := by
  rw [cosineScalarBenchmark_zero, cosineScalarBenchmark_def]; linarith [Real.cos_le_one t]

/-- Strict positivity `0 < cosineScalarBenchmark t + 1` for all `t : ℝ`. -/
theorem cosineScalarBenchmark_add_one_pos (t : ℝ) : 0 < cosineScalarBenchmark t + 1 := by
  linarith [cosineScalarBenchmark_zero_le t, cosineScalarBenchmark_zero]

/-- Global gradient norm bound `‖gradient cosineScalarBenchmark t‖ ≤ 1`. -/
theorem norm_gradient_cosineScalarBenchmark_le (t : ℝ) :
    ‖gradient cosineScalarBenchmark t‖ ≤ 1 := by
  rw [gradient_cosineScalarBenchmark, Real.norm_eq_abs]; exact Real.abs_sin_le_one t

/-- Positive global AEGD step size `4 π / (8 - π)` hitting `0` in one step from `π / 2` on
`cosineScalarBenchmark` with `c = 1`. -/
def cosineScalarGlobalEta : ℝ := 4 * Real.pi / (8 - Real.pi)

/-- Definitional formula for `cosineScalarGlobalEta`. -/
theorem cosineScalarGlobalEta_def : cosineScalarGlobalEta = 4 * Real.pi / (8 - Real.pi) := rfl

/-- Strict positivity of `cosineScalarGlobalEta`. -/
theorem cosineScalarGlobalEta_pos : 0 < cosineScalarGlobalEta := by
  rw [cosineScalarGlobalEta_def]
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith [Real.pi_lt_four])

/-- Bounded-gradient global AEGD stationary-hit witness: `cosineScalarBenchmark` satisfies every
hypothesis of the limiting-energy threshold inequality (`L = 1`, `G_∞ = 1`, `c = 1`), starts at a
non-stationary point `θ₀ = π / 2`, hits `θ₁ = 0` in one step under `η = 4 π / (8 - π) > 0`, and
has constant energy `r_2 = r_1 = r^*` thereafter. -/
theorem cosineScalarBenchmark_globalAEGD_stationary_hit :
    let f := cosineScalarBenchmark
    let η := cosineScalarGlobalEta
    let θ₀ : ℝ := Real.pi / 2
    TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      (∀ θ : ℝ, f 0 ≤ f θ) ∧
      0 < f 0 + 1 ∧
      (∀ θ : ℝ, ‖gradient f θ‖ ≤ 1) ∧
      0 < η ∧
      gradient f θ₀ ≠ 0 ∧
      globalAEGDIter f 1 η θ₀ 1 = 0 ∧
      globalAEGDEnergy f 1 η θ₀ 2 = globalAEGDEnergy f 1 η θ₀ 1 ∧
      globalAEGDEnergyLim f 1 η θ₀ = globalAEGDEnergy f 1 η θ₀ 1 ∧
      energyRoot f 1 0 *
          (1 - η / globalAEGDTau 1 1 (energyRoot f 1 0) (energyRoot f 1 θ₀)) <
        globalAEGDEnergyLim f 1 η θ₀ := by
  intro f η θ₀
  have hf_diff : Differentiable ℝ f :=
    fun t ↦ (hasGradientAt_cosineScalarBenchmark t).differentiableAt
  have hg_pi2 : energyRoot f 1 θ₀ = Real.sqrt 2 := by
    rw [energyRoot_def]
    change Real.sqrt (1 - Real.cos (Real.pi / 2) + 1) = Real.sqrt 2
    rw [Real.cos_pi_div_two]; norm_num
  have hgrad_g_pi2 : gradient (energyRoot f 1) θ₀ = (2 * Real.sqrt 2)⁻¹ := by
    rw [gradient_energyRoot_eq (hf_diff θ₀) (cosineScalarBenchmark_add_one_pos θ₀),
      gradient_cosineScalarBenchmark, Real.sin_pi_div_two, hg_pi2, smul_eq_mul, mul_one]
  have hgrad_g_zero : gradient (energyRoot f 1) 0 = 0 := by
    rw [gradient_energyRoot_eq (hf_diff 0) (cosineScalarBenchmark_add_one_pos 0),
      gradient_cosineScalarBenchmark, Real.sin_zero, smul_zero]
  set D : ℝ := 8 - Real.pi
  have hden_pos : 0 < D := by dsimp only [D]; linarith [Real.pi_lt_four]
  have hden_ne : D ≠ 0 := hden_pos.ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hr1 : globalAEGDEnergy f 1 η θ₀ 1 = Real.sqrt 2 * D / 8 := by
    rw [globalAEGDEnergy_succ, globalAEGDEnergy_zero, globalAEGDIter_zero, hg_pi2, hgrad_g_pi2]
    have hnorm_sq : ‖(2 * Real.sqrt 2)⁻¹‖ ^ 2 = (1 / 8 : ℝ) := by
      rw [Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, Real.sq_sqrt two_pos.le]; norm_num
    have hden1 : 1 + 2 * η * (1 / 8 : ℝ) = 8 / D := by
      dsimp only [η]; rw [cosineScalarGlobalEta_def]
      change 1 + 2 * (4 * Real.pi / D) * (1 / 8) = 8 / D; field_simp; dsimp only [D]; ring
    rw [hnorm_sq, hden1]; field_simp
  have hθ1 : globalAEGDIter f 1 η θ₀ 1 = 0 := by
    rw [globalAEGDIter_succ, globalAEGDIter_zero, hr1, hgrad_g_pi2, smul_eq_mul]
    dsimp only [η]; rw [cosineScalarGlobalEta_def]
    change Real.pi / 2 - 2 * (4 * Real.pi / D) * (Real.sqrt 2 * D / 8) * (2 * Real.sqrt 2)⁻¹ = 0
    field_simp; ring
  have htail : ∀ m : ℕ, globalAEGDIter f 1 η θ₀ (1 + m) = 0 ∧
      globalAEGDEnergy f 1 η θ₀ (1 + m) = globalAEGDEnergy f 1 η θ₀ 1 := fun m ↦ by
    induction m with
    | zero => exact ⟨hθ1, rfl⟩
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [← Nat.add_assoc, globalAEGDIter_succ, ih.1, hgrad_g_zero, smul_zero, sub_zero]
      · rw [← Nat.add_assoc, globalAEGDEnergy_succ, ih.1, hgrad_g_zero, norm_zero,
          zero_pow two_ne_zero, mul_zero, add_zero, div_one, ih.2]
  have hlim : globalAEGDEnergyLim f 1 η θ₀ = globalAEGDEnergy f 1 η θ₀ 1 := by
    have ht0 : Tendsto (fun m ↦ globalAEGDEnergy f 1 η θ₀ (1 + m)) atTop
        (𝓝 (globalAEGDEnergyLim f 1 η θ₀)) := by
      convert (tendsto_globalAEGDEnergyLim f 1 cosineScalarGlobalEta_pos.le θ₀).comp
        (tendsto_add_atTop_nat 1) using 1
      ext m; dsimp only [Function.comp_def]; rw [Nat.add_comm]
    exact (tendsto_const_nhds_iff.mp (ht0.congr fun m ↦ (htail m).2)).symm
  refine ⟨hasLipschitzGrad_cosineScalarBenchmark, cosineScalarBenchmark_zero_le,
    cosineScalarBenchmark_add_one_pos 0, norm_gradient_cosineScalarBenchmark_le,
    cosineScalarGlobalEta_pos, ?_, hθ1, (htail 1).2, hlim,
    globalAEGDTau_lt_energyLim hasLipschitzGrad_cosineScalarBenchmark
      cosineScalarBenchmark_zero_le (cosineScalarBenchmark_add_one_pos 0)
      norm_gradient_cosineScalarBenchmark_le (Or.inl one_pos) cosineScalarGlobalEta_pos⟩
  change gradient cosineScalarBenchmark (Real.pi / 2) ≠ 0
  rw [gradient_cosineScalarBenchmark, Real.sin_pi_div_two]
  exact one_ne_zero

/-- Separable `n`-dimensional bounded-gradient smooth objective
`f(θ) = ∑_{i=0}^{n-1} (1 - \cos θ_i)` on `EuclideanSpace ℝ (Fin n)`. -/
def cosineBenchmark {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (1 - Real.cos (θ i))

/-- Definitional formula for `cosineBenchmark`. -/
theorem cosineBenchmark_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    cosineBenchmark θ = ∑ i : Fin n, (1 - Real.cos (θ i)) := rfl

/-- Value of `cosineBenchmark` at `0` is `0`. -/
@[simp, grind =]
theorem cosineBenchmark_zero {n : ℕ} : cosineBenchmark (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [cosineBenchmark_def]

/-- Exact gradient `(∇cosineBenchmark θ)_i = \sin(θ_i)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasGradientAt_cosineBenchmark {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt cosineBenchmark (WithLp.toLp 2 (fun i : Fin n ↦ Real.sin (θ i))) θ := by
  change HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (1 - Real.cos (x i))) _ θ
  exact hasGradientAt_separable_euclidean (φ := fun _ t ↦ 1 - Real.cos t)
    (fun _ t ↦ by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t)) θ

/-- Vector formula for `gradient cosineBenchmark`. -/
theorem gradient_cosineBenchmark {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    gradient cosineBenchmark θ = WithLp.toLp 2 (fun i : Fin n ↦ Real.sin (θ i)) :=
  (hasGradientAt_cosineBenchmark θ).gradient

/-- Coordinatewise gradient formula `gradient cosineBenchmark θ i = \sin(θ_i)`. -/
@[simp, grind =]
theorem gradient_cosineBenchmark_apply {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient cosineBenchmark θ i = Real.sin (θ i) := by
  rw [gradient_cosineBenchmark, PiLp.toLp_apply]

/-- `cosineBenchmark` has `1`-Lipschitz gradient on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasLipschitzGrad_cosineBenchmark {n : ℕ} :
    TauCeti.HasLipschitzGrad 1 (cosineBenchmark (n := n)) (gradient cosineBenchmark) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one,
    fun x ↦ (gradient_cosineBenchmark x ▸ hasGradientAt_cosineBenchmark x).hasFDerivAt,
    fun x y ↦ ?_⟩
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, gradient_cosineBenchmark_apply]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x i) (y i)) 2

/-- Global minimum bound `cosineBenchmark 0 ≤ cosineBenchmark θ` for all `θ`. -/
theorem cosineBenchmark_zero_le {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    cosineBenchmark (0 : EuclideanSpace ℝ (Fin n)) ≤ cosineBenchmark θ := by
  rw [cosineBenchmark_zero, cosineBenchmark_def]
  exact Finset.sum_nonneg fun i _ ↦ by linarith [Real.cos_le_one (θ i)]

/-- Strict positivity `0 < cosineBenchmark θ + 1` (`c = 1`) for all `θ`. -/
theorem cosineBenchmark_add_one_pos {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    0 < cosineBenchmark θ + 1 := by
  linarith [cosineBenchmark_zero_le θ, cosineBenchmark_zero (n := n)]

/-- Global bounded-gradient inequality `‖gradient cosineBenchmark θ‖ ≤ \sqrt{n}`. -/
theorem norm_gradient_cosineBenchmark_le {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    ‖gradient cosineBenchmark θ‖ ≤ Real.sqrt n := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n),
    EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i : Fin n, gradient cosineBenchmark θ i ^ 2
        = ∑ i : Fin n, Real.sin (θ i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [gradient_cosineBenchmark_apply]
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.sin_sq_le_one (θ i)
    _ = n := by simp

/-- Non-stationary initial vector `(π / 2, ..., π / 2)` for `cosineBenchmark`. -/
def cosineBenchmarkInit (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ Real.pi / 2)

/-- Definitional formula for `cosineBenchmarkInit`. -/
theorem cosineBenchmarkInit_def (n : ℕ) :
    cosineBenchmarkInit n = WithLp.toLp 2 (fun _ : Fin n ↦ Real.pi / 2) := rfl

/-- Coordinate evaluation of `cosineBenchmarkInit`. -/
@[simp, grind =]
theorem cosineBenchmarkInit_apply {n : ℕ} (i : Fin n) :
    cosineBenchmarkInit n i = Real.pi / 2 := rfl

/-- Step size `2 (n + 1) π / (4 (n + 1) - π)` under which element-wise AEGD on `cosineBenchmark`
(`c = 1`) reaches the global minimizer `0` in one step from `cosineBenchmarkInit n`. -/
def cosineBenchmarkElemEta (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1) * Real.pi / (4 * ((n : ℝ) + 1) - Real.pi)

/-- Definitional formula for `cosineBenchmarkElemEta`. -/
theorem cosineBenchmarkElemEta_def (n : ℕ) :
    cosineBenchmarkElemEta n =
      2 * ((n : ℝ) + 1) * Real.pi / (4 * ((n : ℝ) + 1) - Real.pi) := rfl

/-- Strict positivity of `cosineBenchmarkElemEta n` for every `n : ℕ`. -/
theorem cosineBenchmarkElemEta_pos (n : ℕ) : 0 < cosineBenchmarkElemEta n := by
  rw [cosineBenchmarkElemEta_def]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact div_pos (mul_pos (by positivity) Real.pi_pos) (by linarith [Real.pi_lt_four])

/-- Element-wise AEGD bounded-gradient stationary-hit witness in arbitrary dimension `[NeZero n]`:
starting from `cosineBenchmarkInit n` where every coordinate partial derivative equals `1`,
element-wise AEGD with `c = 1` and `η = cosineBenchmarkElemEta n > 0` lands at `θ₁ = 0` in one
step, so `r_{2,i} = r_{1,i} = r_i^*` for every coordinate `i : Fin n` despite `cosineBenchmark`
being `1`-smooth and having globally bounded gradient `‖∇f(θ)‖ ≤ \sqrt{n}`. -/
theorem cosineBenchmark_elemAEGD_stationary_hit {n : ℕ} [NeZero n] :
    let θ₀ := cosineBenchmarkInit n
    let η := cosineBenchmarkElemEta n
    0 < η ∧
      (∀ i : Fin n, gradient cosineBenchmark θ₀ i = 1) ∧
      elemAEGDIter cosineBenchmark 1 η θ₀ 1 = 0 ∧
      (∀ i : Fin n,
        elemAEGDEnergy cosineBenchmark 1 η θ₀ 2 i =
          elemAEGDEnergy cosineBenchmark 1 η θ₀ 1 i ∧
        elemAEGDEnergyLim cosineBenchmark 1 η θ₀ i =
          elemAEGDEnergy cosineBenchmark 1 η θ₀ 1 i ∧
        elemAEGDObjectiveRoot (cosineBenchmark (n := n)) 1 0 *
            (1 - η / elemAEGDTauTilde n 1 (Real.sqrt n)
              (elemAEGDObjectiveRoot (cosineBenchmark (n := n)) 1 0)
              (elemAEGDObjectiveRoot cosineBenchmark 1 θ₀)) <
          elemAEGDEnergyLim cosineBenchmark 1 η θ₀ i) := by
  intro θ₀ η
  set A : ℝ := (n : ℝ) + 1
  set D : ℝ := 4 * A - Real.pi
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hA_ne : A ≠ 0 := hA_pos.ne'
  have hD_pos : 0 < D := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp only [D, A]; linarith [Real.pi_lt_four]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hf_diff : Differentiable ℝ (cosineBenchmark (n := n)) :=
    fun x ↦ (hasGradientAt_cosineBenchmark x).differentiableAt
  have hf0 : cosineBenchmark θ₀ + 1 = A := by
    dsimp only [θ₀, A]; rw [cosineBenchmark_def]; simp [Real.cos_pi_div_two]
  have hg0 : elemAEGDObjectiveRoot cosineBenchmark 1 θ₀ = Real.sqrt A := by
    rw [elemAEGDObjectiveRoot_def, hf0]
  have hsqrtA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
  have hgrad_θ₀ : ∀ i : Fin n, gradient cosineBenchmark θ₀ i = 1 := fun i ↦ by
    rw [gradient_cosineBenchmark_apply, cosineBenchmarkInit_apply, Real.sin_pi_div_two]
  have hgrad_g0 : ∀ i : Fin n,
      gradient (elemAEGDObjectiveRoot cosineBenchmark 1) θ₀ i = 1 / (2 * Real.sqrt A) := fun i ↦ by
    rw [gradient_elemAEGDObjectiveRoot_apply (hf_diff θ₀) (cosineBenchmark_add_one_pos θ₀) i,
      hgrad_θ₀ i, hg0]
  have hgrad_g_zero : ∀ i : Fin n,
      gradient (elemAEGDObjectiveRoot cosineBenchmark 1) 0 i = 0 := fun i ↦ by
    rw [gradient_elemAEGDObjectiveRoot_apply (hf_diff 0) (cosineBenchmark_add_one_pos 0) i,
      gradient_cosineBenchmark_apply, PiLp.zero_apply, Real.sin_zero, zero_div]
  have hr1 : ∀ i : Fin n,
      elemAEGDEnergy cosineBenchmark 1 η θ₀ 1 i = Real.sqrt A * D / (4 * A) := fun i ↦ by
    rw [elemAEGDEnergy_succ, elemAEGDEnergy_zero, elemAEGDIter_zero, hg0, hgrad_g0 i]
    have hsq : (1 / (2 * Real.sqrt A)) ^ 2 = 1 / (4 * A) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hA_pos.le]; ring
    have hden1 : 1 + 2 * η * (1 / (4 * A)) = 4 * A / D := by
      dsimp only [η]; rw [cosineBenchmarkElemEta_def]
      change 1 + 2 * (2 * A * Real.pi / D) * (1 / (4 * A)) = 4 * A / D
      field_simp; dsimp only [D]; ring
    rw [hsq, hden1]; field_simp
  have hθ1 : elemAEGDIter cosineBenchmark 1 η θ₀ 1 = 0 := by
    ext i
    rw [elemAEGDIter_succ_apply, elemAEGDIter_zero, PiLp.zero_apply, hr1 i, hgrad_g0 i]
    dsimp only [η]; rw [cosineBenchmarkElemEta_def]
    change Real.pi / 2 - 2 * (2 * A * Real.pi / D) *
      (Real.sqrt A * D / (4 * A)) * (1 / (2 * Real.sqrt A)) = 0
    field_simp; ring
  have htail : ∀ m : ℕ, elemAEGDIter cosineBenchmark 1 η θ₀ (1 + m) = 0 ∧
      ∀ i : Fin n, elemAEGDEnergy cosineBenchmark 1 η θ₀ (1 + m) i =
        elemAEGDEnergy cosineBenchmark 1 η θ₀ 1 i := fun m ↦ by
    induction m with
    | zero => exact ⟨hθ1, fun _ ↦ rfl⟩
    | succ m ih =>
      refine ⟨?_, fun i ↦ ?_⟩
      · ext i
        rw [← Nat.add_assoc, elemAEGDIter_succ_apply, ih.1, hgrad_g_zero i, PiLp.zero_apply,
          mul_zero, sub_zero]
      · rw [← Nat.add_assoc, elemAEGDEnergy_succ, ih.1, hgrad_g_zero i, zero_pow two_ne_zero,
          mul_zero, add_zero, div_one, ih.2 i]
  refine ⟨cosineBenchmarkElemEta_pos n, hgrad_θ₀, hθ1, fun i ↦ ⟨(htail 1).2 i, ?_, ?_⟩⟩
  · have ht0 : Tendsto (fun m ↦ elemAEGDEnergy cosineBenchmark 1 η θ₀ (1 + m) i) atTop
        (𝓝 (elemAEGDEnergyLim cosineBenchmark 1 η θ₀ i)) := by
      convert (elemAEGDEnergy_tendsto_lim cosineBenchmark 1 (cosineBenchmarkElemEta_pos n).le
        θ₀ i).comp (tendsto_add_atTop_nat 1) using 1
      ext m; dsimp only [Function.comp_def]; rw [Nat.add_comm]
    exact (tendsto_const_nhds_iff.mp (ht0.congr fun m ↦ (htail m).2 i)).symm
  · exact (elemAEGD_energyLim_gt_threshold hasLipschitzGrad_cosineBenchmark cosineBenchmark_zero_le
      (cosineBenchmark_add_one_pos 0) norm_gradient_cosineBenchmark_le
      (Or.inl one_pos) (cosineBenchmarkElemEta_pos n) 1 i).1

end BoundedGradientCounterexample

/-! ### Part 2: Non-Convex Polyak–Łojasiewicz Benchmark (`x^2 + 3 \sin^2 x`) -/

section PLNonconvexBenchmark

/-- Exact gradient `HasGradientAt TauCeti.plNonconvexWitness (2 * t + 3 * \sin(2 * t)) t` on `ℝ`. -/
theorem hasGradientAt_plNonconvexWitness (t : ℝ) :
    HasGradientAt TauCeti.plNonconvexWitness (2 * t + 3 * Real.sin (2 * t)) t :=
  hasGradientAt_of_hasDerivAt_real (TauCeti.hasDerivAt_plNonconvexWitness t)

/-- Gradient formula `gradient TauCeti.plNonconvexWitness t = 2 * t + 3 * \sin(2 * t)`. -/
@[simp, grind =]
theorem gradient_plNonconvexWitness (t : ℝ) :
    gradient TauCeti.plNonconvexWitness t = 2 * t + 3 * Real.sin (2 * t) :=
  (hasGradientAt_plNonconvexWitness t).gradient

/-- `TauCeti.plNonconvexWitness` has `8`-Lipschitz gradient on `ℝ`
(`|(2 t + 3 \sin(2 t))'| = |2 + 6 \cos(2 t)| ≤ 8`). -/
theorem hasLipschitzGrad_plNonconvexWitness :
    TauCeti.HasLipschitzGrad 8 TauCeti.plNonconvexWitness
      (gradient TauCeti.plNonconvexWitness) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun t ↦
    PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (gradient_plNonconvexWitness t ▸ hasGradientAt_plNonconvexWitness t), fun x y ↦ ?_⟩
  simp only [gradient_plNonconvexWitness, Real.norm_eq_abs]
  rw [show (2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y)) =
    2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y)) by ring]
  have htri := abs_add_le (2 * (x - y)) (3 * (Real.sin (2 * x) - Real.sin (2 * y)))
  have h1 : |2 * (x - y)| = 2 * |x - y| := by rw [abs_mul, abs_of_pos two_pos]
  have h2xy : |2 * x - 2 * y| = 2 * |x - y| := by
    rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos two_pos]
  have h2 : |3 * (Real.sin (2 * x) - Real.sin (2 * y))| ≤ 6 * |x - y| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.abs_sin_sub_sin_le (2 * x) (2 * y)]
  linarith

/-- Strict positivity `0 < TauCeti.plNonconvexWitness t + 1` for all `t : ℝ`. -/
theorem plNonconvexWitness_add_one_pos (t : ℝ) : 0 < TauCeti.plNonconvexWitness t + 1 := by
  linarith [TauCeti.plNonconvexWitness_nonneg t]

/-- Automatic effective step-size bound `globalAEGDStepSize ≤ 1 / 8 = 1 / L` for every iteration
`j : ℕ` on `TauCeti.plNonconvexWitness` with `c = 1`, `η = 1 / 24`, and `θ₀ = 1`. -/
theorem globalAEGDStepSize_plNonconvexWitness_le (j : ℕ) :
    globalAEGDStepSize TauCeti.plNonconvexWitness 1 (1 / 24) (1 : ℝ) j ≤ 1 / 8 := by
  rw [globalAEGDStepSize_def]
  have hr_le : globalAEGDEnergy TauCeti.plNonconvexWitness 1 (1 / 24) (1 : ℝ) (j + 1) ≤ 3 := by
    refine (globalAEGDEnergy_antitone TauCeti.plNonconvexWitness 1 (by norm_num) (1 : ℝ)
      (Nat.zero_le (j + 1))).trans ?_
    rw [globalAEGDEnergy_zero, energyRoot_def, TauCeti.plNonconvexWitness_def]
    exact (Real.sqrt_le_sqrt (by linarith [Real.sin_sq_le_one 1] :
      (1 : ℝ) ^ 2 + 3 * Real.sin 1 ^ 2 + 1 ≤ 3 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have hg_ge : 1 ≤ energyRoot TauCeti.plNonconvexWitness 1
      (globalAEGDIter TauCeti.plNonconvexWitness 1 (1 / 24) (1 : ℝ) j) := by
    have hnn := TauCeti.plNonconvexWitness_nonneg
      (globalAEGDIter TauCeti.plNonconvexWitness 1 (1 / 24) (1 : ℝ) j)
    rw [energyRoot_def, Real.one_le_sqrt]; linarith
  have hnum : (1 / 24 : ℝ) *
      globalAEGDEnergy TauCeti.plNonconvexWitness 1 (1 / 24) (1 : ℝ) (j + 1) ≤ 1 / 8 := by linarith
  exact (div_le_div₀ (by norm_num) hnum zero_lt_one hg_ge).trans_eq (div_one _)

/-- Unconditional intended-domain convergence of global AEGD on the non-convex Polyak–Łojasiewicz
objective `TauCeti.plNonconvexWitness` (`c = 1`, `η = 1 / 24`, `θ₀ = 1`, `k₀ = 0`): exponential
objective decay, finite total path length bounded by `16 \sqrt{f(1)}`, and convergence of the
parameter iterates `{θ_k}` to a limit in `ℝ`. -/
theorem plNonconvexWitness_globalAEGD_convergence :
    let f := TauCeti.plNonconvexWitness
    ¬ ConvexOn ℝ Set.univ f ∧
      (∀ k : ℕ, f (globalAEGDIter f 1 (1 / 24) (1 : ℝ) k) ≤
        Real.exp (-globalAEGDC0 (1 / 32) (1 / 24) f 1 (1 : ℝ) * (k : ℝ) *
          globalAEGDEnergy f 1 (1 / 24) (1 : ℝ) k) * f 1) ∧
      (∑' j : ℕ, ‖globalAEGDIter f 1 (1 / 24) (1 : ℝ) (j + 1) -
          globalAEGDIter f 1 (1 / 24) (1 : ℝ) j‖ ≤ 16 * Real.sqrt (f 1)) ∧
      (∃ θLim : ℝ, Tendsto (globalAEGDIter f 1 (1 / 24) (1 : ℝ)) atTop (𝓝 θLim)) := by
  intro f
  have hpl : TauCeti.IsPolyakLojasiewicz (1 / 32) (f 0) f (gradient f) := by
    dsimp only [f]
    rw [TauCeti.plNonconvexWitness_zero, funext gradient_plNonconvexWitness]
    exact TauCeti.isPolyakLojasiewicz_plNonconvexWitness
  have hstep_all : ∀ j : ℕ, 0 ≤ j →
      globalAEGDStepSize f 1 (1 / 24) (1 : ℝ) j ≤ 1 / (8 : ℝ) :=
    fun j _ ↦ globalAEGDStepSize_plNonconvexWitness_le j
  refine ⟨TauCeti.not_convexOn_plNonconvexWitness, fun k ↦ ?_, ?_,
    tendsto_globalAEGDIter_of_isPolyakLojasiewicz (by norm_num)
      hasLipschitzGrad_plNonconvexWitness hpl plNonconvexWitness_add_one_pos (by norm_num)
      hstep_all⟩
  · simpa [f, TauCeti.plNonconvexWitness_zero] using
      sub_le_exp_of_isPolyakLojasiewicz (θ₀ := (1 : ℝ)) (k₀ := 0) (k := k) (by norm_num)
        hasLipschitzGrad_plNonconvexWitness hpl plNonconvexWitness_add_one_pos (by norm_num)
        (Nat.zero_le k) (fun j _ _ ↦ globalAEGDStepSize_plNonconvexWitness_le j)
  · have htsum := tsum_norm_globalAEGDIter_sub_le_of_isPolyakLojasiewicz (θ₀ := (1 : ℝ)) (k₀ := 0)
      (by norm_num) hasLipschitzGrad_plNonconvexWitness hpl plNonconvexWitness_add_one_pos
      (by norm_num) hstep_all
    have hconst : 4 / Real.sqrt (2 * (1 / 32 : ℝ)) = 16 := by
      rw [show (2 : ℝ) * (1 / 32) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    dsimp only [f] at htsum ⊢
    rw [hconst, globalAEGDIter_zero, TauCeti.plNonconvexWitness_zero, sub_zero] at htsum
    simpa only [Nat.zero_add] using htsum

end PLNonconvexBenchmark

/-! ### Part 3: 100D Ill-Conditioned Quadratic Benchmark -/

section QuadraticBenchmark

/-- Coordinate weights of the 100D ill-conditioned quadratic benchmark (`1` on even 0-based
indices corresponding to `x_{2i-1}`, and `1 / 100` on odd 0-based indices corresponding to
`x_{2i}`). -/
def quadBenchmarkWeight (i : Fin 100) : ℝ := if i.1 % 2 = 0 then 1 else 1 / 100

/-- Definitional formula for `quadBenchmarkWeight`. -/
theorem quadBenchmarkWeight_def (i : Fin 100) :
    quadBenchmarkWeight i = if i.1 % 2 = 0 then 1 else 1 / 100 := rfl

private lemma quadBenchmarkWeight_bounds (i : Fin 100) :
    1 / 100 ≤ quadBenchmarkWeight i ∧ quadBenchmarkWeight i ≤ 1 := by
  rw [quadBenchmarkWeight_def]; split_ifs <;> constructor <;> norm_num

/-- 100D ill-conditioned quadratic benchmark objective
`f(x) = ∑_{i=0}^{99} quadBenchmarkWeight i * x_i^2`. -/
def quadBenchmark (x : EuclideanSpace ℝ (Fin 100)) : ℝ :=
  ∑ i : Fin 100, quadBenchmarkWeight i * x i ^ 2

/-- Definitional formula for `quadBenchmark`. -/
theorem quadBenchmark_def (x : EuclideanSpace ℝ (Fin 100)) :
    quadBenchmark x = ∑ i : Fin 100, quadBenchmarkWeight i * x i ^ 2 := rfl

/-- Value of `quadBenchmark` at `0` is `0`. -/
@[simp, grind =]
theorem quadBenchmark_zero : quadBenchmark 0 = 0 := by simp [quadBenchmark_def]

/-- Exact 50+50 even/odd split matching the 1-indexed benchmark formula
`∑_{j=0}^{49} x_{2j}^2 + ∑_{j=0}^{49} x_{2j+1}^2 / 10^2`. -/
theorem quadBenchmark_eq_even_add_odd (x : EuclideanSpace ℝ (Fin 100)) :
    quadBenchmark x = (∑ j : Fin 50, x ⟨2 * j.1, by omega⟩ ^ 2) +
      ∑ j : Fin 50, x ⟨2 * j.1 + 1, by omega⟩ ^ 2 / 10 ^ 2 := by
  rw [quadBenchmark_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin 100 ↦ i.1 % 2 = 0)]
  congr 1
  · symm
    refine Finset.sum_bij (fun (j : Fin 50) _ ↦ (⟨2 * j.1, by omega⟩ : Fin 100))
      (fun j _ ↦ by simp) (fun j₁ _ j₂ _ h ↦ ?_) (fun i hi ↦ ?_)
      (fun j _ ↦ by rw [quadBenchmarkWeight_def]; simp)
    · have hv : 2 * j₁.1 = 2 * j₂.1 := congrArg Fin.val h; ext; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
  · symm
    refine Finset.sum_bij (fun (j : Fin 50) _ ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin 100))
      (fun j _ ↦ by simp) (fun j₁ _ j₂ _ h ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)
    · have hv : 2 * j₁.1 + 1 = 2 * j₂.1 + 1 := congrArg Fin.val h; ext; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
    · rw [quadBenchmarkWeight_def]
      have hmod : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]; ring

/-- Standard benchmark initial vector `(1, 1, ..., 1) ∈ ℝ^{100}` for `quadBenchmark`. -/
def quadBenchmarkInit : EuclideanSpace ℝ (Fin 100) := WithLp.toLp 2 (fun _ : Fin 100 ↦ 1)

/-- Definitional formula for `quadBenchmarkInit`. -/
theorem quadBenchmarkInit_def : quadBenchmarkInit = WithLp.toLp 2 (fun _ : Fin 100 ↦ 1) := rfl

/-- Coordinate evaluation of `quadBenchmarkInit`. -/
@[simp, grind =]
theorem quadBenchmarkInit_apply (i : Fin 100) : quadBenchmarkInit i = 1 := rfl

/-- Exact initial objective value `quadBenchmark quadBenchmarkInit = 101 / 2`. -/
theorem quadBenchmark_init_val : quadBenchmark quadBenchmarkInit = 101 / 2 := by
  rw [quadBenchmark_eq_even_add_odd]; simp only [quadBenchmarkInit_apply]; norm_num

/-- Exact gradient `(∇quadBenchmark x)_i = 2 * quadBenchmarkWeight i * x_i`. -/
theorem hasGradientAt_quadBenchmark (x : EuclideanSpace ℝ (Fin 100)) :
    HasGradientAt quadBenchmark
      (WithLp.toLp 2 (fun i : Fin 100 ↦ 2 * quadBenchmarkWeight i * x i)) x := by
  change HasGradientAt
    (fun y : EuclideanSpace ℝ (Fin 100) ↦ ∑ i : Fin 100, quadBenchmarkWeight i * y i ^ 2) _ x
  refine hasGradientAt_separable_euclidean (φ := fun i t ↦ quadBenchmarkWeight i * t ^ 2)
    (fun i t ↦ ?_) x
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (hasDerivAt_pow 2 t).const_mul (quadBenchmarkWeight i)

/-- Coordinatewise gradient formula for `quadBenchmark`. -/
@[simp, grind =]
theorem gradient_quadBenchmark_apply (x : EuclideanSpace ℝ (Fin 100)) (i : Fin 100) :
    gradient quadBenchmark x i = 2 * quadBenchmarkWeight i * x i := by
  rw [(hasGradientAt_quadBenchmark x).gradient, PiLp.toLp_apply]

private lemma strongConvexOn_quadCoord (i : Fin 100) :
    StrongConvexOn Set.univ (2 / 100 : ℝ) (fun t : ℝ ↦ quadBenchmarkWeight i * t ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  obtain rfl : b = 1 - a := eq_sub_of_add_eq (add_comm a b ▸ hab)
  have hw := (quadBenchmarkWeight_bounds i).1
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ quadBenchmarkWeight i - 1 / 100)
    ha) hb) (sq_nonneg (x - y))]

private lemma hasLipschitzGrad_quadCoord (i : Fin 100) :
    TauCeti.HasLipschitzGrad 2 (fun t : ℝ ↦ quadBenchmarkWeight i * t ^ 2)
      (deriv (fun t : ℝ ↦ quadBenchmarkWeight i * t ^ 2)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ quadBenchmarkWeight i * s ^ 2)
      (2 * quadBenchmarkWeight i * t) t := fun t ↦ by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_pow 2 t).const_mul (quadBenchmarkWeight i)
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun t ↦ ?_, fun x y ↦ ?_⟩
  · rw [(hd t).deriv]
    exact PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_of_hasDerivAt_real (hd t))
  · rw [(hd x).deriv, (hd y).deriv, Real.norm_eq_abs, Real.norm_eq_abs,
      show 2 * quadBenchmarkWeight i * x - 2 * quadBenchmarkWeight i * y =
        (2 * quadBenchmarkWeight i) * (x - y) by ring, abs_mul]
    have hw := quadBenchmarkWeight_bounds i
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * quadBenchmarkWeight i)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- `quadBenchmark` is `(2 / 100)`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_quadBenchmark :
    StrongConvexOn Set.univ (2 / 100 : ℝ) quadBenchmark := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hshift : ∀ z : EuclideanSpace ℝ (Fin 100),
      quadBenchmark z - (2 / 100 : ℝ) / 2 * ‖z‖ ^ 2 =
        ∑ i : Fin 100, (quadBenchmarkWeight i - 1 / 100) * z i ^ 2 := fun z ↦ by
    rw [quadBenchmark_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [smul_eq_mul, hshift, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := eq_sub_of_add_eq (add_comm a b ▸ hab)
  have hw := (quadBenchmarkWeight_bounds i).1
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ quadBenchmarkWeight i - 1 / 100)
    ha) hb) (sq_nonneg (x i - y i))]

/-- `quadBenchmark` is convex on `Set.univ`. -/
theorem convexOn_quadBenchmark : ConvexOn ℝ Set.univ quadBenchmark :=
  strongConvexOn_zero.mp (strongConvexOn_quadBenchmark.mono (by norm_num))

/-- `quadBenchmark` has `2`-Lipschitz gradient on `EuclideanSpace ℝ (Fin 100)`. -/
theorem hasLipschitzGrad_quadBenchmark :
    TauCeti.HasLipschitzGrad 2 quadBenchmark (gradient quadBenchmark) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num,
    fun x ↦ ((hasGradientAt_quadBenchmark x).gradient ▸ hasGradientAt_quadBenchmark x).hasFDerivAt,
    fun x y ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, gradient_quadBenchmark_apply]
  have hw := quadBenchmarkWeight_bounds i
  have hsq : quadBenchmarkWeight i ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (x i - y i)]

private lemma unitBasisVec_norm (i₀ : Fin 100) :
    ‖WithLp.toLp 2 (fun i : Fin 100 ↦ if i = i₀ then (1 : ℝ) else 0)‖ = 1 := by
  set e : EuclideanSpace ℝ (Fin 100) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0)
  have hsq : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single i₀]
    · simp [e]
    · intro i _ hi; simp [e, hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e])

/-- Sharpness of strong convexity parameter `α = 2 / 100`: `quadBenchmark` is not `α`-strongly
convex for any `α > 2 / 100`. -/
theorem not_strongConvexOn_quadBenchmark_of_gt {α : ℝ} (hα : 2 / 100 < α) :
    ¬ StrongConvexOn Set.univ α quadBenchmark := by
  intro hsc
  let i₁ : Fin 100 := ⟨1, by omega⟩
  let e₁ : EuclideanSpace ℝ (Fin 100) := WithLp.toLp 2 (fun i ↦ if i = i₁ then 1 else 0)
  have hcoer := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hsc
    hasLipschitzGrad_quadBenchmark.hasFDerivAt e₁ 0
  have he1_norm : ‖e₁‖ = 1 := unitBasisVec_norm i₁
  have hgrad_diff : gradient quadBenchmark e₁ - gradient quadBenchmark 0 = (2 / 100 : ℝ) • e₁ := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, gradient_quadBenchmark_apply, PiLp.zero_apply,
      mul_zero, sub_zero, smul_eq_mul, e₁]
    split_ifs with hi
    · subst hi; norm_num [quadBenchmarkWeight_def, i₁]
    · ring
  rw [sub_zero, he1_norm, mul_one, hgrad_diff, norm_smul, Real.norm_of_nonneg (by norm_num),
    he1_norm, mul_one] at hcoer
  linarith

/-- Sharpness of smoothness parameter `L = 2`: `quadBenchmark` does not have `L`-Lipschitz gradient
for any `L < 2`. -/
theorem not_hasLipschitzGrad_quadBenchmark_of_lt {L : ℝ} (hL : L < 2) :
    ¬ TauCeti.HasLipschitzGrad L quadBenchmark (gradient quadBenchmark) := by
  intro hsm
  let i₀ : Fin 100 := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin 100) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0)
  have hlip := hsm.lipschitz e₀ 0
  have he0_norm : ‖e₀‖ = 1 := unitBasisVec_norm i₀
  have hgrad_diff : gradient quadBenchmark e₀ - gradient quadBenchmark 0 = (2 : ℝ) • e₀ := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, gradient_quadBenchmark_apply, PiLp.zero_apply,
      mul_zero, sub_zero, smul_eq_mul, e₀]
    split_ifs with hi
    · subst hi; norm_num [quadBenchmarkWeight_def, i₀]
    · ring
  rw [sub_zero, he0_norm, mul_one, hgrad_diff, norm_smul, Real.norm_of_nonneg (by norm_num),
    he0_norm, mul_one] at hlip
  linarith

/-- Nonnegativity `0 ≤ quadBenchmark x` for all `x`. -/
theorem quadBenchmark_nonneg (x : EuclideanSpace ℝ (Fin 100)) : 0 ≤ quadBenchmark x := by
  rw [quadBenchmark_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (by linarith [(quadBenchmarkWeight_bounds i).1]) (sq_nonneg _)

/-- `0` is a global minimizer of `quadBenchmark` on `Set.univ`. -/
theorem isMinOn_quadBenchmark : IsMinOn quadBenchmark Set.univ 0 := fun x _ ↦ by
  change quadBenchmark 0 ≤ quadBenchmark x
  rw [quadBenchmark_zero]; exact quadBenchmark_nonneg x

/-- Strict positivity `0 < quadBenchmark x + 1` (`c = 1` default shift) for all `x`. -/
theorem quadBenchmark_add_one_pos (x : EuclideanSpace ℝ (Fin 100)) : 0 < quadBenchmark x + 1 := by
  linarith [quadBenchmark_nonneg x]

private lemma quadBenchmark_root_init_le_eight :
    Real.sqrt (quadBenchmark quadBenchmarkInit + 1) ≤ 8 := by
  rw [quadBenchmark_init_val]
  exact (Real.sqrt_le_sqrt (by norm_num : (101 / 2 : ℝ) + 1 ≤ 8 ^ 2)).trans_eq
    (Real.sqrt_sq (by norm_num))

/-- Automatic global AEGD step-size bound `globalAEGDStepSize ≤ 1 / 2` for all `j : ℕ` on the 100D
`quadBenchmark` from `quadBenchmarkInit` with `c = 1` and `η = 1 / 16`. -/
theorem globalAEGDStepSize_quadBenchmark_le (j : ℕ) :
    globalAEGDStepSize quadBenchmark 1 (1 / 16) quadBenchmarkInit j ≤ 1 / 2 := by
  rw [globalAEGDStepSize_def]
  have hr_le : globalAEGDEnergy quadBenchmark 1 (1 / 16) quadBenchmarkInit (j + 1) ≤ 8 :=
    (globalAEGDEnergy_antitone quadBenchmark 1 (by norm_num) quadBenchmarkInit
      (Nat.zero_le (j + 1))).trans
      (by simpa [energyRoot_def] using quadBenchmark_root_init_le_eight)
  have hg_ge : 1 ≤ energyRoot quadBenchmark 1
      (globalAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit j) := by
    have hnn := quadBenchmark_nonneg (globalAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit j)
    rw [energyRoot_def, Real.one_le_sqrt]; linarith
  have hnum : (1 / 16 : ℝ) *
      globalAEGDEnergy quadBenchmark 1 (1 / 16) quadBenchmarkInit (j + 1) ≤ 1 / 2 := by linarith
  exact (div_le_div₀ (by norm_num) hnum zero_lt_one hg_ge).trans_eq (div_one _)

/-- Automatic element-wise AEGD step-size bound `elemAEGDStepSize ≤ 1 / 2` for all `j : ℕ` and
`i : Fin 100` on the 100D `quadBenchmark` from `quadBenchmarkInit` with `c = 1` and `η = 1 / 16`. -/
theorem elemAEGDStepSize_quadBenchmark_le (j : ℕ) (i : Fin 100) :
    elemAEGDStepSize quadBenchmark 1 (1 / 16) quadBenchmarkInit j i ≤ 1 / 2 := by
  rw [elemAEGDStepSize_def]
  have hr_le : elemAEGDEnergy quadBenchmark 1 (1 / 16) quadBenchmarkInit (j + 1) i ≤ 8 :=
    (elemAEGDEnergy_antitone quadBenchmark 1 (by norm_num) quadBenchmarkInit i
      (Nat.zero_le (j + 1))).trans
      (by simpa [elemAEGDObjectiveRoot_def] using quadBenchmark_root_init_le_eight)
  have hg_ge : 1 ≤ elemAEGDObjectiveRoot quadBenchmark 1
      (elemAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit j) := by
    have hnn := quadBenchmark_nonneg (elemAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit j)
    rw [elemAEGDObjectiveRoot_def, Real.one_le_sqrt]; linarith
  have hnum : (1 / 16 : ℝ) *
      elemAEGDEnergy quadBenchmark 1 (1 / 16) quadBenchmarkInit (j + 1) i ≤ 1 / 2 := by linarith
  exact (div_le_div₀ (by norm_num) hnum zero_lt_one hg_ge).trans_eq (div_one _)

/-- Unconditional global AEGD strongly convex contraction on the 100D `quadBenchmark` from
`quadBenchmarkInit` (`c = 1`, `η = 1 / 16`). -/
theorem quadBenchmark_globalAEGD_strongConvex_rate (k : ℕ) :
    ‖globalAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit k‖ ≤
      Real.exp (-globalAEGDC2 (2 / 100) (1 / 16) quadBenchmark 1 quadBenchmarkInit *
          (k : ℝ) * globalAEGDEnergy quadBenchmark 1 (1 / 16) quadBenchmarkInit k) *
        ‖quadBenchmarkInit‖ := by
  have h := norm_sub_le_exp_of_strongConvexOn_of_hasLipschitzGrad
    (θStar := 0) (θ₀ := quadBenchmarkInit) (k₀ := 0) (k := k)
    (by norm_num : (0 : ℝ) < 2 / 100) two_pos strongConvexOn_quadBenchmark
    hasLipschitzGrad_quadBenchmark isMinOn_quadBenchmark quadBenchmark_add_one_pos
    (by norm_num : (0 : ℝ) < 1 / 16) (Nat.zero_le k)
    (fun j _ _ ↦ (globalAEGDStepSize_quadBenchmark_le j).trans (by norm_num))
  simpa using h

/-- Unconditional global AEGD `O(1 / k)` convex objective rate on the 100D `quadBenchmark` from
`quadBenchmarkInit` (`c = 1`, `η = 1 / 16`, `0 < k`). -/
theorem quadBenchmark_globalAEGD_convex_rate {k : ℕ} (hk : 0 < k) :
    quadBenchmark (globalAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit k) ≤
      globalAEGDC1 (1 / 16) quadBenchmark 1 quadBenchmarkInit * ‖quadBenchmarkInit‖ ^ 2 /
        (2 * (k : ℝ) * globalAEGDEnergy quadBenchmark 1 (1 / 16) quadBenchmarkInit k) := by
  have h := sub_le_of_convexOn_of_hasLipschitzGrad
    (θStar := 0) (θ₀ := quadBenchmarkInit) (k₀ := 0) (k := k)
    convexOn_quadBenchmark two_pos hasLipschitzGrad_quadBenchmark isMinOn_quadBenchmark
    quadBenchmark_add_one_pos (by norm_num : (0 : ℝ) < 1 / 16) hk
    (fun j _ _ ↦ globalAEGDStepSize_quadBenchmark_le j)
  simpa using h

/-- Unconditional element-wise AEGD `O(1 / k)` convex objective rate on the 100D `quadBenchmark`
from `quadBenchmarkInit` (`c = 1`, `η = 1 / 16`, `0 < k`). -/
theorem quadBenchmark_elemAEGD_convex_rate {k : ℕ} (hk : 0 < k) :
    quadBenchmark (elemAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit k) ≤
      elemAEGDC1 (1 / 16) quadBenchmark 1 quadBenchmarkInit *
          ((Finset.Ico 0 k).sup' (Finset.nonempty_Ico.2 hk)
            (fun j ↦ ‖elemAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit j‖ ^ 2)) /
        ((k : ℝ) * elemAEGDMinEnergy quadBenchmark 1 (1 / 16) quadBenchmarkInit k) := by
  have h := elemAEGD_convex_convergence
    (θStar := 0) (θ₀ := quadBenchmarkInit) (k₀ := 0) (k := k)
    convexOn_quadBenchmark hasLipschitzGrad_quadBenchmark two_pos isMinOn_quadBenchmark
    quadBenchmark_add_one_pos (by norm_num : (0 : ℝ) < 1 / 16) hk
    (fun j _ _ i ↦ elemAEGDStepSize_quadBenchmark_le j i)
  simpa using h

/-- Unconditional element-wise AEGD unconditioned Euclidean norm contraction on the separable 100D
`quadBenchmark` from `quadBenchmarkInit` (`c = 1`, `η = 1 / 16`). -/
theorem quadBenchmark_elemAEGD_separable_strongConvex_rate (k : ℕ) :
    ‖elemAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit k‖ ≤
      Real.exp (-elemAEGDC2 (2 / 100) (1 / 16) quadBenchmark 1 quadBenchmarkInit *
          (k : ℝ) * elemAEGDMinEnergy quadBenchmark 1 (1 / 16) quadBenchmarkInit k) *
        ‖quadBenchmarkInit‖ := by
  have h := elemAEGD_separable_stronglyConvex_convergence
    (f := quadBenchmark) (φ := fun i t ↦ quadBenchmarkWeight i * t ^ 2)
    (θStar := 0) (θ₀ := quadBenchmarkInit) (k₀ := 0) (k := k)
    quadBenchmark_def (by norm_num : (0 : ℝ) < 2 / 100) two_pos
    strongConvexOn_quadCoord hasLipschitzGrad_quadCoord isMinOn_quadBenchmark
    quadBenchmark_add_one_pos (by norm_num : (0 : ℝ) < 1 / 16) (Nat.zero_le k)
    (fun j _ _ i ↦ (elemAEGDStepSize_quadBenchmark_le j i).trans (by norm_num))
  simpa using h

/-- Unconditional element-wise AEGD general coupled strongly convex distance bound on the 100D
`quadBenchmark` from `quadBenchmarkInit` (`c = 1`, `η = 1 / 16`). -/
theorem quadBenchmark_elemAEGD_strongConvex_rate (k : ℕ) :
    ‖elemAEGDIter quadBenchmark 1 (1 / 16) quadBenchmarkInit k‖ ≤
      10 * Real.exp (-(elemAEGDC2 (2 / 100) (1 / 16) quadBenchmark 1 quadBenchmarkInit / 2) *
          (k : ℝ) * elemAEGDMinEnergy quadBenchmark 1 (1 / 16) quadBenchmarkInit k) *
        ‖quadBenchmarkInit‖ := by
  have h := elemAEGD_stronglyConvex_convergence
    (θStar := 0) (θ₀ := quadBenchmarkInit) (k₀ := 0) (k := k)
    (by norm_num : (0 : ℝ) < 2 / 100) two_pos strongConvexOn_quadBenchmark
    hasLipschitzGrad_quadBenchmark isMinOn_quadBenchmark quadBenchmark_add_one_pos
    (by norm_num : (0 : ℝ) < 1 / 16) (Nat.zero_le k)
    (fun j _ _ i ↦ elemAEGDStepSize_quadBenchmark_le j i)
  have hcond : Real.sqrt (2 / (2 / 100 : ℝ)) = 10 := by
    rw [show (2 : ℝ) / (2 / 100) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcond] at h
  simpa using h

end QuadraticBenchmark

/-! ### Part 4: 2D Rosenbrock Benchmark -/

section RosenbrockBenchmark

/-- 2D Rosenbrock benchmark function `f(x_0, x_1) = (1 - x_0)^2 + 100 (x_1 - x_0^2)^2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def rosenbrock (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - x 0) ^ 2 + 100 * (x 1 - x 0 ^ 2) ^ 2

/-- Definitional formula for `rosenbrock`. -/
theorem rosenbrock_def (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = (1 - x 0) ^ 2 + 100 * (x 1 - x 0 ^ 2) ^ 2 := rfl

/-- Unique global minimizer `(1, 1)` of `rosenbrock`. -/
def rosenbrockMin : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- Definitional formula for `rosenbrockMin`. -/
theorem rosenbrockMin_def : rosenbrockMin = !₂[1, 1] := rfl

/-- Standard benchmark initial vector `(-3, -4)` for `rosenbrock`. -/
def rosenbrockInit : EuclideanSpace ℝ (Fin 2) := !₂[-3, -4]

/-- Definitional formula for `rosenbrockInit`. -/
theorem rosenbrockInit_def : rosenbrockInit = !₂[-3, -4] := rfl

/-- Exact gradient of `rosenbrock` at `x ∈ ℝ^2`. -/
theorem hasGradientAt_rosenbrock (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt rosenbrock
      (!₂[-2 * (1 - x 0) - 400 * x 0 * (x 1 - x 0 ^ 2), 200 * (x 1 - x 0 ^ 2)]) x := by
  let L0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let L1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hL0 : HasFDerivAt L0 L0 x := L0.hasFDerivAt
  have hL1 : HasFDerivAt L1 L1 x := L1.hasFDerivAt
  have hf := (((hasFDerivAt_const (1 : ℝ) x).sub hL0).pow 2).add
    (((hL1.sub (hL0.pow 2)).pow 2).const_mul (100 : ℝ))
  change HasFDerivAt rosenbrock _ x at hf
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul, EuclideanSpace.coe_proj,
    L0, L1, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, real_inner_eq_re_inner, RCLike.re_to_real]
  change 2 * (1 - x.ofLp 0) * (0 - v.ofLp 0) +
      100 * (2 * (x.ofLp 1 - x.ofLp 0 ^ 2) * (v.ofLp 1 - 2 * x.ofLp 0 * v.ofLp 0)) =
    v.ofLp 0 * (-2 * (1 - x.ofLp 0) - 400 * x.ofLp 0 * (x.ofLp 1 - x.ofLp 0 ^ 2)) +
      v.ofLp 1 * (200 * (x.ofLp 1 - x.ofLp 0 ^ 2))
  ring

/-- Gradient formula for `rosenbrock`. -/
theorem gradient_rosenbrock (x : EuclideanSpace ℝ (Fin 2)) :
    gradient rosenbrock x =
      !₂[-2 * (1 - x 0) - 400 * x 0 * (x 1 - x 0 ^ 2), 200 * (x 1 - x 0 ^ 2)] :=
  (hasGradientAt_rosenbrock x).gradient

/-- Global differentiability of `rosenbrock` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiable_rosenbrock : Differentiable ℝ rosenbrock :=
  fun x ↦ (hasGradientAt_rosenbrock x).differentiableAt

/-- Nonnegativity `0 ≤ rosenbrock x` for all `x`. -/
theorem rosenbrock_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rosenbrock x := by
  rw [rosenbrock_def]; positivity

/-- Value of `rosenbrock` at `rosenbrockMin` is `0`. -/
@[simp, grind =]
theorem rosenbrock_min_val : rosenbrock rosenbrockMin = 0 := by
  norm_num [rosenbrock_def, rosenbrockMin_def]

/-- `rosenbrock x = 0` holds if and only if `x = rosenbrockMin`. -/
theorem rosenbrock_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = 0 ↔ x = rosenbrockMin := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact rosenbrock_min_val⟩
  rw [rosenbrock_def] at h
  have h1 : (1 - x 0) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (x 1 - x 0 ^ 2)]) (sq_nonneg _)
  have h2 : (x 1 - x 0 ^ 2) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (1 - x 0)]) (sq_nonneg _)
  have hx0 : x 0 = 1 := by linarith [sq_eq_zero_iff.mp h1]
  have hx1 : x 1 = 1 := by nlinarith [sq_eq_zero_iff.mp h2]
  ext i; fin_cases i <;> simp [rosenbrockMin_def, hx0, hx1]

/-- `rosenbrockMin` is a global minimizer of `rosenbrock` on `Set.univ`. -/
theorem isMinOn_rosenbrock : IsMinOn rosenbrock Set.univ rosenbrockMin := fun x _ ↦ by
  change rosenbrock rosenbrockMin ≤ rosenbrock x
  rw [rosenbrock_min_val]; exact rosenbrock_nonneg x

/-- Strict positivity `0 < rosenbrock x + 1` (`c = 1`) for all `x`. -/
theorem rosenbrock_add_one_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < rosenbrock x + 1 := by
  linarith [rosenbrock_nonneg x]

/-- `rosenbrockMin = (1, 1)` is the unique stationary point of `rosenbrock`. -/
theorem gradient_rosenbrock_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    gradient rosenbrock x = 0 ↔ x = rosenbrockMin := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [gradient_rosenbrock, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h0 h1
    have hpar : x 1 - x 0 ^ 2 = 0 := by linarith
    have hx0 : x 0 = 1 := by rw [hpar] at h0; linarith
    have hx1 : x 1 = 1 := by nlinarith
    ext i; fin_cases i <;> simp [rosenbrockMin_def, hx0, hx1]
  · rintro rfl; ext i; fin_cases i <;> norm_num [gradient_rosenbrock, rosenbrockMin_def]

/-- `rosenbrock` is non-convex on `EuclideanSpace ℝ (Fin 2)` (witnessed at the midpoint `(0, 1)` of
`(-1, 1)` and `(1, 1)`). -/
theorem not_convexOn_rosenbrock : ¬ ConvexOn ℝ Set.univ rosenbrock := by
  intro hconv
  have hmid := hconv.2 (mem_univ (!₂[-1, 1])) (mem_univ (!₂[1, 1]))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [rosenbrock_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hmid
  norm_num at hmid

/-- `rosenbrock` is not globally `L`-smooth on `EuclideanSpace ℝ (Fin 2)` for any `L : ℝ`, owing to
quartic growth along `(t, 0)`. -/
theorem not_exists_hasLipschitzGrad_rosenbrock :
    ¬ ∃ L : ℝ, TauCeti.HasLipschitzGrad L rosenbrock (gradient rosenbrock) := by
  rintro ⟨L, hL⟩
  set t : ℝ := max L 1 + 1
  have ht_gt_one : 1 < t := lt_add_of_le_of_pos (le_max_right L 1) one_pos
  have ht_gt_L : L < t := lt_add_of_le_of_pos (le_max_left L 1) one_pos
  have ht_pos : 0 < t := one_pos.trans ht_gt_one
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hL.lipschitz (!₂[t, 0]) 0) 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two] at hsq
  simp only [gradient_rosenbrock, PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hsq
  have hcoord0 : (2 * t + 400 * t ^ 3) ^ 2 ≤ (L * t) ^ 2 := by
    have h0 : (-2 * (1 - t) - 400 * t * (0 - t ^ 2) - (-2 * (1 - 0) - 400 * 0 * (0 - 0 ^ 2))) =
        2 * t + 400 * t ^ 3 := by ring
    have h1 : (t - 0) ^ 2 + (0 - 0) ^ 2 = t ^ 2 := by ring
    rw [h0, h1] at hsq
    linarith [sq_nonneg (200 * (0 - t ^ 2) - 200 * (0 - 0 ^ 2)),
      show L ^ 2 * t ^ 2 = (L * t) ^ 2 by ring]
  have hlin : 2 * t + 400 * t ^ 3 ≤ L * t :=
    (sq_le_sq₀ (by positivity) (mul_nonneg hL.nonneg ht_pos.le)).mp hcoord0
  nlinarith

/-- On every compact closed ball `Metric.closedBall 0 R`, `gradient rosenbrock` is Lipschitz with an
explicit polynomial Lipschitz constant. -/
theorem exists_lipschitzOnWith_gradient_rosenbrock_closedBall (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (gradient rosenbrock)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
  set M : ℝ := max R 0
  have hM_nn : 0 ≤ M := le_max_right R 0
  set C : ℝ := 202 + 1200 * M + 1200 * M ^ 2
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨Real.toNNReal C, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  have hxM : ‖x‖ ≤ M := hx.trans (le_max_left R 0)
  have hyM : ‖y‖ ≤ M := hy.trans (le_max_left R 0)
  have hcoord_le : ∀ (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |z i| ≤ ‖z‖ := fun z i ↦ by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg z)]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j : Fin 2 ↦ z j ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have hx0 : |x 0| ≤ M := (hcoord_le x 0).trans hxM
  have hy0 : |y 0| ≤ M := (hcoord_le y 0).trans hyM
  have hy1 : |y 1| ≤ M := (hcoord_le y 1).trans hyM
  have hd0 : |x 0 - y 0| ≤ ‖x - y‖ := hcoord_le (x - y) 0
  have hd1 : |x 1 - y 1| ≤ ‖x - y‖ := hcoord_le (x - y) 1
  rw [Real.coe_toNNReal C hC_nn, dist_eq_norm, dist_eq_norm]
  set v : EuclideanSpace ℝ (Fin 2) := gradient rosenbrock x - gradient rosenbrock y
  have hv_le : ‖v‖ ≤ |v 0| + |v 1| := by
    rw [← sq_le_sq₀ (norm_nonneg v) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
  have hv0_eq : v 0 = (2 - 400 * y 1 + 400 * (x 0 ^ 2 + x 0 * y 0 + y 0 ^ 2)) * (x 0 - y 0) -
      400 * x 0 * (x 1 - y 1) := by
    dsimp only [v]; simp only [PiLp.sub_apply, gradient_rosenbrock, Matrix.cons_val_zero]; ring
  have hv1_eq : v 1 = 200 * (x 1 - y 1) - 200 * (x 0 + y 0) * (x 0 - y 0) := by
    dsimp only [v]
    simp only [PiLp.sub_apply, gradient_rosenbrock, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hx0' := abs_le.mp hx0; have hy0' := abs_le.mp hy0; have hy1' := abs_le.mp hy1
  have hpoly0 : |2 - 400 * y 1 + 400 * (x 0 ^ 2 + x 0 * y 0 + y 0 ^ 2)| ≤
      2 + 400 * M + 1200 * M ^ 2 :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hv0 : |v 0| ≤ (2 + 800 * M + 1200 * M ^ 2) * ‖x - y‖ := by
    rw [hv0_eq]
    have htri := abs_sub ((2 - 400 * y 1 + 400 * (x 0 ^ 2 + x 0 * y 0 + y 0 ^ 2)) * (x 0 - y 0))
      (400 * x 0 * (x 1 - y 1))
    have hp1 : |(2 - 400 * y 1 + 400 * (x 0 ^ 2 + x 0 * y 0 + y 0 ^ 2)) * (x 0 - y 0)| ≤
        (2 + 400 * M + 1200 * M ^ 2) * ‖x - y‖ := by
      rw [abs_mul]; exact mul_le_mul hpoly0 hd0 (abs_nonneg _) (by positivity)
    have hp2 : |400 * x 0 * (x 1 - y 1)| ≤ 400 * M * ‖x - y‖ := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 400), abs_mul]
      linarith [mul_le_mul hx0 hd1 (abs_nonneg _) hM_nn]
    linarith
  have hv1 : |v 1| ≤ (200 + 400 * M) * ‖x - y‖ := by
    rw [hv1_eq]
    have htri := abs_sub (200 * (x 1 - y 1)) (200 * (x 0 + y 0) * (x 0 - y 0))
    have hp1 : |200 * (x 1 - y 1)| ≤ 200 * ‖x - y‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200)]; linarith
    have hp2 : |200 * (x 0 + y 0) * (x 0 - y 0)| ≤ 400 * M * ‖x - y‖ := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200), abs_mul]
      have hsum : |x 0 + y 0| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [mul_le_mul hsum hd0 (abs_nonneg _) (by positivity)]
    linarith
  dsimp only [C]; linarith

/-- `gradient rosenbrock` is locally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem locallyLipschitz_gradient_rosenbrock : LocallyLipschitz (gradient rosenbrock) := by
  intro x
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_gradient_rosenbrock_closedBall (‖x‖ + 1)
  refine ⟨K, Metric.closedBall 0 (‖x‖ + 1), ?_, hK⟩
  refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) Metric.ball_subset_closedBall
  rw [Metric.mem_ball, dist_zero_right]; linarith

/-- Unconditional global AEGD energy stability and `O(1 / k)` mean-square gradient bound on
`rosenbrock` from `rosenbrockInit = (-3, -4)` with `c = 1` and any `0 < η`, requiring no global
`L`-smoothness. -/
theorem rosenbrock_globalAEGD_unconditional {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k ↦ ‖globalAEGDIter rosenbrock 1 η rosenbrockInit (k + 1) -
        globalAEGDIter rosenbrock 1 η rosenbrockInit k‖) atTop (𝓝 0) ∧
      ∀ {k : ℕ} (hk : 0 < k),
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
            ‖gradient rosenbrock (globalAEGDIter rosenbrock 1 η rosenbrockInit j)‖ ^ 2 ≤
          2 * Real.sqrt (rosenbrock rosenbrockInit + 1) *
            ((Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk.ne')
              (fun j ↦ rosenbrock (globalAEGDIter rosenbrock 1 η rosenbrockInit j)) + 1) /
            (η * k * globalAEGDEnergy rosenbrock 1 η rosenbrockInit k) :=
  ⟨tendsto_norm_globalAEGDIter_succ_sub rosenbrock 1 hη rosenbrockInit,
    fun hk ↦ mean_sq_gradient_le differentiable_rosenbrock rosenbrock_add_one_pos hη
      rosenbrockInit hk⟩

/-- Unconditional element-wise AEGD energy stability and `O(1 / k)` coordinate mean-square gradient
bound on `rosenbrock` from `rosenbrockInit = (-3, -4)` with `c = 1` and any `0 < η`, requiring no
global `L`-smoothness. -/
theorem rosenbrock_elemAEGD_unconditional {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k ↦ ‖elemAEGDIter rosenbrock 1 η rosenbrockInit (k + 1) -
        elemAEGDIter rosenbrock 1 η rosenbrockInit k‖) atTop (𝓝 0) ∧
      ∀ {k : ℕ} (hk : 0 < k) (i : Fin 2),
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
            gradient rosenbrock (elemAEGDIter rosenbrock 1 η rosenbrockInit j) i ^ 2 ≤
          2 * Real.sqrt (rosenbrock rosenbrockInit + 1) *
            ((Finset.range k).sup' (Finset.nonempty_range_iff.2 hk.ne')
              (fun j ↦ rosenbrock (elemAEGDIter rosenbrock 1 η rosenbrockInit j)) + 1) /
            (η * k * elemAEGDEnergy rosenbrock 1 η rosenbrockInit k i) :=
  ⟨elemAEGD_tendsto_norm_diff_zero rosenbrock 1 hη rosenbrockInit,
    fun hk i ↦ elemAEGD_avg_grad_sq_le differentiable_rosenbrock rosenbrock_add_one_pos hη
      rosenbrockInit hk i⟩

end RosenbrockBenchmark

/-! ### Part 5: K-Means Quantization Loss and Bottou–Bengio Pseudo-Gradient -/

section KMeansClustering

/-- Hilbert product space of `K` centroids in `ℝ^d`, isometric in `ℓ_2` norm to `ℝ^{K d}`. -/
abbrev KMeansSpace (K d : ℕ) : Type := PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d))

/-- Squared Euclidean norm decomposition `‖x‖^2 = ∑_{j=0}^{K-1} ‖x_j‖^2` on `KMeansSpace K d`. -/
theorem norm_sq_kmeansSpace {K d : ℕ} (x : KMeansSpace K d) :
    ‖x‖ ^ 2 = ∑ j : Fin K, ‖x j‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ x

/-- K-means quantization error objective
`f(x) = (1 / (2 m)) ∑_{i=0}^{m-1} \min_{0 ≤ j < K} ‖x_j - p_i‖^2` (for `1 ≤ m`). -/
def kmeansLoss {m K d : ℕ} [NeZero K] (p : Fin m → EuclideanSpace ℝ (Fin d))
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / (2 * (m : ℝ))) *
    ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ ‖x j - p i‖ ^ 2)

/-- Definitional formula for `kmeansLoss`. -/
theorem kmeansLoss_def {m K d : ℕ} [NeZero K]
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (x : KMeansSpace K d) :
    kmeansLoss p x =
      (1 / (2 * (m : ℝ))) *
        ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin K ↦ ‖x j - p i‖ ^ 2) :=
  rfl

/-- Fixed-assignment k-means quadratic objective
`f_{\mathrm{assign}}(x) = (1 / (2 m)) ∑_{i=0}^{m-1} ‖x_{\mathrm{assign}(i)} - p_i‖^2` (for `1 ≤ m`).
-/
def kmeansAssignedLoss {m K d : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d))
    (assign : Fin m → Fin K) (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / (2 * (m : ℝ))) * ∑ i : Fin m, ‖x (assign i) - p i‖ ^ 2

/-- Definitional formula for `kmeansAssignedLoss`. -/
theorem kmeansAssignedLoss_def {m K d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K) (x : KMeansSpace K d) :
    kmeansAssignedLoss p assign x =
      (1 / (2 * (m : ℝ))) * ∑ i : Fin m, ‖x (assign i) - p i‖ ^ 2 := rfl

/-- Bottou–Bengio k-means pseudo-gradient with `j`-th centroid block
`m⁻¹ • ∑_{i : \mathrm{assign}(i) = j} (x_j - p_i)` (for `1 ≤ m`). -/
def kmeansPseudoGrad {m K d : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin d))
    (assign : Fin m → Fin K) (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d))) :
    PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (fun j : Fin K ↦
    (m : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j), (x j - p i))

/-- Definitional formula for `kmeansPseudoGrad`. -/
theorem kmeansPseudoGrad_def {m K d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K) (x : KMeansSpace K d) :
    kmeansPseudoGrad p assign x =
      WithLp.toLp 2 (fun j : Fin K ↦
        (m : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j), (x j - p i)) := rfl

/-- Centroid-block evaluation of `kmeansPseudoGrad`. -/
@[simp, grind =]
theorem kmeansPseudoGrad_apply {m K d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K)
    (x : KMeansSpace K d) (j : Fin K) :
    kmeansPseudoGrad p assign x j =
      (m : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j), (x j - p i) := rfl

/-- Nonnegativity `0 ≤ kmeansLoss p x` of the quantization error. -/
theorem kmeansLoss_nonneg {m K d : ℕ} [NeZero K]
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (x : KMeansSpace K d) :
    0 ≤ kmeansLoss p x := by
  rw [kmeansLoss_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ sq_nonneg ‖x j - p i‖

/-- Strict positivity `0 < kmeansLoss p x + c` for every shift `0 < c`. -/
theorem kmeansLoss_add_pos {m K d : ℕ} [NeZero K]
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (x : KMeansSpace K d) {c : ℝ} (hc : 0 < c) :
    0 < kmeansLoss p x + c := by
  linarith [kmeansLoss_nonneg p x]

/-- Majorization `kmeansLoss p x ≤ kmeansAssignedLoss p assign x` for every cluster assignment
`assign : Fin m → Fin K`. -/
theorem kmeansLoss_le_kmeansAssignedLoss {m K d : ℕ} [NeZero K]
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K) (x : KMeansSpace K d) :
    kmeansLoss p x ≤ kmeansAssignedLoss p assign x := by
  rw [kmeansLoss_def, kmeansAssignedLoss_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ (assign i))) (by positivity)

/-- Exact equality `kmeansLoss p x = kmeansAssignedLoss p assign x` whenever `assign i` selects a
nearest centroid to `p i` for every `i : Fin m`. -/
theorem kmeansLoss_eq_kmeansAssignedLoss {m K d : ℕ} [NeZero K]
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K) {x : KMeansSpace K d}
    (hnear : ∀ i : Fin m, ∀ j : Fin K, ‖x (assign i) - p i‖ ≤ ‖x j - p i‖) :
    kmeansLoss p x = kmeansAssignedLoss p assign x := by
  refine le_antisymm (kmeansLoss_le_kmeansAssignedLoss p assign x) ?_
  rw [kmeansLoss_def, kmeansAssignedLoss_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hnear i j) 2

/-- For any fixed assignment `assign`, the Bottou–Bengio pseudo-gradient `kmeansPseudoGrad p assign`
is the exact Hilbert gradient of `kmeansAssignedLoss p assign`. -/
theorem hasGradientAt_kmeansAssignedLoss {m K d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K) (x : KMeansSpace K d) :
    HasGradientAt (kmeansAssignedLoss p assign) (kmeansPseudoGrad p assign x) x := by
  let π : ∀ j : Fin K, KMeansSpace K d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d)) j
  have hterm : ∀ i : Fin m, HasFDerivAt (fun y : KMeansSpace K d ↦ ‖y (assign i) - p i‖ ^ 2)
      ((2 • innerSL ℝ (x (assign i) - p i)).comp (π (assign i))) x := fun i ↦ by
    have hsub : HasFDerivAt (fun y : KMeansSpace K d ↦ y (assign i) - p i) (π (assign i)) x :=
      (π (assign i)).hasFDerivAt.sub_const (p i)
    exact (hasStrictFDerivAt_norm_sq (x (assign i) - p i)).hasFDerivAt.comp x hsub
  have hf : HasFDerivAt (kmeansAssignedLoss p assign)
      ((1 / (2 * (m : ℝ))) •
        ∑ i : Fin m, (2 • innerSL ℝ (x (assign i) - p i)).comp (π (assign i))) x :=
    (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_smul (1 / (2 * (m : ℝ)))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul, kmeansPseudoGrad_apply, π,
    PiLp.proj_apply]
  have hrhs : ∑ j : Fin K, ⟪(m : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j),
        (x j - p i), v j⟫_ℝ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪x (assign i) - p i, v (assign i)⟫_ℝ := by
    calc
      ∑ j : Fin K, ⟪(m : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j),
          (x j - p i), v j⟫_ℝ
          = (m : ℝ)⁻¹ * ∑ j : Fin K,
              ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j), ⟪x j - p i, v j⟫_ℝ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, sum_inner]
      _ = (m : ℝ)⁻¹ * ∑ j : Fin K,
            ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j),
              ⟪x (assign i) - p i, v (assign i)⟫_ℝ := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
      _ = (m : ℝ)⁻¹ * ∑ i : Fin m, ⟪x (assign i) - p i, v (assign i)⟫_ℝ := by
          congr 1
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  change (1 / (2 * (m : ℝ))) * ∑ i : Fin m, 2 * ⟪x (assign i) - p i, v (assign i)⟫_ℝ =
    ∑ j : Fin K, ⟪(m : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j),
      (x j - p i), v j⟫_ℝ
  rw [hrhs, ← Finset.mul_sum]; ring

/-- Gradient formula for `kmeansAssignedLoss`. -/
theorem gradient_kmeansAssignedLoss {m K d : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K) (x : KMeansSpace K d) :
    gradient (kmeansAssignedLoss p assign) x = kmeansPseudoGrad p assign x :=
  (hasGradientAt_kmeansAssignedLoss p assign x).gradient

/-- Off tie hyperplanes — whenever every sample `p i` has a strictly unique nearest centroid
`assign i` at `x₀` — `kmeansLoss p` agrees with `kmeansAssignedLoss p assign` on a neighborhood of
`x₀`. -/
theorem kmeansLoss_eventuallyEq_of_strict_nearest {m K d : ℕ} [NeZero K]
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K) {x₀ : KMeansSpace K d}
    (hstrict : ∀ i : Fin m, ∀ j : Fin K, j ≠ assign i → ‖x₀ (assign i) - p i‖ < ‖x₀ j - p i‖) :
    kmeansLoss p =ᶠ[𝓝 x₀] kmeansAssignedLoss p assign := by
  have hcont : ∀ (j : Fin K) (i : Fin m),
      Continuous (fun x : KMeansSpace K d ↦ ‖x j - p i‖) := fun j i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d)) j).sub
      continuous_const).norm
  have hev_pair : ∀ (i : Fin m) (j : Fin K),
      ∀ᶠ x : KMeansSpace K d in 𝓝 x₀, ‖x (assign i) - p i‖ ≤ ‖x j - p i‖ := fun i j ↦ by
    by_cases hj : j = assign i
    · subst hj; exact Eventually.of_forall fun _ ↦ le_rfl
    · exact Filter.Eventually.mono
        ((isOpen_lt (hcont (assign i) i) (hcont j i)).mem_nhds (hstrict i j hj)) fun _ hx ↦
        le_of_lt hx
  have hev_all : ∀ᶠ x : KMeansSpace K d in 𝓝 x₀,
      ∀ i : Fin m, ∀ j : Fin K, ‖x (assign i) - p i‖ ≤ ‖x j - p i‖ :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hev_pair i j
  exact hev_all.mono fun x hx ↦ kmeansLoss_eq_kmeansAssignedLoss p assign hx

/-- Local differentiability of `kmeansLoss` off tie hyperplanes: when every sample `p i` has a
strictly unique nearest centroid `assign i` at `x₀`, `kmeansLoss p` has exact Hilbert gradient
`kmeansPseudoGrad p assign x₀` at `x₀`. -/
theorem hasGradientAt_kmeansLoss_of_strict_nearest {m K d : ℕ} [NeZero K]
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K) {x₀ : KMeansSpace K d}
    (hstrict : ∀ i : Fin m, ∀ j : Fin K, j ≠ assign i → ‖x₀ (assign i) - p i‖ < ‖x₀ j - p i‖) :
    HasGradientAt (kmeansLoss p) (kmeansPseudoGrad p assign x₀) x₀ :=
  (hasGradientAt_kmeansAssignedLoss p assign x₀).congr_of_eventuallyEq
    (kmeansLoss_eventuallyEq_of_strict_nearest p assign hstrict)

/-- Exact Hilbert gradient `gradient (kmeansLoss p) x₀ = kmeansPseudoGrad p assign x₀` at any
centroid configuration `x₀` off the tie hyperplanes. -/
theorem gradient_kmeansLoss_of_strict_nearest {m K d : ℕ} [NeZero K]
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (assign : Fin m → Fin K) {x₀ : KMeansSpace K d}
    (hstrict : ∀ i : Fin m, ∀ j : Fin K, j ≠ assign i → ‖x₀ (assign i) - p i‖ < ‖x₀ j - p i‖) :
    gradient (kmeansLoss p) x₀ = kmeansPseudoGrad p assign x₀ :=
  (hasGradientAt_kmeansLoss_of_strict_nearest p assign hstrict).gradient

/-- Unconditional AEGD step-displacement convergence `‖x_{k+1} - x_k‖ → 0` on the non-smooth
k-means quantization objective `kmeansLoss p` for any shift `c` and step size `0 < η`. -/
theorem kmeansLoss_globalAEGD_tendsto_step_zero {m K d : ℕ} [NeZero K]
    (p : Fin m → EuclideanSpace ℝ (Fin d)) (c : ℝ) {η : ℝ} (hη : 0 < η) (x₀ : KMeansSpace K d) :
    Tendsto (fun k ↦ ‖globalAEGDIter (kmeansLoss p) c η x₀ (k + 1) -
        globalAEGDIter (kmeansLoss p) c η x₀ k‖) atTop (𝓝 0) :=
  tendsto_norm_globalAEGDIter_succ_sub (kmeansLoss p) c hη x₀

end KMeansClustering

end Papers.arxiv_2010_05109

end
