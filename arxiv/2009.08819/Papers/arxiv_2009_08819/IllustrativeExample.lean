module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehecatl Antonio del Rio-Chanona, Panagiotis
   Petsagkourakis, Eric Bradford, Jose Eduardo Alves Graciano, Benoit Chachuat, "Real-Time
   Optimization Meets Bayesian Optimization and Derivative-Free Optimization: A Tale of Modifier
   Adaptation", arXiv:2009.08819 (v2), https://arxiv.org/abs/2009.08819. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_08819.ModifierAdaptation
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Illustrative Two-Dimensional Quadratic RTO Benchmark

This module formalizes the illustrative two-dimensional quadratic optimization benchmark from
Section 3.2 (Eq. (11)) of E. A. del Rio-Chanona, P. Petsagkourakis, E. Bradford,
J. E. A. Graciano, and B. Chachuat, *Real-Time Optimization Meets Bayesian Optimization and
Derivative-Free Optimization: A Tale of Modifier Adaptation* (`arXiv:2009.08819v2`). All
declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_08819.illustrativeQuadraticObj`,
  `Papers.arxiv_2009_08819.illustrativeQuadraticCon`,
  `Papers.arxiv_2009_08819.illustrativeBoxCon`, and
  `Papers.arxiv_2009_08819.illustrativeQuadraticProgram`: the illustrative quadratic RTO
  benchmark on $[-2, 2]^2 \subseteq \mathbb{R}^2$.
- `Papers.arxiv_2009_08819.illustrativeQuadraticObj_nonneg_of_abs_le_two` and
  `Papers.arxiv_2009_08819.bddBelow_range_illustrativeQuadraticObj_iff`: sharp characterization
  of global lower-boundedness of the quadratic objective for $|\theta_1| \le 2$.
- `Papers.arxiv_2009_08819.contDiff_illustrativeQuadraticObj`,
  `Papers.arxiv_2009_08819.contDiff_illustrativeQuadraticCon`, and
  `Papers.arxiv_2009_08819.lipschitzWith_gradient_illustrativeQuadraticObj`: $C^\infty$
  smoothness and sharp gradient Lipschitz constant $2 + |\theta_1|$.
- `Papers.arxiv_2009_08819.exists_illustrativeQuadratic_plant_and_modified_kkt`: existence of
  the active-constraint plant KKT point for $\theta^{\mathrm{p}} = (1, 2)$, infeasibility under
  the unmodified nominal model $\theta = (0, 0)$, and exact recovery via modifier adaptation.

## Source correspondence

- `CACE_revision1.tex` (`arXiv:2009.08819v2`), Section 3.2 (Eq. (11), lines 435–441; Eq. (15),
  lines 489–495): `illustrativeQuadraticObj`, `illustrativeQuadraticCon`, `illustrativeBoxCon`,
  `illustrativeQuadraticProgram`, `illustrativeGpModifiedProgram`,
  `illustrativeQuadraticObj_nonneg_of_abs_le_two`,
  `bddBelow_range_illustrativeQuadraticObj_iff`, `contDiff_illustrativeQuadraticObj`,
  `lipschitzWith_gradient_illustrativeQuadraticObj`, and
  `exists_illustrativeQuadratic_plant_and_modified_kkt`.
-/

public section

namespace Papers.arxiv_2009_08819

open Filter Set Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

private noncomputable abbrev projR2 (i : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-- Objective function $y_1(u) = u_0^2 + u_1^2 + \theta_1 u_0 u_1$ of the illustrative quadratic
RTO benchmark on `EuclideanSpace ℝ (Fin 2)`. -/
def illustrativeQuadraticObj (θ₁ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 ^ 2 + u 1 ^ 2 + θ₁ * u 0 * u 1

/-- Definitional unfolding of `illustrativeQuadraticObj`. -/
theorem illustrativeQuadraticObj_def (θ₁ : ℝ) :
    illustrativeQuadraticObj θ₁ = fun u ↦ u 0 ^ 2 + u 1 ^ 2 + θ₁ * u 0 * u 1 := by rfl

@[simp, grind =] theorem illustrativeQuadraticObj_apply (θ₁ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    illustrativeQuadraticObj θ₁ u = u 0 ^ 2 + u 1 ^ 2 + θ₁ * u 0 * u 1 := by rfl

/-- Inequality constraint function $y_2(u) = 1 - u_0 + u_1^2 + \theta_2 u_1$ ($y_2(u) \le 0$) of
the illustrative quadratic RTO benchmark on `EuclideanSpace ℝ (Fin 2)`. -/
def illustrativeQuadraticCon (θ₂ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - u 0 + u 1 ^ 2 + θ₂ * u 1

/-- Definitional unfolding of `illustrativeQuadraticCon`. -/
theorem illustrativeQuadraticCon_def (θ₂ : ℝ) :
    illustrativeQuadraticCon θ₂ = fun u ↦ 1 - u 0 + u 1 ^ 2 + θ₂ * u 1 := by rfl

@[simp, grind =] theorem illustrativeQuadraticCon_apply (θ₂ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    illustrativeQuadraticCon θ₂ u = 1 - u 0 + u 1 ^ 2 + θ₂ * u 1 := by rfl

/-- Box-domain constraint family encoding $u \in [-2, 2]^2$ via $u_i - 2 \le 0$ and
$-2 - u_i \le 0$ for $i \in \{0, 1\}$. -/
def illustrativeBoxCon (j : Fin 2 ⊕ Fin 2) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Sum.elim (fun i ↦ u i - 2) (fun i ↦ -2 - u i) j

/-- Definitional unfolding of `illustrativeBoxCon`. -/
theorem illustrativeBoxCon_def :
    illustrativeBoxCon = fun j u ↦ Sum.elim (fun i ↦ u i - 2) (fun i ↦ -2 - u i) j := by rfl

@[simp, grind =] theorem illustrativeBoxCon_inl (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    illustrativeBoxCon (Sum.inl i) u = u i - 2 := by rfl

@[simp, grind =] theorem illustrativeBoxCon_inr (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    illustrativeBoxCon (Sum.inr i) u = -2 - u i := by rfl

theorem forall_illustrativeBoxCon_nonpos_iff (u : EuclideanSpace ℝ (Fin 2)) :
    (∀ j, illustrativeBoxCon j u ≤ 0) ↔ ∀ i : Fin 2, u i ∈ Set.Icc (-2 : ℝ) 2 := by
  simp only [Sum.forall, illustrativeBoxCon_inl, illustrativeBoxCon_inr, Set.mem_Icc]
  exact ⟨fun ⟨hU, hL⟩ i ↦ ⟨by linarith [hL i], by linarith [hU i]⟩,
    fun h ↦ ⟨fun i ↦ by linarith [(h i).2], fun i ↦ by linarith [(h i).1]⟩⟩

/-- Full nonlinear program for the illustrative benchmark $\min_{u \in [-2, 2]^2} y_1(u)$ subject
to $y_2(u) \le 0$. -/
def illustrativeQuadraticProgram (θ₁ θ₂ : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) :=
  domainRtoNonlinearProgram (illustrativeQuadraticObj θ₁) illustrativeBoxCon
    (fun _ ↦ illustrativeQuadraticCon θ₂)

/-- Definitional unfolding of `illustrativeQuadraticProgram`. -/
theorem illustrativeQuadraticProgram_def (θ₁ θ₂ : ℝ) :
    illustrativeQuadraticProgram θ₁ θ₂ =
      domainRtoNonlinearProgram (illustrativeQuadraticObj θ₁) illustrativeBoxCon
        (fun _ ↦ illustrativeQuadraticCon θ₂) := by rfl

/-- GP-modified nominal nonlinear program (Section 3.2, Eq. (15)) minimizing
$y_1(u) + \mu_{\delta y_1}(u)$ over $u \in [-2, 2]^2$ subject to
$y_2(u) + \mu_{\delta y_2}(u) \le 0$. -/
def illustrativeGpModifiedProgram (μy₁ μy₂ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) :=
  domainGpModifiedRtoProgram (illustrativeQuadraticObj 0) μy₁ illustrativeBoxCon
    (fun _ ↦ illustrativeQuadraticCon 0) (fun _ ↦ μy₂)

/-- Definitional unfolding of `illustrativeGpModifiedProgram`. -/
theorem illustrativeGpModifiedProgram_def (μy₁ μy₂ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    illustrativeGpModifiedProgram μy₁ μy₂ =
      domainGpModifiedRtoProgram (illustrativeQuadraticObj 0) μy₁ illustrativeBoxCon
        (fun _ ↦ illustrativeQuadraticCon 0) (fun _ ↦ μy₂) := by rfl

/-- Feasibility characterization for `illustrativeGpModifiedProgram`. -/
theorem isFeasible_illustrativeGpModifiedProgram_iff
    (μy₁ μy₂ : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (illustrativeGpModifiedProgram μy₁ μy₂).IsFeasible u ↔
      (∀ i : Fin 2, u i ∈ Set.Icc (-2 : ℝ) 2) ∧
        1 - u 0 + u 1 ^ 2 + μy₂ u ≤ 0 := by
  rw [illustrativeGpModifiedProgram_def, domainGpModifiedRtoProgram_def,
    isFeasible_domainRtoNonlinearProgram_iff, forall_illustrativeBoxCon_nonpos_iff]
  simp only [gpModifiedCost_apply, illustrativeQuadraticCon_apply, zero_mul, add_zero,
    Fin.forall_fin_one]

/-- When $|\theta_1| \le 2$, the quadratic objective $u_0^2 + u_1^2 + \theta_1 u_0 u_1$ is
globally nonnegative on $\mathbb{R}^2$. -/
theorem illustrativeQuadraticObj_nonneg_of_abs_le_two {θ₁ : ℝ} (hθ₁ : |θ₁| ≤ 2)
    (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ illustrativeQuadraticObj θ₁ u := by
  obtain ⟨hL, hU⟩ := abs_le.mp hθ₁
  rw [illustrativeQuadraticObj_apply, show u 0 ^ 2 + u 1 ^ 2 + θ₁ * u 0 * u 1 =
    ((2 - θ₁) * (u 0 - u 1) ^ 2 + (2 + θ₁) * (u 0 + u 1) ^ 2) / 4 by ring]
  nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 0 + u 1)]

/-- Exact characterization of global lower-boundedness of `illustrativeQuadraticObj θ₁`: its range
is bounded below on $\mathbb{R}^2$ if and only if $|\theta_1| \le 2$. -/
theorem bddBelow_range_illustrativeQuadraticObj_iff {θ₁ : ℝ} :
    BddBelow (Set.range (illustrativeQuadraticObj θ₁)) ↔ |θ₁| ≤ 2 := by
  refine ⟨?_, fun hθ₁ ↦ ⟨0, by rintro _ ⟨u, rfl⟩; exact
    illustrativeQuadraticObj_nonneg_of_abs_le_two hθ₁ u⟩⟩
  rintro ⟨B, hB⟩; rw [abs_le]; constructor <;> by_contra! h
  · let t : ℝ := max 1 ((1 - B) / (-2 - θ₁))
    have ht1 : 1 ≤ t := le_max_left _ _
    have hpos : 0 < -2 - θ₁ := by linarith
    have htB : 1 - B ≤ t * (-2 - θ₁) := (div_le_iff₀ hpos).mp (le_max_right _ _)
    have hu : B ≤ illustrativeQuadraticObj θ₁ (WithLp.toLp 2 ![t, t]) := hB ⟨_, rfl⟩
    have hval : illustrativeQuadraticObj θ₁ (WithLp.toLp 2 ![t, t]) = (2 + θ₁) * t ^ 2 := by
      rw [illustrativeQuadraticObj_apply]; change t ^ 2 + t ^ 2 + θ₁ * t * t = _; ring
    rw [hval] at hu
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ t ^ 2 by nlinarith) hpos.le]
  · let t : ℝ := max 1 ((1 - B) / (θ₁ - 2))
    have ht1 : 1 ≤ t := le_max_left _ _
    have hpos : 0 < θ₁ - 2 := by linarith
    have htB : 1 - B ≤ t * (θ₁ - 2) := (div_le_iff₀ hpos).mp (le_max_right _ _)
    have hu : B ≤ illustrativeQuadraticObj θ₁ (WithLp.toLp 2 ![t, -t]) := hB ⟨_, rfl⟩
    have hval : illustrativeQuadraticObj θ₁ (WithLp.toLp 2 ![t, -t]) = (2 - θ₁) * t ^ 2 := by
      rw [illustrativeQuadraticObj_apply]; change t ^ 2 + (-t) ^ 2 + θ₁ * t * (-t) = _; ring
    rw [hval] at hu
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ t ^ 2 by nlinarith) hpos.le]

/-- For $|\theta_1| \le 2$, `illustrativeQuadraticObj θ₁` is bounded below on $\mathbb{R}^2$. -/
theorem bddBelow_range_illustrativeQuadraticObj_of_abs_le_two {θ₁ : ℝ} (hθ₁ : |θ₁| ≤ 2) :
    BddBelow (Set.range (illustrativeQuadraticObj θ₁)) :=
  bddBelow_range_illustrativeQuadraticObj_iff.mpr hθ₁

/-- The illustrative quadratic objective is smooth of every order $n$. -/
theorem contDiff_illustrativeQuadraticObj {n : WithTop ℕ∞} (θ₁ : ℝ) :
    ContDiff ℝ n (illustrativeQuadraticObj θ₁) := by
  rw [illustrativeQuadraticObj_def]
  exact (((projR2 0).contDiff.pow 2).add ((projR2 1).contDiff.pow 2)).add
    ((contDiff_const.mul (projR2 0).contDiff).mul (projR2 1).contDiff)

/-- The illustrative quadratic constraint function is smooth of every order $n$. -/
theorem contDiff_illustrativeQuadraticCon {n : WithTop ℕ∞} (θ₂ : ℝ) :
    ContDiff ℝ n (illustrativeQuadraticCon θ₂) := by
  rw [illustrativeQuadraticCon_def]
  exact ((ContDiff.sub contDiff_const (projR2 0).contDiff).add
    ((projR2 1).contDiff.pow 2)).add (contDiff_const.mul (projR2 1).contDiff)

/-- Explicit gradient formula for `illustrativeQuadraticObj θ₁` at any $u \in \mathbb{R}^2$. -/
theorem hasGradientAt_illustrativeQuadraticObj (θ₁ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (illustrativeQuadraticObj θ₁)
      (WithLp.toLp 2 ![2 * u 0 + θ₁ * u 1, 2 * u 1 + θ₁ * u 0]) u := by
  rw [hasGradientAt_iff_hasFDerivAt, illustrativeQuadraticObj_def]
  have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 ^ 2) ((2 * u 0) • projR2 0) u := by
    simpa [pow_one, mul_comm] using (projR2 0).hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 ^ 2) ((2 * u 1) • projR2 1) u := by
    simpa [pow_one, mul_comm] using (projR2 1).hasFDerivAt.pow 2
  have h01 := ((projR2 0).hasFDerivAt.const_mul θ₁).mul (projR2 1).hasFDerivAt (x := u)
  refine ((h0.add h1).add h01).congr_fderiv (by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (2 * u 0) * v 0 + (2 * u 1) * v 1 + (θ₁ * u 0 * v 1 + u 1 * (θ₁ * v 0)) =
      v 0 * (2 * u 0 + θ₁ * u 1) + v 1 * (2 * u 1 + θ₁ * u 0)
    ring)

@[simp] theorem gradient_illustrativeQuadraticObj (θ₁ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ∇ (illustrativeQuadraticObj θ₁) u =
      WithLp.toLp 2 ![2 * u 0 + θ₁ * u 1, 2 * u 1 + θ₁ * u 0] :=
  (hasGradientAt_illustrativeQuadraticObj θ₁ u).gradient

/-- Explicit gradient formula for `illustrativeQuadraticCon θ₂` at any $u \in \mathbb{R}^2$. -/
theorem hasGradientAt_illustrativeQuadraticCon (θ₂ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (illustrativeQuadraticCon θ₂) (WithLp.toLp 2 ![-1, 2 * u 1 + θ₂]) u := by
  rw [hasGradientAt_iff_hasFDerivAt, illustrativeQuadraticCon_def]
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 ^ 2) ((2 * u 1) • projR2 1) u := by
    simpa [pow_one, mul_comm] using (projR2 1).hasFDerivAt.pow 2
  refine ((((hasFDerivAt_const (1 : ℝ) u).sub (projR2 0).hasFDerivAt).add h1).add
      ((projR2 1).hasFDerivAt.const_mul θ₂)).congr_fderiv (by
    ext v
    simp only [add_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change (0 - v 0 + (2 * u 1) * v 1) + θ₂ * v 1 = v 0 * (-1) + v 1 * (2 * u 1 + θ₂)
    ring)

@[simp] theorem gradient_illustrativeQuadraticCon (θ₂ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ∇ (illustrativeQuadraticCon θ₂) u = WithLp.toLp 2 ![-1, 2 * u 1 + θ₂] :=
  (hasGradientAt_illustrativeQuadraticCon θ₂ u).gradient

/-- The gradient of `illustrativeQuadraticObj θ₁` is globally Lipschitz continuous on
`EuclideanSpace ℝ (Fin 2)` with sharp Lipschitz constant $2 + |\theta_1|$. -/
theorem lipschitzWith_gradient_illustrativeQuadraticObj (θ₁ : ℝ) :
    LipschitzWith (2 + ‖θ₁‖₊) (∇ (illustrativeQuadraticObj θ₁)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro u v
  rw [dist_eq_norm, dist_eq_norm, gradient_illustrativeQuadraticObj,
    gradient_illustrativeQuadraticObj, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, NNReal.coe_add, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
  set a : ℝ := u 0 - v 0; set b : ℝ := u 1 - v 1
  rw [show 2 * u 0 + θ₁ * u 1 - (2 * v 0 + θ₁ * v 1) = 2 * a + θ₁ * b by ring,
    show 2 * u 1 + θ₁ * u 0 - (2 * v 1 + θ₁ * v 0) = 2 * b + θ₁ * a by ring,
    ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 + |θ₁|), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt; simp only [sq_abs]
  rcases le_total 0 θ₁ with hθ | hθ
  · rw [abs_of_nonneg hθ]; nlinarith [sq_nonneg (a - b)]
  · rw [abs_of_nonpos hθ]; nlinarith [sq_nonneg (a + b)]

/-- Non-vacuity and structural-mismatch theorem for the illustrative quadratic RTO benchmark:
for plant parameters $\theta^{\mathrm{p}} = (1, 2)$ and nominal model parameters $\theta = (0, 0)$,
there exist $u^* \in [367/1000, 370/1000] \times [-394/1000, -392/1000] \subset [-2, 2]^2$ and
$\lambda^* > 0$ such that $u^*$ has plant cost $y_1(u^*) \in [142/1000, 149/1000]$, active plant
inequality constraint, satisfies LICQ, and is a KKT point of the plant problem
`illustrativeQuadraticProgram 1 2`, is infeasible for the unmodified nominal model
`illustrativeQuadraticProgram 0 0`, and is recovered as a KKT point of the modifier-adapted
nominal model problem on $[-2, 2]^2$. -/
theorem exists_illustrativeQuadratic_plant_and_modified_kkt :
    ∃ (uStar : EuclideanSpace ℝ (Fin 2)) (lamStar : Fin 1 → ℝ),
      uStar 0 ∈ Set.Icc (367 / 1000 : ℝ) (370 / 1000) ∧
      uStar 1 ∈ Set.Icc (-394 / 1000 : ℝ) (-392 / 1000) ∧
      illustrativeQuadraticObj 1 uStar ∈ Set.Icc (142 / 1000 : ℝ) (149 / 1000) ∧
      illustrativeQuadraticCon 2 uStar = 0 ∧
      0 < lamStar 0 ∧
      (illustrativeQuadraticProgram 1 2).HasLICQ uStar ∧
      (illustrativeQuadraticProgram 1 2).IsKKTPoint uStar isEmptyElim (Sum.elim 0 lamStar) ∧
      ¬ (illustrativeQuadraticProgram 0 0).IsFeasible uStar ∧
      (domainModifiedRtoProgram (illustrativeQuadraticObj 0) illustrativeBoxCon
        (fun _ : Fin 1 ↦ illustrativeQuadraticCon 0) uStar
        (firstOrderModifier (illustrativeQuadraticObj 1) (illustrativeQuadraticObj 0) uStar)
        (fun _ ↦ zerothOrderModifier (illustrativeQuadraticCon 2)
          (illustrativeQuadraticCon 0) uStar)
        (fun _ ↦ firstOrderModifier (illustrativeQuadraticCon 2)
          (illustrativeQuadraticCon 0) uStar)).IsKKTPoint uStar isEmptyElim
            (Sum.elim 0 lamStar) := by
  let p : ℝ → ℝ := fun t ↦ 4 * t ^ 3 + 3 * t ^ 2 - 2
  obtain ⟨t, ⟨htL, htU⟩, hpt⟩ := intermediate_value_Icc
    (by norm_num : (606 / 1000 : ℝ) ≤ 608 / 1000)
    (by fun_prop : ContinuousOn p (Set.Icc (606 / 1000) (608 / 1000)))
    (by simp only [p, Set.mem_Icc]; norm_num : (0 : ℝ) ∈ Set.Icc (p (606 / 1000)) (p (608 / 1000)))
  let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t ^ 2, t - 1]
  let lamStar : Fin 1 → ℝ := fun _ ↦ 2 * t ^ 2 + t - 1
  have hu0 : uStar 0 = t ^ 2 := rfl
  have hu1 : uStar 1 = t - 1 := rfl
  have hu0_mem : uStar 0 ∈ Set.Icc (367 / 1000 : ℝ) (370 / 1000) := by
    rw [hu0]; exact ⟨by nlinarith, by nlinarith⟩
  have hu1_mem : uStar 1 ∈ Set.Icc (-394 / 1000 : ℝ) (-392 / 1000) := by
    rw [hu1]; exact ⟨by linarith, by linarith⟩
  have hobj_mem : illustrativeQuadraticObj 1 uStar ∈ Set.Icc (142 / 1000 : ℝ) (149 / 1000) := by
    rw [illustrativeQuadraticObj_apply, hu0, hu1]
    have ht2L : (367236 / 1000000 : ℝ) ≤ t ^ 2 := by nlinarith
    have ht2U : t ^ 2 ≤ (369664 / 1000000 : ℝ) := by nlinarith
    have hprodL : (-394 / 1000 : ℝ) * (370 / 1000) ≤ t ^ 2 * (t - 1) := by nlinarith
    have hprodU : t ^ 2 * (t - 1) ≤ (-392 / 1000 : ℝ) * (367 / 1000) := by nlinarith
    have hsq1L : (1348 / 10000 : ℝ) ≤ (t ^ 2) ^ 2 := by nlinarith
    have hsq1U : (t ^ 2) ^ 2 ≤ (1367 / 10000 : ℝ) := by nlinarith
    have hsq2L : (1536 / 10000 : ℝ) ≤ (t - 1) ^ 2 := by nlinarith
    have hsq2U : (t - 1) ^ 2 ≤ (1553 / 10000 : ℝ) := by nlinarith
    exact ⟨by linarith, by linarith⟩
  have hcon_act : illustrativeQuadraticCon 2 uStar = 0 := by
    rw [illustrativeQuadraticCon_apply, hu0, hu1]; ring
  have hlam_pos : 0 < lamStar 0 := by change 0 < 2 * t ^ 2 + t - 1; nlinarith
  have hbox_strict : ∀ j, illustrativeBoxCon j uStar < 0 := by
    rw [Sum.forall]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
    · rw [Fin.zero_eta, illustrativeBoxCon_inl, hu0]; nlinarith
    · rw [Fin.mk_one, illustrativeBoxCon_inl, hu1]; linarith
    · rw [Fin.zero_eta, illustrativeBoxCon_inr, hu0]; nlinarith
    · rw [Fin.mk_one, illustrativeBoxCon_inr, hu1]; linarith
  have hfeas : (illustrativeQuadraticProgram 1 2).IsFeasible uStar := by
    rw [illustrativeQuadraticProgram_def, isFeasible_domainRtoNonlinearProgram_iff]
    exact ⟨fun j ↦ (hbox_strict j).le, fun _ ↦ hcon_act.le⟩
  have hineq_inr : (illustrativeQuadraticProgram 1 2).ineqCon (Sum.inr 0) =
      fun u ↦ -illustrativeQuadraticCon 2 u := by ext u; simp [illustrativeQuadraticProgram_def]
  have hgrad_con : ∇ (fun u ↦ -illustrativeQuadraticCon 2 u) uStar =
      -WithLp.toLp 2 ![-1, 2 * uStar 1 + 2] := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, map_neg,
      show (fun u ↦ -illustrativeQuadraticCon 2 u) = -(illustrativeQuadraticCon 2) from rfl,
      fderiv_neg, ← toDual_gradient, gradient_illustrativeQuadraticCon]
  have hlicq : (illustrativeQuadraticProgram 1 2).HasLICQ uStar := by
    rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]; intro μ lam hact hsum
    have hdom0 : ∀ j, lam (Sum.inl j) = 0 := fun j ↦ hact (Sum.inl j) (by
      simp only [illustrativeQuadraticProgram_def, NonlinearProgram.mem_activeSet_iff,
        domainRtoNonlinearProgram_ineqCon_inl, neg_eq_zero]
      exact ne_of_lt (hbox_strict j))
    have hlam0 : lam (Sum.inr 0) = 0 := by
      have happ := congr_arg (fun L ↦ L (WithLp.toLp 2 ![1, 0])) hsum
      simp only [Fintype.sum_empty, zero_add, Fintype.sum_sum_type, hdom0, zero_smul,
        Finset.sum_const_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hineq_inr, smul_apply, zero_apply, smul_eq_mul, ← toDual_gradient, hgrad_con, map_neg,
        neg_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial] at happ
      change lam (Sum.inr 0) * -(1 * (-1) + 0 * (2 * uStar 1 + 2)) = 0 at happ
      linarith
    refine ⟨funext isEmptyElim, funext ?_⟩
    rintro (j | i)
    · exact hdom0 j
    · fin_cases i; exact hlam0
  have hkkt : (illustrativeQuadraticProgram 1 2).IsKKTPoint uStar isEmptyElim
      (Sum.elim 0 lamStar) := by
    rw [NonlinearProgram.isKKTPoint_iff_gradient]
    refine ⟨hfeas, ?_, ?_, ?_⟩
    · rintro (j | _)
      · simp
      · exact hlam_pos.le
    · rintro (j | i)
      · simp
      · fin_cases i
        rw [Fin.zero_eta, Sum.elim_inr, illustrativeQuadraticProgram_def,
          domainRtoNonlinearProgram_ineqCon_inr, hcon_act, neg_zero, mul_zero]
    · have hobj_eq : (illustrativeQuadraticProgram 1 2).obj = illustrativeQuadraticObj 1 := by
        rw [illustrativeQuadraticProgram_def, domainRtoNonlinearProgram_obj]
      simp only [hobj_eq, Fintype.sum_empty, sub_zero, Fintype.sum_sum_type, Sum.elim_inl,
        Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inr, hineq_inr,
        gradient_illustrativeQuadraticObj, hgrad_con]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          Matrix.cons_val_zero, smul_eq_mul, PiLp.zero_apply, hu0, hu1, lamStar]; ring
      · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, PiLp.zero_apply, hu0, hu1,
          lamStar]
        have hpt' : 4 * t ^ 3 + 3 * t ^ 2 - 2 = 0 := hpt
        linear_combination hpt'
  have hinfeas0 : ¬ (illustrativeQuadraticProgram 0 0).IsFeasible uStar := by
    rw [illustrativeQuadraticProgram_def, isFeasible_domainRtoNonlinearProgram_iff]
    rintro ⟨_, h0⟩; have hc0 := h0 0
    rw [illustrativeQuadraticCon_apply, hu0, hu1] at hc0; nlinarith
  have hkkt_mod : (domainModifiedRtoProgram (illustrativeQuadraticObj 0) illustrativeBoxCon
      (fun _ : Fin 1 ↦ illustrativeQuadraticCon 0) uStar
      (firstOrderModifier (illustrativeQuadraticObj 1) (illustrativeQuadraticObj 0) uStar)
      (fun _ ↦ zerothOrderModifier (illustrativeQuadraticCon 2)
        (illustrativeQuadraticCon 0) uStar)
      (fun _ ↦ firstOrderModifier (illustrativeQuadraticCon 2)
        (illustrativeQuadraticCon 0) uStar)).IsKKTPoint uStar isEmptyElim
          (Sum.elim 0 lamStar) :=
    (kktPoint_domainModified_iff_plant
      (((contDiff_illustrativeQuadraticObj (n := 1) 0).differentiable one_ne_zero) uStar)
      (fun _ ↦ ((contDiff_illustrativeQuadraticCon (n := 1) 0).differentiable one_ne_zero) uStar)
      (fun _ ↦ rfl) rfl (fun _ ↦ rfl) isEmptyElim 0 lamStar).mpr hkkt
  exact ⟨uStar, lamStar, hu0_mem, hu1_mem, hobj_mem, hcon_act, hlam_pos, hlicq, hkkt, hinfeas0,
    hkkt_mod⟩

end Papers.arxiv_2009_08819
