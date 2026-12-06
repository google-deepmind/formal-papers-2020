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

public import Papers.arxiv_2009_08819.GlobalConvergence
public import Papers.arxiv_2009_08819.IllustrativeExample
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Criticality-Step and Trust-Region Cap Counterexamples and Non-Vacuity Witnesses

This module establishes explicit witnesses on `EuclideanSpace ℝ (Fin 2)` for the MA-GP-TR
trust-region algorithm (Section 3.1, Algorithm 1 of `arXiv:2009.08819v2`), proved completely under
standard Lean axioms:

1. `single_if_criticality_counterexample`: executing Step 1 of Algorithm 1 (line 347) as a single
   `If` contraction rather than a `while` criticality loop can fail to converge to a stationary
   point even when the plant cost and affine models satisfy `PlantRegularity`,
   `IsUniformlyFullyLinear`, and strict parameter bounds `0 < Δ₀ < Δmax`.
2. `step6_uncapped_exceeds_Δmax_counterexample`: executing Step 6 (line 364) without the upper cap
   `min (γinc * ΔTilde k) Δmax` can produce `Δ 1 > Δmax` even when `0 < Δ₀ < Δmax`,
   `PlantRegularity`, `IsUniformlyFullyLinear`, and the criticality loop hold.
3. `exists_nontrivial_unconstrained_magptr_run`: a non-degenerate quadratic RTO run starting away
   from `uStar ≠ 0` with nonzero plant-model mismatch that simultaneously satisfies all hypotheses
   of `global_convergence_unconstrained_rto`.
4. `plantRegularity_illustrativeQuadraticObj`: verifies `PlantRegularity` for the illustrative
   quadratic benchmark objective `illustrativeQuadraticObj θ₁` when `|θ₁| ≤ 2`.

## Source correspondence

- `CACE_revision1.tex` (`arXiv:2009.08819v2`), Section 3.1 (Algorithm 1, Step 1 line 347 and
  Step 6 line 364), Section 3.2 (Eq. (11), lines 435–440), and Appendix A (Assumptions A.1–A.2,
  lines 794–805; unnumbered global convergence statement, line 809).

## Formalization notes

In `CACE_revision1.tex` (`arXiv:2009.08819v2`), Step 1 of Algorithm 1 (line 347) is stated as a
single `If` contraction (`Δ ← γ_red Δ` once when `Δ > α ‖∇_red m_k(u^k)‖`, where `α` is also
written `μ` on lines 380 and 397), rather than a `while` criticality loop enforcing
$\tilde{\Delta}^k \le \alpha \|\nabla m_k(u^k)\|$, and Step 6 (line 364) omits the cap
$\min(\gamma_{\mathrm{inc}} \tilde{\Delta}^k, \Delta_{\max})$. The theorems
`single_if_criticality_counterexample` and `step6_uncapped_exceeds_Δmax_counterexample` exhibit
explicit counterexamples to both literal printed updates.
-/

public section

namespace Papers.arxiv_2009_08819

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Smoothness and Lipschitz Gradient of `x ↦ √(1 + ‖x‖²)` -/

private lemma hasGradientAt_sqrt_one_add_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u : E) :
    HasGradientAt (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2))
      ((1 / Real.sqrt (1 + ‖u‖ ^ 2)) • u) u := by
  have hpos : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hsq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    refine (hasStrictFDerivAt_norm_sq u).hasFDerivAt.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hadd : HasFDerivAt (fun x : E ↦ 1 + ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u :=
    hsq.const_add 1
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 + ‖u‖ ^ 2))) (1 + ‖u‖ ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  have hcomp : HasFDerivAt (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2))
      ((1 / (2 * Real.sqrt (1 + ‖u‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ u)) u :=
    hsqrt.comp_hasFDerivAt u hadd
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  have hsr : Real.sqrt (1 + ‖u‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsr]

private lemma contDiff_sqrt_one_add_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ 1 (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hnorm : ContDiffAt ℝ 1 (fun y : E ↦ 1 + ‖y‖ ^ 2) x :=
    (contDiff_const.add (contDiff_norm_sq (𝕜 := ℝ))).contDiffAt
  exact (Real.contDiffAt_sqrt hpos.ne').comp x hnorm

private lemma lipschitzWith_grad_sqrt_one_add_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    LipschitzWith (2 : NNReal) (gradient (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2))) := by
  have hgrad : gradient (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2)) =
      fun x ↦ (1 / Real.sqrt (1 + ‖x‖ ^ 2)) • x :=
    gradient_eq hasGradientAt_sqrt_one_add_norm_sq
  rw [hgrad]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  set sx := Real.sqrt (1 + ‖x‖ ^ 2)
  set sy := Real.sqrt (1 + ‖y‖ ^ 2)
  have hsx_ge1 : 1 ≤ sx := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖x‖])
  have hsy_ge1 : 1 ≤ sy := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])
  have hsx_pos : 0 < sx := lt_of_lt_of_le zero_lt_one hsx_ge1
  have hsy_pos : 0 < sy := lt_of_lt_of_le zero_lt_one hsy_ge1
  have hnorm_y_le : ‖y‖ ≤ sy := by
    have : ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 := by linarith
    simpa [Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt this
  have hdiff_s : |sy - sx| ≤ ‖x - y‖ := by
    have hsq : sy ^ 2 - sx ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
      have h1 : sx ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
      have h2 : sy ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
      linarith
    have hfac : (sy - sx) * (sy + sx) = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) := by linarith
    have habs : |sy - sx| * (sy + sx) = |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) := by
      have h1 : |(sy - sx) * (sy + sx)| = |(‖y‖ - ‖x‖) * (‖y‖ + ‖x‖)| := congrArg abs hfac
      rw [abs_mul, abs_mul, abs_of_pos (add_pos hsy_pos hsx_pos),
        abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))] at h1
      exact h1
    have hnx_le : ‖x‖ ≤ sx := by
      have : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith
      simpa [Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt this
    have hsum_le : ‖y‖ + ‖x‖ ≤ sy + sx := add_le_add hnorm_y_le hnx_le
    have hnyx : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le x y
    have hmul_le : |sy - sx| * (sy + sx) ≤ ‖x - y‖ * (sy + sx) := by
      calc |sy - sx| * (sy + sx) = |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) := habs
        _ ≤ ‖x - y‖ * (‖y‖ + ‖x‖) := mul_le_mul_of_nonneg_right hnyx (by positivity)
        _ ≤ ‖x - y‖ * (sy + sx) := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
    exact le_of_mul_le_mul_right hmul_le (add_pos hsy_pos hsx_pos)
  have hsplit : (1 / sx) • x - (1 / sy) • y =
      (1 / sx) • (x - y) + ((sy - sx) / (sx * sy)) • y := by
    rw [smul_sub]
    have hcoef : (1 / sx - 1 / sy : ℝ) = (sy - sx) / (sx * sy) := by
      field_simp [hsx_pos.ne', hsy_pos.ne']
    calc (1 / sx) • x - (1 / sy) • y
        = (1 / sx) • x - (1 / sx) • y + ((1 / sx) - (1 / sy)) • y := by
          rw [sub_smul]; abel
      _ = (1 / sx) • x - (1 / sx) • y + ((sy - sx) / (sx * sy)) • y := by rw [hcoef]
  rw [hsplit]
  have h1 : ‖(1 / sx) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hsx_pos.le)]
    have hinv : 1 / sx ≤ 1 := div_le_one_of_le₀ hsx_ge1 hsx_pos.le
    nlinarith [norm_nonneg (x - y)]
  have h2 : ‖((sy - sx) / (sx * sy)) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hsx_pos hsy_pos)]
    have hfrac : |sy - sx| / (sx * sy) * ‖y‖ ≤ |sy - sx| := by
      have : |sy - sx| * ‖y‖ ≤ |sy - sx| * (sx * sy) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith
      rwa [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hsx_pos hsy_pos)]
    exact le_trans hfrac hdiff_s
  calc ‖(1 / sx) • (x - y) + ((sy - sx) / (sx * sy)) • y‖
      ≤ ‖(1 / sx) • (x - y)‖ + ‖((sy - sx) / (sx * sy)) • y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h1 h2
    _ = ((2 : NNReal) : ℝ) * ‖x - y‖ := by norm_num; ring

/-! ### 2. Single-`If` Criticality Counterexample (Formalization Note Witness) -/

/-- **Counterexample to the single-`If` criticality step in Algorithm 1**: If Step 1 of
Algorithm 1 performs only a single `If` contraction
`ΔTilde k = if Δ k > μ ‖∇ m_k(u^k)‖ then γ_red * Δ k else Δ k` (as written literally in
Section 3.1, Algorithm 1, line 347, with parameter `α` denoted `μ` here), then there exists an
unconstrained noiseless instance on `EuclideanSpace ℝ (Fin 2)` with `G₀p u = √(1 + ‖u‖²)`,
`0 < Δ₀ < Δmax`, valid trust-region parameters, `PlantRegularity`, `IsUniformlyFullyLinear`, and
every step of single-`If` Algorithm 1, whose iterates remain on spheres `‖u k‖ = 10 + 2⁻ᵏ` with
`‖∇ G₀p(u k)‖ ≥ 10 / √101 > 0` for all `k : ℕ`. -/
theorem single_if_criticality_counterexample :
    ∃ (Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ)
      (G₀p : EuclideanSpace ℝ (Fin 2) → ℝ)
      (m : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (u d : ℕ → EuclideanSpace ℝ (Fin 2))
      (Δ ΔTilde : ℕ → ℝ),
      0 < Δ₀ ∧ Δ₀ < Δmax ∧ 0 < η₁ ∧ η₁ < η₂ ∧ η₂ < 1 ∧
      0 < γred ∧ γred < 1 ∧ 1 < γinc ∧ 0 < μ ∧
      PlantRegularity G₀p ∧
      IsUniformlyFullyLinear G₀p m u ΔTilde ∧
      Δ 0 = Δ₀ ∧
      (∀ k : ℕ,
        ΔTilde k = (if Δ k > μ * ‖gradient (m k) (u k)‖ then γred * Δ k else Δ k) ∧
        d k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ΔTilde k) ∧
        IsMinOn (fun δ ↦ m k (u k + δ))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ΔTilde k)) (d k) ∧
        (let ρ := meritRatio G₀p (m k) (u k) (d k)
         if ρ > η₂ ∧ ‖d k‖ = ΔTilde k then
           Δ (k + 1) = min (γinc * ΔTilde k) Δmax ∧ u (k + 1) = u k + d k
         else if ρ < η₁ then
           Δ (k + 1) = γred * ΔTilde k ∧ u (k + 1) = u k
         else
           Δ (k + 1) = ΔTilde k ∧ u (k + 1) = u k + d k)) ∧
      (∀ k : ℕ, 10 / Real.sqrt 101 ≤ ‖gradient G₀p (u k)‖) := by
  let G₀p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sqrt (1 + ‖x‖ ^ 2)
  let r : ℕ → ℝ := fun k ↦ 10 + (1 / 2 : ℝ) ^ k
  have hr_gt10 : ∀ k, 10 < r k := fun k ↦ by
    dsimp only [r]
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  have hr_dec : ∀ k, r (k + 1) < r k := fun k ↦ by
    dsimp only [r]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rw [pow_succ]
    linarith
  have hr_step_le : ∀ k, r k - r (k + 1) ≤ 1 := fun k ↦ by
    dsimp only [r]
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith
  let rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    WithLp.toLp 2 ![-(v 1), v 0]
  have hrot_norm : ∀ v, ‖rot90 v‖ = ‖v‖ := by
    intro v
    have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rot90,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (rot90 v), norm_nonneg v]
  have hrot_inner : ∀ v, ⟪v, rot90 v⟫_ℝ = 0 := by
    intro v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  let α : ℕ → ℝ := fun k ↦ (r k ^ 2 + r (k + 1) ^ 2 - 100) / (2 * r k)
  let β : ℕ → ℝ := fun k ↦ Real.sqrt (r (k + 1) ^ 2 - α k ^ 2)
  have hα_sq_le : ∀ k, α k ^ 2 ≤ r (k + 1) ^ 2 := by
    intro k
    have hrk : 10 < r k := hr_gt10 k
    have hrk1 : 10 < r (k + 1) := hr_gt10 (k + 1)
    have hdiff : r k - r (k + 1) ≤ 1 := hr_step_le k
    have hdiff0 : 0 < r k - r (k + 1) := sub_pos.mpr (hr_dec k)
    have hnum_le : r k ^ 2 + r (k + 1) ^ 2 - 100 ≤ 2 * r k * r (k + 1) := by nlinarith
    have hnum_ge : -(2 * r k * r (k + 1)) ≤ r k ^ 2 + r (k + 1) ^ 2 - 100 := by nlinarith
    have hpos : 0 < 2 * r k := by linarith
    have hle1 : α k ≤ r (k + 1) := (div_le_iff₀ hpos).mpr (by linarith)
    have hge1 : -(r (k + 1)) ≤ α k := (le_div_iff₀ hpos).mpr (by linarith)
    nlinarith
  let stepFn : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k v ↦
    (α k / r k) • v + (β k / r k) • rot90 v
  let u : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (r 0 • EuclideanSpace.single 0 (1 : ℝ)) (fun k uk ↦ stepFn k uk)
  have hu_norm : ∀ k, ‖u k‖ = r k := by
    intro k
    induction k with
    | zero =>
      change ‖r 0 • EuclideanSpace.single 0 (1 : ℝ)‖ = r 0
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr_gt10 0])]
      simp [EuclideanSpace.single]
    | succ k ih =>
      change ‖stepFn k (u k)‖ = r (k + 1)
      have hrk : 0 < r k := by linarith [hr_gt10 k]
      have hsq : ‖stepFn k (u k)‖ ^ 2 = r (k + 1) ^ 2 := by
        dsimp only [stepFn]
        rw [norm_add_sq_real, norm_smul, norm_smul, hrot_norm, ih,
          inner_smul_left, inner_smul_right, hrot_inner, mul_zero, mul_zero, mul_zero, add_zero]
        simp only [Real.norm_eq_abs, mul_pow, sq_abs]
        have hβsq : β k ^ 2 = r (k + 1) ^ 2 - α k ^ 2 :=
          Real.sq_sqrt (sub_nonneg.mpr (hα_sq_le k))
        have hcalc : (α k / r k) ^ 2 * r k ^ 2 + (β k / r k) ^ 2 * r k ^ 2 =
            α k ^ 2 + β k ^ 2 := by
          field_simp [hrk.ne']
        rw [hcalc, hβsq]
        ring
      nlinarith [norm_nonneg (stepFn k (u k)), hr_gt10 (k + 1)]
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ u (k + 1) - u k
  have hd_norm : ∀ k, ‖d k‖ = 10 := by
    intro k
    have hrk : 0 < r k := by linarith [hr_gt10 k]
    have hsq : ‖d k‖ ^ 2 = 100 := by
      have hdk : d k = ((α k - r k) / r k) • u k + (β k / r k) • rot90 (u k) := by
        change stepFn k (u k) - u k = _
        dsimp only [stepFn]
        rw [sub_div, div_self hrk.ne', sub_smul, one_smul]
        abel
      rw [hdk, norm_add_sq_real, norm_smul, norm_smul, hrot_norm, hu_norm k,
        inner_smul_left, inner_smul_right, hrot_inner, mul_zero, mul_zero, mul_zero, add_zero]
      simp only [Real.norm_eq_abs, mul_pow, sq_abs]
      have hβsq : β k ^ 2 = r (k + 1) ^ 2 - α k ^ 2 :=
        Real.sq_sqrt (sub_nonneg.mpr (hα_sq_le k))
      have hcalc : ((α k - r k) / r k) ^ 2 * r k ^ 2 + (β k / r k) ^ 2 * r k ^ 2 =
          (α k - r k) ^ 2 + β k ^ 2 := by
        field_simp [hrk.ne']
      rw [hcalc, hβsq]
      have hα_mul : 2 * r k * α k = r k ^ 2 + r (k + 1) ^ 2 - 100 := by
        dsimp only [α]
        field_simp [hrk.ne']
      linarith
    nlinarith [norm_nonneg (d k)]
  let ΔG : ℕ → ℝ := fun k ↦ G₀p (u k) - G₀p (u (k + 1))
  have hΔG_pos : ∀ k, 0 < ΔG k := by
    intro k
    dsimp only [ΔG, G₀p]
    rw [hu_norm k, hu_norm (k + 1)]
    have hlt : 1 + r (k + 1) ^ 2 < 1 + r k ^ 2 := by
      nlinarith [hr_dec k, hr_gt10 (k + 1)]
    exact sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) hlt)
  have hG₀p_lip1 : ∀ x y : EuclideanSpace ℝ (Fin 2), |G₀p x - G₀p y| ≤ ‖x - y‖ := by
    intro x y
    dsimp only [G₀p]
    set sx := Real.sqrt (1 + ‖x‖ ^ 2)
    set sy := Real.sqrt (1 + ‖y‖ ^ 2)
    have hsx_ge : ‖x‖ ≤ sx := by
      have : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith
      simpa [Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt this
    have hsy_ge : ‖y‖ ≤ sy := by
      have : ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 := by linarith
      simpa [Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt this
    have hpos : 0 < sx + sy := by
      have h1 : 0 < sx := Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 < sy := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hsq : sx ^ 2 - sy ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hfac : (sx - sy) * (sx + sy) = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by linarith
    have habs : |sx - sy| * (sx + sy) = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      have h1 := congrArg abs hfac
      rw [abs_mul, abs_mul, abs_of_pos hpos,
        abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))] at h1
      exact h1
    have hmul : |sx - sy| * (sx + sy) ≤ ‖x - y‖ * (sx + sy) := by
      calc |sx - sy| * (sx + sy) = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := habs
        _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) :=
            mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) (by positivity)
        _ ≤ ‖x - y‖ * (sx + sy) :=
            mul_le_mul_of_nonneg_left (add_le_add hsx_ge hsy_ge) (norm_nonneg _)
    exact le_of_mul_le_mul_right hmul hpos
  have hΔG_le10 : ∀ k, ΔG k ≤ 10 := by
    intro k
    have h1 := hG₀p_lip1 (u k) (u (k + 1))
    rw [abs_of_pos (hΔG_pos k)] at h1
    have h2 : ‖u k - u (k + 1)‖ = 10 := by
      rw [norm_sub_rev]
      exact hd_norm k
    linarith
  let m : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦
    G₀p (u k) - (ΔG k / 100) * ⟪d k, x - u k⟫_ℝ
  let Δ : ℕ → ℝ := fun _ ↦ 20
  let ΔTilde : ℕ → ℝ := fun _ ↦ 10
  have hgrad_G₀p : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient G₀p x = (1 / Real.sqrt (1 + ‖x‖ ^ 2)) • x :=
    fun x ↦ (hasGradientAt_sqrt_one_add_norm_sq x).gradient
  have hgrad_G₀p_le1 : ∀ x : EuclideanSpace ℝ (Fin 2), ‖gradient G₀p x‖ ≤ 1 := by
    intro x
    rw [hgrad_G₀p x, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnx : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
      have : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith
      simpa [Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt this
    have hpos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [one_div_mul_eq_div]
    exact (div_le_one hpos).mpr hnx
  have hm_hasGrad : ∀ k x, HasGradientAt (m k) (-(ΔG k / 100) • d k) x := by
    intro k x
    rw [hasGradientAt_iff_hasFDerivAt]
    have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - u k)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const (u k)
    have hinn : HasFDerivAt (fun y ↦ ⟪d k, y - u k⟫_ℝ) (innerSL ℝ (d k)) x := by
      convert! (innerSL ℝ (d k)).hasFDerivAt.comp x hid using 1
    have hmul : HasFDerivAt (fun y ↦ (ΔG k / 100) * ⟪d k, y - u k⟫_ℝ)
        ((ΔG k / 100) • innerSL ℝ (d k)) x := hinn.const_mul (ΔG k / 100)
    have hsub : HasFDerivAt (m k) (0 - (ΔG k / 100) • innerSL ℝ (d k)) x :=
      (hasFDerivAt_const (G₀p (u k)) x).sub hmul
    convert hsub using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, sub_apply,
      zero_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    ring
  have hm_grad : ∀ k x, gradient (m k) x = -(ΔG k / 100) • d k :=
    fun k x ↦ (hm_hasGrad k x).gradient
  have hm_contDiff : ∀ k, ContDiff ℝ 1 (m k) := by
    intro k
    have hsub : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - u k) :=
      contDiff_id.sub contDiff_const
    have hinn : ContDiff ℝ 1 (fun y ↦ ⟪d k, y - u k⟫_ℝ) :=
      (innerSL ℝ (d k)).contDiff.comp hsub
    exact contDiff_const.sub (contDiff_const.mul hinn)
  refine ⟨20, 40, 1 / 4, 3 / 4, 1 / 2, 2, 1, G₀p, m, u, d, Δ, ΔTilde,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, rfl, ?_, ?_⟩
  · rw [plantRegularity_iff]
    refine ⟨2, by norm_num, contDiff_sqrt_one_add_norm_sq,
      lipschitzWith_grad_sqrt_one_add_norm_sq, ⟨0, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    exact Real.sqrt_nonneg _
  · rw [isUniformlyFullyLinear_iff]
    refine ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, fun k ↦ ?_⟩
    refine ⟨hm_contDiff k, ?_, fun δ hδ ↦ ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [hm_grad k x, hm_grad k y, dist_self]
      positivity
    · have hδ10 : ‖δ‖ ≤ 10 := hδ
      have hgm_le1 : ‖gradient (m k) (u k + δ)‖ ≤ 1 := by
        rw [hm_grad k (u k + δ), norm_smul, norm_neg,
          Real.norm_of_nonneg (by linarith [hΔG_pos k]), hd_norm k]
        linarith [hΔG_le10 k]
      refine ⟨?_, ?_⟩
      · calc ‖gradient G₀p (u k + δ) - gradient (m k) (u k + δ)‖
            ≤ ‖gradient G₀p (u k + δ)‖ + ‖gradient (m k) (u k + δ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hgrad_G₀p_le1 _) hgm_le1
          _ ≤ 1 * ΔTilde k := by simp only [ΔTilde]; norm_num
      · have hdiff : G₀p (u k + δ) - m k (u k + δ) =
            (G₀p (u k + δ) - G₀p (u k)) + (ΔG k / 100) * ⟪d k, δ⟫_ℝ := by
          simp only [m, add_sub_cancel_left]
          ring
        rw [hdiff]
        have h1 : |G₀p (u k + δ) - G₀p (u k)| ≤ 10 := by
          have := hG₀p_lip1 (u k + δ) (u k)
          rw [add_sub_cancel_left] at this
          linarith
        have h2 : |(ΔG k / 100) * ⟪d k, δ⟫_ℝ| ≤ 10 := by
          rw [abs_mul, abs_of_pos (by linarith [hΔG_pos k])]
          have hcs : |⟪d k, δ⟫_ℝ| ≤ ‖d k‖ * ‖δ‖ := abs_real_inner_le_norm (d k) δ
          have hbd : |⟪d k, δ⟫_ℝ| ≤ 100 := by
            rw [hd_norm k] at hcs
            nlinarith [norm_nonneg δ]
          have hprod : ΔG k * |⟪d k, δ⟫_ℝ| ≤ 10 * 100 := by
            nlinarith [hΔG_pos k, hΔG_le10 k, abs_nonneg ⟪d k, δ⟫_ℝ]
          linarith
        calc |(G₀p (u k + δ) - G₀p (u k)) + (ΔG k / 100) * ⟪d k, δ⟫_ℝ|
            ≤ |G₀p (u k + δ) - G₀p (u k)| + |(ΔG k / 100) * ⟪d k, δ⟫_ℝ| := abs_add_le _ _
          _ ≤ 10 + 10 := add_le_add h1 h2
          _ ≤ 1 * (ΔTilde k) ^ 2 := by simp only [ΔTilde]; norm_num
  · intro k
    have hgm_norm : ‖gradient (m k) (u k)‖ = ΔG k / 10 := by
      rw [hm_grad k (u k), norm_smul, norm_neg,
        Real.norm_of_nonneg (by linarith [hΔG_pos k]), hd_norm k]
      ring
    have hcrit_gt : Δ k > 1 * ‖gradient (m k) (u k)‖ := by
      rw [hgm_norm]
      simp only [Δ]
      linarith [hΔG_le10 k]
    have hρ_eq : meritRatio G₀p (m k) (u k) (d k) = 1 := by
      have hm_pred : m k (u k) - m k (u k + d k) = ΔG k := by
        simp only [m, sub_self, inner_zero_right, mul_zero, sub_zero, add_sub_cancel_left,
          real_inner_self_eq_norm_sq, hd_norm k]
        ring
      have hact : G₀p (u k) - G₀p (u k + d k) = ΔG k := by
        have : u k + d k = u (k + 1) := by simp only [d]; abel
        rw [this]
      rw [meritRatio_of_pos (by rw [hm_pred]; exact hΔG_pos k), hact, hm_pred,
        div_self (hΔG_pos k).ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcrit_gt).elim)]
      simp only [ΔTilde, Δ]
      norm_num
    · rw [Metric.mem_closedBall, dist_zero_right, hd_norm k]
    · intro δ hδ
      have hδ10 : ‖δ‖ ≤ 10 := by simpa [Metric.mem_closedBall, dist_zero_right, ΔTilde] using hδ
      simp only [Set.mem_ofPred_eq, m, add_sub_cancel_left]
      have hcs : ⟪d k, δ⟫_ℝ ≤ 100 := by
        have := real_inner_le_norm (d k) δ
        rw [hd_norm k] at this
        nlinarith [norm_nonneg δ]
      have hdd : ⟪d k, d k⟫_ℝ = 100 := by
        rw [real_inner_self_eq_norm_sq, hd_norm k]
        norm_num
      rw [hdd]
      have hpos : 0 < ΔG k / 100 := by linarith [hΔG_pos k]
      nlinarith
    · dsimp only
      rw [hρ_eq, hd_norm k]
      have hcond : (1 : ℝ) > 3 / 4 ∧ (10 : ℝ) = ΔTilde k := by simp only [ΔTilde]; norm_num
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim)]
      refine ⟨?_, ?_⟩
      · simp only [Δ, ΔTilde]; norm_num
      · simp only [d]; abel
  · intro k
    rw [hgrad_G₀p (u k), norm_smul, Real.norm_of_nonneg (by positivity), hu_norm k,
      one_div_mul_eq_div]
    have hr10 : 10 < r k := hr_gt10 k
    have hpos1 : 0 < Real.sqrt 101 := Real.sqrt_pos.mpr (by norm_num)
    have hpos2 : 0 < Real.sqrt (1 + r k ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hsq : (10 * Real.sqrt (1 + r k ^ 2)) ^ 2 ≤ (r k * Real.sqrt 101) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      nlinarith
    nlinarith [mul_pos (show (0 : ℝ) < 10 by norm_num) hpos2,
      mul_pos (show (0 : ℝ) < r k by linarith) hpos1]

/-! ### 3. Uncapped Step-6 Trust-Region Expansion Counterexample (Formalization Note Witness) -/

/-- **Counterexample to uncapped Step 6 in Algorithm 1**: If Step 6 of Algorithm 1 (line 364)
updates `Δ (k + 1) = γinc * ΔTilde k` without the upper cap `min (γinc * ΔTilde k) Δmax`, then
even under strict parameter bounds `0 < Δ₀ < Δmax`, `PlantRegularity`, `IsUniformlyFullyLinear`,
and the full criticality loop, the trust-region radius can exceed `Δmax` (`Δmax < Δ 1`). -/
theorem step6_uncapped_exceeds_Δmax_counterexample :
    ∃ (Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ)
      (G₀p : EuclideanSpace ℝ (Fin 2) → ℝ)
      (m : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (u d : ℕ → EuclideanSpace ℝ (Fin 2))
      (Δ ΔTilde : ℕ → ℝ),
      0 < Δ₀ ∧ Δ₀ < Δmax ∧ 0 < η₁ ∧ η₁ < η₂ ∧ η₂ < 1 ∧
      0 < γred ∧ γred < 1 ∧ 1 < γinc ∧ 0 < μ ∧
      PlantRegularity G₀p ∧
      IsUniformlyFullyLinear G₀p m u ΔTilde ∧
      Δ 0 = Δ₀ ∧
      (∀ k : ℕ,
        0 ≤ ΔTilde k ∧
        ΔTilde k ≤ Δ k ∧
        ΔTilde k ≤ μ * ‖gradient (m k) (u k)‖ ∧
        (Δ k ≤ μ * ‖gradient (m k) (u k)‖ → ΔTilde k = Δ k) ∧
        (Δ k > μ * ‖gradient (m k) (u k)‖ →
          γred * μ * ‖gradient (m k) (u k)‖ ≤ ΔTilde k) ∧
        d k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ΔTilde k) ∧
        IsMinOn (fun δ ↦ m k (u k + δ))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ΔTilde k)) (d k) ∧
        (let ρ := meritRatio G₀p (m k) (u k) (d k)
         if ρ > η₂ ∧ ‖d k‖ = ΔTilde k then
           Δ (k + 1) = γinc * ΔTilde k ∧ u (k + 1) = u k + d k
         else if ρ < η₁ then
           Δ (k + 1) = γred * ΔTilde k ∧ u (k + 1) = u k
         else
           Δ (k + 1) = ΔTilde k ∧ u (k + 1) = u k + d k)) ∧
      Δmax < Δ 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let G₀p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let m : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ G₀p
  have hgrad_G₀p : ∀ x : EuclideanSpace ℝ (Fin 2), gradient G₀p x = x := by
    intro x
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hmul : HasFDerivAt G₀p ((1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ x)) x :=
      hsq.const_mul (1 / 2 : ℝ)
    convert hmul using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  have hG₀p_contDiff : ContDiff ℝ 1 G₀p :=
    contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ))
  have hG₀p_lip : LipschitzWith (1 : NNReal) (gradient G₀p) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hgrad_G₀p x, hgrad_G₀p y]
    simp
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    match k with
    | 0 => (2 : ℝ) • e₀
    | 1 => (1 / 2 : ℝ) • e₀
    | _ + 2 => 0
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    match k with
    | 0 => -(3 / 2 : ℝ) • e₀
    | 1 => -(1 / 2 : ℝ) • e₀
    | _ + 2 => 0
  let Δ : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 3 / 2
    | 1 => 3
    | 2 => 1
    | _ + 3 => 0
  let ΔTilde : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 3 / 2
    | 1 => 1 / 2
    | _ + 2 => 0
  refine ⟨3 / 2, 2, 1 / 4, 3 / 4, 1 / 2, 2, 1, G₀p, m, u, d, Δ, ΔTilde,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, rfl, ?_, by norm_num [Δ]⟩
  · rw [plantRegularity_iff]
    refine ⟨1, by norm_num, hG₀p_contDiff, hG₀p_lip, ⟨0, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    positivity
  · rw [isUniformlyFullyLinear_iff]
    refine ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, fun _ ↦ ⟨hG₀p_contDiff, hG₀p_lip, fun _ _ ↦ ?_⟩⟩
    simp [m]
  · intro k
    match k with
    | 0 =>
      have hgu0_norm : ‖gradient (m 0) (u 0)‖ = 2 := by
        simp only [m, hgrad_G₀p, u, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          he₀_norm, mul_one]
      have hd0_norm : ‖d 0‖ = 3 / 2 := by
        simp only [d, norm_smul, norm_neg,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), he₀_norm, mul_one]
      have hu0_step : u 0 + d 0 = u 1 := by
        simp only [u, d]; module
      have hpred0 : m 0 (u 0) - m 0 (u 0 + d 0) = 15 / 8 := by
        rw [hu0_step]
        simp only [m, G₀p, u, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he₀_norm]
        norm_num
      have hρ0 : meritRatio G₀p (m 0) (u 0) (d 0) = 1 := by
        rw [meritRatio_of_pos (by linarith), show m 0 = G₀p from rfl, div_self (by linarith)]
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgu0_norm]; simp only [ΔTilde]; norm_num
      · intro _; rfl
      · intro hgt; rw [hgu0_norm] at hgt; simp only [Δ] at hgt; linarith
      · rw [Metric.mem_closedBall, dist_zero_right, hd0_norm]
      · intro δ hδ
        have hδle : ‖δ‖ ≤ 3 / 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right, ΔTilde] using hδ
        simp only [Set.mem_ofPred_eq, m, G₀p, hu0_step]
        have htri : 1 / 2 ≤ ‖u 0 + δ‖ := by
          have hrev := norm_sub_norm_le (u 0) (-δ)
          rw [sub_neg_eq_add, norm_neg, show ‖u 0‖ = 2 by
            simp [u, norm_smul, he₀_norm]] at hrev
          linarith
        have hnorm1 : ‖u 1‖ = 1 / 2 := by simp [u, norm_smul, he₀_norm]
        rw [hnorm1]
        nlinarith [norm_nonneg (u 0 + δ)]
      · dsimp only
        rw [hρ0, hd0_norm]
        have hcond : (1 : ℝ) > 3 / 4 ∧ (3 / 2 : ℝ) = ΔTilde 0 := by
          simp only [ΔTilde]; norm_num
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim)]
        exact ⟨by simp only [Δ, ΔTilde]; norm_num, hu0_step.symm⟩
    | 1 =>
      have hgu1_norm : ‖gradient (m 1) (u 1)‖ = 1 / 2 := by
        simp only [m, hgrad_G₀p, u, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          he₀_norm, mul_one]
      have hd1_norm : ‖d 1‖ = 1 / 2 := by
        simp only [d, norm_smul, norm_neg,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he₀_norm, mul_one]
      have hu1_step : u 1 + d 1 = u 2 := by
        simp only [u, d]; module
      have hpred1 : m 1 (u 1) - m 1 (u 1 + d 1) = 1 / 8 := by
        rw [hu1_step]
        simp only [m, G₀p, u, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          he₀_norm, norm_zero]
        norm_num
      have hρ1 : meritRatio G₀p (m 1) (u 1) (d 1) = 1 := by
        rw [meritRatio_of_pos (by linarith), show m 1 = G₀p from rfl, div_self (by linarith)]
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgu1_norm]; simp only [ΔTilde]; norm_num
      · intro hle; rw [hgu1_norm] at hle; simp only [Δ] at hle; linarith
      · intro _; rw [hgu1_norm]; simp only [ΔTilde]; norm_num
      · rw [Metric.mem_closedBall, dist_zero_right, hd1_norm]
      · intro δ _
        simp only [Set.mem_ofPred_eq, m, G₀p, hu1_step]
        have hu20 : u 2 = 0 := rfl
        rw [hu20, norm_zero]
        norm_num
      · dsimp only
        rw [hρ1, hd1_norm]
        have hcond : (1 : ℝ) > 3 / 4 ∧ (1 / 2 : ℝ) = ΔTilde 1 := by
          simp only [ΔTilde]; norm_num
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim)]
        exact ⟨by simp only [Δ, ΔTilde]; norm_num, hu1_step.symm⟩
    | k + 2 =>
      have hgu : gradient (m (k + 2)) (u (k + 2)) = 0 := by
        simp [m, hgrad_G₀p, u]
      have hρ0 : meritRatio G₀p (m (k + 2)) (u (k + 2)) (d (k + 2)) = 0 := by
        apply meritRatio_of_nonpos
        simp [d]
      have hΔ_nonneg : 0 ≤ Δ (k + 2) := by
        cases k <;> simp [Δ]
      refine ⟨le_rfl, hΔ_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgu, norm_zero, mul_zero]
      · intro hle
        rw [hgu, norm_zero, mul_zero] at hle
        exact le_antisymm hΔ_nonneg hle
      · intro _; rw [hgu, norm_zero, mul_zero]
      · simp [d, ΔTilde]
      · intro δ _
        simp only [Set.mem_ofPred_eq, m, G₀p, d, u, add_zero, norm_zero]
        norm_num
      · dsimp only
        rw [hρ0]
        have hnot1 : ¬((0 : ℝ) > 3 / 4 ∧ ‖d (k + 2)‖ = ΔTilde (k + 2)) := by
          intro h; linarith [h.1]
        have hcond2 : (0 : ℝ) < 1 / 4 := by norm_num
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hcond2).elim)]
        refine ⟨?_, ?_⟩
        · cases k <;> simp [Δ, ΔTilde]
        · simp [u]

/-! ### 4. Nontrivial Unconstrained Quadratic RTO Witness (Non-Vacuity) -/

/-- **Non-vacuity witness**: Constructs an explicit non-degenerate unconstrained quadratic RTO
problem on `EuclideanSpace ℝ (Fin 2)` with nonzero plant-model mismatch
(`G₀p u = (1/2) ‖u - uStar‖²`, nominal model `G₀ u = (1/2) ‖u‖²`, modified model
`m k u = G₀ u - ⟪uStar, u⟫ + (1/2) ‖uStar‖² = G₀p u`), strict trust-region parameters, and
explicit iterates starting away from `uStar ≠ 0` that simultaneously satisfy `PlantRegularity`,
`IsUniformlyFullyLinear`, `IsUnconstrainedNoiselessMAGPTRRun`, and convergence to `0`. -/
theorem exists_nontrivial_unconstrained_magptr_run :
    ∃ (Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ)
      (G₀p G₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (m : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (u d : ℕ → EuclideanSpace ℝ (Fin 2))
      (Δ ΔTilde : ℕ → ℝ)
      (uStar : EuclideanSpace ℝ (Fin 2)),
      uStar ≠ 0 ∧
      u 0 ≠ uStar ∧
      G₀p uStar ≠ G₀ uStar ∧
      0 < Δ₀ ∧ Δ₀ < Δmax ∧ 0 < η₁ ∧ η₁ < η₂ ∧ η₂ < 1 ∧
      0 < γred ∧ γred < 1 ∧ 1 < γinc ∧ 0 < μ ∧
      PlantRegularity G₀p ∧
      IsUniformlyFullyLinear G₀p m u ΔTilde ∧
      IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde ∧
      Tendsto (fun k ↦ ‖gradient G₀p (u k)‖) atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let uStar : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • e₀
  let G₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let G₀p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - uStar‖ ^ 2
  let m : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ x ↦ G₀ x - ⟪uStar, x⟫_ℝ + (1 / 2 : ℝ) * ‖uStar‖ ^ 2
  have hm_eq : ∀ k x, m k x = G₀p x := by
    intro k x
    simp only [m, G₀, G₀p, norm_sub_sq_real]
    rw [real_inner_comm]
    ring
  have hgrad_G₀p : ∀ x : EuclideanSpace ℝ (Fin 2), gradient G₀p x = x - uStar := by
    intro x
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - uStar)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const uStar
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - uStar‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - uStar)) x := by
      convert! hsub.norm_sq using 1
      ext v
      simp
    have hmul : HasFDerivAt G₀p ((1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ (x - uStar))) x :=
      hsq.const_mul (1 / 2 : ℝ)
    convert hmul using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  have hG₀p_contDiff : ContDiff ℝ 1 G₀p := by
    have hsub : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - uStar) :=
      contDiff_id.sub contDiff_const
    exact contDiff_const.mul ((contDiff_norm_sq (𝕜 := ℝ)).comp hsub)
  have hG₀p_lip : LipschitzWith (1 : NNReal) (gradient G₀p) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hgrad_G₀p x, hgrad_G₀p y, dist_eq_norm, dist_eq_norm]
    simp [sub_sub_sub_cancel_right]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have huStar_norm : ‖uStar‖ = 1 := by simp [uStar, he₀_norm]
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    match k with
    | 0 => (3 : ℝ) • e₀
    | 1 => (2 : ℝ) • e₀
    | _ + 2 => uStar
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    match k with
    | 0 => -e₀
    | 1 => -e₀
    | _ + 2 => 0
  let Δ : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 1
    | 1 => 2
    | 2 => 2
    | _ + 3 => 0
  let ΔTilde : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 1
    | 1 => 1
    | _ + 2 => 0
  have hm_grad : ∀ k x, gradient (m k) x = x - uStar := by
    intro k x
    have hfun : m k = G₀p := funext (hm_eq k)
    rw [hfun, hgrad_G₀p]
  have hplant : PlantRegularity G₀p := by
    rw [plantRegularity_iff]
    refine ⟨1, by norm_num, hG₀p_contDiff, hG₀p_lip, ⟨0, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    positivity
  have hmodel : IsUniformlyFullyLinear G₀p m u ΔTilde := by
    rw [isUniformlyFullyLinear_iff]
    refine ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, fun k ↦ ?_⟩
    have hfun : m k = G₀p := funext (hm_eq k)
    rw [hfun]
    refine ⟨hG₀p_contDiff, hG₀p_lip, fun δ _ ↦ ?_⟩
    simp
  have hrun : IsUnconstrainedNoiselessMAGPTRRun 1 2 (1 / 4) (3 / 4) (1 / 2) 2 1
      G₀p m u d Δ ΔTilde := by
    rw [isUnconstrainedNoiselessMAGPTRRun_def]
    refine ⟨rfl, fun k ↦ ?_⟩
    match k with
    | 0 =>
      have hgu0 : gradient (m 0) (u 0) = (2 : ℝ) • e₀ := by
        rw [hm_grad 0 (u 0)]
        simp only [u, uStar]
        module
      have hgu0_norm : ‖gradient (m 0) (u 0)‖ = 2 := by
        rw [hgu0, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm, mul_one]
      have hd0_norm : ‖d 0‖ = 1 := by simp [d, he₀_norm]
      have hu0_step : u 0 + d 0 = u 1 := by
        simp only [u, d]
        module
      have hpred0 : m 0 (u 0) - m 0 (u 0 + d 0) = 3 / 2 := by
        rw [hm_eq 0, hm_eq 0, hu0_step]
        have h1 : u 0 - uStar = (2 : ℝ) • e₀ := by simp only [u, uStar]; module
        have h2 : u 1 - uStar = e₀ := by simp only [u, uStar]; module
        simp only [G₀p, h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          he₀_norm]
        norm_num
      have hρ0 : meritRatio G₀p (m 0) (u 0) (d 0) = 1 := by
        rw [meritRatio_of_pos (by linarith), ← hm_eq 0 (u 0), ← hm_eq 0 (u 0 + d 0),
          div_self (by linarith)]
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgu0_norm]; simp only [ΔTilde]; norm_num
      · intro _; rfl
      · intro hgt; rw [hgu0_norm] at hgt; simp only [Δ] at hgt; linarith
      · rw [Metric.mem_closedBall, dist_zero_right, hd0_norm]
      · intro δ hδ
        have hδ1 : ‖δ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right, ΔTilde] using hδ
        simp only [Set.mem_ofPred_eq, hm_eq 0, G₀p, hu0_step]
        have h1 : u 1 - uStar = e₀ := by simp only [u, uStar]; module
        have h2 : u 0 + δ - uStar = (2 : ℝ) • e₀ + δ := by simp only [u, uStar]; module
        rw [h1, h2, he₀_norm]
        have htri : 1 ≤ ‖(2 : ℝ) • e₀ + δ‖ := by
          have hrev := norm_sub_norm_le ((2 : ℝ) • e₀) (-δ)
          rw [sub_neg_eq_add, norm_neg, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm] at hrev
          linarith
        nlinarith [norm_nonneg ((2 : ℝ) • e₀ + δ)]
      · dsimp only
        rw [hρ0, hd0_norm]
        have hcond : (1 : ℝ) > 3 / 4 ∧ (1 : ℝ) = ΔTilde 0 := by
          simp only [ΔTilde]; norm_num
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim)]
        exact ⟨by simp only [Δ, ΔTilde]; norm_num, hu0_step.symm⟩
    | 1 =>
      have hgu1 : gradient (m 1) (u 1) = e₀ := by
        rw [hm_grad 1 (u 1)]
        simp only [u, uStar]
        module
      have hgu1_norm : ‖gradient (m 1) (u 1)‖ = 1 := by rw [hgu1, he₀_norm]
      have hd1_norm : ‖d 1‖ = 1 := by simp [d, he₀_norm]
      have hu1_step : u 1 + d 1 = u 2 := by
        simp only [u, d, uStar]
        module
      have hpred1 : m 1 (u 1) - m 1 (u 1 + d 1) = 1 / 2 := by
        rw [hm_eq 1, hm_eq 1, hu1_step]
        have h1 : u 1 - uStar = e₀ := by simp only [u, uStar]; module
        have h2 : u 2 - uStar = 0 := by simp [u]
        simp only [G₀p, h1, h2, he₀_norm, norm_zero]
        norm_num
      have hρ1 : meritRatio G₀p (m 1) (u 1) (d 1) = 1 := by
        rw [meritRatio_of_pos (by linarith), ← hm_eq 1 (u 1), ← hm_eq 1 (u 1 + d 1),
          div_self (by linarith)]
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgu1_norm]; simp only [ΔTilde]; norm_num
      · intro hle; rw [hgu1_norm] at hle; simp only [Δ] at hle; linarith
      · intro _; rw [hgu1_norm]; simp only [ΔTilde]; norm_num
      · rw [Metric.mem_closedBall, dist_zero_right, hd1_norm]
      · intro δ _
        simp only [Set.mem_ofPred_eq, hm_eq 1, G₀p, hu1_step]
        have h2 : u 2 - uStar = 0 := by simp [u]
        rw [h2, norm_zero]
        norm_num
      · dsimp only
        rw [hρ1, hd1_norm]
        have hcond : (1 : ℝ) > 3 / 4 ∧ (1 : ℝ) = ΔTilde 1 := by
          simp only [ΔTilde]; norm_num
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim)]
        exact ⟨by simp only [Δ, ΔTilde]; norm_num, hu1_step.symm⟩
    | k + 2 =>
      have hgu : gradient (m (k + 2)) (u (k + 2)) = 0 := by
        rw [hm_grad (k + 2) (u (k + 2))]
        simp [u]
      have hρ0 : meritRatio G₀p (m (k + 2)) (u (k + 2)) (d (k + 2)) = 0 := by
        apply meritRatio_of_nonpos
        simp [d]
      have hΔ_nonneg : 0 ≤ Δ (k + 2) := by
        cases k <;> simp [Δ]
      refine ⟨le_rfl, hΔ_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgu, norm_zero, mul_zero]
      · intro hle
        rw [hgu, norm_zero, mul_zero] at hle
        exact le_antisymm hΔ_nonneg hle
      · intro _; rw [hgu, norm_zero, mul_zero]
      · simp [d, ΔTilde]
      · intro δ _
        simp only [Set.mem_ofPred_eq, hm_eq (k + 2), G₀p, d, u, add_zero, sub_self, norm_zero]
        norm_num
      · dsimp only
        rw [hρ0]
        have hnot1 : ¬((0 : ℝ) > 3 / 4 ∧ ‖d (k + 2)‖ = ΔTilde (k + 2)) := by
          intro h; linarith [h.1]
        have hcond2 : (0 : ℝ) < 1 / 4 := by norm_num
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hcond2).elim)]
        refine ⟨?_, ?_⟩
        · cases k <;> simp [Δ, ΔTilde]
        · simp [u]
  refine ⟨1, 2, 1 / 4, 3 / 4, 1 / 2, 2, 1, G₀p, G₀, m, u, d, Δ, ΔTilde, uStar, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hplant, hmodel, hrun, ?_⟩
  · intro h0
    have := congrArg norm h0
    rw [huStar_norm, norm_zero] at this
    norm_num at this
  · intro h0
    have hsub : u 0 - uStar = (2 : ℝ) • e₀ := by
      simp only [u, uStar]
      module
    have hnorm : ‖u 0 - uStar‖ = 2 := by
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm, mul_one]
    rw [h0, sub_self, norm_zero] at hnorm
    norm_num at hnorm
  · simp only [G₀p, G₀, sub_self, norm_zero, huStar_norm]
    norm_num
  · exact global_convergence_unconstrained_rto (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hplant hmodel hrun

/-! ### 5. Regularity of the Illustrative Quadratic Objective (Assumption A.1) -/

/-- For $|\theta_1| \le 2$, the illustrative benchmark objective `illustrativeQuadraticObj θ₁` from
Section 3.2, Eq. (11) satisfies `PlantRegularity` (Appendix A, Assumption A.1). -/
theorem plantRegularity_illustrativeQuadraticObj {θ₁ : ℝ} (hθ₁ : |θ₁| ≤ 2) :
    PlantRegularity (illustrativeQuadraticObj θ₁) := by
  rw [plantRegularity_iff]
  refine ⟨2 + ‖θ₁‖₊, by positivity, contDiff_illustrativeQuadraticObj θ₁,
    lipschitzWith_gradient_illustrativeQuadraticObj θ₁,
    bddBelow_range_illustrativeQuadraticObj_of_abs_le_two hθ₁⟩

end Papers.arxiv_2009_08819
