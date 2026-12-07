module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.PacBayes.CovarianceLowerTail
public import Papers.arxiv_2009_09304.ConstrainedERMUpperBound
public import Papers.arxiv_2009_09304.ForsterWarmuthAndVAW
public import Papers.arxiv_2009_09304.MultiplierBounds
public import Papers.arxiv_2009_09304.RidgeAndForsterWarmuth
public import Papers.arxiv_2009_09304.SuboptimalityLowerBound

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Moment-Equivalence Multiplier Bound and Proper-versus-Improper Separation

This module formalizes Proposition 2.8 (Section 2.4 and Appendix C) — the logarithm-free multiplier
bound under marginal and noise $L_4$–$L_2$ moment equivalence and its constrained least squares and
ridge regression excess-risk corollaries — together with the unified proper-versus-improper
statistical separation theorems (Section 1 unnumbered Theorem, Equations (4)–(5)) from Vaškevičius
and Zhivotovskiy, *Suboptimality of constrained least squares and improvements via non-linear
predictors* (`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023) in Lean 4 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_09304.integral_quadForm_inv_popSecondMoment_sq_le`: population squared
  Mahalanobis norm bound $\mathbb{E}[\langle X, \Sigma^{-1} X\rangle^2] \le c d^2$ under full-rank
  covariance $\Sigma \succ 0$ and marginal $L_4$–$L_2$ moment equivalence.
- `Papers.arxiv_2009_09304.multiplierTerm_le_of_fourthMoment_l4_l2`,
  `Papers.arxiv_2009_09304.multiplierTerm_le_of_l4_l2`: logarithm-free leverage-weighted
  multiplier upper bound $\lesssim (K_\xi^2 \sqrt{c} + 1) d m^2 / n + r^2 b^2 / n$ when
  $n \gtrsim c \log(16384 c) d$, via Oliveira's sample-covariance lower tail.
- `Papers.arxiv_2009_09304.ridgeEstimator_excess_risk_le_of_l4_l2`,
  `Papers.arxiv_2009_09304.constrainedERM_excess_risk_le_of_l4_l2`: excess-risk bounds for ridge
  regression and constrained least squares matching Shamir's benchmark up to $(c, K_\xi)$-dependent
  constants (and $\log(2 \min\{n, d\})$ for constrained least squares).
- `Papers.arxiv_2009_09304.l4_l2_multiplier_nonvacuity_fin2`: two-dimensional Rademacher joint
  non-vacuity witness instantiating all hypotheses of Proposition 2.8 simultaneously.
- `Papers.arxiv_2009_09304.proper_vs_improper_separation`,
  `Papers.arxiv_2009_09304.proper_vs_improper_separation_of_memLp`,
  `Papers.arxiv_2009_09304.exists_head_to_head_erm_vs_vaw_gap`: unified proper-versus-improper
  separation contrasting the $\Omega(d^{3/2} / n)$ constrained least squares lower bound with the
  covariate-assumption-free $2 d m^2 / n$ Forster–Warmuth upper bound.

## Source correspondence

- Section 1 (Unnumbered Theorem, Equations (4)–(5)): `proper_vs_improper_separation`,
  `proper_vs_improper_separation_of_memLp`, `exists_head_to_head_erm_vs_vaw_gap`.
- Section 2.4 (Proposition 2.8) and Appendix C (Proof of Proposition 2.8):
  `integral_quadForm_inv_popSecondMoment_sq_le`, `multiplierTerm_le_of_fourthMoment_l4_l2`,
  `multiplierTerm_le_of_l4_l2`, `ridgeEstimator_excess_risk_le_of_l4_l2`,
  `constrainedERM_excess_risk_le_of_l4_l2`, `l4_l2_multiplier_nonvacuity_fin2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2009_09304

/-! ### 1. Marginal and Noise `L_4`–`L_2` Moment-Equivalence Multiplier Bound (Proposition 2.8) -/

private lemma dotProduct_mulVec_eq_inner_lin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Under full-rank `Σ = popSecondMoment P` (`hSigma : (popSecondMoment P).PosDef`),
`MemLp Prod.fst 4 P`, and marginal `L_4`–`L_2` moment equivalence
`∀ ω, ∫ ⟪ω, z.1⟫^4 ≤ c (∫ ⟪ω, z.1⟫^2)^2` (`0 ≤ c`), the population squared Mahalanobis norm
satisfies `∫ z, ⟪z.1, Σ⁻¹ z.1⟫^2 dP ≤ c * d^2`. -/
theorem integral_quadForm_inv_popSecondMoment_sq_le {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hX4 : MemLp Prod.fst 4 P) (hSigma : (popSecondMoment P).PosDef) {c : ℝ} (hc : 0 ≤ c)
    (hl4l2 : ∀ ω : EuclideanSpace ℝ (Fin d),
      ∫ z, ⟪ω, z.1⟫_ℝ ^ 4 ∂P ≤ c * (∫ z, ⟪ω, z.1⟫_ℝ ^ 2 ∂P) ^ 2) :
    (∫ z, ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2 ∂P) ≤ c * (d : ℝ) ^ 2 := by
  have hX2 : MemLp Prod.fst 2 P := hX4.mono_exponent (by norm_num)
  let hH := hSigma.isHermitian
  let b := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  have hμ_pos : ∀ k : Fin d, 0 < μ k := fun k ↦ by
    have hb_ne : b k ≠ 0 := b.orthonormal.ne_zero k
    have hpos := hSigma.dotProduct_mulVec_pos (fun h ↦ hb_ne (WithLp.ofLp_injective 2 h))
    rw [dotProduct_mulVec_eq_inner_lin, WithLp.toLp_ofLp,
      hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
      at hpos
    exact hpos
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ (Real.sqrt (μ k))⁻¹ • b k
  let W_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 fun k : Fin d ↦ ⟪x, w k⟫_ℝ
        map_add' := fun x y ↦ by ext k; simp [inner_add_left]
        map_smul' := fun s x ↦ by ext k; simp [real_inner_smul_left] }
  have hquad_inv_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, (popSecondMoment P)⁻¹.toEuclideanLin x⟫_ℝ = ‖W_lin x‖ ^ 2 := by
    intro x
    have hdet : IsUnit (popSecondMoment P).det := (isUnit_iff_isUnit_det _).mp hSigma.isUnit
    let y : EuclideanSpace ℝ (Fin d) := (popSecondMoment P)⁻¹.toEuclideanLin x
    have hy_eq : (popSecondMoment P).toEuclideanLin y = x := by
      dsimp only [y]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet,
        Matrix.toLpLin_one, LinearMap.id_apply]
    have hx_repr : x = ∑ k : Fin d, ⟪b k, x⟫_ℝ • b k := (b.sum_repr' x).symm
    have hy_repr : y = ∑ k : Fin d, ⟪b k, y⟫_ℝ • b k := (b.sum_repr' y).symm
    have hcoeff : ∀ k : Fin d, ⟪b k, y⟫_ℝ = (μ k)⁻¹ * ⟪b k, x⟫_ℝ := fun k ↦ by
      have h1 : ⟪b k, (popSecondMoment P).toEuclideanLin y⟫_ℝ = ⟪b k, x⟫_ℝ := by rw [hy_eq]
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hH.eq, hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
        real_inner_smul_left] at h1
      exact (eq_inv_mul_iff_mul_eq₀ (hμ_pos k).ne').mpr h1
    have hxy_inner : ⟪x, y⟫_ℝ = ∑ k : Fin d, (μ k)⁻¹ * ⟪x, b k⟫_ℝ ^ 2 := by
      conv_lhs => rw [hx_repr, hy_repr]
      rw [sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, hcoeff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (b k) x, sq]; ring
    have hnorm_W : ‖W_lin x‖ ^ 2 = ∑ k : Fin d, (μ k)⁻¹ * ⟪x, b k⟫_ℝ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [W_lin, w]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, real_inner_smul_right, mul_pow, inv_pow,
        Real.sq_sqrt (hμ_pos k).le]
    exact hxy_inner.trans hnorm_W.symm
  let P_X : Measure (EuclideanSpace ℝ (Fin d)) := P.map Prod.fst
  let P_Z : Measure (EuclideanSpace ℝ (Fin d)) := P_X.map W_lin
  have hX_lp4 : MemLp id 4 P_X := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable]
    exact hX4
  have hZ_lp4 : MemLp id 4 P_Z := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id W_lin.continuous.measurable.aemeasurable]
    exact hX_lp4.continuousLinearMap_comp W_lin
  have hcoord : ∀ k : Fin d, ∫ z : EuclideanSpace ℝ (Fin d), (z.ofLp k) ^ 4 ∂P_Z ≤ c := fun k ↦ by
    have hmap : (∫ z : EuclideanSpace ℝ (Fin d), (z.ofLp k) ^ 4 ∂P_Z) =
        ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, ⟪w k, z.1⟫_ℝ ^ 4 ∂P := by
      have h1 : ∫ z : EuclideanSpace ℝ (Fin d), (z.ofLp k) ^ 4 ∂P_Z =
          ∫ x : EuclideanSpace ℝ (Fin d), ((W_lin x).ofLp k) ^ 4 ∂P_X := by
        refine integral_map W_lin.continuous.measurable.aemeasurable ?_
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ (z.ofLp k) ^ 4) :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.pow 4
        exact hcont.measurable.aestronglyMeasurable
      have h2 : ∫ x : EuclideanSpace ℝ (Fin d), ((W_lin x).ofLp k) ^ 4 ∂P_X =
          ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, ((W_lin z.1).ofLp k) ^ 4 ∂P := by
        refine integral_map measurable_fst.aemeasurable ?_
        have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ((W_lin x).ofLp k) ^ 4) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp W_lin.continuous).pow 4
        exact hcont.measurable.aestronglyMeasurable
      rw [h1, h2]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [W_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, real_inner_comm]
    have hvar : ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, ⟪w k, z.1⟫_ℝ ^ 2 ∂P = 1 := by
      have heq := inner_toEuclideanLin_popSecondMoment hX2 (w k)
      have hquad : ⟪w k, (popSecondMoment P).toEuclideanLin (w k)⟫_ℝ = 1 := by
        dsimp only [w]
        rw [map_smul, hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
        field_simp [(Real.sqrt_pos.mpr (hμ_pos k)).ne']
        rw [Real.sq_sqrt (hμ_pos k).le]
      rw [← hquad, heq]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [real_inner_comm (w k) z.1])
    rw [hmap]
    calc ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, ⟪w k, z.1⟫_ℝ ^ 4 ∂P
        ≤ c * (∫ z : EuclideanSpace ℝ (Fin d) × ℝ, ⟪w k, z.1⟫_ℝ ^ 2 ∂P) ^ 2 := hl4l2 (w k)
      _ = c := by rw [hvar, one_pow, mul_one]
  have hnorm4 := ProbabilityTheory.integral_norm_pow_four_le_of_isotropic_fourth_moment
    hZ_lp4 hc hcoord
  have heq_int : (∫ z, ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2 ∂P) =
      ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 4 ∂P_Z := by
    have h1 : ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 4 ∂P_Z =
        ∫ x : EuclideanSpace ℝ (Fin d), ‖W_lin x‖ ^ 4 ∂P_X :=
      integral_map W_lin.continuous.measurable.aemeasurable
        (Continuous.pow continuous_norm 4).measurable.aestronglyMeasurable
    have h2 : ∫ x : EuclideanSpace ℝ (Fin d), ‖W_lin x‖ ^ 4 ∂P_X =
        ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, ‖W_lin z.1‖ ^ 4 ∂P :=
      integral_map measurable_fst.aemeasurable
        ((W_lin.continuous.norm).pow 4).measurable.aestronglyMeasurable
    rw [h1, h2]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [hquad_inv_eq z.1]; ring
  exact heq_int ▸ hnorm4

private lemma oliveira_threshold_le_half {d n : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 1 ≤ c)
    (hn : (2048 * c + 4096 * c * Real.log (16384 * c)) * (d : ℝ) ≤ (n : ℝ)) :
    16 * Real.sqrt c * Real.sqrt (((d : ℝ) + 2 * Real.log (4 / (n : ℝ)⁻¹)) / (n : ℝ)) ≤
      1 / 2 := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_c_nn : 0 ≤ Real.log (16384 * c) :=
    Real.log_nonneg (by linarith)
  have hn_pos : (0 : ℝ) < n := by
    have h1 : 0 < (2048 * c + 4096 * c * Real.log (16384 * c)) * (d : ℝ) := by positivity
    exact h1.trans_le hn
  have hdiv : 4 / (n : ℝ)⁻¹ = 4 * (n : ℝ) := by
    rw [div_eq_mul_inv, inv_inv]
  rw [hdiv]
  let α : ℝ := 16384 * c
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hlog_le : Real.log (4 * (n : ℝ)) ≤ 4 * (n : ℝ) / α - 1 + Real.log α := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 4 * (n : ℝ)) hα_pos)
    rw [Real.log_div (by positivity) hα_pos.ne'] at h1
    linarith
  have hnum : 1024 * c * ((d : ℝ) + 2 * Real.log (4 * (n : ℝ))) ≤ (n : ℝ) := by
    have hα_mul : 1024 * c * (2 * (4 * (n : ℝ) / α)) = (n : ℝ) / 2 := by
      dsimp only [α]; field_simp [hc_pos.ne']; ring
    have hconst : 1024 * c * (d : ℝ) + 2048 * c * Real.log α ≤ (n : ℝ) / 2 := by
      have h2 : 1024 * c * (d : ℝ) + 2048 * c * Real.log α ≤
          (1024 * c + 2048 * c * Real.log (16384 * c)) * (d : ℝ) := by
        have hm : 2048 * c * Real.log α ≤ (2048 * c * Real.log (16384 * c)) * (d : ℝ) := by
          have hmul := le_mul_of_one_le_right
            (mul_nonneg (by positivity) hlog_c_nn) hd_ge1
          simpa [α, mul_assoc] using hmul
        linarith
      linarith
    calc 1024 * c * ((d : ℝ) + 2 * Real.log (4 * (n : ℝ)))
        ≤ 1024 * c * ((d : ℝ) + 2 * (4 * (n : ℝ) / α - 1 + Real.log α)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1024 * c * (d : ℝ) + 2048 * c * Real.log α +
            1024 * c * (2 * (4 * (n : ℝ) / α)) - 2048 * c := by ring
      _ ≤ (n : ℝ) / 2 + (n : ℝ) / 2 - 2048 * c := by linarith
      _ ≤ (n : ℝ) := by linarith
  have hsq : (16 * Real.sqrt c * Real.sqrt (((d : ℝ) + 2 * Real.log (4 * (n : ℝ))) / (n : ℝ))) ^ 2 ≤
      (1 / 2 : ℝ) ^ 2 := by
    have harg_nn : 0 ≤ ((d : ℝ) + 2 * Real.log (4 * (n : ℝ))) / (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by
        have hn_nat : 0 < n := by exact_mod_cast hn_pos
        exact_mod_cast hn_nat
      have hlog4_nn : 0 ≤ Real.log (4 * (n : ℝ)) := Real.log_nonneg (by linarith)
      positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt hc_pos.le, Real.sq_sqrt harg_nn]
    have hcalc : (16 : ℝ) ^ 2 * c * (((d : ℝ) + 2 * Real.log (4 * (n : ℝ))) / (n : ℝ)) =
        (1024 * c * ((d : ℝ) + 2 * Real.log (4 * (n : ℝ)))) / (4 * (n : ℝ)) := by ring
    rw [hcalc, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [Real.sqrt_nonneg c,
    Real.sqrt_nonneg (((d : ℝ) + 2 * Real.log (4 * (n : ℝ))) / (n : ℝ))]

/-- **Logarithm-Free Multiplier Bound under `L_4`–`L_2` Equivalence (Fourth-Moment Noise Form)**:
under `[IsProbabilityMeasure P]`, `IsBoundedRegressionLaw P r m`, `IsOptimalPredictor P b ωStar`
(`0 ≤ b`), full-rank `popSecondMoment P` (`(popSecondMoment P).PosDef`), noise $L_4$–$L_2$
equivalence `(∫ (noiseFunc ωStar)^4 dP) ^ (1/4) ≤ K_ξ * √(risk P ωStar)`, marginal $L_4$–$L_2$
equivalence with constant `1 ≤ c`, `0 < lam`, and sample size
`(2048 * c + 4096 * c * log (16384 * c)) * d ≤ n`,
`multiplierTerm (n := n) P lam ωStar ≤ (2 * K_ξ^2 * √c + 2) * (d * m^2 / n) + 2 * r^2 * b^2 / n`.
-/
theorem multiplierTerm_le_of_fourthMoment_l4_l2 {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {ωStar : EuclideanSpace ℝ (Fin d)}
    {r m b lam c K_ξ : ℝ} (hb : 0 ≤ b) (hrm : IsBoundedRegressionLaw P r m)
    (hOpt : IsOptimalPredictor P b ωStar) (hSigma : (popSecondMoment P).PosDef)
    (hc : 1 ≤ c) (hlam : 0 < lam)
    (hξ_l4 : (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ K_ξ * Real.sqrt (risk P ωStar))
    (hl4l2 : ∀ ω : EuclideanSpace ℝ (Fin d),
      ∫ z, ⟪ω, z.1⟫_ℝ ^ 4 ∂P ≤ c * (∫ z, ⟪ω, z.1⟫_ℝ ^ 2 ∂P) ^ 2)
    (hn_large : (2048 * c + 4096 * c * Real.log (16384 * c)) * (d : ℝ) ≤ (n : ℝ))
    (hn : 0 < n) :
    multiplierTerm (n := n) P lam ωStar ≤
      (2 * K_ξ ^ 2 * Real.sqrt c + 2) * ((d : ℝ) * m ^ 2 / (n : ℝ)) +
        2 * (r ^ 2 * b ^ 2 / (n : ℝ)) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hzero : ∀ s : Fin n → EuclideanSpace ℝ (Fin 0) × ℝ,
        ∑ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 *
          empiricalLeverage (fun k ↦ (s k).1) lam i = 0 := fun s ↦ by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hx0 : (s i).1 = 0 := Subsingleton.elim _ _
      simp [empiricalLeverage_def, hx0]
    rw [multiplierTerm_def]
    simp_rw [hzero, mul_zero, integral_zero]
    positivity
  · let μn := Measure.pi fun _ : Fin n ↦ P
    have hX2 : MemLp Prod.fst 2 P := hrm.1.memLp_fst 2
    have hX4 : MemLp Prod.fst 4 P := hrm.1.memLp_fst 4
    have hY : HasSquareIntegrableResponse P := hrm.2.hasSquareIntegrableResponse
    let P_X : Measure (EuclideanSpace ℝ (Fin d)) := P.map Prod.fst
    have hPX_lp4 : MemLp id 4 P_X := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable]
      exact hX4
    have hPX_l4l2 : ∀ v : EuclideanSpace ℝ (Fin d),
        ∫ x, ⟪x, v⟫_ℝ ^ 4 ∂P_X ≤ c * (∫ x, ⟪x, v⟫_ℝ ^ 2 ∂P_X) ^ 2 := fun v ↦ by
      have hcont4 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫_ℝ ^ 4) := by fun_prop
      have hcont2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫_ℝ ^ 2) := by fun_prop
      rw [integral_map measurable_fst.aemeasurable hcont4.measurable.aestronglyMeasurable,
        integral_map measurable_fst.aemeasurable hcont2.measurable.aestronglyMeasurable]
      simpa only [real_inner_comm v] using hl4l2 v
    have hδ0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    have hδ1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    obtain ⟨E_X, hEX_meas, hEX_prob, hEX_spec⟩ :=
      ProbabilityTheory.oliveira_sampleCov_lower_tail_pi hn P_X hPX_lp4 hc hPX_l4l2 hδ0 hδ1
    let projX : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
      fun s k ↦ (s k).1
    have hprojX_mp : MeasurePreserving projX μn (Measure.pi fun _ : Fin n ↦ P_X) :=
      MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ P) (fun _ : Fin n ↦ P_X)
        (fun _ ↦ ⟨measurable_fst, rfl⟩)
    let E : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := projX ⁻¹' E_X
    have hE_meas : MeasurableSet E := hEX_meas.preimage hprojX_mp.measurable
    have hEc_prob : μn.real Eᶜ ≤ (n : ℝ)⁻¹ := by
      have hE_prob : 1 - (n : ℝ)⁻¹ ≤ μn.real E := by
        rw [Measure.real, hprojX_mp.measure_preimage hEX_meas.nullMeasurableSet]
        exact hEX_prob
      have hcompl : μn.real Eᶜ = 1 - μn.real E := by
        rw [measureReal_compl hE_meas, probReal_univ]
      linarith
    have hthresh := oliveira_threshold_le_half hd_pos hc hn_large
    have hloewner_on_E : ∀ s ∈ E,
        (2⁻¹ : ℝ) • popSecondMoment P ≤ regSampleMoment (fun k ↦ (s k).1) lam := by
      intro s hs
      have hquad_ge : ∀ v : EuclideanSpace ℝ (Fin d),
          (2⁻¹ : ℝ) * ⟪v, (popSecondMoment P).toEuclideanLin v⟫_ℝ ≤
            ⟪v, (regSampleMoment (fun k ↦ (s k).1) lam).toEuclideanLin v⟫_ℝ := fun v ↦ by
        have h1 := hEX_spec (projX s) hs v
        have hpx2 : (∫ y, ⟪y, v⟫_ℝ ^ 2 ∂P_X) = ⟪v, (popSecondMoment P).toEuclideanLin v⟫_ℝ := by
          have hcont2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫_ℝ ^ 2) := by
            fun_prop
          rw [integral_map measurable_fst.aemeasurable hcont2.measurable.aestronglyMeasurable,
            inner_toEuclideanLin_popSecondMoment hX2 v]
        have hcoef : (2⁻¹ : ℝ) ≤ 1 - 16 * Real.sqrt c *
            Real.sqrt (((d : ℝ) + 2 * Real.log (4 / (n : ℝ)⁻¹)) / (n : ℝ)) := by linarith
        have hpop_nn : 0 ≤ ⟪v, (popSecondMoment P).toEuclideanLin v⟫_ℝ :=
          (inner_toEuclideanLin_popSecondMoment hX2 v).symm ▸ integral_nonneg fun _ ↦ sq_nonneg _
        have hreg_ge : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪(s i).1, v⟫_ℝ ^ 2 ≤
            ⟪v, (regSampleMoment (fun k ↦ (s k).1) lam).toEuclideanLin v⟫_ℝ := by
          rw [regSampleMoment_def, map_smul, LinearMap.smul_apply, real_inner_smul_right,
            inner_toEuclideanLin_unnormRegGram, mul_add]
          have hnn : 0 ≤ (n : ℝ)⁻¹ * (lam * ‖v‖ ^ 2) := by positivity
          linarith
        calc (2⁻¹ : ℝ) * ⟪v, (popSecondMoment P).toEuclideanLin v⟫_ℝ
            ≤ (1 - 16 * Real.sqrt c *
                Real.sqrt (((d : ℝ) + 2 * Real.log (4 / (n : ℝ)⁻¹)) / (n : ℝ))) *
                ⟪v, (popSecondMoment P).toEuclideanLin v⟫_ℝ :=
              mul_le_mul_of_nonneg_right hcoef hpop_nn
          _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪(s i).1, v⟫_ℝ ^ 2 := by simpa [hpx2, projX] using h1
          _ ≤ ⟪v, (regSampleMoment (fun k ↦ (s k).1) lam).toEuclideanLin v⟫_ℝ := hreg_ge
      rw [Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((isHermitian_regSampleMoment _ lam).sub
          ((isHermitian_popSecondMoment P).smul (IsSelfAdjoint.all (2⁻¹ : ℝ)))) fun v ↦ ?_
      rw [dotProduct_mulVec_eq_inner_lin, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, inner_sub_right, real_inner_smul_right]
      linarith [hquad_ge (WithLp.toLp 2 v)]
    have hhalf_pd : ((2⁻¹ : ℝ) • popSecondMoment P).PosDef := hSigma.smul (by positivity)
    have hinv_half : ((2⁻¹ : ℝ) • popSecondMoment P)⁻¹ = (2 : ℝ) • (popSecondMoment P)⁻¹ := by
      have hdet : IsUnit (popSecondMoment P).det := (isUnit_iff_isUnit_det _).mp hSigma.isUnit
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_assoc, smul_eq_mul,
        show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, Matrix.nonsing_inv_mul _ hdet]
    have hlin_smul : ∀ (a : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)),
        (a • M).toEuclideanLin v = a • M.toEuclideanLin v := fun a M v ↦ by
      ext j; simp [Matrix.toLpLin_apply]
    have hlev_on_E : ∀ s ∈ E, ∀ i : Fin n,
        (n : ℝ) * empiricalLeverage (fun k ↦ (s k).1) lam i ≤
          2 * ⟪(s i).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i).1⟫_ℝ := fun s hs i ↦ by
      have hquad := inner_inv_le_of_posDef_le hhalf_pd (hloewner_on_E s hs) (s i).1
      rw [hinv_half, hlin_smul, real_inner_smul_right] at hquad
      have hinv_nsmul : ((n : ℝ) • regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ =
          (n : ℝ)⁻¹ • (regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ := by
        have hdet : IsUnit (regSampleMoment (fun k ↦ (s k).1) lam).det :=
          (isUnit_iff_isUnit_det _).mp (isUnit_regSampleMoment hn _ hlam)
        refine Matrix.inv_eq_left_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_assoc, smul_eq_mul,
          inv_mul_cancel₀ hn_pos.ne', one_smul, Matrix.nonsing_inv_mul _ hdet]
      have hdiv_le : (n : ℝ) * empiricalLeverage (fun k ↦ (s k).1) lam i =
          ⟪(s i).1, (regSampleMoment (fun k ↦ (s k).1) lam)⁻¹.toEuclideanLin (s i).1⟫_ℝ := by
        rw [empiricalLeverage_eq_regSampleMoment hn, hinv_nsmul, hlin_smul, real_inner_smul_right]
        field_simp [hn_pos.ne']
      rw [hdiv_le]
      exact hquad
    let i₀ : Fin n := ⟨0, hn⟩
    rw [multiplierTerm_eq_single hn hX2 hY hlam ωStar i₀]
    have hsplit_int : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (noiseFunc ωStar (s i₀)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i₀) μn :=
      integrable_noiseFunc_sq_mul_empiricalLeverage hX2 hY hlam ωStar i₀
    have hae_bd : ∀ᵐ s ∂μn, |noiseFunc ωStar (s i₀)| ≤ m + r * b := by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i₀
      have hae_z : ∀ᵐ z ∂P, |noiseFunc ωStar z| ≤ m + r * b := by
        filter_upwards [hrm.1.2, hrm.2.2] with z hzx hzy
        have hcs : |⟪ωStar, z.1⟫_ℝ| ≤ r * b := by
          have h1 := abs_real_inner_le_norm ωStar z.1
          have h2 : ‖ωStar‖ ≤ b := mem_ballConstraint_iff.mp hOpt.1
          calc |⟪ωStar, z.1⟫_ℝ| ≤ ‖ωStar‖ * ‖z.1‖ := h1
            _ ≤ b * r := mul_le_mul h2 hzx (norm_nonneg _) hb
            _ = r * b := mul_comm _ _
        calc |noiseFunc ωStar z| = |z.2 - ⟪ωStar, z.1⟫_ℝ| := rfl
          _ ≤ |z.2| + |⟪ωStar, z.1⟫_ℝ| := abs_sub _ _
          _ ≤ m + r * b := add_le_add hzy hcs
      exact hmp.quasiMeasurePreserving.ae hae_z
    have hae_split : ∀ᵐ s ∂μn,
        (noiseFunc ωStar (s i₀)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i₀ ≤
          (2 / (n : ℝ)) * ((noiseFunc ωStar (s i₀)) ^ 2 *
            ⟪(s i₀).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ) +
          Eᶜ.indicator (fun _ ↦ 2 * (m ^ 2 + r ^ 2 * b ^ 2)) s := by
      filter_upwards [hae_bd] with s hs
      have hlev_nn : 0 ≤ empiricalLeverage (fun k ↦ (s k).1) lam i₀ :=
        empiricalLeverage_nonneg _ hlam.le i₀
      have hquad_nn : 0 ≤ ⟪(s i₀).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ := by
        have heq := dotProduct_mulVec_eq_inner_lin (popSecondMoment P)⁻¹ (s i₀).1.ofLp
        rw [WithLp.toLp_ofLp] at heq
        exact heq ▸ hSigma.inv.posSemidef.dotProduct_mulVec_nonneg (s i₀).1.ofLp
      have hnoise_sq_le : (noiseFunc ωStar (s i₀)) ^ 2 ≤ 2 * (m ^ 2 + r ^ 2 * b ^ 2) := by
        have h1 : (noiseFunc ωStar (s i₀)) ^ 2 ≤ (m + r * b) ^ 2 :=
          sq_le_sq.mpr (hs.trans (le_abs_self (m + r * b)))
        nlinarith [sq_nonneg (m - r * b)]
      by_cases hsE : s ∈ E
      · have hlev_E := hlev_on_E s hsE i₀
        have hdiv : empiricalLeverage (fun k ↦ (s k).1) lam i₀ ≤
            (2 / (n : ℝ)) * ⟪(s i₀).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
          linarith
        have hterm1 : (noiseFunc ωStar (s i₀)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i₀ ≤
            (2 / (n : ℝ)) * ((noiseFunc ωStar (s i₀)) ^ 2 *
              ⟪(s i₀).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ) := by
          nlinarith [sq_nonneg (noiseFunc ωStar (s i₀))]
        have hind_nn : 0 ≤ Eᶜ.indicator (fun _ ↦ 2 * (m ^ 2 + r ^ 2 * b ^ 2)) s :=
          indicator_nonneg (fun _ _ ↦ by positivity) s
        linarith
      · have hsEc : s ∈ Eᶜ := hsE
        rw [indicator_of_mem hsEc]
        have h1 : (noiseFunc ωStar (s i₀)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i₀ ≤
            (noiseFunc ωStar (s i₀)) ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) (empiricalLeverage_le_one _ hlam i₀)
        have hterm1_nn : 0 ≤ (2 / (n : ℝ)) * ((noiseFunc ωStar (s i₀)) ^ 2 *
            ⟪(s i₀).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ) := by
          positivity
        linarith
    have hξ4_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (noiseFunc ωStar z) ^ 4) P := by
      have hnoise_lp4 : MemLp (noiseFunc ωStar) 4 P :=
        (MemLp.of_bound measurable_snd.aestronglyMeasurable m hrm.2.2).sub
          ((innerSL ℝ ωStar).comp_memLp' hX4)
      have hsq : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          ‖noiseFunc ωStar z‖ ^ (4 : ℕ)) P := hnoise_lp4.integrable_norm_pow (by decide)
      have habs4 : ∀ t : ℝ, |t| ^ (4 : ℕ) = t ^ (4 : ℕ) := fun t ↦ by
        calc |t| ^ (4 : ℕ) = (|t| ^ 2) ^ 2 := by ring
          _ = (t ^ 2) ^ 2 := by rw [sq_abs]
          _ = t ^ (4 : ℕ) := by ring
      simpa only [Real.norm_eq_abs, habs4] using hsq
    have hquad2_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2) P := by
      have hnorm4 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖z.1‖ ^ 4) P :=
        hX4.integrable_norm_pow (by decide)
      have hmeas_q : Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2) := by
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
            ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2) := by
          have hl : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
              (popSecondMoment P)⁻¹.toEuclideanLin x) :=
            (popSecondMoment P)⁻¹.toEuclideanLin.continuous_of_finiteDimensional
          exact (Continuous.inner continuous_fst (hl.comp continuous_fst)).pow 2
        exact hcont.measurable
      let Mnorm : ℝ := ‖(popSecondMoment P)⁻¹.toEuclideanLin.toContinuousLinearMap‖
      refine (hnorm4.const_mul (Mnorm ^ 2)).mono' hmeas_q.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcs : |⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ| ≤ Mnorm * ‖z.1‖ ^ 2 := by
        calc |⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ|
            ≤ ‖z.1‖ * ‖(popSecondMoment P)⁻¹.toEuclideanLin z.1‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖z.1‖ * (Mnorm * ‖z.1‖) :=
              mul_le_mul_of_nonneg_left
                ((popSecondMoment P)⁻¹.toEuclideanLin.toContinuousLinearMap.le_opNorm z.1)
                (norm_nonneg _)
          _ = Mnorm * ‖z.1‖ ^ 2 := by ring
      have hsq : ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2 ≤
          (Mnorm * ‖z.1‖ ^ 2) ^ 2 := sq_le_sq.mpr (hcs.trans (le_abs_self _))
      linarith [show (Mnorm * ‖z.1‖ ^ 2) ^ 2 = Mnorm ^ 2 * ‖z.1‖ ^ 4 by ring]
    have hξ2_memLp : MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (noiseFunc ωStar z) ^ 2) 2 P := by
      rw [memLp_two_iff_integrable_sq]
      · simpa only [show ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 by intro t; ring] using hξ4_int
      · have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
            (noiseFunc ωStar z) ^ 2) := by
          change Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
            (z.2 - ⟪ωStar, z.1⟫_ℝ) ^ 2)
          fun_prop
        exact hcont.measurable.aestronglyMeasurable
    have hquad_memLp : MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ) 2 P := by
      rw [memLp_two_iff_integrable_sq]
      · exact hquad2_int
      · have hl : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
            (popSecondMoment P)⁻¹.toEuclideanLin x) :=
          (popSecondMoment P)⁻¹.toEuclideanLin.continuous_of_finiteDimensional
        exact (Continuous.inner continuous_fst
          (hl.comp continuous_fst)).measurable.aestronglyMeasurable
    have hprod_int_P : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (noiseFunc ωStar z) ^ 2 * ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ) P :=
      hξ2_memLp.integrable_mul hquad_memLp
    have hprod_int_μn : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (2 / (n : ℝ)) * ((noiseFunc ωStar (s i₀)) ^ 2 *
          ⟪(s i₀).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ)) μn :=
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i₀).integrable_comp_of_integrable
        hprod_int_P).const_mul _
    have hind_int_μn : Integrable (Eᶜ.indicator fun _ ↦ 2 * (m ^ 2 + r ^ 2 * b ^ 2)) μn :=
      (integrable_const _).indicator hE_meas.compl
    have hadd_int : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (2 / (n : ℝ)) * ((noiseFunc ωStar (s i₀)) ^ 2 *
          ⟪(s i₀).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ) +
          Eᶜ.indicator (fun _ ↦ 2 * (m ^ 2 + r ^ 2 * b ^ 2)) s) μn :=
      hprod_int_μn.add hind_int_μn
    have hint_mono := integral_mono_ae hsplit_int hadd_int hae_split
    rw [integral_add hprod_int_μn hind_int_μn, integral_const_mul,
      integral_indicator_const _ hE_meas.compl, smul_eq_mul] at hint_mono
    have hmap_prod : (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (noiseFunc ωStar (s i₀)) ^ 2 *
          ⟪(s i₀).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ ∂μn) =
        ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
          (noiseFunc ωStar z) ^ 2 * ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ∂P := by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i₀
      have hl : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
          (popSecondMoment P)⁻¹.toEuclideanLin x) :=
        (popSecondMoment P)⁻¹.toEuclideanLin.continuous_of_finiteDimensional
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (noiseFunc ωStar z) ^ 2 * ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ) := by
        have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (noiseFunc ωStar z) ^ 2) := by
          change Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
            (z.2 - ⟪ωStar, z.1⟫_ℝ) ^ 2)
          fun_prop
        exact hc1.mul (Continuous.inner continuous_fst (hl.comp continuous_fst))
      have him := MeasureTheory.integral_map (measurable_pi_apply i₀).aemeasurable
        hcont.measurable.aestronglyMeasurable (μ := μn)
      rw [hmp.map_eq] at him
      exact him.symm
    have hcs_P : (∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
        (noiseFunc ωStar z) ^ 2 * ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ∂P) ≤
        Real.sqrt (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) *
          Real.sqrt (∫ z, ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2 ∂P) := by
      let f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun z ↦ (noiseFunc ωStar z) ^ 2
      let g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
        fun z ↦ ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ
      have hf2 : Integrable (fun z ↦ f z ^ 2) P := by
        simpa only [f, show ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 by intro t; ring] using hξ4_int
      have hfg : Integrable (fun z ↦ f z * g z) P := hprod_int_P
      have hsq_le : (∫ z, f z * g z ∂P) ^ 2 ≤ (∫ z, f z ^ 2 ∂P) * (∫ z, g z ^ 2 ∂P) := by
        by_cases hg0 : ∫ z, g z ^ 2 ∂P = 0
        · have hae_g : (fun z ↦ g z ^ 2) =ᵐ[P] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hquad2_int).mp hg0
          have hae_fg : (fun z ↦ f z * g z) =ᵐ[P] fun _ ↦ 0 := by
            filter_upwards [hae_g] with z hz
            have hgz : g z = 0 := sq_eq_zero_iff.mp hz
            simp [hgz]
          rw [integral_congr_ae hae_fg, integral_zero, zero_pow two_ne_zero, hg0, mul_zero]
        · have hg_pos : 0 < ∫ z, g z ^ 2 ∂P :=
            lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hg0)
          let t : ℝ := (∫ z, f z * g z ∂P) / (∫ z, g z ^ 2 ∂P)
          have hnn_int : 0 ≤ ∫ z, (f z - t * g z) ^ 2 ∂P :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hexp : ∫ z, (f z - t * g z) ^ 2 ∂P =
              ∫ z, f z ^ 2 ∂P - (2 * t) * ∫ z, f z * g z ∂P + t ^ 2 * ∫ z, g z ^ 2 ∂P := by
            have heq : (fun z ↦ (f z - t * g z) ^ 2) =
                fun z ↦ f z ^ 2 - (2 * t) * (f z * g z) + t ^ 2 * g z ^ 2 := by
              ext z; ring
            have h1 : Integrable (fun z ↦ f z ^ 2 - (2 * t) * (f z * g z)) P :=
              hf2.sub (hfg.const_mul (2 * t))
            have h2 : Integrable (fun z ↦ t ^ 2 * g z ^ 2) P := hquad2_int.const_mul (t ^ 2)
            rw [heq, integral_add h1 h2, integral_sub hf2 (hfg.const_mul (2 * t)),
              integral_const_mul, integral_const_mul]
          rw [hexp] at hnn_int
          have hcalc : (∫ z, f z ^ 2 ∂P) * (∫ z, g z ^ 2 ∂P) - (∫ z, f z * g z ∂P) ^ 2 =
              (∫ z, g z ^ 2 ∂P) * (∫ z, f z ^ 2 ∂P - (2 * t) * ∫ z, f z * g z ∂P +
                t ^ 2 * ∫ z, g z ^ 2 ∂P) := by
            dsimp only [t]; field_simp [hg_pos.ne']; ring
          have hmul_nn : 0 ≤ (∫ z, f z ^ 2 ∂P) * (∫ z, g z ^ 2 ∂P) - (∫ z, f z * g z ∂P) ^ 2 :=
            hcalc ▸ mul_nonneg hg_pos.le hnn_int
          linarith
      have hf2_eq : ∫ z, f z ^ 2 ∂P = ∫ z, (noiseFunc ωStar z) ^ 4 ∂P :=
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [f]; ring)
      calc ∫ z, f z * g z ∂P
          ≤ |∫ z, f z * g z ∂P| := le_abs_self _
        _ = Real.sqrt ((∫ z, f z * g z ∂P) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((∫ z, f z ^ 2 ∂P) * (∫ z, g z ^ 2 ∂P)) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) *
              Real.sqrt (∫ z, ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2 ∂P) := by
            rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), hf2_eq]
    have hξ4_sq : Real.sqrt (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) ≤ K_ξ ^ 2 * risk P ωStar := by
      have hnn : 0 ≤ ∫ z, (noiseFunc ωStar z) ^ 4 ∂P :=
        integral_nonneg fun z ↦ by
          rw [show (noiseFunc ωStar z) ^ 4 = ((noiseFunc ωStar z) ^ 2) ^ 2 by ring]
          exact sq_nonneg ((noiseFunc ωStar z) ^ 2)
      have hpow2 : (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) ^ (1 / 2 : ℝ) =
          Real.sqrt (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) := (Real.sqrt_eq_rpow _).symm
      have hpow_sq := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hξ_l4 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul hnn, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, hpow2, Real.rpow_two,
        mul_pow, Real.sq_sqrt (risk_nonneg P ωStar)] at hpow_sq
      exact hpow_sq
    have hrisk_le : risk P ωStar ≤ m ^ 2 := risk_le_sq_of_isResponseBounded hb hrm.2 hOpt
    have hquad_le := integral_quadForm_inv_popSecondMoment_sq_le hX4 hSigma hc_pos.le hl4l2
    have hquad_sqrt : Real.sqrt (∫ z, ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2 ∂P) ≤
        Real.sqrt c * (d : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hquad_le
      rwa [Real.sqrt_mul hc_pos.le, Real.sqrt_sq (Nat.cast_nonneg d)] at h1
    have hprod_bound : (∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
        (noiseFunc ωStar z) ^ 2 * ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ∂P) ≤
        K_ξ ^ 2 * Real.sqrt c * (d : ℝ) * m ^ 2 := by
      calc (∫ z, (noiseFunc ωStar z) ^ 2 * ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ∂P)
          ≤ Real.sqrt (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) *
              Real.sqrt (∫ z, ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ^ 2 ∂P) := hcs_P
        _ ≤ (K_ξ ^ 2 * m ^ 2) * (Real.sqrt c * (d : ℝ)) := by
            refine mul_le_mul ?_ hquad_sqrt (Real.sqrt_nonneg _) (by positivity)
            exact hξ4_sq.trans (mul_le_mul_of_nonneg_left hrisk_le (sq_nonneg K_ξ))
        _ = K_ξ ^ 2 * Real.sqrt c * (d : ℝ) * m ^ 2 := by ring
    have hterm1 : (2 / (n : ℝ)) * (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (noiseFunc ωStar (s i₀)) ^ 2 *
          ⟪(s i₀).1, (popSecondMoment P)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ ∂μn) ≤
        2 * K_ξ ^ 2 * Real.sqrt c * ((d : ℝ) * m ^ 2 / (n : ℝ)) := by
      rw [hmap_prod]
      calc (2 / (n : ℝ)) * (∫ z, (noiseFunc ωStar z) ^ 2 *
            ⟪z.1, (popSecondMoment P)⁻¹.toEuclideanLin z.1⟫_ℝ ∂P)
          ≤ (2 / (n : ℝ)) * (K_ξ ^ 2 * Real.sqrt c * (d : ℝ) * m ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_bound (by positivity)
        _ = 2 * K_ξ ^ 2 * Real.sqrt c * ((d : ℝ) * m ^ 2 / (n : ℝ)) := by ring
    have hterm2 : μn.real Eᶜ * (2 * (m ^ 2 + r ^ 2 * b ^ 2)) ≤
        2 * ((d : ℝ) * m ^ 2 / (n : ℝ)) + 2 * (r ^ 2 * b ^ 2 / (n : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      calc μn.real Eᶜ * (2 * (m ^ 2 + r ^ 2 * b ^ 2))
          ≤ (n : ℝ)⁻¹ * (2 * (m ^ 2 + r ^ 2 * b ^ 2)) :=
            mul_le_mul_of_nonneg_right hEc_prob (by positivity)
        _ = 2 * (m ^ 2 / (n : ℝ)) + 2 * (r ^ 2 * b ^ 2 / (n : ℝ)) := by ring
        _ ≤ 2 * ((d : ℝ) * m ^ 2 / (n : ℝ)) + 2 * (r ^ 2 * b ^ 2 / (n : ℝ)) := by
            have hm1 : m ^ 2 ≤ (d : ℝ) * m ^ 2 := le_mul_of_one_le_left (sq_nonneg m) hd1
            gcongr
    linarith

/-- **Logarithm-Free Multiplier Bound under `L_4`–`L_2` Equivalence (`IsUnit` / `Lp` Norm Form)**:
stated using `IsUnit (popSecondMoment P)` (full-rank population covariance) and
`eLpNorm (noiseFunc ωStar) 4 P ≤ K_ξ * eLpNorm (noiseFunc ωStar) 2 P`. -/
theorem multiplierTerm_le_of_l4_l2 {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {ωStar : EuclideanSpace ℝ (Fin d)}
    {r m b lam c K_ξ : ℝ} (hb : 0 ≤ b) (hrm : IsBoundedRegressionLaw P r m)
    (hOpt : IsOptimalPredictor P b ωStar) (hSigma : IsUnit (popSecondMoment P))
    (hc : 1 ≤ c) (hK : 0 ≤ K_ξ) (hlam : 0 < lam)
    (hξ_l4 : eLpNorm (noiseFunc ωStar) 4 P ≤ ENNReal.ofReal K_ξ * eLpNorm (noiseFunc ωStar) 2 P)
    (hl4l2 : ∀ ω : EuclideanSpace ℝ (Fin d),
      ∫ z, ⟪ω, z.1⟫_ℝ ^ 4 ∂P ≤ c * (∫ z, ⟪ω, z.1⟫_ℝ ^ 2 ∂P) ^ 2)
    (hn_large : (2048 * c + 4096 * c * Real.log (16384 * c)) * (d : ℝ) ≤ (n : ℝ))
    (hn : 0 < n) :
    multiplierTerm (n := n) P lam ωStar ≤
      (2 * K_ξ ^ 2 * Real.sqrt c + 2) * ((d : ℝ) * m ^ 2 / (n : ℝ)) +
        2 * (r ^ 2 * b ^ 2 / (n : ℝ)) := by
  have hSigma_pd : (popSecondMoment P).PosDef :=
    (posDef_popSecondMoment_iff_isUnit (hrm.1.memLp_fst 2)).mpr hSigma
  have hX4 : MemLp Prod.fst 4 P := hrm.1.memLp_fst 4
  have hY : HasSquareIntegrableResponse P := hrm.2.hasSquareIntegrableResponse
  have hnoise_lp2 : MemLp (noiseFunc ωStar) 2 P :=
    hY.sub ((innerSL ℝ ωStar).comp_memLp' (hrm.1.memLp_fst 2))
  have hnoise_lp4 : MemLp (noiseFunc ωStar) 4 P :=
    (MemLp.of_bound measurable_snd.aestronglyMeasurable m hrm.2.2).sub
      ((innerSL ℝ ωStar).comp_memLp' hX4)
  have h2_ne_top : eLpNorm (noiseFunc ωStar) 2 P ≠ ⊤ := hnoise_lp2.eLpNorm_lt_top.ne
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2_ne_top) hξ_l4
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at htoReal
  have habs4 : ∀ t : ℝ, |t| ^ (4 : ℕ) = t ^ (4 : ℕ) := fun t ↦ by
    calc |t| ^ (4 : ℕ) = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ (4 : ℕ) := by ring
  have h4_eq : (eLpNorm (noiseFunc ωStar) 4 P).toReal =
      (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hnoise_lp4.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hae : ∀ z : EuclideanSpace ℝ (Fin d) × ℝ,
        ‖noiseFunc ωStar z‖ₑ ^ (4 : ℝ) = ENNReal.ofReal ((noiseFunc ωStar z) ^ 4) := fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), habs4]
    have h4_int : Integrable (fun z ↦ (noiseFunc ωStar z) ^ 4) P := by
      simpa only [Real.norm_eq_abs, habs4] using hnoise_lp4.integrable_norm_pow (by decide)
    have h4_nn : ∀ z, 0 ≤ (noiseFunc ωStar z) ^ 4 := fun z ↦ by
      rw [show (noiseFunc ωStar z) ^ 4 = ((noiseFunc ωStar z) ^ 2) ^ 2 by ring]
      exact sq_nonneg ((noiseFunc ωStar z) ^ 2)
    have hint_nn : 0 ≤ ∫ z, (noiseFunc ωStar z) ^ 4 ∂P := integral_nonneg h4_nn
    rw [lintegral_congr_ae (ae_of_all _ hae),
      ← ofReal_integral_eq_lintegral_ofReal h4_int (ae_of_all _ h4_nn),
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hint_nn]
  have h2_eq : (eLpNorm (noiseFunc ωStar) 2 P).toReal = Real.sqrt (risk P ωStar) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hnoise_lp2.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hae : ∀ z : EuclideanSpace ℝ (Fin d) × ℝ,
        ‖noiseFunc ωStar z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((noiseFunc ωStar z) ^ 2) := fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have h2_int : Integrable (fun z ↦ (noiseFunc ωStar z) ^ 2) P :=
      integrable_sq_sub_inner_of_memLp (hrm.1.memLp_fst 2) hY ωStar
    rw [lintegral_congr_ae (ae_of_all _ hae),
      ← ofReal_integral_eq_lintegral_ofReal h2_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      integral_noiseFunc_sq_eq_risk, Real.sqrt_eq_rpow]
  rw [h4_eq, h2_eq] at htoReal
  exact multiplierTerm_le_of_fourthMoment_l4_l2 hb hrm hOpt hSigma_pd hc hlam htoReal hl4l2
    hn_large hn

/-- **Ridge Regression Logarithm-Free Excess-Risk Bound under `L_4`–`L_2` Equivalence**:
combining `ridgeEstimator_constrained_excess_risk_le` at `lam ≥ 3 * r^2` with the fourth-moment
multiplier bound `multiplierTerm_le_of_fourthMoment_l4_l2`, ridge regression matches Shamir's
`d m^2 / n + r^2 b^2 / n` rate up to constants depending only on `(c, K_ξ)` with no logarithmic
factor. -/
theorem ridgeEstimator_excess_risk_le_of_l4_l2 {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {ωStar : EuclideanSpace ℝ (Fin d)}
    {r m b c K_ξ : ℝ} (hb : 0 ≤ b) (hr_pos : 0 < r) (hrm : IsBoundedRegressionLaw P r m)
    (hOpt : IsOptimalPredictor P b ωStar) (hSigma : (popSecondMoment P).PosDef)
    (hc : 1 ≤ c)
    (hξ_l4 : (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ K_ξ * Real.sqrt (risk P ωStar))
    (hl4l2 : ∀ ω : EuclideanSpace ℝ (Fin d),
      ∫ z, ⟪ω, z.1⟫_ℝ ^ 4 ∂P ≤ c * (∫ z, ⟪ω, z.1⟫_ℝ ^ 2 ∂P) ^ 2)
    (hn_large : (2048 * c + 4096 * c * Real.log (16384 * c)) * (d : ℝ) ≤ (n : ℝ))
    (hn : 0 < n) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        risk P (ridgeEstimator (fun k ↦ (s k).1) (fun k ↦ (s k).2) (3 * r ^ 2))
        ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      14 * (2 * K_ξ ^ 2 * Real.sqrt c + 2) * ((d : ℝ) * m ^ 2 / (n : ℝ)) +
        (59 / 2 : ℝ) * (r ^ 2 * b ^ 2 / (n : ℝ)) := by
  have hlam : 0 < 3 * r ^ 2 := by positivity
  have hridge := ridgeEstimator_constrained_excess_risk_le hn hb hrm.1
    hrm.2.hasSquareIntegrableResponse hlam le_rfl hOpt.1
  have hmult := multiplierTerm_le_of_fourthMoment_l4_l2 hb hrm hOpt hSigma hc hlam hξ_l4 hl4l2
    hn_large hn
  have hbias : (3 * r ^ 2) * b ^ 2 / (2 * (n : ℝ)) = (3 / 2 : ℝ) * (r ^ 2 * b ^ 2 / (n : ℝ)) := by
    ring
  linarith

/-- **Constrained Least Squares Excess-Risk Bound under `L_4`–`L_2` Equivalence**: combining
`thm_main_repaired_explicit` at `lam = 1` with `multiplierTerm_le_of_fourthMoment_l4_l2` shows that
any constrained least squares estimator matches Shamir's `d m^2 / n + r^2 b^2 / n` benchmark up to
constants depending only on `(c, K_ξ)` and the low-noise `log(2 * min n d)` factor. -/
theorem constrainedERM_excess_risk_le_of_l4_l2 {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) (hd : 0 < d) {ωStar : EuclideanSpace ℝ (Fin d)}
    {r m b c K_ξ : ℝ} (hb : 0 < b) (hr_pos : 0 < r) (hrm : IsBoundedRegressionLaw P r m)
    (hOpt : IsOptimalPredictor P b ωStar) (hSigma : (popSecondMoment P).PosDef)
    (hc : 1 ≤ c)
    (hξ_l4 : (∫ z, (noiseFunc ωStar z) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ K_ξ * Real.sqrt (risk P ωStar))
    (hl4l2 : ∀ ω : EuclideanSpace ℝ (Fin d),
      ∫ z, ⟪ω, z.1⟫_ℝ ^ 4 ∂P ≤ c * (∫ z, ⟪ω, z.1⟫_ℝ ^ 2 ∂P) ^ 2)
    (hn_large : (2048 * c + 4096 * c * Real.log (16384 * c)) * (d : ℝ) ≤ (n : ℝ))
    {ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)}
    (hmeas : AEMeasurable ωHat (Measure.pi fun _ : Fin n ↦ P))
    (hERM : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ P),
      IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) :
    (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P)) - risk P ωStar ≤
      9600 * (2 * K_ξ ^ 2 * Real.sqrt c + 2) * ((d : ℝ) * m ^ 2 / (n : ℝ)) +
        19224 * (r ^ 2 * b ^ 2 / (n : ℝ)) +
        42000000 * (r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ)) := by
  have hmain := thm_main_repaired_explicit hn hd hb hr_pos zero_lt_one hOpt hrm.1
    hrm.2.hasSquareIntegrableResponse hmeas hERM
  have hmult := multiplierTerm_le_of_fourthMoment_l4_l2 hb.le hrm hOpt hSigma hc
    (by positivity : 0 < (1 : ℝ) * r ^ 2) hξ_l4 hl4l2 hn_large hn
  have hreg : (1 : ℝ) * r ^ 2 * b ^ 2 / (n : ℝ) = r ^ 2 * b ^ 2 / (n : ℝ) := by ring
  linarith

/-- **Joint Intended-Domain Non-Vacuity Witness for the `L_4`–`L_2` Multiplier Bound**: the uniform
law on `{±1}^2 × {±1}` in `EuclideanSpace ℝ (Fin 2) × ℝ` satisfies
`IsBoundedRegressionLaw P (√2) 1`, `IsOptimalPredictor P 1 0`, `popSecondMoment P = 1` (positive
definite), marginal `L_4`–`L_2` with `c = 3`, and noise `L_4`–`L_2` with `K_ξ = 1` simultaneously
for large enough `n`. -/
theorem l4_l2_multiplier_nonvacuity_fin2 :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (ωStar : EuclideanSpace ℝ (Fin 2)) (n : ℕ),
      IsProbabilityMeasure P ∧
      0 < n ∧
      IsBoundedRegressionLaw P (Real.sqrt 2) 1 ∧
      IsOptimalPredictor P 1 ωStar ∧
      (popSecondMoment P).PosDef ∧
      ((∫ z, (noiseFunc ωStar z) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ 1 * Real.sqrt (risk P ωStar)) ∧
      (∀ ω : EuclideanSpace ℝ (Fin 2),
        ∫ z, ⟪ω, z.1⟫_ℝ ^ 4 ∂P ≤ 3 * (∫ z, ⟪ω, z.1⟫_ℝ ^ 2 ∂P) ^ 2) ∧
      ((2048 * (3 : ℝ) + 4096 * (3 : ℝ) * Real.log (16384 * (3 : ℝ))) * (2 : ℝ) ≤ (n : ℝ)) := by
  let pts : Fin 2 × Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ := fun p ↦
    let s₀ : ℝ := if p.1 = 0 then 1 else -1
    let s₁ : ℝ := if p.2.1 = 0 then 1 else -1
    let sy : ℝ := if p.2.2 = 0 then 1 else -1
    (WithLp.toLp 2 ![s₀, s₁], sy)
  let P : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    ∑ p : Fin 2 × Fin 2 × Fin 2, ((8 : ℝ≥0∞)⁻¹) • Measure.dirac (pts p)
  have hP_eval : ∀ A : Set (EuclideanSpace ℝ (Fin 2) × ℝ),
      P A = ∑ p : Fin 2 × Fin 2 × Fin 2, ((8 : ℝ≥0∞)⁻¹) * Measure.dirac (pts p) A := fun A ↦ by
    dsimp only [P]
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, smul_eq_mul]
  have hP_univ : P Set.univ = 1 := by
    rw [hP_eval]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hpts_norm : ∀ p : Fin 2 × Fin 2 × Fin 2, ‖(pts p).1‖ = Real.sqrt 2 := fun p ↦ by
    rcases p with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
    · simp only [pts, EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs]
      norm_num
  have hpts_y : ∀ p : Fin 2 × Fin 2 × Fin 2, |(pts p).2| = 1 := fun p ↦ by
    rcases p with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [pts]
  have hbdd : IsBoundedRegressionLaw P (Real.sqrt 2) 1 := by
    refine ⟨⟨Real.sqrt_nonneg 2, ae_iff.mpr ?_⟩, ⟨zero_le_one, ae_iff.mpr ?_⟩⟩
    · rw [hP_eval]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hnot : (pts p) ∉ {z : EuclideanSpace ℝ (Fin 2) × ℝ | ¬‖z.1‖ ≤ Real.sqrt 2} := by
        simp [hpts_norm p]
      rw [Measure.dirac_apply' _ (by measurability), Set.indicator_of_notMem hnot, mul_zero]
    · rw [hP_eval]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hnot : (pts p) ∉ {z : EuclideanSpace ℝ (Fin 2) × ℝ | ¬|z.2| ≤ 1} := by
        simp [hpts_y p]
      rw [Measure.dirac_apply' _ (by measurability), Set.indicator_of_notMem hnot, mul_zero]
  have hint_P : ∀ f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
      ∫ z, f z ∂P = (8 : ℝ)⁻¹ * ∑ p : Fin 2 × Fin 2 × Fin 2, f (pts p) := fun f ↦ by
    have hi : ∀ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)),
        Integrable f (((8 : ℝ≥0∞)⁻¹) • Measure.dirac (pts p)) := fun p _ ↦
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    simp only [P]
    rw [integral_finsetSum_measure hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_smul_measure, integral_dirac]
    norm_num
  have hrisk_eq : ∀ ω : EuclideanSpace ℝ (Fin 2),
      risk P ω = 1 + ω.ofLp 0 ^ 2 + ω.ofLp 1 ^ 2 := fun ω ↦ by
    rw [risk_def, hint_P]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, pts, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  have hopt : IsOptimalPredictor P 1 (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨zero_mem_ballConstraint zero_le_one, fun ω _ ↦ ?_⟩
    rw [hrisk_eq 0, hrisk_eq ω]
    simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    nlinarith [sq_nonneg (ω.ofLp 0), sq_nonneg (ω.ofLp 1)]
  have hSigma_one : popSecondMoment P = 1 := by
    ext j k
    rw [popSecondMoment_apply, hint_P]
    fin_cases j <;> fin_cases k <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, pts] <;> norm_num
  have hSigma_pd : (popSecondMoment P).PosDef := hSigma_one ▸ Matrix.PosDef.one
  have hrisk0 : risk P (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
    rw [hrisk_eq 0]; simp
  have hξ_l4 : (∫ z, (noiseFunc (0 : EuclideanSpace ℝ (Fin 2)) z) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤
      1 * Real.sqrt (risk P 0) := by
    rw [hint_P, hrisk0, Real.sqrt_one, mul_one]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, pts, noiseFunc_apply, inner_zero_left,
      sub_zero]
    norm_num
  have hl4l2 : ∀ ω : EuclideanSpace ℝ (Fin 2),
      ∫ z, ⟪ω, z.1⟫_ℝ ^ 4 ∂P ≤ 3 * (∫ z, ⟪ω, z.1⟫_ℝ ^ 2 ∂P) ^ 2 := fun ω ↦ by
    rw [hint_P, hint_P]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, pts, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    nlinarith [sq_nonneg (ω.ofLp 0 ^ 2 - ω.ofLp 1 ^ 2), sq_nonneg (ω.ofLp 0 * ω.ofLp 1)]
  obtain ⟨N, hN⟩ := exists_nat_ge
    (max 1 ((2048 * (3 : ℝ) + 4096 * (3 : ℝ) * Real.log (16384 * (3 : ℝ))) * (2 : ℝ)))
  have hN_pos : 0 < N := by
    have : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hN_large :
      (2048 * (3 : ℝ) + 4096 * (3 : ℝ) * Real.log (16384 * (3 : ℝ))) * (2 : ℝ) ≤ (N : ℝ) :=
    (le_max_right _ _).trans hN
  exact ⟨P, 0, N, hP_prob, hN_pos, hbdd, hopt, hSigma_pd, hξ_l4, hl4l2, hN_large⟩

/-! ### 2. Unified Proper-versus-Improper Statistical Separation (Informal Main Theorem) -/

private def padZero {d' d : ℕ} (_hdd' : d' ≤ d)
    (x : EuclideanSpace ℝ (Fin d')) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if hj : j.1 < d' then x.ofLp ⟨j.1, hj⟩ else 0

private def projPrefix {d' d : ℕ} (hdd' : d' ≤ d)
    (ω : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d') :=
  WithLp.toLp 2 fun i : Fin d' ↦ ω.ofLp (Fin.castLE hdd' i)

private lemma projPrefix_padZero {d' d : ℕ} (hdd' : d' ≤ d)
    (x : EuclideanSpace ℝ (Fin d')) :
    projPrefix hdd' (padZero hdd' x) = x := by
  ext i; simp [projPrefix, padZero]

private lemma inner_padZero {d' d : ℕ} (hdd' : d' ≤ d)
    (ω : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d')) :
    ⟪ω, padZero hdd' x⟫_ℝ = ⟪projPrefix hdd' ω, x⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsplit : (∑ j : Fin d, (padZero hdd' x).ofLp j * ω.ofLp j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < d'),
        (padZero hdd' x).ofLp j * ω.ofLp j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.1 < d')]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.1 < d'),
        (padZero hdd' x).ofLp j * ω.ofLp j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : ¬ j.1 < d' := (Finset.mem_filter.mp hj).2
      simp [padZero, hnot]
    rw [hzero, add_zero]
  change (∑ j : Fin d, (padZero hdd' x).ofLp j * ω.ofLp j) =
    ∑ i : Fin d', x.ofLp i * (projPrefix hdd' ω).ofLp i
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun i _ ↦ Fin.castLE hdd' i) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
  · intro i₁ _ i₂ _ h; exact Fin.castLE_injective hdd' h
  · intro j hj
    have hjlt : j.1 < d' := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    simp [padZero, projPrefix, i.2]

private lemma norm_padZero {d' d : ℕ} (hdd' : d' ≤ d)
    (x : EuclideanSpace ℝ (Fin d')) : ‖padZero hdd' x‖ = ‖x‖ := by
  have hsq : ‖padZero hdd' x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_padZero, projPrefix_padZero,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (padZero hdd' x), norm_nonneg x]

private lemma norm_projPrefix_le {d' d : ℕ} (hdd' : d' ≤ d)
    (ω : EuclideanSpace ℝ (Fin d)) : ‖projPrefix hdd' ω‖ ≤ ‖ω‖ := by
  have hsq : ‖projPrefix hdd' ω‖ ^ 2 ≤ ‖ω‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hmap : ∑ i : Fin d', ‖(projPrefix hdd' ω).ofLp i‖ ^ 2 =
        ∑ j ∈ Finset.univ.map (Fin.castLEEmb hdd'), ‖ω.ofLp j‖ ^ 2 := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (projPrefix hdd' ω), norm_nonneg ω]

private lemma continuous_padZero {d' d : ℕ} (hdd' : d' ≤ d) :
    Continuous (padZero hdd') := by
  let L : EuclideanSpace ℝ (Fin d') →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := padZero hdd'
      map_add' := fun x y ↦ by
        ext j; by_cases hj : j.1 < d' <;> simp [padZero, hj]
      map_smul' := fun c x ↦ by
        ext j; by_cases hj : j.1 < d' <;> simp [padZero, hj] }
  exact L.continuous_of_finiteDimensional

private lemma exists_bounded_law_erm_suboptimality_gap_all_dim :
    ∃ (d₀ : ℕ) (c_b C_n c_risk : ℝ),
      0 < c_b ∧ 0 < C_n ∧ 0 < c_risk ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ P : Measure (EuclideanSpace ℝ (Fin d) × ℝ),
          P Set.univ = 1 ∧ IsBoundedRegressionLaw P 1 1 ∧
          ∀ (n : ℕ) (b C_b : ℝ),
            c_b * Real.sqrt (d : ℝ) ≤ b → b ≤ C_b * Real.sqrt (d : ℝ) →
            C_n * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ) →
            ∀ (ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
              (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) →
              c_risk * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
                  (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) -
                    constrainedMinRisk P b ∧
                (c_risk / (1 + C_b ^ 2)) * Real.sqrt (d : ℝ) *
                    (((d : ℝ) * 1 ^ 2) / (n : ℝ) + (1 ^ 2 * b ^ 2) / (n : ℝ)) ≤
                  (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) -
                    constrainedMinRisk P b := by
  classical
  refine ⟨256, 17, 256, 1 / 71663616, by norm_num, by norm_num, by norm_num, ?_⟩
  intro d hd256
  let k : ℕ := Nat.sqrt d
  let d' : ℕ := k * k
  have hk16 : 16 ≤ k := by
    have h16 : 16 * 16 ≤ d := by omega
    exact Nat.le_sqrt.mpr h16
  have hd'_sq : IsSquare d' := ⟨k, rfl⟩
  have hd'256 : 256 ≤ d' := by
    dsimp [d']
    nlinarith
  have hdd' : d' ≤ d := Nat.sqrt_le d
  have hd_lt_4d' : d ≤ 4 * d' := by
    have hlt : d < (k + 1) * (k + 1) := Nat.lt_succ_sqrt d
    have hle : (k + 1) * (k + 1) ≤ 4 * (k * k) := by nlinarith
    exact le_of_lt (lt_of_lt_of_le hlt hle)
  let φ : EuclideanSpace ℝ (Fin d') × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun z ↦ (padZero hdd' z.1, z.2)
  have hφ_cont : Continuous φ :=
    ((continuous_padZero hdd').comp continuous_fst).prodMk continuous_snd
  have hφ_meas : Measurable φ := hφ_cont.measurable
  let P : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := (badDistMeasure d').map φ
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_univ : P Set.univ = 1 := measure_univ
  have hP_bdd : IsBoundedRegressionLaw P 1 1 := by
    refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
    · have hae : ∀ᵐ z ∂badDistMeasure d', ‖(φ z).1‖ ≤ 1 := by
        filter_upwards [ae_badDistMeasure_norm_le_one hd'_sq] with z hz
        simpa [φ, norm_padZero] using hz.1
      exact (ae_map_iff hφ_meas.aemeasurable
        (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const)).mpr hae
    · have hae : ∀ᵐ z ∂badDistMeasure d', |(φ z).2| ≤ 1 := by
        filter_upwards [ae_badDistMeasure_norm_le_one hd'_sq] with z hz
        simpa [φ] using hz.2
      exact (ae_map_iff hφ_meas.aemeasurable
        (measurableSet_le (continuous_abs.measurable.comp measurable_snd)
          measurable_const)).mpr hae
  have hrisk_eq : ∀ ω : EuclideanSpace ℝ (Fin d),
      risk P ω = risk (badDistMeasure d') (projPrefix hdd' ω) := by
    intro ω
    rw [risk_def, risk_def]
    have hint_g : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) P :=
      ((continuous_snd.sub
        (continuous_const.inner continuous_fst)).pow 2).measurable.aestronglyMeasurable
    rw [integral_map hφ_meas.aemeasurable hint_g]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp [φ]
    rw [inner_padZero]
  refine ⟨P, hP_univ, hP_bdd, fun n b C_b hb_lo hb_hi hn ωHat hERM ↦ ?_⟩
  have hmin_eq : constrainedMinRisk P b = constrainedMinRisk (badDistMeasure d') b := by
    rw [constrainedMinRisk_def, constrainedMinRisk_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf ?_ ?_
      · exact ⟨risk (badDistMeasure d') 0, 0,
          zero_mem_ballConstraint (le_trans (by positivity) hb_lo), rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        have hu' : padZero hdd' u ∈ ballConstraint d b := by
          rw [mem_ballConstraint_iff, norm_padZero]
          exact mem_ballConstraint_iff.mp hu
        have hle := constrainedMinRisk_le_risk P hu'
        rw [constrainedMinRisk_def, hrisk_eq, projPrefix_padZero] at hle
        exact hle
    · refine le_csInf ?_ ?_
      · exact ⟨risk P 0, 0, zero_mem_ballConstraint (le_trans (by positivity) hb_lo), rfl⟩
      · rintro _ ⟨ω, hω, rfl⟩
        have hω' : projPrefix hdd' ω ∈ ballConstraint d' b :=
          mem_ballConstraint_iff.mpr ((norm_projPrefix_le hdd' ω).trans
            (mem_ballConstraint_iff.mp hω))
        rw [hrisk_eq, ← constrainedMinRisk_def]
        exact constrainedMinRisk_le_risk (badDistMeasure d') hω'
  let liftSample : (Fin n → EuclideanSpace ℝ (Fin d') × ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := fun s₀ i ↦ φ (s₀ i)
  let ωHat' : (Fin n → EuclideanSpace ℝ (Fin d') × ℝ) → EuclideanSpace ℝ (Fin d') :=
    fun s₀ ↦ projPrefix hdd' (ωHat (liftSample s₀))
  have hERM' : ∀ s₀,
      IsConstrainedERM (sampleCovariates s₀) (sampleResponses s₀) b (ωHat' s₀) := by
    intro s₀
    have hs := hERM (liftSample s₀)
    refine ⟨mem_ballConstraint_iff.mpr ((norm_projPrefix_le hdd' _).trans
      (mem_ballConstraint_iff.mp hs.1)), fun u hu ↦ ?_⟩
    have hu' : padZero hdd' u ∈ ballConstraint d b := by
      rw [mem_ballConstraint_iff, norm_padZero]
      exact mem_ballConstraint_iff.mp hu
    have hloss1 : empiricalSumSqLoss (sampleCovariates s₀) (sampleResponses s₀) (ωHat' s₀) =
        empiricalSumSqLoss (sampleCovariates (liftSample s₀))
          (sampleResponses (liftSample s₀)) (ωHat (liftSample s₀)) := by
      rw [empiricalSumSqLoss_def, empiricalSumSqLoss_def]
      simp only [sampleCovariates_apply, sampleResponses_apply, liftSample, φ, ωHat']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_padZero]
    have hloss2 : empiricalSumSqLoss (sampleCovariates s₀) (sampleResponses s₀) u =
        empiricalSumSqLoss (sampleCovariates (liftSample s₀))
          (sampleResponses (liftSample s₀)) (padZero hdd' u) := by
      rw [empiricalSumSqLoss_def, empiricalSumSqLoss_def]
      simp only [sampleCovariates_apply, sampleResponses_apply, liftSample, φ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_padZero, projPrefix_padZero]
    rw [hloss1, hloss2]
    exact hs.2 (padZero hdd' u) hu'
  have hF_supp : ∃ Fn : Finset (Fin n → EuclideanSpace ℝ (Fin d') × ℝ),
      ∀ᵐ s₀ ∂Measure.pi (fun _ : Fin n ↦ badDistMeasure d'), s₀ ∈ (Fn : Set _) := by
    let F : Finset (EuclideanSpace ℝ (Fin d') × ℝ) := (finite_badDistSupport d').toFinset
    let Fn : Finset (Fin n → EuclideanSpace ℝ (Fin d') × ℝ) :=
      Fintype.piFinset fun _ : Fin n ↦ F
    refine ⟨Fn, ?_⟩
    have hall : ∀ i : Fin n, ∀ᵐ s₀ ∂Measure.pi (fun _ : Fin n ↦ badDistMeasure d'),
        s₀ i ∈ badDistSupport d' := fun i ↦
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin n ↦ badDistMeasure d') i).quasiMeasurePreserving.ae (ae_mem_badDistSupport d')
    filter_upwards [eventually_all.mpr hall] with s₀ hs₀
    exact Finset.mem_coe.mpr
      (Fintype.mem_piFinset.mpr fun i ↦ (finite_badDistSupport d').mem_toFinset.mpr (hs₀ i))
  obtain ⟨Fn, hae_Fn⟩ := hF_supp
  let Fn_d : Finset (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := Fn.image liftSample
  have hpi_map : (Measure.pi fun _ : Fin n ↦ P) =
      (Measure.pi fun _ : Fin n ↦ badDistMeasure d').map liftSample := by
    have hmp : MeasurePreserving liftSample (Measure.pi fun _ : Fin n ↦ badDistMeasure d')
        (Measure.pi fun _ : Fin n ↦ P) :=
      measurePreserving_pi (fun _ ↦ badDistMeasure d') (fun _ ↦ P)
        (fun _ ↦ ⟨hφ_meas, rfl⟩)
    exact hmp.map_eq.symm
  have hlift_meas : Measurable liftSample :=
    measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i)
  have hae_Fn_d : ∀ᵐ s ∂Measure.pi (fun _ : Fin n ↦ P), s ∈ (Fn_d : Set _) := by
    rw [hpi_map]
    exact (ae_map_iff hlift_meas.aemeasurable Fn_d.finite_toSet.measurableSet).mpr
      (hae_Fn.mono fun s₀ hs₀ ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s₀, hs₀, rfl⟩))
  let g : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun s ↦ risk P (ωHat s)
  let g_meas : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun s ↦ ∑ s₁ ∈ Fn_d, ({s₁} : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)).indicator
      (fun _ ↦ g s₁) s
  have hg_meas : Measurable g_meas := by
    refine Finset.measurable_sum Fn_d fun s₁ _ ↦ ?_
    exact measurable_const.indicator (measurableSet_singleton s₁)
  have hae_g : ∀ᵐ s ∂Measure.pi (fun _ : Fin n ↦ P), g s = g_meas s := by
    filter_upwards [hae_Fn_d] with s hs
    simp only [g_meas]
    symm
    rw [Finset.sum_eq_single s]
    · exact Set.indicator_of_mem (Set.mem_singleton s) _
    · intro s₁ _ hne
      exact Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hne.symm) _
    · intro hnot
      exact absurd (Finset.mem_coe.mp hs) hnot
  have hae_g_comp : ∀ᵐ s₀ ∂Measure.pi (fun _ : Fin n ↦ badDistMeasure d'),
      g (liftSample s₀) = g_meas (liftSample s₀) := by
    filter_upwards [hae_Fn] with s₀ hs₀
    have hs1 : liftSample s₀ ∈ Fn_d := Finset.mem_image.mpr ⟨s₀, hs₀, rfl⟩
    simp only [g_meas]
    symm
    rw [Finset.sum_eq_single (liftSample s₀)]
    · exact Set.indicator_of_mem (Set.mem_singleton _) _
    · intro s₁ _ hne
      exact Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hne.symm) _
    · intro hnot
      exact absurd hs1 hnot
  have hint_eq : (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) =
      ∫ s₀, risk (badDistMeasure d') (ωHat' s₀) ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d' := by
    calc (∫ s, g s ∂Measure.pi fun _ : Fin n ↦ P)
        = ∫ s, g_meas s ∂Measure.pi fun _ : Fin n ↦ P := integral_congr_ae hae_g
      _ = ∫ s₀, g_meas (liftSample s₀) ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d' := by
          rw [hpi_map, integral_map hlift_meas.aemeasurable hg_meas.aestronglyMeasurable]
      _ = ∫ s₀, g (liftSample s₀) ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d' :=
          integral_congr_ae (hae_g_comp.mono fun _ h ↦ h.symm)
      _ = ∫ s₀, risk (badDistMeasure d') (ωHat' s₀)
            ∂Measure.pi fun _ : Fin n ↦ badDistMeasure d' := by
          refine integral_congr_ae (ae_of_all _ fun s₀ ↦ ?_)
          exact hrisk_eq (ωHat (liftSample s₀))
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd'_le_d : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdd'
  have hb_lo' : 17 * Real.sqrt (d' : ℝ) ≤ b :=
    le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd'_le_d) (by norm_num)) hb_lo
  have hlog_le : Real.log (d' : ℝ) ≤ Real.log (d : ℝ) :=
    Real.log_le_log hd'_pos hd'_le_d
  have hlog_nn : 0 ≤ Real.log (d' : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d'))
  have hn' : 256 * (d' : ℝ) ^ 3 * Real.log (d' : ℝ) ≤ (n : ℝ) := by
    have hpow : (d' : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ hd'_pos.le hd'_le_d 3
    have hmul : 256 * (d' : ℝ) ^ 3 * Real.log (d' : ℝ) ≤
        256 * (d : ℝ) ^ 3 * Real.log (d : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hlog_le hlog_nn (by positivity)
    exact hmul.trans hn
  have hlower := erm_suboptimality_lower_bound_constrainedMinRisk hd'_sq hd'256 hb_lo' hn' hERM'
  have hd_le_4d' : (d : ℝ) ≤ 4 * (d' : ℝ) := by exact_mod_cast hd_lt_4d'
  have hrpow_le : (d : ℝ) ^ (3 / 2 : ℝ) ≤ 8 * (d' : ℝ) ^ (3 / 2 : ℝ) := by
    calc (d : ℝ) ^ (3 / 2 : ℝ) ≤ (4 * (d' : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hd_pos.le hd_le_4d' (by norm_num)
      _ = (4 : ℝ) ^ (3 / 2 : ℝ) * (d' : ℝ) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hd'_pos.le
      _ = 8 * (d' : ℝ) ^ (3 / 2 : ℝ) := by
          have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [h4]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hlog1 : (0 : ℝ) < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    exact lt_of_lt_of_le (by positivity) hn
  have hmain : (1 / 71663616 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
      (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) - constrainedMinRisk P b := by
    rw [hint_eq, hmin_eq]
    have hstep : (1 / 71663616 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
        (1 / 8957952 : ℝ) * ((d' : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) := by
      have hdiv : (d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) ≤ 8 * ((d' : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hrpow_le hn_pos.le
      linarith
    exact hstep.trans hlower
  refine ⟨hmain, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hb_nn : 0 ≤ b := le_trans (by positivity) hb_lo
  have hCb_nn : 0 ≤ C_b := by
    have h1 : 0 ≤ C_b * Real.sqrt (d : ℝ) := le_trans (by positivity) (hb_lo.trans hb_hi)
    nlinarith
  have hb_sq_le : b ^ 2 ≤ C_b ^ 2 * (d : ℝ) := by
    calc b ^ 2 ≤ (C_b * Real.sqrt (d : ℝ)) ^ 2 := pow_le_pow_left₀ hb_nn hb_hi 2
      _ = C_b ^ 2 * (d : ℝ) := by rw [mul_pow, Real.sq_sqrt hd_pos.le]
  have hshamir_le : ((d : ℝ) * 1 ^ 2) / (n : ℝ) + (1 ^ 2 * b ^ 2) / (n : ℝ) ≤
      (1 + C_b ^ 2) * ((d : ℝ) / (n : ℝ)) := by
    rw [one_pow, mul_one, one_mul, ← add_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have h1Cb_pos : 0 < 1 + C_b ^ 2 := by positivity
  refine le_trans ?_ hmain
  have h3 : (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) * Real.sqrt (d : ℝ) := by
    have := Real.sqrt_eq_rpow (d : ℝ)
    calc (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by norm_num
      _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hd_pos _ _
      _ = (d : ℝ) * Real.sqrt (d : ℝ) := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc ((1 / 71663616 : ℝ) / (1 + C_b ^ 2)) * Real.sqrt (d : ℝ) *
          (((d : ℝ) * 1 ^ 2) / (n : ℝ) + (1 ^ 2 * b ^ 2) / (n : ℝ))
      ≤ ((1 / 71663616 : ℝ) / (1 + C_b ^ 2)) * Real.sqrt (d : ℝ) *
          ((1 + C_b ^ 2) * ((d : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hshamir_le (by positivity)
    _ = (1 / 71663616 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) := by
        rw [h3]; field_simp [h1Cb_pos.ne', hn_pos.ne']

/-- **Proper-versus-Improper Statistical Separation**:
1. (*Constrained least squares lower bound*): There exist absolute constants `d₀`, `c_b > 0`,
   `C_n > 0`, and `c_risk > 0` such that for **every** dimension `d ≥ d₀`, there exists a
   probability law `P` on `ℝ^d × ℝ` with `‖X‖ ≤ 1` and `|Y| ≤ 1` `P`-a.s. (`r = 1, m = 1`) such
   that whenever `c_b √d ≤ b ≤ C_b √d` and `C_n d^3 log d ≤ n`, **every** constrained least
   squares estimator `ωHat` over `ballConstraint d b` satisfies
   `𝔼[R(ωHat)] - inf_{‖ω‖ ≤ b} R(ω) ≥ c_risk d^{3/2} / n` and exceeds Shamir's benchmark
   `(d m^2 + r^2 b^2) / n` by a factor proportional to `√d`.
2. (*Covariate-assumption-free Forster–Warmuth upper bound*): Simultaneously, the improper modified
   VAW predictor `modifiedVawPredictor` satisfies, for **every** dimension `d`, **every** sample
   size `0 < n`, **every** `m`, and **every** probability law `P` with `|Y| ≤ m` `P`-a.s. (with
   **no** assumptions on the distribution or moments of the covariates),
   `𝔼[R(f̂_FW)] - extUnconstrainedMinRisk P ≤ 2 d m^2 / n`. -/
theorem proper_vs_improper_separation :
    (∃ (d₀ : ℕ) (c_b C_n c_risk : ℝ),
      0 < c_b ∧ 0 < C_n ∧ 0 < c_risk ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ P : Measure (EuclideanSpace ℝ (Fin d) × ℝ),
          P Set.univ = 1 ∧ IsBoundedRegressionLaw P 1 1 ∧
          ∀ (n : ℕ) (b C_b : ℝ),
            c_b * Real.sqrt (d : ℝ) ≤ b → b ≤ C_b * Real.sqrt (d : ℝ) →
            C_n * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ) →
            ∀ (ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
              (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) →
              c_risk * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
                  (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) -
                    constrainedMinRisk P b ∧
                (c_risk / (1 + C_b ^ 2)) * Real.sqrt (d : ℝ) *
                    (((d : ℝ) * 1 ^ 2) / (n : ℝ) + (1 ^ 2 * b ^ 2) / (n : ℝ)) ≤
                  (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) -
                    constrainedMinRisk P b) ∧
    (∀ (d n : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
        (m : ℝ), 0 < n → IsResponseBounded P m →
      (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          predictorRisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
          ∂(Measure.pi fun _ : Fin n ↦ P)) - extUnconstrainedMinRisk P ≤
        2 * (d : ℝ) * m ^ 2 / (n : ℝ)) :=
  ⟨exists_bounded_law_erm_suboptimality_gap_all_dim,
   fun _ _ _ _ _ hn hm ↦ modifiedVawPredictor_excess_extUnconstrainedMinRisk_le hn hm⟩

/-- Specialization of `proper_vs_improper_separation` writing the Forster–Warmuth excess-risk bound
directly against Bochner `unconstrainedMinRisk P` whenever `MemLp Prod.fst 2 P` holds. -/
theorem proper_vs_improper_separation_of_memLp :
    (∃ (d₀ : ℕ) (c_b C_n c_risk : ℝ),
      0 < c_b ∧ 0 < C_n ∧ 0 < c_risk ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ P : Measure (EuclideanSpace ℝ (Fin d) × ℝ),
          P Set.univ = 1 ∧ IsBoundedRegressionLaw P 1 1 ∧
          ∀ (n : ℕ) (b C_b : ℝ),
            c_b * Real.sqrt (d : ℝ) ≤ b → b ≤ C_b * Real.sqrt (d : ℝ) →
            C_n * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ) →
            ∀ (ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
              (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) →
              c_risk * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
                  (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) -
                    constrainedMinRisk P b ∧
                (c_risk / (1 + C_b ^ 2)) * Real.sqrt (d : ℝ) *
                    (((d : ℝ) * 1 ^ 2) / (n : ℝ) + (1 ^ 2 * b ^ 2) / (n : ℝ)) ≤
                  (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) -
                    constrainedMinRisk P b) ∧
    (∀ (d n : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
        (m : ℝ), 0 < n → MemLp Prod.fst 2 P → IsResponseBounded P m →
      (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          predictorRisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
          ∂(Measure.pi fun _ : Fin n ↦ P)) - unconstrainedMinRisk P ≤
        2 * (d : ℝ) * m ^ 2 / (n : ℝ)) :=
  ⟨exists_bounded_law_erm_suboptimality_gap_all_dim,
   fun _ _ _ _ _ hn hX hm ↦ modifiedVawPredictor_excess_risk_le hn hX hm⟩

/-- **Head-to-Head Separation on the Same Unfavorable Bounded Law**: for every dimension `d ≥ d₀`,
there exists a bounded law `P` (`r = 1`, `m = 1`) on which every constrained least squares estimator
incurs expected excess risk at least `(1 / 71663616) * d^{3/2} / n`, while `modifiedVawPredictor`
simultaneously achieves expected excess risk at most `2 * d / n` even against the stronger
unconstrained infimum `unconstrainedMinRisk P ≤ constrainedMinRisk P b`. -/
theorem exists_head_to_head_erm_vs_vaw_gap :
    ∃ (d₀ : ℕ) (c_b C_n c_risk : ℝ),
      0 < c_b ∧ 0 < C_n ∧ 0 < c_risk ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ P : Measure (EuclideanSpace ℝ (Fin d) × ℝ),
          IsProbabilityMeasure P ∧ IsBoundedRegressionLaw P 1 1 ∧
          ∀ (n : ℕ) (b : ℝ),
            c_b * Real.sqrt (d : ℝ) ≤ b →
            C_n * (d : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (n : ℝ) →
            (∀ (ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
              (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) →
              c_risk * ((d : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) ≤
                (∫ s, risk P (ωHat s) ∂Measure.pi fun _ : Fin n ↦ P) -
                  constrainedMinRisk P b) ∧
            (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
                predictorRisk P (modifiedVawPredictor (fun k ↦ (s k).1) (fun k ↦ (s k).2))
                ∂(Measure.pi fun _ : Fin n ↦ P)) - unconstrainedMinRisk P ≤
              2 * (d : ℝ) / (n : ℝ) := by
  obtain ⟨d₀, c_b, C_n, c_risk, hcb, hCn, hcr, hmain⟩ :=
    exists_bounded_law_erm_suboptimality_gap_all_dim
  refine ⟨max d₀ 2, c_b, C_n, c_risk, hcb, hCn, hcr, fun d hd_max ↦ ?_⟩
  obtain ⟨P, hP_univ, hPbdd, hP⟩ := hmain d ((le_max_left _ _).trans hd_max)
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (le_max_right d₀ 2).trans hd_max
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  refine ⟨P, hP_prob, hPbdd, fun n b hb hn ↦ ⟨fun ωHat hERM ↦ ?_, ?_⟩⟩
  · exact (hP n b (max c_b (b / Real.sqrt (d : ℝ))) hb
      (by
        rw [max_mul_of_nonneg _ _ hsqrt_pos.le, div_mul_cancel₀ _ hsqrt_pos.ne']
        exact le_max_right _ _)
      hn ωHat hERM).1
  · have hn_pos' : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
    have hn_pos : 0 < n := by exact_mod_cast hn_pos'
    have hfw := modifiedVawPredictor_excess_risk_le hn_pos (hPbdd.1.memLp_fst 2) hPbdd.2
    simpa only [one_pow, mul_one] using hfw

end Papers.arxiv_2009_09304
