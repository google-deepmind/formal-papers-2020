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

public import PaperLib.Analysis.SpecialFunctions.MaternHalfInteger
public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import PaperLib.Statistics.GaussianProcess.Calibration
public import PaperLib.Statistics.GaussianProcess.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian Process Regression and Acquisition Functions

This module formalizes the Gaussian process (GP) regression model, squared-exponential and Matérn
$\nu = 3/2$ covariance kernels, and the Lower Confidence Bound (LCB) and Expected Improvement (EI)
acquisition functions from Sections 2.2 and 4.2 of del Rio-Chanona et al. (`arXiv:2009.08819v2`)
under standard Lean axioms:

1. **Squared-exponential and Matérn $\nu = 3/2$ kernels**: `gpConstantMean`, `seCovarianceKernel`
   (via `ProbabilityTheory.gaussianRBFKernel`), and `maternThreeHalvesKernel` (via
   `Real.maternCov`), with exponential-sum, diagonal quadratic-form, and closed-form identities.
2. **Observation Gram matrix and marginal log-likelihood**: `gpGramMatrix`, positive definiteness
   (`gpGramMatrix_posDef`, `gpGramMatrix_posDef_of_noise_pos`), and `gpLogLikelihood` bridged to
   `ProbabilityTheory.mvnNegLogLik` (`gpLogLikelihood_eq_neg_mvnNegLogLik_add`).
3. **Posterior mean, variance, standard deviation, and smoothness**: `gpCrossCov`,
   `gpPosteriorMeanPaper`, centered predictor `gpPosteriorMeanCentered` bridged to
   `ProbabilityTheory.simpleKrigingMean`, $C^\infty$ regularity (`contDiff_seCovarianceKernel`,
   `contDiff_gpPosteriorMeanCentered`), and `gpPosteriorVar` / `gpPosteriorStd` with
   $0 \le \sigma_f^2(\mathbf{u}) \le \sigma_n^2$ via
   `ProbabilityTheory.posSemidef_simpleKrigingPredCov`.
4. **LCB and EI acquisition functions**: `lcbAcquisition` and `eiAcquisition` (via
   `ProbabilityTheory.expectedImprovement`), closed-form Gaussian CDF/PDF identity, negated
   truncated-normal integral identity, nonpositivity, monotonicity, and concrete witnesses.

## Main declarations

* `Papers.arxiv_2009_08819.gpConstantMean`, `Papers.arxiv_2009_08819.seCovarianceKernel`,
  `Papers.arxiv_2009_08819.seCovarianceKernel_eq_exp`,
  `Papers.arxiv_2009_08819.seCovarianceKernel_eq_exp_diagonal`,
  `Papers.arxiv_2009_08819.maternThreeHalvesKernel`,
  `Papers.arxiv_2009_08819.maternThreeHalvesKernel_eq`
* `Papers.arxiv_2009_08819.gpGramMatrix`, `Papers.arxiv_2009_08819.gpGramMatrix_posDef`,
  `Papers.arxiv_2009_08819.gpLogLikelihood`,
  `Papers.arxiv_2009_08819.gpLogLikelihood_eq_neg_mvnNegLogLik_add`
* `Papers.arxiv_2009_08819.gpCrossCov`, `Papers.arxiv_2009_08819.gpPosteriorMeanPaper`,
  `Papers.arxiv_2009_08819.gpPosteriorMeanCentered`,
  `Papers.arxiv_2009_08819.gpPosteriorMeanCentered_eq_simpleKrigingMean`,
  `Papers.arxiv_2009_08819.contDiff_gpPosteriorMeanCentered`,
  `Papers.arxiv_2009_08819.gpPosteriorVar`, `Papers.arxiv_2009_08819.gpPosteriorVar_nonneg`,
  `Papers.arxiv_2009_08819.gpPosteriorStd`
* `Papers.arxiv_2009_08819.lcbAcquisition`, `Papers.arxiv_2009_08819.eiAcquisition`,
  `Papers.arxiv_2009_08819.eiAcquisition_of_pos`,
  `Papers.arxiv_2009_08819.eiAcquisition_eq_neg_setIntegral`,
  `Papers.arxiv_2009_08819.exists_nontrivial_gp_acquisition_witness`,
  `Papers.arxiv_2009_08819.gpPosteriorMeanPaper_const_obs_counterexample`

## Source correspondence

* `CACE_revision1.tex` (`arXiv:2009.08819v2`), Section 2.2 (lines 239–308):
  - Lines 250–255: `seCovarianceKernel`, `seCovarianceKernel_eq_exp`,
    `seCovarianceKernel_eq_exp_diagonal`, `gpConstantMean`.
  - Lines 260–262: `gpGramMatrix`, `gpGramMatrix_posDef`, `gpLogLikelihood`,
    `gpLogLikelihood_eq_neg_mvnNegLogLik_add`.
  - Lines 265–274 (Eq. (4) and unnumbered posterior mean/variance display on lines 271–272):
    `gpCrossCov`, `gpPosteriorMeanPaper`, `gpPosteriorMeanCentered`,
    `gpPosteriorMeanCentered_eq_simpleKrigingMean`, `gpPosteriorVar`, `gpPosteriorVar_nonneg`,
    `gpPosteriorStd`, `gpPosteriorMeanPaper_const_obs_counterexample`.
  - Lines 291–294 (Eq. (5)): `lcbAcquisition`, `lcbAcquisition_zero_beta`,
    `lcbAcquisition_mono_mean`, `lcbAcquisition_anti_std`.
  - Lines 300–303 (Eq. (6)): `eiAcquisition`, `eiAcquisition_of_pos`,
    `eiAcquisition_eq_neg_setIntegral`, `eiAcquisition_nonpos`, `eiAcquisition_mono_mean`,
    `eiAcquisition_anti_std`.
* `CACE_revision1.tex` (`arXiv:2009.08819v2`), Section 4.2 (line 693):
  `maternThreeHalvesKernel`, `maternThreeHalvesKernel_eq`.

## Formalization notes

In `CACE_revision1.tex` (`arXiv:2009.08819v2`), the unnumbered posterior mean display below
Eq. (4) (line 271) omits the prior-mean centering `- 1 c` in `\mu_f(u) := r(u, U) K(U)^{-1} y + c`
(which appears in the log-likelihood on line 260); when `c ≠ 0` and `y = c • 1`,
`gpPosteriorMeanPaper_const_obs_counterexample` shows this disagrees with the constant conditional
mean `c` reproduced by `gpPosteriorMeanCentered`.
-/

public section

namespace Papers.arxiv_2009_08819

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder Real

/-! ### 1. Constant prior mean and squared-exponential covariance kernel -/

/-- Constant prior mean function $m(\mathbf{u}) = c$. -/
def gpConstantMean {E : Type*} (c : ℝ) (_ : E) : ℝ := c

/-- Unapplied unfolding equation for `gpConstantMean`. -/
theorem gpConstantMean_def {E : Type*} (c : ℝ) : gpConstantMean (E := E) c = fun _ ↦ c := by rfl

/-- Pointwise evaluation of `gpConstantMean`. -/
@[simp, grind =]
theorem gpConstantMean_apply {E : Type*} (c : ℝ) (u : E) : gpConstantMean c u = c := by rfl

/-- Anisotropic squared-exponential (SE) covariance kernel via `gaussianRBFKernel`. -/
noncomputable def seCovarianceKernel {ι : Type*} [Fintype ι] (σnSq : ℝ) (lam : ι → ℝ)
    (u u' : ι → ℝ) : ℝ := σnSq * gaussianRBFKernel (fun j ↦ lam j / 2) u u'

/-- Unfolding equation for `seCovarianceKernel` in terms of `gaussianRBFKernel`. -/
theorem seCovarianceKernel_def {ι : Type*} [Fintype ι] (σnSq : ℝ) (lam : ι → ℝ) (u u' : ι → ℝ) :
    seCovarianceKernel σnSq lam u u' =
      σnSq * gaussianRBFKernel (fun j ↦ lam j / 2) u u' := by rfl

/-- Explicit exponential-sum representation of `seCovarianceKernel`. -/
theorem seCovarianceKernel_eq_exp {ι : Type*} [Fintype ι] (σnSq : ℝ) (lam : ι → ℝ) (u u' : ι → ℝ) :
    seCovarianceKernel σnSq lam u u' =
      σnSq * Real.exp (-(1 / 2 : ℝ) * ∑ j : ι, lam j * (u j - u' j) ^ 2) := by
  rw [seCovarianceKernel_def, gaussianRBFKernel_def]; congr 2; rw [neg_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic-form representation of `seCovarianceKernel` with diagonal scaling `lam`. -/
theorem seCovarianceKernel_eq_exp_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σnSq : ℝ) (lam : ι → ℝ) (u u' : ι → ℝ) :
    seCovarianceKernel σnSq lam u u' =
      σnSq * Real.exp (-(1 / 2 : ℝ) * dotProduct (u - u') (Matrix.diagonal lam *ᵥ (u - u'))) := by
  rw [seCovarianceKernel_eq_exp]; congr 3
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Diagonal value of `seCovarianceKernel`: $k(\mathbf{u}, \mathbf{u}) = \sigma_n^2$. -/
@[simp, grind =]
theorem seCovarianceKernel_self {ι : Type*} [Fintype ι] (σnSq : ℝ) (lam : ι → ℝ) (u : ι → ℝ) :
    seCovarianceKernel σnSq lam u u = σnSq := by
  rw [seCovarianceKernel_def, gaussianRBFKernel_self, mul_one]

/-- At zero covariance magnitude $\sigma_n^2 = 0$, `seCovarianceKernel` vanishes. -/
@[simp, grind =]
theorem seCovarianceKernel_zero_mag {ι : Type*} [Fintype ι] (lam : ι → ℝ) (u u' : ι → ℝ) :
    seCovarianceKernel 0 lam u u' = 0 := by rw [seCovarianceKernel_def, zero_mul]

/-- At zero scaling weights $\lambda = 0$, `seCovarianceKernel` equals $\sigma_n^2$. -/
@[simp, grind =]
theorem seCovarianceKernel_zero_scale {ι : Type*} [Fintype ι] (σnSq : ℝ) (u u' : ι → ℝ) :
    seCovarianceKernel σnSq 0 u u' = σnSq := by
  have hzero : (fun j : ι ↦ (0 : ι → ℝ) j / 2) = 0 := by ext; simp
  rw [seCovarianceKernel_def, hzero, gaussianRBFKernel_zero, mul_one]

/-- Symmetry of `seCovarianceKernel`: $k(\mathbf{u}, \mathbf{u}') = k(\mathbf{u}', \mathbf{u})$. -/
theorem seCovarianceKernel_symm {ι : Type*} [Fintype ι] (σnSq : ℝ) (lam : ι → ℝ) (u u' : ι → ℝ) :
    seCovarianceKernel σnSq lam u u' = seCovarianceKernel σnSq lam u' u := by
  rw [seCovarianceKernel_def, seCovarianceKernel_def, gaussianRBFKernel_symm]

/-- Strict positivity of `seCovarianceKernel` when $\sigma_n^2 > 0$. -/
theorem seCovarianceKernel_pos {ι : Type*} [Fintype ι] {σnSq : ℝ} (hσ : 0 < σnSq)
    (lam : ι → ℝ) (u u' : ι → ℝ) : 0 < seCovarianceKernel σnSq lam u u' := by
  rw [seCovarianceKernel_def]; exact mul_pos hσ (gaussianRBFKernel_pos _ u u')

/-- Nonnegativity of `seCovarianceKernel` when $\sigma_n^2 \ge 0$. -/
theorem seCovarianceKernel_nonneg {ι : Type*} [Fintype ι] {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (lam : ι → ℝ) (u u' : ι → ℝ) : 0 ≤ seCovarianceKernel σnSq lam u u' := by
  rw [seCovarianceKernel_def]; exact mul_nonneg hσ (gaussianRBFKernel_pos _ u u').le

/-- Upper bound $k(\mathbf{u}, \mathbf{u}') \le \sigma_n^2$ when $\sigma_n^2, \lambda_j \ge 0$. -/
theorem seCovarianceKernel_le_mag {ι : Type*} [Fintype ι] {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) (u u' : ι → ℝ) :
    seCovarianceKernel σnSq lam u u' ≤ σnSq := by
  rw [seCovarianceKernel_def]
  simpa using mul_le_mul_of_nonneg_left
    (gaussianRBFKernel_le_one (fun j ↦ div_nonneg (hlam j) zero_le_two) u u') hσ

/-! ### 2. Observation Gram matrix and marginal log-likelihood -/

/-- Noisy GP Gram matrix $K_{ij}(\mathbf{U}) = k(\mathbf{u}_i, \mathbf{u}_j) + \sigma_\nu^2
\delta_{ij}$. -/
noncomputable def gpGramMatrix {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) : Matrix n n ℝ :=
  Matrix.of fun i j : n ↦ seCovarianceKernel σnSq lam (U i) (U j) + if i = j then σνSq else 0

/-- Unfolding equation for `gpGramMatrix`. -/
theorem gpGramMatrix_def {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) :
    gpGramMatrix σnSq σνSq lam U = Matrix.of fun i j : n ↦
      seCovarianceKernel σnSq lam (U i) (U j) + if i = j then σνSq else 0 := by rfl

/-- Entrywise evaluation of `gpGramMatrix`. -/
@[simp, grind =]
theorem gpGramMatrix_apply {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (i j : n) :
    gpGramMatrix σnSq σνSq lam U i j =
      seCovarianceKernel σnSq lam (U i) (U j) + if i = j then σνSq else 0 := by rfl

/-- Diagonal entries of `gpGramMatrix` equal $\sigma_n^2 + \sigma_\nu^2$. -/
theorem gpGramMatrix_diag {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (i : n) :
    gpGramMatrix σnSq σνSq lam U i i = σnSq + σνSq := by simp

/-- Decomposition of `gpGramMatrix` into scaled RBF Gram matrix plus $\sigma_\nu^2 I$. -/
theorem gpGramMatrix_eq_smul_add_smul_one {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) :
    gpGramMatrix σnSq σνSq lam U =
      σnSq • (Matrix.of fun i j : n ↦ gaussianRBFKernel (fun k ↦ lam k / 2) (U i) (U j)) +
        σνSq • (1 : Matrix n n ℝ) := by ext i j; simp [seCovarianceKernel_def, Matrix.one_apply]

/-- Symmetry of `gpGramMatrix`. -/
theorem isSymm_gpGramMatrix {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) :
    (gpGramMatrix σnSq σνSq lam U).IsSymm := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm, seCovarianceKernel_symm]

/-- Positive semidefiniteness of `gpGramMatrix` for nonnegative hyperparameters. -/
theorem posSemidef_gpGramMatrix {ι n : Type*} [Fintype ι] [DecidableEq n]
    {σnSq σνSq : ℝ} (hσn : 0 ≤ σnSq) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hσν : 0 ≤ σνSq) (U : n → (ι → ℝ)) : (gpGramMatrix σnSq σνSq lam U).PosSemidef := by
  rw [gpGramMatrix_eq_smul_add_smul_one]
  exact (((posSemidef_gaussianRBFKernel (fun k ↦ div_nonneg (hlam k) zero_le_two)).submatrix
    U).smul hσn).add (Matrix.PosDef.one.posSemidef.smul hσν)

/-- Strict positive definiteness of `gpGramMatrix` at pairwise distinct design points. -/
theorem gpGramMatrix_posDef {ι n : Type*} [Fintype ι] [Finite n] [DecidableEq n]
    {σnSq σνSq : ℝ} (hσn : 0 < σnSq) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    (hσν : 0 ≤ σνSq) {U : n → (ι → ℝ)} (hU : Function.Injective U) :
    (gpGramMatrix σnSq σνSq lam U).PosDef := by
  rw [gpGramMatrix_eq_smul_add_smul_one]
  exact ((posDef_gaussianRBFKernel_submatrix (fun k ↦ half_pos (hlam k)) hU).smul
    hσn).add_posSemidef (Matrix.PosDef.one.posSemidef.smul hσν)

/-- Strict positive definiteness of `gpGramMatrix` under positive observation noise. -/
theorem gpGramMatrix_posDef_of_noise_pos {ι n : Type*} [Fintype ι] [DecidableEq n]
    {σnSq σνSq : ℝ} (hσn : 0 ≤ σnSq) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hσν : 0 < σνSq) (U : n → (ι → ℝ)) : (gpGramMatrix σnSq σνSq lam U).PosDef := by
  rw [gpGramMatrix_eq_smul_add_smul_one, add_comm]
  exact (Matrix.PosDef.one.smul hσν).add_posSemidef
    (((posSemidef_gaussianRBFKernel (fun k ↦ div_nonneg (hlam k) zero_le_two)).submatrix U).smul
      hσn)

/-- Gaussian process log-likelihood (omitting the constant $-\frac{N}{2}\ln(2\pi)$ term). -/
noncomputable def gpLogLikelihood {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (gpGramMatrix σnSq σνSq lam U).det -
    (1 / 2 : ℝ) * dotProduct (y - fun _ ↦ c) ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ (y - fun _ ↦ c))

/-- Unfolding equation for `gpLogLikelihood`. -/
theorem gpLogLikelihood_def {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) :
    gpLogLikelihood σnSq σνSq c lam U y =
      -(1 / 2 : ℝ) * Real.log (gpGramMatrix σnSq σνSq lam U).det -
        (1 / 2 : ℝ) * dotProduct (y - fun _ ↦ c)
          ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ (y - fun _ ↦ c)) := by rfl

/-- At constant observations $y_i = c$, `gpLogLikelihood` equals $-\frac{1}{2}\ln(\det K)$. -/
theorem gpLogLikelihood_const_obs {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) :
    gpLogLikelihood σnSq σνSq c lam U (fun _ ↦ c) =
      -(1 / 2 : ℝ) * Real.log (gpGramMatrix σnSq σνSq lam U).det := by simp [gpLogLikelihood_def]

/-- Exact relation between `gpLogLikelihood` and `ProbabilityTheory.mvnNegLogLik`. -/
theorem gpLogLikelihood_eq_neg_mvnNegLogLik_add {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) :
    gpLogLikelihood σnSq σνSq c lam U y =
      -mvnNegLogLik (WithLp.toLp 2 fun _ ↦ c) (gpGramMatrix σnSq σνSq lam U) (WithLp.toLp 2 y) +
        ((Fintype.card n : ℝ) / 2) * Real.log (2 * Real.pi) := by
  rw [gpLogLikelihood_def, mvnNegLogLik_def]
  have hquad : ⟪WithLp.toLp 2 y - WithLp.toLp 2 fun _ : n ↦ c,
      (gpGramMatrix σnSq σνSq lam U)⁻¹.toEuclideanLin
        (WithLp.toLp 2 y - WithLp.toLp 2 fun _ : n ↦ c)⟫_ℝ =
      dotProduct (y - fun _ ↦ c) ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ (y - fun _ ↦ c)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [hquad]; ring

/-- When `gpGramMatrix` is positive semidefinite, `gpLogLikelihood` is maximized at $y_i = c$. -/
theorem gpLogLikelihood_le_const_obs {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {σnSq σνSq : ℝ} (c : ℝ) {lam : ι → ℝ} {U : n → (ι → ℝ)}
    (hK : (gpGramMatrix σnSq σνSq lam U).PosSemidef) (y : n → ℝ) :
    gpLogLikelihood σnSq σνSq c lam U y ≤ gpLogLikelihood σnSq σνSq c lam U (fun _ ↦ c) := by
  rw [gpLogLikelihood_const_obs, gpLogLikelihood_def]
  have hnn : 0 ≤ dotProduct (y - fun _ ↦ c)
      ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ (y - fun _ ↦ c)) := by
    simpa only [star_trivial] using hK.inv.dotProduct_mulVec_nonneg (y - fun _ ↦ c)
  linarith

/-! ### 3. GP posterior mean, variance, and standard deviation -/

/-- Cross-covariance vector $\mathbf{r}(\mathbf{u}, \mathbf{U})_i = k(\mathbf{u}, \mathbf{u}_i)$. -/
noncomputable def gpCrossCov {ι n : Type*} [Fintype ι] (σnSq : ℝ) (lam : ι → ℝ)
    (U : n → (ι → ℝ)) (u : ι → ℝ) : n → ℝ := fun i ↦ seCovarianceKernel σnSq lam u (U i)

/-- Unapplied unfolding equation for `gpCrossCov`. -/
theorem gpCrossCov_def {ι n : Type*} [Fintype ι] (σnSq : ℝ) (lam : ι → ℝ)
    (U : n → (ι → ℝ)) (u : ι → ℝ) :
    gpCrossCov σnSq lam U u = fun i ↦ seCovarianceKernel σnSq lam u (U i) := by rfl

/-- Entrywise evaluation of `gpCrossCov`. -/
@[simp, grind =]
theorem gpCrossCov_apply {ι n : Type*} [Fintype ι] (σnSq : ℝ) (lam : ι → ℝ)
    (U : n → (ι → ℝ)) (u : ι → ℝ) (i : n) :
    gpCrossCov σnSq lam U u i = seCovarianceKernel σnSq lam u (U i) := by rfl

/-- Verbatim display posterior mean $\mathbf{r}(\mathbf{u}, \mathbf{U})\,\mathbf{K}(\mathbf{U})^{-1}
\mathbf{y} + c$. -/
noncomputable def gpPosteriorMeanPaper {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) (u : ι → ℝ) : ℝ :=
  dotProduct (fun i ↦ seCovarianceKernel σnSq lam u (U i))
    ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ y) + c

/-- Unfolding equation for `gpPosteriorMeanPaper`. -/
theorem gpPosteriorMeanPaper_def {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) (u : ι → ℝ) :
    gpPosteriorMeanPaper σnSq σνSq c lam U y u = dotProduct
      (fun i ↦ seCovarianceKernel σnSq lam u (U i)) ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ y) +
      c := by rfl

/-- At $\mathbf{y} = 0$, `gpPosteriorMeanPaper` equals $c$. -/
@[simp, grind =]
theorem gpPosteriorMeanPaper_zero_obs {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) :
    gpPosteriorMeanPaper σnSq σνSq c lam U 0 u = c := by simp [gpPosteriorMeanPaper_def]

/-- Centered constant-mean GP posterior mean $c + \mathbf{r}(\mathbf{u}, \mathbf{U})
\mathbf{K}(\mathbf{U})^{-1}(\mathbf{y} - c\mathbf{1})$. -/
noncomputable def gpPosteriorMeanCentered {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) (u : ι → ℝ) : ℝ :=
  c + dotProduct (fun i ↦ seCovarianceKernel σnSq lam u (U i))
    ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ (y - fun _ ↦ c))

/-- Unfolding equation for `gpPosteriorMeanCentered`. -/
theorem gpPosteriorMeanCentered_def {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) (u : ι → ℝ) :
    gpPosteriorMeanCentered σnSq σνSq c lam U y u = c + dotProduct
      (fun i ↦ seCovarianceKernel σnSq lam u (U i))
      ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ (y - fun _ ↦ c)) := by rfl

/-- For constant observations $y_i = c$, `gpPosteriorMeanCentered` equals $c$. -/
theorem gpPosteriorMeanCentered_const_obs {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) :
    gpPosteriorMeanCentered σnSq σνSq c lam U (fun _ ↦ c) u = c := by
  simp [gpPosteriorMeanCentered_def]

/-- At zero prior offset $c = 0$, `gpPosteriorMeanPaper` and `gpPosteriorMeanCentered` coincide. -/
theorem gpPosteriorMeanPaper_zero_offset {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) (u : ι → ℝ) :
    gpPosteriorMeanPaper σnSq σνSq 0 lam U y u = gpPosteriorMeanCentered σnSq σνSq 0 lam U y u := by
  have hy : (y - fun _ : n ↦ (0 : ℝ)) = y := by ext; simp
  simp [gpPosteriorMeanPaper_def, gpPosteriorMeanCentered_def, hy]

/-- Exact identification of `gpPosteriorMeanCentered` with `ProbabilityTheory.simpleKrigingMean`. -/
theorem gpPosteriorMeanCentered_eq_simpleKrigingMean {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) (u : ι → ℝ) :
    gpPosteriorMeanCentered σnSq σνSq c lam U y u =
      simpleKrigingMean (gpGramMatrix σnSq σνSq lam U)
        (fun i ↦ seCovarianceKernel σnSq lam u (U i)) y c := by
  have hsymm := (isSymm_gpGramMatrix σnSq σνSq lam U).inv.eq
  have hsub : (y - fun _ : n ↦ c) = y - c • fun _ : n ↦ (1 : ℝ) := by ext; simp
  rw [gpPosteriorMeanCentered_def, simpleKrigingMean_def, hsub]; congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

/-- Specialization at $\sigma_n^2 = 1$: `gpPosteriorMeanCentered` equals `simpleKrigingMean` with
`gaussianRBFKernel` cross-covariances. -/
theorem gpPosteriorMeanCentered_unit_eq_simpleKrigingMean {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) (u : ι → ℝ) :
    gpPosteriorMeanCentered 1 σνSq c lam U y u = simpleKrigingMean (gpGramMatrix 1 σνSq lam U)
      (fun i ↦ gaussianRBFKernel (fun j ↦ lam j / 2) u (U i)) y c := by
  rw [gpPosteriorMeanCentered_eq_simpleKrigingMean]; congr 2; ext; simp [seCovarianceKernel_def]

/-- Noiseless ($\sigma_\nu^2 = 0$) training-site interpolation $\mu_f(\mathbf{u}_i) = y_i$. -/
theorem gpPosteriorMeanCentered_training_site {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {σnSq : ℝ} (hσn : 0 < σnSq) (c : ℝ) {lam : ι → ℝ}
    (hlam : ∀ j, 0 < lam j) {U : n → (ι → ℝ)} (hU : Function.Injective U) (y : n → ℝ) (i : n) :
    gpPosteriorMeanCentered σnSq 0 c lam U y (U i) = y i := by
  have hpd := gpGramMatrix_posDef hσn hlam le_rfl hU
  have hcol : (fun j : n ↦ seCovarianceKernel σnSq lam (U i) (U j)) =
      fun j : n ↦ gpGramMatrix σnSq 0 lam U j i := by ext j; simp [seCovarianceKernel_symm]
  rw [gpPosteriorMeanCentered_eq_simpleKrigingMean, hcol]
  exact simpleKrigingMean_col_eq hpd.det_pos.ne' y c i

/-- Gaussian process posterior variance predictor $\sigma_f^2(\mathbf{u})$. -/
noncomputable def gpPosteriorVar {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) : ℝ :=
  σnSq - dotProduct (fun i ↦ seCovarianceKernel σnSq lam u (U i))
    ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ fun i ↦ seCovarianceKernel σnSq lam u (U i))

/-- Unfolding equation for `gpPosteriorVar`. -/
theorem gpPosteriorVar_def {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) :
    gpPosteriorVar σnSq σνSq lam U u =
      σnSq - dotProduct (fun i ↦ seCovarianceKernel σnSq lam u (U i))
        ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ fun i ↦ seCovarianceKernel σnSq lam u (U i)) := by rfl

/-- At zero covariance magnitude $\sigma_n^2 = 0$, `gpPosteriorVar` vanishes. -/
@[simp, grind =]
theorem gpPosteriorVar_zero_mag {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) :
    gpPosteriorVar 0 σνSq lam U u = 0 := by simp [gpPosteriorVar_def]

/-- At $\sigma_n^2 = 1$, `gpPosteriorVar` coincides with `ProbabilityTheory.simpleKrigingVar`. -/
theorem gpPosteriorVar_unit_eq_simpleKrigingVar {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) :
    gpPosteriorVar 1 σνSq lam U u = simpleKrigingVar (gpGramMatrix 1 σνSq lam U)
      (fun i ↦ gaussianRBFKernel (fun j ↦ lam j / 2) u (U i)) 1 := by
  simp [gpPosteriorVar_def, simpleKrigingVar_def, seCovarianceKernel_def]

/-- Representation of `gpPosteriorVar` via the Schur complement `simpleKrigingPredCov`. -/
theorem gpPosteriorVar_eq_simpleKrigingPredCov {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) :
    gpPosteriorVar σnSq σνSq lam U u =
      simpleKrigingPredCov (σnSq • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (Matrix.replicateRow (Fin 1) fun i ↦ seCovarianceKernel σnSq lam u (U i))
        (gpGramMatrix σnSq σνSq lam U) 0 0 := by
  rw [gpPosteriorVar_def, simpleKrigingPredCov_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateRow_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_augmented_gpBlock {ι n : Type*} [Fintype ι] [DecidableEq n]
    {σnSq σνSq : ℝ} (hσn : 0 ≤ σnSq) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hσν : 0 ≤ σνSq) (U : n → (ι → ℝ)) (u : ι → ℝ) :
    (Matrix.fromBlocks (gpGramMatrix σnSq σνSq lam U)
      (Matrix.replicateRow (Fin 1) fun i ↦ seCovarianceKernel σnSq lam u (U i))ᵀ
      (Matrix.replicateRow (Fin 1) fun i ↦ seCovarianceKernel σnSq lam u (U i))
      (σnSq • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosSemidef := by
  let aug : n ⊕ Fin 1 → (ι → ℝ) := Sum.elim U (fun _ ↦ u)
  let B₀ : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ :=
    σnSq • Matrix.of fun p q ↦ gaussianRBFKernel (fun j ↦ lam j / 2) (aug p) (aug q)
  let D : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ : n ↦ σνSq) (fun _ : Fin 1 ↦ (0 : ℝ)))
  have hB₀ : B₀.PosSemidef :=
    ((posSemidef_gaussianRBFKernel (fun j ↦ div_nonneg (hlam j) zero_le_two)).submatrix aug).smul
      hσn
  have hD : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; rintro (_ | _) <;> [exact hσν; exact le_rfl]
  have heq : B₀ + D = Matrix.fromBlocks (gpGramMatrix σnSq σνSq lam U)
      (Matrix.replicateRow (Fin 1) fun i ↦ seCovarianceKernel σnSq lam u (U i))ᵀ
      (Matrix.replicateRow (Fin 1) fun i ↦ seCovarianceKernel σnSq lam u (U i))
      (σnSq • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext (i | i) (j | j)
    · simp [B₀, D, aug, seCovarianceKernel_def, Matrix.diagonal_apply]
    · simp only [Matrix.add_apply, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
        Matrix.replicateRow_apply, B₀, D, aug, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Sum.elim_inl, Sum.elim_inr, Matrix.diagonal_apply_ne _ Sum.inl_ne_inr, add_zero,
        seCovarianceKernel_def, gaussianRBFKernel_symm _ (U i) u]
    · simp [B₀, D, aug, seCovarianceKernel_def]
    · obtain rfl : i = j := Subsingleton.elim i j; simp [B₀, D, aug]
  exact heq ▸ hB₀.add hD

/-- Nonnegativity of `gpPosteriorVar` from positive semidefiniteness of the augmented block matrix
via `ProbabilityTheory.posSemidef_simpleKrigingPredCov`. -/
theorem gpPosteriorVar_nonneg_of_fromBlocks_posSemidef {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {σnSq σνSq : ℝ} {lam : ι → ℝ} {U : n → (ι → ℝ)} {u : ι → ℝ}
    (hK : (gpGramMatrix σnSq σνSq lam U).PosDef)
    (hblock : (Matrix.fromBlocks (gpGramMatrix σnSq σνSq lam U)
      (Matrix.replicateRow (Fin 1) fun i ↦ seCovarianceKernel σnSq lam u (U i))ᵀ
      (Matrix.replicateRow (Fin 1) fun i ↦ seCovarianceKernel σnSq lam u (U i))
      (σnSq • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosSemidef) :
    0 ≤ gpPosteriorVar σnSq σνSq lam U u := by
  have h00 := (posSemidef_simpleKrigingPredCov hK hblock).dotProduct_mulVec_nonneg
    (fun _ : Fin 1 ↦ (1 : ℝ))
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, one_mul, mul_one] at h00
  rwa [gpPosteriorVar_eq_simpleKrigingPredCov]

/-- Nonnegativity of `gpPosteriorVar` whenever `gpGramMatrix` is positive definite and
hyperparameters are nonnegative. -/
theorem gpPosteriorVar_nonneg_of_posDef {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {σnSq σνSq : ℝ} (hσn : 0 ≤ σnSq) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hσν : 0 ≤ σνSq) {U : n → (ι → ℝ)} (hK : (gpGramMatrix σnSq σνSq lam U).PosDef) (u : ι → ℝ) :
    0 ≤ gpPosteriorVar σnSq σνSq lam U u :=
  gpPosteriorVar_nonneg_of_fromBlocks_posSemidef hK (posSemidef_augmented_gpBlock hσn hlam hσν U u)

/-- Nonnegativity of the GP posterior variance $\sigma_f^2(\mathbf{u}) \ge 0$ for distinct design
points when $\sigma_n^2 > 0$, $\lambda_j > 0$, and $\sigma_\nu^2 \ge 0$. -/
theorem gpPosteriorVar_nonneg {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {σnSq σνSq : ℝ} (hσn : 0 < σnSq) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    (hσν : 0 ≤ σνSq) {U : n → (ι → ℝ)} (hU : Function.Injective U) (u : ι → ℝ) :
    0 ≤ gpPosteriorVar σnSq σνSq lam U u :=
  gpPosteriorVar_nonneg_of_posDef hσn.le (fun j ↦ (hlam j).le) hσν
    (gpGramMatrix_posDef hσn hlam hσν hU) u

/-- Conditioning never increases variance: $\sigma_f^2(\mathbf{u}) \le \sigma_n^2$. -/
theorem gpPosteriorVar_le_mag {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {σnSq σνSq : ℝ} (hσn : 0 ≤ σnSq) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hσν : 0 ≤ σνSq) (U : n → (ι → ℝ)) (u : ι → ℝ) : gpPosteriorVar σnSq σνSq lam U u ≤ σnSq := by
  rw [gpPosteriorVar_def]
  have hK := posSemidef_gpGramMatrix hσn hlam hσν U
  have hnn : 0 ≤ dotProduct (fun i ↦ seCovarianceKernel σnSq lam u (U i))
      ((gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ fun i ↦ seCovarianceKernel σnSq lam u (U i)) := by
    simpa only [star_trivial] using
      hK.inv.dotProduct_mulVec_nonneg (fun i ↦ seCovarianceKernel σnSq lam u (U i))
  linarith

/-- At a noiseless ($\sigma_\nu^2 = 0$) training input $\mathbf{u}_i$, $\sigma_f^2(\mathbf{u}_i)
= 0$. -/
theorem gpPosteriorVar_training_site_eq_zero {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {σnSq : ℝ} (hσn : 0 < σnSq) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {U : n → (ι → ℝ)} (hU : Function.Injective U) (i : n) :
    gpPosteriorVar σnSq 0 lam U (U i) = 0 := by
  have hpd := gpGramMatrix_posDef hσn hlam le_rfl hU
  let K := gpGramMatrix σnSq 0 lam U
  have hr : (fun j : n ↦ seCovarianceKernel σnSq lam (U i) (U j)) = K *ᵥ Pi.single i 1 := by
    ext j; simp [K, seCovarianceKernel_symm]
  rw [gpPosteriorVar_def]
  change σnSq - dotProduct (fun j : n ↦ seCovarianceKernel σnSq lam (U i) (U j))
    (K⁻¹ *ᵥ fun j : n ↦ seCovarianceKernel σnSq lam (U i) (U j)) = 0
  rw [hr, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hpd.det_pos.ne'.isUnit,
    Matrix.one_mulVec, dotProduct_single_one]
  simp [K]

/-- GP posterior standard deviation $\sigma_f(\mathbf{u}) = \sqrt{\sigma_f^2(\mathbf{u})}$. -/
noncomputable def gpPosteriorStd {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) : ℝ :=
  Real.sqrt (gpPosteriorVar σnSq σνSq lam U u)

/-- Unfolding equation for `gpPosteriorStd`. -/
theorem gpPosteriorStd_def {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) :
    gpPosteriorStd σnSq σνSq lam U u = Real.sqrt (gpPosteriorVar σnSq σνSq lam U u) := by rfl

/-- Nonnegativity of `gpPosteriorStd`. -/
theorem gpPosteriorStd_nonneg {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (σnSq σνSq : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (u : ι → ℝ) :
    0 ≤ gpPosteriorStd σnSq σνSq lam U u := Real.sqrt_nonneg _

/-- Squaring `gpPosteriorStd` recovers `gpPosteriorVar` for distinct design points. -/
theorem sq_gpPosteriorStd {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {σnSq σνSq : ℝ} (hσn : 0 < σnSq) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    (hσν : 0 ≤ σνSq) {U : n → (ι → ℝ)} (hU : Function.Injective U) (u : ι → ℝ) :
    (gpPosteriorStd σnSq σνSq lam U u) ^ 2 = gpPosteriorVar σnSq σνSq lam U u :=
  Real.sq_sqrt (gpPosteriorVar_nonneg hσn hlam hσν hU u)

/-! ### 4. Lower Confidence Bound (LCB) and Expected Improvement (EI) acquisition functions -/

/-- Minimization-oriented LCB acquisition function $\mu_f(\mathbf{u}) - \beta \sigma_f(\mathbf{u})$.
-/
def lcbAcquisition {E : Type*} (μf σf : E → ℝ) (β : ℝ) (u : E) : ℝ := μf u - β * σf u

/-- Unapplied unfolding equation for `lcbAcquisition`. -/
theorem lcbAcquisition_def {E : Type*} (μf σf : E → ℝ) (β : ℝ) :
    lcbAcquisition μf σf β = fun u ↦ μf u - β * σf u := by rfl

/-- Pointwise evaluation of `lcbAcquisition`. -/
@[simp, grind =]
theorem lcbAcquisition_apply {E : Type*} (μf σf : E → ℝ) (β : ℝ) (u : E) :
    lcbAcquisition μf σf β u = μf u - β * σf u := by rfl

/-- At zero exploration weight $\beta = 0$, `lcbAcquisition` reduces to $\mu_f(\mathbf{u})$. -/
theorem lcbAcquisition_zero_beta {E : Type*} (μf σf : E → ℝ) (u : E) :
    lcbAcquisition μf σf 0 u = μf u := by simp

/-- Monotonicity of `lcbAcquisition` with respect to the predicted mean $\mu_f$. -/
theorem lcbAcquisition_mono_mean {E : Type*} (σf : E → ℝ) (β : ℝ) :
    Monotone (fun μf : E → ℝ ↦ lcbAcquisition μf σf β) := by
  intro μ₁ μ₂ hμ u; simp only [lcbAcquisition_apply]; linarith [hμ u]

/-- Antitonicity of `lcbAcquisition` with respect to $\sigma_f$ for $\beta \ge 0$. -/
theorem lcbAcquisition_anti_std {E : Type*} (μf : E → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Antitone (fun σf : E → ℝ ↦ lcbAcquisition μf σf β) := by
  intro σ₁ σ₂ hσ u; simp only [lcbAcquisition_apply]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hσ u) hβ) (μf u)

/-- Minimization-oriented Expected Improvement acquisition function
$-\mathrm{EI}(f_{\mathrm{L}}, \mu_f(\mathbf{u}), \sigma_f(\mathbf{u}))$. -/
noncomputable def eiAcquisition {E : Type*} (μf σf : E → ℝ) (fL : ℝ) (u : E) : ℝ :=
  -expectedImprovement fL (μf u) (σf u)

/-- Unapplied unfolding equation for `eiAcquisition`. -/
theorem eiAcquisition_def {E : Type*} (μf σf : E → ℝ) (fL : ℝ) :
    eiAcquisition μf σf fL = fun u ↦ -expectedImprovement fL (μf u) (σf u) := by rfl

/-- Pointwise evaluation of `eiAcquisition`. -/
@[simp, grind =]
theorem eiAcquisition_apply {E : Type*} (μf σf : E → ℝ) (fL : ℝ) (u : E) :
    eiAcquisition μf σf fL u = -expectedImprovement fL (μf u) (σf u) := by rfl

/-- Closed-form standard normal CDF/PDF expression for `eiAcquisition` when
$\sigma_f(\mathbf{u}) > 0$. -/
theorem eiAcquisition_of_pos {E : Type*} (μf σf : E → ℝ) (fL : ℝ) {u : E} (hs : 0 < σf u) :
    eiAcquisition μf σf fL u =
      -(fL - μf u) * cdf (gaussianReal 0 1) ((fL - μf u) / σf u) -
        σf u * gaussianPDFReal 0 1 ((fL - μf u) / σf u) := by
  rw [eiAcquisition_apply, expectedImprovement_of_pos hs, standardizedImprovement_def]; ring

/-- Deterministic reduction of `eiAcquisition` when $\sigma_f(\mathbf{u}) \le 0$. -/
theorem eiAcquisition_of_nonpos {E : Type*} (μf σf : E → ℝ) (fL : ℝ) {u : E} (hs : σf u ≤ 0) :
    eiAcquisition μf σf fL u = -max (fL - μf u) 0 := by
  rw [eiAcquisition_apply, expectedImprovement_of_nonpos hs]

/-- Negated Gaussian density integral representation of `eiAcquisition` on
$(-\infty, f_{\mathrm{L}}]$ when $\sigma_f(\mathbf{u}) > 0$. -/
theorem eiAcquisition_eq_neg_setIntegral {E : Type*} (μf σf : E → ℝ) (fL : ℝ) {u : E}
    (hs : 0 < σf u) :
    eiAcquisition μf σf fL u =
      -∫ t in Set.Iic fL, (fL - t) * gaussianPDFReal (μf u) (Real.toNNReal (σf u ^ 2)) t := by
  rw [eiAcquisition_apply, expectedImprovement_eq_setIntegral_gaussianPDFReal fL (μf u) hs]

/-- Negated standard-normal expectation identity for `eiAcquisition` when
$\sigma_f(\mathbf{u}) \ge 0$. -/
theorem eiAcquisition_eq_neg_integral {E : Type*} (μf σf : E → ℝ) (fL : ℝ) {u : E}
    (hs : 0 ≤ σf u) :
    eiAcquisition μf σf fL u =
      -∫ z : ℝ, max (fL - (μf u + σf u * z)) 0 * gaussianPDFReal 0 1 z := by
  rw [eiAcquisition_apply, expectedImprovement_eq_integral_of_nonneg fL (μf u) hs]

/-- Nonpositivity of `eiAcquisition`. -/
theorem eiAcquisition_nonpos {E : Type*} (μf σf : E → ℝ) (fL : ℝ) (u : E) :
    eiAcquisition μf σf fL u ≤ 0 := by
  rw [eiAcquisition_apply]; exact neg_nonpos.mpr (expectedImprovement_nonneg fL (μf u) (σf u))

/-- Strict negativity of `eiAcquisition` whenever $\sigma_f(\mathbf{u}) > 0$. -/
theorem eiAcquisition_neg_of_pos {E : Type*} (μf σf : E → ℝ) (fL : ℝ) {u : E} (hs : 0 < σf u) :
    eiAcquisition μf σf fL u < 0 := by
  rw [eiAcquisition_apply]; exact neg_lt_zero.mpr (expectedImprovement_pos fL (μf u) hs)

/-- Monotonicity of `eiAcquisition` with respect to the predicted mean $\mu_f$. -/
theorem eiAcquisition_mono_mean {E : Type*} (σf : E → ℝ) (fL : ℝ) :
    Monotone (fun μf : E → ℝ ↦ eiAcquisition μf σf fL) := by
  intro μ₁ μ₂ hμ u; simp only [eiAcquisition_apply]
  exact neg_le_neg (expectedImprovement_anti_mean fL (σf u) (hμ u))

/-- Antitonicity of `eiAcquisition` with respect to the predicted standard deviation $\sigma_f$. -/
theorem eiAcquisition_anti_std {E : Type*} (μf : E → ℝ) (fL : ℝ) :
    Antitone (fun σf : E → ℝ ↦ eiAcquisition μf σf fL) := by
  intro σ₁ σ₂ hσ u; simp only [eiAcquisition_apply]; refine neg_le_neg ?_
  rcases le_or_gt (σ₂ u) 0 with hσ₂ | hσ₂
  · rw [expectedImprovement_of_nonpos ((hσ u).trans hσ₂), expectedImprovement_of_nonpos hσ₂]
  · rcases le_or_gt (σ₁ u) 0 with hσ₁ | hσ₁
    · rw [expectedImprovement_of_nonpos hσ₁, ← expectedImprovement_zero fL (μf u)]
      exact monotoneOn_expectedImprovement_stdDev fL (μf u)
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hσ₂.le) hσ₂.le
    · exact monotoneOn_expectedImprovement_stdDev fL (μf u)
        (mem_Ici.mpr hσ₁.le) (mem_Ici.mpr hσ₂.le) (hσ u)

/-! ### 5. Concrete two-observation GP regression and acquisition witness -/

/-- Concrete non-degenerate two-observation GP regression and acquisition witness on `Fin 1 → ℝ`. -/
theorem exists_nontrivial_gp_acquisition_witness :
    ∃ (U : Fin 2 → (Fin 1 → ℝ)) (y : Fin 2 → ℝ) (lam : Fin 1 → ℝ) (u : Fin 1 → ℝ),
      Function.Injective U ∧ (gpGramMatrix 1 0 lam U).PosDef ∧
      gpPosteriorMeanCentered 1 0 0 lam U y (U 0) = y 0 ∧
      gpPosteriorMeanCentered 1 0 0 lam U y (U 1) = y 1 ∧
      0 < gpPosteriorVar 1 0 lam U u ∧ gpPosteriorVar 1 0 lam U u < 1 ∧
      lcbAcquisition (gpPosteriorMeanCentered 1 0 0 lam U y) (gpPosteriorStd 1 0 lam U) 1 u <
        gpPosteriorMeanCentered 1 0 0 lam U y u ∧
      eiAcquisition (gpPosteriorMeanCentered 1 0 0 lam U y) (gpPosteriorStd 1 0 lam U) (-1) u <
        0 := by
  let U : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)]
  let y : Fin 2 → ℝ := ![(1 : ℝ), (-1 : ℝ)]
  let lam : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)
  let u : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hlam : ∀ j : Fin 1, 0 < lam j := fun _ ↦ by norm_num [lam]
  have hU : Function.Injective U := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [U]
    · have h01 := congrFun hij 0; norm_num [U] at h01
    · have h10 := congrFun hij 0; norm_num [U] at h10
  have hpd : (gpGramMatrix 1 0 lam U).PosDef := gpGramMatrix_posDef zero_lt_one hlam le_rfl hU
  have haug_inj : Function.Injective (Sum.elim U (fun _ : Fin 1 ↦ u)) := by
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (hU (by simpa using hij))
    · have hval := congrFun hij 0; fin_cases i <;> norm_num [U, u] at hval
    · have hval := congrFun hij 0; fin_cases j <;> norm_num [U, u] at hval
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have haug_pd := posDef_gaussianRBFKernel_submatrix (fun k ↦ half_pos (hlam k)) haug_inj
  have hblock_eq :
      (Matrix.of fun p q : Fin 2 ⊕ Fin 1 ↦
        gaussianRBFKernel (fun k ↦ lam k / 2)
          (Sum.elim U (fun _ : Fin 1 ↦ u) p) (Sum.elim U (fun _ : Fin 1 ↦ u) q)) =
      Matrix.fromBlocks (gpGramMatrix 1 0 lam U)
        (Matrix.replicateCol (Fin 1)
          (fun i : Fin 2 ↦ gaussianRBFKernel (fun k ↦ lam k / 2) u (U i)))
        (Matrix.replicateRow (Fin 1)
          (fun i : Fin 2 ↦ gaussianRBFKernel (fun k ↦ lam k / 2) u (U i)))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext (i | i) (j | j)
    · simp [seCovarianceKernel_def]
    · simp [gaussianRBFKernel_symm]
    · simp
    · obtain rfl : i = j := Subsingleton.elim i j; simp
  have hvar_pos : 0 < gpPosteriorVar 1 0 lam U u := by
    rw [gpPosteriorVar_unit_eq_simpleKrigingVar]
    exact simpleKrigingVar_pos_of_fromBlocks_posDef (hblock_eq ▸ haug_pd) zero_lt_one
  have hvar_lt_one : gpPosteriorVar 1 0 lam U u < 1 := by
    rw [gpPosteriorVar_def]
    let r : Fin 2 → ℝ := fun i ↦ seCovarianceKernel 1 lam u (U i)
    have hr_ne : r ≠ 0 := fun hr0 ↦ by
      have h0 : r 0 = 0 := congrFun hr0 0
      linarith [seCovarianceKernel_pos zero_lt_one lam u (U 0)]
    have hquad_pos : 0 < dotProduct r ((gpGramMatrix 1 0 lam U)⁻¹ *ᵥ r) := by
      simpa only [star_trivial] using hpd.inv.dotProduct_mulVec_pos hr_ne
    linarith
  have hstd_pos : 0 < gpPosteriorStd 1 0 lam U u := Real.sqrt_pos.mpr hvar_pos
  refine ⟨U, y, lam, u, hU, hpd,
    gpPosteriorMeanCentered_training_site zero_lt_one 0 hlam hU y 0,
    gpPosteriorMeanCentered_training_site zero_lt_one 0 hlam hU y 1,
    hvar_pos, hvar_lt_one, ?_, eiAcquisition_neg_of_pos _ _ (-1) hstd_pos⟩
  simp only [lcbAcquisition_apply, one_mul]; linarith

/-! ### 6. Smoothness of SE GP posterior mean and Matérn $\nu = 3/2$ kernel -/

/-- The squared-exponential covariance kernel `u ↦ seCovarianceKernel σnSq lam u u'` is smooth of
every order `k : WithTop ℕ∞` on `ι → ℝ`. -/
theorem contDiff_seCovarianceKernel {ι : Type*} [Fintype ι] {k : WithTop ℕ∞} (σnSq : ℝ)
    (lam : ι → ℝ) (u' : ι → ℝ) : ContDiff ℝ k (fun u ↦ seCovarianceKernel σnSq lam u u') := by
  have hfun : (fun u : ι → ℝ ↦ seCovarianceKernel σnSq lam u u') =
      fun u ↦ σnSq * Real.exp (-(1 / 2 : ℝ) * ∑ j : ι, lam j * (u j - u' j) ^ 2) :=
    funext fun u ↦ seCovarianceKernel_eq_exp σnSq lam u u'
  rw [hfun]
  have hsum : ContDiff ℝ k (fun u : ι → ℝ ↦ ∑ j : ι, lam j * (u j - u' j) ^ 2) :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contDiff).sub
        contDiff_const).pow 2)
  exact contDiff_const.mul (ContDiff.exp (contDiff_const.mul hsum))

/-- The centered GP posterior mean predictor `gpPosteriorMeanCentered` is smooth of every order
`k : WithTop ℕ∞` on `ι → ℝ`. -/
theorem contDiff_gpPosteriorMeanCentered {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {k : WithTop ℕ∞} (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) :
    ContDiff ℝ k (gpPosteriorMeanCentered σnSq σνSq c lam U y) := by
  let w : n → ℝ := (gpGramMatrix σnSq σνSq lam U)⁻¹ *ᵥ (y - fun _ ↦ c)
  have hfun : gpPosteriorMeanCentered σnSq σνSq c lam U y =
      fun u ↦ c + ∑ i : n, seCovarianceKernel σnSq lam u (U i) * w i := by
    ext u
    rw [gpPosteriorMeanCentered_def]
    simp only [dotProduct, w]
  rw [hfun]
  exact contDiff_const.add
    (ContDiff.sum fun i _ ↦ (contDiff_seCovarianceKernel σnSq lam (U i)).mul contDiff_const)

/-- Smoothness of `gpPosteriorMeanCentered` composed with `WithLp.ofLp` on `EuclideanSpace ℝ ι`.
-/
theorem contDiff_gpPosteriorMeanCentered_euclidean {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {k : WithTop ℕ∞} (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ))
    (y : n → ℝ) :
    ContDiff ℝ k (fun u : EuclideanSpace ℝ ι ↦ gpPosteriorMeanCentered σnSq σνSq c lam U y u) := by
  let proj : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    { toFun := fun u ↦ (u : ι → ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ) }
  exact (contDiff_gpPosteriorMeanCentered σnSq σνSq c lam U y).comp proj.contDiff

/-- Concrete counterexample showing the uncentered display formula `gpPosteriorMeanPaper` below
Eq. (4) (Section 2.2, line 271) fails to reproduce constant prior mean `c = 1` when `y = 1`,
whereas `gpPosteriorMeanCentered` equals `1`. -/
theorem gpPosteriorMeanPaper_const_obs_counterexample :
    ∃ (lam : Fin 1 → ℝ) (U : Fin 1 → (Fin 1 → ℝ)) (y : Fin 1 → ℝ),
      (∀ i, y i = 1) ∧
      gpPosteriorMeanCentered 1 0 1 lam U y (U 0) = 1 ∧
      gpPosteriorMeanPaper 1 0 1 lam U y (U 0) = 2 := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ rfl,
    gpPosteriorMeanCentered_const_obs 1 0 1 _ _ _, ?_⟩
  have hK : gpGramMatrix 1 0 (fun _ : Fin 1 ↦ 1) (fun _ _ ↦ 0) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [gpGramMatrix_apply]
  rw [gpPosteriorMeanPaper_def, hK, inv_one, Matrix.one_mulVec]
  simp [dotProduct]
  norm_num

/-- Isotropic Matérn $\nu = 3/2$ covariance kernel $k_{3/2}(u, u') = \sigma_n^2 (1 +
\sqrt{3}\|u - u'\| / \xi) \exp(-\sqrt{3}\|u - u'\| / \xi)$ used in the photobioreactor case study
(Section 4.2, line 693), defined via `Real.maternCov`. -/
noncomputable def maternThreeHalvesKernel {E : Type*} [NormedAddCommGroup E] (σnSq ξ : ℝ)
    (u u' : E) : ℝ :=
  Real.maternCov σnSq (3 / 2) ξ ‖u - u'‖

/-- Definitional unfolding of `maternThreeHalvesKernel`. -/
theorem maternThreeHalvesKernel_def {E : Type*} [NormedAddCommGroup E] (σnSq ξ : ℝ) (u u' : E) :
    maternThreeHalvesKernel σnSq ξ u u' = Real.maternCov σnSq (3 / 2) ξ ‖u - u'‖ := by rfl

/-- Closed-form expression for `maternThreeHalvesKernel` when $\xi > 0$. -/
theorem maternThreeHalvesKernel_eq {E : Type*} [NormedAddCommGroup E] (σnSq : ℝ) {ξ : ℝ}
    (hξ : 0 < ξ) (u u' : E) :
    maternThreeHalvesKernel σnSq ξ u u' =
      σnSq * Real.exp (-(√3 * ‖u - u'‖ / ξ)) * (1 + √3 * ‖u - u'‖ / ξ) := by
  rw [maternThreeHalvesKernel_def]
  exact Real.maternCov_three_halves σnSq hξ (norm_nonneg _)

/-- Diagonal value $k_{3/2}(u, u) = \sigma_n^2$. -/
@[simp, grind =]
theorem maternThreeHalvesKernel_self {E : Type*} [NormedAddCommGroup E] (σnSq ξ : ℝ) (u : E) :
    maternThreeHalvesKernel σnSq ξ u u = σnSq := by
  rw [maternThreeHalvesKernel_def, sub_self, norm_zero, Real.maternCov_zero]

/-- Symmetry of `maternThreeHalvesKernel`. -/
theorem maternThreeHalvesKernel_symm {E : Type*} [NormedAddCommGroup E] (σnSq ξ : ℝ) (u u' : E) :
    maternThreeHalvesKernel σnSq ξ u u' = maternThreeHalvesKernel σnSq ξ u' u := by
  simp only [maternThreeHalvesKernel_def, norm_sub_rev]

/-- Strict positivity of `maternThreeHalvesKernel` when $\sigma_n^2 > 0$. -/
theorem maternThreeHalvesKernel_pos {E : Type*} [NormedAddCommGroup E] {σnSq : ℝ} (hσ : 0 < σnSq)
    (ξ : ℝ) (u u' : E) : 0 < maternThreeHalvesKernel σnSq ξ u u' :=
  Real.maternCov_pos hσ (by norm_num) ξ ‖u - u'‖

/-- Upper bound $k_{3/2}(u, u') \le \sigma_n^2$ when $\sigma_n^2 \ge 0$. -/
theorem maternThreeHalvesKernel_le_mag {E : Type*} [NormedAddCommGroup E] {σnSq : ℝ}
    (hσ : 0 ≤ σnSq) (ξ : ℝ) (u u' : E) : maternThreeHalvesKernel σnSq ξ u u' ≤ σnSq :=
  Real.maternCov_le hσ (by norm_num) ξ ‖u - u'‖

end Papers.arxiv_2009_08819
