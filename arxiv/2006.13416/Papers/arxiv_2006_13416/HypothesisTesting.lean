module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Katewa, Rajasekhar Anguluri, Fabio
   Pasqualetti, "On a Security vs Privacy Trade-off in Interconnected Dynamical Systems",
   arXiv:2006.13416 (v1), https://arxiv.org/abs/2006.13416. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_13416.AttackDetection
public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaQuantile
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

import PaperLib.Statistics.Whitening.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

/-!
# Statistical Hypothesis Testing and Detection Power

Formalization of Section 3.3 of Katewa, Anguluri, and Pasqualetti (`arXiv:2006.13416v1`):

- **GLRT & test statistic simplification (Eq. (20), Lemma 3.2)**:
  GLRT statistic `glrtStat`, WLS difference identity `glrtStat_eq_wls_diff`, Cholesky and
  orthonormal projector simplifications (`test_stat_simpl_factor`, `test_stat_simpl_orthonormal`,
  `exists_orthonormalBasis_proj`).
- **Central and noncentral chi-squared test laws (Lemma 3.3, Eqs. (23), (24))**:
  `detDof`, `detSnrMatrix`, `detSnr`, and exact test distributions under $H_0$ and $H_1$
  (`glrtStat_law_H0`, `glrtStat_law_H1`).
- **Detection probability & monotonicity (Lemma 3.4, Eq. (26))**:
  `detThreshold`, `detProb`, antitonicity in degrees of freedom $q$ (`detProb_antitone_dof`,
  `detProb_strictAnti_dof`), and monotonicity in SNR $\lambda$ (`detProb_mono_snr`).
- **Simple-vs-simple Gaussian likelihood ratio test (Remark 3)**:
  Neyman–Pearson sufficient statistic `simpleLrtStat`, log-likelihood ratio identity
  `simpleLrtStat_eq_logLikelihoodRatio`, Gaussian laws `simpleLrtStat_law_H0` and
  `simpleLrtStat_law_H1`, false-alarm size calibration `simpleLrt_falseAlarm_eq`, exact power
  `simpleLrt_detProb_eq`, and SNR monotonicity of `simpleLrtDetProb`
  (`simple_lrt_detProb_mono_snr`, `simple_lrt_detProb_strictMono_snr`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2006_13416

open Matrix ProbabilityTheory TauCeti.Probability
open scoped NNReal

/-! ### 1. GLRT Statistic, Distribution, and Detection Power Monotonicity -/

section GlrtAndDistribution

variable {I : Type*} [Fintype I] [DecidableEq I]
  {n₁ p₁ r₁ : Type*} {n p m : I → Type*}
  [Fintype n₁] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
  [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
  [∀ j, DecidableEq (n j)] [∀ j, DecidableEq (m j)]

/-- Generalized likelihood ratio test (GLRT) statistic
$t(z) = z^T \Sigma_{v_P}^{-1} M^T F_a \tilde{M}^+ F_a^T M \Sigma_{v_P}^{-1} z$ (Eq. (20)). -/
@[expose] noncomputable def glrtStat {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) (z : k → ℝ) : ℝ :=
  let Fa := impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  let M₁ := Mᵀ * Fa
  let SigmaP := processedNoiseCov sys mech C covV T M
  let Mtilde := M₁ᵀ * SigmaP⁻¹ * M₁
  z ⬝ᵥ ((SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z)

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `glrtStat`. -/
theorem glrtStat_def {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) (z : k → ℝ) :
    glrtStat sys mech C covV T M z =
      let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
      let SigmaP := processedNoiseCov sys mech C covV T M
      z ⬝ᵥ ((SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z) :=
  rfl

/-- Equivalence between the GLRT statistic $t(z)$ and the weighted least-squares log-likelihood
ratio difference between $H_0$ ($a = 0$) and $H_1$ (Eqs. (19), (20)). -/
theorem glrtStat_eq_wls_diff {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (z : k → ℝ) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let SigmaP := processedNoiseCov sys mech C covV T M
    let Mtilde := M₁ᵀ * SigmaP⁻¹ * M₁
    let aHat := (Mtilde.pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z
    wlsObj M₁ SigmaP z 0 - wlsObj M₁ SigmaP z aHat = glrtStat sys mech C covV T M z := by
  intro M₁ SigmaP Mtilde aHat
  have hSigmaP := processedNoiseCov_posDef hCovV hM
  have hopt := wls_opt_cost M₁ hSigmaP z 0
  simp only [mulVec_zero, add_zero] at hopt
  have h0 : wlsObj M₁ SigmaP z 0 = z ⬝ᵥ (SigmaP⁻¹ *ᵥ z) := by
    simp [wlsObj_apply]
  change wlsObj M₁ SigmaP z 0 - wlsObj M₁ SigmaP z ((Mtilde.pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z) = _
  rw [h0, hopt, sub_mulVec, dotProduct_sub, glrtStat_def]
  ring

omit [∀ j, DecidableEq (n j)] in
/-- **Lemma 3.2 (`lem:test_stat_simpl`, Cholesky factorization step, `main.tex:727-737`)**:
if $\Sigma_{v_P}^{-1} = R^T R$, then
$\Sigma_{v_P}^{-1} M_1 \tilde{M}^+ M_1^T \Sigma_{v_P}^{-1} = R^T (R M_1)(R M_1)^+ R$. -/
theorem test_stat_simpl_factor {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    {R : Matrix k k ℝ}
    (hR : Rᵀ * R = (processedNoiseCov sys mech C covV T M)⁻¹) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let SigmaP := processedNoiseCov sys mech C covV T M
    let Mtilde := M₁ᵀ * SigmaP⁻¹ * M₁
    SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹ = Rᵀ * ((R * M₁) * (R * M₁).pinv) * R := by
  intro M₁ SigmaP Mtilde
  have hMtilde : Mtilde = (R * M₁)ᵀ * (R * M₁) := by
    calc Mtilde = M₁ᵀ * (Rᵀ * R) * M₁ := by simp only [Mtilde, SigmaP, hR]
      _ = (R * M₁)ᵀ * (R * M₁) := by simp only [transpose_mul, Matrix.mul_assoc]
  have hPinv : Mtilde.pinv = (R * M₁).pinv * (R * M₁).pinvᵀ := by
    rw [hMtilde, pinv_transpose_mul_self]
  have hProjSymm : ((R * M₁) * (R * M₁).pinv)ᵀ = (R * M₁) * (R * M₁).pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv (R * M₁)).eq
  calc SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹
      = (Rᵀ * R) * M₁ * ((R * M₁).pinv * (R * M₁).pinvᵀ) * M₁ᵀ * (Rᵀ * R) := by
          simp only [SigmaP, hR, hPinv]
    _ = Rᵀ * (((R * M₁) * (R * M₁).pinv) * ((R * M₁) * (R * M₁).pinv)ᵀ) * R := by
          simp only [transpose_mul, Matrix.mul_assoc]
    _ = Rᵀ * ((R * M₁) * (R * M₁).pinv * (R * M₁) * (R * M₁).pinv) * R := by
          rw [hProjSymm]
          simp only [Matrix.mul_assoc]
    _ = Rᵀ * ((R * M₁) * (R * M₁).pinv) * R := by
          rw [mul_pinv_mul_self]

omit [∀ j, DecidableEq (n j)] in
/-- **Lemma 3.2 (`lem:test_stat_simpl`, `eq:test_stat_simpl`, Eqs. (21), (22),
`main.tex:719-744`)**: if $\Sigma_{v_P}^{-1} = R^T R$ and $U U^T = (R M_1)(R M_1)^+$, then
$\Sigma_{v_P}^{-1} M_1 \tilde{M}^+ M_1^T \Sigma_{v_P}^{-1} = R^T U U^T R$ and
$t(z) = \|U^T R z\|_2^2$. -/
theorem test_stat_simpl_orthonormal {k q : Type*} [Fintype k] [DecidableEq k] [Fintype q]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    {R : Matrix k k ℝ}
    (hR : Rᵀ * R = (processedNoiseCov sys mech C covV T M)⁻¹)
    {U : Matrix k q ℝ}
    (hU : U * Uᵀ =
      ((R * (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))) *
        (R * (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))).pinv)) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let SigmaP := processedNoiseCov sys mech C covV T M
    let Mtilde := M₁ᵀ * SigmaP⁻¹ * M₁
    SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹ = Rᵀ * U * Uᵀ * R ∧
      ∀ z : k → ℝ, glrtStat sys mech C covV T M z = ((Uᵀ * R) *ᵥ z) ⬝ᵥ ((Uᵀ * R) *ᵥ z) := by
  intro M₁ SigmaP Mtilde
  have hfac : SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹ = Rᵀ * (U * Uᵀ) * R := by
    rw [test_stat_simpl_factor sys mech C covV T M hR, hU]
  refine ⟨by simpa only [Matrix.mul_assoc] using hfac, fun z ↦ ?_⟩
  rw [glrtStat_def]
  change z ⬝ᵥ ((SigmaP⁻¹ * M₁ * Mtilde.pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ z) = _
  rw [hfac]
  calc z ⬝ᵥ ((Rᵀ * (U * Uᵀ) * R) *ᵥ z)
      = z ⬝ᵥ ((Uᵀ * R)ᵀ *ᵥ ((Uᵀ * R) *ᵥ z)) := by
          simp only [transpose_mul, transpose_transpose, mulVec_mulVec, Matrix.mul_assoc]
    _ = (z ᵥ* (Uᵀ * R)ᵀ) ⬝ᵥ ((Uᵀ * R) *ᵥ z) :=
          dotProduct_mulVec z (Uᵀ * R)ᵀ ((Uᵀ * R) *ᵥ z)
    _ = ((Uᵀ * R) *ᵥ z) ⬝ᵥ ((Uᵀ * R) *ᵥ z) := by rw [vecMul_transpose]

/-- Constructive existence of an orthonormal column basis $U \in \mathbb{R}^{k \times q}$ with
$q = \mathrm{rank}(B)$, $U^T U = I_q$, and $U U^T = B B^+$ for any rectangular real matrix $B$. -/
theorem exists_orthonormalBasis_proj {k r : Type*} [Fintype k] [Fintype r]
    (B : Matrix k r ℝ) :
    ∃ U : Matrix k (Fin B.rank) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = B * B.pinv := by
  classical
  let S : Matrix k k ℝ := B * Bᵀ
  have hS : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [S, transpose_mul]
  have hS_psd : S.PosSemidef := by
    simpa only [S, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose B
  let U₀ : Matrix k k ℝ := (hS.eigenvectorUnitary : Matrix k k ℝ)
  let d : k → ℝ := hS.eigenvalues
  have hd_nonneg : ∀ i : k, 0 ≤ d i := hS_psd.eigenvalues_nonneg
  have hUtU : U₀ᵀ * U₀ = 1 := by
    simpa [U₀, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hS.eigenvectorUnitary.2).1
  have hUUt : U₀ * U₀ᵀ = 1 := by
    simpa [U₀, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hS.eigenvectorUnitary.2).2
  have hspec : S = U₀ * diagonal d * U₀ᵀ := by
    simpa [U₀, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.spectral_theorem
  have hS_col : ∀ i : k, S *ᵥ (U₀.col i) = d i • U₀.col i := by
    intro i
    have hUti : U₀ᵀ *ᵥ (U₀.col i) = Pi.single i 1 := by
      ext j
      have h := congrArg (fun M : Matrix k k ℝ ↦ M j i) hUtU
      by_cases hji : j = i
      · subst hji; simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct] using h
      · simpa [Matrix.mul_apply, transpose_apply, col_apply, mulVec, dotProduct, hji] using h
    have hdiag : diagonal d *ᵥ Pi.single i 1 = Pi.single i (d i) := by
      ext j
      simp only [mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
      split_ifs with hj
      · subst hj; rfl
      · rfl
    calc S *ᵥ (U₀.col i)
        = (U₀ * diagonal d) *ᵥ (U₀ᵀ *ᵥ (U₀.col i)) := by rw [hspec, mulVec_mulVec]
      _ = U₀ *ᵥ (diagonal d *ᵥ Pi.single i 1) := by rw [hUti, ← mulVec_mulVec]
      _ = U₀ *ᵥ Pi.single i (d i) := by rw [hdiag]
      _ = d i • U₀.col i := by
            ext row; simp [mulVec, dotProduct, col_apply, Pi.single_apply, mul_comm]
  have hB_zero : ∀ i : k, d i = 0 → Bᵀ *ᵥ (U₀.col i) = 0 := by
    intro i hdi
    have hdot : (Bᵀ *ᵥ U₀.col i) ⬝ᵥ (Bᵀ *ᵥ U₀.col i) = 0 := by
      calc (Bᵀ *ᵥ U₀.col i) ⬝ᵥ (Bᵀ *ᵥ U₀.col i)
          = ((U₀.col i) ᵥ* B) ⬝ᵥ (Bᵀ *ᵥ U₀.col i) := by rw [mulVec_transpose]
        _ = (U₀.col i) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ U₀.col i)) :=
              (dotProduct_mulVec (U₀.col i) B (Bᵀ *ᵥ U₀.col i)).symm
        _ = (U₀.col i) ⬝ᵥ (S *ᵥ U₀.col i) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hS_col i, hdi, zero_smul, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot
  let P := {i : k // 0 < d i}
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let V : Matrix k (Fin (Fintype.card P)) ℝ := U₀.submatrix id (fun s ↦ (e s).1)
  have hVtV : Vᵀ * V = 1 := by
    ext s t
    have h := congrArg (fun X : Matrix k k ℝ ↦ X (e s).1 (e t).1) hUtU
    by_cases hst : s = t
    · subst hst; simpa [V, Matrix.mul_apply, transpose_apply, submatrix_apply] using h
    · have hst' : (e s).1 ≠ (e t).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hst)
      simpa [V, Matrix.mul_apply, transpose_apply, submatrix_apply, hst, hst'] using h
  have hVVB : (V * Vᵀ) * B = B := by
    ext row colIdx
    have hrow : B row colIdx = ((U₀ * U₀ᵀ) * B) row colIdx := by rw [hUUt, Matrix.one_mul]
    have hsumV :
        ((V * Vᵀ) * B) row colIdx =
          ∑ p : P, U₀ row p.1 * (Bᵀ *ᵥ U₀.col p.1) colIdx := by
      rw [← Equiv.sum_comp e (fun p : P ↦ U₀ row p.1 * (Bᵀ *ᵥ U₀.col p.1) colIdx)]
      simp only [V, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, mulVec, dotProduct,
        col_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
    have hsumU :
        ((U₀ * U₀ᵀ) * B) row colIdx =
          ∑ i : k, U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx := by
      simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, col_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i : k ↦ ¬ 0 < d i),
          U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter, not_lt] at hi
      have hdi : d i = 0 := le_antisymm hi.2 (hd_nonneg i)
      rw [hB_zero i hdi, Pi.zero_apply, mul_zero]
    calc ((V * Vᵀ) * B) row colIdx
        = ∑ p : P, U₀ row p.1 * (Bᵀ *ᵥ U₀.col p.1) colIdx := hsumV
      _ = ∑ i ∈ Finset.univ.filter (fun i : k ↦ 0 < d i),
            U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx := by
              rw [← Finset.sum_subtype (Finset.univ.filter (fun i : k ↦ 0 < d i))
                (fun _ ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
                (fun i ↦ U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx)]
      _ = (∑ i ∈ Finset.univ.filter (fun i : k ↦ 0 < d i), U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx) +
            ∑ i ∈ Finset.univ.filter (fun i : k ↦ ¬ 0 < d i),
              U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx := by rw [hzero, add_zero]
      _ = ∑ i : k, U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx :=
            Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : k ↦ 0 < d i)
              (fun i ↦ U₀ row i * (Bᵀ *ᵥ U₀.col i) colIdx)
      _ = ((U₀ * U₀ᵀ) * B) row colIdx := hsumU.symm
      _ = B row colIdx := hrow.symm
  have hBBpinvV : (B * B.pinv) * V = V := by
    ext row s
    let i := (e s).1
    have hdi : 0 < d i := (e s).2
    have hUcol : U₀.col i = (d i)⁻¹ • (B *ᵥ (Bᵀ *ᵥ U₀.col i)) := by
      calc U₀.col i = (d i)⁻¹ • (d i • U₀.col i) := by
            rw [smul_smul, inv_mul_cancel₀ hdi.ne', one_smul]
        _ = (d i)⁻¹ • (S *ᵥ U₀.col i) := by rw [hS_col i]
        _ = (d i)⁻¹ • (B *ᵥ (Bᵀ *ᵥ U₀.col i)) := by rw [mulVec_mulVec]
    have hmul : (B * B.pinv) *ᵥ V.col s = V.col s := by
      have hVcol : V.col s = U₀.col i := rfl
      rw [hVcol, hUcol, mulVec_smul, mulVec_mulVec, mul_pinv_mul_self]
    have hrow := congrFun hmul row
    simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using hrow
  have hVVt : V * Vᵀ = B * B.pinv := by
    have h1 : (B * B.pinv) * (V * Vᵀ) = V * Vᵀ := by
      rw [← Matrix.mul_assoc, hBBpinvV]
    have h2 : ((B * B.pinv) * (V * Vᵀ))ᵀ = (V * Vᵀ)ᵀ := congrArg Matrix.transpose h1
    have hsym1 : (B * B.pinv)ᵀ = B * B.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv B).eq
    have hsym2 : (V * Vᵀ)ᵀ = V * Vᵀ := by
      simp [transpose_mul]
    rw [transpose_mul, hsym1, hsym2, ← Matrix.mul_assoc, hVVB] at h2
    exact h2.symm
  have hcard : Fintype.card P = B.rank := by
    have hInV : IsInnerInverse V Vᵀ := by
      rw [isInnerInverse_iff, Matrix.mul_assoc, hVtV, Matrix.mul_one]
    have hInVt : IsInnerInverse Vᵀ V := by
      rw [isInnerInverse_iff, hVtV, Matrix.one_mul]
    have hInB : IsInnerInverse B B.pinv := isInnerInverse_iff.mpr (mul_pinv_mul_self B)
    calc Fintype.card P
        = Fintype.card (Fin (Fintype.card P)) := (Fintype.card_fin (Fintype.card P)).symm
      _ = (1 : Matrix (Fin (Fintype.card P)) (Fin (Fintype.card P)) ℝ).rank :=
            (Matrix.rank_one (R := ℝ) (n := Fin (Fintype.card P))).symm
      _ = (Vᵀ * V).rank := by rw [hVtV]
      _ = Vᵀ.rank := hInVt.rank_mul_left
      _ = V.rank := Matrix.rank_transpose V
      _ = (V * Vᵀ).rank := hInV.rank_mul_left.symm
      _ = (B * B.pinv).rank := by rw [hVVt]
      _ = B.rank := hInB.rank_mul_left
  let U : Matrix k (Fin B.rank) ℝ := V.submatrix id (finCongr hcard.symm)
  refine ⟨U, ?_, ?_⟩
  · ext r₁ r₂
    have h := congrArg (fun X : Matrix (Fin (Fintype.card P)) (Fin (Fintype.card P)) ℝ ↦
      X (finCongr hcard.symm r₁) (finCongr hcard.symm r₂)) hVtV
    by_cases hr : r₁ = r₂
    · subst hr; simpa [U, Matrix.mul_apply, transpose_apply, submatrix_apply] using h
    · have hr' : finCongr hcard.symm r₁ ≠ finCongr hcard.symm r₂ :=
        (finCongr hcard.symm).injective.ne hr
      simpa [U, Matrix.mul_apply, transpose_apply, submatrix_apply, hr, hr'] using h
  · rw [← hVVt]
    ext r₁ r₂
    simp only [U, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    exact Equiv.sum_comp (finCongr hcard.symm) (fun s ↦ V r₁ s * V r₂ s)

/-- Number of independent attack observations $q = \mathrm{rank}(M^T F_a)$ (Lemma 3.3).
-/
@[expose] noncomputable def detDof {nRest : Type*} [Fintype nRest] {k : Type*}
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) : ℕ :=
  (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)).rank

/-- Definitional equation for `detDof`. -/
theorem detDof_def {nRest : Type*} [Fintype nRest] {k : Type*}
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    detDof sys T M = (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)).rank :=
  rfl

/-- Attack signal-to-noise ratio (SNR) weight matrix
$\Lambda = F_a^T M \Sigma_{v_P}^{-1} M^T F_a$ (Lemma 3.3). -/
@[expose] noncomputable def detSnrMatrix {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) : Matrix (Fin T × n₁) (Fin T × n₁) ℝ :=
  let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  M₁ᵀ * (processedNoiseCov sys mech C covV T M)⁻¹ * M₁

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `detSnrMatrix`. -/
theorem detSnrMatrix_def {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ) :
    detSnrMatrix sys mech C covV T M =
      (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))ᵀ *
        (processedNoiseCov sys mech C covV T M)⁻¹ *
        (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)) :=
  rfl

/-- Attack signal-to-noise ratio $\lambda = a^T \Lambda a$ (Lemma 3.3). -/
@[expose] noncomputable def detSnr {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (a : Fin T × n₁ → ℝ) : ℝ :=
  a ⬝ᵥ (detSnrMatrix sys mech C covV T M *ᵥ a)

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `detSnr`. -/
theorem detSnr_def {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (a : Fin T × n₁ → ℝ) :
    detSnr sys mech C covV T M a = a ⬝ᵥ (detSnrMatrix sys mech C covV T M *ᵥ a) :=
  rfl

/-- Nonnegativity $\lambda = a^T \Lambda a \ge 0$ of the attack SNR (Lemma 3.3). -/
theorem detSnr_nonneg {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (a : Fin T × n₁ → ℝ) :
    0 ≤ detSnr sys mech C covV T M a := by
  have hSigmaP := processedNoiseCov_posDef hCovV hM
  have hpsd : (detSnrMatrix sys mech C covV T M).PosSemidef := by
    rw [detSnrMatrix_def]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hSigmaP.inv.posSemidef.conjTranspose_mul_mul_same
        (Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))
  exact hpsd.re_dotProduct_nonneg a

private lemma posDefInvSqrt_whiten_props {k : Type*} [Fintype k] [DecidableEq k]
    {Sigma : Matrix k k ℝ} (hSigma : Sigma.PosDef) :
    let R := posDefInvSqrt Sigma
    Rᵀ * R = Sigma⁻¹ ∧ R * Sigma * Rᵀ = 1 ∧ IsUnit R := by
  intro R
  have hRsymm : Rᵀ = R := hSigma.isSymm_posDefInvSqrt.eq
  have hRR : R * R = Sigma⁻¹ := hSigma.posDefInvSqrt_mul_self
  have hSigmaDet : IsUnit Sigma.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  have hRSR : R * Sigma * R = 1 := by
    calc R * Sigma * R = R * (covSqrt Sigma * covSqrt Sigma) * R := by
          rw [hSigma.posSemidef.covSqrt_mul_self]
      _ = (R * covSqrt Sigma) * (covSqrt Sigma * R) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hSigma.posDefInvSqrt_mul_covSqrt, hSigma.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
  have hRunit : IsUnit R := hSigma.posDef_posDefInvSqrt.isUnit
  refine ⟨by rw [hRsymm, hRR], by rw [hRsymm, hRSR], hRunit⟩

/-- **Lemma 3.3 (`lem:ts_distribution`, `eq:dist_H1`, Eq. (24), general mean,
`main.tex:748-778`)**: when $z \sim \mathcal{N}(M^T F_a a, \Sigma_{v_P})$, the GLRT statistic
$t(z)$ follows a noncentral chi-squared distribution $\chi_q^2(\lambda)$ with
$q = \mathrm{rank}(M^T F_a)$ degrees of freedom and noncentrality parameter
$\lambda = a^T \Lambda a$. -/
theorem glrtStat_law_H1 {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (a : Fin T × n₁ → ℝ) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    (multivariateGaussian (WithLp.toLp 2 (M₁ *ᵥ a)) (processedNoiseCov sys mech C covV T M)).map
        (fun z ↦ glrtStat sys mech C covV T M (WithLp.ofLp z)) =
      noncentralChiSquaredMeasure (detDof sys T M)
        (Real.toNNReal (detSnr sys mech C covV T M a)) := by
  intro M₁
  let SigmaP := processedNoiseCov sys mech C covV T M
  have hSigmaP : SigmaP.PosDef := processedNoiseCov_posDef hCovV hM
  let R := posDefInvSqrt SigmaP
  obtain ⟨hRR, hRSR, hRunit⟩ := posDefInvSqrt_whiten_props hSigmaP
  obtain ⟨U, hUtU, hUUt⟩ := exists_orthonormalBasis_proj (R * M₁)
  have hrank : (R * M₁).rank = detDof sys T M := by
    have hle1 : (R * M₁).rank ≤ M₁.rank := Matrix.rank_mul_le_right R M₁
    have hle2 : M₁.rank ≤ (R * M₁).rank := by
      have hM₁eq : M₁ = (↑hRunit.unit⁻¹ : Matrix k k ℝ) * (R * M₁) := by
        rw [← Matrix.mul_assoc, hRunit.val_inv_mul, Matrix.one_mul]
      calc M₁.rank = ((↑hRunit.unit⁻¹ : Matrix k k ℝ) * (R * M₁)).rank := by rw [← hM₁eq]
        _ ≤ (R * M₁).rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle1 hle2
  let L : Matrix (Fin (R * M₁).rank) k ℝ := Uᵀ * R
  have hL_cov : L * SigmaP * Lᵀ = 1 := by
    calc L * SigmaP * Lᵀ
        = Uᵀ * (R * SigmaP * Rᵀ) * U := by
            simp only [L, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hRSR, Matrix.mul_one]
      _ = 1 := hUtU
  have hglrt_norm : ∀ z : EuclideanSpace ℝ k,
      glrtStat sys mech C covV T M (WithLp.ofLp z) = ‖L.toEuclideanLin z‖ ^ 2 := by
    intro z
    have hsimpl := (test_stat_simpl_orthonormal sys mech C covV T M hRR hUUt).2 (WithLp.ofLp z)
    rw [hsimpl, ← real_inner_self_eq_norm_sq]
    simp only [L, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, toLpLin_apply]
    rfl
  let m₀ : EuclideanSpace ℝ k := WithLp.toLp 2 (M₁ *ᵥ a)
  have hmap1 :
      (multivariateGaussian m₀ SigmaP).map (fun z ↦ L.toEuclideanLin z) =
        multivariateGaussian (L.toEuclideanLin m₀) 1 := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian m₀ hSigmaP.posSemidef L 0
    simpa only [add_zero, hL_cov] using h
  have hmap2 :
      (multivariateGaussian m₀ SigmaP).map
          (fun z ↦ glrtStat sys mech C covV T M (WithLp.ofLp z)) =
        ((multivariateGaussian m₀ SigmaP).map (fun z ↦ L.toEuclideanLin z)).map
          (fun y : EuclideanSpace ℝ (Fin (R * M₁).rank) ↦ ‖y‖ ^ 2) := by
    rw [MeasureTheory.Measure.map_map (by fun_prop)
      (LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).measurable]
    congr 1
    ext z
    exact hglrt_norm z
  rw [hmap2, hmap1, TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral]
  have hcard_eq : (Fintype.card (Fin (R * M₁).rank) : ℝ) = (detDof sys T M : ℝ) := by
    simp [hrank]
  have hnn_eq : ‖L.toEuclideanLin m₀‖₊ ^ 2 = Real.toNNReal (detSnr sys mech C covV T M a) := by
    apply NNReal.eq
    rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq,
      Real.coe_toNNReal _ (detSnr_nonneg hCovV hM a)]
    have hUUt_proj :
        Rᵀ * U * Uᵀ * R = SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹ :=
      (test_stat_simpl_orthonormal sys mech C covV T M hRR hUUt).1.symm
    have hnorm_val :
        inner ℝ (L.toEuclideanLin m₀) (L.toEuclideanLin m₀) =
          (M₁ *ᵥ a) ⬝ᵥ ((Rᵀ * U * Uᵀ * R) *ᵥ (M₁ *ᵥ a)) := by
      simp only [L, m₀, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toEuclideanLin, toLpLin_apply]
      calc ((Uᵀ * R) *ᵥ (M₁ *ᵥ a)) ⬝ᵥ ((Uᵀ * R) *ᵥ (M₁ *ᵥ a))
          = ((M₁ *ᵥ a) ᵥ* (Uᵀ * R)ᵀ) ⬝ᵥ ((Uᵀ * R) *ᵥ (M₁ *ᵥ a)) := by rw [vecMul_transpose]
        _ = (M₁ *ᵥ a) ⬝ᵥ ((Uᵀ * R)ᵀ *ᵥ ((Uᵀ * R) *ᵥ (M₁ *ᵥ a))) :=
              (dotProduct_mulVec (M₁ *ᵥ a) (Uᵀ * R)ᵀ ((Uᵀ * R) *ᵥ (M₁ *ᵥ a))).symm
        _ = (M₁ *ᵥ a) ⬝ᵥ ((Rᵀ * U * Uᵀ * R) *ᵥ (M₁ *ᵥ a)) := by
              simp only [transpose_mul, transpose_transpose, mulVec_mulVec, Matrix.mul_assoc]
    rw [hnorm_val, hUUt_proj]
    have habsorb :
        M₁ᵀ * SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹ * M₁ =
          M₁ᵀ * SigmaP⁻¹ * M₁ := by
      have h := mul_pinv_mul_self (M₁ᵀ * SigmaP⁻¹ * M₁)
      simpa only [Matrix.mul_assoc] using h
    calc (M₁ *ᵥ a) ⬝ᵥ ((SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ (M₁ *ᵥ a))
        = (a ᵥ* M₁ᵀ) ⬝ᵥ
            ((SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ (M₁ *ᵥ a)) := by
              rw [vecMul_transpose]
      _ = a ⬝ᵥ
            (M₁ᵀ *ᵥ ((SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹) *ᵥ (M₁ *ᵥ a))) :=
              (dotProduct_mulVec a M₁ᵀ _).symm
      _ = a ⬝ᵥ
            ((M₁ᵀ * SigmaP⁻¹ * M₁ * (M₁ᵀ * SigmaP⁻¹ * M₁).pinv * M₁ᵀ * SigmaP⁻¹ * M₁) *ᵥ a) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = a ⬝ᵥ ((M₁ᵀ * SigmaP⁻¹ * M₁) *ᵥ a) := by rw [habsorb]
      _ = detSnr sys mech C covV T M a := rfl
  rw [hcard_eq, hnn_eq]

/-- **Lemma 3.3 (`lem:ts_distribution`, `eq:dist_H0`, Eq. (23), null hypothesis
$H_0: a = 0$)**: when $z \sim \mathcal{N}(0, \Sigma_{v_P})$, the GLRT statistic $t(z)$ follows a
central chi-squared distribution $\chi_q^2$ with $q = \mathrm{rank}(M^T F_a)$ degrees of freedom.
-/
theorem glrtStat_law_H0 {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M) :
    (multivariateGaussian 0 (processedNoiseCov sys mech C covV T M)).map
        (fun z ↦ glrtStat sys mech C covV T M (WithLp.ofLp z)) =
      chiSquaredMeasure (detDof sys T M) := by
  have h1 := glrtStat_law_H1 hCovV hM (0 : Fin T × n₁ → ℝ)
  dsimp only at h1
  have hm0 : WithLp.toLp 2 ((Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)) *ᵥ
      (0 : Fin T × n₁ → ℝ)) = 0 := by
    ext i
    simp
  have hsnr0 : detSnr sys mech C covV T M 0 = 0 := by
    simp [detSnr_def]
  rw [hm0, hsnr0, Real.toNNReal_zero, noncentralChiSquaredMeasure_zero_noncentrality] at h1
  exact h1

/-- Simple-vs-simple Neyman–Pearson likelihood ratio test sufficient statistic
$t_{\mathrm{LRT}}(z) = (M_1 a_1)^T \Sigma_{v_P}^{-1} z$ for a known attack vector $a_1$
(**Remark 3**, `rem:comp_vs_sim_test`, `main.tex:874-882`). -/
@[expose] noncomputable def simpleLrtStat {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (a₁ : Fin T × n₁ → ℝ) (z : k → ℝ) : ℝ :=
  let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  let SigmaP := processedNoiseCov sys mech C covV T M
  (M₁ *ᵥ a₁) ⬝ᵥ (SigmaP⁻¹ *ᵥ z)

omit [∀ j, DecidableEq (n j)] in
/-- Definitional equation for `simpleLrtStat`. -/
theorem simpleLrtStat_def {k : Type*} [Fintype k] [DecidableEq k]
    (sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁)
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ)
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ)
    (M : Matrix (Fin T × p₁) k ℝ)
    (a₁ : Fin T × n₁ → ℝ) (z : k → ℝ) :
    simpleLrtStat sys mech C covV T M a₁ z =
      ((Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)) *ᵥ a₁) ⬝ᵥ
        ((processedNoiseCov sys mech C covV T M)⁻¹ *ᵥ z) :=
  rfl

/-- Exact log-likelihood ratio identity for the simple-vs-simple Gaussian test
$H_0 : a = 0$ vs. $H_1 : a = a_1$ (**Remark 3**, `rem:comp_vs_sim_test`,
`main.tex:874-882`):
$\frac{1}{2}(z^T \Sigma_{v_P}^{-1} z - (z - M_1 a_1)^T \Sigma_{v_P}^{-1} (z - M_1 a_1)) =
(M_1 a_1)^T \Sigma_{v_P}^{-1} z - \frac{1}{2} \lambda$. -/
theorem simpleLrtStat_eq_logLikelihoodRatio {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (a₁ : Fin T × n₁ → ℝ) (z : k → ℝ) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let SigmaP := processedNoiseCov sys mech C covV T M
    (1 / 2 : ℝ) * (wlsObj (1 : Matrix k k ℝ) SigmaP z 0 -
        wlsObj (1 : Matrix k k ℝ) SigmaP z (M₁ *ᵥ a₁)) =
      simpleLrtStat sys mech C covV T M a₁ z -
        (1 / 2 : ℝ) * detSnr sys mech C covV T M a₁ := by
  intro M₁ SigmaP
  have hSigmaP : SigmaP.PosDef := processedNoiseCov_posDef hCovV hM
  have hSymm : SigmaP⁻¹ᵀ = SigmaP⁻¹ := hSigmaP.inv.isHermitian.eq
  have hcross : z ⬝ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁)) = (M₁ *ᵥ a₁) ⬝ᵥ (SigmaP⁻¹ *ᵥ z) := by
    calc z ⬝ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁))
        = (z ᵥ* SigmaP⁻¹) ⬝ᵥ (M₁ *ᵥ a₁) := dotProduct_mulVec z SigmaP⁻¹ (M₁ *ᵥ a₁)
      _ = (SigmaP⁻¹ᵀ *ᵥ z) ⬝ᵥ (M₁ *ᵥ a₁) := by rw [mulVec_transpose]
      _ = (M₁ *ᵥ a₁) ⬝ᵥ (SigmaP⁻¹ *ᵥ z) := by rw [hSymm, dotProduct_comm]
  have hsnr : detSnr sys mech C covV T M a₁ = (M₁ *ᵥ a₁) ⬝ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁)) := by
    calc detSnr sys mech C covV T M a₁
        = a₁ ⬝ᵥ ((M₁ᵀ * SigmaP⁻¹ * M₁) *ᵥ a₁) := rfl
      _ = a₁ ⬝ᵥ (M₁ᵀ *ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁))) := by
            simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = (a₁ ᵥ* M₁ᵀ) ⬝ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁)) := dotProduct_mulVec a₁ M₁ᵀ _
      _ = (M₁ *ᵥ a₁) ⬝ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁)) := by rw [vecMul_transpose]
  simp only [wlsObj_def, Matrix.one_mulVec, sub_zero, mulVec_sub, dotProduct_sub, sub_dotProduct,
    hcross, hsnr, simpleLrtStat_def]
  ring

private lemma simpleLrtStat_eq_inner {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (a₁ : Fin T × n₁ → ℝ) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    let SigmaP := processedNoiseCov sys mech C covV T M
    let q : EuclideanSpace ℝ k := WithLp.toLp 2 (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁))
    (∀ z : EuclideanSpace ℝ k,
        simpleLrtStat sys mech C covV T M a₁ (WithLp.ofLp z) = inner ℝ q z) ∧
      inner ℝ q (SigmaP.toEuclideanLin q) = detSnr sys mech C covV T M a₁ ∧
      inner ℝ q (WithLp.toLp 2 (M₁ *ᵥ a₁)) = detSnr sys mech C covV T M a₁ := by
  intro M₁ SigmaP q
  have hSigmaP : SigmaP.PosDef := processedNoiseCov_posDef hCovV hM
  have hSymm : SigmaP⁻¹ᵀ = SigmaP⁻¹ := hSigmaP.inv.isHermitian.eq
  have hSigmaP_inv : SigmaP * SigmaP⁻¹ = 1 :=
    SigmaP.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hSigmaP.det_pos.ne')
  have hsnr : detSnr sys mech C covV T M a₁ = (M₁ *ᵥ a₁) ⬝ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁)) := by
    calc detSnr sys mech C covV T M a₁
        = a₁ ⬝ᵥ ((M₁ᵀ * SigmaP⁻¹ * M₁) *ᵥ a₁) := rfl
      _ = a₁ ⬝ᵥ (M₁ᵀ *ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁))) := by
            simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = (a₁ ᵥ* M₁ᵀ) ⬝ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁)) := dotProduct_mulVec a₁ M₁ᵀ _
      _ = (M₁ *ᵥ a₁) ⬝ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁)) := by rw [vecMul_transpose]
  refine ⟨fun z ↦ ?_, ?_, ?_⟩
  · simp only [q, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, simpleLrtStat_def]
    calc (M₁ *ᵥ a₁) ⬝ᵥ (SigmaP⁻¹ *ᵥ (WithLp.ofLp z))
        = ((M₁ *ᵥ a₁) ᵥ* SigmaP⁻¹) ⬝ᵥ (WithLp.ofLp z) :=
            dotProduct_mulVec (M₁ *ᵥ a₁) SigmaP⁻¹ (WithLp.ofLp z)
      _ = (SigmaP⁻¹ᵀ *ᵥ (M₁ *ᵥ a₁)) ⬝ᵥ (WithLp.ofLp z) := by rw [mulVec_transpose]
      _ = (WithLp.ofLp z) ⬝ᵥ (SigmaP⁻¹ *ᵥ (M₁ *ᵥ a₁)) := by rw [hSymm, dotProduct_comm]
  · simp only [q, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      toLpLin_apply]
    rw [mulVec_mulVec, hSigmaP_inv, Matrix.one_mulVec, ← hsnr]
  · simp only [q, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hsnr]

/-- **Remark 3 (`rem:comp_vs_sim_test`, null distribution, `main.tex:874-882`)**:
under $H_0 : a = 0$ (when $z \sim \mathcal{N}(0, \Sigma_{v_P})$), the simple-vs-simple LRT
statistic $t_{\mathrm{LRT}}(z)$ follows the 1D normal law $\mathcal{N}(0, \lambda)$. -/
theorem simpleLrtStat_law_H0 {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (a₁ : Fin T × n₁ → ℝ) :
    (multivariateGaussian 0 (processedNoiseCov sys mech C covV T M)).map
        (fun z ↦ simpleLrtStat sys mech C covV T M a₁ (WithLp.ofLp z)) =
      gaussianReal 0 (Real.toNNReal (detSnr sys mech C covV T M a₁)) := by
  have hSigmaP := processedNoiseCov_posDef hCovV hM
  obtain ⟨hinner, hvar, _⟩ := simpleLrtStat_eq_inner hCovV hM a₁
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ k)
    (WithLp.toLp 2 ((processedNoiseCov sys mech C covV T M)⁻¹ *ᵥ
      ((Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)) *ᵥ a₁)))
    hSigmaP.posSemidef
  simp only [inner_zero_right, hvar] at hmap
  simpa only [funext hinner] using hmap

/-- **Remark 3 (`rem:comp_vs_sim_test`, alternative distribution, `main.tex:874-882`)**:
under $H_1 : a = a_1$ (when $z \sim \mathcal{N}(M_1 a_1, \Sigma_{v_P})$), the simple-vs-simple
LRT statistic $t_{\mathrm{LRT}}(z)$ follows the 1D normal law $\mathcal{N}(\lambda, \lambda)$. -/
theorem simpleLrtStat_law_H1 {k : Type*} [Fintype k] [DecidableEq k]
    {sys : SubsystemDynamics n₁ ((j : I) × n j) p₁ r₁}
    {mech : ∀ j : I, PrivacyMechanism (p j) (m j)}
    {C : ∀ j : I, Matrix (p j) (n j) ℝ}
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) {T : ℕ}
    {M : Matrix (Fin T × p₁) k ℝ}
    (hM : IsEliminationMatrix sys mech C covV T M)
    (a₁ : Fin T × n₁ → ℝ) :
    let M₁ := Mᵀ * impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
    (multivariateGaussian (WithLp.toLp 2 (M₁ *ᵥ a₁))
        (processedNoiseCov sys mech C covV T M)).map
        (fun z ↦ simpleLrtStat sys mech C covV T M a₁ (WithLp.ofLp z)) =
      gaussianReal (detSnr sys mech C covV T M a₁)
        (Real.toNNReal (detSnr sys mech C covV T M a₁)) := by
  intro M₁
  have hSigmaP := processedNoiseCov_posDef hCovV hM
  obtain ⟨hinner, hvar, hmean⟩ := simpleLrtStat_eq_inner hCovV hM a₁
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian
    (WithLp.toLp 2 (M₁ *ᵥ a₁))
    (WithLp.toLp 2 ((processedNoiseCov sys mech C covV T M)⁻¹ *ᵥ (M₁ *ᵥ a₁)))
    hSigmaP.posSemidef
  rw [hmean, hvar] at hmap
  simpa only [funext hinner] using hmap

end GlrtAndDistribution

/-- Neyman–Pearson false-alarm threshold $\tau(q, P_F) = \mathcal{Q}_q^{-1}(P_F)$ (Eq. (26)). -/
@[expose] noncomputable def detThreshold (q pf : ℝ) : ℝ :=
  (chiSquaredMeasure q).quantile (1 - pf)

/-- Definitional equation for `detThreshold`. -/
theorem detThreshold_def (q pf : ℝ) :
    detThreshold q pf = (chiSquaredMeasure q).quantile (1 - pf) :=
  rfl

/-- Detection probability $P_D(q, \lambda, P_F) = \mathcal{Q}_q(\tau(q, P_F); \lambda)$ (Eq. (26)).
-/
@[expose] noncomputable def detProb (q lam pf : ℝ) : ℝ :=
  1 - cdf (noncentralChiSquaredMeasure q (Real.toNNReal lam)) (detThreshold q pf)

/-- Definitional equation for `detProb`. -/
theorem detProb_def (q lam pf : ℝ) :
    detProb q lam pf =
      1 - cdf (noncentralChiSquaredMeasure q (Real.toNNReal lam)) (detThreshold q pf) :=
  rfl

/-- **Lemma 3.4 (`lem:Pd_dependence`, antitonicity in degrees of freedom $q$,
`main.tex:820-842`)**: for any fixed false-alarm probability $P_F \in (0, 1)$ and SNR
$\lambda \ge 0$, $P_D(q, \lambda, P_F)$ is decreasing in $q$. -/
theorem detProb_antitone_dof {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (lam : ℝ) {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    detProb q₂ lam pf ≤ detProb q₁ lam pf :=
  tail_noncentralChiSquared_quantile_antitone hq₁ hq (Real.toNNReal lam) hpf0 hpf1

/-- **Lemma 3.4 (`lem:Pd_dependence`, strict antitonicity in $q$ for $\lambda > 0$)**:
for $0 < q_1 < q_2$, $\lambda > 0$, and $P_F \in (0, 1)$,
$P_D(q_2, \lambda, P_F) < P_D(q_1, \lambda, P_F)$. -/
theorem detProb_strictAnti_dof {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ < q₂)
    {lam : ℝ} (hlam : 0 < lam) {pf : ℝ} (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    detProb q₂ lam pf < detProb q₁ lam pf :=
  tail_noncentralChiSquared_quantile_strictAnti hq₁ hq (Real.toNNReal_pos.mpr hlam) hpf0 hpf1

/-- **Lemma 3.4 (`lem:Pd_dependence`, monotonicity in SNR $\lambda$, `main.tex:820-832`)**:
for any fixed $q \ge 0$ and false-alarm probability $P_F$, $P_D(q, \lambda, P_F)$ is increasing in
$\lambda$. -/
theorem detProb_mono_snr {q : ℝ} (hq : 0 ≤ q) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (pf : ℝ) :
    detProb q lam₁ pf ≤ detProb q lam₂ pf :=
  tail_noncentralChiSquared_quantile_mono_param pf hq (Real.toNNReal_le_toNNReal hlam)

/-- Neyman–Pearson detection probability $1 - \Phi(\Phi^{-1}(1 - P_F) - \sqrt{\lambda})$ for
the simple-vs-simple Gaussian likelihood ratio test $H_0 : a = 0$ vs. $H_1 : a = a_1$
(**Remark 3**, `rem:comp_vs_sim_test`, `main.tex:874-882`). -/
@[expose] noncomputable def simpleLrtDetProb (lam pf : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - pf) - Real.sqrt lam)

/-- Definitional equation for `simpleLrtDetProb`. -/
theorem simpleLrtDetProb_def (lam pf : ℝ) :
    simpleLrtDetProb lam pf =
      1 - cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - pf) - Real.sqrt lam) :=
  rfl

private lemma cdf_gaussianReal_zero_one_quantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u) = u := by
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨hu0, hu1⟩,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ h2, Real.erf_erfInv ⟨by linarith, by linarith⟩]
  ring

/-- **Remark 3 (`rem:comp_vs_sim_test`, false-alarm size calibration,
`main.tex:874-882`)**: for $\lambda > 0$ and $P_F \in (0, 1)$, thresholding the simple-vs-simple
Gaussian LRT statistic $t_{\mathrm{LRT}}(z) \sim \mathcal{N}(0, \lambda)$ at
$\gamma = \sqrt{\lambda}\,\Phi^{-1}(1 - P_F)$ achieves exact false-alarm probability $P_F$. -/
theorem simpleLrt_falseAlarm_eq {lam : ℝ} (hlam : 0 < lam) {pf : ℝ}
    (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    (gaussianReal 0 (Real.toNNReal lam)).real
        (Set.Ioi (Real.sqrt lam * (gaussianReal 0 1).quantile (1 - pf))) = pf := by
  have hv : Real.toNNReal lam ≠ 0 := (Real.toNNReal_pos.mpr hlam).ne'
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv]
  have hsq : √((Real.toNNReal lam : ℝ≥0) : ℝ) = Real.sqrt lam := by
    rw [Real.coe_toNNReal lam hlam.le]
  have hsqrt_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [hsq, zero_sub, neg_mul_eq_mul_neg, mul_div_cancel_left₀ _ hsqrt_ne,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    cdf_gaussianReal_zero_one_quantile (by linarith) (by linarith)]
  ring

/-- **Remark 3 (`rem:comp_vs_sim_test`, exact Neyman–Pearson power formula,
`main.tex:874-882`)**: for $\lambda > 0$, the detection probability
$\mathbb{P}_{H_1}(t_{\mathrm{LRT}}(z) > \sqrt{\lambda}\,\Phi^{-1}(1 - P_F))$ equals
`simpleLrtDetProb lam pf` $= 1 - \Phi(\Phi^{-1}(1 - P_F) - \sqrt{\lambda})$. -/
theorem simpleLrt_detProb_eq {lam : ℝ} (hlam : 0 < lam) (pf : ℝ) :
    (gaussianReal lam (Real.toNNReal lam)).real
        (Set.Ioi (Real.sqrt lam * (gaussianReal 0 1).quantile (1 - pf))) =
      simpleLrtDetProb lam pf := by
  have hv : Real.toNNReal lam ≠ 0 := (Real.toNNReal_pos.mpr hlam).ne'
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf lam hv]
  have hsq : √((Real.toNNReal lam : ℝ≥0) : ℝ) = Real.sqrt lam := by
    rw [Real.coe_toNNReal lam hlam.le]
  have hsqrt_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have harg : (lam - Real.sqrt lam * (gaussianReal 0 1).quantile (1 - pf)) / Real.sqrt lam =
      -((gaussianReal 0 1).quantile (1 - pf) - Real.sqrt lam) := by
    have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
    field_simp [hsqrt_ne]
    linarith
  rw [hsq, harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, simpleLrtDetProb_def]

/-- **Remark 3 (`rem:comp_vs_sim_test`, `main.tex:874-882`)**: for the simple-vs-simple
binary hypothesis test $H_0 : a = 0$ vs. $H_1 : a = a_1$, the Neyman–Pearson Gaussian LRT
detection probability `simpleLrtDetProb lam pf` $= 1 - \Phi(\Phi^{-1}(1 - P_F) - \sqrt{\lambda})$
depends only on $P_F$ and $\lambda$ and increases monotonically with the SNR $\lambda$. -/
theorem simple_lrt_detProb_mono_snr {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (pf : ℝ) :
    simpleLrtDetProb lam₁ pf ≤ simpleLrtDetProb lam₂ pf := by
  simp only [simpleLrtDetProb_def]
  have hsqrt : Real.sqrt lam₁ ≤ Real.sqrt lam₂ := Real.sqrt_le_sqrt hlam
  have hcdf :
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - pf) - Real.sqrt lam₂) ≤
        cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - pf) - Real.sqrt lam₁) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (by linarith)
  linarith

/-- **Remark 3 (`rem:comp_vs_sim_test`, strict monotonicity in SNR,
`main.tex:874-882`)**: for $0 \le \lambda_1 < \lambda_2$, `simpleLrtDetProb lam pf` strictly
increases with $\lambda$. -/
theorem simple_lrt_detProb_strictMono_snr {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂)
    (pf : ℝ) :
    simpleLrtDetProb lam₁ pf < simpleLrtDetProb lam₂ pf := by
  simp only [simpleLrtDetProb_def]
  have hsqrt : Real.sqrt lam₁ < Real.sqrt lam₂ := Real.sqrt_lt_sqrt hlam₁ hlam
  have hcdf :
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - pf) - Real.sqrt lam₂) <
        cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - pf) - Real.sqrt lam₁) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
  linarith

end Papers.arxiv_2006_13416

end
