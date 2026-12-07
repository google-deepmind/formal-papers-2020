module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geovani Rizk, Igor Colin, Albert Thomas,
   Moez Draief, "Refined bounds for randomized experimental design", arXiv:2012.15726v1,
   https://arxiv.org/abs/2012.15726. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LiebConcavity
public import PaperLib.Probability.Concentration.MatrixChernoff
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.Analysis.Matrix.AscendingWeyl
import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Matrix Order, Functional Calculus, and Master Tail Bounds (`arxiv:2012.15726`)

Formalizes Appendix A.1 and the Master Tail Bound (Theorem `thm:master-bound`) from
Rizk–Colin–Thomas–Draief (`arXiv:2012.15726`), built on `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Conjugation and transfer rules**: `conjugation_rule` (`Q * M * Qᵀ ≤ Q * N * Qᵀ`),
   `transfer_rule` (`cfc f M ≤ cfc g M`), and `posPart` (`(X)_+ = cfc (max · 0) X`).
2. **Trace and eigenvalue monotonicity**: Weyl Loewner monotonicity of `eigenvalues₀`,
   `trace_cfc_mono_of_le` (`(cfc ψ M).trace ≤ (cfc ψ N).trace` for monotone `ψ`), and
   `trace_exp_le_of_le` (`(exp M).trace ≤ (exp N).trace`).
3. **Monotonicity of matrix logarithm and resolvents**: `(M + γ • 1)⁻¹` antitonicity and
   `log_mono_of_posDef_le` (`cfc Real.log M ≤ cfc Real.log N`).
4. **Master Tail Bounds**: upper tail for `lambdaMax` (`master_bound_lambdaMax`, and unbounded
   `master_bound_lambdaMax_of_pos_of_integrable`), PSD operator norm
   (`master_bound_norm_of_posSemidef`), lower tail for `lambdaMin` (`master_bound_lambdaMin`), and
   the 1×1 counterexample `not_master_bound_norm_symm` showing that replacing `lambdaMax` by `‖·‖`
   fails for general non-PSD symmetric matrices.

## Source correspondence

* `concentration.tex`:
  - `lma:conjugation-rule`: `conjugation_rule`.
  - `lma:transfer-rule`: `transfer_rule`.
  - `lma:trace-monotonicity`: `trace_cfc_mono_of_le`, `trace_exp_le_of_le`.
  - Log monotonicity lemma (`concentration.tex:69-104`): `resolvent_antitone_of_posDef_le`,
    `log_mono_of_posDef_le`.
  - `thm:master-bound`: `master_bound_lambdaMax`, `master_bound_lambdaMax_of_pos_of_integrable`,
    `master_bound_norm_of_posSemidef`, `master_bound_lambdaMin`, `not_master_bound_norm_symm`.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2012_15726

/-! ### 1. Positive-Semidefinite Projection, Conjugation, and Transfer Rules -/

section UsefulLemmas

variable {d p : Type*} [Fintype d] [DecidableEq d]

/-- Orthogonal projection of a symmetric matrix onto the positive semidefinite cone via
functional calculus `cfc (fun x ↦ max x 0) M`. -/
def posPart (M : Matrix d d ℝ) : Matrix d d ℝ := cfc (fun x : ℝ ↦ max x 0) M

theorem posPart_def (M : Matrix d d ℝ) : posPart M = cfc (fun x : ℝ ↦ max x 0) M := by
  unfold posPart; rfl

lemma posPart_isSymm (M : Matrix d d ℝ) : (posPart M).IsSymm := by
  rw [posPart_def]
  exact Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))

lemma posPart_posSemidef (M : Matrix d d ℝ) : (posPart M).PosSemidef := by
  by_cases hM : M.IsHermitian
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (posPart_isSymm M)) fun v ↦ ?_
    have h0 : (0 : Matrix d d ℝ) ≤ posPart M := by
      rw [← cfc_zero (R := ℝ) M, posPart_def]
      exact cfc_mono (fun x _ ↦ le_max_right x 0)
        (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _)
    simpa only [RCLike.re_to_real, sub_zero] using (Matrix.le_iff.mp h0).re_dotProduct_nonneg v
  · rw [posPart_def, cfc_apply_of_not_predicate M (fun h ↦ hM
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr h))]
    exact Matrix.PosSemidef.zero

omit [DecidableEq d] in
/-- **Conjugation Rule** (`lma:conjugation-rule`): if `M ≤ N` in the Loewner order on `Matrix d d ℝ`
and `Q : Matrix p d ℝ`, then `Q * M * Qᵀ ≤ Q * N * Qᵀ`. -/
theorem conjugation_rule [_hFp : Finite p] {M N : Matrix d d ℝ} (hMN : M ≤ N) (Q : Matrix p d ℝ) :
    Q * M * Qᵀ ≤ Q * N * Qᵀ := by
  rw [Matrix.le_iff] at hMN ⊢
  have heq : Q * N * Qᵀ - Q * M * Qᵀ = Q * (N - M) * Qᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact hMN.mul_mul_conjTranspose_same Q

/-- **Transfer Rule** (`lma:transfer-rule`): for Hermitian `M : Matrix d d ℝ` and `f, g : ℝ → ℝ`
satisfying `f x ≤ g x` on `spectrum ℝ M`, one has `cfc f M ≤ cfc g M`. -/
theorem transfer_rule {M : Matrix d d ℝ} (_hM : M.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ spectrum ℝ M, f x ≤ g x) : cfc f M ≤ cfc g M := by
  have _ : ContinuousOn f (spectrum ℝ M) := M.finite_real_spectrum.continuousOn f
  have _ : ContinuousOn g (spectrum ℝ M) := M.finite_real_spectrum.continuousOn g
  exact cfc_mono hfg

/-- For real symmetric `M ≤ N`, every decreasingly ordered eigenvalue satisfies
`hM.eigenvalues₀ k ≤ hN.eigenvalues₀ k`. -/
theorem eigenvalues₀_mono_of_le {M N : Matrix d d ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hMN : M ≤ N) (k : Fin (Fintype.card d)) : hM.eigenvalues₀ k ≤ hN.eigenvalues₀ k := by
  have hD : (N - M).PosSemidef := Matrix.le_iff.mp hMN
  have hlt : 0 < Fintype.card d := Fin.pos k
  let last : Fin (Fintype.card d) := ⟨Fintype.card d - 1, Nat.sub_lt hlt Nat.one_pos⟩
  have hk_idx : (k : ℕ) + Fintype.card d ≤ (k : ℕ) + (last : ℕ) + 1 := by
    dsimp only [last]; omega
  have hle := hM.le_eigenvalues₀_add hD.isHermitian hk_idx
  have hnonneg : 0 ≤ hD.isHermitian.eigenvalues₀ last := hD.eigenvalues₀_nonneg last
  have hadd : (hM.add hD.isHermitian).eigenvalues₀ k = hN.eigenvalues₀ k := by
    congr 1; simp [add_sub_cancel]
  linarith

/-- **Monotonicity of trace under monotone functional calculus** (`lma:trace-monotonicity`): if
`M ≤ N` are Hermitian and `ψ : ℝ → ℝ` is monotone, then `(cfc ψ M).trace ≤ (cfc ψ N).trace`. -/
theorem trace_cfc_mono_of_le {M N : Matrix d d ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hMN : M ≤ N) {ψ : ℝ → ℝ} (hψ : Monotone ψ) : (cfc ψ M).trace ≤ (cfc ψ N).trace := by
  rw [hM.trace_cfc ψ, hN.trace_cfc ψ]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  rw [← e.sum_comp, ← e.sum_comp]
  refine Finset.sum_le_sum fun k _ ↦ hψ ?_
  have heqM : hM.eigenvalues (e k) = hM.eigenvalues₀ k := hM.eigenvalues_apply_equivOfCardEq k
  have heqN : hN.eigenvalues (e k) = hN.eigenvalues₀ k := hN.eigenvalues_apply_equivOfCardEq k
  simpa only [RCLike.ofReal_real_eq_id, id_eq, heqM, heqN] using
    eigenvalues₀_mono_of_le hM hN hMN k

/-- **Monotonicity of trace exponential** (`lma:trace-monotonicity`): if `M ≤ N` for symmetric
`M, N`, then `(exp M).trace ≤ (exp N).trace`. -/
theorem trace_exp_le_of_le {M N : Matrix d d ℝ} (hM : M.IsSymm) (hMN : M ≤ N) :
    (exp M).trace ≤ (exp N).trace :=
  Matrix.trace_exp_le_of_le_real hM hMN

/-- Resolvent antitonicity step from the proof of log monotonicity: for positive definite
`M ≤ N` and `γ ≥ 0`, `(N + γ • 1)⁻¹ ≤ (M + γ • 1)⁻¹`. -/
theorem resolvent_antitone_of_posDef_le {M N : Matrix d d ℝ} (hM : M.PosDef)
    (hMN : M ≤ N) {γ : ℝ} (hγ : 0 ≤ γ) :
    (N + γ • (1 : Matrix d d ℝ))⁻¹ ≤ (M + γ • (1 : Matrix d d ℝ))⁻¹ :=
  (hM.add_posSemidef (Matrix.PosDef.one.posSemidef.smul hγ)).inv_le_inv (add_le_add_left hMN _)

/-- **Monotonicity of the logarithm** (`concentration.tex:69-74`): if `M.PosDef` and `M ≤ N`,
then `cfc Real.log M ≤ cfc Real.log N`. -/
theorem log_mono_of_posDef_le {M N : Matrix d d ℝ} (hM : M.PosDef) (hMN : M ≤ N) :
    cfc Real.log M ≤ cfc Real.log N :=
  Matrix.cfc_log_le_cfc_log_of_le hM hMN

end UsefulLemmas

/-! ### 2. Master Tail Bounds (`thm:master-bound`) -/

section MasterBound

variable {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype d] [DecidableEq d] in
private lemma isSymm_finsetSum_ml {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.isSymm_zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype d] [DecidableEq d] in
private lemma posSemidef_finsetSum_ml {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.PosSemidef.zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype d] [DecidableEq d] [IsProbabilityMeasure μ] in
private lemma aemeasurable_finsetSum_ml [Finite d] {X : ι → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hX_meas a).add ih

private lemma integrable_trace_exp_smul_sum_ml {X : ι → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (η : ℝ) :
    Integrable (fun ω ↦ (exp (η • ∑ i ∈ s, X i ω)).trace) μ := by
  classical
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have hcont_exp : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := NormedSpace.exp_continuous
  have hcont_tr : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
    change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop
  have hS_meas := aemeasurable_finsetSum_ml hX_meas s
  refine Integrable.of_bound
    ((hcont_tr.comp (hcont_exp.comp (continuous_const_smul η))).measurable.comp_aemeasurable
      hS_meas).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (|η| * ((s.card : ℝ) * b))) ?_
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_symm,
    (ae_ball_iff s.countable_toSet).mpr hX_bdd] with ω hsymm hbdd
  have hS_symm : (η • ∑ i ∈ s, X i ω).IsSymm := (isSymm_finsetSum_ml hsymm).smul η
  have hS_bdd : ‖η • ∑ i ∈ s, X i ω‖ ≤ |η| * ((s.card : ℝ) * b) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg η)
    exact (norm_sum_le s fun i ↦ X i ω).trans
      ((Finset.sum_le_sum fun i hi ↦ hbdd i hi).trans (by simp))
  have hH : (η • ∑ i ∈ s, X i ω).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS_symm
  have hexp_norm : ‖exp (η • ∑ i ∈ s, X i ω)‖ ≤ Real.exp (|η| * ((s.card : ℝ) * b)) := by
    rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
    refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x), Real.exp_le_exp]
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hle : |hH.eigenvalues i| ≤ ‖η • ∑ i ∈ s, X i ω‖ := by
      rw [hH.l2_opNorm_eq_norm_eigenvalues]; exact norm_le_pi_norm hH.eigenvalues i
    exact (le_abs_self _).trans (hle.trans hS_bdd)
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left hexp_norm (Nat.cast_nonneg _))

private lemma trace_exp_smul_sum_le_log_mgf {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (η : ℝ) :
    ∫ ω, (exp (η • ∑ i ∈ s, X i ω)).trace ∂μ ≤
      (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
  let Z : ι → Ω → Matrix d d ℝ := fun i ω ↦ η • X i ω
  have hZ_ind : iIndepFun Z μ :=
    hX_ind.comp (fun _ M ↦ η • M) (fun _ ↦ measurable_const_smul η)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (hX_meas i).const_smul η
  have hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun i hi ↦ by
    filter_upwards [hX_symm i hi] with ω hω; exact hω.smul η
  have hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ |η| * b := fun i hi ↦ by
    filter_upwards [hX_bdd i hi] with ω hω
    simpa only [Z, norm_smul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hω (abs_nonneg η)
  have hmaster := Matrix.integral_trace_exp_add_sum_le hZ_ind hZ_meas hZ_symm hZ_bdd
    (H := 0) Matrix.isSymm_zero
  simpa only [Z, zero_add, ← Finset.smul_sum] using hmaster

private lemma trace_exp_smul_eq_sum_ml {A : Matrix d d ℝ} (hA : A.IsHermitian) (η : ℝ) :
    (exp (η • A)).trace = ∑ i : d, Real.exp (η * hA.eigenvalues i) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hηA : (η • A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isHermitian_iff_isSymm.mp hA).smul η)
  rw [← CFC.real_exp_eq_normedSpace_exp hηA.isSelfAdjoint,
    ← cfc_comp_smul η Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint,
    hA.trace_cfc]
  rfl

/-- **Master Upper-Tail Bound (`thm:master-bound`, upper tail)**: for mutually independent
bounded symmetric random matrices `X i` (`i ∈ s`), any `t : ℝ` and `η > 0`,
`μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
  exp (-η * t) * (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace`. -/
theorem master_bound_lambdaMax_of_pos [Nonempty d] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      Real.exp (-η * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
  have hYs : ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_symm] with ω hω
    exact isSymm_finsetSum_ml hω
  have hsub : {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ⊆
      {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} ∪
        {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} := fun ω hω ↦ by
    by_cases hsy : (∑ i ∈ s, X i ω).IsSymm
    · refine Or.inl ?_
      have hH := Matrix.isHermitian_iff_isSymm.mpr hsy
      obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
      change Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace
      rw [trace_exp_smul_eq_sum_ml hH η]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hω) hη.le)).trans
        (Finset.single_le_sum (f := fun i : d ↦ Real.exp (η * hH.eigenvalues i))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
    · exact Or.inr hsy
  have hmeas_le : μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      μ.real {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} := by
    have hnull : μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} = 0 := by
      simp [Measure.real, ae_iff.mp hYs]
    calc μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax}
        ≤ μ.real ({ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} ∪
            {ω | ¬ (∑ i ∈ s, X i ω).IsSymm}) := measureReal_mono hsub
      _ ≤ μ.real {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} +
            μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} := measureReal_union_le _ _
      _ = μ.real {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} := by
            rw [hnull, add_zero]
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ (exp (η • ∑ i ∈ s, X i ω)).trace := by
    filter_upwards [hYs] with ω hsy
    rw [trace_exp_smul_eq_sum_ml (Matrix.isHermitian_iff_isSymm.mpr hsy) η]
    exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hmarkov : Real.exp (η * t) * μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      ∫ ω, (exp (η • ∑ i ∈ s, X i ω)).trace ∂μ :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg hnn
        (integrable_trace_exp_smul_sum_ml hX_meas hX_symm hX_bdd η) (Real.exp (η * t)))
  have hmgf := trace_exp_smul_sum_le_log_mgf hX_ind hX_meas hX_symm hX_bdd η
  have hdiv := (le_div_iff₀' (Real.exp_pos (η * t))).mpr (hmarkov.trans hmgf)
  simpa only [div_eq_inv_mul, ← Real.exp_neg, neg_mul] using hdiv

/-- **Master Upper-Tail Bound (infimum form)** (`thm:master-bound`):
`μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
  ⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * t) *
    (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace`. -/
theorem master_bound_lambdaMax [Nonempty d] {X : ι → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) :
    μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      ⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace :=
  le_ciInf fun η ↦ master_bound_lambdaMax_of_pos hX_ind hX_meas hX_symm hX_bdd t η.2

/-- For a.e. symmetric `Z` on a probability space with `exp ∘ Z` integrable,
`∫ ω, exp (Z ω) ∂μ` is positive definite. -/
theorem posDef_integral_exp_of_integrable {Z : Ω → Matrix d d ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsSymm) (hZ_int : Integrable (fun ω ↦ exp (Z ω)) μ) :
    (∫ ω, exp (Z ω) ∂μ).PosDef := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hExp_symm : ∀ᵐ ω ∂μ, (exp (Z ω)).IsSymm := by
    filter_upwards [hZ_symm] with ω hω
    exact Matrix.isHermitian_iff_isSymm.mp
      (Matrix.isHermitian_iff_isSymm.mpr hω).posDef_exp.isHermitian
  have hInt_herm : (∫ ω, exp (Z ω) ∂μ).IsHermitian := by
    refine Matrix.isHermitian_iff_isSymm.mpr ?_
    let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun r A ↦ Matrix.transpose_smul r A }
    change T (∫ ω, exp (Z ω) ∂μ) = ∫ ω, exp (Z ω) ∂μ
    rw [← T.integral_comp_comm hZ_int]
    exact integral_congr_ae hExp_symm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hInt_herm fun v hv ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star v ⬝ᵥ A *ᵥ v
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hL : star v ⬝ᵥ (∫ ω, exp (Z ω) ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ exp (Z ω) *ᵥ v) ∂μ :=
    (L.integral_comp_comm hZ_int).symm
  rw [hL]
  have hpos_ae : ∀ᵐ ω ∂μ, 0 < star v ⬝ᵥ exp (Z ω) *ᵥ v := by
    filter_upwards [hZ_symm] with ω hω
    exact (Matrix.isHermitian_iff_isSymm.mpr hω).posDef_exp.re_dotProduct_pos hv
  have hnn_ae : ∀ᵐ ω ∂μ, 0 ≤ star v ⬝ᵥ exp (Z ω) *ᵥ v := hpos_ae.mono fun _ h ↦ h.le
  rw [integral_pos_iff_support_of_nonneg_ae hnn_ae (L.integrable_comp hZ_int)]
  have h1 : μ {ω | 0 < star v ⬝ᵥ exp (Z ω) *ᵥ v} = 1 := by
    rw [← measure_univ (μ := μ)]
    exact measure_congr (Filter.eventuallyEqSet_univ.mpr hpos_ae)
  have hsub : {ω | 0 < star v ⬝ᵥ exp (Z ω) *ᵥ v} ⊆
      Function.support (fun ω ↦ star v ⬝ᵥ exp (Z ω) *ᵥ v) := fun _ h ↦ ne_of_gt h
  exact lt_of_lt_of_le (by rw [h1]; exact zero_lt_one) (measure_mono hsub)

private lemma lambdaMax_add_le_ml [Nonempty d] {A B : Matrix d d ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A + B).lambdaMax ≤ A.lambdaMax + B.lambdaMax := by
  rw [(hA.add hB).lambdaMax_le_iff_le_smul_one, add_smul]
  exact add_le_add ((hA.lambdaMax_le_iff_le_smul_one _).mp le_rfl)
    ((hB.lambdaMax_le_iff_le_smul_one _).mp le_rfl)

private lemma trace_exp_bounds_of_isSymm_ml [Nonempty d] {A : Matrix d d ℝ} (hA : A.IsSymm) :
    0 ≤ (exp A).trace ∧
      (exp A).trace ≤ (Fintype.card d : ℝ) * Real.exp A.lambdaMax ∧
      Real.exp A.lambdaMax ≤ (exp A).trace := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have htr : (exp A).trace = ∑ i : d, Real.exp (hH.eigenvalues i) := by
    simpa only [one_smul, one_mul] using trace_exp_smul_eq_sum_ml hH 1
  rw [htr]
  refine ⟨Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le, ?_, ?_⟩
  · calc ∑ i : d, Real.exp (hH.eigenvalues i)
        ≤ ∑ _i : d, Real.exp A.lambdaMax :=
          Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (hH.le_lambdaMax_eigenvalues i)
      _ = (Fintype.card d : ℝ) * Real.exp A.lambdaMax := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
    rw [← hi₀]
    exact Finset.single_le_sum (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)

private lemma integrable_trace_exp_add_sum_of_indep_ml {Z : ι → Ω → Matrix d d ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι}
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_exp_int : ∀ i ∈ s, Integrable (fun ω ↦ exp (Z i ω)) μ)
    {H : Matrix d d ℝ} (hH : H.IsSymm) :
    Integrable (fun ω ↦ (exp (H + ∑ i ∈ s, Z i ω)).trace) μ := by
  classical
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  by_cases hd : Nonempty d
  · let T : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := Matrix.trace
        map_add' := Matrix.trace_add
        map_smul' := fun r A ↦ Matrix.trace_smul r A }
    let W : ι → Ω → ℝ := fun i ω ↦ (exp (Z i ω)).trace
    have hg_cont : Continuous (fun A : Matrix d d ℝ ↦ (exp A).trace) :=
      T.continuous.comp NormedSpace.exp_continuous
    have hW_ind : iIndepFun W μ :=
      hZ_ind.comp (fun _ A ↦ (exp A).trace) (fun _ ↦ hg_cont.measurable)
    have hW_meas : ∀ i, AEMeasurable (W i) μ := fun i ↦
      hg_cont.measurable.comp_aemeasurable (hZ_meas i)
    have hW_prod_int : ∀ t : Finset ι, t ⊆ s → Integrable (fun ω ↦ ∏ i ∈ t, W i ω) μ := by
      intro t ht
      induction t using Finset.induction with
      | empty => simpa only [Finset.prod_empty] using integrable_const (1 : ℝ)
      | @insert a t' ha ih =>
        have ha_mem : a ∈ s := ht (Finset.mem_insert_self a t')
        have ht'_sub : t' ⊆ s := fun i hi ↦ ht (Finset.mem_insert_of_mem hi)
        have hf_int : Integrable (∏ j ∈ t', W j) μ :=
          (ih ht'_sub).congr (Filter.Eventually.of_forall fun ω ↦ (Finset.prod_apply ω t' W).symm)
        have hf_meas : AEMeasurable (∏ j ∈ t', W j) μ := hf_int.aestronglyMeasurable.aemeasurable
        have hg_int : Integrable (W a) μ := T.integrable_comp (hZ_exp_int a ha_mem)
        have hInd : IndepFun (∏ j ∈ t', W j) (W a) μ :=
          hW_ind.indepFun_finsetProd_of_notMem₀ hW_meas ha
        have hmap := hInd.map_prod_eq_prod_map_map hf_meas (hW_meas a)
        have hid_f : Integrable id (μ.map (∏ j ∈ t', W j)) :=
          (integrable_map_measure aestronglyMeasurable_id hf_meas).mpr hf_int
        have hid_g : Integrable id (μ.map (W a)) :=
          (integrable_map_measure aestronglyMeasurable_id (hW_meas a)).mpr hg_int
        have hmul_map : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2)
            ((μ.map (∏ j ∈ t', W j)).prod (μ.map (W a))) := hid_f.mul_prod hid_g
        rw [← hmap, integrable_map_measure continuous_mul.aestronglyMeasurable
          (hf_meas.prodMk (hW_meas a))] at hmul_map
        refine hmul_map.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [Finset.prod_insert ha, Finset.prod_apply, mul_comm]
    have hdom_int : Integrable
        (fun ω ↦ (Fintype.card d : ℝ) * Real.exp ‖H‖ * ∏ i ∈ s, W i ω) μ :=
      (hW_prod_int s Finset.Subset.rfl).const_mul _
    have hS_meas := aemeasurable_finsetSum_ml hZ_meas s
    have hf_meas : AEStronglyMeasurable (fun ω ↦ (exp (H + ∑ i ∈ s, Z i ω)).trace) μ :=
      (hg_cont.comp (continuous_const.add continuous_id)).measurable.comp_aemeasurable
        hS_meas |>.aestronglyMeasurable
    refine Integrable.mono' hdom_int hf_meas ?_
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ_symm] with ω hsymm
    have hS_symm : (∑ i ∈ s, Z i ω).IsSymm := isSymm_finsetSum_ml hsymm
    have hHS_symm : (H + ∑ i ∈ s, Z i ω).IsSymm := hH.add hS_symm
    have hB := trace_exp_bounds_of_isSymm_ml hHS_symm
    rw [Real.norm_eq_abs, abs_of_nonneg hB.1]
    have hlam_sum : ∀ (t : Finset ι), (∀ i ∈ t, (Z i ω).IsSymm) →
        (∑ i ∈ t, Z i ω).lambdaMax ≤ ∑ i ∈ t, (Z i ω).lambdaMax := by
      intro t ht
      induction t using Finset.induction with
      | empty => simp
      | @insert a t' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (lambdaMax_add_le_ml (ht a (Finset.mem_insert_self a t'))
          (isSymm_finsetSum_ml fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))).trans
          (add_le_add le_rfl (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)))
    have hlam_le : (H + ∑ i ∈ s, Z i ω).lambdaMax ≤ ‖H‖ + ∑ i ∈ s, (Z i ω).lambdaMax := by
      calc (H + ∑ i ∈ s, Z i ω).lambdaMax
          ≤ H.lambdaMax + (∑ i ∈ s, Z i ω).lambdaMax := lambdaMax_add_le_ml hH hS_symm
        _ ≤ ‖H‖ + ∑ i ∈ s, (Z i ω).lambdaMax :=
            add_le_add hH.lambdaMax_le_norm (hlam_sum s hsymm)
    have hprod_le : ∀ (t : Finset ι), (∀ i ∈ t, (Z i ω).IsSymm) →
        ∏ i ∈ t, Real.exp (Z i ω).lambdaMax ≤ ∏ i ∈ t, W i ω := by
      intro t ht
      induction t using Finset.induction with
      | empty => simp
      | @insert a t' ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hBa := trace_exp_bounds_of_isSymm_ml (ht a (Finset.mem_insert_self a t'))
        exact mul_le_mul hBa.2.2 (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hBa.1
    calc (exp (H + ∑ i ∈ s, Z i ω)).trace
        ≤ (Fintype.card d : ℝ) * Real.exp (H + ∑ i ∈ s, Z i ω).lambdaMax := hB.2.1
      _ ≤ (Fintype.card d : ℝ) * Real.exp (‖H‖ + ∑ i ∈ s, (Z i ω).lambdaMax) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlam_le) (Nat.cast_nonneg _)
      _ = (Fintype.card d : ℝ) * Real.exp ‖H‖ * ∏ i ∈ s, Real.exp (Z i ω).lambdaMax := by
          rw [Real.exp_add, Real.exp_sum, mul_assoc]
      _ ≤ (Fintype.card d : ℝ) * Real.exp ‖H‖ * ∏ i ∈ s, W i ω :=
          mul_le_mul_of_nonneg_left (hprod_le s hsymm) (by positivity)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp only [Matrix.trace_eq_zero_of_isEmpty]
    exact integrable_zero _ _ _

private lemma integral_trace_exp_add_le_of_integrable_ml {H : Matrix d d ℝ} (hH : H.IsSymm)
    {Z : Ω → Matrix d d ℝ} (hZm : AEMeasurable Z μ) (hZs : ∀ᵐ ω ∂μ, (Z ω).IsSymm)
    (hZ_exp_int : Integrable (fun ω ↦ exp (Z ω)) μ) :
    ∫ ω, (exp (H + Z ω)).trace ∂μ ≤
      (exp (H + cfc Real.log (∫ ω, exp (Z ω) ∂μ))).trace := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  let Z_M : ℕ → Ω → Matrix d d ℝ := fun M ω ↦ if ‖Z ω‖ ≤ (M : ℝ) then Z ω else 0
  have hZM_meas (M : ℕ) : AEMeasurable (Z_M M) μ :=
    (Measurable.ite (measurableSet_le measurable_norm measurable_const)
      measurable_id measurable_const).comp_aemeasurable hZm
  have hZM_symm (M : ℕ) : ∀ᵐ ω ∂μ, (Z_M M ω).IsSymm := by
    filter_upwards [hZs] with ω hω
    dsimp only [Z_M]; split_ifs
    · exact hω
    · exact Matrix.isSymm_zero
  have hZM_bdd (M : ℕ) : ∀ᵐ ω ∂μ, ‖Z_M M ω‖ ≤ (M : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Z_M]; split_ifs with h
      · exact h
      · simp
  have h_le (M : ℕ) : ∫ ω, (exp (H + Z_M M ω)).trace ∂μ ≤
      (exp (H + cfc Real.log (∫ ω, exp (Z_M M ω) ∂μ))).trace :=
    Matrix.integral_trace_exp_add_le_real hH (hZM_meas M) (hZM_symm M) (hZM_bdd M)
  have htr_cont : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
    change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop
  have hexp_cont : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := NormedSpace.exp_continuous
  have hZ_lim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun M : ℕ ↦ exp (Z_M M ω)) Filter.atTop
      (𝓝 (exp (Z ω))) := Filter.Eventually.of_forall fun ω ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖Z ω‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
    have hle : ‖Z ω‖ ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr hM)
    dsimp only [Z_M]; split_ifs; rfl
  have hZ_dom : Integrable (fun ω ↦ ‖exp (Z ω)‖ + ‖(1 : Matrix d d ℝ)‖) μ :=
    hZ_exp_int.norm.add (integrable_const _)
  have hZ_tendsto : Filter.Tendsto (fun M : ℕ ↦ ∫ ω, exp (Z_M M ω) ∂μ) Filter.atTop
      (𝓝 (∫ ω, exp (Z ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun M ↦
      (hexp_cont.measurable.comp_aemeasurable (hZM_meas M)).aestronglyMeasurable)
      hZ_dom (fun M ↦ Filter.Eventually.of_forall fun ω ↦ ?_) hZ_lim
    dsimp only [Z_M]; split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [NormedSpace.exp_zero]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hHZ_lim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun M : ℕ ↦ (exp (H + Z_M M ω)).trace) Filter.atTop
      (𝓝 ((exp (H + Z ω)).trace)) := Filter.Eventually.of_forall fun ω ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖Z ω‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
    have hle : ‖Z ω‖ ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr hM)
    dsimp only [Z_M]; split_ifs; rfl
  have hHZ_dom : Integrable (fun ω ↦
      (Fintype.card d : ℝ) ^ 2 * Real.exp ‖H‖ * (‖exp (Z ω)‖ + ‖(1 : Matrix d d ℝ)‖)) μ :=
    hZ_dom.const_mul _
  have hHZ_tendsto : Filter.Tendsto (fun M : ℕ ↦ ∫ ω, (exp (H + Z_M M ω)).trace ∂μ) Filter.atTop
      (𝓝 (∫ ω, (exp (H + Z ω)).trace ∂μ)) := by
    have hfc_cont : Continuous (fun A : Matrix d d ℝ ↦ (exp (H + A)).trace) :=
      htr_cont.comp (hexp_cont.comp (continuous_const.add continuous_id))
    refine tendsto_integral_of_dominated_convergence _ (fun M ↦
      (hfc_cont.measurable.comp_aemeasurable (hZM_meas M)).aestronglyMeasurable)
      hHZ_dom (fun M ↦ ?_) hHZ_lim
    by_cases hd : Nonempty d
    · filter_upwards [hZM_symm M] with ω hω
      have hB := trace_exp_bounds_of_isSymm_ml (hH.add hω)
      rw [Real.norm_eq_abs, abs_of_nonneg hB.1]
      have hlam_le : (H + Z_M M ω).lambdaMax ≤ ‖H‖ + (Z_M M ω).lambdaMax :=
        (lambdaMax_add_le_ml hH hω).trans (add_le_add hH.lambdaMax_le_norm le_rfl)
      have htr_ZM : (exp (Z_M M ω)).trace ≤
          (Fintype.card d : ℝ) * (‖exp (Z ω)‖ + ‖(1 : Matrix d d ℝ)‖) := by
        calc (exp (Z_M M ω)).trace
            ≤ |(exp (Z_M M ω)).trace| := le_abs_self _
          _ ≤ (Fintype.card d : ℝ) * ‖exp (Z_M M ω)‖ := by
              simpa only [Real.norm_eq_abs] using
                Matrix.norm_trace_le_card_mul_l2_opNorm (exp (Z_M M ω))
          _ ≤ (Fintype.card d : ℝ) * (‖exp (Z ω)‖ + ‖(1 : Matrix d d ℝ)‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              dsimp only [Z_M]; split_ifs
              · exact le_add_of_nonneg_right (norm_nonneg _)
              · rw [NormedSpace.exp_zero]; exact le_add_of_nonneg_left (norm_nonneg _)
      calc (exp (H + Z_M M ω)).trace
          ≤ (Fintype.card d : ℝ) * Real.exp (H + Z_M M ω).lambdaMax := hB.2.1
        _ ≤ (Fintype.card d : ℝ) * Real.exp (‖H‖ + (Z_M M ω).lambdaMax) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlam_le) (Nat.cast_nonneg _)
        _ = (Fintype.card d : ℝ) * Real.exp ‖H‖ * Real.exp (Z_M M ω).lambdaMax := by
            rw [Real.exp_add, mul_assoc]
        _ ≤ (Fintype.card d : ℝ) * Real.exp ‖H‖ * (exp (Z_M M ω)).trace :=
            mul_le_mul_of_nonneg_left (trace_exp_bounds_of_isSymm_ml hω).2.2 (by positivity)
        _ ≤ (Fintype.card d : ℝ) * Real.exp ‖H‖ *
              ((Fintype.card d : ℝ) * (‖exp (Z ω)‖ + ‖(1 : Matrix d d ℝ)‖)) :=
            mul_le_mul_of_nonneg_left htr_ZM (by positivity)
        _ = (Fintype.card d : ℝ) ^ 2 * Real.exp ‖H‖ * (‖exp (Z ω)‖ + ‖(1 : Matrix d d ℝ)‖) := by
            ring
    · have : IsEmpty d := not_nonempty_iff.mp hd
      exact Filter.Eventually.of_forall fun ω ↦ by
        simp only [Matrix.trace_eq_zero_of_isEmpty, norm_zero]
        positivity
  have hM0_pd : (∫ ω, exp (Z ω) ∂μ).PosDef :=
    posDef_integral_exp_of_integrable hZs hZ_exp_int
  have hZM_pd (M : ℕ) : (∫ ω, exp (Z_M M ω) ∂μ).PosDef :=
    Matrix.posDef_integral_exp_real (hZM_meas M) (hZM_symm M) (hZM_bdd M)
  have hrhs_tendsto : Filter.Tendsto
      (fun M : ℕ ↦ (exp (H + cfc Real.log (∫ ω, exp (Z_M M ω) ∂μ))).trace)
      Filter.atTop (𝓝 ((exp (H + cfc Real.log (∫ ω, exp (Z ω) ∂μ))).trace)) := by
    have hlog_cont : Filter.Tendsto
        (fun M : ℕ ↦ cfc Real.log (∫ ω, exp (Z_M M ω) ∂μ))
        Filter.atTop (𝓝 (cfc Real.log (∫ ω, exp (Z ω) ∂μ))) := by
      have hcw :=
        (Matrix.contDiffOn_cfc_log (n := d) (𝕜 := ℝ) (k := 0)).continuousOn.continuousWithinAt
          (x := ∫ ω, exp (Z ω) ∂μ) hM0_pd
      exact hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hZ_tendsto (Filter.Eventually.of_forall hZM_pd))
    exact (htr_cont.continuousAt.comp (hexp_cont.continuousAt.comp
      (continuousAt_const.add continuousAt_id))).tendsto.comp hlog_cont
  exact le_of_tendsto_of_tendsto' hHZ_tendsto hrhs_tendsto h_le

private lemma integral_trace_exp_add_sum_le_of_integrable_ml {Z : ι → Ω → Matrix d d ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι}
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_exp_int : ∀ i ∈ s, Integrable (fun ω ↦ exp (Z i ω)) μ)
    {H : Matrix d d ℝ} (hH : H.IsSymm) :
    ∫ ω, (exp (H + ∑ i ∈ s, Z i ω)).trace ∂μ ≤
      (exp (H + ∑ i ∈ s, cfc Real.log (∫ ω, exp (Z i ω) ∂μ))).trace := by
  classical
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  induction s using Finset.induction generalizing H with
  | empty => simp
  | @insert a s' ha ih =>
    have hZa_s := hZ_symm a (Finset.mem_insert_self a s')
    have hZa_int := hZ_exp_int a (Finset.mem_insert_self a s')
    have hZs' i hi := hZ_symm i (Finset.mem_insert_of_mem hi)
    have hZint' i hi := hZ_exp_int i (Finset.mem_insert_of_mem hi)
    set Y : Ω → Matrix d d ℝ := fun ω ↦ ∑ i ∈ s', Z i ω
    have hYm := aemeasurable_finsetSum_ml hZ_meas s'
    have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm := by
      filter_upwards [(ae_ball_iff s'.countable_toSet).mpr hZs'] with ω hω
      exact isSymm_finsetSum_ml hω
    have hpm := (show IndepFun Y (Z a) μ by
      simpa only [show (∑ j ∈ s', Z j) = Y from funext fun ω ↦ Finset.sum_apply ω s' Z] using
        hZ_ind.indepFun_finsetSum_of_notMem₀ hZ_meas ha).map_prod_eq_prod_map_map hYm (hZ_meas a)
    set F : Matrix d d ℝ × Matrix d d ℝ → ℝ := fun p ↦ (exp (H + p.2 + p.1)).trace
    have htr_cont : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
      change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop
    have hFc : Continuous F := htr_cont.comp
      (NormedSpace.exp_continuous.comp ((continuous_const.add continuous_snd).add continuous_fst))
    have hFp : Integrable F ((μ.map Y).prod (μ.map (Z a))) := by
      rw [← hpm, integrable_map_measure hFc.aestronglyMeasurable (hYm.prodMk (hZ_meas a))]
      change Integrable (fun ω ↦ F (Y ω, Z a ω)) μ
      simp_rw [show ∀ ω, F (Y ω, Z a ω) = (exp (H + ∑ i ∈ insert a s', Z i ω)).trace from
        fun _ ↦ by dsimp only [F]; rw [Finset.sum_insert ha, add_assoc]]
      exact integrable_trace_exp_add_sum_of_indep_ml hZ_ind hZ_meas hZ_symm hZ_exp_int hH
    have hinner (y : Matrix d d ℝ) :
        ∫ z, F (y, z) ∂(μ.map (Z a)) = ∫ ω₂, (exp ((H + y) + Z a ω₂)).trace ∂μ := by
      have hc : Continuous fun z ↦ F (y, z) := hFc.comp (continuous_const.prodMk continuous_id)
      rw [integral_map (hZ_meas a) hc.aestronglyMeasurable]
      congr 1; ext ω₂; simp only [F, add_assoc, add_comm (Z a ω₂) y]
    set La : Matrix d d ℝ := cfc Real.log (∫ ω, exp (Z a ω) ∂μ)
    have hLa : La.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_iff_isSelfAdjoint.mpr
        (cfc_predicate _ _))
    have hlhs : Integrable (fun ω₁ ↦ ∫ ω₂, (exp ((H + Y ω₁) + Z a ω₂)).trace ∂μ) μ := by
      have hy := hFp.integral_prod_left
      rw [integrable_map_measure hy.aestronglyMeasurable hYm] at hy
      exact hy.congr (Filter.Eventually.of_forall fun ω₁ ↦ hinner (Y ω₁))
    calc ∫ ω, (exp (H + ∑ i ∈ insert a s', Z i ω)).trace ∂μ
        = ∫ ω, F (Y ω, Z a ω) ∂μ := by congr 1; ext ω; simp only [F, Y, sum_insert ha, add_assoc]
      _ = ∫ y, (∫ z, F (y, z) ∂(μ.map (Z a))) ∂(μ.map Y) := by
            rw [← integral_map (hYm.prodMk (hZ_meas a)) hFc.aestronglyMeasurable, hpm,
              integral_prod F hFp]
      _ = ∫ ω₁, (∫ ω₂, (exp ((H + Y ω₁) + Z a ω₂)).trace ∂μ) ∂μ := by
            rw [integral_map hYm hFp.integral_prod_left.aestronglyMeasurable]
            congr 1; ext ω₁; exact hinner (Y ω₁)
      _ ≤ ∫ ω₁, (exp ((H + La) + Y ω₁)).trace ∂μ := by
            refine integral_mono_ae hlhs
              (integrable_trace_exp_add_sum_of_indep_ml hZ_ind hZ_meas hZs' hZint' (hH.add hLa)) ?_
            filter_upwards [hYs] with ω₁ hY₁
            simpa only [La, add_assoc, add_comm (Y ω₁) La] using
              integral_trace_exp_add_le_of_integrable_ml (hH.add hY₁) (hZ_meas a) hZa_s hZa_int
      _ ≤ (exp ((H + La) + ∑ i ∈ s', cfc Real.log (∫ ω, exp (Z i ω) ∂μ))).trace :=
            ih hZs' hZint' (hH.add hLa)
      _ = (exp (H + ∑ i ∈ insert a s', cfc Real.log (∫ ω, exp (Z i ω) ∂μ))).trace := by
            rw [sum_insert ha, add_assoc]

/-- **Master Upper-Tail Bound without uniform norm bound (`thm:master-bound`)**: for mutually
independent symmetric random matrices `X i` (`i ∈ s`) with `exp (η • X i)` integrable,
any `t : ℝ` and `η > 0`,
`μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
  exp (-η * t) * (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace`. -/
theorem master_bound_lambdaMax_of_pos_of_integrable [Nonempty d] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm) {η : ℝ} (hη : 0 < η)
    (hX_exp_int : ∀ i ∈ s, Integrable (fun ω ↦ exp (η • X i ω)) μ) (t : ℝ) :
    μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      Real.exp (-η * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
  have hYs : ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_symm] with ω hω
    exact isSymm_finsetSum_ml hω
  have hsub : {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ⊆
      {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} ∪
        {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} := fun ω hω ↦ by
    by_cases hsy : (∑ i ∈ s, X i ω).IsSymm
    · refine Or.inl ?_
      have hH := Matrix.isHermitian_iff_isSymm.mpr hsy
      obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
      change Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace
      rw [trace_exp_smul_eq_sum_ml hH η]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hω) hη.le)).trans
        (Finset.single_le_sum (f := fun i : d ↦ Real.exp (η * hH.eigenvalues i))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
    · exact Or.inr hsy
  have hmeas_le : μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      μ.real {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} := by
    have hnull : μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} = 0 := by
      simp [Measure.real, ae_iff.mp hYs]
    calc μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax}
        ≤ μ.real ({ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} ∪
            {ω | ¬ (∑ i ∈ s, X i ω).IsSymm}) := measureReal_mono hsub
      _ ≤ μ.real {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} +
            μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} := measureReal_union_le _ _
      _ = μ.real {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} := by
            rw [hnull, add_zero]
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ (exp (η • ∑ i ∈ s, X i ω)).trace := by
    filter_upwards [hYs] with ω hsy
    rw [trace_exp_smul_eq_sum_ml (Matrix.isHermitian_iff_isSymm.mpr hsy) η]
    exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  let Z : ι → Ω → Matrix d d ℝ := fun i ω ↦ η • X i ω
  have hZ_ind : iIndepFun Z μ :=
    hX_ind.comp (fun _ M ↦ η • M) (fun _ ↦ measurable_const_smul η)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (hX_meas i).const_smul η
  have hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun i hi ↦ by
    filter_upwards [hX_symm i hi] with ω hω; exact hω.smul η
  have hint_tr : Integrable (fun ω ↦ (exp (η • ∑ i ∈ s, X i ω)).trace) μ := by
    simpa only [Z, zero_add, ← Finset.smul_sum] using
      integrable_trace_exp_add_sum_of_indep_ml hZ_ind hZ_meas hZ_symm hX_exp_int Matrix.isSymm_zero
  have hmarkov : Real.exp (η * t) * μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      ∫ ω, (exp (η • ∑ i ∈ s, X i ω)).trace ∂μ :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg hnn hint_tr (Real.exp (η * t)))
  have hmgf : ∫ ω, (exp (η • ∑ i ∈ s, X i ω)).trace ∂μ ≤
      (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
    simpa only [Z, zero_add, ← Finset.smul_sum] using
      integral_trace_exp_add_sum_le_of_integrable_ml hZ_ind hZ_meas hZ_symm hX_exp_int
        Matrix.isSymm_zero
  have hdiv := (le_div_iff₀' (Real.exp_pos (η * t))).mpr (hmarkov.trans hmgf)
  simpa only [div_eq_inv_mul, ← Real.exp_neg, neg_mul] using hdiv

/-- **Master Upper-Tail Bound for PSD sums (`‖∑ X i‖ = lambdaMax (∑ X i)`)**: when each `X i`
is a.e. positive semidefinite, `master_bound_lambdaMax` bounds `μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖}`
for every `t : ℝ`. -/
theorem master_bound_norm_of_posSemidef [Nonempty d] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_psd : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace := by
  have hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm := fun i hi ↦ by
    filter_upwards [hX_psd i hi] with ω hω
    exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  have hS_psd : ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).PosSemidef := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_psd] with ω hω
    exact posSemidef_finsetSum_ml hω
  have hnull : μ.real {ω | ¬ (∑ i ∈ s, X i ω).PosSemidef} = 0 := by
    simp [Measure.real, ae_iff.mp hS_psd]
  have hsub : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ⊆
      {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ∪ {ω | ¬ (∑ i ∈ s, X i ω).PosSemidef} := fun ω hω ↦ by
    by_cases hp : (∑ i ∈ s, X i ω).PosSemidef
    · exact Or.inl (by dsimp only [mem_ofPred_eq] at hω ⊢; rwa [hp.lambdaMax_eq_norm])
    · exact Or.inr hp
  have hle : μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  exact hle.trans (master_bound_lambdaMax hX_ind hX_meas hX_symm hX_bdd t)

/-- **Master Lower-Tail Bound (`thm:master-bound`, lower tail)**: for mutually independent
bounded symmetric random matrices `X i` (`i ∈ s`), any `t : ℝ` and `η < 0`,
`μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
  exp (-η * t) * (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace`. -/
theorem master_bound_lambdaMin_of_neg [Nonempty d] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) {η : ℝ} (hη : η < 0) :
    μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
      Real.exp (-η * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
  have hup := master_bound_lambdaMax_of_pos (X := fun i ω ↦ -X i ω)
    (hX_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hX_meas i).neg)
    (fun i hi ↦ by filter_upwards [hX_symm i hi] with ω hω; exact hω.neg)
    (fun i hi ↦ by filter_upwards [hX_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
    (-t) (neg_pos.mpr hη)
  have hset : {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} =
      {ω | -t ≤ (∑ i ∈ s, -X i ω).lambdaMax} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.sum_neg_distrib, Matrix.lambdaMax_neg_eq_neg_lambdaMin,
      neg_le_neg_iff]
  rw [← hset] at hup
  have hup_eq : Real.exp (-(-η) * -t) *
      (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp ((-η) • (-X i ω)) ∂μ))).trace =
      Real.exp (-η * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
    simp only [neg_neg, mul_neg, neg_mul, smul_neg, neg_smul]
  exact hup_eq ▸ hup

/-- **Master Lower-Tail Bound (infimum form)** (`thm:master-bound`):
`μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
  ⨅ η : Set.Iio (0 : ℝ), Real.exp (-η.1 * t) *
    (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace`. -/
theorem master_bound_lambdaMin [Nonempty d] {X : ι → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) :
    μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
      ⨅ η : Set.Iio (0 : ℝ), Real.exp (-η.1 * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace :=
  le_ciInf fun η ↦ master_bound_lambdaMin_of_neg hX_ind hX_meas hX_symm hX_bdd t η.2

/-- **Erratum counterexample for `thm:master-bound`** (`concentration.tex:121-131`): for `d = 1`,
`n = 1`, and deterministic symmetric `X₁ = -1` under Dirac probability measure `Measure.dirac ()`,
`P(‖X₁‖ ≥ 1) = 1`, whereas `⨅ η > 0, exp (-η) * Tr exp (log E exp (η X₁)) = 0`. -/
theorem not_master_bound_norm_symm :
    let μ : Measure Unit := Measure.dirac ()
    let X : Fin 1 → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ -1
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, (X i ()).IsSymm) ∧
      (⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * 1) *
        (exp (∑ i : Fin 1, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace) <
        μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} := by
  intro μ X
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hind : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h0, fun i _ ↦ Subsingleton.elim i 0⟩
      simp [hS]
    · have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        rw [Subsingleton.elim i 0] at hi; exact h0 hi
      simp [hS]
  have hsymm : ∀ i, (X i ()).IsSymm := fun _ ↦ (Matrix.isSymm_one).neg
  have hLHS : μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 := by
    have hnorm1 : ‖(-1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      rw [norm_neg, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    simp only [X, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hnorm1, le_refl,
      Set.ofPred_true, Measure.real, measure_univ, ENNReal.toReal_one]
  have hterm (η : ℝ) : Real.exp (-η * 1) *
      (exp (∑ i : Fin 1, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace =
      Real.exp (-(2 * η)) := by
    have h1 : (∫ ω, exp (η • (-1 : Matrix (Fin 1) (Fin 1) ℝ)) ∂μ) =
        exp ((-η) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [integral_dirac, smul_neg, neg_smul]
    have hH : ((-η) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul (-η))
    have htr : (exp ((-η) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace = Real.exp (-η) := by
      have h1h : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := Matrix.isHermitian_one
      have heig0 : h1h.eigenvalues 0 = 1 := by
        have htc := h1h.trace_cfc (id : ℝ → ℝ)
        simp only [cfc_id' ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), Matrix.trace_one, Fintype.card_fin,
          Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, id_eq, Finset.sum_singleton] at htc
        exact htc.symm
      rw [trace_exp_smul_eq_sum_ml h1h (-η)]
      simp [heig0]
    simp only [X, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1,
      hH.cfc_log_exp, htr, mul_one, ← Real.exp_add]
    ring_nf
  have hinf : (⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * 1) *
      (exp (∑ i : Fin 1, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let η : ℝ := max 1 (-(Real.log ε) / 2)
    have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hη_le : Real.exp (-(2 * η)) ≤ ε := by
      have harg : -(2 * η) ≤ Real.log ε := by linarith [le_max_right (1 : ℝ) (-(Real.log ε) / 2)]
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log hε)
    have hbdd : BddBelow (Set.range fun η' : Set.Ioi (0 : ℝ) ↦ Real.exp (-η'.1 * 1) *
        (exp (∑ i : Fin 1, cfc Real.log (∫ ω, exp (η'.1 • X i ω) ∂μ))).trace) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨η', rfl⟩
      dsimp only
      rw [hterm η'.1]
      exact (Real.exp_pos _).le
    exact (ciInf_le hbdd ⟨η, hη_pos⟩).trans ((hterm η).le.trans hη_le)
  exact ⟨hprob, hind, hsymm, by linarith⟩

end MasterBound

end Papers.arxiv_2012_15726
