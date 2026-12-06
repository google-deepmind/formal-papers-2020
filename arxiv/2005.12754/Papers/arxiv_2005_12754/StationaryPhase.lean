module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshio Nagano, Naoya Miyazaki, "Generalized
   Fresnel integrals as oscillatory integrals with positive real power phase functions and
   applications to asymptotic expansions", arXiv:2005.12754, https://arxiv.org/abs/2005.12754.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2005_12754.QuadraticPhase
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.Index

import PaperLib.Analysis.Microlocal.NonstationaryPhase
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Morse.NormalForm
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Stationary Phase Method and Morse Charts

This module formalizes the one-dimensional quadratic-phase example, Hessian and Morse charts,
Lax's non-stationary phase remainder bound, and the multidimensional stationary phase asymptotic
expansion from Section 2 of Nagano and Miyazaki (`arXiv:2005.12754`), proved in Lean with standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2005_12754.exmp_stationary_example`: one-dimensional `± x^2` oscillatory integral
  expansion.
* `Papers.arxiv_2005_12754.hessianMatrix`,
  `Papers.arxiv_2005_12754.exists_morse_lemma_diag`,
  `Papers.arxiv_2005_12754.exists_palais_morse_chart`: Hessian matrix and local diagonal /
  Palais Morse charts at a nondegenerate critical point.
* `Papers.arxiv_2005_12754.lem_lax_nonstationary`: non-stationary phase decay estimate on
  compactly supported Schwartz amplitudes.
* `Papers.arxiv_2005_12754.thm_stationary_phase`: multidimensional stationary phase asymptotic
  expansion at a unique nondegenerate critical point in the amplitude support.

## Source correspondence

* Section 2, Example 2.1 (1D quadratic-phase example): `exmp_stationary_example`.
* Section 2, Lemma 2.6 (Morse lemma): `hessianMatrix`, `exists_morse_lemma_diag`,
  `exists_palais_morse_chart`.
* Section 2, Lemma 2.7 (non-stationary phase remainder lemma, with compact support):
  `lem_lax_nonstationary`.
* Section 2, Theorem 2.8 (stationary phase theorem, with compact support and Palais chart):
  `thm_stationary_phase`.
-/

@[expose] public section

open scoped ContDiff FourierTransform Gradient Laplacian LineDeriv Real RealInnerProductSpace
  SchwartzMap Topology
open Filter MeasureTheory

namespace Papers.arxiv_2005_12754

/-! ### One-dimensional quadratic-phase example -/

section StationaryExample

private noncomputable def finOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change |x 0| = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- One-dimensional stationary phase expansion for `∫ exp(s * i * λ * x²) * a(x) dx`
with `s = ± 1` and amplitude `a ∈ 𝓢(ℝ, ℂ)`. -/
theorem exmp_stationary_example (a : 𝓢(ℝ, ℂ)) {s : ℝ} (hs : s = 1 ∨ s = -1) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 1 ≤ lam →
      ‖(∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * (lam : ℂ) * (x : ℂ) ^ 2) * a x) -
        (√Real.pi : ℂ) * Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 4 : ℂ)) *
          ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
            (Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ)) / 4) ^ k *
            iteratedDeriv (2 * k) a 0 * ((lam : ℂ) ^ (-(k : ℂ) - 1 / 2))‖ ≤
        C * lam ^ (-(N : ℝ) - 1 / 2) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ 2 * s)
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdet : A.det ≠ 0 := by
    simp only [A, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin, pow_one]
    rcases hs with rfl | rfl <;> norm_num
  have hA_inv : A⁻¹ = Matrix.diagonal (fun _ ↦ s / 2) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [A]; linarith
  let Φc : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ finOneEquiv.toContinuousLinearEquiv
  let D1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)
  have hD1 (c : 𝓢(ℝ, ℂ)) (t : ℝ) : D1 c t = deriv c t := by
    rw [LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      (((c.smooth ⊤).differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
    simp
  have hD1_iter (m : ℕ) (c : 𝓢(ℝ, ℂ)) (t : ℝ) : (D1^[m] c) t = iteratedDeriv m c t := by
    induction m generalizing t with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', hD1, iteratedDeriv_succ]
      exact congrArg (fun f ↦ deriv f t) (funext ih)
  have hline (c : 𝓢(ℝ, ℂ)) :
      ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (Φc c) = Φc (D1 c) := by
    ext x; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ c (finOneEquiv y))
        ((fderiv ℝ c (finOneEquiv x)).comp finOneEquiv.toContinuousLinearMap) x :=
      ((c.smooth ⊤).differentiable (by simp) _).hasFDerivAt.comp x
        finOneEquiv.toContinuousLinearMap.hasFDerivAt
    change fderiv ℝ (fun y ↦ c (finOneEquiv y)) x (EuclideanSpace.single (0 : Fin 1) 1) =
      D1 c (finOneEquiv x)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply,
      show finOneEquiv.toContinuousLinearMap (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        (1 : ℝ) from rfl, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
  let w : ℂ := Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 2 : ℂ)) / 4
  have hw_eq : w = Complex.I * (s : ℂ) / 4 := by
    dsimp only [w]; rcases hs with rfl | rfl
    · rw [show ((1 : ℝ) : ℂ) * Complex.I * (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.exp_mul_I]; simp
    · rw [show ((-1 : ℝ) : ℂ) * Complex.I * (Real.pi / 2 : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; simp
  have hstep (c : 𝓢(ℝ, ℂ)) : quadDiffOp A⁻¹ (Φc c) = w • Φc (D1^[2] c) := by
    have hsm : ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} ((-Complex.I) • Φc (D1 c)) =
        (-Complex.I) • ∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} (Φc (D1 c)) :=
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).map_smul (-Complex.I) (Φc (D1 c))
    rw [quadDiffOp_apply, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
      Fin.default_eq_zero, hA_inv, Matrix.diagonal_apply_eq, hline, hsm, hline]
    ext x
    simp only [smul_apply, smul_eq_mul, Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [hw_eq, ← mul_assoc (-Complex.I) (-Complex.I), neg_mul_neg, Complex.I_mul_I]
    push_cast; ring
  have hiter (k : ℕ) : (quadDiffOp A⁻¹)^[k] (Φc a) = w ^ k • Φc (D1^[2 * k] a) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, hstep, smul_smul, ← pow_succ,
        show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
  obtain ⟨C₀, hC₀, hbd⟩ := prop_quadratic_phase hA hdet N
  have habs_det : |A.det| = 2 := by
    simp only [A, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin, pow_one, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]; rcases hs with rfl | rfl <;> norm_num
  have hpref : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
        ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      (√Real.pi : ℂ) * Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 4 : ℂ)) := by
    have hsqrt : (2 * Real.pi) ^ ((1 : ℝ) / 2) / |A.det| ^ (1 / 2 : ℝ) = √Real.pi := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, habs_det, Real.sqrt_mul (by norm_num),
        mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    have hsig : Matrix.signature A = if s = 1 then 1 else -1 := by
      rw [Matrix.signature_diagonal, Finset.univ_unique, Finset.sum_singleton]
      rcases hs with rfl | rfl <;> norm_num
    have hexp : Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) =
        Complex.exp ((s : ℂ) * Complex.I * (Real.pi / 4 : ℂ)) := by
      rw [hsig]; rcases hs with rfl | rfl <;> norm_num
    rw [hexp, mul_div_left_comm, ← Complex.ofReal_div, hsqrt, mul_comm]
  let B : ℝ := (2 * Real.pi) ^ ((1 : ℝ) / 2) * (C₀ / |A.det| ^ ((N : ℝ) + 1 / 2 : ℝ)) *
    (Nat.factorial N : ℝ)⁻¹ * ∑ α ∈ multiIndexLe 1 (2 * (N + 1)), ∫ x, ‖partialDeriv α (Φc a) x‖
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun lam hlam ↦ ?_⟩
  have hint :
      (∫ x : ℝ, Complex.exp ((s : ℂ) * Complex.I * (lam : ℂ) * (x : ℂ) ^ 2) * a x) =
        ∫ x : EuclideanSpace ℝ (Fin 1), Complex.exp (Complex.I * (1 / 2 : ℂ) * (lam : ℂ) *
          (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) * Φc a x := by
    rw [← finOneEquiv.measurePreserving.integral_comp finOneEquiv.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hin : ⟪Matrix.toEuclideanLin A x, x⟫ = 2 * s * (x 0) ^ 2 := by
      rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
      simp [A, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]; ring
    change Complex.exp ((s : ℂ) * Complex.I * (lam : ℂ) * (x 0 : ℂ) ^ 2) * a (x 0) =
      Complex.exp (Complex.I * (1 / 2 : ℂ) * (lam : ℂ) * (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) *
        a (x 0)
    rw [hin]; push_cast; ring_nf
  have hsum :
      ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
          ((quadDiffOp A⁻¹)^[k] (Φc a) 0) * ((lam : ℂ) ^ (-(k : ℂ) - (1 : ℂ) / 2)) =
        ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ * w ^ k *
          iteratedDeriv (2 * k) a 0 * ((lam : ℂ) ^ (-(k : ℂ) - 1 / 2)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hiter k, smul_apply, smul_eq_mul,
        show Φc (D1^[2 * k] a) 0 = (D1^[2 * k] a) 0 from rfl, hD1_iter]; simp only [mul_assoc]
  have hmain := hbd (Φc a) lam hlam
  simp only [Nat.cast_one] at hmain
  rw [← hint, hpref, hsum] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_right (le_max_left B 1)
    (Real.rpow_nonneg (by positivity) _))

end StationaryExample

/-! ### Hessian matrix and local Morse lemma charts -/

section HessianAndMorse

/-- The Hessian matrix `(∂²φ / ∂x_i ∂x_j)(x̄)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hessianMatrix {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xbar : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ φ) xbar (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem hessianMatrix_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xbar : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix φ xbar = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ φ) xbar (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

@[simp] theorem hessianMatrix_apply {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xbar : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix φ xbar i j =
      fderiv ℝ (fderiv ℝ φ) xbar (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

theorem isSymm_hessianMatrix {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ xbar) :
    (hessianMatrix φ xbar).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, hessianMatrix_apply]
  exact (hφ.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma inner_single_toEuclideanLin_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ), Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))⟫ =
      M i j := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  change ∑ k : Fin n, (Matrix.mulVec M (EuclideanSpace.single j (1 : ℝ)).ofLp) k *
      (EuclideanSpace.single i (1 : ℝ)).ofLp k = M i j
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

private lemma euclideanSpace_eq_sum_single {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u = ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  ext k; rw [map_sum]; simp [EuclideanSpace.single]

theorem inner_right_toEuclideanLin_hessianMatrix {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xbar u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin (hessianMatrix φ xbar) v⟫ = fderiv ℝ (fderiv ℝ φ) xbar u v := by
  conv_lhs => rw [euclideanSpace_eq_sum_single u, euclideanSpace_eq_sum_single v]
  conv_rhs => rw [euclideanSpace_eq_sum_single u, euclideanSpace_eq_sum_single v]
  simp only [sum_inner, inner_smul_left, conj_trivial, map_sum, map_smul, inner_sum,
    inner_smul_right, sum_apply, smul_apply, smul_eq_mul, inner_single_toEuclideanLin_single,
    hessianMatrix_apply]

theorem toEuclideanLin_hessianMatrix {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ xbar)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin (hessianMatrix φ xbar) u, v⟫ = fderiv ℝ (fderiv ℝ φ) xbar u v := by
  rw [real_inner_comm, inner_right_toEuclideanLin_hessianMatrix,
    (hφ.isSymmSndFDerivAt (by norm_num)).eq]

theorem det_hessianMatrix_ne_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin n)} (h : TauCeti.IsNondegenerateCriticalPoint φ xbar) :
    (hessianMatrix φ xbar).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hu_lin : Matrix.toEuclideanLin (hessianMatrix φ xbar) u = 0 := by
    ext i; exact congrFun hv_mul i
  obtain ⟨B, hB⟩ := h.isInvertible
  have hBu : B u = 0 := by
    ext w; change (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) u w = 0
    rw [hB, ← toEuclideanLin_hessianMatrix h.contDiffAt u w, hu_lin, inner_zero_left]
  exact hv_ne (congrArg WithLp.ofLp (by simpa using congrArg B.symm hBu : u = 0))

theorem signature_hessianMatrix {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin n)} (h : TauCeti.IsNondegenerateCriticalPoint φ xbar) :
    Matrix.signature (hessianMatrix φ xbar) =
      (n : ℤ) - 2 * (TauCeti.morseIndex φ xbar : ℤ) := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  have heq : QuadraticMap.Equivalent (hessianMatrix φ xbar).toQuadraticForm'
      (TauCeti.hessianQuadraticForm φ xbar) :=
    ⟨{ toLinearEquiv := e
       map_app' := fun v ↦ by
         rw [Matrix.toQuadraticForm'_apply, TauCeti.hessianQuadraticForm_apply]
         change fderiv ℝ (fderiv ℝ φ) xbar (e v) (e v) = _
         rw [← inner_right_toEuclideanLin_hessianMatrix φ xbar (e v) (e v), PiLp.inner_apply]
         simp only [RCLike.inner_apply, conj_trivial, dotProduct]
         refine Finset.sum_congr rfl fun i _ ↦ ?_
         change (Matrix.mulVec (hessianMatrix φ xbar) v) i * v i =
           v i * (Matrix.mulVec (hessianMatrix φ xbar) v) i; ring }⟩
  rw [Matrix.signature_def, heq.sigPos_eq, heq.sigNeg_eq, ← TauCeti.morseIndex_def]
  have hsum := h.sigPos_hessianQuadraticForm_add_morseIndex_eq_finrank
  rw [finrank_euclideanSpace_fin] at hsum; omega

/-- Local Palais Morse chart `Φ : OpenPartialHomeomorph E E` from local `C^∞` regularity:
`Φ 0 = xbar`, `DΦ(0) = id`, `det DΦ(y) > 0` on `Φ.source`, and
`φ(Φ(y)) = φ(xbar) + (1/2) D²φ(xbar)(y, y)`. -/
theorem exists_palais_morse_chart {n : ℕ} {U₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hU₀ : IsOpen U₀) {φ : EuclideanSpace ℝ (Fin n) → ℝ} {xbar : EuclideanSpace ℝ (Fin n)}
    (hxbar : xbar ∈ U₀) (hφ : ContDiffOn ℝ ∞ φ U₀)
    (hcrit : TauCeti.IsNondegenerateCriticalPoint φ xbar) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)) ∈ Φ.source ∧ xbar ∈ Φ.target ∧ Φ 0 = xbar ∧
        ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
        HasFDerivAt Φ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 ∧
        (∀ y ∈ Φ.source, 0 < (fderiv ℝ Φ y).det) ∧
        (∀ y ∈ Φ.source, φ (Φ y) = φ xbar + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) xbar y y) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨G, hG, -, hGφ⟩ :=
    hφ.exists_contDiff_eventuallyEq_of_finiteDimensional (hU₀.mem_nhds hxbar)
  obtain ⟨W₀, hW₀sub, hW₀open, hxW₀⟩ := mem_nhds_iff.mp hGφ
  have hcritG : TauCeti.IsNondegenerateCriticalPoint G xbar := hcrit.congr_of_eventuallyEq hGφ.symm
  have hD2 : fderiv ℝ (fderiv ℝ G) xbar = fderiv ℝ (fderiv ℝ φ) xbar := hGφ.fderiv.fderiv_eq
  have hG0 : G xbar = φ xbar := hGφ.eq_of_nhds
  have hG' : ContDiff ℝ ((⊤ : ℕ∞) + 2 : ℕ∞) G := by simpa [top_add] using hG
  obtain ⟨ψ, U, hUopen, h0U, hψ0, hψsmooth, hψderiv, hψeq⟩ :=
    hcritG.exists_normal_form (n := ⊤) hG' (by simp)
  have hψsmoothAt {v : E} (hv : v ∈ U) : ContDiffAt ℝ ∞ ψ v :=
    ((hψsmooth v hv).contDiffAt (hUopen.mem_nhds hv)).of_le (by simp)
  have hgood : {v : E | v ∈ U ∧ ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ ψ v} ∈ 𝓝 0 := by
    have ht := ((hψsmoothAt h0U).continuousAt_fderiv (by simp)).tendsto
    rw [hψderiv.fderiv] at ht
    exact Filter.inter_mem (hUopen.mem_nhds h0U)
      (ht.eventually (ContinuousLinearEquiv.refl ℝ E).nhds)
  obtain ⟨W, hWsub, hWopen, h0W⟩ := mem_nhds_iff.mp hgood
  let p := (hψsmoothAt h0U).toOpenPartialHomeomorph ψ
    (by simpa using hψderiv :
      HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0) (by simp)
  let p₁ := p.restrOpen W hWopen
  have hp₁_coe : ⇑p₁ = ψ := by
    rw [OpenPartialHomeomorph.coe_restrOpen, ContDiffAt.toOpenPartialHomeomorph_coe]
  have hp₁_0src : (0 : E) ∈ p₁.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨(hψsmoothAt h0U).mem_toOpenPartialHomeomorph_source _ (by simp), h0W⟩
  have hp₁_0 : p₁ 0 = 0 := by rw [hp₁_coe, hψ0]
  have hp₁_0tgt : (0 : E) ∈ p₁.target := by simpa [hp₁_0] using p₁.map_source hp₁_0src
  have hp₁_smooth : ContDiffOn ℝ ∞ p₁ p₁.source := by
    rw [hp₁_coe, OpenPartialHomeomorph.restrOpen_source]
    exact (hψsmooth.of_le (by simp)).mono fun z hz ↦ (hWsub hz.2).1
  have hp₁_symm_smooth : ContDiffOn ℝ ∞ p₁.symm p₁.target := fun z hz ↦ by
    have hz' := p₁.map_target hz; rw [OpenPartialHomeomorph.restrOpen_source] at hz'
    obtain ⟨hyU, e, he⟩ := hWsub hz'.2
    refine (p₁.contDiffAt_symm hz (f₀' := e) ?_ (hp₁_coe ▸ hψsmoothAt hyU)).contDiffWithinAt
    rw [hp₁_coe, he]; exact ((hψsmoothAt hyU).differentiableAt (by simp)).hasFDerivAt
  have hp₁_symm0 : p₁.symm 0 = 0 := by simpa [hp₁_0] using p₁.left_inv hp₁_0src
  have hp₁_symm_deriv0 : HasFDerivAt p₁.symm (ContinuousLinearMap.id ℝ E) 0 := by
    have hcomp : id =ᶠ[𝓝 (0 : E)] p₁ ∘ p₁.symm :=
      Filter.eventually_of_mem (p₁.open_target.mem_nhds hp₁_0tgt) fun z hz ↦ (p₁.right_inv hz).symm
    have hp₁_d0 : HasFDerivAt p₁ (ContinuousLinearMap.id ℝ E) (p₁.symm 0) := by
      rw [hp₁_symm0]; exact hψderiv.congr_of_eventuallyEq (Filter.eventually_of_mem
        (p₁.open_source.mem_nhds hp₁_0src) fun z _ ↦ by rw [hp₁_coe])
    have hp₁_symm_diff0 : DifferentiableAt ℝ p₁.symm 0 :=
      ((hp₁_symm_smooth 0 hp₁_0tgt).differentiableWithinAt (by simp)).differentiableAt
        (p₁.open_target.mem_nhds hp₁_0tgt)
    have hid := (hasFDerivAt_id 0).unique
      ((hp₁_d0.comp 0 hp₁_symm_diff0.hasFDerivAt).congr_of_eventuallyEq hcomp)
    rw [ContinuousLinearMap.id_comp] at hid; exact hid.symm ▸ hp₁_symm_diff0.hasFDerivAt
  have hV₀_nhds : {y : E | y ∈ p₁.target ∧ 0 < (fderiv ℝ p₁.symm y).det ∧
      xbar + p₁.symm y ∈ W₀} ∈ 𝓝 (0 : E) := by
    have hdet_cont : ContinuousOn (fun y : E ↦ (fderiv ℝ p₁.symm y).det) p₁.target :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (hp₁_symm_smooth.continuousOn_fderiv_of_isOpen p₁.open_target (by simp))
    have hdet0 : (fderiv ℝ p₁.symm 0).det = 1 := by
      rw [hp₁_symm_deriv0.fderiv]; exact LinearMap.det_id
    filter_upwards [p₁.open_target.mem_nhds hp₁_0tgt,
      (hdet_cont.continuousAt (p₁.open_target.mem_nhds hp₁_0tgt)).eventually
        (isOpen_Ioi.mem_nhds
          (by change 0 < (fderiv ℝ p₁.symm 0).det; rw [hdet0]; exact zero_lt_one)),
      (continuousAt_const.add ((hp₁_symm_smooth.continuousOn).continuousAt
        (p₁.open_target.mem_nhds hp₁_0tgt))).eventually
        (hW₀open.mem_nhds (by simpa [hp₁_symm0] using hxW₀))] with y hy1 hy2 hy3
    exact ⟨hy1, hy2, hy3⟩
  obtain ⟨V₀, hV₀sub, hV₀open, h0V₀⟩ := mem_nhds_iff.mp hV₀_nhds
  let Φ : OpenPartialHomeomorph E E :=
    (p₁.symm.restrOpen V₀ hV₀open).transHomeomorph (Homeomorph.addLeft xbar)
  have hΦ_src : Φ.source = V₀ := by
    simp only [Φ, OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.restrOpen_source]
    ext y; exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨(hV₀sub hy).1, hy⟩⟩
  have hΦ_coe (y : E) : Φ y = xbar + p₁.symm y := rfl
  have hΦ_0 : Φ 0 = xbar := by rw [hΦ_coe, hp₁_symm0, add_zero]
  have hx_tgt : xbar ∈ Φ.target := by
    have h := Φ.map_source (hΦ_src ▸ h0V₀); rwa [hΦ_0] at h
  refine ⟨Φ, hΦ_src ▸ h0V₀, hx_tgt, hΦ_0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΦ_src]; exact (contDiffOn_const.add hp₁_symm_smooth).mono fun y hy ↦ (hV₀sub hy).1
  · intro x hx
    have hsub : ∀ z ∈ Φ.target, z - xbar ∈ p₁.source := fun z hz ↦ by
      have hp := p₁.map_target (hV₀sub (hΦ_src ▸ Φ.map_target hz)).1
      have heq : z - xbar = p₁.symm (Φ.symm z) := by
        calc z - xbar = (xbar + p₁.symm (Φ.symm z)) - xbar := by rw [← hΦ_coe, Φ.right_inv hz]
          _ = p₁.symm (Φ.symm z) := add_sub_cancel_left _ _
      exact heq ▸ hp
    have hsymm : ContDiffOn ℝ ∞ Φ.symm Φ.target :=
      (hp₁_smooth.comp (contDiffOn_id.sub contDiffOn_const) hsub).congr fun z _ ↦ by
        change p₁ ((Homeomorph.addLeft xbar).symm z) = p₁ (z - xbar)
        rw [show (Homeomorph.addLeft xbar).symm z = -xbar + z from rfl, neg_add_eq_sub]
    exact hsymm x hx
  · have hid : (0 : E →L[ℝ] E) + ContinuousLinearMap.id ℝ E = ContinuousLinearMap.id ℝ E :=
      zero_add _
    exact hid ▸ ((hasFDerivAt_const xbar 0).add hp₁_symm_deriv0).congr_of_eventuallyEq
      (EventuallyEq.symm (Eventually.of_forall hΦ_coe))
  · intro y hy; rw [hΦ_src] at hy
    have hp_diff : HasFDerivAt p₁.symm (fderiv ℝ p₁.symm y) y :=
      ((hp₁_symm_smooth y (hV₀sub hy).1).differentiableWithinAt (by simp)).differentiableAt
        (p₁.open_target.mem_nhds (hV₀sub hy).1) |>.hasFDerivAt
    have heq := (((hasFDerivAt_const xbar y).add hp_diff).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (hΦ_coe z).symm)).fderiv
    rw [zero_add] at heq; rw [show (Φ : E → E) = fun z ↦ xbar + p₁.symm z from rfl, heq]
    exact (hV₀sub hy).2.1
  · intro y hy; rw [hΦ_src] at hy
    have hy1 := hV₀sub hy
    have hy_tgt := p₁.map_target hy1.1; rw [OpenPartialHomeomorph.restrOpen_source] at hy_tgt
    rw [hΦ_coe, (hW₀sub hy1.2.2).symm, hψeq (p₁.symm y) (hWsub hy_tgt.2).1, hG0, hD2, ← hp₁_coe,
      p₁.right_inv hy1.1]; simp

/-- Diagonalized local Morse chart `Φ : OpenPartialHomeomorph E E` from local `C^∞` regularity:
`φ (Φ y) - φ xbar = (1 / 2) ∑ i, (± 1) * (y i)^2` with `+1` for `i < n - morseIndex φ xbar`. -/
theorem exists_morse_lemma_diag {n : ℕ} {U₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hU₀ : IsOpen U₀) {φ : EuclideanSpace ℝ (Fin n) → ℝ} {xbar : EuclideanSpace ℝ (Fin n)}
    (hxbar : xbar ∈ U₀) (hφ : ContDiffOn ℝ ∞ φ U₀)
    (hcrit : TauCeti.IsNondegenerateCriticalPoint φ xbar) :
    ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
      (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
      IsOpen U ∧ IsOpen V ∧ xbar ∈ U ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ V ∧
        Φ.source = V ∧ Φ.target = U ∧ Φ 0 = xbar ∧
        ContDiffOn ℝ ∞ Φ V ∧ ContDiffOn ℝ ∞ Φ.symm U ∧
        ∀ y ∈ V, φ (Φ y) - φ xbar = (1 / 2 : ℝ) * ∑ i : Fin n,
          (if (i : ℕ) < n - TauCeti.morseIndex φ xbar then (1 : ℝ) else -1) * y i ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨Φ₀, h0src, hxtgt, hΦ₀0, hΦ₀sm, hΦ₀symm, -, -, hΦ₀eq⟩ :=
    exists_palais_morse_chart hU₀ hxbar hφ hcrit
  obtain ⟨T, hT⟩ := TauCeti.exists_continuousLinearEquiv_inv_two_mul_fderiv_fderiv_eq_sum
    hcrit.contDiffAt hcrit.isInvertible
  let σ : Fin n ≃ Fin (Module.finrank ℝ E) :=
    Fin.revPerm.trans (finCongr finrank_euclideanSpace_fin.symm)
  let eL : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
      ((LinearEquiv.funCongrLeft ℝ ℝ σ.symm).trans
        ((LinearEquiv.smulOfNeZero ℝ _ (√2)⁻¹ (by positivity)).trans
          (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv))
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := eL.toContinuousLinearEquiv
  let L : E ≃L[ℝ] E := e.trans T.symm
  let Φ : OpenPartialHomeomorph E E := L.toHomeomorph.toOpenPartialHomeomorph.trans Φ₀
  refine ⟨Φ.target, Φ.source, Φ, Φ.open_target, Φ.open_source, by simpa [Φ] using hxtgt,
    by simp [Φ, h0src], rfl, rfl, by simp [Φ, hΦ₀0],
    hΦ₀sm.comp L.toContinuousLinearMap.contDiff.contDiffOn
      (fun y hy ↦ (by simpa [Φ] using hy : L y ∈ Φ₀.source)),
    (L.symm.toContinuousLinearMap.contDiff.contDiffOn.comp (hΦ₀symm.mono (by simp [Φ]))
      fun _ _ ↦ Set.mem_univ _).congr fun _ _ ↦ rfl, fun y hy ↦ ?_⟩
  have hLy : L y ∈ Φ₀.source := by simpa [Φ] using hy
  have h1 := hΦ₀eq (L y) hLy
  have hT_Ly : T (L y) = e y := T.apply_symm_apply (e y)
  have hquad : (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) xbar (L y) (L y) =
      ∑ j : Fin (Module.finrank ℝ E),
        (if j.val < TauCeti.morseIndex φ xbar then (-1 : ℝ) else 1) * (e y j) ^ 2 := by
    simpa [one_div, hT_Ly] using hT (L y)
  have he_val (j : Fin (Module.finrank ℝ E)) : e y j = (√2)⁻¹ * y (σ.symm j) := rfl
  rw [sub_eq_iff_eq_add', show Φ y = Φ₀ (L y) from rfl, h1, hquad]
  congr 1; simp_rw [he_val, mul_pow, inv_pow, Real.sq_sqrt zero_le_two, ← mul_assoc,
    mul_comm _ ((2 : ℝ)⁻¹), mul_assoc, ← Finset.mul_sum]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]; congr 1
  rw [Fintype.sum_equiv σ.symm
    (fun j ↦ (if j.val < TauCeti.morseIndex φ xbar then (-1 : ℝ) else 1) * y (σ.symm j) ^ 2)
    (fun i ↦ (if (i : ℕ) < n - TauCeti.morseIndex φ xbar then (1 : ℝ) else -1) * y i ^ 2)
    fun j ↦ ?_]
  have hm : TauCeti.morseIndex φ xbar ≤ n := by
    simpa [finrank_euclideanSpace_fin] using
      (TauCeti.morseIndex_le_finrank (f := φ) (x := xbar))
  have hj : j.val < n := j.isLt.trans_eq finrank_euclideanSpace_fin
  have hiff : j.val < TauCeti.morseIndex φ xbar ↔
      ¬ (σ.symm j).val < n - TauCeti.morseIndex φ xbar := by
    have hσj : (σ.symm j).val = n - 1 - j.val := by
      simp [σ, Fin.val_rev]; omega
    rw [hσj]; omega
  by_cases h₁ : j.val < TauCeti.morseIndex φ xbar
  · have h₂ : ¬ (σ.symm j).val < n - TauCeti.morseIndex φ xbar := hiff.mp h₁
    simp [h₁, h₂]
  · have h₂ : (σ.symm j).val < n - TauCeti.morseIndex φ xbar := by
      by_contra hn; exact h₁ (hiff.mpr hn)
    simp [h₁, h₂]

end HessianAndMorse

/-! ### Non-stationary phase decay and general stationary phase expansion -/

section StationaryPhaseTheorem

/-- Lax's non-stationary phase remainder bound for compactly supported Schwartz amplitudes
whose gradient satisfies `‖∇ φ(x)‖ ≥ d > 0` on `tsupport a`. -/
theorem lem_lax_nonstationary {n : ℕ} (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hcpt : HasCompactSupport a) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {d : ℝ} (hd : 0 < d) (hgrad : ∀ x ∈ tsupport a, d ≤ ‖∇ φ x‖) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 1 ≤ lam →
      ‖∫ x : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a x‖ ≤
        C * (lam * d ^ 2) ^ (-(N : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hgrad_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  let M : ℝ := ∫ x : E, ‖((Microlocal.nonstationaryPhaseOp φ)^[N] (a : E → ℂ)) x‖
  refine ⟨max (M * d ^ (2 * N)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hbound := Microlocal.abs_pow_mul_norm_oscillatoryPhaseIntegral_le
    (isOpen_ne.preimage hgrad_cont) hφ.contDiffOn (fun _ hx ↦ hx) (a.smooth ⊤) hcpt
    (fun x hx ↦ norm_ne_zero_iff.mp (lt_of_lt_of_le hd (hgrad x hx)).ne') N hlam_pos.ne'
  rw [abs_of_pos hlam_pos] at hbound
  have hosc : Microlocal.oscillatoryPhaseIntegral φ (a : E → ℂ) lam =
      ∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul])
  have hM_le : ‖∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a x‖ ≤
      M * lam ^ (-(N : ℝ)) := by
    rw [hosc, mul_comm] at hbound
    exact ((le_div_iff₀ (pow_pos hlam_pos N)).mpr hbound).trans_eq
      (by rw [div_eq_mul_inv, ← Real.rpow_natCast lam N, ← Real.rpow_neg hlam_pos.le])
  have hscale : (lam * d ^ 2) ^ (-(N : ℝ)) = lam ^ (-(N : ℝ)) * (d ^ (2 * N))⁻¹ := by
    rw [Real.mul_rpow hlam_pos.le (sq_nonneg d), Real.rpow_neg (sq_nonneg d), Real.rpow_natCast,
      ← pow_mul, mul_comm 2 N]
  have hM_eq : M * lam ^ (-(N : ℝ)) = (M * d ^ (2 * N)) * (lam * d ^ 2) ^ (-(N : ℝ)) := by
    rw [hscale]; field_simp [hd.ne']
  exact (hM_le.trans_eq hM_eq).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))

/-- Multidimensional stationary phase asymptotic expansion for a compactly supported Schwartz
amplitude `a ∈ 𝓢(ℝⁿ, ℂ)` and smooth phase `φ` with a unique nondegenerate critical point `xbar`
in `tsupport a`. -/
theorem thm_stationary_phase {n : ℕ} (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hcpt : HasCompactSupport a) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (xbar : EuclideanSpace ℝ (Fin n)) (hcrit : TauCeti.IsNondegenerateCriticalPoint φ xbar)
    (huniq : ∀ x ∈ tsupport a, fderiv ℝ φ x = 0 → x = xbar) :
    ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
      (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
      IsOpen U ∧ IsOpen V ∧ xbar ∈ U ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ V ∧
        Φ.source = V ∧ Φ.target = U ∧ Φ 0 = xbar ∧
        ContDiffOn ℝ ∞ Φ V ∧ ContDiffOn ℝ ∞ Φ.symm U ∧
        HasFDerivAt Φ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 ∧
        (∀ y ∈ V, 0 < (fderiv ℝ Φ y).det) ∧
        ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 1 ≤ lam →
          ‖(∫ x : EuclideanSpace ℝ (Fin n),
              Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a x) -
            (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (Real.pi / 4 *
                  (Matrix.signature (hessianMatrix φ xbar) : ℂ))) /
                ((|(hessianMatrix φ xbar).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (lam : ℂ) * (φ xbar : ℂ)) *
              ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
                ((quadDiffFun (hessianMatrix φ xbar)⁻¹)^[k]
                  (fun y ↦ a (Φ y) * ((fderiv ℝ Φ y).det : ℂ)) 0) *
                ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2))‖ ≤
            C * lam ^ (-(N : ℝ) - (n : ℝ) / 2) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨Φ, h0V, hxU, hΦ0, hΦsm, hΦsymm, hΦd0, hΦdet, hΦquad⟩ :=
    exists_palais_morse_chart isOpen_univ (Set.mem_univ xbar) hφ.contDiffOn hcrit
  refine ⟨Φ.target, Φ.source, Φ, Φ.open_target, Φ.open_source, hxU, h0V, rfl, rfl, hΦ0,
    hΦsm, hΦsymm, hΦd0, hΦdet, fun N ↦ ?_⟩
  obtain ⟨ψ₀, hψ₀sm, -, hψ₀one, hψ₀cpt, hψ₀supp⟩ :=
    isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one Φ.open_target
      (Set.singleton_subset_iff.mpr hxU)
  have ha₁_cpt : HasCompactSupport (fun x : E ↦ ψ₀ x • a x) := hψ₀cpt.smul_right
  let a₁ : 𝓢(E, ℂ) := ha₁_cpt.toSchwartzMap (hψ₀sm.smul (a.smooth ⊤))
  have ha₁_coe (x : E) : a₁ x = ψ₀ x • a x := HasCompactSupport.toSchwartzMap_toFun _ _ x
  let a₂ : 𝓢(E, ℂ) := a - a₁
  have ha₁_supp : tsupport (a₁ : E → ℂ) ⊆ Φ.target := (closure_mono fun x hx ↦
    Function.support_smul_subset_left ψ₀ a (by simpa [ha₁_coe] using hx)).trans hψ₀supp
  have ha₁_cpt' : HasCompactSupport (a₁ : E → ℂ) :=
    ha₁_cpt.mono fun x hx ↦ by simpa [ha₁_coe] using hx
  have ha₂_cpt : HasCompactSupport (a₂ : E → ℂ) := hcpt.sub ha₁_cpt'
  have ha₂_supp : tsupport (a₂ : E → ℂ) ⊆ tsupport (a : E → ℂ) := closure_mono fun x hx ↦ by
    by_contra hax; exact hx (by simp [a₂, ha₁_coe, Function.notMem_support.mp hax])
  have hxbar_nmem : xbar ∉ tsupport (a₂ : E → ℂ) := by
    obtain ⟨W₀, hW₀sub, hW₀open, hxW₀⟩ := mem_nhds_iff.mp (hψ₀one xbar rfl)
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem (hW₀open.mem_nhds hxW₀) fun x hx ↦ by
        have hψx : ψ₀ x = 1 := hW₀sub hx
        change a₂ x = 0
        simp [a₂, ha₁_coe, hψx])
  have hC₂_ex : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ lam : ℝ, 1 ≤ lam →
      ‖∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a₂ x‖ ≤
        C₂ * lam ^ (-(N : ℝ) - (n : ℝ) / 2) := by
    by_cases hne : (tsupport (a₂ : E → ℂ)).Nonempty
    · have hgrad_cont : Continuous fun x : E ↦ ‖∇ φ x‖ :=
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv (by simp))).norm
      obtain ⟨x₀, hx₀, hx₀min⟩ := ha₂_cpt.isCompact.exists_isMinOn hne hgrad_cont.continuousOn
      have hgrad_pos : 0 < ‖∇ φ x₀‖ := by
        rw [norm_pos_iff]; intro h0
        have hf0 : fderiv ℝ φ x₀ = 0 := by
          have := congrArg (InnerProductSpace.toDual ℝ E) h0; simpa [gradient] using this
        exact hxbar_nmem ((huniq x₀ (ha₂_supp hx₀) hf0) ▸ hx₀)
      obtain ⟨C₂₀, hC₂₀, hbd₂⟩ :=
        lem_lax_nonstationary a₂ ha₂_cpt hφ hgrad_pos (fun x hx ↦ hx₀min hx) (N + n)
      let d := ‖∇ φ x₀‖
      refine ⟨C₂₀ * (d ^ (2 * (N + n)))⁻¹, by positivity, fun lam hlam ↦ ?_⟩
      have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
      refine (hbd₂ lam hlam).trans ?_
      rw [Real.mul_rpow hlam_pos.le (sq_nonneg d), Real.rpow_neg (sq_nonneg d), Real.rpow_natCast,
        ← pow_mul, mul_comm 2 (N + n), mul_comm (N + n) 2]
      calc _ = (C₂₀ * (d ^ (2 * (N + n)))⁻¹) * lam ^ (-((N + n : ℕ) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hlam (by push_cast; linarith)) (by positivity)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have ha₂_zero : ∀ x, a₂ x = 0 := fun x ↦ by
        by_contra hx; exact (hne ▸ subset_closure hx : x ∈ (∅ : Set E))
      exact ⟨1, one_pos, fun lam hlam ↦ by
        simp [ha₂_zero, Real.rpow_nonneg (zero_le_one.trans hlam)]⟩
  obtain ⟨C₂, hC₂, hbd₂⟩ := hC₂_ex
  let K₀ : Set E := Φ.symm '' tsupport (a₁ : E → ℂ)
  have hK₀_cpt : IsCompact K₀ :=
    ha₁_cpt'.isCompact.image_of_continuousOn (Φ.continuousOn_invFun.mono ha₁_supp)
  have hK₀_sub : K₀ ⊆ Φ.source := fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ Φ.map_target (ha₁_supp hx)
  let b_fun : E → ℂ := fun y ↦ if y ∈ Φ.source then a₁ (Φ y) * ((fderiv ℝ Φ y).det : ℂ) else 0
  have hb_supp : Function.support b_fun ⊆ K₀ := fun y hy ↦ by
    by_contra hyK₀; apply hy; dsimp only [b_fun]; split_ifs with hyV
    · have hΦy : Φ y ∉ tsupport (a₁ : E → ℂ) := fun hmem ↦ hyK₀ ⟨Φ y, hmem, Φ.left_inv hyV⟩
      have ha0 : a₁ (Φ y) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hΦy).eq_of_nhds
      rw [ha0, zero_mul]
    · rfl
  have hb_cpt : HasCompactSupport b_fun :=
    HasCompactSupport.of_support_subset_isCompact hK₀_cpt hb_supp
  have hb_sm : ContDiff ℝ ∞ b_fun := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hyV : y ∈ Φ.source
    · have hev : b_fun =ᶠ[𝓝 y] fun z ↦ a₁ (Φ z) * ((fderiv ℝ Φ z).det : ℂ) :=
        Filter.eventually_of_mem (Φ.open_source.mem_nhds hyV) fun z hz ↦ by
          dsimp only [b_fun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
      have hfd_sm : ContDiffAt ℝ ∞ (fderiv ℝ Φ) y :=
        ((hΦsm.fderiv_of_isOpen Φ.open_source (by simp)) y hyV).contDiffAt
          (Φ.open_source.mem_nhds hyV)
      have hdet_sm : ContDiffAt ℝ ∞ (fun z ↦ ((fderiv ℝ Φ z).det : ℂ)) y :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp y
          (ContinuousLinearMap.contDiff_det.contDiffAt.comp y hfd_sm)
      exact (((a₁.smooth ⊤).contDiffAt.comp y ((hΦsm y hyV).contDiffAt
        (Φ.open_source.mem_nhds hyV))).mul hdet_sm).congr_of_eventuallyEq hev
    · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hK₀_cpt.isClosed.isOpen_compl.mem_nhds fun h ↦ hyV (hK₀_sub h))
        fun z hz ↦ Function.notMem_support.mp fun hsup ↦ hz (hb_supp hsup))
  let b : 𝓢(E, ℂ) := hb_cpt.toSchwartzMap hb_sm
  have hb_coe (y : E) : b y = b_fun y := HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hb_near0 : (b : E → ℂ) =ᶠ[𝓝 (0 : E)] fun y ↦ a (Φ y) * ((fderiv ℝ Φ y).det : ℂ) := by
    obtain ⟨W₀, hW₀sub, hW₀open, hxW₀⟩ := mem_nhds_iff.mp (hψ₀one xbar rfl)
    have hW₁ : Φ.source ∩ Φ ⁻¹' W₀ ∈ 𝓝 (0 : E) := Filter.inter_mem (Φ.open_source.mem_nhds h0V)
      ((hΦsm.continuousOn.continuousAt (Φ.open_source.mem_nhds h0V)).eventually
        (by simpa [hΦ0] using hW₀open.mem_nhds hxW₀))
    filter_upwards [hW₁] with y hy
    have h1 : ψ₀ (Φ y) = 1 := hW₀sub hy.2
    rw [hb_coe]; simp [b_fun, hy.1, ha₁_coe, h1]
  let A : Matrix (Fin n) (Fin n) ℝ := hessianMatrix φ xbar
  obtain ⟨C₁₀, hC₁₀, hbd₁⟩ :=
    prop_quadratic_phase (isSymm_hessianMatrix hcrit.contDiffAt) (det_hessianMatrix_ne_zero hcrit) N
  let C₁ : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2) * (C₁₀ / |A.det| ^ ((N : ℝ) + 1 / 2 : ℝ)) *
    (Nat.factorial N : ℝ)⁻¹ * ∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α b x‖
  refine ⟨max (C₁ + C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun lam hlam ↦ ?_⟩
  have hsplit_a : (∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a x) =
      (∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a₁ x) +
        ∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a₂ x := by
    have hint (c : 𝓢(E, ℂ)) :
        Integrable (fun x : E ↦ Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * c x) :=
      c.integrable.norm.mono
        ((Complex.continuous_exp.comp (by fun_prop)).mul c.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          simp [show ‖Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ))‖ = 1 by
            rw [Complex.norm_exp]; simp [Complex.mul_re]])
    rw [← integral_add (hint a₁) (hint a₂)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      have ha_eq : a x = a₁ x + a₂ x := by simp [a₂]
      dsimp only; rw [ha_eq]; ring)
  have hcov : (∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a₁ x) =
      Complex.exp (Complex.I * (lam : ℂ) * (φ xbar : ℂ)) *
        ∫ y : E, Complex.exp (Complex.I * (1 / 2 : ℂ) * (lam : ℂ) *
          (⟪Matrix.toEuclideanLin A y, y⟫ : ℂ)) * b y := by
    have hset1 : (∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a₁ x) =
        ∫ x in Φ.target, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a₁ x := by
      rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
        ← integral_indicator Φ.open_target.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Φ.target
      · simp [hx]
      · simp [hx, (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (ha₁_supp h))).eq_of_nhds]
    have hcov_in := integral_target_eq_integral_abs_det_fderiv_smul volume (f := Φ)
      (f' := fderiv ℝ Φ) (fun y hy ↦ (((hΦsm y hy).differentiableWithinAt
        (by simp)).differentiableAt (Φ.open_source.mem_nhds hy)).hasFDerivAt)
      (fun x : E ↦ Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a₁ x)
    have hset2 : (∫ y in Φ.source, |(fderiv ℝ Φ y).det| •
          (Complex.exp (Complex.I * (lam : ℂ) * (φ (Φ y) : ℂ)) * a₁ (Φ y))) =
        ∫ y : E, Complex.exp (Complex.I * (lam : ℂ) * (φ xbar : ℂ)) *
          (Complex.exp (Complex.I * (1 / 2 : ℂ) * (lam : ℂ) *
            (⟪Matrix.toEuclideanLin A y, y⟫ : ℂ)) * b y) := by
      rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
        ← integral_indicator Φ.open_source.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Φ.source
      · simp only [Set.indicator_of_mem hy, Set.indicator_univ, Complex.real_smul,
          abs_of_pos (hΦdet y hy)]
        rw [hΦquad y hy, ← toEuclideanLin_hessianMatrix hcrit.contDiffAt y y]
        simp only [hb_coe, b_fun, ite_eq_left_iff.mpr fun h ↦ absurd hy h, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        rw [show Matrix.toEuclideanLin (hessianMatrix φ xbar) = Matrix.toEuclideanLin A from rfl,
          mul_add (Complex.I * (lam : ℂ)), Complex.exp_add]; ring_nf
      · simp [hy, hb_coe, b_fun]
    rw [hset1, hcov_in, hset2, integral_const_mul]
  have hbd1' := hbd₁ b lam hlam
  rw [Finset.sum_congr rfl fun k _ ↦ by
    rw [← iterate_quadDiffFun_coe_schwartz,
      iterate_quadDiffFun_eq_of_eventuallyEq A⁻¹ k hb_near0]] at hbd1'
  rw [show (∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a x) -
        (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
            ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (lam : ℂ) * (φ xbar : ℂ)) *
          ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
            ((quadDiffFun A⁻¹)^[k] (fun y ↦ a (Φ y) * ((fderiv ℝ Φ y).det : ℂ)) 0) *
            ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2)) =
      Complex.exp (Complex.I * (lam : ℂ) * (φ xbar : ℂ)) *
        ((∫ y : E, Complex.exp (Complex.I * (1 / 2 : ℂ) * (lam : ℂ) *
            (⟪Matrix.toEuclideanLin A y, y⟫ : ℂ)) * b y) -
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
              ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
              ((quadDiffFun A⁻¹)^[k] (fun y ↦ a (Φ y) * ((fderiv ℝ Φ y).det : ℂ)) 0) *
              ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2))) +
        ∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a₂ x by
    rw [hsplit_a, hcov]; ring]
  calc _ ≤ ‖Complex.exp (Complex.I * (lam : ℂ) * (φ xbar : ℂ)) * _‖ +
          ‖∫ x : E, Complex.exp (Complex.I * (lam : ℂ) * (φ x : ℂ)) * a₂ x‖ := norm_add_le _ _
    _ ≤ (1 * (C₁ * lam ^ (-(N : ℝ) - (n : ℝ) / 2))) + C₂ * lam ^ (-(N : ℝ) - (n : ℝ) / 2) := by
        rw [norm_mul, show ‖Complex.exp (Complex.I * (lam : ℂ) * (φ xbar : ℂ))‖ = 1 by
          rw [Complex.norm_exp]; simp [Complex.mul_re]]
        exact add_le_add (mul_le_mul_of_nonneg_left hbd1' zero_le_one) (hbd₂ lam hlam)
    _ = (C₁ + C₂) * lam ^ (-(N : ℝ) - (n : ℝ) / 2) := by ring
    _ ≤ max (C₁ + C₂) 1 * lam ^ (-(N : ℝ) - (n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

end StationaryPhaseTheorem

end Papers.arxiv_2005_12754
