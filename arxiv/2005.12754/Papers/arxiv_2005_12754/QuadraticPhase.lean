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

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2005_12754.SchwartzCutoffAndFourier

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Quadratic-Phase Differential Operators and Asymptotic Expansion

This module formalizes the quadratic differential operators `quadDiffOp`/`quadDiffFun`,
multi-index enumeration `multiIndexLe`, and the asymptotic expansion of oscillatory integrals with
non-degenerate quadratic phase `(1 / 2) * ⟨A x, x⟩` from Section 2 of Nagano and Miyazaki
(`arXiv:2005.12754`), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_12754.quadDiffOp`, `Papers.arxiv_2005_12754.quadDiffFun`,
  `Papers.arxiv_2005_12754.multiIndexLe`: quadratic second-order differential operator on
  Schwartz space and on arbitrary functions, and multi-index enumeration `|α| ≤ d`.
* `Papers.arxiv_2005_12754.prop_quadratic_phase_sharp`,
  `Papers.arxiv_2005_12754.prop_quadratic_phase`: asymptotic expansion of oscillatory integrals
  with non-degenerate quadratic phase `(1 / 2) * ⟨A x, x⟩`.

## Source correspondence

* Section 2, Proposition 2.5 (repaired quantifier order and matrix-norm bound):
  `prop_quadratic_phase_sharp`, `prop_quadratic_phase`.
-/

@[expose] public section

open scoped ContDiff FourierTransform Laplacian LineDeriv Real RealInnerProductSpace
  SchwartzMap Topology
open Filter MeasureTheory

namespace Papers.arxiv_2005_12754

/-! ### Quadratic differential operators and multi-index enumeration -/

section QuadDiffAndMultiIndex

section MultiIndexLe
variable {n : ℕ}

/-- The finite set of multi-indices `α : Fin n → ℕ` with `multiIndexAbs α ≤ d`. -/
def multiIndexLe (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun α ↦ multiIndexAbs α ≤ d

theorem multiIndexLe_def (n d : ℕ) :
    multiIndexLe n d = (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter
      fun α ↦ multiIndexAbs α ≤ d := rfl

@[simp] theorem mem_multiIndexLe {α : Fin n → ℕ} {d : ℕ} :
    α ∈ multiIndexLe n d ↔ multiIndexAbs α ≤ d := by
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h

theorem multiIndexLe_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    multiIndexLe n d₁ ⊆ multiIndexLe n d₂ := by
  intro α hα
  rw [mem_multiIndexLe] at hα ⊢
  exact hα.trans h

private lemma count_flatMap_replicate_of_nodup (β : Fin n → ℕ) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ k : Fin n,
      (L.flatMap fun i ↦ List.replicate (β i) i).count k = if k ∈ L then β k else 0
  | [], _, _ => by simp
  | a :: as, hnd, k => by
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    rw [List.flatMap_cons, List.count_append,
      count_flatMap_replicate_of_nodup β as (List.nodup_cons.mp hnd).2 k, List.count_replicate]
    by_cases hka : k = a
    · subst hka; simp only [List.mem_cons, true_or, ↓reduceIte, ha, add_zero, beq_self_eq_true]
    · simp only [List.mem_cons, hka, false_or, beq_iff_eq, Ne.symm hka, ↓reduceIte, zero_add]

private lemma multiIndexWord_count (β : Fin n → ℕ) (k : Fin n) :
    (multiIndexWord β).count k = β k := by
  rw [multiIndexWord_def, count_flatMap_replicate_of_nodup β _ (List.nodup_finRange n) k]
  simp [List.mem_finRange]

private lemma multiIndexWord_append_pair_perm (α : Fin n → ℕ) (j : Fin n) :
    (multiIndexWord α ++ [j, j]).Perm (multiIndexWord (α + Pi.single j 2)) := by
  rw [List.perm_iff_count]; intro k
  rw [List.count_append, multiIndexWord_count, multiIndexWord_count,
    List.count_cons, List.count_cons, List.count_nil]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, beq_iff_eq, Ne.symm hkj]

private lemma partialDeriv_schwartz_eq_exists (w : List (Fin n))
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ b : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (b : EuclideanSpace ℝ (Fin n) → ℂ) = TauCeti.coordinateDeriv w a := by
  induction w with
  | nil => exact ⟨a, by ext x; simp [TauCeti.coordinateDeriv_nil]⟩
  | cons j js ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨∂_{EuclideanSpace.single j (1 : ℝ)} b, ?_⟩
    ext x; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hb, TauCeti.coordinateDeriv_cons]

theorem integrable_partialDeriv (α : Fin n → ℕ) (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun x ↦ ‖partialDeriv α a x‖) := by
  obtain ⟨b, hb⟩ := partialDeriv_schwartz_eq_exists (multiIndexWord α) a
  rw [show (fun x ↦ ‖partialDeriv α a x‖) = fun x ↦ ‖b x‖ from
    funext fun x ↦ by rw [partialDeriv_def, hb]]
  exact b.integrable.norm

end MultiIndexLe

section QuadDiff
variable {n : ℕ}

/-- The second-order differential operator `-i * (1 / 2) * ∑ j l, B j l * ((-i) ∂_j) ((-i) ∂_l)`
as a continuous `ℂ`-linear map on `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`. -/
noncomputable def quadDiffOp (B : Matrix (Fin n) (Fin n) ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (-Complex.I * (1 / 2 : ℂ)) • ∑ j : Fin n, ∑ l : Fin n, (B j l : ℂ) •
    (((-Complex.I) • LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
        (EuclideanSpace.single j (1 : ℝ))) ∘L
      ((-Complex.I) • LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
        (EuclideanSpace.single l (1 : ℝ))))

theorem quadDiffOp_def (B : Matrix (Fin n) (Fin n) ℝ) :
    quadDiffOp B = (-Complex.I * (1 / 2 : ℂ)) • ∑ j : Fin n, ∑ l : Fin n, (B j l : ℂ) •
      (((-Complex.I) • LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
          (EuclideanSpace.single j (1 : ℝ))) ∘L
        ((-Complex.I) • LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
          (EuclideanSpace.single l (1 : ℝ)))) := rfl

theorem quadDiffOp_apply (B : Matrix (Fin n) (Fin n) ℝ)
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    quadDiffOp B a = (-Complex.I * (1 / 2 : ℂ)) • ∑ j : Fin n, ∑ l : Fin n, (B j l : ℂ) •
      ((-Complex.I) • ∂_{EuclideanSpace.single j (1 : ℝ)}
        ((-Complex.I) • ∂_{EuclideanSpace.single l (1 : ℝ)} a)) := by
  simp only [quadDiffOp_def, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    LineDeriv.lineDerivOpCLM_apply]

/-- Pointwise second-order quadratic differential operator `(i / 2) ∑ j l, B j l ∂_j ∂_l f`
using `TauCeti.coordinateDeriv`. -/
noncomputable def quadDiffFun (B : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (Complex.I * (1 / 2 : ℂ)) *
    ∑ j : Fin n, ∑ l : Fin n, (B j l : ℂ) * TauCeti.coordinateDeriv [j, l] f x

theorem quadDiffFun_def (B : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    quadDiffFun B f x = (Complex.I * (1 / 2 : ℂ)) *
      ∑ j : Fin n, ∑ l : Fin n, (B j l : ℂ) * TauCeti.coordinateDeriv [j, l] f x := rfl

theorem quadDiffFun_coe_schwartz (B : Matrix (Fin n) (Fin n) ℝ)
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    quadDiffFun B (a : EuclideanSpace ℝ (Fin n) → ℂ) =
      (quadDiffOp B a : EuclideanSpace ℝ (Fin n) → ℂ) := by
  ext x
  rw [quadDiffFun_def, quadDiffOp_apply]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  have hterm (j l : Fin n) : (B j l : ℂ) * ((-Complex.I) *
      (∂_{EuclideanSpace.single j (1 : ℝ)}
        ((-Complex.I) • ∂_{EuclideanSpace.single l (1 : ℝ)} a)) x) =
      -((B j l : ℂ) * TauCeti.coordinateDeriv [j, l]
        (a : EuclideanSpace ℝ (Fin n) → ℂ) x) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
      show ⇑((-Complex.I) • ∂_{EuclideanSpace.single l (1 : ℝ)} a) =
        (-Complex.I) • TauCeti.coordinateDeriv [l] (a : EuclideanSpace ℝ (Fin n) → ℂ) from
        funext fun y ↦ by
          simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, TauCeti.coordinateDeriv_cons],
      fderiv_const_smul (((a.smooth ⊤).coordinateDeriv [l]).differentiable (by simp) x)]
    simp only [smul_apply, smul_eq_mul, TauCeti.coordinateDeriv_cons]
    calc _ = (B j l : ℂ) * ((Complex.I * Complex.I) *
          fderiv ℝ (TauCeti.coordinateDeriv [l] ⇑a) x (EuclideanSpace.single j 1)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, mul_neg]; ring

theorem iterate_quadDiffFun_coe_schwartz (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (quadDiffFun B)^[k] (a : EuclideanSpace ℝ (Fin n) → ℂ) =
      ((quadDiffOp B)^[k] a : EuclideanSpace ℝ (Fin n) → ℂ) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      quadDiffFun_coe_schwartz, ih]

theorem quadDiffFun_congr_of_eventuallyEq (B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[𝓝 x] g) :
    quadDiffFun B f =ᶠ[𝓝 x] quadDiffFun B g := by
  have hall : ∀ᶠ y in 𝓝 x,
      ∀ j l : Fin n, TauCeti.coordinateDeriv [j, l] f y = TauCeti.coordinateDeriv [j, l] g y :=
    Filter.eventually_all.2 fun j ↦ Filter.eventually_all.2 fun l ↦ h.coordinateDeriv [j, l]
  filter_upwards [hall] with y hy
  simp only [quadDiffFun]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hy j l])

theorem iterate_quadDiffFun_congr_of_eventuallyEq (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[𝓝 x] g) :
    (quadDiffFun B)^[k] f =ᶠ[𝓝 x] (quadDiffFun B)^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact
      quadDiffFun_congr_of_eventuallyEq B ih

theorem iterate_quadDiffFun_eq_of_eventuallyEq (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[𝓝 x] g) :
    (quadDiffFun B)^[k] f x = (quadDiffFun B)^[k] g x :=
  (iterate_quadDiffFun_congr_of_eventuallyEq B k h).eq_of_nhds

end QuadDiff

section UnitaryFourierMultipliers
variable {n : ℕ}

theorem unitaryFourierInvCLM_lineDerivOp (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (m ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourierInvCLM _ (∂_{m} f) ξ =
      (-Complex.I * (⟪ξ, m⟫ : ℂ)) * unitaryFourierInvCLM _ f ξ := by
  rw [unitaryFourierInvCLM_apply, unitaryFourierInv_eq_unitaryFourier_neg,
    ← unitaryFourierCLM_apply, unitaryFourierCLM_lineDerivOp, inner_neg_left, Complex.ofReal_neg,
    unitaryFourierCLM_apply, ← unitaryFourierInv_eq_unitaryFourier_neg,
    ← unitaryFourierInvCLM_apply]; ring

private lemma inner_toEuclideanLin_eq_sum (B : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin B ξ, ξ⟫ = ∑ j : Fin n, ∑ l : Fin n, B j l * (ξ j * ξ l) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ξ j * (Matrix.mulVec B ξ.ofLp) j = ∑ l : Fin n, B j l * (ξ j * ξ l)
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem unitaryFourierInvCLM_quadDiffOp (B : Matrix (Fin n) (Fin n) ℝ)
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourierInvCLM _ (quadDiffOp B a) ξ =
      (-Complex.I * (1 / 2 : ℂ) * (⟪Matrix.toEuclideanLin B ξ, ξ⟫ : ℂ)) *
        unitaryFourierInvCLM _ a ξ := by
  rw [quadDiffOp_apply, map_smul, smul_apply, smul_eq_mul, map_sum, sum_apply]
  have hsum : ∑ j : Fin n, (unitaryFourierInvCLM (EuclideanSpace ℝ (Fin n))
        (∑ l : Fin n, (B j l : ℂ) • ((-Complex.I) • ∂_{EuclideanSpace.single j (1 : ℝ)}
          ((-Complex.I) • ∂_{EuclideanSpace.single l (1 : ℝ)} a)))) ξ =
      (⟪Matrix.toEuclideanLin B ξ, ξ⟫ : ℂ) * unitaryFourierInvCLM _ a ξ := by
    rw [inner_toEuclideanLin_eq_sum]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, sum_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
      unitaryFourierInvCLM_lineDerivOp, map_smul, smul_apply, smul_eq_mul,
      unitaryFourierInvCLM_lineDerivOp,
      show ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ = ξ j by simp [EuclideanSpace.inner_single_right],
      show ⟪ξ, EuclideanSpace.single l (1 : ℝ)⟫ = ξ l by simp [EuclideanSpace.inner_single_right]]
    calc _ = (B j l : ℂ) * (((Complex.I * Complex.I) * (Complex.I * Complex.I) *
          ((ξ j : ℂ) * (ξ l : ℂ))) * unitaryFourierInvCLM _ a ξ) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hsum]; ring

theorem unitaryFourierInvCLM_iterate_quadDiffOp (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourierInvCLM _ ((quadDiffOp B)^[k] a) ξ =
      (-Complex.I * (1 / 2 : ℂ) * (⟪Matrix.toEuclideanLin B ξ, ξ⟫ : ℂ)) ^ k *
        unitaryFourierInvCLM _ a ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', unitaryFourierInvCLM_quadDiffOp, ih, pow_succ']; ring

private lemma unitaryFourierCLM_laplacian (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourierCLM _ (Δ f) ξ = (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * unitaryFourierCLM _ f ξ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [unitaryFourierCLM_apply, unitaryFourier_eq_fourier, ← SchwartzMap.fourier_coe,
    SchwartzMap.fourier_laplacian_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le),
    mul_pow, Complex.real_smul, Complex.real_smul, unitaryFourierCLM_apply,
    unitaryFourier_eq_fourier, Complex.real_smul, SchwartzMap.fourier_coe,
    finrank_euclideanSpace_fin, ← mul_assoc, ← Complex.ofReal_mul,
    show -((2 : ℝ) ^ 2 * Real.pi ^ 2) * ((2 * Real.pi)⁻¹ * ‖ξ‖) ^ 2 = -(‖ξ‖ ^ 2) by
      field_simp [h2pi.ne']]
  push_cast; ring

private lemma unitaryFourierInvCLM_laplacian (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourierInvCLM _ (Δ f) ξ = (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * unitaryFourierInvCLM _ f ξ := by
  rw [unitaryFourierInvCLM_apply, unitaryFourierInv_eq_unitaryFourier_neg,
    ← unitaryFourierCLM_apply, unitaryFourierCLM_laplacian, norm_neg,
    unitaryFourierCLM_apply, ← unitaryFourierInv_eq_unitaryFourier_neg,
    ← unitaryFourierInvCLM_apply]

private noncomputable def idSubLapOp (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ContinuousLinearMap.id ℂ _ -
    LineDeriv.laplacianCLM ℂ (EuclideanSpace ℝ (Fin n)) 𝓢(EuclideanSpace ℝ (Fin n), ℂ)

private lemma idSubLapOp_apply (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    idSubLapOp n f = f - Δ f := by simp [idSubLapOp]

private lemma unitaryFourierInvCLM_iterate_idSubLapOp (M : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourierInvCLM _ ((idSubLapOp n)^[M] f) ξ =
      ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M * unitaryFourierInvCLM _ f ξ := by
  induction M with
  | zero => simp
  | succ M ih => rw [Function.iterate_succ_apply', idSubLapOp_apply, map_sub, sub_apply,
      unitaryFourierInvCLM_laplacian, ih]; push_cast; ring

private lemma norm_unitaryFourierInvCLM_le_integral (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖unitaryFourierInvCLM _ h ξ‖ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, ‖h x‖ := by
  rw [unitaryFourierInvCLM_apply, unitaryFourierInv_def, finrank_euclideanSpace_fin,
    Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))) (Real.rpow_nonneg (by positivity) _)
  dsimp only; rw [norm_mul, show ‖Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 by
    rw [Complex.norm_exp]; simp [Complex.mul_re], one_mul]

private lemma partialDeriv_laplacian_term (α : Fin n → ℕ) (j : Fin n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv α (∂_{EuclideanSpace.single j (1 : ℝ)}
        (∂_{EuclideanSpace.single j (1 : ℝ)} f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x =
      partialDeriv (α + Pi.single j 2) f x := by
  have h1 : ⇑(∂_{EuclideanSpace.single j (1 : ℝ)} f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) =
      TauCeti.coordinateDeriv [j] (f : EuclideanSpace ℝ (Fin n) → ℂ) := funext fun y ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, TauCeti.coordinateDeriv_cons,
      TauCeti.coordinateDeriv_nil]
  have hcoe : ⇑(∂_{EuclideanSpace.single j (1 : ℝ)}
      (∂_{EuclideanSpace.single j (1 : ℝ)} f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) =
      TauCeti.coordinateDeriv [j, j] (f : EuclideanSpace ℝ (Fin n) → ℂ) := funext fun y ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h1, TauCeti.coordinateDeriv_cons]
  rw [partialDeriv_def, partialDeriv_def, hcoe, ← TauCeti.coordinateDeriv_append,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  have hsm : ContDiff ℝ ((multiIndexWord (α + Pi.single j 2)).map
      (fun k ↦ EuclideanSpace.single k (1 : ℝ))).length
      (f : EuclideanSpace ℝ (Fin n) → ℂ) := (f.smooth ⊤).of_le (by simp)
  exact congrFun (((multiIndexWord_append_pair_perm α j).map
    (fun k ↦ EuclideanSpace.single k (1 : ℝ))).iteratedFDerivAlong_eq hsm (by simp)) x

private lemma norm_iterate_idSubLapOp_le (M : ℕ) :
    ∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)),
      ‖((idSubLapOp n ^ M) f) x‖ ≤
        ((1 + (n : ℝ)) ^ M) * ∑ α ∈ multiIndexLe n (2 * M), ‖partialDeriv α f x‖ := by
  induction M with
  | zero =>
    intro f x
    simpa [pow_zero, one_mul] using Finset.single_le_sum
      (fun α _ ↦ norm_nonneg (partialDeriv α f x))
      (by simp [mem_multiIndexLe] : (0 : Fin n → ℕ) ∈ multiIndexLe n 0)
  | succ M ih =>
    intro f x
    have hsub : (idSubLapOp n ^ (M + 1)) f = (idSubLapOp n ^ M) f -
        ∑ j : Fin n, (idSubLapOp n ^ M)
          (∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} f)) := by
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        idSubLapOp_apply, SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
      simp only [map_sub, map_sum, EuclideanSpace.basisFun_apply]
    rw [hsub, sub_apply, sum_apply]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖((idSubLapOp n ^ M) f) x‖ ≤
        (1 + (n : ℝ)) ^ M * ∑ α ∈ multiIndexLe n (2 * (M + 1)), ‖partialDeriv α f x‖ :=
      (ih f x).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (multiIndexLe_mono (by omega)) fun _ _ _ ↦ norm_nonneg _) (by positivity))
    have h2 : ‖∑ j : Fin n, ((idSubLapOp n ^ M) (∂_{EuclideanSpace.single j (1 : ℝ)}
          (∂_{EuclideanSpace.single j (1 : ℝ)} f))) x‖ ≤
        ((n : ℝ) * (1 + (n : ℝ)) ^ M) *
          ∑ α ∈ multiIndexLe n (2 * (M + 1)), ‖partialDeriv α f x‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hterm (j : Fin n) : ‖((idSubLapOp n ^ M) (∂_{EuclideanSpace.single j (1 : ℝ)}
            (∂_{EuclideanSpace.single j (1 : ℝ)} f))) x‖ ≤
          (1 + (n : ℝ)) ^ M * ∑ β ∈ multiIndexLe n (2 * (M + 1)), ‖partialDeriv β f x‖ := by
        refine (ih _ x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        simp_rw [partialDeriv_laplacian_term _ j f x]
        refine Finset.sum_le_sum_of_injOn (fun α ↦ α + Pi.single j 2)
          (fun _ _ _ _ h ↦ add_right_cancel h) (Finset.image_subset_iff.mpr fun α hα ↦ ?_)
          (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ norm_nonneg _)
        rw [mem_multiIndexLe] at hα ⊢; rw [multiIndexAbs_add, multiIndexAbs_single]; omega
      calc ∑ j : Fin n, _ ≤ ∑ _j : Fin n, (1 + (n : ℝ)) ^ M *
            ∑ β ∈ multiIndexLe n (2 * (M + 1)), ‖partialDeriv β f x‖ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ((n : ℝ) * (1 + (n : ℝ)) ^ M) * _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc _ ≤ _ := add_le_add h1 h2
      _ = (1 + (n : ℝ)) ^ (M + 1) * _ := by rw [pow_succ]; ring

private lemma integral_norm_iterate_idSubLapOp_le (M : ℕ)
    (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, ‖((idSubLapOp n)^[M] a) x‖ ≤
      (1 + (n : ℝ)) ^ M * ∑ α ∈ multiIndexLe n (2 * M), ∫ x, ‖partialDeriv α a x‖ := by
  have hpow_eq : ∀ m, (idSubLapOp n)^[m] a = (idSubLapOp n ^ m) a := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [hpow_eq M]
  refine (integral_mono ((idSubLapOp n ^ M) a).integrable.norm
    ((integrable_finsetSum _ fun α _ ↦ integrable_partialDeriv α a).const_mul _)
    (norm_iterate_idSubLapOp_le M a)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun α _ ↦ integrable_partialDeriv α a]

end UnitaryFourierMultipliers
end QuadDiffAndMultiIndex

/-! ### Asymptotic expansion for quadratic-phase oscillatory integrals -/

section QuadraticPhaseMethod

private lemma smul_matrix_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hdet : A.det ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) :
    (lam • A)⁻¹ = lam⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]

private lemma quadPhase_prefactor_scale {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} (hlam : 0 < lam) :
    (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature (lam • A) : ℂ))) /
        ((|(lam • A).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
          ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        ((lam : ℂ) ^ (-(n : ℂ) / 2)) := by
  rw [Matrix.signature_smul_of_pos hlam A, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow,
    abs_of_pos hlam, Real.mul_rpow (pow_nonneg hlam.le n) (abs_nonneg A.det),
    ← Real.rpow_natCast lam n, ← Real.rpow_mul hlam.le]
  have hpow : (((lam ^ ((n : ℝ) * (1 / 2 : ℝ)) : ℝ) : ℂ))⁻¹ = (lam : ℂ) ^ (-(n : ℂ) / 2) := by
    have hr : (lam ^ ((n : ℝ) * (1 / 2 : ℝ)))⁻¹ = lam ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_neg hlam.le]
      congr 1
      ring
    rw [← Complex.ofReal_inv, hr, Complex.ofReal_cpow hlam.le]
    push_cast
    rfl
  push_cast
  rw [div_eq_mul_inv, mul_inv, mul_comm ((lam ^ ((n : ℝ) * (1 / 2 : ℝ)) : ℝ) : ℂ)⁻¹,
    ← mul_assoc, hpow]
  ring

private lemma iteratedDeriv_cexp_const_mul (q : ℂ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ Complex.exp ((s : ℂ) * q)) t =
      q ^ k * Complex.exp ((t : ℂ) * q) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hfun : deriv (fun s : ℝ ↦ Complex.exp ((s : ℂ) * q)) =
        fun s : ℝ ↦ q * Complex.exp ((s : ℂ) * q) := by
      ext s
      have hd : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * q) q s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const q
      simpa [mul_comm] using hd.cexp.deriv
    rw [hfun]
    have hconst : (fun s : ℝ ↦ q * Complex.exp ((s : ℂ) * q)) =
        q • fun s : ℝ ↦ Complex.exp ((s : ℂ) * q) := rfl
    have hsm : ContDiffAt ℝ k (fun s : ℝ ↦ Complex.exp ((s : ℂ) * q)) t :=
      ((Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).of_le
        (by exact_mod_cast le_top)).contDiffAt
    rw [hconst, iteratedDeriv_const_smul hsm, smul_eq_mul, ih t, pow_succ]
    ring

private lemma taylor_cexp_rem_bound {q : ℂ} (hq : q.re = 0) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ‖Complex.exp ((t : ℂ) * q) -
        ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ * (t : ℂ) ^ k * q ^ k‖ ≤
      (Nat.factorial N : ℝ)⁻¹ * t ^ N * ‖q‖ ^ N := by
  cases N with
  | zero => simp [Complex.norm_exp, Complex.mul_re, hq]
  | succ n' =>
    let F : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * q)
    have hF_smooth : ContDiff ℝ ∞ F :=
      Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
    have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := n') (x := (0 : ℝ))
      (y := t) (f := F) fun s _ ↦ (hF_smooth.of_le (by exact_mod_cast le_top)).contDiffAt
    have hsum_t : ∑ k ∈ Finset.range (n' + 1),
        (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k F 0 (fun _ ↦ t) =
        ∑ k ∈ Finset.range (n' + 1), ((Nat.factorial k : ℝ) : ℂ)⁻¹ * (t : ℂ) ^ k * q ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_cexp_const_mul,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]; ring
    rw [show F (0 + t) = Complex.exp ((t : ℂ) * q) by simp [F], hsum_t] at hTaylor
    rw [show Complex.exp ((t : ℂ) * q) -
          ∑ k ∈ Finset.range (n' + 1), ((Nat.factorial k : ℝ) : ℂ)⁻¹ * (t : ℂ) ^ k * q ^ k =
        (Nat.factorial n' : ℝ)⁻¹ • ∫ s in (0 : ℝ)..1, (1 - s) ^ n' •
          iteratedFDeriv ℝ (n' + 1) F (0 + s • t) (fun _ ↦ t) by rw [hTaylor, add_sub_cancel_left],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hcont : Continuous (fun s : ℝ ↦ (1 - s) ^ n' •
        iteratedFDeriv ℝ (n' + 1) F (0 + s • t) (fun _ ↦ t)) := by
      have heq : (fun s : ℝ ↦ (1 - s) ^ n' •
          iteratedFDeriv ℝ (n' + 1) F (0 + s • t) (fun _ ↦ t)) =
          fun s : ℝ ↦ ((1 - s) ^ n' * t ^ (n' + 1)) •
            (q ^ (n' + 1) * Complex.exp (((s * t : ℝ) : ℂ) * q)) := by
        ext s; rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_cexp_const_mul,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_add, smul_eq_mul, smul_smul]
      rw [heq]; fun_prop
    have hpt (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        ‖(1 - s) ^ n' • iteratedFDeriv ℝ (n' + 1) F (0 + s • t) (fun _ ↦ t)‖ ≤
          (1 - s) ^ n' * (t ^ (n' + 1) * ‖q‖ ^ (n' + 1)) := by
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_cexp_const_mul,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_add, smul_eq_mul,
        Complex.real_smul, Complex.real_smul]
      simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _),
        Real.norm_of_nonneg (pow_nonneg ht.le _),
        show ‖Complex.exp (((s * t : ℝ) : ℂ) * q)‖ = 1 by
          rw [Complex.norm_exp]; simp [Complex.mul_re, hq], mul_one, le_rfl]
    have hint_norm : ‖∫ s in (0 : ℝ)..1, (1 - s) ^ n' •
          iteratedFDeriv ℝ (n' + 1) F (0 + s • t) (fun _ ↦ t)‖ ≤
        (n' + 1 : ℝ)⁻¹ * (t ^ (n' + 1) * ‖q‖ ^ (n' + 1)) := by
      have hb := intervalIntegral.norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
        (f := fun s : ℝ ↦ (1 - s) ^ n' • iteratedFDeriv ℝ (n' + 1) F (0 + s • t) (fun _ ↦ t))
        (a := (0 : ℝ)) (b := 1) zero_le_one
      have hm : (∫ s in (0 : ℝ)..1,
            ‖(1 - s) ^ n' • iteratedFDeriv ℝ (n' + 1) F (0 + s • t) (fun _ ↦ t)‖) ≤
          ∫ s in (0 : ℝ)..1, (1 - s) ^ n' * (t ^ (n' + 1) * ‖q‖ ^ (n' + 1)) :=
        intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) zero_le_one
          (hcont.norm.intervalIntegrable 0 1)
          ((((continuous_const.sub continuous_id).pow n').mul continuous_const).intervalIntegrable
            0 1) hpt
      refine (hb.trans hm).trans_eq ?_
      rw [intervalIntegral.integral_mul_const,
        show ∫ s in (0 : ℝ)..1, (1 - s) ^ n' = (n' + 1 : ℝ)⁻¹ by
          rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n') 1, sub_zero, sub_self,
            integral_pow, zero_pow (Nat.succ_ne_zero n'), one_pow, sub_zero, one_div]]
    have hfac : (Nat.factorial n' : ℝ)⁻¹ * (n' + 1 : ℝ)⁻¹ = (Nat.factorial (n' + 1) : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, mul_comm]
    calc _ ≤ (Nat.factorial n' : ℝ)⁻¹ * ((n' + 1 : ℝ)⁻¹ * (t ^ (n' + 1) * ‖q‖ ^ (n' + 1))) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = _ := by rw [← mul_assoc, hfac]; ring

private lemma hasTemperateGrowth_inner_toEuclideanLin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      -Complex.I * (1 / 2 : ℂ) * (⟪Matrix.toEuclideanLin B ξ, ξ⟫ : ℂ)).HasTemperateGrowth := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (innerSL ℝ).comp (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hq_fderiv (ξ : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (fun ξ ↦ L ξ ξ) (L ξ + L.flip ξ) ξ := by
    have h1 := (L.hasFDerivAt (x := ξ)).clm_apply (hasFDerivAt_id ξ)
    have h2 : L ξ ∘L ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + L.flip ξ =
        L ξ + L.flip ξ := by ext h; simp
    exact h2 ▸ h1
  have hq_tg : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ L ξ ξ).HasTemperateGrowth :=
    Function.HasTemperateGrowth.of_fderiv (k := 2) (C := ‖L‖)
      (by rw [show fderiv ℝ (fun ξ ↦ L ξ ξ) = fun ξ ↦ (L + L.flip) ξ from
          funext fun ξ ↦ (hq_fderiv ξ).fderiv]; exact (L + L.flip).hasTemperateGrowth)
      (fun ξ ↦ (hq_fderiv ξ).differentiableAt) fun ξ ↦ by
        calc ‖L ξ ξ‖ ≤ ‖L‖ * ‖ξ‖ * ‖ξ‖ := L.le_opNorm₂ ξ ξ
          _ = ‖L‖ * ‖ξ‖ ^ 2 := by ring
          _ ≤ ‖L‖ * (1 + ‖ξ‖) ^ 2 := by gcongr; linarith [norm_nonneg ξ]
  exact (Function.HasTemperateGrowth.const (-Complex.I * (1 / 2 : ℂ))).mul
    (Complex.ofRealCLM.hasTemperateGrowth.comp hq_tg)

private lemma integral_quadPoly_mul_unitaryFourierInv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ ξ : EuclideanSpace ℝ (Fin n),
        (-Complex.I * (1 / 2 : ℂ) * (⟪Matrix.toEuclideanLin B ξ, ξ⟫ : ℂ)) ^ k *
          unitaryFourierInvCLM _ a ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (quadDiffOp B)^[k] a 0 := by
  have hinv := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ f 0)
    (unitaryFourierCLM_unitaryFourierInvCLM ((quadDiffOp B)^[k] a))
  rw [unitaryFourierCLM_apply, unitaryFourier_euclideanSpace_apply] at hinv
  have h0 : ∫ ξ : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (⟪ξ, 0⟫ : ℂ)) *
        unitaryFourierInvCLM (EuclideanSpace ℝ (Fin n)) ((quadDiffOp B)^[k] a) ξ =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (-Complex.I * (1 / 2 : ℂ) * (⟪Matrix.toEuclideanLin B ξ, ξ⟫ : ℂ)) ^ k *
          unitaryFourierInvCLM _ a ξ :=
    integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        unitaryFourierInvCLM_iterate_quadDiffOp])
  rw [h0, Complex.real_smul] at hinv
  have hcancel : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by
      rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
        Real.rpow_zero] : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1)
  calc _ = (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * _) := by rw [← mul_assoc, hcancel, one_mul]
    _ = _ := by rw [hinv]

private lemma integrable_pow_neg_one_add_norm_sq_nat (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-(n : ℝ))) := by
  have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
    (r := 2 * (n : ℝ)) (by rw [finrank_euclideanSpace_fin]; linarith)).congr
    (Eventually.of_forall fun ξ ↦ by rw [show -(2 * (n : ℝ)) / 2 = -(n : ℝ) by ring])

private lemma integral_pow_neg_one_add_norm_sq_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < ∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (-(n : ℝ)) := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity)
    (integrable_pow_neg_one_add_norm_sq_nat n hn),
    show Function.support (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-(n : ℝ))) =
      Set.univ from Set.ext fun ξ ↦ ⟨fun _ ↦ trivial, fun _ ↦
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ‖ξ‖ ^ 2) (-(n : ℝ))).ne'⟩]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Sharp asymptotic expansion for oscillatory integrals with non-degenerate quadratic phase
`(1 / 2) * ⟨A x, x⟩` on `ℝⁿ`, with a constant `C > 0` independent of `A`, `a`, and `λ` and the
sharp matrix factor `‖A⁻¹‖^N / |det A|^{1/2}`. -/
theorem prop_quadratic_phase_sharp (n N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Matrix (Fin n) (Fin n) ℝ),
      A.IsSymm → A.det ≠ 0 → ∀ (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (lam : ℝ),
        1 ≤ lam →
        ‖(∫ x : EuclideanSpace ℝ (Fin n),
            Complex.exp (Complex.I * (1 / 2 : ℂ) * (lam : ℂ) *
              (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) * a x) -
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
              ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
              ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2))‖ ≤
          (2 * Real.pi) ^ ((n : ℝ) / 2) *
            (C * ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ ^ N /
              |A.det| ^ (1 / 2 : ℝ)) *
            (Nat.factorial N : ℝ)⁻¹ *
            (∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α a x‖) *
            lam ^ (-(N : ℝ) - (n : ℝ) / 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let I₀ : ℝ := if hn : 1 ≤ n then ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-(n : ℝ)) else 1
  have hI₀ : 0 < I₀ := by
    dsimp only [I₀]; split_ifs with hn
    · exact integral_pow_neg_one_add_norm_sq_pos n hn
    · exact one_pos
  let C : ℝ := (2 * Real.pi) ^ (-(n : ℝ)) * (1 + (n : ℝ)) ^ (N + n) * I₀
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun A hA hdet a lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hlamA_symm : (lam • A).IsSymm := by ext i j; simp [Matrix.IsSymm.apply hA]
  have hlamA_det : (lam • A).det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hlam_pos.ne') hdet
  let g : 𝓢(E, ℂ) := unitaryFourierInvCLM E a
  have hquad_cov := integral_unitaryFourier_mul_quadExp hlamA_symm hlamA_det g
  have hLHS_eq : (∫ x : E, Complex.exp (Complex.I * (1 / 2 : ℂ) * (lam : ℂ) *
        (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) * a x) =
      ∫ x : E, unitaryFourierCLM E g x * quadExp (lam • A) x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [unitaryFourierCLM_unitaryFourierInvCLM a, quadExp_def, map_smul,
      LinearMap.smul_apply, real_inner_smul_left, mul_comm (a x)]
    simp only [Complex.ofReal_mul]; ring_nf
  have hinv_lamA : -(lam • A)⁻¹ = (-lam⁻¹) • A⁻¹ := by
    rw [smul_matrix_inv hdet hlam_pos.ne', neg_smul]
  rw [hLHS_eq, hquad_cov, quadPhase_prefactor_scale (n := n) (A := A) hlam_pos]
  let q : E → ℂ := fun ξ ↦ -Complex.I * (1 / 2 : ℂ) * (⟪Matrix.toEuclideanLin A⁻¹ ξ, ξ⟫ : ℂ)
  have hq_quadExp (ξ : E) : quadExp (-(lam • A)⁻¹) ξ = Complex.exp ((lam⁻¹ : ℂ) * q ξ) := by
    rw [quadExp_def, hinv_lamA, map_smul, LinearMap.smul_apply, real_inner_smul_left]
    push_cast; dsimp only [q]; ring_nf
  have hq_norm (ξ : E) :
      ‖q ξ‖ ≤ (1 / 2 : ℝ) * ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ * ‖ξ‖ ^ 2 := by
    dsimp only [q]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc (1 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |⟪Matrix.toEuclideanLin A⁻¹ ξ, ξ⟫| ≤ ‖Matrix.toEuclideanLin A⁻¹ ξ‖ * ‖ξ‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ * ‖ξ‖) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right
            ((Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap.le_opNorm ξ) (norm_nonneg ξ)
      _ = _ := by ring
  have hrem_bd :
      ‖(∫ ξ : E, g ξ * quadExp (-(lam • A)⁻¹) ξ) -
        (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
            ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ)))‖ ≤
        (2 * Real.pi) ^ ((n : ℝ) / 2) *
          (C * ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ ^ N) *
          (Nat.factorial N : ℝ)⁻¹ *
          (∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α a x‖) *
          lam ^ (-(N : ℝ)) := by
    have hsum_id : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
            ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ))) =
        ∑ k ∈ Finset.range N,
          ∫ ξ : E, g ξ * (((Nat.factorial k : ℝ) : ℂ)⁻¹ * (lam⁻¹ : ℂ) ^ k * q ξ ^ k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (fun ξ : E ↦ g ξ * (((Nat.factorial k : ℝ) : ℂ)⁻¹ * (lam⁻¹ : ℂ) ^ k * q ξ ^ k)) =
          fun ξ : E ↦ (((Nat.factorial k : ℝ) : ℂ)⁻¹ * (lam⁻¹ : ℂ) ^ k) * (q ξ ^ k * g ξ) from
          funext fun _ ↦ by ring, integral_const_mul,
        integral_quadPoly_mul_unitaryFourierInv A⁻¹ k a,
        show (lam : ℂ) ^ (-(k : ℂ)) = (lam⁻¹ : ℂ) ^ k by
          rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]]; ring
    have hterm_int (k : ℕ) : Integrable (fun ξ : E ↦ g ξ *
        (((Nat.factorial k : ℝ) : ℂ)⁻¹ * (lam⁻¹ : ℂ) ^ k * q ξ ^ k)) := by
      have htg : ((fun ξ : E ↦ q ξ) ^ k).HasTemperateGrowth :=
        (hasTemperateGrowth_inner_toEuclideanLin A⁻¹).pow k
      have hq_int : Integrable (fun ξ : E ↦ g ξ * q ξ ^ k) :=
        ((SchwartzMap.smulLeftCLM ℂ ((fun ξ : E ↦ q ξ) ^ k) g).integrable).congr
          (Eventually.of_forall fun ξ ↦ by
            change (SchwartzMap.smulLeftCLM ℂ ((fun ξ : E ↦ q ξ) ^ k) g) ξ = g ξ * q ξ ^ k
            rw [SchwartzMap.smulLeftCLM_apply_apply htg, Pi.pow_apply, smul_eq_mul, mul_comm])
      simpa only [mul_left_comm] using
        hq_int.const_mul (((Nat.factorial k : ℝ) : ℂ)⁻¹ * (lam⁻¹ : ℂ) ^ k)
    have hquad_int : Integrable (fun ξ : E ↦ g ξ * quadExp (-(lam • A)⁻¹) ξ) :=
      g.integrable.norm.mono
        (g.continuous.mul (hasTemperateGrowth_quadExp _).1.continuous).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by simp [norm_quadExp])
    have hnorm_le_int : ‖(∫ ξ : E, g ξ * quadExp (-(lam • A)⁻¹) ξ) -
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
              ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ)))‖ ≤
        (Nat.factorial N : ℝ)⁻¹ * lam⁻¹ ^ N *
          ((1 / 2 : ℝ) * ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖) ^ N *
          ∫ ξ : E, (‖ξ‖ ^ 2) ^ N * ‖g ξ‖ := by
      rw [hsum_id, ← integral_finsetSum _ fun k _ ↦ hterm_int k,
        ← integral_sub hquad_int (integrable_finsetSum _ fun k _ ↦ hterm_int k)]
      refine (norm_integral_le_of_norm_le (by simpa [pow_mul] using
          (g.integrable_pow_mul volume (2 * N)).const_mul ((Nat.factorial N : ℝ)⁻¹ * lam⁻¹ ^ N *
            ((1 / 2 : ℝ) * ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖) ^ N))
        (Eventually.of_forall fun ξ ↦ ?_)).trans_eq (integral_const_mul _ _)
      rw [← Finset.mul_sum, ← mul_sub, norm_mul, hq_quadExp, ← Complex.ofReal_inv]
      have hre : (q ξ).re = 0 := by simp [q, Complex.mul_re]
      calc _ ≤ ‖g ξ‖ * ((Nat.factorial N : ℝ)⁻¹ * (lam⁻¹) ^ N * ‖q ξ‖ ^ N) :=
            mul_le_mul_of_nonneg_left
              (taylor_cexp_rem_bound hre (inv_pos.mpr hlam_pos) N) (norm_nonneg _)
        _ ≤ ‖g ξ‖ * ((Nat.factorial N : ℝ)⁻¹ * (lam⁻¹) ^ N *
              ((1 / 2 : ℝ) * ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ *
                ‖ξ‖ ^ 2) ^ N) := by gcongr; exact hq_norm ξ
        _ = _ := by rw [mul_pow]; ring
    have htail_bd : ∫ ξ : E, (‖ξ‖ ^ 2) ^ N * ‖g ξ‖ ≤ (2 * Real.pi) ^ ((n : ℝ) / 2) * C *
        ∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α a x‖ := by
      have hg_bd (ξ : E) : (1 + ‖ξ‖ ^ 2) ^ (N + n) * ‖g ξ‖ ≤
          (2 * Real.pi) ^ (-(n : ℝ) / 2) * (1 + (n : ℝ)) ^ (N + n) *
            ∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α a x‖ := by
        have h1 := congrArg norm (unitaryFourierInvCLM_iterate_idSubLapOp (N + n) a ξ)
        rw [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)] at h1
        rw [← h1]; exact (norm_unitaryFourierInvCLM_le_integral _ ξ).trans
          ((mul_le_mul_of_nonneg_left (integral_norm_iterate_idSubLapOp_le (N + n) a)
            (by positivity)).trans_eq (by ring))
      by_cases hn0 : n = 0
      · subst hn0; have hξ0 : ∀ ξ : E, ξ = 0 := fun ξ ↦ Subsingleton.elim ξ 0
        cases N with
        | zero =>
          have hvol : (volume : Measure E) Set.univ = 1 := by
            rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
              MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ]
            change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
            rw [Measure.pi_univ]; simp
          rw [show ∫ ξ : E, (‖ξ‖ ^ 2) ^ 0 * ‖g ξ‖ = ‖g 0‖ by
            simp_rw [pow_zero, one_mul, hξ0]; rw [integral_const, smul_eq_mul,
              show (volume : Measure E).real Set.univ = 1 by simp [Measure.real, hvol], one_mul]]
          have h0 := hg_bd 0
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
            Nat.cast_zero, pow_zero, one_mul, neg_zero, zero_div, Real.rpow_zero, mul_zero] at h0 ⊢
          simpa [C, I₀] using h0
        | succ n' =>
          rw [integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ by simp [hξ0 ξ])]
          exact mul_nonneg (mul_nonneg (by positivity) hC.le)
            (Finset.sum_nonneg fun α _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        let K₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * (1 + (n : ℝ)) ^ (N + n) *
          ∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α a x‖
        have hpt_maj (ξ : E) : (‖ξ‖ ^ 2) ^ N * ‖g ξ‖ ≤ K₀ * (1 + ‖ξ‖ ^ 2) ^ (-(n : ℝ)) := by
          have hsplit : (1 + ‖ξ‖ ^ 2) ^ N =
              (1 + ‖ξ‖ ^ 2) ^ (-(n : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (N + n) := by
            rw [← Real.rpow_natCast (1 + ‖ξ‖ ^ 2) N,
              ← Real.rpow_natCast (1 + ‖ξ‖ ^ 2) (N + n), ← Real.rpow_add (by positivity)]
            congr 1; push_cast; ring
          calc _ ≤ (1 + ‖ξ‖ ^ 2) ^ N * ‖g ξ‖ := mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (sq_nonneg _) (by linarith) N) (norm_nonneg _)
            _ = (1 + ‖ξ‖ ^ 2) ^ (-(n : ℝ)) * ((1 + ‖ξ‖ ^ 2) ^ (N + n) * ‖g ξ‖) := by
                rw [hsplit, mul_assoc]
            _ ≤ (1 + ‖ξ‖ ^ 2) ^ (-(n : ℝ)) * K₀ := mul_le_mul_of_nonneg_left (hg_bd ξ)
                (by positivity)
            _ = _ := mul_comm _ _
        refine (integral_mono (((integrable_pow_neg_one_add_norm_sq_nat n hn1).const_mul K₀).mono'
            (by fun_prop) (Eventually.of_forall fun ξ ↦ by
              rw [Real.norm_of_nonneg (by positivity)]; exact hpt_maj ξ))
          ((integrable_pow_neg_one_add_norm_sq_nat n hn1).const_mul K₀) hpt_maj).trans_eq ?_
        dsimp only [K₀, C]
        rw [integral_const_mul, ← (by simp [I₀, hn1] : I₀ = ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-(n : ℝ))),
          show (2 * Real.pi) ^ (-(n : ℝ) / 2) =
            (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ)) by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring]; ring
    have hhalf_le : ((1 / 2 : ℝ) * ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖) ^ N ≤
        ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ ^ N := by
      rw [mul_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) N)
        (pow_le_one₀ (by positivity) (by norm_num))
    calc _ ≤ (Nat.factorial N : ℝ)⁻¹ * lam⁻¹ ^ N *
            ((1 / 2 : ℝ) * ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖) ^ N *
            ∫ ξ : E, (‖ξ‖ ^ 2) ^ N * ‖g ξ‖ := hnorm_le_int
      _ ≤ (Nat.factorial N : ℝ)⁻¹ * lam ^ (-(N : ℝ)) *
            ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ ^ N *
            ((2 * Real.pi) ^ ((n : ℝ) / 2) * C *
              ∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α a x‖) := by
          rw [show lam⁻¹ ^ N = lam ^ (-(N : ℝ)) by
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hlam_pos.le]]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hhalf_le (by positivity))
            htail_bd (integral_nonneg fun _ ↦ by positivity) (by positivity)
      _ = _ := by ring
  have hpre_norm : ‖(Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
          ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * ((lam : ℂ) ^ (-(n : ℂ) / 2))‖ =
        |A.det| ^ (-(1 / 2 : ℝ)) * lam ^ (-(n : ℝ) / 2) := by
    have hexp1 : ‖Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hlam_cpow : ‖(lam : ℂ) ^ (-(n : ℂ) / 2)‖ = lam ^ (-(n : ℝ) / 2) := by
      rw [show -(n : ℂ) / 2 = ((-(n : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hlam_pos.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
    rw [norm_mul, norm_div, hexp1, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      one_div, ← Real.rpow_neg (abs_nonneg _), hlam_cpow]
  have hsum_lam : ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
          ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2)) =
        (lam : ℂ) ^ (-(n : ℂ) / 2) *
          ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
            ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2) =
        (lam : ℂ) ^ (-(n : ℂ) / 2) * (lam : ℂ) ^ (-(k : ℂ)) by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlam_pos.ne')]; congr 1; ring]; ring
  rw [show (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
          ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * ((lam : ℂ) ^ (-(n : ℂ) / 2)) *
        (∫ ξ : E, g ξ * quadExp (-(lam • A)⁻¹) ξ) -
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
          ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
          ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2)) =
      ((Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
          ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * ((lam : ℂ) ^ (-(n : ℂ) / 2))) *
        ((∫ ξ : E, g ξ * quadExp (-(lam • A)⁻¹) ξ) -
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
              ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ)))) by
    rw [hsum_lam]; ring, norm_mul, hpre_norm]
  calc (|A.det| ^ (-(1 / 2 : ℝ)) * lam ^ (-(n : ℝ) / 2)) * _
      ≤ (|A.det| ^ (-(1 / 2 : ℝ)) * lam ^ (-(n : ℝ) / 2)) * _ :=
        mul_le_mul_of_nonneg_left hrem_bd (by positivity)
    _ = _ := by
        rw [Real.rpow_neg (abs_nonneg _), ← div_eq_mul_inv,
          show -(N : ℝ) - (n : ℝ) / 2 = -(n : ℝ) / 2 + -(N : ℝ) by ring,
          Real.rpow_add hlam_pos]; ring

/-- Asymptotic expansion for oscillatory integrals with non-degenerate quadratic phase
`(1 / 2) * ⟨A x, x⟩` on `ℝⁿ`, for a fixed nonsingular symmetric matrix `A` and each `N : ℕ`. -/
theorem prop_quadratic_phase {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (lam : ℝ), 1 ≤ lam →
      ‖(∫ x : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.I * (1 / 2 : ℂ) * (lam : ℂ) *
            (⟪Matrix.toEuclideanLin A x, x⟫ : ℂ)) * a x) -
        (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (Real.pi / 4 * (Matrix.signature A : ℂ))) /
            ((|A.det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
            ((quadDiffOp A⁻¹)^[k] a 0) * ((lam : ℂ) ^ (-(k : ℂ) - (n : ℂ) / 2))‖ ≤
        (2 * Real.pi) ^ ((n : ℝ) / 2) * (C / |A.det| ^ ((N : ℝ) + 1 / 2 : ℝ)) *
          (Nat.factorial N : ℝ)⁻¹ *
          (∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α a x‖) *
          lam ^ (-(N : ℝ) - (n : ℝ) / 2) := by
  obtain ⟨C₀, hC₀, hbd⟩ := prop_quadratic_phase_sharp n N
  let M : ℝ := max ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdet_pos : 0 < |A.det| := abs_pos.mpr hdet
  refine ⟨C₀ * (M * |A.det|) ^ N, by positivity, fun a lam hlam ↦ ?_⟩
  refine (hbd A hA hdet a lam hlam).trans ?_
  have hpre : C₀ * ‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ ^ N / |A.det| ^ (1 / 2 : ℝ) ≤
      C₀ * (M * |A.det|) ^ N / |A.det| ^ ((N : ℝ) + 1 / 2 : ℝ) := by
    rw [Real.rpow_add hdet_pos, Real.rpow_natCast, mul_pow, mul_comm (|A.det| ^ N), ← mul_assoc C₀,
      mul_div_mul_right _ _ (pow_ne_zero N hdet_pos.ne')]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) N) hC₀.le) (by positivity)
  have hsum_nn : 0 ≤ ∑ α ∈ multiIndexLe n (2 * (N + n)), ∫ x, ‖partialDeriv α a x‖ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  gcongr

end QuadraticPhaseMethod

end Papers.arxiv_2005_12754
