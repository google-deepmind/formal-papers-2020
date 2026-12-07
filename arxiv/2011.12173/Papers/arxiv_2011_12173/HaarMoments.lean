module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Stilck França, Raul Garcia-Patron,
   "A game of quantum advantage: linking verification and simulation", arXiv:2011.12173v1,
   https://arxiv.org/abs/2011.12173, DOI: https://doi.org/10.22331/q-2022-06-30-753. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Papers.arxiv_2011_12173.Preliminaries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar Probability Measure and Second/Fourth Moments on `U(2^n)`

This module defines the computational-basis output distribution `circuitOutputDist U` and the
normalized Haar probability measure `unitaryHaarMeasure n` on `U(2^n)`, and proves the exact
second and fourth Haar moments used in Appendix A of Daniel Stilck França and Raul Garcia-Patron,
*A game of quantum advantage: linking verification and simulation* (`arXiv:2011.12173v1`,
`main.tex` L512, L1022):

## Main definitions

* `Papers.arxiv_2011_12173.circuitOutputDist`: computational-basis output distribution
  `ν_U(x) = |⟨x | U | 0^n⟩|²` (`main.tex` L512).
* `Papers.arxiv_2011_12173.unitaryHaarMeasure`: normalized Haar probability measure `μ_G`
  on the compact unitary group `U(2^n)`.

## Main results

* `haar_second_moment`, `haar_fourth_moment`: exact Haar moments
  `𝔼[|⟨x|U|0⟩|²] = 2⁻ⁿ` and `𝔼[|⟨x|U|0⟩|⁴] = 2 / (2^n (2^n + 1))` (`main.tex` L1022).
-/

public section

namespace Papers.arxiv_2011_12173

open Finset Matrix MeasureTheory Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ComplexOrder

/-! ### Output distribution of a unitary circuit -/

/-- The all-zero computational basis string `0^n ∈ {0, 1}^n`. -/
@[expose] def zeroBitString (n : ℕ) : BitString n := fun _ ↦ false

/-- Every coordinate of `zeroBitString n` is `false`. -/
theorem zeroBitString_apply (n : ℕ) (i : Fin n) : zeroBitString n i = false :=
  rfl

/-- Column norm identity for any unitary matrix on `{0, 1}^n`:
`∑ x, ‖U x y‖² = 1`. -/
theorem unitary_sum_sq_norm_col {n : ℕ} (U : Matrix.unitaryGroup (BitString n) ℂ)
    (y : BitString n) :
    ∑ x : BitString n, ‖(U : Matrix (BitString n) (BitString n) ℂ) x y‖ ^ 2 = 1 := by
  have hU : (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
      (U : Matrix (BitString n) (BitString n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  have hdiag := congrFun (congrFun hU y) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hc : (star ((U : Matrix (BitString n) (BitString n) ℂ) x y) *
      (U : Matrix (BitString n) (BitString n) ℂ) x y).re =
      ‖(U : Matrix (BitString n) (BitString n) ℂ) x y‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact hc.symm

/-- Computational-basis output distribution `ν_U(x) = |⟨x | U | 0^n⟩|²` of a unitary `U`
(`main.tex` L512). -/
noncomputable def circuitOutputDist {n : ℕ} (U : Matrix.unitaryGroup (BitString n) ℂ) :
    PMF (BitString n) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (‖(U : Matrix (BitString n) (BitString n) ℂ) x
      (zeroBitString n)‖ ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ sq_nonneg _),
      unitary_sum_sq_norm_col U (zeroBitString n), ENNReal.ofReal_one])

/-- Pointwise real probability of `circuitOutputDist U`. -/
theorem circuitOutputDist_toReal {n : ℕ} (U : Matrix.unitaryGroup (BitString n) ℂ)
    (x : BitString n) :
    (circuitOutputDist U x).toReal =
      ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 := by
  rw [circuitOutputDist, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

/-! ### Haar probability measure on `U(2^n)` and exact 2nd/4th moments -/

/-- The whole compact unitary group `U(2^n)` as a `PositiveCompacts` set. -/
noncomputable def unitaryPositiveCompacts (n : ℕ) :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (BitString n) ℂ) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Normalized Haar probability measure `μ_G` on the compact unitary group `U(2^n)`. -/
noncomputable def unitaryHaarMeasure (n : ℕ) :
    Measure (Matrix.unitaryGroup (BitString n) ℂ) :=
  Measure.haarMeasure (unitaryPositiveCompacts n)

/-- `unitaryHaarMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_unitaryHaarMeasure (n : ℕ) :
    IsProbabilityMeasure (unitaryHaarMeasure n) :=
  ⟨by
    change Measure.haarMeasure (unitaryPositiveCompacts n) (unitaryPositiveCompacts n) = 1
    exact Measure.haarMeasure_self⟩

/-- `unitaryHaarMeasure n` is left-invariant under multiplication. -/
theorem isMulLeftInvariant_unitaryHaarMeasure (n : ℕ) :
    Measure.IsMulLeftInvariant (unitaryHaarMeasure n) :=
  Measure.isMulLeftInvariant_haarMeasure (unitaryPositiveCompacts n)

/-- Continuity of the `(x, y)` matrix entry on `U(2^n)`. -/
theorem continuous_unitary_entry {n : ℕ} (x y : BitString n) :
    Continuous (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
      (U : Matrix (BitString n) (BitString n) ℂ) x y) :=
  (continuous_apply y).comp ((continuous_apply x).comp continuous_subtype_val)

/-- Permutation matrix `P_σ ∈ U(2^n)` acting on rows by `(P_σ * U) i j = U (σ i) j`. -/
private def permUnitary {n : ℕ} (σ : Equiv.Perm (BitString n)) :
    Matrix.unitaryGroup (BitString n) ℂ :=
  ⟨Matrix.of fun i j ↦ if j = σ i then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, σ.injective.ne hij]⟩

private theorem permUnitary_mul_apply {n : ℕ} (σ : Equiv.Perm (BitString n))
    (U : Matrix.unitaryGroup (BitString n) ℂ) (i j : BitString n) :
    ((permUnitary σ * U : Matrix.unitaryGroup (BitString n) ℂ) :
      Matrix (BitString n) (BitString n) ℂ) i j =
      (U : Matrix (BitString n) (BitString n) ℂ) (σ i) j := by
  change ((permUnitary σ : Matrix (BitString n) (BitString n) ℂ) *
    (U : Matrix (BitString n) (BitString n) ℂ)) i j = _
  simp [permUnitary, Matrix.mul_apply]

/-- Diagonal phase unitary multiplying row `y` by `c` (`‖c‖ = 1`) and fixing all other rows. -/
private def phaseUnitary {n : ℕ} (y : BitString n) (c : ℂ) (hc : c * star c = 1) :
    Matrix.unitaryGroup (BitString n) ℂ :=
  ⟨Matrix.diagonal (fun i ↦ if i = y then c else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hiy : i = y
      · simp only [hiy, ↓reduceIte, Pi.star_apply, hc]
      · simp [hiy]
    · simp [hij]⟩

private theorem phaseUnitary_mul_apply {n : ℕ} (y : BitString n) (c : ℂ) (hc : c * star c = 1)
    (U : Matrix.unitaryGroup (BitString n) ℂ) (i j : BitString n) :
    ((phaseUnitary y c hc * U : Matrix.unitaryGroup (BitString n) ℂ) :
      Matrix (BitString n) (BitString n) ℂ) i j =
      (if i = y then c else 1) * (U : Matrix (BitString n) (BitString n) ℂ) i j := by
  change (Matrix.diagonal (fun k ↦ if k = y then c else 1) *
    (U : Matrix (BitString n) (BitString n) ℂ)) i j = _
  simp [Matrix.diagonal_mul]

/-- Unitary acting as a `2 × 2` Hadamard gate on coordinates `{x, y}` (`x ≠ y`) and as the
identity on all other coordinates. -/
private noncomputable def hadamardTwoUnitary {n : ℕ} {x y : BitString n} (hxy : x ≠ y) :
    Matrix.unitaryGroup (BitString n) ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  ⟨Matrix.of fun i j ↦
      if i = x ∧ j = x then s
      else if i = x ∧ j = y then s
      else if i = y ∧ j = x then s
      else if i = y ∧ j = y then -s
      else if i = j then 1
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs2 : s * s = (2 : ℂ)⁻¹ := by
      have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      dsimp only [s]
      rw [← Complex.ofReal_mul, hr]
      norm_num
    have hsstar : star s = s := Complex.conj_ofReal _
    have hsum_xy (i₀ : BitString n) (hi₀ : i₀ = x ∨ i₀ = y) (j : BitString n) :
        ∑ k : BitString n,
          (if i₀ = x ∧ k = x then s else if i₀ = x ∧ k = y then s
            else if i₀ = y ∧ k = x then s else if i₀ = y ∧ k = y then -s
            else if i₀ = k then 1 else 0) *
          star (if j = x ∧ k = x then s else if j = x ∧ k = y then s
            else if j = y ∧ k = x then s else if j = y ∧ k = y then -s
            else if j = k then 1 else 0) =
          (if i₀ = x then s else s) * star (if j = x then s else if j = y then s else 0) +
          (if i₀ = x then s else -s) * star (if j = x then s else if j = y then -s else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
        Finset.sum_eq_zero fun k hk ↦ by
          have hky : k ≠ y := (Finset.mem_erase.mp hk).1
          have hkx : k ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rcases hi₀ with rfl | rfl <;> simp [hkx, hky, hxy, hxy.symm, hkx.symm, hky.symm],
        add_zero]
      rcases hi₀ with h | h
      · rw [h]
        by_cases hjx : j = x
        · rw [hjx]; simp [hxy.symm]
        · by_cases hjy : j = y
          · rw [hjy]; simp [hxy, hxy.symm]
          · simp [hxy, hxy.symm, hjx, hjy]
      · rw [h]
        by_cases hjx : j = x
        · rw [hjx]; simp [hxy, hxy.symm]
        · by_cases hjy : j = y
          · rw [hjy]; simp [hxy, hxy.symm]
          · simp [hxy, hxy.symm, hjx, hjy]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hix : i = x
    · rw [hix, hsum_xy x (Or.inl rfl) j]
      by_cases hjx : j = x
      · rw [hjx]; simp only [↓reduceIte, hsstar, hs2]; ring
      · by_cases hjy : j = y
        · rw [hjy]; simp only [hxy.symm, hxy, ↓reduceIte, star_neg, hsstar, mul_neg]; ring
        · simp [hjx, hjy, Ne.symm hjx]
    · by_cases hiy : i = y
      · rw [hiy, hsum_xy y (Or.inr rfl) j]
        by_cases hjx : j = x
        · rw [hjx]; simp only [hxy.symm, ↓reduceIte, hsstar]; ring
        · by_cases hjy : j = y
          · rw [hjy]
            simp only [hxy.symm, ↓reduceIte, star_neg, hsstar, neg_mul, mul_neg, neg_neg, hs2]
            ring
          · simp [hjx, hjy, Ne.symm hjy]
      · have hterm (k : BitString n) :
            (if i = x ∧ k = x then s else if i = x ∧ k = y then s
              else if i = y ∧ k = x then s else if i = y ∧ k = y then -s
              else if i = k then 1 else 0) = if i = k then 1 else 0 := by
          simp [hix, hiy]
        simp only [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        by_cases hij : i = j
        · rw [hij]; simp [hix, hiy, ← hij]
        · by_cases hjx : j = x
          · rw [hjx]; simp [hix, hiy, Ne.symm hix]
          · by_cases hjy : j = y
            · rw [hjy]; simp [hix, hiy, Ne.symm hiy]
            · simp [hix, hiy, hjx, hjy, hij, Ne.symm hij]⟩

private theorem hadamardTwoUnitary_mul_apply_left {n : ℕ} {x y : BitString n} (hxy : x ≠ y)
    (U : Matrix.unitaryGroup (BitString n) ℂ) (j : BitString n) :
    ((hadamardTwoUnitary hxy * U : Matrix.unitaryGroup (BitString n) ℂ) :
      Matrix (BitString n) (BitString n) ℂ) x j =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((U : Matrix (BitString n) (BitString n) ℂ) x j +
          (U : Matrix (BitString n) (BitString n) ℂ) y j) := by
  change ((hadamardTwoUnitary hxy : Matrix (BitString n) (BitString n) ℂ) *
    (U : Matrix (BitString n) (BitString n) ℂ)) x j = _
  simp only [hadamardTwoUnitary, Matrix.mul_apply, Matrix.of_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  rw [Finset.sum_eq_zero fun k hk ↦ by
    have hky : k ≠ y := (Finset.mem_erase.mp hk).1
    have hkx : k ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hkx, hky, hxy, hkx.symm], add_zero]
  simp only [hxy.symm, and_self, ↓reduceIte, and_false, mul_add]

/-- **Haar second moment** (`main.tex` L1022):
`𝔼_{U ∼ μ_G}[|⟨x | U | 0^n⟩|²] = 2⁻ⁿ`. -/
theorem haar_second_moment (n : ℕ) (x : BitString n) :
    ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2
      ∂(unitaryHaarMeasure n) = ((2 : ℝ) ^ n)⁻¹ := by
  have : IsProbabilityMeasure (unitaryHaarMeasure n) := isProbabilityMeasure_unitaryHaarMeasure n
  have : Measure.IsMulLeftInvariant (unitaryHaarMeasure n) :=
    isMulLeftInvariant_unitaryHaarMeasure n
  have hint (y : BitString n) :
      Integrable (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
        ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2)
        (unitaryHaarMeasure n) :=
    ((continuous_unitary_entry y (zeroBitString n)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq (y : BitString n) :
      ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2
        ∂(unitaryHaarMeasure n) =
      ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2
        ∂(unitaryHaarMeasure n) := by
    have hinv := MeasureTheory.integral_mul_left_eq_self
      (μ := unitaryHaarMeasure n)
      (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
        ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2)
      (permUnitary (Equiv.swap x y))
    rw [← hinv]
    congr 1
    ext U
    rw [permUnitary_mul_apply, Equiv.swap_apply_left]
  have hsum : ∑ y : BitString n,
      ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2
        ∂(unitaryHaarMeasure n) = 1 := by
    rw [← integral_finsetSum _ (fun y _ ↦ hint y)]
    simp only [unitary_sum_sq_norm_col, integral_const, probReal_univ, smul_eq_mul, mul_one]
  simp only [heq, Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at hsum
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  exact eq_inv_of_mul_eq_one_right (by linarith)

/-- Complex norm-fourth expansion used in the Hadamard invariance step for the Haar 4th moment. -/
private theorem norm_add_pow_four (a b : ℂ) :
    ‖a + b‖ ^ 4 = ‖a‖ ^ 4 + ‖b‖ ^ 4 + 4 * (‖a‖ ^ 2 * ‖b‖ ^ 2) +
      2 * (a ^ 2 * (star b) ^ 2).re + 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * (a * star b).re := by
  have h2 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
    have hmul : (a + b) * star (a + b) =
        a * star a + b * star b + (a * star b + star (a * star b)) := by
      simp only [star_add, star_mul, star_star]
      ring
    have hre := congrArg Complex.re hmul
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.add_re,
      Complex.ofReal_re, Complex.conj_re] at hre
    rw [Complex.star_def]
    linarith
  have hsq : ‖a + b‖ ^ 4 = (‖a + b‖ ^ 2) ^ 2 := by ring
  have hcross : 2 * ((a * star b).re) ^ 2 = (a ^ 2 * (star b) ^ 2).re + ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have hre2 : ((a * star b) ^ 2).re = ((a * star b).re) ^ 2 - ((a * star b).im) ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have hns : ‖a * star b‖ ^ 2 = ((a * star b).re) ^ 2 + ((a * star b).im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnorm : ‖a * star b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      rw [norm_mul, norm_star, mul_pow]
    have hpow : (a * star b) ^ 2 = a ^ 2 * (star b) ^ 2 := by ring
    rw [← hpow, hre2, ← hnorm, hns]
    ring
  rw [hsq, h2]
  linarith

/-- **Haar fourth moment** (`main.tex` L1022):
`𝔼_{U ∼ μ_G}[|⟨x | U | 0^n⟩|⁴] = 2 / (2^n (2^n + 1))`. -/
theorem haar_fourth_moment (n : ℕ) (x : BitString n) :
    ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4
      ∂(unitaryHaarMeasure n) = 2 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
  have : IsProbabilityMeasure (unitaryHaarMeasure n) := isProbabilityMeasure_unitaryHaarMeasure n
  have : Measure.IsMulLeftInvariant (unitaryHaarMeasure n) :=
    isMulLeftInvariant_unitaryHaarMeasure n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniq : ∀ y : BitString 0, y = x := fun y ↦ funext fun i ↦ Fin.elim0 i
    have hnorm (U : Matrix.unitaryGroup (BitString 0) ℂ) :
        ‖(U : Matrix (BitString 0) (BitString 0) ℂ) x (zeroBitString 0)‖ ^ 2 = 1 := by
      have h := unitary_sum_sq_norm_col U (zeroBitString 0)
      rw [Finset.sum_eq_single x (fun b _ hbx ↦ absurd (huniq b) hbx)
        (fun h ↦ absurd (Finset.mem_univ x) h)] at h
      exact h
    have h4 (U : Matrix.unitaryGroup (BitString 0) ℂ) :
        ‖(U : Matrix (BitString 0) (BitString 0) ℂ) x (zeroBitString 0)‖ ^ 4 = 1 := by
      have h := hnorm U
      calc ‖(U : Matrix (BitString 0) (BitString 0) ℂ) x (zeroBitString 0)‖ ^ 4
          = (‖(U : Matrix (BitString 0) (BitString 0) ℂ) x (zeroBitString 0)‖ ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h]; norm_num
    simp only [h4, integral_const, probReal_univ, smul_eq_mul, mul_one, pow_zero]
    norm_num
  · let y : BitString n := fun i ↦ !(x i)
    have hxy : x ≠ y := by
      intro h
      have h0 := congrFun h ⟨0, hn⟩
      simp [y] at h0
    let I₄ : ℝ := ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4
      ∂(unitaryHaarMeasure n)
    let J : ℝ := ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 *
        ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2
      ∂(unitaryHaarMeasure n)
    have hI₄_eq (a : BitString n) :
        ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 4
          ∂(unitaryHaarMeasure n) = I₄ := by
      dsimp only [I₄]
      have hinv := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4)
        (permUnitary (Equiv.swap x a))
      rw [← hinv]
      congr 1; ext U; rw [permUnitary_mul_apply, Equiv.swap_apply_left]
    have hJ_eq (a b : BitString n) (hab : a ≠ b) :
        ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
            ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2
          ∂(unitaryHaarMeasure n) = J := by
      dsimp only [J]
      let σ₁ : Equiv.Perm (BitString n) := Equiv.swap x a
      let b' : BitString n := σ₁.symm b
      have hb'x : b' ≠ x := by
        intro h
        apply hab
        have h1 : σ₁ b' = σ₁ x := congrArg σ₁ h
        simpa [b', σ₁] using h1.symm
      let σ : Equiv.Perm (BitString n) := σ₁ * Equiv.swap y b'
      have hσx : σ x = a := by
        have hxy' : x ≠ y := hxy
        have hxb' : x ≠ b' := hb'x.symm
        simp [σ, Equiv.swap_apply_of_ne_of_ne hxy' hxb', σ₁]
      have hσy : σ y = b := by
        simp [σ, b']
      have hinv := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 *
          ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2)
        (permUnitary σ)
      rw [← hinv]
      congr 1; ext U; rw [permUnitary_mul_apply, permUnitary_mul_apply, hσx, hσy]
    have hsum_rel : (2 : ℝ) ^ n * I₄ + (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * J = 1 := by
      have hint_pair (a b : BitString n) :
          Integrable (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
            ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
            ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2)
            (unitaryHaarMeasure n) :=
        (((continuous_unitary_entry a (zeroBitString n)).norm.pow 2).mul
          ((continuous_unitary_entry b (zeroBitString n)).norm.pow 2)
          ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsq_one : ∫ U, (∑ a : BitString n,
            ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2) ^ 2
          ∂(unitaryHaarMeasure n) = 1 := by
        simp only [unitary_sum_sq_norm_col, one_pow, integral_const, probReal_univ,
          smul_eq_mul, mul_one]
      have hexpand : ∫ U, (∑ a : BitString n,
            ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2) ^ 2
          ∂(unitaryHaarMeasure n) =
          ∑ a : BitString n, ∑ b : BitString n,
            ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
              ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2
            ∂(unitaryHaarMeasure n) := by
        have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
            (∑ a : BitString n,
              ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2) ^ 2 =
            ∑ a : BitString n, ∑ b : BitString n,
              ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
              ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
        simp_rw [hpt]
        rw [integral_finsetSum _ (fun a _ ↦
          integrable_finsetSum _ (fun b _ ↦ hint_pair a b))]
        refine Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ (fun b _ ↦ hint_pair a b)
      rw [hexpand] at hsq_one
      have hinner (a : BitString n) :
          ∑ b : BitString n,
            ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
              ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2
            ∂(unitaryHaarMeasure n) = I₄ + ((2 : ℝ) ^ n - 1) * J := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hdiag : ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
            ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2
            ∂(unitaryHaarMeasure n) = I₄ := by
          rw [← hI₄_eq a]; congr 1; ext U; ring
        have hoff : ∑ b ∈ Finset.univ.erase a,
            ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
              ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2
            ∂(unitaryHaarMeasure n) = ((2 : ℝ) ^ n - 1) * J := by
          rw [Finset.sum_congr rfl (fun b hb ↦ hJ_eq a b (Finset.mem_erase.mp hb).1.symm)]
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, card_bitString, nsmul_eq_mul]
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
          rw [Nat.cast_sub h1]
          push_cast
          ring
        rw [hdiag, hoff]
      simp_rw [hinner] at hsq_one
      simp only [Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat] at hsq_one
      linarith
    have hcross1 :
        ∫ U, (‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
            ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
            ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
              star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re
          ∂(unitaryHaarMeasure n) = 0 := by
      have hneg := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          (‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
            ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
          ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re)
        (phaseUnitary y (-1) (by simp))
      have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
          (‖((phaseUnitary y (-1) (by simp) * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
            ‖((phaseUnitary y (-1) (by simp) * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
          (((phaseUnitary y (-1) (by simp) * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
            star (((phaseUnitary y (-1) (by simp) * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re =
          -((‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
              ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
            ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
              star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re) := by
        simp only [phaseUnitary_mul_apply, hxy, ↓reduceIte, one_mul, neg_mul, norm_neg,
          star_neg, mul_neg, Complex.neg_re]
      simp_rw [hpt, integral_neg] at hneg
      linarith
    have hcross2 :
        ∫ U, ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re
          ∂(unitaryHaarMeasure n) = 0 := by
      have hi_unit : Complex.I * star Complex.I = 1 := by simp
      have hneg := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re)
        (phaseUnitary y Complex.I hi_unit)
      have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
          (((phaseUnitary y Complex.I hi_unit * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            star (((phaseUnitary y Complex.I hi_unit * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re =
          -(((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re) := by
        simp only [phaseUnitary_mul_apply, hxy, ↓reduceIte, one_mul, star_mul,
          Complex.star_def, Complex.conj_I]
        have halg : (U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            ((starRingEnd ℂ) ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) *
              -Complex.I) ^ 2 =
            -((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
              (starRingEnd ℂ)
                ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2) := by
          ring_nf
          simp only [Complex.I_sq]
          ring
        rw [halg, Complex.neg_re]
      simp_rw [hpt, integral_neg] at hneg
      linarith
    have hI₄_two_J : I₄ = 2 * J := by
      have hhad := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4)
        (hadamardTwoUnitary hxy)
      let f₁ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4
      let f₂ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 4
      let f₃ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        4 * (‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 *
          ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2)
      let f₄ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        2 * ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
          star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re
      let f₅ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        4 * ((‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
          ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
          ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re)
      have hint1 : Integrable f₁ (unitaryHaarMeasure n) :=
        ((continuous_unitary_entry x (zeroBitString n)).norm.pow 4).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable f₂ (unitaryHaarMeasure n) :=
        ((continuous_unitary_entry y (zeroBitString n)).norm.pow 4).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint3 : Integrable f₃ (unitaryHaarMeasure n) :=
        ((((continuous_unitary_entry x (zeroBitString n)).norm.pow 2).mul
          ((continuous_unitary_entry y (zeroBitString n)).norm.pow 2)).const_mul 4
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint4 : Integrable f₄ (unitaryHaarMeasure n) :=
        ((Complex.continuous_re.comp (((continuous_unitary_entry x (zeroBitString n)).pow 2).mul
          ((continuous_star.comp (continuous_unitary_entry y (zeroBitString n))).pow 2))
          ).const_mul 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint5 : Integrable f₅ (unitaryHaarMeasure n) :=
        (((((continuous_unitary_entry x (zeroBitString n)).norm.pow 2).add
          ((continuous_unitary_entry y (zeroBitString n)).norm.pow 2)).mul
          (Complex.continuous_re.comp ((continuous_unitary_entry x (zeroBitString n)).mul
            (continuous_star.comp (continuous_unitary_entry y (zeroBitString n)))))).const_mul 4
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
          ‖((hadamardTwoUnitary hxy * U : Matrix.unitaryGroup (BitString n) ℂ) :
            Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 =
          (4 : ℝ)⁻¹ * (f₁ U + f₂ U + f₃ U + f₄ U + f₅ U) := by
        dsimp only [f₁, f₂, f₃, f₄, f₅]
        rw [hadamardTwoUnitary_mul_apply_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow,
          norm_add_pow_four]
        have hs4 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = (4 : ℝ)⁻¹ := by
          rw [inv_pow]
          have : (Real.sqrt 2) ^ 4 = 4 := by
            calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
              _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
              _ = 4 := by norm_num
          rw [this]
        rw [hs4]
        ring
      have hsum_int : ∫ U, (f₁ U + f₂ U + f₃ U + f₄ U + f₅ U) ∂(unitaryHaarMeasure n) =
          (∫ U, f₁ U ∂(unitaryHaarMeasure n)) + (∫ U, f₂ U ∂(unitaryHaarMeasure n)) +
          (∫ U, f₃ U ∂(unitaryHaarMeasure n)) + (∫ U, f₄ U ∂(unitaryHaarMeasure n)) +
          (∫ U, f₅ U ∂(unitaryHaarMeasure n)) := by
        have h12 : Integrable (fun U ↦ f₁ U + f₂ U) (unitaryHaarMeasure n) := hint1.add hint2
        have h123 : Integrable (fun U ↦ f₁ U + f₂ U + f₃ U) (unitaryHaarMeasure n) :=
          h12.add hint3
        have h1234 : Integrable (fun U ↦ f₁ U + f₂ U + f₃ U + f₄ U) (unitaryHaarMeasure n) :=
          h123.add hint4
        rw [integral_add h1234 hint5, integral_add h123 hint4, integral_add h12 hint3,
          integral_add hint1 hint2]
      have hf1 : ∫ U, f₁ U ∂(unitaryHaarMeasure n) = I₄ := rfl
      have hf2 : ∫ U, f₂ U ∂(unitaryHaarMeasure n) = I₄ := hI₄_eq y
      have hf3 : ∫ U, f₃ U ∂(unitaryHaarMeasure n) = 4 * J := by
        change ∫ U, 4 * _ ∂(unitaryHaarMeasure n) = 4 * J
        rw [integral_const_mul]
      have hf4 : ∫ U, f₄ U ∂(unitaryHaarMeasure n) = 0 := by
        change ∫ U, 2 * _ ∂(unitaryHaarMeasure n) = 0
        rw [integral_const_mul, hcross2, mul_zero]
      have hf5 : ∫ U, f₅ U ∂(unitaryHaarMeasure n) = 0 := by
        change ∫ U, 4 * _ ∂(unitaryHaarMeasure n) = 0
        rw [integral_const_mul, hcross1, mul_zero]
      simp_rw [hpt] at hhad
      rw [integral_const_mul, hsum_int, hf1, hf2, hf3, hf4, hf5] at hhad
      change (4 : ℝ)⁻¹ * (I₄ + I₄ + 4 * J + 0 + 0) = I₄ at hhad
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) := by positivity
    rw [eq_div_iff hpos.ne']
    change I₄ * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) = 2
    have hrew : (2 : ℝ) ^ n * I₄ + (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * J =
        J * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
      rw [hI₄_two_J]; ring
    rw [hrew] at hsum_rel
    rw [hI₄_two_J]
    linarith

end Papers.arxiv_2011_12173
