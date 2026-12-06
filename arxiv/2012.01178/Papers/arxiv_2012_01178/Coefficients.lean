module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "An elementary approach to solve recursions relative to the
   enumeration of S-Motzkin paths", arXiv:2012.01178v2, https://arxiv.org/abs/2012.01178.
   Copyright © 2020 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2012_01178.BinetLimits
public import Papers.arxiv_2012_01178.LagrangeSeries

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Explicit Coefficient Formulas via Lagrange–Bürmann Inversion and Girard–Waring

Explicit binomial coefficient extractions for powers of `tSeries`, the S-Motzkin count
$a_{3m,0} = c_{3m,0} = \frac{1}{2m+1}\binom{3m}{m}$, the repaired explicit binomial difference
formulas for $a_{n,k}$ and $b_{n,k}$, and the Girard–Waring double binomial sum expansion for
$d_{n,k}$ from Sections 1 and 4 of Helmut Prodinger, *An elementary approach to solve recursions
relative to the enumeration of S-Motzkin paths* (`arXiv:2012.01178v2`).

## Main declarations

* `Papers.arxiv_2012_01178.coeff_tSeries_pow_mul_one_sub_zpow`: unified Lagrange–Bürmann formula
  for $[X^m]\bigl(t(X)^a (1 - t(X))^s\bigr)$ for all $a \le m$ and $s \in \mathbb{Z}$.
* `nsmul_coeff_tSeries_pow`, `coeff_tSeries_pow_rat`,
  `Papers.arxiv_2012_01178.coeff_tSeries_pow_eq_choose_sub_choose`,
  `Papers.arxiv_2012_01178.coeff_one_sub_three_mul_invOneSubPow`: Lagrange–Bürmann and binomial
  difference extractions for $[x^n] t^k$ (`main.tex:429, 435–436`).
* `Papers.arxiv_2012_01178.aSeq_three_mul_zero`, `Papers.arxiv_2012_01178.cSeq_three_mul_zero`,
  `Papers.arxiv_2012_01178.card_sMotzkinPath`: S-Motzkin path enumeration
  $a_{3m,0} = c_{3m,0} = \frac{1}{2m+1}\binom{3m}{m}$ (`main.tex:107–109, 138`).
* `Papers.arxiv_2012_01178.aSeq_eq_choose_sub_choose`,
  `Papers.arxiv_2012_01178.aSeq_eq_nat_choose_sub`,
  `Papers.arxiv_2012_01178.bSeq_eq_choose_sub_choose`,
  `Papers.arxiv_2012_01178.bSeq_eq_nat_choose_sub`: explicit binomial formulas for $a_{n,k}$
  (repaired `main.tex:446, 448`) and $b_{n,k}$ (`main.tex:456, 458`).
* `Papers.arxiv_2012_01178.isUnit_tSeriesZ_sub_one`,
  `Papers.arxiv_2012_01178.coeff_tSeriesZ_pow_mul_sub_one_zpow`,
  `Papers.arxiv_2012_01178.coeff_tSeriesZ_pow_mul_sub_one_zpow_nat`,
  `Papers.arxiv_2012_01178.dSeq_eq_double_sum`, `Papers.arxiv_2012_01178.dSeq_eq_choose_double_sum`:
  Girard–Waring double sum and repaired $[z^{n+2k+1}] t^{k+1}(t - 1)^M$ extraction
  (`main.tex:475–486`).

## Source correspondence

Sections 1 and 4 of `main.tex` (`arXiv:2012.01178v2`):
* Section 1 (`lines 107–109, 136–139`): `aSeq_three_mul_zero`, `cSeq_three_mul_zero`,
  `card_sMotzkinPath`.
* Section 4 (`lines 429–436`): `nsmul_coeff_tSeries_pow`, `coeff_tSeries_pow_rat`,
  `coeff_tSeries_pow_eq_choose_sub_choose`, `coeff_one_sub_three_mul_invOneSubPow`.
* Section 4 (`lines 442–458`): `aSeq_eq_choose_sub_choose`, `aSeq_eq_nat_choose_sub`,
  `bSeq_eq_choose_sub_choose`, `bSeq_eq_nat_choose_sub`.
* Section 4 (`lines 467–486`): `coeff_tSeriesZ_pow_mul_sub_one_zpow`,
  `coeff_tSeriesZ_pow_mul_sub_one_zpow_nat`, `dSeq_eq_double_sum`, `dSeq_eq_choose_double_sum`.

## Formalization notes

* `main.tex`, `lines 446, 448`: `line 446` shifts the lower
  binomial indices down by $1$ (`(n - 2k)/3 - 1` and `(n - 2k)/3 - 2` instead of
  `(n - 2k)/3` and `(n - 2k)/3 - 1`), and `line 448` states $n \ge k$ instead of $n \ge 2k$.
* `main.tex`, `line 485`: the upper index of the second binomial
  reads $n - k - M - 1$ instead of $n + k - M - 1$ (already discrepant at $n = 9, k = 1, M = 0$).
-/

@[expose] public section

namespace Papers.arxiv_2012_01178

open scoped PowerSeries

section BinomialAndUnitHelpers

private noncomputable def oneSubXUnit (R : Type*) [CommRing R] : (R⟦X⟧)ˣ :=
  Units.mkOfMulEqOne (1 - PowerSeries.X : R⟦X⟧) (PowerSeries.mk 1 : R⟦X⟧)
    (by rw [mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one])

private lemma oneSubXUnit_val (R : Type*) [CommRing R] :
    ((oneSubXUnit R : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 - PowerSeries.X := rfl

private lemma oneSubXUnit_inv_val (R : Type*) [CommRing R] :
    (((oneSubXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) = PowerSeries.mk 1 := rfl

private lemma derivative_one_sub_X (R : Type*) [CommRing R] :
    PowerSeries.derivative (1 - PowerSeries.X : R⟦X⟧) = -1 := by
  rw [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_sub]

private lemma derivative_oneSubXUnit_inv (R : Type*) [CommRing R] :
    PowerSeries.derivative (((oneSubXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) =
      (((oneSubXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) ^ 2 := by
  have hmul : (((oneSubXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * (1 - PowerSeries.X) = 1 := by
    rw [oneSubXUnit_inv_val, PowerSeries.mk_one_mul_one_sub_eq_one]
  have hderiv := congrArg PowerSeries.derivative hmul
  rw [Derivation.leibniz, derivative_one_sub_X, PowerSeries.derivative_one] at hderiv
  have hstep : PowerSeries.derivative (((oneSubXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) *
      (1 - PowerSeries.X) = (((oneSubXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    simp only [smul_eq_mul] at hderiv
    linear_combination hderiv
  have hmul2 := congrArg (· * (PowerSeries.mk 1 : R⟦X⟧)) hstep
  rw [mul_assoc, mul_comm (1 - PowerSeries.X), PowerSeries.mk_one_mul_one_sub_eq_one, mul_one,
    ← oneSubXUnit_inv_val R, ← sq] at hmul2
  exact hmul2

private lemma derivative_oneSubXUnit_zpow (R : Type*) [CommRing R] (s : ℤ) :
    PowerSeries.derivative (((oneSubXUnit R ^ s : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      (-s) • (((oneSubXUnit R ^ (s - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
  cases s with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]
    cases n with
    | zero => simp
    | succ k =>
      rw [zpow_natCast, Units.val_pow_eq_pow_val, PowerSeries.derivative_pow, oneSubXUnit_val,
        derivative_one_sub_X, Nat.add_sub_cancel, ← oneSubXUnit_val R,
        ← Units.val_pow_eq_pow_val, ← zpow_natCast]
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_natCast,
      ← inv_pow, Units.val_pow_eq_pow_val, PowerSeries.derivative_pow, derivative_oneSubXUnit_inv,
      Nat.add_sub_cancel]
    have hpow : (((oneSubXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) ^ n *
          (((oneSubXUnit R)⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) ^ 2 =
        (((oneSubXUnit R ^ (-((n + 1 : ℕ) : ℤ) - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
      have hexp : (-((n + 1 : ℕ) : ℤ) - 1) = -((n + 2 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, ← pow_add]
    rw [mul_assoc, hpow, zsmul_eq_mul]
    push_cast
    ring

private lemma coeff_oneSubXUnit_zpow_int (D : ℤ) (r : ℕ) :
    PowerSeries.coeff r (((oneSubXUnit ℤ ^ D : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
      (-1 : ℤ) ^ r * Ring.choose D r := by
  cases D with
  | ofNat d =>
    rw [Int.ofNat_eq_natCast]
    have hpow : (((oneSubXUnit ℤ ^ (d : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
        (((1 - Polynomial.X : Polynomial ℤ) ^ d : Polynomial ℤ) : ℤ⟦X⟧) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, oneSubXUnit_val]
      simp
    rw [hpow, Polynomial.coeff_coe,
      show (1 - Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X + 1 by simp; ring,
      add_pow, ← Polynomial.lcoeff_apply, map_sum]
    have hcoeff : ∀ x : ℕ,
        Polynomial.lcoeff ℤ r ((Polynomial.C (-1 : ℤ) * Polynomial.X) ^ x * 1 ^ (d - x) *
            ((d.choose x : ℕ) : Polynomial ℤ)) =
          if x = r then (-1 : ℤ) ^ r * (d.choose r : ℤ) else 0 := fun x ↦ by
      rw [Polynomial.lcoeff_apply, mul_pow, one_pow, mul_one, ← Polynomial.C_pow,
        ← Polynomial.C_eq_natCast, mul_right_comm, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hxr : x = r
      · subst hxr; simp [mul_comm]
      · simp [hxr, Ne.symm hxr]
    simp_rw [hcoeff, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hrd
    · rw [Ring.choose_natCast]
    · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  | negSucc d =>
    rw [Int.negSucc_eq]
    have hpow : (((oneSubXUnit ℤ ^ (-((d : ℤ) + 1) : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
        (PowerSeries.mk 1 : ℤ⟦X⟧) ^ (d + 1) := by
      rw [show -((d : ℤ) + 1) = -((d + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        ← inv_pow, Units.val_pow_eq_pow_val, oneSubXUnit_inv_val]
    have hsymm : (d + r).choose d = (d + r).choose r := by
      nth_rw 2 [← Nat.add_sub_cancel d r]
      exact Nat.choose_symm (Nat.le_add_left r d)
    rw [hpow, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk, hsymm,
      Ring.choose_neg, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul, ← mul_assoc,
      ← mul_pow, show (-1 : ℤ) * (-1) = 1 by decide, one_pow, one_mul,
      show ((d : ℤ) + 1) + r - 1 = ((d + r : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast]

private lemma subst_oneSubXUnit_zpow (R : Type*) [CommRing R] (s : ℤ) :
    (((oneSubXUnit R ^ s : (R⟦X⟧)ˣ) : R⟦X⟧)).subst (tSeries R) =
      (((isUnit_one_sub_tSeries R).unit ^ s : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  have hT := hasSubst_tSeries R
  let f : (R⟦X⟧)ˣ := (isUnit_one_sub_tSeries R).unit
  have hf : (f : R⟦X⟧) = 1 - tSeries R := IsUnit.unit_spec _
  have h1 : (((oneSubXUnit R : (R⟦X⟧)ˣ) : R⟦X⟧)).subst (tSeries R) = (f : R⟦X⟧) := by
    rw [oneSubXUnit_val, ← PowerSeries.coe_substAlgHom hT, map_sub, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hT, hf]
  have hhom : Units.map (PowerSeries.substAlgHom hT).toRingHom.toMonoidHom (oneSubXUnit R) = f :=
    Units.ext (by simpa [PowerSeries.coe_substAlgHom] using h1)
  have hzpow := congrArg (fun u : (R⟦X⟧)ˣ ↦ ((u ^ s : (R⟦X⟧)ˣ) : R⟦X⟧)) hhom
  simpa [← map_zpow, PowerSeries.coe_substAlgHom] using hzpow

private lemma mul_ringChoose_eq (A : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℤ) * Ring.choose A r = (A - (r : ℤ) + 1) * Ring.choose A (r - 1) := by
  have hfac_ne : ((r - 1).factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hfac_ne
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose A r
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose A (r - 1)
  have hr_eq : r = (r - 1) + 1 := by omega
  have hpoch : (_root_.descPochhammer ℤ r).smeval A =
      (_root_.descPochhammer ℤ (r - 1)).smeval A * (A - ((r - 1 : ℕ) : ℤ)) := by
    conv_lhs => rw [hr_eq, _root_.descPochhammer_succ_right, Polynomial.smeval_mul]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  have hfac : r.factorial = r * (r - 1).factorial := by
    nth_rw 1 [hr_eq]
    rw [Nat.factorial_succ, ← hr_eq]
  simp only [nsmul_eq_mul] at h1 h0
  have heq : (r.factorial : ℤ) * Ring.choose A r =
      ((r - 1).factorial : ℤ) * Ring.choose A (r - 1) * (A - ((r - 1 : ℕ) : ℤ)) := by
    rw [← h1, hpoch, h0]
  rw [hfac, Nat.cast_mul, show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega] at heq
  linear_combination heq

private lemma map_oneSubXUnit_zpow {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℤ) :
    (((oneSubXUnit R ^ s : (R⟦X⟧)ˣ) : R⟦X⟧)).map f =
      (((oneSubXUnit S ^ s : (S⟦X⟧)ˣ) : S⟦X⟧)) := by
  have h1 : (((oneSubXUnit R : (R⟦X⟧)ˣ) : R⟦X⟧)).map f =
      ((oneSubXUnit S : (S⟦X⟧)ˣ) : S⟦X⟧) := by
    rw [oneSubXUnit_val, oneSubXUnit_val, map_sub, map_one, PowerSeries.map_X]
  have hhom : Units.map (PowerSeries.map f).toMonoidHom (oneSubXUnit R) = oneSubXUnit S :=
    Units.ext (by simpa using h1)
  have hzpow := congrArg (fun u : (S⟦X⟧)ˣ ↦ ((u ^ s : (S⟦X⟧)ˣ) : S⟦X⟧)) hhom
  simpa [← map_zpow] using hzpow

end BinomialAndUnitHelpers

section UnifiedLagrangeExtraction

private lemma coeff_tSeries_pow_mul_one_sub_zpow_int {a m : ℕ} (ham : a ≤ m) (s : ℤ) :
    PowerSeries.coeff m
        (tSeries ℤ ^ a * (((isUnit_one_sub_tSeries ℤ).unit ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
      Ring.choose ((3 * m - a : ℤ) - s) (m - a) -
        3 * (if m = a then 0 else Ring.choose ((3 * m - a : ℤ) - s - 1) (m - a - 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · obtain rfl : a = 0 := by omega
    simp only [pow_zero, one_mul, Nat.sub_self, Ring.choose_zero_right, ↓reduceIte]
    let u : (ℤ⟦X⟧)ˣ := (isUnit_one_sub_tSeries ℤ).unit
    have huc : PowerSeries.constantCoeff (u : ℤ⟦X⟧) = 1 := by
      rw [IsUnit.unit_spec, map_sub, map_one, constantCoeff_tSeries, sub_zero]
    have hhom : Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom u = 1 :=
      Units.ext (by simpa using huc)
    have hz := congrArg (fun x : ℤˣ ↦ ((x ^ s : ℤˣ) : ℤ)) hhom
    have hc0 : PowerSeries.coeff 0 (((u ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simpa [← map_zpow] using hz
    change PowerSeries.coeff 0 (((u ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) = 1 - 3 * 0
    rw [hc0]
    ring
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    apply mul_left_cancel₀ (by positivity : ((p + 1 : ℕ) : ℤ) ≠ 0)
    let φ : ℤ⟦X⟧ := (PowerSeries.mk 1 : ℤ⟦X⟧) ^ 2
    have hφ : IsUnit (PowerSeries.constantCoeff φ) := isUnit_constantCoeff_mk_one_sq ℤ
    have hφ_eq : φ = (((oneSubXUnit ℤ ^ (-2 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by decide, zpow_neg, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val, oneSubXUnit_inv_val]
    have hφ_pow : φ ^ (p + 1) =
        (((oneSubXUnit ℤ ^ (-(2 * ((p + 1 : ℕ) : ℤ)) : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
      rw [hφ_eq, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, neg_mul]
    let g : ℤ⟦X⟧ := PowerSeries.X ^ a * (((oneSubXUnit ℤ ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧))
    have hsubst : g.subst (tSeries ℤ) =
        tSeries ℤ ^ a * (((isUnit_one_sub_tSeries ℤ).unit ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
      have hT := hasSubst_tSeries ℤ
      dsimp [g]
      rw [← PowerSeries.coe_substAlgHom hT, map_mul, map_pow, PowerSeries.coe_substAlgHom,
        PowerSeries.subst_X hT, subst_oneSubXUnit_zpow ℤ s]
    have hlb := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ g hφ p
    rw [← tSeries_def, hsubst, nsmul_eq_mul] at hlb
    have hderiv_g : PowerSeries.derivative g =
        (a : ℤ) • (PowerSeries.X ^ (a - 1) *
          (((oneSubXUnit ℤ ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧))) +
        (-s) • (PowerSeries.X ^ a *
          (((oneSubXUnit ℤ ^ (s - 1) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧))) := by
      dsimp [g]
      rw [Derivation.leibniz, derivative_oneSubXUnit_zpow, PowerSeries.derivative_pow,
        PowerSeries.derivative_X, mul_one]
      simp only [smul_eq_mul, zsmul_eq_mul]
      rcases a with _ | a'
      · simp
      · push_cast; ring
    have hprod_unit : ∀ t₀ : ℤ,
        (((oneSubXUnit ℤ ^ t₀ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) * φ ^ (p + 1) =
          (((oneSubXUnit ℤ ^ (t₀ - 2 * ((p + 1 : ℕ) : ℤ)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := fun t₀ ↦ by
      rw [hφ_pow, ← Units.val_mul, ← zpow_add, ← sub_eq_add_neg]
    have hlb_rhs : PowerSeries.coeff p (PowerSeries.derivative g * φ ^ (p + 1)) =
        (a : ℤ) * ((-1 : ℤ) ^ (p + 1 - a) *
            Ring.choose (s - 2 * ((p + 1 : ℕ) : ℤ)) (p + 1 - a)) -
          s * (if p + 1 = a then 0 else
            (-1 : ℤ) ^ (p + 1 - a - 1) *
              Ring.choose (s - 1 - 2 * ((p + 1 : ℕ) : ℤ)) (p + 1 - a - 1)) := by
      rw [hderiv_g, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, hprod_unit s,
        hprod_unit (s - 1), map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
        Int.cast_id, Int.cast_id]
      have hterm1 : (a : ℤ) *
          PowerSeries.coeff p (PowerSeries.X ^ (a - 1) *
            (((oneSubXUnit ℤ ^ (s - 2 * ((p + 1 : ℕ) : ℤ)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧))) =
          (a : ℤ) * ((-1 : ℤ) ^ (p + 1 - a) *
            Ring.choose (s - 2 * ((p + 1 : ℕ) : ℤ)) (p + 1 - a)) := by
        rcases a with _ | a'
        · simp
        · rw [Nat.add_sub_cancel, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : a' ≤ p),
            coeff_oneSubXUnit_zpow_int, show p - a' = p + 1 - (a' + 1) by omega]
      have hterm2 : (-s) *
          PowerSeries.coeff p (PowerSeries.X ^ a *
            (((oneSubXUnit ℤ ^ (s - 1 - 2 * ((p + 1 : ℕ) : ℤ)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧))) =
          -(s * (if p + 1 = a then 0 else
            (-1 : ℤ) ^ (p + 1 - a - 1) *
              Ring.choose (s - 1 - 2 * ((p + 1 : ℕ) : ℤ)) (p + 1 - a - 1))) := by
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs with hap hpa
        · omega
        · rw [coeff_oneSubXUnit_zpow_int, show p - a = p + 1 - a - 1 by omega]; ring
        · ring
        · omega
      rw [hterm1, hterm2]
      ring
    rw [hlb_rhs] at hlb
    have hneg1 : (-1 : ℤ) ^ (p + 1 - a) *
        Ring.choose (s - 2 * ((p + 1 : ℕ) : ℤ)) (p + 1 - a) =
        Ring.choose ((3 * (p + 1) - a : ℤ) - s - 1) (p + 1 - a) := by
      have hneg := Ring.choose_neg (-s + 2 * ((p + 1 : ℕ) : ℤ)) (p + 1 - a)
      rw [show -(-s + 2 * ((p + 1 : ℕ) : ℤ)) = s - 2 * ((p + 1 : ℕ) : ℤ) by ring,
        Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul] at hneg
      rw [hneg, ← mul_assoc, ← mul_pow, show (-1 : ℤ) * (-1) = 1 by decide, one_pow, one_mul]
      congr 1; push_cast; omega
    have hneg2 : (if p + 1 = a then (0 : ℤ) else
        (-1 : ℤ) ^ (p + 1 - a - 1) *
          Ring.choose (s - 1 - 2 * ((p + 1 : ℕ) : ℤ)) (p + 1 - a - 1)) =
        if p + 1 = a then (0 : ℤ) else
          Ring.choose ((3 * (p + 1) - a : ℤ) - s - 1) (p + 1 - a - 1) := by
      split_ifs with hpa
      · rfl
      · have hneg := Ring.choose_neg (-s + 1 + 2 * ((p + 1 : ℕ) : ℤ)) (p + 1 - a - 1)
        rw [show -(-s + 1 + 2 * ((p + 1 : ℕ) : ℤ)) = s - 1 - 2 * ((p + 1 : ℕ) : ℤ) by ring,
          Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul] at hneg
        rw [hneg, ← mul_assoc, ← mul_pow, show (-1 : ℤ) * (-1) = 1 by decide, one_pow, one_mul]
        congr 1
        push_cast
        omega
    rw [hlb, hneg1, hneg2]
    let N : ℤ := (3 * (p + 1) - a : ℤ) - s
    change (a : ℤ) * Ring.choose (N - 1) (p + 1 - a) -
        s * (if p + 1 = a then 0 else Ring.choose (N - 1) (p + 1 - a - 1)) =
      ((p + 1 : ℕ) : ℤ) * (Ring.choose N (p + 1 - a) -
        3 * (if p + 1 = a then 0 else Ring.choose (N - 1) (p + 1 - a - 1)))
    by_cases hpa : p + 1 = a
    · simp only [hpa, Nat.sub_self, Ring.choose_zero_right, ↓reduceIte, mul_one, mul_zero,
        sub_zero]
    · have hrpos : 1 ≤ p + 1 - a := by omega
      have hpas : Ring.choose N (p + 1 - a) =
          Ring.choose (N - 1) (p + 1 - a) + Ring.choose (N - 1) (p + 1 - a - 1) := by
        have hp' := Ring.choose_succ_succ (N - 1) (p + 1 - a - 1)
        rw [sub_add_cancel, show p + 1 - a - 1 + 1 = p + 1 - a by omega] at hp'
        rw [hp', add_comm]
      have hmul := mul_ringChoose_eq (N - 1) hrpos
      have harg : (N - 1 - ((p + 1 - a : ℕ) : ℤ) + 1) = 2 * ((p + 1 : ℕ) : ℤ) - s := by
        dsimp [N]; omega
      have hcast_sub : ((p + 1 - a : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) - a := by omega
      rw [harg, hcast_sub] at hmul
      simp only [hpa, ↓reduceIte, hpas]
      linear_combination -hmul

/-- Unified Lagrange–Bürmann extraction for $[X^m]\bigl(t(X)^a (1 - t(X))^s\bigr)$ over any
commutative ring `R`, for all `a ≤ m` and all integers `s : ℤ`. -/
theorem coeff_tSeries_pow_mul_one_sub_zpow (R : Type*) [CommRing R] {a m : ℕ} (ham : a ≤ m)
    (s : ℤ) :
    PowerSeries.coeff m
        (tSeries R ^ a * (((isUnit_one_sub_tSeries R).unit ^ s : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ((Ring.choose ((3 * m - a : ℤ) - s) (m - a) -
        3 * (if m = a then 0 else Ring.choose ((3 * m - a : ℤ) - s - 1) (m - a - 1))) : R) := by
  have hcast :
      PowerSeries.coeff m
          (tSeries R ^ a * (((isUnit_one_sub_tSeries R).unit ^ s : (R⟦X⟧)ˣ) : R⟦X⟧)) =
        ((PowerSeries.coeff m
          (tSeries ℤ ^ a * (((isUnit_one_sub_tSeries ℤ).unit ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) : ℤ) : R) := by
    have hmap :
        (tSeries ℤ ^ a * (((isUnit_one_sub_tSeries ℤ).unit ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)).map
            (Int.castRingHom R) =
          tSeries R ^ a * (((isUnit_one_sub_tSeries R).unit ^ s : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← subst_oneSubXUnit_zpow ℤ s, ← subst_oneSubXUnit_zpow R s, map_mul,
        map_pow, map_tSeries, PowerSeries.map,
        PowerSeries.map_subst (hasSubst_tSeries ℤ), ← PowerSeries.map, map_tSeries,
        map_oneSubXUnit_zpow (Int.castRingHom R) s]
    rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom]
  rw [hcast, coeff_tSeries_pow_mul_one_sub_zpow_int ham s]
  push_cast
  rfl

private lemma coeff_tSeries_pow_mul_one_sub_zpow_nat (R : Type*) [CommRing R] {a m : ℕ}
    (ham : a ≤ m) {s : ℤ} (hs : s ≤ (2 * m : ℤ)) :
    PowerSeries.coeff m
        (tSeries R ^ a * (((isUnit_one_sub_tSeries R).unit ^ s : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      (((3 * m - a : ℤ) - s).toNat.choose (m - a) : ℤ) -
        3 * (if m = a then 0 else
          (((3 * m - a : ℤ) - s - 1).toNat.choose (m - a - 1) : ℤ)) := by
  rw [coeff_tSeries_pow_mul_one_sub_zpow R ham s]
  have h1 : 0 ≤ (3 * (m : ℤ) - a) - s := by omega
  have h01 : ((3 * (m : ℤ) - a) - s) = ((((3 * m - a : ℤ) - s).toNat : ℕ) : ℤ) :=
    (Int.toNat_of_nonneg h1).symm
  by_cases hma : m = a
  · simp only [hma, ↓reduceIte, Nat.sub_self, Ring.choose_zero_right, Nat.choose_zero_right,
      Nat.cast_one, Int.cast_one]
  · have h2 : 0 ≤ (3 * (m : ℤ) - a) - s - 1 := by omega
    have h02 : ((3 * (m : ℤ) - a) - s - 1) = ((((3 * m - a : ℤ) - s - 1).toNat : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg h2).symm
    have hc1 : Ring.choose ((3 * (m : ℤ) - a) - s) (m - a) =
        (((3 * m - a : ℤ) - s).toNat.choose (m - a) : ℤ) := by
      conv_lhs => rw [h01, Ring.choose_natCast]
    have hc2 : Ring.choose ((3 * (m : ℤ) - a) - s - 1) (m - a - 1) =
        (((3 * m - a : ℤ) - s - 1).toNat.choose (m - a - 1) : ℤ) := by
      conv_lhs => rw [h02, Ring.choose_natCast]
    simp only [hma, ↓reduceIte, hc1, hc2]

end UnifiedLagrangeExtraction

section Section1And4ExplicitFormulas

/-- Division-free Lagrange–Bürmann formula for $[x^n] t^k$ (`main.tex:429`):
for `1 ≤ k ≤ n`, $n [x^n] t(x)^k = k \binom{3n - k - 1}{n - k}$. -/
theorem nsmul_coeff_tSeries_pow (R : Type*) [CommRing R] {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n • PowerSeries.coeff n (tSeries R ^ k) = k • ((3 * n - k - 1).choose (n - k) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := PowerSeries.nsmul_coeff_succ_lagrangeSeries_pow ((PowerSeries.mk 1 : R⟦X⟧) ^ 2)
    (isUnit_constantCoeff_mk_one_sq R) hk hkn
  have hsymm : (2 * m + 1 + (m + 1 - k)).choose (2 * m + 1) =
      (3 * (m + 1) - k - 1).choose (m + 1 - k) := by
    rw [show 2 * m + 1 + (m + 1 - k) = 3 * (m + 1) - k - 1 by omega]
    nth_rw 1 [← show 3 * (m + 1) - k - 1 - (m + 1 - k) = 2 * m + 1 by omega]
    exact Nat.choose_symm (by omega)
  rw [← tSeries_def, ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk, hsymm] at h
  exact h

/-- Vanishing $[x^n] t(x)^k = 0$ for `n < k`. -/
theorem coeff_tSeries_pow_of_lt (R : Type*) [CommRing R] {k n : ℕ} (h : n < k) :
    PowerSeries.coeff n (tSeries R ^ k) = 0 := by
  have ht : tSeries R = PowerSeries.X *
      ((PowerSeries.mk 1 : R⟦X⟧) ^ 2).subst (tSeries R) :=
    PowerSeries.lagrangeSeries_eq_X_mul_subst _ (isUnit_constantCoeff_mk_one_sq R)
  rw [ht, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ k ≤ n)]

/-- Rational-algebra Lagrange–Bürmann formula for $[x^n] t(x)^k$ (`main.tex:429`):
$[x^n] t(x)^k = \frac{k}{n} \binom{3n - k - 1}{n - k}$ for `1 ≤ k ≤ n`. -/
theorem coeff_tSeries_pow_rat (R : Type*) [CommRing R] [Algebra ℚ R] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    PowerSeries.coeff n (tSeries R ^ k) =
      algebraMap ℚ R (((k : ℚ) / n) * ((3 * n - k - 1).choose (n - k) : ℚ)) := by
  have h := congrArg (algebraMap ℚ R ((1 : ℚ) / n) * ·) (nsmul_coeff_tSeries_pow R hk hkn)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hncast : (n : R) = algebraMap ℚ R (n : ℚ) := by simp
  have hkcast : (k : R) = algebraMap ℚ R (k : ℚ) := by simp
  rw [nsmul_eq_mul, nsmul_eq_mul, hncast, hkcast, ← mul_assoc, ← map_mul,
    one_div_mul_cancel hn_ne, map_one, one_mul] at h
  rw [h, ← mul_assoc, ← map_mul, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  ring

/-- Binomial difference extraction `[t^{n-k}] (1 - 3t)/(1 - t)^{2n + 1}` (`main.tex:435`). -/
theorem coeff_one_sub_three_mul_invOneSubPow (R : Type*) [CommRing R] {k n : ℕ} (hkn : k ≤ n) :
    PowerSeries.coeff (n - k)
        ((1 - 3 * PowerSeries.X : R⟦X⟧) * (PowerSeries.invOneSubPow R (2 * n + 1)).val) =
      ((((3 * n - k).choose (n - k) : ℤ) -
        3 * (if n = k then 0 else ((3 * n - k - 1).choose (n - k - 1) : ℤ))) : R) := by
  have hsymm1 : (2 * n + (n - k)).choose (2 * n) = (3 * n - k).choose (n - k) := by
    rw [show 2 * n + (n - k) = 3 * n - k by omega]
    nth_rw 1 [← show 3 * n - k - (n - k) = 2 * n by omega]
    exact Nat.choose_symm (by omega)
  rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose R (2 * n), sub_mul, one_mul, mul_assoc,
    map_sub, PowerSeries.coeff_mk, hsymm1]
  by_cases hnk : n = k
  · simp only [hnk, Nat.sub_self, ↓reduceIte]
    rw [show (3 : R⟦X⟧) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, mul_zero, sub_zero]
    push_cast
    ring
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
    have hsymm2 : (2 * n + r).choose (2 * n) = (3 * n - k - 1).choose (n - k - 1) := by
      rw [show 2 * n + r = 3 * n - k - 1 by omega, show n - k - 1 = r by omega]
      nth_rw 1 [← show 3 * n - k - 1 - r = 2 * n by omega]
      exact Nat.choose_symm (by omega)
    have hcoeff2 : PowerSeries.coeff (n - k)
        ((3 : R⟦X⟧) * (PowerSeries.X *
          (PowerSeries.mk fun m ↦ (Nat.choose (2 * n + m) (2 * n) : R)))) =
        3 * ((3 * n - k - 1).choose (n - k - 1) : R) := by
      rw [show (3 : R⟦X⟧) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
      nth_rw 1 [hr]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, hsymm2]
    rw [hcoeff2, ite_eq_right hnk]
    push_cast
    rfl

/-- Binomial difference formula for $[x^n] t(x)^k$ (`main.tex:436`):
$[x^n] t(x)^k = \binom{3n - k}{n - k} - 3 \binom{3n - k - 1}{n - k - 1}$ for `k ≤ n`. -/
theorem coeff_tSeries_pow_eq_choose_sub_choose (R : Type*) [CommRing R] {k n : ℕ} (hkn : k ≤ n) :
    PowerSeries.coeff n (tSeries R ^ k) =
      ((((3 * n - k).choose (n - k) : ℤ) -
        3 * (if n = k then 0 else ((3 * n - k - 1).choose (n - k - 1) : ℤ))) : R) := by
  have h := coeff_tSeries_pow_mul_one_sub_zpow_nat R hkn (s := 0) (by omega)
  simp only [zpow_zero, Units.val_one, mul_one, sub_zero] at h
  rw [h, show ((3 * n - k : ℤ)).toNat = 3 * n - k by omega,
    show ((3 * n - k : ℤ) - 1).toNat = 3 * n - k - 1 by omega]

private lemma mul_raneyCatalan_three_eq_choose (m : ℕ) :
    (2 * m + 1) * Nat.raneyCatalan 3 m = (3 * m).choose m := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (3 * m))
  have h1 : (3 * m + 1).choose (m + 1) * (m + 1) = (3 * m + 1).choose m * (2 * m + 1) := by
    have h := Nat.choose_succ_right_eq (3 * m + 1) m
    rwa [show 3 * m + 1 - m = 2 * m + 1 by omega] at h
  have h2 : (3 * m + 1) * (3 * m).choose m = (3 * m + 1).choose (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (3 * m) m
  calc (3 * m + 1) * ((2 * m + 1) * Nat.raneyCatalan 3 m)
      = (2 * m + 1) * ((3 * m + 1) * Nat.raneyCatalan 3 m) := by ring
    _ = (2 * m + 1) * (3 * m + 1).choose m := by rw [Nat.mul_raneyCatalan_eq_choose]
    _ = (3 * m + 1) * (3 * m).choose m := by rw [mul_comm, ← h1, ← h2]

/-- Identification of `aSeq (3 * m) 0` with the 3-Raney–Catalan number `Nat.raneyCatalan 3 m`
(`main.tex:107–109, 138`). -/
theorem aSeq_three_mul_zero_eq_raneyCatalan (m : ℕ) :
    aSeq (3 * m) 0 = Nat.raneyCatalan 3 m := by
  have h0 := (phiSeries_zero_eq_invOneSubTSeriesZ ℤ).2
  have hc := congrArg (PowerSeries.coeff (3 * m)) h0
  rw [coeff_phiSeries, coeff_invOneSubTSeriesZ, ite_eq_left ⟨m, rfl⟩,
    Nat.mul_div_cancel_left _ (by decide), ← aSeq_zero_eq_cSeq_zero] at hc
  exact Nat.cast_injective (R := ℤ) hc

/-- Section 1 S-Motzkin count (`main.tex:107–109, 138`):
$a_{3m, 0} = \frac{1}{2m + 1} \binom{3m}{m}$. -/
theorem aSeq_three_mul_zero (m : ℕ) : aSeq (3 * m) 0 = (3 * m).choose m / (2 * m + 1) := by
  rw [aSeq_three_mul_zero_eq_raneyCatalan, ← mul_raneyCatalan_three_eq_choose,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

/-- Section 1 reverse S-Motzkin count (`main.tex:107–109, 138`):
$c_{3m, 0} = \frac{1}{2m + 1} \binom{3m}{m}$. -/
theorem cSeq_three_mul_zero (m : ℕ) : cSeq (3 * m) 0 = (3 * m).choose m / (2 * m + 1) := by
  rw [← aSeq_zero_eq_cSeq_zero, aSeq_three_mul_zero]

/-- Enumeration of full S-Motzkin paths of length $3m$ (`main.tex:107–109, 138`):
`Fintype.card (SMotzkinPath m) = (3 * m).choose m / (2 * m + 1)`. -/
theorem card_sMotzkinPath (m : ℕ) :
    Fintype.card (SMotzkinPath m) = (3 * m).choose m / (2 * m + 1) := by
  rw [← Fintype.card_congr (partialSMotzkinEvenThreeMulZeroEquiv m), ← aSeq_def,
    aSeq_three_mul_zero]

/-- Generating-function extraction for `a_{n,k}` (`main.tex:442–445`) via
`[t^r] (1-3t)/(1-t)^{2m+2}` and the repaired explicit binomial formula (`main.tex:446`):
$a_{n,k} = \binom{n+1}{(n-2k)/3} - 3 \binom{n}{(n-2k)/3 - 1}$ for `2 * k ≤ n`, `3 ∣ (n - 2 * k)`. -/
theorem aSeq_eq_choose_sub_choose {n k : ℕ} (hkn : 2 * k ≤ n) (hdvd : 3 ∣ (n - 2 * k)) :
    (aSeq n k : ℤ) =
      ((n + 1).choose ((n - 2 * k) / 3) : ℤ) -
        3 * (if (n - 2 * k) / 3 = 0 then 0 else (n.choose ((n - 2 * k) / 3 - 1) : ℤ)) := by
  obtain ⟨r, hr⟩ := hdvd
  let m : ℕ := r + k
  have hm3 : 3 * m = n + k := by omega
  have hmr : m - k = r := by omega
  have hrdiv : (n - 2 * k) / 3 = r := by rw [hr, Nat.mul_div_cancel_left _ (by decide)]
  have ha : (aSeq n k : ℤ) =
      PowerSeries.coeff m (tSeries ℤ ^ k * invOneSubTSeries ℤ) := by
    have hmul_x : PowerSeries.X ^ k * fSeries ℤ k =
        tSeriesZ ℤ ^ k * invOneSubTSeriesZ ℤ := by
      have h1 := congrArg (· * invOneSubTSeriesZ ℤ) (fSeries_eq_closed ℤ k).2
      calc PowerSeries.X ^ k * fSeries ℤ k
          = PowerSeries.X ^ k * fSeries ℤ k * ((1 - tSeriesZ ℤ) * invOneSubTSeriesZ ℤ) := by
            rw [one_sub_tSeriesZ_mul_invOneSubTSeriesZ, mul_one]
        _ = (PowerSeries.X ^ k * (1 - tSeriesZ ℤ) * fSeries ℤ k) * invOneSubTSeriesZ ℤ := by ring
        _ = tSeriesZ ℤ ^ k * invOneSubTSeriesZ ℤ := h1
    have hc := congrArg (PowerSeries.coeff (n + k)) hmul_x
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : k ≤ n + k),
      Nat.add_sub_cancel, coeff_fSeries] at hc
    have hsub : tSeriesZ ℤ ^ k * invOneSubTSeriesZ ℤ =
        (tSeries ℤ ^ k * invOneSubTSeries ℤ).subst (PowerSeries.X ^ 3) := by
      have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : ℤ⟦X⟧) := .X_pow (by decide)
      rw [← PowerSeries.coe_substAlgHom hX3, map_mul, map_pow, PowerSeries.coe_substAlgHom,
        ← tSeriesZ_def, ← invOneSubTSeriesZ_eq_subst]
    rw [hsub, PowerSeries.coeff_subst_X_pow (by decide), ite_eq_left ⟨m, hm3.symm⟩,
      hm3.symm, Nat.mul_div_cancel_left _ (by decide), Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hc
  have hextr := coeff_tSeries_pow_mul_one_sub_zpow_nat ℤ (a := k) (m := m) (by omega)
    (s := -1) (by omega)
  have hunit : (((isUnit_one_sub_tSeries ℤ).unit ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      invOneSubTSeries ℤ := by
    rw [zpow_neg_one, invOneSubTSeries_def]
  rw [hunit] at hextr
  rw [ha, hextr, hmr, hrdiv]
  have hmeq : m = k ↔ r = 0 := by omega
  have hn1 : ((3 * (m : ℤ) - k) - (-1 : ℤ)).toNat = n + 1 := by omega
  have hn0 : ((3 * (m : ℤ) - k) - (-1 : ℤ) - 1).toNat = n := by omega
  rw [hn0, hn1]
  by_cases hr0 : r = 0
  · simp [hmeq.mpr hr0, hr0]
  · simp [hmeq.not.mpr hr0, hr0]

/-- Nonnegativity bound ensuring exact natural-number subtraction in `aSeq_eq_nat_choose_sub`
for `2 * k ≤ n` and `3 ∣ (n - 2 * k)`. -/
theorem three_mul_choose_le_aSeq_choose {n k : ℕ} (hkn : 2 * k ≤ n) (hdvd : 3 ∣ (n - 2 * k)) :
    3 * (if (n - 2 * k) / 3 = 0 then 0 else n.choose ((n - 2 * k) / 3 - 1)) ≤
      (n + 1).choose ((n - 2 * k) / 3) := by
  have h := aSeq_eq_choose_sub_choose hkn hdvd
  have hnn : (0 : ℤ) ≤ (aSeq n k : ℤ) := Int.natCast_nonneg _
  split_ifs at h ⊢
  · simp
  · exact_mod_cast (by linarith :
      (3 * (n.choose ((n - 2 * k) / 3 - 1) : ℕ) : ℤ) ≤ ((n + 1).choose ((n - 2 * k) / 3) : ℤ))

/-- Natural-number form of the repaired explicit binomial formula for `a_{n,k}` (`main.tex:446`)
under `2 * k ≤ n` and `3 ∣ (n - 2 * k)`. -/
theorem aSeq_eq_nat_choose_sub {n k : ℕ} (hkn : 2 * k ≤ n) (hdvd : 3 ∣ (n - 2 * k)) :
    aSeq n k = (n + 1).choose ((n - 2 * k) / 3) -
      3 * (if (n - 2 * k) / 3 = 0 then 0 else n.choose ((n - 2 * k) / 3 - 1)) := by
  have hle := three_mul_choose_le_aSeq_choose hkn hdvd
  have h := aSeq_eq_choose_sub_choose hkn hdvd
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_sub hle, h]
  split_ifs <;> push_cast <;> ring

/-- Explicit binomial formula for `b_{n,k}` (`main.tex:452–456`):
$b_{n,k} = \binom{n+1}{(n-2k-1)/3} - 3 \binom{n}{(n-2k-1)/3 - 1}$ for `2 * k + 1 ≤ n`,
`3 ∣ (n - 2 * k - 1)`. -/
theorem bSeq_eq_choose_sub_choose {n k : ℕ} (hkn : 2 * k + 1 ≤ n)
    (hdvd : 3 ∣ (n - 2 * k - 1)) :
    (bSeq n k : ℤ) =
      ((n + 1).choose ((n - 2 * k - 1) / 3) : ℤ) -
        3 * (if (n - 2 * k - 1) / 3 = 0 then 0 else (n.choose ((n - 2 * k - 1) / 3 - 1) : ℤ)) := by
  obtain ⟨r, hr⟩ := hdvd
  let m : ℕ := r + (k + 1)
  have hm3 : 3 * m = n + k + 2 := by omega
  have hmr : m - (k + 1) = r := by omega
  have hrdiv : (n - 2 * k - 1) / 3 = r := by rw [hr, Nat.mul_div_cancel_left _ (by decide)]
  have hb : (bSeq n k : ℤ) = PowerSeries.coeff m (tSeries ℤ ^ (k + 1)) := by
    have hc := congrArg (PowerSeries.coeff (n + k + 2)) (gSeries_eq_closed ℤ k).2
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : k + 2 ≤ n + k + 2),
      show n + k + 2 - (k + 2) = n by omega, coeff_gSeries] at hc
    have hsub : tSeriesZ ℤ ^ (k + 1) = (tSeries ℤ ^ (k + 1)).subst (PowerSeries.X ^ 3) := by
      have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : ℤ⟦X⟧) := .X_pow (by decide)
      rw [← PowerSeries.coe_substAlgHom hX3, map_pow, PowerSeries.coe_substAlgHom, ← tSeriesZ_def]
    rw [hsub, PowerSeries.coeff_subst_X_pow (by decide), ite_eq_left ⟨m, hm3.symm⟩,
      hm3.symm, Nat.mul_div_cancel_left _ (by decide), Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hc
  have hextr := coeff_tSeries_pow_eq_choose_sub_choose ℤ (k := k + 1) (n := m) (by omega)
  rw [hb, hextr, hmr, hrdiv]
  have hmeq : m = k + 1 ↔ r = 0 := by omega
  have hn1 : 3 * m - (k + 1) = n + 1 := by omega
  have hn0 : 3 * m - (k + 1) - 1 = n := by omega
  rw [hn0, hn1]
  by_cases hr0 : r = 0
  · simp [hmeq.mpr hr0, hr0]
  · simp [hmeq.not.mpr hr0, hr0]

/-- Nonnegativity bound ensuring exact natural-number subtraction in `bSeq_eq_nat_choose_sub`
for `2 * k + 1 ≤ n` and `3 ∣ (n - 2 * k - 1)`. -/
theorem three_mul_choose_le_bSeq_choose {n k : ℕ} (hkn : 2 * k + 1 ≤ n)
    (hdvd : 3 ∣ (n - 2 * k - 1)) :
    3 * (if (n - 2 * k - 1) / 3 = 0 then 0 else n.choose ((n - 2 * k - 1) / 3 - 1)) ≤
      (n + 1).choose ((n - 2 * k - 1) / 3) := by
  have h := bSeq_eq_choose_sub_choose hkn hdvd
  have hnn : (0 : ℤ) ≤ (bSeq n k : ℤ) := Int.natCast_nonneg _
  split_ifs at h ⊢
  · simp
  · exact_mod_cast (by linarith :
      (3 * (n.choose ((n - 2 * k - 1) / 3 - 1) : ℕ) : ℤ) ≤
        ((n + 1).choose ((n - 2 * k - 1) / 3) : ℤ))

/-- Natural-number form of the explicit binomial formula for `b_{n,k}` (`main.tex:456`)
under `2 * k + 1 ≤ n` and `3 ∣ (n - 2 * k - 1)`. -/
theorem bSeq_eq_nat_choose_sub {n k : ℕ} (hkn : 2 * k + 1 ≤ n) (hdvd : 3 ∣ (n - 2 * k - 1)) :
    bSeq n k = (n + 1).choose ((n - 2 * k - 1) / 3) -
      3 * (if (n - 2 * k - 1) / 3 = 0 then 0 else n.choose ((n - 2 * k - 1) / 3 - 1)) := by
  have hle := three_mul_choose_le_bSeq_choose hkn hdvd
  have h := bSeq_eq_choose_sub_choose hkn hdvd
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_sub hle, h]
  split_ifs <;> push_cast <;> ring

/-- Invertibility of `tSeriesZ R - 1` in `R⟦X⟧`. -/
theorem isUnit_tSeriesZ_sub_one (R : Type*) [CommRing R] : IsUnit (tSeriesZ R - 1) := by
  rw [show tSeriesZ R - 1 = -(1 - tSeriesZ R) by ring]
  exact (isUnit_one_sub_tSeriesZ R).neg

private lemma subst_oneSubTSeries_zpow (s : ℤ) :
    (((isUnit_one_sub_tSeries ℤ).unit ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧).subst (PowerSeries.X ^ 3) =
      (((isUnit_one_sub_tSeriesZ ℤ).unit ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
  have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : ℤ⟦X⟧) := .X_pow (by decide)
  have h1 : (1 - tSeries ℤ).subst (PowerSeries.X ^ 3) = 1 - tSeriesZ ℤ := by
    rw [← PowerSeries.coe_substAlgHom hX3, map_sub, map_one, PowerSeries.coe_substAlgHom,
      ← tSeriesZ_def]
  have hhom : Units.map (PowerSeries.substAlgHom hX3).toRingHom.toMonoidHom
      (isUnit_one_sub_tSeries ℤ).unit = (isUnit_one_sub_tSeriesZ ℤ).unit :=
    Units.ext (by simpa [PowerSeries.coe_substAlgHom] using h1)
  have hzpow := congrArg (fun u : (ℤ⟦X⟧)ˣ ↦ ((u ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) hhom
  simpa [← map_zpow, PowerSeries.coe_substAlgHom] using hzpow

private lemma map_tSeriesZ_sub_one_unit_zpow {R : Type*} [CommRing R] (M : ℤ) :
    (((isUnit_tSeriesZ_sub_one ℤ).unit ^ M : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧).map (Int.castRingHom R) =
      (((isUnit_tSeriesZ_sub_one R).unit ^ M : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  have h1 : (tSeriesZ ℤ - 1).map (Int.castRingHom R) = tSeriesZ R - 1 := by
    rw [map_sub, map_one, map_tSeriesZ]
  have hhom : Units.map (PowerSeries.map (Int.castRingHom R)).toMonoidHom
      (isUnit_tSeriesZ_sub_one ℤ).unit = (isUnit_tSeriesZ_sub_one R).unit :=
    Units.ext (by simp [h1])
  have hzpow := congrArg (fun u : (R⟦X⟧)ˣ ↦ ((u ^ M : (R⟦X⟧)ˣ) : R⟦X⟧)) hhom
  simpa [← map_zpow] using hzpow

private lemma tSeriesZ_sub_one_unit_zpow_int (M : ℤ) :
    (((isUnit_tSeriesZ_sub_one ℤ).unit ^ M : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
      (Int.negOnePow M : ℤ) •
        ((((isUnit_one_sub_tSeries ℤ).unit ^ M : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧).subst
          (PowerSeries.X ^ 3 : ℤ⟦X⟧)) := by
  rw [subst_oneSubTSeries_zpow M]
  have hrel : (isUnit_tSeriesZ_sub_one ℤ).unit =
      (-1 : (ℤ⟦X⟧)ˣ) * (isUnit_one_sub_tSeriesZ ℤ).unit := by
    ext1
    change tSeriesZ ℤ - 1 = (-1 : ℤ⟦X⟧) * (1 - tSeriesZ ℤ)
    ring
  rw [hrel, mul_zpow, Units.val_mul]
  have hneg : ((((-1 : (ℤ⟦X⟧)ˣ) ^ M : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) = ((Int.negOnePow M : ℤ) : ℤ⟦X⟧) := by
    have hhom : Units.map (Int.castRingHom ℤ⟦X⟧).toMonoidHom (-1 : Units ℤ) = (-1 : (ℤ⟦X⟧)ˣ) := by
      ext1; simp
    have hpow : ((-1 : (ℤ⟦X⟧)ˣ) ^ M : (ℤ⟦X⟧)ˣ) =
        Units.map (Int.castRingHom ℤ⟦X⟧).toMonoidHom (Int.negOnePow M) := by
      rw [← hhom, ← map_zpow, Int.negOnePow_def]
    have hz := congrArg (fun u : (ℤ⟦X⟧)ˣ ↦ (u : ℤ⟦X⟧)) hpow
    simpa using hz
  rw [hneg, zsmul_eq_mul]

private lemma coeff_tSeriesZ_pow_mul_sub_one_zpow_int {n k : ℕ}
    (hk : k + 2 ≤ n) (hdvd : 3 ∣ (n + 2 * k + 1)) (M : ℤ) :
    PowerSeries.coeff (n + 2 * k + 1)
        (tSeriesZ ℤ ^ (k + 1) * (((isUnit_tSeriesZ_sub_one ℤ).unit ^ M : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
      (Int.negOnePow M : ℤ) *
        (Ring.choose ((n : ℤ) + k - M) ((n - k + 1) / 3 - 1) -
          3 * (if (n - k + 1) / 3 - 1 = 0 then 0 else
            Ring.choose ((n : ℤ) + k - M - 1) ((n - k + 1) / 3 - 2))) := by
  obtain ⟨m, hm⟩ := hdvd
  have hmk : k + 1 ≤ m := by omega
  let r : ℕ := m - (k + 1)
  have hrdiv : (n - k + 1) / 3 - 1 = r := by
    have h1 : n - k + 1 = 3 * (r + 1) := by omega
    rw [h1, Nat.mul_div_cancel_left _ (by decide), Nat.add_sub_cancel]
  have hrdiv2 : (n - k + 1) / 3 - 2 = r - 1 := by omega
  have hrewrite :
      tSeriesZ ℤ ^ (k + 1) * (((isUnit_tSeriesZ_sub_one ℤ).unit ^ M : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
        (Int.negOnePow M : ℤ) •
          ((tSeries ℤ ^ (k + 1) *
            (((isUnit_one_sub_tSeries ℤ).unit ^ M : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)).subst
              (PowerSeries.X ^ 3 : ℤ⟦X⟧)) := by
    have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : ℤ⟦X⟧) := .X_pow (by decide)
    rw [tSeriesZ_sub_one_unit_zpow_int M, mul_smul_comm]
    congr 1
    rw [← PowerSeries.coe_substAlgHom hX3, map_mul, map_pow, PowerSeries.coe_substAlgHom,
      ← tSeriesZ_def]
  rw [hrewrite, map_zsmul, PowerSeries.coeff_subst_X_pow (by decide), ite_eq_left ⟨m, hm⟩, hm,
    Nat.mul_div_cancel_left _ (by decide), Algebra.algebraMap_self, RingHom.id_apply,
    coeff_tSeries_pow_mul_one_sub_zpow_int hmk M, zsmul_eq_mul, Int.cast_id]
  have harg1 : (3 * (m : ℤ) - ((k + 1 : ℕ) : ℤ)) - M = (n : ℤ) + k - M := by
    push_cast; omega
  have harg2 : (3 * (m : ℤ) - ((k + 1 : ℕ) : ℤ)) - M - 1 = (n : ℤ) + k - M - 1 := by
    push_cast; omega
  rw [harg2, harg1, hrdiv, hrdiv2]
  by_cases hm_eq : m = k + 1
  · have hr0 : r = 0 := by omega
    simp only [hm_eq, hr0, ↓reduceIte, Nat.sub_self, Ring.choose_zero_right, mul_zero, sub_zero,
      mul_one]
  · have hr0 : r ≠ 0 := by omega
    simp only [hm_eq, hr0, ↓reduceIte]
    rfl

/-- Repaired coefficient extraction (`main.tex:481–485`) for all `n, k : ℕ` with `k + 2 ≤ n`,
`3 ∣ n + 2 * k + 1`, and arbitrary `M : ℤ`:
$[z^{n+2k+1}] t(z^3)^{k+1}(t(z^3) - 1)^M = (-1)^M \bigl[\binom{n + k - M}{r} -
3\binom{n + k - M - 1}{r - 1}\bigr]$ where $r = (n - k + 1)/3 - 1$. -/
theorem coeff_tSeriesZ_pow_mul_sub_one_zpow (R : Type*) [CommRing R] {n k : ℕ}
    (hk : k + 2 ≤ n) (hdvd : 3 ∣ (n + 2 * k + 1)) (M : ℤ) :
    PowerSeries.coeff (n + 2 * k + 1)
        (tSeriesZ R ^ (k + 1) * (((isUnit_tSeriesZ_sub_one R).unit ^ M : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      (((Int.negOnePow M : ℤ) *
        (Ring.choose ((n : ℤ) + k - M) ((n - k + 1) / 3 - 1) -
          3 * (if (n - k + 1) / 3 - 1 = 0 then 0 else
            Ring.choose ((n : ℤ) + k - M - 1) ((n - k + 1) / 3 - 2)))) : R) := by
  have hmap :
      (tSeriesZ ℤ ^ (k + 1) *
          (((isUnit_tSeriesZ_sub_one ℤ).unit ^ M : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)).map (Int.castRingHom R) =
        tSeriesZ R ^ (k + 1) *
          (((isUnit_tSeriesZ_sub_one R).unit ^ M : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [map_mul, map_pow, map_tSeriesZ, map_tSeriesZ_sub_one_unit_zpow M]
  rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom,
    coeff_tSeriesZ_pow_mul_sub_one_zpow_int hk hdvd M]
  push_cast
  rfl

/-- `Nat.choose` form of `coeff_tSeriesZ_pow_mul_sub_one_zpow` when `M ≤ 2 * ((n + 2 * k + 1) / 3)`
(in particular for every term `-1 ≤ M ≤ k - 1` of the `d_{n,k}` Girard–Waring expansion). -/
theorem coeff_tSeriesZ_pow_mul_sub_one_zpow_nat (R : Type*) [CommRing R] {n k : ℕ}
    (hk : k + 2 ≤ n) (hdvd : 3 ∣ (n + 2 * k + 1)) {M : ℤ}
    (hM : M ≤ 2 * (((n + 2 * k + 1) / 3 : ℕ) : ℤ)) :
    PowerSeries.coeff (n + 2 * k + 1)
        (tSeriesZ R ^ (k + 1) * (((isUnit_tSeriesZ_sub_one R).unit ^ M : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      (((Int.negOnePow M : ℤ) *
        ((((n : ℤ) + k - M).toNat.choose ((n - k + 1) / 3 - 1) : ℤ) -
          3 * (if (n - k + 1) / 3 - 1 = 0 then 0 else
            (((n : ℤ) + k - M - 1).toNat.choose ((n - k + 1) / 3 - 2) : ℤ)))) : R) := by
  rw [coeff_tSeriesZ_pow_mul_sub_one_zpow R hk hdvd M]
  obtain ⟨m, hm⟩ := hdvd
  have hmdiv : (n + 2 * k + 1) / 3 = m := by rw [hm, Nat.mul_div_cancel_left _ (by decide)]
  rw [hmdiv] at hM
  have h1 : 0 ≤ (n : ℤ) + k - M := by omega
  have hc1 : (n : ℤ) + k - M = ((((n : ℤ) + k - M).toNat : ℕ) : ℤ) :=
    (Int.toNat_of_nonneg h1).symm
  by_cases hr0 : (n - k + 1) / 3 - 1 = 0
  · simp only [hr0, ↓reduceIte, Ring.choose_zero_right, Nat.choose_zero_right, Nat.cast_one,
      Int.cast_one]
  · have h2 : 0 ≤ (n : ℤ) + k - M - 1 := by omega
    have hc2 : (n : ℤ) + k - M - 1 = ((((n : ℤ) + k - M - 1).toNat : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg h2).symm
    simp only [hr0, ↓reduceIte]
    rw [hc2, hc1, Ring.choose_natCast, Ring.choose_natCast]
    push_cast
    rfl

/-- Double Girard–Waring power-series expansion for `d_{n,k}` (`main.tex:477`):
$d_{n,k} = [z^{n+2k+1}] \sum_{i=0}^{\lfloor k/2 \rfloor} \sum_{j=0}^{k-2i}
(-1)^{i+j+1} \binom{k-i}{i} \binom{k-2i}{j} t^{k+1} (t - 1)^{2i + j - 1}$. -/
theorem dSeq_eq_double_sum (n k : ℕ) :
    (dSeq n k : ℤ) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        ∑ j ∈ Finset.range (k - 2 * i + 1),
          (-1 : ℤ) ^ (i + j + 1) * ((k - i).choose i : ℤ) * ((k - 2 * i).choose j : ℤ) *
            PowerSeries.coeff (n + 2 * k + 1)
              (tSeriesZ ℤ ^ (k + 1) *
                (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (((2 * i + j : ℕ) : ℤ) - 1) :
                  (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
  have hmul : PowerSeries.X ^ (2 * k + 1) * psiSeries ℤ k =
      -(tSeriesZ ℤ ^ (k + 1) * (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        dicksonTwoT (tSeriesZ ℤ) k) := by
    have hinv : -(((isUnit_tSeriesZ_sub_one ℤ).unit ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) =
        invOneSubTSeriesZ ℤ := by
      let v : (ℤ⟦X⟧)ˣ := (isUnit_tSeriesZ_sub_one ℤ).unit
      have hv : (v : ℤ⟦X⟧) = tSeriesZ ℤ - 1 := IsUnit.unit_spec _
      have hmul_v : (1 - tSeriesZ ℤ) * (-(↑(v⁻¹) : ℤ⟦X⟧)) = 1 := by
        calc (1 - tSeriesZ ℤ) * (-(↑(v⁻¹) : ℤ⟦X⟧))
            = (-(1 - tSeriesZ ℤ)) * (↑(v⁻¹) : ℤ⟦X⟧) := by ring
          _ = (v : ℤ⟦X⟧) * (↑(v⁻¹) : ℤ⟦X⟧) := by rw [hv]; ring
          _ = 1 := v.mul_inv
      apply (isUnit_one_sub_tSeriesZ ℤ).mul_left_cancel
      rw [one_sub_tSeriesZ_mul_invOneSubTSeriesZ, zpow_neg_one]
      exact hmul_v
    have hneg : -(tSeriesZ ℤ ^ (k + 1) *
          (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
          dicksonTwoT (tSeriesZ ℤ) k) =
        tSeriesZ ℤ ^ (k + 1) * invOneSubTSeriesZ ℤ * dicksonTwoT (tSeriesZ ℤ) k := by
      rw [← hinv]; ring
    rw [hneg]
    have hc := congrArg (· * invOneSubTSeriesZ ℤ) (psiSeries_eq_closed ℤ k)
    calc PowerSeries.X ^ (2 * k + 1) * psiSeries ℤ k
        = (PowerSeries.X ^ (2 * k + 1) * psiSeries ℤ k) *
            ((1 - tSeriesZ ℤ) * invOneSubTSeriesZ ℤ) := by
          rw [one_sub_tSeriesZ_mul_invOneSubTSeriesZ, mul_one]
      _ = (PowerSeries.X ^ (2 * k + 1) * (1 - tSeriesZ ℤ) * psiSeries ℤ k) *
            invOneSubTSeriesZ ℤ := by ring
      _ = tSeriesZ ℤ ^ (k + 1) * dicksonTwoT (tSeriesZ ℤ) k * invOneSubTSeriesZ ℤ := hc
      _ = tSeriesZ ℤ ^ (k + 1) * invOneSubTSeriesZ ℤ * dicksonTwoT (tSeriesZ ℤ) k := by ring
  have hd : (dSeq n k : ℤ) = PowerSeries.coeff (n + 2 * k + 1)
      (PowerSeries.X ^ (2 * k + 1) * psiSeries ℤ k) := by
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : 2 * k + 1 ≤ n + 2 * k + 1),
      show n + 2 * k + 1 - (2 * k + 1) = n by omega, coeff_psiSeries]
  rw [hd, hmul]
  have hdick : dicksonTwoT (tSeriesZ ℤ) k =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : ℤ⟦X⟧) ^ (i + k) * ((k - i).choose i : ℤ⟦X⟧) * (tSeriesZ ℤ - 2) ^ (k - 2 * i) *
          (tSeriesZ ℤ - 1) ^ (2 * i) := dickson_two_prodinger_eval (tSeriesZ ℤ) k
  have hbin : ∀ i ∈ Finset.range (k / 2 + 1),
      (tSeriesZ ℤ - 2) ^ (k - 2 * i) =
        ∑ j ∈ Finset.range (k - 2 * i + 1),
          ((k - 2 * i).choose j : ℤ⟦X⟧) * (-1 : ℤ⟦X⟧) ^ (k - 2 * i - j) *
            (tSeriesZ ℤ - 1) ^ j := fun i _ ↦ by
    rw [show (tSeriesZ ℤ - 2 : ℤ⟦X⟧) = (tSeriesZ ℤ - 1) + (-1) by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hexp_pow : ∀ i j : ℕ,
      (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
          ((tSeriesZ ℤ - 1) ^ j * (tSeriesZ ℤ - 1) ^ (2 * i)) =
        (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (((2 * i + j : ℕ) : ℤ) - 1) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
    intro i j
    let v : (ℤ⟦X⟧)ˣ := (isUnit_tSeriesZ_sub_one ℤ).unit
    have hv : (tSeriesZ ℤ - 1 : ℤ⟦X⟧) = (v : ℤ⟦X⟧) := (IsUnit.unit_spec _).symm
    have hpow_j : (tSeriesZ ℤ - 1 : ℤ⟦X⟧) ^ j = ((v ^ (j : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, hv]
    have hpow_2i : (tSeriesZ ℤ - 1 : ℤ⟦X⟧) ^ (2 * i) =
        ((v ^ ((2 * i : ℕ) : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, hv]
    rw [hpow_j, hpow_2i]
    change ((v ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        (((v ^ (j : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * ((v ^ ((2 * i : ℕ) : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
      ((v ^ (((2 * i + j : ℕ) : ℤ) - 1) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2; push_cast; ring
  have hsum_eq :
      -(tSeriesZ ℤ ^ (k + 1) * (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
        dicksonTwoT (tSeriesZ ℤ) k) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        ∑ j ∈ Finset.range (k - 2 * i + 1),
          ((-1 : ℤ) ^ (i + j + 1) * ((k - i).choose i : ℤ) * ((k - 2 * i).choose j : ℤ)) •
            (tSeriesZ ℤ ^ (k + 1) *
              (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (((2 * i + j : ℕ) : ℤ) - 1) :
                (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by
    rw [hdick, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hbin i hi, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_le : 2 * i ≤ k := by simp only [Finset.mem_range] at hi; omega
    have hj_le : j ≤ k - 2 * i := by simp only [Finset.mem_range] at hj; omega
    have hsign : -((-1 : ℤ⟦X⟧) ^ (i + k) * (-1 : ℤ⟦X⟧) ^ (k - 2 * i - j)) =
        (-1 : ℤ⟦X⟧) ^ (i + j + 1) := by
      rw [← pow_add, show (-1 : ℤ⟦X⟧) ^ (i + j + 1) = -((-1 : ℤ⟦X⟧) ^ (i + j)) by
        rw [pow_succ]; ring]
      congr 1
      have hpar : (i + k) + (k - 2 * i - j) + (i + j) = 2 * k := by omega
      have h2k : (-1 : ℤ⟦X⟧) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      have hmul_sq : (-1 : ℤ⟦X⟧) ^ (i + j) * (-1 : ℤ⟦X⟧) ^ (i + j) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℤ⟦X⟧) ^ (i + k + (k - 2 * i - j))
          = (-1 : ℤ⟦X⟧) ^ (i + k + (k - 2 * i - j)) *
              ((-1 : ℤ⟦X⟧) ^ (i + j) * (-1 : ℤ⟦X⟧) ^ (i + j)) := by rw [hmul_sq, mul_one]
        _ = (-1 : ℤ⟦X⟧) ^ ((i + k + (k - 2 * i - j)) + (i + j)) * (-1 : ℤ⟦X⟧) ^ (i + j) := by
            rw [← mul_assoc, ← pow_add]
        _ = (-1 : ℤ⟦X⟧) ^ (i + j) := by rw [hpar, h2k, one_mul]
    rw [zsmul_eq_mul]
    push_cast
    calc -(tSeriesZ ℤ ^ (k + 1) *
            (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
            ((-1 : ℤ⟦X⟧) ^ (i + k) * ((k - i).choose i : ℤ⟦X⟧) *
              (((k - 2 * i).choose j : ℤ⟦X⟧) * (-1 : ℤ⟦X⟧) ^ (k - 2 * i - j) *
                (tSeriesZ ℤ - 1) ^ j) * (tSeriesZ ℤ - 1) ^ (2 * i)))
        = -((-1 : ℤ⟦X⟧) ^ (i + k) * (-1 : ℤ⟦X⟧) ^ (k - 2 * i - j)) *
            ((k - i).choose i : ℤ⟦X⟧) * ((k - 2 * i).choose j : ℤ⟦X⟧) *
            (tSeriesZ ℤ ^ (k + 1) *
              ((((isUnit_tSeriesZ_sub_one ℤ).unit ^ (-1 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
                ((tSeriesZ ℤ - 1) ^ j * (tSeriesZ ℤ - 1) ^ (2 * i)))) := by ring
      _ = (-1 : ℤ⟦X⟧) ^ (i + j + 1) * ((k - i).choose i : ℤ⟦X⟧) *
            ((k - 2 * i).choose j : ℤ⟦X⟧) *
            (tSeriesZ ℤ ^ (k + 1) *
              (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (((2 * i + j : ℕ) : ℤ) - 1) :
                (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) := by rw [hsign, hexp_pow]
  rw [hsum_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

/-- Explicit double binomial sum for `d_{n,k}` when `k + 2 ≤ n` and `3 ∣ (n + 2 * k + 1)`
(`main.tex:477, 485` repaired). -/
theorem dSeq_eq_choose_double_sum {n k : ℕ} (hk : k + 2 ≤ n) (hdvd : 3 ∣ (n + 2 * k + 1)) :
    (dSeq n k : ℤ) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        ∑ j ∈ Finset.range (k - 2 * i + 1),
          (-1 : ℤ) ^ (i + j + 1) * ((k - i).choose i : ℤ) * ((k - 2 * i).choose j : ℤ) *
            ((Int.negOnePow (((2 * i + j : ℕ) : ℤ) - 1) : ℤ) *
              ((((n : ℤ) + k - (((2 * i + j : ℕ) : ℤ) - 1)).toNat.choose
                  ((n - k + 1) / 3 - 1) : ℤ) -
                3 * (if (n - k + 1) / 3 - 1 = 0 then 0 else
                  (((n : ℤ) + k - (((2 * i + j : ℕ) : ℤ) - 1) - 1).toNat.choose
                    ((n - k + 1) / 3 - 2) : ℤ)))) := by
  rw [dSeq_eq_double_sum]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hi_le : 2 * i ≤ k := by simp only [Finset.mem_range] at hi; omega
  have hj_le : j ≤ k - 2 * i := by simp only [Finset.mem_range] at hj; omega
  have hm_ge : k + 1 ≤ (n + 2 * k + 1) / 3 := by
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, Nat.mul_div_cancel_left _ (by decide)]
    omega
  have hM : (((2 * i + j : ℕ) : ℤ) - 1) ≤ 2 * (((n + 2 * k + 1) / 3 : ℕ) : ℤ) := by omega
  rw [coeff_tSeriesZ_pow_mul_sub_one_zpow_nat ℤ hk hdvd hM]
  push_cast
  rfl

end Section1And4ExplicitFormulas

end Papers.arxiv_2012_01178
