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

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Papers.arxiv_2012_01178.GeneratingFunctions
public import TauCeti.RingTheory.Polynomial.Dickson

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-!
# Lagrange Parameterization and Closed-Form Generating Series

Formalization of the Lagrange parameter $t(x)$ solving $t(1 - t)^2 = x$ over any commutative ring
`R`, the identification of $(1 - t(x))^{-1}$ with `PowerSeries.raneyCatalanSeries 3`, the
substituted series $t(X^3)$ and $u(X) = (1 - t(X^3))^{-2}$, and the algebraic closed-form series
identities for `fSeries`, `gSeries`, `phiSeries`, and `psiSeries`.

## Main declarations

* `Papers.arxiv_2012_01178.tSeries`, `Papers.arxiv_2012_01178.invOneSubTSeries`: Lagrange parameter
  $t(x)$ solving $t(1 - t)^2 = x$ and $(1 - t(x))^{-1}$, identified with
  `PowerSeries.raneyCatalanSeries 3` in `invOneSubTSeries_eq_raneyCatalanSeries`.
* `Papers.arxiv_2012_01178.tSeriesZ`, `Papers.arxiv_2012_01178.invOneSubTSeriesZ`,
  `Papers.arxiv_2012_01178.uSeriesZ`: substituted series $t(X^3)$, $(1 - t(X^3))^{-1}$, and
  $(1 - t(X^3))^{-2}$ with `tSeriesZ_eq_X_pow_three_mul_uSeriesZ`.
* `Papers.arxiv_2012_01178.fSeries_eq_closed`, `Papers.arxiv_2012_01178.gSeries_eq_closed`:
  closed-form series identities for $f_k(X)$ and $g_k(X)$.
* `Papers.arxiv_2012_01178.dicksonTwoT`, `Papers.arxiv_2012_01178.psiSeries_phiSeries_eq_closed`,
  `Papers.arxiv_2012_01178.psiSeries_eq_closed`,
  `Papers.arxiv_2012_01178.phiSeries_zero_eq_invOneSubTSeriesZ`,
  `Papers.arxiv_2012_01178.phiSeries_succ_eq_psiSeries`: closed-form series identities for
  $\psi_k(X)$ and $\varphi_k(X)$.

## Source correspondence

Sections 2 and 3 of `main.tex` (`arXiv:2012.01178v2`):
* Section 2 (`lines 265, 295–304`): `tSeries`, `tSeriesZ`, `fSeries_eq_closed`, `gSeries_eq_closed`.
* Section 3 (`lines 366, 411–421`): `dicksonTwoT`, `psiSeries_phiSeries_eq_closed`,
  `psiSeries_eq_closed`, `phiSeries_zero_eq_invOneSubTSeriesZ`, `phiSeries_succ_eq_psiSeries`.

## Formalization notes

* `main.tex`, `line 366`: writes $\varphi_0 = z^2 / (1 - t) = f_0$
  rather than $\varphi_0 = f_0 = 1 / (1 - t)$ with $z^2 \varphi_0 = z^2 / (1 - t)$. Formalized
  with $\varphi_0 = (1 - t(X^3))^{-1}$ in `phiSeries_zero_eq_invOneSubTSeriesZ`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01178

open scoped PowerSeries

section TSeries

variable (R : Type*) [CommRing R]

/-- Invertibility of the constant coefficient of `(PowerSeries.mk 1 : R⟦X⟧) ^ 2`. -/
theorem isUnit_constantCoeff_mk_one_sq :
    IsUnit (PowerSeries.constantCoeff ((PowerSeries.mk 1 : R⟦X⟧) ^ 2)) := by
  rw [map_pow, PowerSeries.constantCoeff_mk]
  simp

/-- The formal Lagrange series $t(x) \in R\llbracket x \rrbracket$ solving $t(1 - t)^2 = x$ with
$t(0) = 0$. -/
noncomputable def tSeries : R⟦X⟧ :=
  PowerSeries.lagrangeSeries ((PowerSeries.mk 1 : R⟦X⟧) ^ 2)
    (isUnit_constantCoeff_mk_one_sq R)

theorem tSeries_def :
    tSeries R = PowerSeries.lagrangeSeries ((PowerSeries.mk 1 : R⟦X⟧) ^ 2)
      (isUnit_constantCoeff_mk_one_sq R) := rfl

@[simp, grind =] theorem constantCoeff_tSeries :
    PowerSeries.constantCoeff (tSeries R) = 0 :=
  PowerSeries.constantCoeff_lagrangeSeries _ _

theorem hasSubst_tSeries : PowerSeries.HasSubst (tSeries R) :=
  .of_constantCoeff_zero' (constantCoeff_tSeries R)

/-- Functional equation $t(x)(1 - t(x))^2 = x$ in $R\llbracket x \rrbracket$. -/
theorem tSeries_mul_one_sub_sq : tSeries R * (1 - tSeries R) ^ 2 = PowerSeries.X := by
  have hT := hasSubst_tSeries R
  have hT_eq : tSeries R = PowerSeries.X * ((PowerSeries.mk 1 : R⟦X⟧) ^ 2).subst (tSeries R) :=
    PowerSeries.lagrangeSeries_eq_X_mul_subst _ (isUnit_constantCoeff_mk_one_sq R)
  have hsq : ((1 - PowerSeries.X : R⟦X⟧) ^ 2) * (PowerSeries.mk 1 : R⟦X⟧) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
  have hsub := congrArg (PowerSeries.substAlgHom hT) hsq
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hT] at hsub
  calc tSeries R * (1 - tSeries R) ^ 2
      = (PowerSeries.X * ((PowerSeries.mk 1 : R⟦X⟧) ^ 2).subst (tSeries R)) *
          (1 - tSeries R) ^ 2 := by conv_lhs => arg 1; rw [hT_eq]
    _ = PowerSeries.X * ((1 - tSeries R) ^ 2 *
          ((PowerSeries.mk 1 : R⟦X⟧) ^ 2).subst (tSeries R)) := by ring
    _ = PowerSeries.X := by rw [hsub, mul_one]

/-- `1 - tSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_tSeries : IsUnit (1 - tSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, constantCoeff_tSeries, sub_zero]
  exact isUnit_one

/-- Multiplicative inverse $(1 - t(x))^{-1}$ of $1 - t(x)$ in $R\llbracket x \rrbracket$. -/
noncomputable def invOneSubTSeries : R⟦X⟧ := ↑((isUnit_one_sub_tSeries R).unit⁻¹)

theorem invOneSubTSeries_def :
    invOneSubTSeries R = ↑((isUnit_one_sub_tSeries R).unit⁻¹) := rfl

@[simp] theorem one_sub_tSeries_mul_invOneSubTSeries :
    (1 - tSeries R) * invOneSubTSeries R = 1 := by
  let u : (R⟦X⟧)ˣ := (isUnit_one_sub_tSeries R).unit
  have hu : (u : R⟦X⟧) = 1 - tSeries R := IsUnit.unit_spec _
  rw [invOneSubTSeries_def]
  change (1 - tSeries R) * (↑(u⁻¹) : R⟦X⟧) = 1
  rw [← hu, u.mul_inv]

@[simp] theorem invOneSubTSeries_mul_one_sub_tSeries :
    invOneSubTSeries R * (1 - tSeries R) = 1 := by
  rw [mul_comm, one_sub_tSeries_mul_invOneSubTSeries]

end TSeries

section TSeriesMapsAndUniqueness

/-- Uniqueness characterization of `tSeries R` as the unique series with zero constant term
solving $T(1 - T)^2 = X$. -/
theorem eq_tSeries_iff {R : Type*} [CommRing R] {T : R⟦X⟧} :
    T = tSeries R ↔ PowerSeries.constantCoeff T = 0 ∧ T * (1 - T) ^ 2 = PowerSeries.X := by
  constructor
  · rintro rfl; exact ⟨constantCoeff_tSeries R, tSeries_mul_one_sub_sq R⟩
  · rintro ⟨hT0, hTeq⟩
    have hT : PowerSeries.HasSubst T := .of_constantCoeff_zero' hT0
    have hsq : ((1 - PowerSeries.X : R⟦X⟧) ^ 2) * (PowerSeries.mk 1 : R⟦X⟧) ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
    have hsub := congrArg (PowerSeries.substAlgHom hT) hsq
    rw [map_mul, map_pow, map_sub, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hT] at hsub
    refine (PowerSeries.eq_lagrangeSeries_iff _ (isUnit_constantCoeff_mk_one_sq R)).mpr ⟨hT0, ?_⟩
    calc T = T * ((1 - T) ^ 2 * ((PowerSeries.mk 1 : R⟦X⟧) ^ 2).subst T) := by rw [hsub, mul_one]
      _ = (T * (1 - T) ^ 2) * ((PowerSeries.mk 1 : R⟦X⟧) ^ 2).subst T := by ring
      _ = PowerSeries.X * ((PowerSeries.mk 1 : R⟦X⟧) ^ 2).subst T := by rw [hTeq]

@[simp] theorem map_tSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (tSeries R).map f = tSeries S := by
  rw [tSeries_def, PowerSeries.map_lagrangeSeries]
  congr 1
  rw [map_pow]
  congr 2
  ext n
  simp

/-- Identification of $(1 - t(x))^{-1}$ with the ternary Raney Fuss–Catalan series
`PowerSeries.raneyCatalanSeries 3` cast into `R⟦X⟧`. -/
theorem invOneSubTSeries_eq_raneyCatalanSeries (R : Type*) [CommRing R] :
    invOneSubTSeries R = (PowerSeries.raneyCatalanSeries 3).map (Nat.castRingHom R) := by
  let G : R⟦X⟧ := (PowerSeries.raneyCatalanSeries 3).map (Nat.castRingHom R)
  have hG_eq : G = 1 + PowerSeries.X * G ^ 3 :=
    (PowerSeries.eq_map_raneyCatalanSeries_iff (R := R) 3).mp rfl
  let T : R⟦X⟧ := PowerSeries.X * G ^ 2
  have h1sub : (1 - T) * G = 1 := by
    calc (1 - T) * G = G - PowerSeries.X * G ^ 3 := by dsimp [T]; ring
      _ = 1 := by linear_combination hG_eq
  have hT_eq : T = tSeries R := by
    refine eq_tSeries_iff.mpr ⟨by simp [T], ?_⟩
    calc T * (1 - T) ^ 2 = (PowerSeries.X * G ^ 2) * (1 - T) ^ 2 := rfl
      _ = PowerSeries.X * ((1 - T) * G) ^ 2 := by ring
      _ = PowerSeries.X := by rw [h1sub, one_pow, mul_one]
  rw [hT_eq] at h1sub
  calc invOneSubTSeries R = invOneSubTSeries R * ((1 - tSeries R) * G) := by rw [h1sub, mul_one]
    _ = (invOneSubTSeries R * (1 - tSeries R)) * G := by rw [mul_assoc]
    _ = G := by rw [invOneSubTSeries_mul_one_sub_tSeries, one_mul]

@[simp, grind =] theorem coeff_invOneSubTSeries {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (invOneSubTSeries R) = (Nat.raneyCatalan 3 n : R) := by
  rw [invOneSubTSeries_eq_raneyCatalanSeries, PowerSeries.coeff_map,
    PowerSeries.coeff_raneyCatalanSeries, Nat.coe_castRingHom]

end TSeriesMapsAndUniqueness

section SubstitutedSeries

variable (R : Type*) [CommRing R]

/-- Substituted Lagrange parameter $t(z^3) \in R\llbracket z \rrbracket$. -/
noncomputable def tSeriesZ : R⟦X⟧ := (tSeries R).subst (PowerSeries.X ^ 3)

theorem tSeriesZ_def : tSeriesZ R = (tSeries R).subst (PowerSeries.X ^ 3) := rfl

@[simp, grind =] theorem constantCoeff_tSeriesZ :
    PowerSeries.constantCoeff (tSeriesZ R) = 0 := by
  rw [tSeriesZ_def, PowerSeries.constantCoeff_subst_X_pow (by decide),
    Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_tSeries]

theorem hasSubst_tSeriesZ : PowerSeries.HasSubst (tSeriesZ R) :=
  .of_constantCoeff_zero' (constantCoeff_tSeriesZ R)

/-- Functional equation $t(z^3)(1 - t(z^3))^2 = z^3$ in $R\llbracket z \rrbracket$. -/
theorem tSeriesZ_mul_one_sub_sq :
    tSeriesZ R * (1 - tSeriesZ R) ^ 2 = PowerSeries.X ^ 3 := by
  have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : R⟦X⟧) := .X_pow (by decide)
  have h := congrArg (PowerSeries.substAlgHom hX3) (tSeries_mul_one_sub_sq R)
  simpa only [map_mul, map_pow, map_sub, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hX3, ← tSeriesZ_def] using h

/-- `1 - tSeriesZ R` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_tSeriesZ : IsUnit (1 - tSeriesZ R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, constantCoeff_tSeriesZ, sub_zero]
  exact isUnit_one

/-- Series $(1 - t(z^3))^{-1} \in R\llbracket z \rrbracket$. -/
noncomputable def invOneSubTSeriesZ : R⟦X⟧ := ↑((isUnit_one_sub_tSeriesZ R).unit⁻¹)

/-- Squared inverse $u(z) = (1 - t(z^3))^{-2} \in R\llbracket z \rrbracket$, satisfying
$t(z^3) = z^3 u(z)$. -/
noncomputable def uSeriesZ : R⟦X⟧ := invOneSubTSeriesZ R ^ 2

theorem invOneSubTSeriesZ_def :
    invOneSubTSeriesZ R = ↑((isUnit_one_sub_tSeriesZ R).unit⁻¹) := rfl

theorem uSeriesZ_def : uSeriesZ R = invOneSubTSeriesZ R ^ 2 := rfl

@[simp] theorem one_sub_tSeriesZ_mul_invOneSubTSeriesZ :
    (1 - tSeriesZ R) * invOneSubTSeriesZ R = 1 := by
  let u : (R⟦X⟧)ˣ := (isUnit_one_sub_tSeriesZ R).unit
  have hu : (u : R⟦X⟧) = 1 - tSeriesZ R := IsUnit.unit_spec _
  rw [invOneSubTSeriesZ_def]
  change (1 - tSeriesZ R) * (↑(u⁻¹) : R⟦X⟧) = 1
  rw [← hu, u.mul_inv]

@[simp] theorem invOneSubTSeriesZ_mul_one_sub_tSeriesZ :
    invOneSubTSeriesZ R * (1 - tSeriesZ R) = 1 := by
  rw [mul_comm, one_sub_tSeriesZ_mul_invOneSubTSeriesZ]

@[simp] theorem constantCoeff_invOneSubTSeriesZ :
    PowerSeries.constantCoeff (invOneSubTSeriesZ R) = 1 := by
  have hc := congrArg PowerSeries.constantCoeff (one_sub_tSeriesZ_mul_invOneSubTSeriesZ R)
  rw [map_mul, map_sub, map_one, constantCoeff_tSeriesZ, sub_zero, one_mul] at hc
  exact hc

@[simp] theorem constantCoeff_uSeriesZ :
    PowerSeries.constantCoeff (uSeriesZ R) = 1 := by
  simp [uSeriesZ_def]

theorem invOneSubTSeriesZ_eq_subst :
    invOneSubTSeriesZ R = (invOneSubTSeries R).subst (PowerSeries.X ^ 3) := by
  have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : R⟦X⟧) := .X_pow (by decide)
  have hmul : (1 - tSeriesZ R) * (invOneSubTSeries R).subst (PowerSeries.X ^ 3) = 1 := by
    have h := congrArg (PowerSeries.substAlgHom hX3) (one_sub_tSeries_mul_invOneSubTSeries R)
    simpa only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom, ← tSeriesZ_def] using h
  calc invOneSubTSeriesZ R = invOneSubTSeriesZ R * ((1 - tSeriesZ R) *
        (invOneSubTSeries R).subst (PowerSeries.X ^ 3)) := by rw [hmul, mul_one]
    _ = (invOneSubTSeriesZ R * (1 - tSeriesZ R)) *
        (invOneSubTSeries R).subst (PowerSeries.X ^ 3) := by rw [mul_assoc]
    _ = (invOneSubTSeries R).subst (PowerSeries.X ^ 3) := by
        rw [invOneSubTSeriesZ_mul_one_sub_tSeriesZ, one_mul]

/-- Factorization $t(z^3) = z^3 (1 - t(z^3))^{-2}$ in $R\llbracket z \rrbracket$. -/
theorem tSeriesZ_eq_X_pow_three_mul_uSeriesZ :
    tSeriesZ R = PowerSeries.X ^ 3 * uSeriesZ R := by
  have h := congrArg (· * uSeriesZ R) (tSeriesZ_mul_one_sub_sq R)
  have hu : (1 - tSeriesZ R) ^ 2 * uSeriesZ R = 1 := by
    rw [uSeriesZ_def, ← mul_pow, one_sub_tSeriesZ_mul_invOneSubTSeriesZ, one_pow]
  simpa only [mul_assoc, hu, mul_one] using h

@[simp] theorem coeff_tSeriesZ (n : ℕ) :
    PowerSeries.coeff n (tSeriesZ R) =
      if 3 ∣ n then PowerSeries.coeff (n / 3) (tSeries R) else 0 := by
  rw [tSeriesZ_def, PowerSeries.coeff_subst_X_pow (by decide),
    Algebra.algebraMap_self, RingHom.id_apply]

@[simp] theorem coeff_invOneSubTSeriesZ (n : ℕ) :
    PowerSeries.coeff n (invOneSubTSeriesZ R) =
      if 3 ∣ n then (Nat.raneyCatalan 3 (n / 3) : R) else 0 := by
  rw [invOneSubTSeriesZ_eq_subst, PowerSeries.coeff_subst_X_pow (by decide),
    Algebra.algebraMap_self, RingHom.id_apply, coeff_invOneSubTSeries]

end SubstitutedSeries

section SubstitutedSeriesMaps

@[simp] theorem map_tSeriesZ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (tSeriesZ R).map f = tSeriesZ S := by
  rw [tSeriesZ_def, PowerSeries.map, PowerSeries.map_subst (PowerSeries.HasSubst.X_pow (by decide)),
    ← PowerSeries.map, map_tSeries, map_pow, PowerSeries.map_X, ← tSeriesZ_def]

@[simp] theorem map_invOneSubTSeriesZ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (invOneSubTSeriesZ R).map f = invOneSubTSeriesZ S := by
  ext n
  rw [PowerSeries.coeff_map, coeff_invOneSubTSeriesZ, coeff_invOneSubTSeriesZ]
  split_ifs <;> simp

@[simp] theorem map_uSeriesZ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (uSeriesZ R).map f = uSeriesZ S := by
  rw [uSeriesZ_def, map_pow, map_invOneSubTSeriesZ, ← uSeriesZ_def]

end SubstitutedSeriesMaps

section ClosedForms

/-- Polynomial Dickson factor `(Polynomial.dickson 2 ((1 - t)^2) k).eval (2 - t)` appearing in
$\psi_k$ and $\varphi_k$. -/
noncomputable def dicksonTwoT {S : Type*} [CommRing S] (t : S) (k : ℕ) : S :=
  (Polynomial.dickson 2 ((1 - t) ^ 2) k).eval (2 - t)

theorem dicksonTwoT_def {S : Type*} [CommRing S] (t : S) (k : ℕ) :
    dicksonTwoT t k = (Polynomial.dickson 2 ((1 - t) ^ 2) k).eval (2 - t) := rfl

@[simp] theorem dicksonTwoT_zero {S : Type*} [CommRing S] (t : S) : dicksonTwoT t 0 = 1 := by
  rw [dicksonTwoT_def, Polynomial.dickson_zero]
  simp only [Nat.cast_ofNat, Polynomial.eval_sub, Polynomial.eval_ofNat]
  ring

@[simp] theorem dicksonTwoT_one {S : Type*} [CommRing S] (t : S) :
    dicksonTwoT t 1 = 2 - t := by
  simp [dicksonTwoT_def]

theorem dicksonTwoT_add_two {S : Type*} [CommRing S] (t : S) (k : ℕ) :
    dicksonTwoT t (k + 2) =
      (2 - t) * dicksonTwoT t (k + 1) - (1 - t) ^ 2 * dicksonTwoT t k := by
  simp [dicksonTwoT_def, Polynomial.dickson_add_two]

@[simp] theorem map_dicksonTwoT {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (t : S₁) (k : ℕ) :
    f (dicksonTwoT t k) = dicksonTwoT (f t) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [map_sub, map_ofNat]
  | more k ih0 ih1 =>
    rw [dicksonTwoT_add_two, dicksonTwoT_add_two, map_sub, map_mul, map_mul, map_sub, map_pow,
      map_sub, map_one, map_ofNat, ih0, ih1]

private theorem abs_f_zero {S : Type*} [CommRing S] {x t inv u : S}
    (h1 : (1 - t) * inv = 1) (ht : t = x ^ 3 * u) :
    inv = x * (x ^ 2 * u * inv) + 1 := by
  linear_combination h1 + inv * ht

private theorem abs_f_succ {S : Type*} [CommRing S] {x t inv u : S}
    (h1 : (1 - t) * inv = 1) (ht : t = x ^ 3 * u) (j : ℕ) :
    x ^ (2 * (j + 1)) * u ^ (j + 1) * inv =
      x * (x ^ (2 * j + 1) * u ^ (j + 1)) +
        x * (x ^ (2 * (j + 2)) * u ^ (j + 2) * inv) := by
  calc x ^ (2 * (j + 1)) * u ^ (j + 1) * inv
      = x ^ (2 * (j + 1)) * u ^ (j + 1) * (1 + t * inv) := by
        rw [show (1 : S) + t * inv = inv by linear_combination -h1]
    _ = x ^ (2 * (j + 1)) * u ^ (j + 1) * (1 + (x ^ 3 * u) * inv) := by rw [ht]
    _ = x * (x ^ (2 * j + 1) * u ^ (j + 1)) +
          x * (x ^ (2 * (j + 2)) * u ^ (j + 2) * inv) := by
        simp only [pow_add, pow_mul]; ring

private theorem abs_g_succ {S : Type*} [CommRing S] {x t inv u : S}
    (h1 : (1 - t) * inv = 1) (hu : u = inv ^ 2) (ht : t = x ^ 3 * u) (j : ℕ) :
    x ^ (2 * j + 1) * u ^ (j + 1) =
      x * (x ^ (2 * j) * u ^ j * inv) + x * (x ^ (2 * (j + 1) + 1) * u ^ (j + 2)) := by
  have hinv : inv + t * u = u := by
    rw [hu]
    linear_combination -inv * h1
  calc x ^ (2 * j + 1) * u ^ (j + 1)
      = x ^ (2 * j + 1) * u ^ j * u := by rw [pow_succ u j]; ring
    _ = x ^ (2 * j + 1) * u ^ j * (inv + t * u) := by rw [hinv]
    _ = x ^ (2 * j + 1) * u ^ j * (inv + (x ^ 3 * u) * u) := by rw [ht]
    _ = x * (x ^ (2 * j) * u ^ j * inv) +
          x * (x ^ (2 * (j + 1) + 1) * u ^ (j + 2)) := by
        simp only [pow_add, pow_mul]; ring

private theorem abs_psi_zero_eq {S : Type*} [CommRing S] {x inv u p0 p1 t : S}
    (hp0 : p0 = 1) (hp1 : p1 = 2 - t) :
    x ^ 2 * u * inv * p0 = x * (x * u * inv * (p1 - (1 - t) * p0)) := by
  rw [hp0, hp1]
  ring

private theorem abs_psi_succ_eq {S : Type*} [CommRing S] {x t inv u : S}
    (h1 : (1 - t) * inv = 1) (hu : u = inv ^ 2)
    (P : ℕ → S) (hPrec : ∀ j, P (j + 2) = (2 - t) * P (j + 1) - (1 - t) ^ 2 * P j)
    (j : ℕ) :
    x ^ (j + 3) * u ^ (j + 2) * inv * P (j + 1) =
      x * (x ^ (j + 2) * u ^ (j + 1) * inv * P j) +
        x * (x ^ (j + 2) * u ^ (j + 2) * inv * (P (j + 2) - (1 - t) * P (j + 1))) := by
  have hsq : u * (1 - t) ^ 2 = 1 := by
    rw [hu]
    linear_combination ((1 - t) * inv + 1) * h1
  have hP : P (j + 1) - (1 - t) ^ 2 * P j = P (j + 2) - (1 - t) * P (j + 1) := by
    linear_combination -(hPrec j)
  have hx : x * (x ^ (j + 2) * u ^ (j + 1) * inv * P j) =
      x ^ (j + 3) * u ^ (j + 2) * inv * ((1 - t) ^ 2 * P j) := by
    calc x * (x ^ (j + 2) * u ^ (j + 1) * inv * P j)
        = x ^ (j + 3) * u ^ (j + 1) * (u * (1 - t) ^ 2) * inv * P j := by
          rw [hsq, mul_one, show j + 3 = j + 2 + 1 by omega, pow_succ']; ring
      _ = x ^ (j + 3) * u ^ (j + 2) * inv * ((1 - t) ^ 2 * P j) := by
          rw [pow_succ u]; ring
  rw [hx]
  have hrem : P (j + 1) = (1 - t) ^ 2 * P j + (P (j + 2) - (1 - t) * P (j + 1)) := by
    linear_combination hP
  conv_lhs => rw [hrem]
  rw [show j + 3 = j + 2 + 1 by omega, pow_succ' x (j + 2)]
  ring

private theorem abs_phi_one_eq {S : Type*} [CommRing S] {x t inv u p0 p1 : S}
    (h1 : (1 - t) * inv = 1) (hu : u = inv ^ 2) (ht : t = x ^ 3 * u)
    (hp0 : p0 = 1) (hp1 : p1 = 2 - t) :
    x * u * inv * (p1 - (1 - t) * p0) = x * inv + x * (x ^ 3 * u ^ 2 * inv * p1) := by
  have hsq : u * (1 - t) ^ 2 = 1 := by
    rw [hu]
    linear_combination ((1 - t) * inv + 1) * h1
  have halg : (1 - t) ^ 2 + t * (2 - t) = 1 := by ring
  rw [hp0, hp1]
  calc x * u * inv * ((2 - t) - (1 - t) * 1)
      = x * u * inv * ((1 - t) ^ 2 + t * (2 - t)) := by rw [halg]; ring
    _ = x * inv * (u * (1 - t) ^ 2) + x * (t * u * inv * (2 - t)) := by ring
    _ = x * inv + x * (x ^ 3 * u ^ 2 * inv * (2 - t)) := by
        rw [hsq, mul_one, ht]; ring

private theorem abs_phi_succ_eq {S : Type*} [CommRing S] {x t inv u : S}
    (h1 : (1 - t) * inv = 1) (hu : u = inv ^ 2) (ht : t = x ^ 3 * u)
    (P : ℕ → S) (hPrec : ∀ j, P (j + 2) = (2 - t) * P (j + 1) - (1 - t) ^ 2 * P j)
    (m : ℕ) :
    x ^ (m + 2) * u ^ (m + 2) * inv * (P (m + 2) - (1 - t) * P (m + 1)) =
      x * (x ^ (m + 1) * u ^ (m + 1) * inv * (P (m + 1) - (1 - t) * P m)) +
        x * (x ^ (m + 4) * u ^ (m + 3) * inv * P (m + 2)) := by
  have hsq : u * (1 - t) ^ 2 = 1 := by
    rw [hu]
    linear_combination ((1 - t) * inv + 1) * h1
  have halg : (1 - t) ^ 2 * (P (m + 1) - (1 - t) * P m) + t * P (m + 2) =
      P (m + 2) - (1 - t) * P (m + 1) := by
    linear_combination -(1 - t) * hPrec m
  calc x ^ (m + 2) * u ^ (m + 2) * inv * (P (m + 2) - (1 - t) * P (m + 1))
      = x ^ (m + 2) * u ^ (m + 2) * inv *
          ((1 - t) ^ 2 * (P (m + 1) - (1 - t) * P m) + t * P (m + 2)) := by rw [halg]
    _ = x * (x ^ (m + 1) * u ^ (m + 1) * (u * (1 - t) ^ 2) * inv *
            (P (m + 1) - (1 - t) * P m)) +
          x * (x ^ (m + 1) * (x ^ 3 * u) * u ^ (m + 2) * inv * P (m + 2)) := by
        rw [ht, show m + 2 = m + 1 + 1 by omega, pow_succ' x (m + 1), pow_succ' u (m + 1)]; ring
    _ = x * (x ^ (m + 1) * u ^ (m + 1) * inv * (P (m + 1) - (1 - t) * P m)) +
          x * (x ^ (m + 4) * u ^ (m + 3) * inv * P (m + 2)) := by
        rw [hsq, mul_one, show m + 4 = m + 1 + 3 by omega,
          pow_add x (m + 1) 3, pow_succ' u (m + 2)]
        ring

variable (R : Type*) [CommRing R]

/-- Closed-form series for $f_k(X)$ (`main.tex:295`):
$f_k(X) = X^{2k} u(X)^k (1 - t(X^3))^{-1}$ and $X^k (1 - t(X^3)) f_k(X) = t(X^3)^k$. -/
theorem fSeries_eq_closed (k : ℕ) :
    fSeries R k = PowerSeries.X ^ (2 * k) * uSeriesZ R ^ k * invOneSubTSeriesZ R ∧
      PowerSeries.X ^ k * (1 - tSeriesZ R) * fSeries R k = tSeriesZ R ^ k := by
  let F : ℕ → R⟦X⟧ := fun j ↦ PowerSeries.X ^ (2 * j) * uSeriesZ R ^ j * invOneSubTSeriesZ R
  let G : ℕ → R⟦X⟧ := fun j ↦ PowerSeries.X ^ (2 * j + 1) * uSeriesZ R ^ (j + 1)
  have h1 := one_sub_tSeriesZ_mul_invOneSubTSeriesZ R
  have hu : uSeriesZ R = invOneSubTSeriesZ R ^ 2 := uSeriesZ_def R
  have htz := tSeriesZ_eq_X_pow_three_mul_uSeriesZ R
  have hF0 : F 0 = PowerSeries.X * F 1 + 1 := by
    dsimp only [F]
    simp only [mul_zero, pow_zero, one_mul, mul_one, pow_one]
    exact abs_f_zero h1 htz
  have hFs : ∀ j : ℕ, F (j + 1) = PowerSeries.X * G j + PowerSeries.X * F (j + 2) := fun j ↦ by
    dsimp only [F, G]
    exact abs_f_succ h1 htz j
  have hG : ∀ j : ℕ, G j = PowerSeries.X * F j + PowerSeries.X * G (j + 1) := fun j ↦ by
    dsimp only [F, G]
    exact abs_g_succ h1 hu htz j
  have hrec := eq_aSeq_bSeq_cast_of_rec
    (fun n j ↦ PowerSeries.coeff n (F j)) (fun n j ↦ PowerSeries.coeff n (G j))
    (by simp [F]) (fun j ↦ by simp [F]) (fun j ↦ by simp [G])
    (fun n ↦ by rw [hF0]; simp)
    (fun n j ↦ by rw [hFs j]; simp)
    (fun n j ↦ by rw [hG j]; simp)
  have hf_eq : fSeries R k = F k := PowerSeries.ext fun n ↦ by
    rw [coeff_fSeries, (hrec n k).1]
  refine ⟨hf_eq, ?_⟩
  rw [hf_eq]
  dsimp [F]
  calc PowerSeries.X ^ k * (1 - tSeriesZ R) *
        (PowerSeries.X ^ (2 * k) * uSeriesZ R ^ k * invOneSubTSeriesZ R)
      = (PowerSeries.X ^ (k + 2 * k) * uSeriesZ R ^ k) *
          ((1 - tSeriesZ R) * invOneSubTSeriesZ R) := by rw [pow_add]; ring
    _ = ((PowerSeries.X ^ 3) ^ k * uSeriesZ R ^ k) * 1 := by
        rw [one_sub_tSeriesZ_mul_invOneSubTSeriesZ, ← pow_mul, show k + 2 * k = 3 * k by omega]
    _ = (PowerSeries.X ^ 3 * uSeriesZ R) ^ k := by rw [mul_one, mul_pow]
    _ = tSeriesZ R ^ k := by rw [← tSeriesZ_eq_X_pow_three_mul_uSeriesZ R]

/-- Closed-form series for $g_k(X)$ (`main.tex:303`):
$g_k(X) = X^{2k + 1} u(X)^{k + 1}$ and $X^{k + 2} g_k(X) = t(X^3)^{k + 1}$. -/
theorem gSeries_eq_closed (k : ℕ) :
    gSeries R k = PowerSeries.X ^ (2 * k + 1) * uSeriesZ R ^ (k + 1) ∧
      PowerSeries.X ^ (k + 2) * gSeries R k = tSeriesZ R ^ (k + 1) := by
  have hg : PowerSeries.X * gSeries R k =
      fSeries R (k + 1) - PowerSeries.X * fSeries R (k + 2) := by
    linear_combination -(fSeries_succ_eq R k)
  have hf1 := (fSeries_eq_closed R (k + 1)).1
  have hf2 := (fSeries_eq_closed R (k + 2)).1
  have htz := tSeriesZ_eq_X_pow_three_mul_uSeriesZ R
  have hinv : invOneSubTSeriesZ R - tSeriesZ R * invOneSubTSeriesZ R = 1 := by
    have := invOneSubTSeriesZ_mul_one_sub_tSeriesZ R
    linear_combination this
  have hXmul : PowerSeries.X * gSeries R k =
      PowerSeries.X * (PowerSeries.X ^ (2 * k + 1) * uSeriesZ R ^ (k + 1)) := by
    rw [hg, hf1, hf2]
    calc PowerSeries.X ^ (2 * (k + 1)) * uSeriesZ R ^ (k + 1) * invOneSubTSeriesZ R -
          PowerSeries.X *
            (PowerSeries.X ^ (2 * (k + 2)) * uSeriesZ R ^ (k + 2) * invOneSubTSeriesZ R)
        = PowerSeries.X ^ (2 * k + 2) * uSeriesZ R ^ (k + 1) *
            (invOneSubTSeriesZ R - tSeriesZ R * invOneSubTSeriesZ R) := by
          rw [htz]; simp only [pow_add, pow_mul]; ring
      _ = PowerSeries.X * (PowerSeries.X ^ (2 * k + 1) * uSeriesZ R ^ (k + 1)) := by
          rw [hinv, mul_one]; ring
  have hg_eq : gSeries R k = PowerSeries.X ^ (2 * k + 1) * uSeriesZ R ^ (k + 1) := by
    ext n
    have hc := congrArg (PowerSeries.coeff (n + 1)) hXmul
    simpa [PowerSeries.coeff_succ_X_mul] using hc
  refine ⟨hg_eq, ?_⟩
  rw [hg_eq]
  calc PowerSeries.X ^ (k + 2) * (PowerSeries.X ^ (2 * k + 1) * uSeriesZ R ^ (k + 1))
      = (PowerSeries.X ^ 3) ^ (k + 1) * uSeriesZ R ^ (k + 1) := by
        rw [← mul_assoc, ← pow_add, show (k + 2) + (2 * k + 1) = 3 * (k + 1) by omega, pow_mul]
    _ = (PowerSeries.X ^ 3 * uSeriesZ R) ^ (k + 1) := by rw [mul_pow]
    _ = tSeriesZ R ^ (k + 1) := by rw [← tSeriesZ_eq_X_pow_three_mul_uSeriesZ R]

/-- Closed-form series for `psiSeries R k` and `phiSeries R k` (`main.tex:414, 418–421`):
$\psi_k = X^{k+2} u^{k+1} (1 - t)^{-1} P_k(t)$,
$\varphi_0 = (1 - t)^{-1}$, and
$\varphi_{k+1} = X^{k+1} u^{k+1} (1 - t)^{-1} (P_{k+1}(t) - (1 - t) P_k(t))$. -/
theorem psiSeries_phiSeries_eq_closed (k : ℕ) :
    psiSeries R k =
        PowerSeries.X ^ (k + 2) * uSeriesZ R ^ (k + 1) * invOneSubTSeriesZ R *
          dicksonTwoT (tSeriesZ R) k ∧
      phiSeries R k =
        match k with
        | 0 => invOneSubTSeriesZ R
        | k' + 1 =>
          PowerSeries.X ^ (k' + 1) * uSeriesZ R ^ (k' + 1) * invOneSubTSeriesZ R *
            (dicksonTwoT (tSeriesZ R) (k' + 1) -
              (1 - tSeriesZ R) * dicksonTwoT (tSeriesZ R) k') := by
  let P := dicksonTwoT (tSeriesZ R)
  let Ψ : ℕ → R⟦X⟧ := fun j ↦
    PowerSeries.X ^ (j + 2) * uSeriesZ R ^ (j + 1) * invOneSubTSeriesZ R * P j
  let Φ : ℕ → R⟦X⟧
    | 0 => invOneSubTSeriesZ R
    | j + 1 => PowerSeries.X ^ (j + 1) * uSeriesZ R ^ (j + 1) * invOneSubTSeriesZ R *
        (P (j + 1) - (1 - tSeriesZ R) * P j)
  have h1 := one_sub_tSeriesZ_mul_invOneSubTSeriesZ R
  have hu : uSeriesZ R = invOneSubTSeriesZ R ^ 2 := uSeriesZ_def R
  have htz := tSeriesZ_eq_X_pow_three_mul_uSeriesZ R
  have hP0 : P 0 = 1 := dicksonTwoT_zero _
  have hP1 : P 1 = 2 - tSeriesZ R := dicksonTwoT_one _
  have hPrec : ∀ j, P (j + 2) = (2 - tSeriesZ R) * P (j + 1) - (1 - tSeriesZ R) ^ 2 * P j :=
    dicksonTwoT_add_two (tSeriesZ R)
  have hΦ0 : Φ 0 = PowerSeries.X * Ψ 0 + 1 := by
    dsimp only [Φ, Ψ]
    rw [hP0, mul_one]
    simp only [zero_add, pow_one]
    exact abs_f_zero h1 htz
  have hΨ0 : Ψ 0 = PowerSeries.X * Φ 1 := by
    dsimp only [Ψ, Φ]
    simp only [zero_add, pow_one]
    exact abs_psi_zero_eq hP0 hP1
  have hΨs : ∀ j : ℕ, Ψ (j + 1) = PowerSeries.X * Ψ j + PowerSeries.X * Φ (j + 2) := fun j ↦ by
    dsimp only [Ψ, Φ]
    exact abs_psi_succ_eq h1 hu P hPrec j
  have hΦs : ∀ j : ℕ, Φ (j + 1) = PowerSeries.X * Φ j + PowerSeries.X * Ψ (j + 1) := fun j ↦ by
    cases j with
    | zero =>
      dsimp only [Φ, Ψ]
      simp only [zero_add, pow_one]
      rw [show (1 + 2 : ℕ) = 3 by decide, show (1 + 1 : ℕ) = 2 by decide]
      exact abs_phi_one_eq h1 hu htz hP0 hP1
    | succ m =>
      dsimp only [Φ, Ψ]
      rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega,
        show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega]
      exact abs_phi_succ_eq h1 hu htz P hPrec m
  have hrec := eq_cSeq_dSeq_cast_of_rec
    (fun n j ↦ PowerSeries.coeff n (Φ j)) (fun n j ↦ PowerSeries.coeff n (Ψ j))
    (by simp [Φ]) (fun j ↦ by simp [Φ]) (fun j ↦ by simp [Ψ])
    (fun n ↦ by rw [hΦ0]; simp)
    (fun n j ↦ by rw [hΦs j]; simp)
    (fun n ↦ by rw [hΨ0]; simp)
    (fun n j ↦ by rw [hΨs j]; simp)
  exact ⟨PowerSeries.ext fun n ↦ by rw [coeff_psiSeries, (hrec n k).2],
    PowerSeries.ext fun n ↦ by rw [coeff_phiSeries, (hrec n k).1]⟩

/-- Closed-form series for `psiSeries R k` (`main.tex:414`):
$X^{2k+1} (1 - t(X^3)) \psi_k(X) = t(X^3)^{k+1} P_k(t(X^3))$. -/
theorem psiSeries_eq_closed (k : ℕ) :
    PowerSeries.X ^ (2 * k + 1) * (1 - tSeriesZ R) * psiSeries R k =
      tSeriesZ R ^ (k + 1) * dicksonTwoT (tSeriesZ R) k := by
  rw [(psiSeries_phiSeries_eq_closed R k).1]
  have hexp : 2 * k + 1 + (k + 2) = 3 * (k + 1) := by omega
  calc PowerSeries.X ^ (2 * k + 1) * (1 - tSeriesZ R) *
        (PowerSeries.X ^ (k + 2) * uSeriesZ R ^ (k + 1) * invOneSubTSeriesZ R *
          dicksonTwoT (tSeriesZ R) k)
      = (PowerSeries.X ^ (2 * k + 1 + (k + 2)) * uSeriesZ R ^ (k + 1)) *
          ((1 - tSeriesZ R) * invOneSubTSeriesZ R) * dicksonTwoT (tSeriesZ R) k := by
        rw [pow_add]; ring
    _ = ((PowerSeries.X ^ 3) ^ (k + 1) * uSeriesZ R ^ (k + 1)) * 1 *
          dicksonTwoT (tSeriesZ R) k := by
        rw [hexp, pow_mul, one_sub_tSeriesZ_mul_invOneSubTSeriesZ]
    _ = (PowerSeries.X ^ 3 * uSeriesZ R) ^ (k + 1) * dicksonTwoT (tSeriesZ R) k := by
        rw [mul_one, mul_pow]
    _ = tSeriesZ R ^ (k + 1) * dicksonTwoT (tSeriesZ R) k := by
        rw [← tSeriesZ_eq_X_pow_three_mul_uSeriesZ R]

/-- Boundary identity $\varphi_0(X) = 1 + X \psi_0(X) = (1 - t(X^3))^{-1}$ (`main.tex:421`). -/
theorem phiSeries_zero_eq_invOneSubTSeriesZ :
    phiSeries R 0 = 1 + PowerSeries.X * psiSeries R 0 ∧
      phiSeries R 0 = invOneSubTSeriesZ R :=
  ⟨by rw [phiSeries_zero_eq, add_comm], (psiSeries_phiSeries_eq_closed R 0).2⟩

/-- Recurrence `X * φ_{k+1} = ψ_k - X * ψ_{k-1}` (`main.tex:418`, with `ψ_{-1} = 0`). -/
theorem phiSeries_succ_eq_psiSeries (k : ℕ) :
    PowerSeries.X * phiSeries R (k + 1) =
      psiSeries R k - if k = 0 then 0 else PowerSeries.X * psiSeries R (k - 1) := by
  cases k with
  | zero => simp [psiSeries_zero_eq]
  | succ k' =>
    have hp := psiSeries_succ_eq R k'
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    linear_combination -hp

end ClosedForms

end Papers.arxiv_2012_01178
