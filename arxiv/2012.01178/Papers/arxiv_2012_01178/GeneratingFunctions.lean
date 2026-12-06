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

public import Papers.arxiv_2012_01178.Determinants
public import Papers.arxiv_2012_01178.Paths

import Mathlib.Tactic.LinearCombination

/-!
# Formal Generating Functions, Recurrences, and Truncated Cramer Systems

Formal generating functions `fSeries`, `gSeries`, `phiSeries`, and `psiSeries` for partial S-Motzkin
and partial reverse S-Motzkin paths over any commutative ring `R`, their coupled and eliminated
recurrences, finite-truncation matrix systems over `R⟦X⟧`, and `(X)`-adic Cramer stabilization.

## Main declarations

* `Papers.arxiv_2012_01178.fSeries`, `Papers.arxiv_2012_01178.gSeries`,
  `Papers.arxiv_2012_01178.phiSeries`, `Papers.arxiv_2012_01178.psiSeries`: formal power series
  $\sum_{n \ge 0} a_{n,k} X^n$, $\sum_{n \ge 0} b_{n,k} X^n$, $\sum_{n \ge 0} c_{n,k} X^n$, and
  $\sum_{n \ge 0} d_{n,k} X^n$ over `R`.
* `Papers.arxiv_2012_01178.fSeries_zero_eq`, `Papers.arxiv_2012_01178.fSeries_succ_eq`,
  `Papers.arxiv_2012_01178.gSeries_eq`, `Papers.arxiv_2012_01178.fSeries_elim_g`,
  `Papers.arxiv_2012_01178.fSeries_fourTerm_succ`, `Papers.arxiv_2012_01178.phiSeries_zero_eq`,
  `Papers.arxiv_2012_01178.phiSeries_succ_eq`, `Papers.arxiv_2012_01178.psiSeries_zero_eq`,
  `Papers.arxiv_2012_01178.psiSeries_succ_eq`,
  `Papers.arxiv_2012_01178.phiSeries_zero_eq_fSeries_zero`:
  coupled and eliminated generating-function identities.
* `Papers.arxiv_2012_01178.prodingerStarMat_mulVec_fSeries`,
  `Papers.arxiv_2012_01178.coeff_fSeries_eq_cramer`,
  `Papers.arxiv_2012_01178.prodingerTransMat_mulVec_phiSeries`,
  `Papers.arxiv_2012_01178.prodingerTransMat_mulVec_psiSeries`,
  `Papers.arxiv_2012_01178.coeff_psiSeries_eq_cramer`: finite-truncation matrix systems and
  `(X)`-adic Cramer stabilization.

## Source correspondence

Sections 2 and 3 of `main.tex` (`arXiv:2012.01178v2`):
* Section 2 (`lines 191–232, 282–285`): `fSeries`, `gSeries`, `fSeries_zero_eq`,
  `fSeries_succ_eq`, `gSeries_eq`, `fSeries_elim_g`, `fSeries_fourTerm_succ`,
  `prodingerStarMat_mulVec_fSeries`, `coeff_fSeries_eq_cramer`.
* Section 3 (`lines 321–366, 372`): `phiSeries`, `psiSeries`, `phiSeries_zero_eq`,
  `phiSeries_succ_eq`, `psiSeries_zero_eq`, `psiSeries_succ_eq`, `phiSeries_zero_eq_fSeries_zero`,
  `prodingerTransMat_mulVec_phiSeries`, `prodingerTransMat_mulVec_psiSeries`,
  `coeff_psiSeries_eq_cramer`.

## Formalization notes

* `main.tex`, `line 207`: the eliminated recurrence
  $f_k = z^2 f_{k-1} + 2 z f_{k+1} - z^2 f_{k+2} + [k = 0]$ fails at $k = 0$ (under $f_{-1} = 0$,
  coefficient $[z^3]$ gives $1 \ne 2$); the valid $k = 0$ boundary equation is $f_0 - z f_1 = 1$,
  and the four-term recurrence holds for $k \ge 1$ (`fSeries_fourTerm_succ`).
* `main.tex`, `lines 359, 366`: the system
  $\mathcal{M}(\psi_0, \psi_1, \dots)^{\mathsf{T}} = \varphi_0 (1, 0, 0, \dots)^{\mathsf{T}}$ omits
  the factor $z^2$ on $\varphi_0$, and `line 366` writes $\varphi_0 = z^2 / (1 - t) = f_0$ rather
  than $\varphi_0 = f_0 = 1 / (1 - t)$ with $z^2 \varphi_0 = z^2 / (1 - t)$. Formalized with the
  repaired right-hand side `X ^ 2 • Pi.single 0 (phiSeries R 0)` in
  `prodingerTransMat_mulVec_psiSeries`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01178

open scoped Matrix PowerSeries

section GeneratingSeriesDefs

variable (R : Type*) [CommRing R]

/-- Ordinary generating series
$f_k(X) = \sum_{n \ge 0} a_{n,k} X^n \in R\llbracket X \rrbracket$. -/
def fSeries (k : ℕ) : R⟦X⟧ := PowerSeries.mk fun n ↦ (aSeq n k : R)

/-- Ordinary generating series
$g_k(X) = \sum_{n \ge 0} b_{n,k} X^n \in R\llbracket X \rrbracket$. -/
def gSeries (k : ℕ) : R⟦X⟧ := PowerSeries.mk fun n ↦ (bSeq n k : R)

/-- Ordinary generating series
$\varphi_k(X) = \sum_{n \ge 0} c_{n,k} X^n \in R\llbracket X \rrbracket$. -/
def phiSeries (k : ℕ) : R⟦X⟧ := PowerSeries.mk fun n ↦ (cSeq n k : R)

/-- Ordinary generating series
$\psi_k(X) = \sum_{n \ge 0} d_{n,k} X^n \in R\llbracket X \rrbracket$. -/
def psiSeries (k : ℕ) : R⟦X⟧ := PowerSeries.mk fun n ↦ (dSeq n k : R)

variable {R}

theorem fSeries_def (k : ℕ) : fSeries R k = PowerSeries.mk fun n ↦ (aSeq n k : R) := rfl
theorem gSeries_def (k : ℕ) : gSeries R k = PowerSeries.mk fun n ↦ (bSeq n k : R) := rfl
theorem phiSeries_def (k : ℕ) : phiSeries R k = PowerSeries.mk fun n ↦ (cSeq n k : R) := rfl
theorem psiSeries_def (k : ℕ) : psiSeries R k = PowerSeries.mk fun n ↦ (dSeq n k : R) := rfl

@[simp, grind =] theorem coeff_fSeries (n k : ℕ) :
    PowerSeries.coeff n (fSeries R k) = (aSeq n k : R) := PowerSeries.coeff_mk n _

@[simp, grind =] theorem coeff_gSeries (n k : ℕ) :
    PowerSeries.coeff n (gSeries R k) = (bSeq n k : R) := PowerSeries.coeff_mk n _

@[simp, grind =] theorem coeff_phiSeries (n k : ℕ) :
    PowerSeries.coeff n (phiSeries R k) = (cSeq n k : R) := PowerSeries.coeff_mk n _

@[simp, grind =] theorem coeff_psiSeries (n k : ℕ) :
    PowerSeries.coeff n (psiSeries R k) = (dSeq n k : R) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_fSeries (k : ℕ) :
    PowerSeries.constantCoeff (fSeries R k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fSeries]
  cases k <;> simp

@[simp] theorem constantCoeff_gSeries (k : ℕ) : PowerSeries.constantCoeff (gSeries R k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_gSeries, bSeq_zero, Nat.cast_zero]

@[simp] theorem constantCoeff_phiSeries (k : ℕ) :
    PowerSeries.constantCoeff (phiSeries R k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_phiSeries]
  cases k <;> simp

@[simp] theorem constantCoeff_psiSeries (k : ℕ) :
    PowerSeries.constantCoeff (psiSeries R k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psiSeries, dSeq_zero, Nat.cast_zero]

/-- Support vanishing for `fSeries R k`: `[X^n] fSeries R k = 0` when `n < 2 * k`. -/
theorem coeff_fSeries_of_lt_two_mul {n k : ℕ} (h : n < 2 * k) :
    PowerSeries.coeff n (fSeries R k) = 0 := by
  rw [coeff_fSeries, aSeq_eq_zero_of_lt_two_mul h, Nat.cast_zero]

/-- Support vanishing for `gSeries R k`: `[X^n] gSeries R k = 0` when `n < 2 * k + 1`. -/
theorem coeff_gSeries_of_lt_two_mul_add_one {n k : ℕ} (h : n < 2 * k + 1) :
    PowerSeries.coeff n (gSeries R k) = 0 := by
  rw [coeff_gSeries, bSeq_eq_zero_of_lt_two_mul_add_one h, Nat.cast_zero]

/-- Support vanishing for `phiSeries R k`: `[X^n] phiSeries R k = 0` when `n < k`. -/
theorem coeff_phiSeries_of_lt {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (phiSeries R k) = 0 := by
  rw [coeff_phiSeries, cSeq_eq_zero_of_lt h, Nat.cast_zero]

/-- Support vanishing for `psiSeries R k`: `[X^n] psiSeries R k = 0` when `n < k + 2`. -/
theorem coeff_psiSeries_of_lt_add_two {n k : ℕ} (h : n < k + 2) :
    PowerSeries.coeff n (psiSeries R k) = 0 := by
  rw [coeff_psiSeries, dSeq_eq_zero_of_lt_add_two h, Nat.cast_zero]

end GeneratingSeriesDefs

section GeneratingSeriesMaps

@[simp] theorem map_fSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (fSeries R k).map f = fSeries S k := by ext n; simp

@[simp] theorem map_gSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (gSeries R k).map f = gSeries S k := by ext n; simp

@[simp] theorem map_phiSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (phiSeries R k).map f = phiSeries S k := by ext n; simp

@[simp] theorem map_psiSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (psiSeries R k).map f = psiSeries S k := by ext n; simp

end GeneratingSeriesMaps

section Recurrences

variable (R : Type*) [CommRing R]

/-- Generating function boundary equation `f_0 = X * f_1 + 1` (`main.tex:197`). -/
theorem fSeries_zero_eq : fSeries R 0 = PowerSeries.X * fSeries R 1 + 1 := by
  ext (_ | n)
  · simp
  · simp [aSeq_succ_zero]

/-- Generating function recurrence `f_{k+1} = X * g_k + X * f_{k+2}` (`main.tex:197`). -/
theorem fSeries_succ_eq (k : ℕ) :
    fSeries R (k + 1) = PowerSeries.X * gSeries R k + PowerSeries.X * fSeries R (k + 2) := by
  ext (_ | n)
  · simp
  · simp [aSeq_succ_succ]

/-- Generating function recurrence `g_k = X * f_k + X * g_{k+1}` (`main.tex:198`). -/
theorem gSeries_eq (k : ℕ) :
    gSeries R k = PowerSeries.X * fSeries R k + PowerSeries.X * gSeries R (k + 1) := by
  ext (_ | n)
  · simp
  · simp [bSeq_succ]

/-- Eliminated `g`-difference identity valid for all `k : ℕ` (`main.tex:203`):
`f_k - X f_{k+1} = -X (X g_k - g_{k-1}) + X f_{k+1} - X^2 f_{k+2} + [k = 0]`
(with `g_{-1} = 0`). -/
theorem fSeries_elim_g (k : ℕ) :
    fSeries R k - PowerSeries.X * fSeries R (k + 1) =
      -PowerSeries.X *
          (PowerSeries.X * gSeries R k - if k = 0 then 0 else gSeries R (k - 1)) +
        PowerSeries.X * fSeries R (k + 1) - PowerSeries.X ^ 2 * fSeries R (k + 2) +
        if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    have h0 := fSeries_zero_eq R
    have h1 := fSeries_succ_eq R 0
    simp only [↓reduceIte]
    linear_combination h0 - PowerSeries.X * h1
  | succ k' =>
    have hk := fSeries_succ_eq R k'
    have hk1 := fSeries_succ_eq R (k' + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    linear_combination hk - PowerSeries.X * hk1

/-- Eliminated four-term recurrence for `k ≥ 1` (`main.tex:207` repaired):
`f_{k+1} = X^2 f_k + 2 X f_{k+2} - X^2 f_{k+3}`. -/
theorem fSeries_fourTerm_succ (k : ℕ) :
    fSeries R (k + 1) =
      PowerSeries.X ^ 2 * fSeries R k + 2 * PowerSeries.X * fSeries R (k + 2) -
        PowerSeries.X ^ 2 * fSeries R (k + 3) := by
  have hk1 := fSeries_succ_eq R k
  have hk2 := fSeries_succ_eq R (k + 1)
  have hg := gSeries_eq R k
  linear_combination hk1 - PowerSeries.X * hk2 + PowerSeries.X * hg

/-- Generating function boundary equation `φ_0 = X * ψ_0 + 1` (`main.tex:327`). -/
theorem phiSeries_zero_eq : phiSeries R 0 = PowerSeries.X * psiSeries R 0 + 1 := by
  ext (_ | n)
  · simp
  · simp [cSeq_succ_zero]

/-- Generating function recurrence `φ_{k+1} = X * φ_k + X * ψ_{k+1}` (`main.tex:327`). -/
theorem phiSeries_succ_eq (k : ℕ) :
    phiSeries R (k + 1) = PowerSeries.X * phiSeries R k + PowerSeries.X * psiSeries R (k + 1) := by
  ext (_ | n)
  · simp
  · simp [cSeq_succ_succ]

/-- Generating function boundary equation `ψ_0 = X * φ_1` (`main.tex:328`). -/
theorem psiSeries_zero_eq : psiSeries R 0 = PowerSeries.X * phiSeries R 1 := by
  ext (_ | n)
  · simp
  · simp [dSeq_succ_zero]

/-- Generating function recurrence `ψ_{k+1} = X * ψ_k + X * φ_{k+2}` (`main.tex:328`). -/
theorem psiSeries_succ_eq (k : ℕ) :
    psiSeries R (k + 1) = PowerSeries.X * psiSeries R k + PowerSeries.X * phiSeries R (k + 2) := by
  ext (_ | n)
  · simp
  · simp [dSeq_succ_succ]

/-- Path-reversal equality of level-`0` generating functions `φ_0 = f_0` (`main.tex:366`). -/
theorem phiSeries_zero_eq_fSeries_zero : phiSeries R 0 = fSeries R 0 := by
  ext n
  simp [aSeq_zero_eq_cSeq_zero]

private theorem phiSeries_row_zero :
    phiSeries R 0 - PowerSeries.X ^ 2 * phiSeries R 1 = 1 := by
  have h0 := phiSeries_zero_eq R
  have hp0 := psiSeries_zero_eq R
  linear_combination h0 + PowerSeries.X * hp0

private theorem phiSeries_row_one :
    -2 * PowerSeries.X * phiSeries R 0 + phiSeries R 1 - PowerSeries.X ^ 2 * phiSeries R 2 =
      -PowerSeries.X := by
  have h0 := phiSeries_zero_eq R
  have h1 := phiSeries_succ_eq R 0
  have hp1 := psiSeries_succ_eq R 0
  linear_combination h1 + PowerSeries.X * hp1 - PowerSeries.X * h0

private theorem phiSeries_row_add_two (k : ℕ) :
    PowerSeries.X ^ 2 * phiSeries R k - 2 * PowerSeries.X * phiSeries R (k + 1) +
        phiSeries R (k + 2) - PowerSeries.X ^ 2 * phiSeries R (k + 3) = 0 := by
  have h1 := phiSeries_succ_eq R k
  have h2 := phiSeries_succ_eq R (k + 1)
  have hp := psiSeries_succ_eq R (k + 1)
  linear_combination h2 + PowerSeries.X * hp - PowerSeries.X * h1

private theorem psiSeries_row_zero :
    psiSeries R 0 - PowerSeries.X ^ 2 * psiSeries R 1 = PowerSeries.X ^ 2 * phiSeries R 0 := by
  have hp0 := psiSeries_zero_eq R
  have h1 := phiSeries_succ_eq R 0
  linear_combination hp0 + PowerSeries.X * h1

private theorem psiSeries_row_one :
    -2 * PowerSeries.X * psiSeries R 0 + psiSeries R 1 - PowerSeries.X ^ 2 * psiSeries R 2 = 0 := by
  have hp0 := psiSeries_zero_eq R
  have hp1 := psiSeries_succ_eq R 0
  have h2 := phiSeries_succ_eq R 1
  linear_combination hp1 + PowerSeries.X * h2 - PowerSeries.X * hp0

private theorem psiSeries_row_add_two (k : ℕ) :
    PowerSeries.X ^ 2 * psiSeries R k - 2 * PowerSeries.X * psiSeries R (k + 1) +
        psiSeries R (k + 2) - PowerSeries.X ^ 2 * psiSeries R (k + 3) = 0 := by
  have hp1 := psiSeries_succ_eq R k
  have hp2 := psiSeries_succ_eq R (k + 1)
  have h := phiSeries_succ_eq R (k + 2)
  linear_combination hp2 + PowerSeries.X * h - PowerSeries.X * hp1

end Recurrences

section TruncatedHelpers

variable {R : Type*} [CommRing R]

private theorem coeff_mulVec_of_vanish {n N : ℕ} (M : Matrix (Fin n) (Fin n) R⟦X⟧)
    (v : Fin n → R⟦X⟧) (hv : ∀ j m, m < N → PowerSeries.coeff m (v j) = 0)
    (i : Fin n) (m : ℕ) (hm : m < N) :
    PowerSeries.coeff m ((M *ᵥ v) i) = 0 := by
  rw [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun xy hxy ↦ ?_
  have hsum : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy
  rw [hv j xy.2 (by omega), mul_zero]

private theorem coeff_fSeries_mul_X_lt (k d m : ℕ) (hm : m < 2 * k + d) :
    PowerSeries.coeff m (PowerSeries.X ^ d * fSeries R k) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_fSeries_of_lt_two_mul (by omega)
  · rfl

private theorem coeff_phiSeries_mul_X_lt (k d m : ℕ) (hm : m < k + d) :
    PowerSeries.coeff m (PowerSeries.X ^ d * phiSeries R k) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_phiSeries_of_lt (by omega)
  · rfl

private theorem coeff_psiSeries_mul_X_lt (k d m : ℕ) (hm : m < k + 2 + d) :
    PowerSeries.coeff m (PowerSeries.X ^ d * psiSeries R k) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_psiSeries_of_lt_add_two (by omega)
  · rfl

private theorem prodingerStarMat_mulVec_apply_zero {h : ℕ} [NeZero h] (z : R) (v : Fin h → R) :
    (prodingerStarMat z h *ᵥ v) 0 =
      v 0 - if h1 : 1 < h then z * v ⟨1, h1⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  rcases h with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · cases m with
    | zero =>
      rw [Fin.sum_univ_one, prodingerStarMat_apply]
      simp
    | succ m' =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h00 : prodingerStarMat z (m' + 2) 0 0 = 1 := by simp [prodingerStarMat_apply]
      have h01 : prodingerStarMat z (m' + 2) 0 (Fin.succ 0) = -z := by
        simp [prodingerStarMat_apply]
      have htail :
          (∑ x : Fin m', prodingerStarMat z (m' + 2) 0 x.succ.succ * v x.succ.succ) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [show prodingerStarMat z (m' + 2) 0 x.succ.succ = 0 by
            simp [prodingerStarMat_apply], zero_mul]
      rw [h00, one_mul, h01, htail, add_zero,
        dite_eq_left_of_eq_true (eq_true (by omega : 1 < m' + 2))]
      rw [show (Fin.succ 0 : Fin (m' + 2)) = ⟨1, by omega⟩ from rfl]
      ring

private theorem prodingerMat_mulVec_eq_row {n : ℕ} (z : R) (v : ℕ → R) (j : Fin n)
    (hj : 1 ≤ (j : ℕ)) :
    (prodingerMat z n *ᵥ (fun c : Fin n ↦ v c)) j =
      -z ^ 2 * v ((j : ℕ) - 1) + v (j : ℕ) +
        (if _h1 : (j : ℕ) + 1 < n then -2 * z * v ((j : ℕ) + 1) else 0) +
        (if _h2 : (j : ℕ) + 2 < n then z ^ 2 * v ((j : ℕ) + 2) else 0) := by
  rw [Matrix.mulVec, dotProduct]
  let c0 : Fin n := ⟨(j : ℕ) - 1, by omega⟩
  have hne_c0_j : c0 ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [c0] at hv
    omega
  have hsplit : ∀ c : Fin n,
      prodingerMat z n j c * v c =
        (if c = c0 then -z ^ 2 * v ((j : ℕ) - 1) else 0) +
          (if c = j then v (j : ℕ) else 0) +
          (if (c : ℕ) = (j : ℕ) + 1 then -2 * z * v ((j : ℕ) + 1) else 0) +
          (if (c : ℕ) = (j : ℕ) + 2 then z ^ 2 * v ((j : ℕ) + 2) else 0) := fun c ↦ by
    by_cases hc0 : c = c0
    · subst hc0
      rw [prodingerMat_sub_one z n (by simp only [c0]; omega),
        ite_eq_left rfl, ite_eq_right hne_c0_j,
        ite_eq_right (by simp only [c0]; omega : (c0 : ℕ) ≠ (j : ℕ) + 1),
        ite_eq_right (by simp only [c0]; omega : (c0 : ℕ) ≠ (j : ℕ) + 2)]
      ring
    · by_cases hcj : c = j
      · subst hcj
        rw [prodingerMat_diag, one_mul, ite_eq_right hc0, ite_eq_left rfl,
          ite_eq_right (by omega : (c : ℕ) ≠ (c : ℕ) + 1),
          ite_eq_right (by omega : (c : ℕ) ≠ (c : ℕ) + 2)]
        ring
      · by_cases hc1 : (c : ℕ) = (j : ℕ) + 1
        · rw [prodingerMat_super_one z n hc1, hc1, ite_eq_right hc0, ite_eq_right hcj,
            ite_eq_left rfl, ite_eq_right (by omega : (j : ℕ) + 1 ≠ (j : ℕ) + 2)]
          ring
        · by_cases hc2 : (c : ℕ) = (j : ℕ) + 2
          · rw [prodingerMat_super_two z n hc2, hc2, ite_eq_right hc0, ite_eq_right hcj,
              ite_eq_right (by omega : (j : ℕ) + 2 ≠ (j : ℕ) + 1), ite_eq_left rfl]
            ring
          · have hz : prodingerMat z n j c = 0 := by
              rcases lt_trichotomy (c : ℕ) (j : ℕ) with hlt | heq | hgt
              · have hlt' : (c : ℕ) + 1 < (j : ℕ) := by
                  have : (c : ℕ) ≠ (j : ℕ) - 1 := fun h ↦ hc0 (Fin.ext (by simp [c0, h]))
                  omega
                exact prodingerMat_eq_zero_of_lt z n hlt'
              · exact absurd (Fin.ext heq) hcj
              · exact prodingerMat_eq_zero_of_gt z n (by omega)
            rw [hz, zero_mul, ite_eq_right hc0, ite_eq_right hcj, ite_eq_right hc1,
              ite_eq_right hc2]
            ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hs1 : (∑ c : Fin n, if (c : ℕ) = (j : ℕ) + 1 then -2 * z * v ((j : ℕ) + 1) else 0) =
      if _h1 : (j : ℕ) + 1 < n then -2 * z * v ((j : ℕ) + 1) else 0 := by
    split_ifs with h1
    · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, h1⟩]
      · simp
      · intro c _ hc; exact ite_eq_right fun h ↦ hc (Fin.ext h)
      · simp
    · refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ by have := c.isLt; omega
  have hs2 : (∑ c : Fin n, if (c : ℕ) = (j : ℕ) + 2 then z ^ 2 * v ((j : ℕ) + 2) else 0) =
      if _h2 : (j : ℕ) + 2 < n then z ^ 2 * v ((j : ℕ) + 2) else 0 := by
    split_ifs with h2
    · rw [Finset.sum_eq_single ⟨(j : ℕ) + 2, h2⟩]
      · simp
      · intro c _ hc; exact ite_eq_right fun h ↦ hc (Fin.ext h)
      · simp
    · refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ by have := c.isLt; omega
  rw [hs1, hs2]

private theorem prodingerTransMat_mulVec_eq_row {n : ℕ} (z : R) (v : ℕ → R) (j : Fin n) :
    (prodingerTransMat z n *ᵥ (fun c : Fin n ↦ v c)) j =
      (if 2 ≤ (j : ℕ) then z ^ 2 * v ((j : ℕ) - 2) else 0) +
        (if 1 ≤ (j : ℕ) then -2 * z * v ((j : ℕ) - 1) else 0) + v (j : ℕ) +
        (if _h1 : (j : ℕ) + 1 < n then -z ^ 2 * v ((j : ℕ) + 1) else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ c : Fin n,
      prodingerTransMat z n j c * v c =
        (if (j : ℕ) = (c : ℕ) + 2 then z ^ 2 * v ((j : ℕ) - 2) else 0) +
          (if (j : ℕ) = (c : ℕ) + 1 then -2 * z * v ((j : ℕ) - 1) else 0) +
          (if c = j then v (j : ℕ) else 0) +
          (if (c : ℕ) = (j : ℕ) + 1 then -z ^ 2 * v ((j : ℕ) + 1) else 0) := fun c ↦ by
    rw [prodingerTransMat_apply]
    by_cases hc2 : (j : ℕ) = (c : ℕ) + 2
    · rw [prodingerMat_super_two z n hc2, show (j : ℕ) - 2 = (c : ℕ) by omega,
        ite_eq_left hc2, ite_eq_right (by omega : (j : ℕ) ≠ (c : ℕ) + 1),
        ite_eq_right (Fin.ext_iff.not.mpr (by omega)),
        ite_eq_right (by omega : (c : ℕ) ≠ (j : ℕ) + 1)]
      ring
    · by_cases hc1 : (j : ℕ) = (c : ℕ) + 1
      · rw [prodingerMat_super_one z n hc1, show (j : ℕ) - 1 = (c : ℕ) by omega,
          ite_eq_right hc2, ite_eq_left hc1,
          ite_eq_right (Fin.ext_iff.not.mpr (by omega)),
          ite_eq_right (by omega : (c : ℕ) ≠ (j : ℕ) + 1)]
        ring
      · by_cases hcj : c = j
        · subst hcj
          rw [prodingerMat_diag, one_mul, ite_eq_right hc2, ite_eq_right hc1,
            ite_eq_left rfl, ite_eq_right (by omega : (c : ℕ) ≠ (c : ℕ) + 1)]
          ring
        · by_cases hcs : (c : ℕ) = (j : ℕ) + 1
          · rw [prodingerMat_sub_one z n hcs,
              ite_eq_right hc2, ite_eq_right hc1, ite_eq_right hcj, ite_eq_left hcs, hcs]
            ring
          · have hz : prodingerMat z n c j = 0 := by
              rcases lt_trichotomy (c : ℕ) (j : ℕ) with hlt | heq | hgt
              · exact prodingerMat_eq_zero_of_gt z n (by omega)
              · exact absurd (Fin.ext heq) hcj
              · exact prodingerMat_eq_zero_of_lt z n (by omega)
            rw [hz, zero_mul, ite_eq_right hc2, ite_eq_right hc1, ite_eq_right hcj,
              ite_eq_right hcs]
            ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hs2 : (∑ c : Fin n, if (j : ℕ) = (c : ℕ) + 2 then z ^ 2 * v ((j : ℕ) - 2) else 0) =
      if 2 ≤ (j : ℕ) then z ^ 2 * v ((j : ℕ) - 2) else 0 := by
    split_ifs with hj2
    · rw [Finset.sum_eq_single ⟨(j : ℕ) - 2, by omega⟩]
      · simp [Nat.sub_add_cancel hj2]
      · intro c _ hc
        exact ite_eq_right fun h ↦ hc (Fin.ext (by change (c : ℕ) = (j : ℕ) - 2; omega))
      · simp
    · refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hj2 (by omega)
  have hs1 : (∑ c : Fin n, if (j : ℕ) = (c : ℕ) + 1 then -2 * z * v ((j : ℕ) - 1) else 0) =
      if 1 ≤ (j : ℕ) then -2 * z * v ((j : ℕ) - 1) else 0 := by
    split_ifs with hj1
    · rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hj1]
      · intro c _ hc
        exact ite_eq_right fun h ↦ hc (Fin.ext (by change (c : ℕ) = (j : ℕ) - 1; omega))
      · simp
    · refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hj1 (by omega)
  have hss : (∑ c : Fin n, if (c : ℕ) = (j : ℕ) + 1 then -z ^ 2 * v ((j : ℕ) + 1) else 0) =
      if _h1 : (j : ℕ) + 1 < n then -z ^ 2 * v ((j : ℕ) + 1) else 0 := by
    split_ifs with h1
    · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, h1⟩]
      · simp
      · intro c _ hc; exact ite_eq_right fun h ↦ hc (Fin.ext h)
      · simp
    · refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ by have := c.isLt; omega
  rw [hs2, hs1, hss]

end TruncatedHelpers

section TruncatedCramerSystems

variable (R : Type*) [CommRing R]

/-- Truncated linear system for `fSeries` (`main.tex:211–232`): `prodingerStarMat X h *ᵥ f` agrees
with `Pi.single 0 1` modulo explicit boundary terms of `X`-order at least `2 * h + 1`. -/
theorem prodingerStarMat_mulVec_fSeries (h : ℕ) [NeZero h] :
    ∃ rem : Fin h → R⟦X⟧,
      (∀ j m, m < 2 * h + 1 → PowerSeries.coeff m (rem j) = 0) ∧
      prodingerStarMat (PowerSeries.X : R⟦X⟧) h *ᵥ (fun i : Fin h ↦ fSeries R i) =
        Pi.single 0 1 + rem := by
  let f : Fin h → R⟦X⟧ := fun i ↦ fSeries R i
  let rem : Fin h → R⟦X⟧ :=
    prodingerStarMat (PowerSeries.X : R⟦X⟧) h *ᵥ f - Pi.single 0 1
  refine ⟨rem, fun j m hm ↦ ?_, by dsimp [rem, f]; abel⟩
  simp only [rem, Pi.sub_apply]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · have hj : j = 0 := Fin.ext hj0
    subst hj
    rw [prodingerStarMat_mulVec_apply_zero, Pi.single_eq_same]
    split_ifs with h1
    · have h0 := fSeries_zero_eq R
      have hsub : fSeries R 0 - PowerSeries.X * fSeries R 1 - 1 = 0 := by linear_combination h0
      simp [f, hsub]
    · have hh : h = 1 := by have := NeZero.ne h; omega
      subst hh
      have h0 := fSeries_zero_eq R
      have hdiff : fSeries R 0 - 0 - 1 = PowerSeries.X ^ 1 * fSeries R 1 := by
        rw [pow_one]; linear_combination h0
      change PowerSeries.coeff m (fSeries R 0 - 0 - 1) = 0
      rw [hdiff]
      exact coeff_fSeries_mul_X_lt 1 1 m (by omega)
  · have hrow := prodingerMat_mulVec_eq_row (PowerSeries.X : R⟦X⟧) (fSeries R) j hjpos
    have hstar : (prodingerStarMat (PowerSeries.X : R⟦X⟧) h *ᵥ f) j =
        (prodingerMat (PowerSeries.X : R⟦X⟧) h *ᵥ (fun c : Fin h ↦ fSeries R c)) j := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [prodingerStarMat_apply, ite_eq_right hjpos.ne']
    rw [hstar, hrow, Pi.single_eq_of_ne (Fin.ext_iff.not.mpr hjpos.ne'), sub_zero]
    have hrec := fSeries_fourTerm_succ R ((j : ℕ) - 1)
    rw [show (j : ℕ) - 1 + 1 = (j : ℕ) by omega, show (j : ℕ) - 1 + 2 = (j : ℕ) + 1 by omega,
      show (j : ℕ) - 1 + 3 = (j : ℕ) + 2 by omega] at hrec
    split_ifs with h1 h2
    · have h0 : -PowerSeries.X ^ 2 * fSeries R ((j : ℕ) - 1) + fSeries R j +
          -2 * PowerSeries.X * fSeries R ((j : ℕ) + 1) +
          PowerSeries.X ^ 2 * fSeries R ((j : ℕ) + 2) = 0 := by linear_combination hrec
      rw [h0, map_zero]
    · have hjeq : (j : ℕ) + 2 = h := by omega
      have h0 : -PowerSeries.X ^ 2 * fSeries R ((j : ℕ) - 1) + fSeries R j +
          -2 * PowerSeries.X * fSeries R ((j : ℕ) + 1) + 0 =
          -(PowerSeries.X ^ 2 * fSeries R ((j : ℕ) + 2)) := by linear_combination hrec
      rw [h0, map_neg, coeff_fSeries_mul_X_lt ((j : ℕ) + 2) 2 m (by omega), neg_zero]
    · exfalso; omega
    · have hjeq : (j : ℕ) + 1 = h := by omega
      have h0 : -PowerSeries.X ^ 2 * fSeries R ((j : ℕ) - 1) + fSeries R j + 0 + 0 =
          2 • (PowerSeries.X ^ 1 * fSeries R ((j : ℕ) + 1)) -
            PowerSeries.X ^ 2 * fSeries R ((j : ℕ) + 2) := by
        rw [pow_one, nsmul_eq_mul, Nat.cast_ofNat]
        linear_combination hrec
      rw [h0, map_sub, map_nsmul, coeff_fSeries_mul_X_lt ((j : ℕ) + 1) 1 m (by omega),
        coeff_fSeries_mul_X_lt ((j : ℕ) + 2) 2 m (by omega), smul_zero, sub_self]

/-- `(X)`-adic Cramer stabilization for `fSeries` (`main.tex:284`): for every `1 ≤ h`, `i < h`,
and `n ≤ 2 * h`, `[X^n] f_i` agrees with the `h × h` Cramer solution
`X^(2i) * D_{h - 1 - i} / D_h^*`. -/
theorem coeff_fSeries_eq_cramer {h : ℕ} [NeZero h] (i : Fin h) {n : ℕ} (hn : n ≤ 2 * h) :
    PowerSeries.coeff n (fSeries R i) =
      PowerSeries.coeff n
        (PowerSeries.X ^ (2 * (i : ℕ)) * prodingerDet (PowerSeries.X : R⟦X⟧) (h - 1 - i) *
          (↑((isUnit_prodingerStarDet_X (R := R) h).unit⁻¹) : R⟦X⟧)) := by
  obtain ⟨rem, hrem, hmul⟩ := prodingerStarMat_mulVec_fSeries R h
  let M : Matrix (Fin h) (Fin h) R⟦X⟧ := prodingerStarMat PowerSeries.X h
  let fvec : Fin h → R⟦X⟧ := fun j ↦ fSeries R j
  let u : (R⟦X⟧)ˣ := (isUnit_prodingerStarDet_X (R := R) h).unit
  have hu : (u : R⟦X⟧) = prodingerStarDet PowerSeries.X h := IsUnit.unit_spec _
  have hdet_eq : prodingerStarDet (PowerSeries.X : R⟦X⟧) h • fvec =
      M.cramer (Pi.single 0 1) + M.adjugate *ᵥ rem := by
    calc prodingerStarDet (PowerSeries.X : R⟦X⟧) h • fvec
        = (M.det • (1 : Matrix (Fin h) (Fin h) R⟦X⟧)) *ᵥ fvec := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
      _ = (M.adjugate * M) *ᵥ fvec := by rw [Matrix.adjugate_mul]
      _ = M.adjugate *ᵥ (M *ᵥ fvec) := by rw [Matrix.mulVec_mulVec]
      _ = M.adjugate *ᵥ (Pi.single 0 1 + rem) := by rw [hmul]
      _ = M.adjugate *ᵥ Pi.single 0 1 + M.adjugate *ᵥ rem := Matrix.mulVec_add _ _ _
      _ = M.cramer (Pi.single 0 1) + M.adjugate *ᵥ rem := by
          rw [Matrix.cramer_eq_adjugate_mulVec]
  have hcoeff_det : ∀ m < 2 * h + 1,
      PowerSeries.coeff m (prodingerStarDet (PowerSeries.X : R⟦X⟧) h * fSeries R i) =
        PowerSeries.coeff m
          (PowerSeries.X ^ (2 * (i : ℕ)) * prodingerDet PowerSeries.X (h - 1 - i)) := by
    intro m hm
    have hi := congrFun hdet_eq i
    simp only [fvec, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
    rw [hi, map_add, cramer_prodingerStarMat_single_zero,
      coeff_mulVec_of_vanish M.adjugate rem hrem i m hm, add_zero]
  have hinv : (↑(u⁻¹) : R⟦X⟧) * prodingerStarDet PowerSeries.X h = 1 := by
    rw [← hu, u.inv_mul]
  change PowerSeries.coeff n (fSeries R i) =
    PowerSeries.coeff n
      (PowerSeries.X ^ (2 * (i : ℕ)) * prodingerDet (PowerSeries.X : R⟦X⟧) (h - 1 - i) *
        (↑(u⁻¹) : R⟦X⟧))
  calc PowerSeries.coeff n (fSeries R i)
      = PowerSeries.coeff n
          ((↑(u⁻¹) : R⟦X⟧) * (prodingerStarDet (PowerSeries.X : R⟦X⟧) h * fSeries R i)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = PowerSeries.coeff n
          ((↑(u⁻¹) : R⟦X⟧) *
            (PowerSeries.X ^ (2 * (i : ℕ)) * prodingerDet PowerSeries.X (h - 1 - i))) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hsum : xy.1 + xy.2 = n := Finset.mem_antidiagonal.mp hxy
        rw [hcoeff_det xy.2 (by omega)]
    _ = PowerSeries.coeff n
          (PowerSeries.X ^ (2 * (i : ℕ)) * prodingerDet (PowerSeries.X : R⟦X⟧) (h - 1 - i) *
            (↑(u⁻¹) : R⟦X⟧)) := by
        rw [mul_comm]

/-- Truncated linear system for `phiSeries` (`main.tex:343–353`):
`prodingerTransMat X n *ᵥ φ` agrees with `Pi.single 0 1 - Pi.single 1 X` (when `n ≥ 2`, or
`Pi.single 0 1` when `n = 1`) modulo explicit boundary terms of `X`-order at least `n + 2`. -/
theorem prodingerTransMat_mulVec_phiSeries (n : ℕ) [NeZero n] :
    ∃ rem : Fin n → R⟦X⟧,
      (∀ j m, m < n + 2 → PowerSeries.coeff m (rem j) = 0) ∧
      prodingerTransMat (PowerSeries.X : R⟦X⟧) n *ᵥ (fun i : Fin n ↦ phiSeries R i) =
        (Pi.single 0 (1 : R⟦X⟧) -
          if h1 : 1 < n then Pi.single ⟨1, h1⟩ (PowerSeries.X : R⟦X⟧) else 0) + rem := by
  let φ : Fin n → R⟦X⟧ := fun i ↦ phiSeries R i
  let rhs : Fin n → R⟦X⟧ :=
    Pi.single 0 1 - if h1 : 1 < n then Pi.single ⟨1, h1⟩ (PowerSeries.X : R⟦X⟧) else 0
  let rem : Fin n → R⟦X⟧ := prodingerTransMat (PowerSeries.X : R⟦X⟧) n *ᵥ φ - rhs
  refine ⟨rem, fun j m hm ↦ ?_, by dsimp [rem, rhs, φ]; abel⟩
  simp only [rem, Pi.sub_apply]
  have hrow := prodingerTransMat_mulVec_eq_row (PowerSeries.X : R⟦X⟧) (phiSeries R) j
  change PowerSeries.coeff m ((prodingerTransMat (PowerSeries.X : R⟦X⟧) n *ᵥ φ) j - rhs j) = 0
  rw [hrow]
  rcases Nat.lt_trichotomy (j : ℕ) 1 with hj0 | hj1 | hjge2
  · have hjz : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst hjz
    simp only [Fin.val_zero, Nat.not_le_of_gt (by decide : 0 < 2), ↓reduceIte,
      Nat.not_le_of_gt (by decide : 0 < 1), zero_add, rhs, Pi.sub_apply, Pi.single_eq_same]
    have hne0 : ∀ h1 : 1 < n, (0 : Fin n) ≠ ⟨1, h1⟩ := fun h1 h ↦ by
      have := congrArg Fin.val h; simp at this
    by_cases h1n : 1 < n
    · rw [dite_eq_left_of_eq_true (eq_true h1n), dite_eq_left_of_eq_true (eq_true h1n),
        Pi.single_eq_of_ne (hne0 h1n), sub_zero]
      have h0 : phiSeries R 0 + -PowerSeries.X ^ 2 * phiSeries R 1 - 1 = 0 := by
        linear_combination phiSeries_row_zero R
      rw [h0, map_zero]
    · have hn1 : n = 1 := by have := NeZero.ne n; omega
      subst hn1
      rw [dite_eq_right (fun h ↦ h1n h), dite_eq_right (fun h ↦ h1n h),
        Pi.zero_apply, sub_zero, add_zero]
      have h0 : phiSeries R 0 - 1 = PowerSeries.X ^ 2 * phiSeries R 1 := by
        linear_combination phiSeries_row_zero R
      rw [h0]
      exact coeff_phiSeries_mul_X_lt 1 2 m (by omega)
  · have hjone : (j : ℕ) = 1 := hj1
    have h1n : 1 < n := hjone ▸ j.isLt
    have hj_eq : j = ⟨1, h1n⟩ := Fin.ext hjone
    rw [hj_eq]
    have h1ne0 : (⟨1, h1n⟩ : Fin n) ≠ 0 := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    simp only [Nat.not_le_of_gt (by decide : 1 < 2), ↓reduceIte, le_refl, zero_add,
      Nat.sub_self, rhs, Pi.sub_apply, Pi.single_eq_of_ne h1ne0,
      dite_eq_left_of_eq_true (eq_true h1n), Pi.single_eq_same]
    split_ifs with h2n
    · have h0 : -2 * PowerSeries.X * phiSeries R 0 + phiSeries R 1 +
          -PowerSeries.X ^ 2 * phiSeries R (1 + 1) - (0 - PowerSeries.X) = 0 := by
        linear_combination phiSeries_row_one R
      rw [h0, map_zero]
    · have hn2 : n = 2 := by omega
      have h0 : -2 * PowerSeries.X * phiSeries R 0 + phiSeries R 1 + 0 - (0 - PowerSeries.X) =
          PowerSeries.X ^ 2 * phiSeries R 2 := by linear_combination phiSeries_row_one R
      rw [h0]
      exact coeff_phiSeries_mul_X_lt 2 2 m (by omega)
  · have hj0 : j ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
    have hj1 : ∀ h1 : 1 < n, j ≠ ⟨1, h1⟩ := fun h1 h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have h1n : 1 < n := lt_trans (by omega : 1 < (j : ℕ)) j.isLt
    simp only [show 2 ≤ (j : ℕ) by omega, ↓reduceIte, show 1 ≤ (j : ℕ) by omega, rhs,
      Pi.sub_apply, Pi.single_eq_of_ne hj0, dite_eq_left_of_eq_true (eq_true h1n),
      Pi.single_eq_of_ne (hj1 h1n), sub_zero]
    have hrec := phiSeries_row_add_two R ((j : ℕ) - 2)
    rw [show (j : ℕ) - 2 + 1 = (j : ℕ) - 1 by omega, show (j : ℕ) - 2 + 2 = (j : ℕ) by omega,
      show (j : ℕ) - 2 + 3 = (j : ℕ) + 1 by omega] at hrec
    split_ifs with hjnext
    · have h0 : PowerSeries.X ^ 2 * phiSeries R ((j : ℕ) - 2) +
          -2 * PowerSeries.X * phiSeries R ((j : ℕ) - 1) + phiSeries R (j : ℕ) +
          -PowerSeries.X ^ 2 * phiSeries R ((j : ℕ) + 1) = 0 := by linear_combination hrec
      rw [h0, map_zero]
    · have hjeq : (j : ℕ) + 1 = n := by omega
      have h0 : PowerSeries.X ^ 2 * phiSeries R ((j : ℕ) - 2) +
          -2 * PowerSeries.X * phiSeries R ((j : ℕ) - 1) + phiSeries R (j : ℕ) + 0 =
          PowerSeries.X ^ 2 * phiSeries R ((j : ℕ) + 1) := by linear_combination hrec
      rw [h0]
      exact coeff_phiSeries_mul_X_lt ((j : ℕ) + 1) 2 m (by omega)

/-- Repaired truncated linear system for `psiSeries` (`main.tex:354–366`):
`prodingerTransMat X n *ᵥ ψ` agrees with `X^2 φ_0 (1, 0, ..., 0)^T` modulo explicit boundary terms
of `X`-order at least `n + 4`. -/
theorem prodingerTransMat_mulVec_psiSeries (n : ℕ) [NeZero n] :
    ∃ rem : Fin n → R⟦X⟧,
      (∀ j m, m < n + 4 → PowerSeries.coeff m (rem j) = 0) ∧
      prodingerTransMat (PowerSeries.X : R⟦X⟧) n *ᵥ (fun i : Fin n ↦ psiSeries R i) =
        (PowerSeries.X : R⟦X⟧) ^ 2 • (Pi.single 0 (phiSeries R 0) : Fin n → R⟦X⟧) + rem := by
  let ψ : Fin n → R⟦X⟧ := fun i ↦ psiSeries R i
  let rhs : Fin n → R⟦X⟧ :=
    (PowerSeries.X : R⟦X⟧) ^ 2 • (Pi.single 0 (phiSeries R 0) : Fin n → R⟦X⟧)
  let rem : Fin n → R⟦X⟧ := prodingerTransMat (PowerSeries.X : R⟦X⟧) n *ᵥ ψ - rhs
  refine ⟨rem, fun j m hm ↦ ?_, by dsimp [rem, rhs, ψ]; abel⟩
  simp only [rem, Pi.sub_apply, rhs, Pi.smul_apply, smul_eq_mul]
  have hrow := prodingerTransMat_mulVec_eq_row (PowerSeries.X : R⟦X⟧) (psiSeries R) j
  change PowerSeries.coeff m ((prodingerTransMat (PowerSeries.X : R⟦X⟧) n *ᵥ ψ) j -
      PowerSeries.X ^ 2 * (Pi.single 0 (phiSeries R 0) : Fin n → R⟦X⟧) j) = 0
  rw [hrow]
  rcases Nat.lt_trichotomy (j : ℕ) 1 with hj0 | hj1 | hjge2
  · have hjz : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst hjz
    simp only [Fin.val_zero, Nat.not_le_of_gt (by decide : 0 < 2), ↓reduceIte,
      Nat.not_le_of_gt (by decide : 0 < 1), zero_add, Pi.single_eq_same]
    split_ifs with h1n
    · have h0 : psiSeries R 0 + -PowerSeries.X ^ 2 * psiSeries R 1 -
          PowerSeries.X ^ 2 * phiSeries R 0 = 0 := by
        linear_combination psiSeries_row_zero R
      rw [h0, map_zero]
    · have hn1 : n = 1 := by have := NeZero.ne n; omega
      subst hn1
      have h0 : psiSeries R 0 + 0 - PowerSeries.X ^ 2 * phiSeries R 0 =
          PowerSeries.X ^ 2 * psiSeries R 1 := by linear_combination psiSeries_row_zero R
      rw [h0]
      exact coeff_psiSeries_mul_X_lt 1 2 m (by omega)
  · have hjone : (j : ℕ) = 1 := hj1
    have hjne : j ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
    simp only [hjone, Nat.not_le_of_gt (by decide : 1 < 2), ↓reduceIte, le_refl, zero_add,
      Nat.sub_self, Pi.single_eq_of_ne hjne, mul_zero, sub_zero]
    split_ifs with h2n
    · have h0 : -2 * PowerSeries.X * psiSeries R 0 + psiSeries R 1 +
          -PowerSeries.X ^ 2 * psiSeries R (1 + 1) = 0 := by
        linear_combination psiSeries_row_one R
      rw [h0, map_zero]
    · have hn_eq : n = 2 := by have := j.isLt; omega
      subst hn_eq
      have h0 : -2 * PowerSeries.X * psiSeries R 0 + psiSeries R 1 + 0 =
          PowerSeries.X ^ 2 * psiSeries R 2 := by linear_combination psiSeries_row_one R
      rw [h0]
      exact coeff_psiSeries_mul_X_lt 2 2 m (by omega)
  · have hjne : j ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
    simp only [show 2 ≤ (j : ℕ) by omega, ↓reduceIte, show 1 ≤ (j : ℕ) by omega,
      Pi.single_eq_of_ne hjne, mul_zero, sub_zero]
    have hrec := psiSeries_row_add_two R ((j : ℕ) - 2)
    rw [show (j : ℕ) - 2 + 1 = (j : ℕ) - 1 by omega, show (j : ℕ) - 2 + 2 = (j : ℕ) by omega,
      show (j : ℕ) - 2 + 3 = (j : ℕ) + 1 by omega] at hrec
    split_ifs with hjn
    · have h0 : PowerSeries.X ^ 2 * psiSeries R ((j : ℕ) - 2) +
          -2 * PowerSeries.X * psiSeries R ((j : ℕ) - 1) + psiSeries R (j : ℕ) +
          -PowerSeries.X ^ 2 * psiSeries R ((j : ℕ) + 1) = 0 := by linear_combination hrec
      rw [h0, map_zero]
    · have hjeq : (j : ℕ) + 1 = n := by omega
      have h0 : PowerSeries.X ^ 2 * psiSeries R ((j : ℕ) - 2) +
          -2 * PowerSeries.X * psiSeries R ((j : ℕ) - 1) + psiSeries R (j : ℕ) + 0 =
          PowerSeries.X ^ 2 * psiSeries R ((j : ℕ) + 1) := by linear_combination hrec
      rw [h0]
      exact coeff_psiSeries_mul_X_lt ((j : ℕ) + 1) 2 m (by omega)

/-- `(X)`-adic Cramer stabilization for `psiSeries` (`main.tex:372, 386, 413`): for every
`1 ≤ n`, `i < n`, and `m ≤ n + 3`, `[X^m] ψ_i` agrees with the `n × n` Cramer solution of
`prodingerTransMat X n *ᵥ v = X^2 φ_0 e_0`. -/
theorem coeff_psiSeries_eq_cramer {n : ℕ} [NeZero n] (i : Fin n) {m : ℕ} (hm : m ≤ n + 3) :
    PowerSeries.coeff m (psiSeries R i) =
      PowerSeries.coeff m
        (PowerSeries.X ^ 2 * phiSeries R 0 *
          ((prodingerTransMat (PowerSeries.X : R⟦X⟧) n).cramer (Pi.single 0 1) i) *
          (↑((isUnit_prodingerDet_X (R := R) n).unit⁻¹) : R⟦X⟧)) := by
  obtain ⟨rem, hrem, hmul⟩ := prodingerTransMat_mulVec_psiSeries R n
  let M : Matrix (Fin n) (Fin n) R⟦X⟧ := prodingerTransMat PowerSeries.X n
  let pvec : Fin n → R⟦X⟧ := fun j ↦ psiSeries R j
  let u : (R⟦X⟧)ˣ := (isUnit_prodingerDet_X (R := R) n).unit
  have hu : (u : R⟦X⟧) = prodingerDet PowerSeries.X n := IsUnit.unit_spec _
  have hdet_eq : prodingerDet (PowerSeries.X : R⟦X⟧) n • pvec =
      (PowerSeries.X ^ 2 * phiSeries R 0) • M.cramer (Pi.single 0 1) + M.adjugate *ᵥ rem := by
    calc prodingerDet (PowerSeries.X : R⟦X⟧) n • pvec
        = (M.det • (1 : Matrix (Fin n) (Fin n) R⟦X⟧)) *ᵥ pvec := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
          dsimp [M]
          rw [prodingerTransDet_eq]
      _ = (M.adjugate * M) *ᵥ pvec := by rw [Matrix.adjugate_mul]
      _ = M.adjugate *ᵥ (M *ᵥ pvec) := by rw [Matrix.mulVec_mulVec]
      _ = M.adjugate *ᵥ
            ((PowerSeries.X : R⟦X⟧) ^ 2 • (Pi.single 0 (phiSeries R 0) : Fin n → R⟦X⟧) + rem) :=
          by rw [hmul]
      _ = M.adjugate *ᵥ ((PowerSeries.X ^ 2 * phiSeries R 0) • Pi.single 0 1) +
            M.adjugate *ᵥ rem := by
          have hvec : (PowerSeries.X : R⟦X⟧) ^ 2 •
              (Pi.single 0 (phiSeries R 0) : Fin n → R⟦X⟧) =
              (PowerSeries.X ^ 2 * phiSeries R 0) • Pi.single 0 1 := by
            ext j
            by_cases hj : j = 0 <;> simp [hj]
          rw [Matrix.mulVec_add, hvec]
      _ = (PowerSeries.X ^ 2 * phiSeries R 0) • M.cramer (Pi.single 0 1) + M.adjugate *ᵥ rem := by
          rw [Matrix.mulVec_smul, Matrix.cramer_eq_adjugate_mulVec]
  have hcoeff_det : ∀ r < n + 4,
      PowerSeries.coeff r (prodingerDet (PowerSeries.X : R⟦X⟧) n * psiSeries R i) =
        PowerSeries.coeff r
          (PowerSeries.X ^ 2 * phiSeries R 0 * M.cramer (Pi.single 0 1) i) := by
    intro r hr
    have hi := congrFun hdet_eq i
    simp only [pvec, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
    rw [hi, map_add, coeff_mulVec_of_vanish M.adjugate rem hrem i r hr, add_zero]
  have hinv : (↑(u⁻¹) : R⟦X⟧) * prodingerDet PowerSeries.X n = 1 := by
    rw [← hu, u.inv_mul]
  change PowerSeries.coeff m (psiSeries R i) =
    PowerSeries.coeff m
      (PowerSeries.X ^ 2 * phiSeries R 0 * M.cramer (Pi.single 0 1) i * (↑(u⁻¹) : R⟦X⟧))
  calc PowerSeries.coeff m (psiSeries R i)
      = PowerSeries.coeff m
          ((↑(u⁻¹) : R⟦X⟧) * (prodingerDet (PowerSeries.X : R⟦X⟧) n * psiSeries R i)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = PowerSeries.coeff m
          ((↑(u⁻¹) : R⟦X⟧) *
            (PowerSeries.X ^ 2 * phiSeries R 0 * M.cramer (Pi.single 0 1) i)) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hsum : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy
        rw [hcoeff_det xy.2 (by omega)]
    _ = PowerSeries.coeff m
          (PowerSeries.X ^ 2 * phiSeries R 0 * M.cramer (Pi.single 0 1) i *
            (↑(u⁻¹) : R⟦X⟧)) := by
        rw [mul_comm]

end TruncatedCramerSystems

end Papers.arxiv_2012_01178
