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

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Band Matrix Determinants and Cramer's Rule for S-Motzkin Path Recursions

Formalization of the banded Toeplitz matrices, determinant recurrences, Cramer's rule
solutions, sequence $\tau_i$, and power series unit results from Sections 2 and 3 of Helmut
Prodinger, *An elementary approach to solve recursions relative to the enumeration of S-Motzkin
paths* (`arXiv:2012.01178v2`), over an arbitrary commutative ring `R` and `z : R`.

## Main declarations

* `Papers.arxiv_2012_01178.prodingerMat`, `Papers.arxiv_2012_01178.prodingerStarMat`,
  `Papers.arxiv_2012_01178.prodingerTransMat`: banded matrix $M_h(z)$, modified first-row
  matrix $M_h^*(z)$, and transpose $\mathcal{M}_h(z) = M_h(z)^{\mathsf{T}}$.
* `Papers.arxiv_2012_01178.prodingerDet`, `Papers.arxiv_2012_01178.prodingerStarDet`,
  `Papers.arxiv_2012_01178.prodingerTransDet_eq`: determinants $D_h(z)$, $D_h^*(z)$, small
  evaluations, ring-homomorphism maps, `prodingerStarDet_add_two`, `prodingerDet_add_three`.
* `Papers.arxiv_2012_01178.cramer_prodingerStarMat_single_zero`,
  `Papers.arxiv_2012_01178.prodingerStarDet_mul_eq_of_mulVec`: Cramer's rule for $M_h^*(z) v = e_0$.
* `Papers.arxiv_2012_01178.tauSeq`, `Papers.arxiv_2012_01178.tauSeq_gf`,
  `Papers.arxiv_2012_01178.tauSeq_eq_sum_choose`: sequence $\tau_i(z)$, generating function
  identity in `R⟦X⟧`, and binomial sum formula.
* `Papers.arxiv_2012_01178.cramer_prodingerTransMat_single_zero`,
  `Papers.arxiv_2012_01178.prodingerDet_mul_eq_of_prodingerTransMat_mulVec`: Cramer's rule for
  $\mathcal{M}_n(z) v = e_0$.
* `Papers.arxiv_2012_01178.constantCoeff_prodingerDet_X`,
  `Papers.arxiv_2012_01178.constantCoeff_prodingerStarDet_X`,
  `Papers.arxiv_2012_01178.isUnit_prodingerDet_X`,
  `Papers.arxiv_2012_01178.isUnit_prodingerStarDet_X`: constant coefficients and units in `R⟦X⟧`.

## Source correspondence

Sections 2 and 3 of `main.tex`:
* Banded matrices, recurrences, and initial values (`lines 211–263, 276`): `prodingerMat`,
  `prodingerStarMat`, `prodingerDet`, `prodingerStarDet`, `prodingerDet_two`,
  `prodingerStarDet_add_two`, `prodingerDet_add_three`.
* First Cramer system (`lines 282–285`): `cramer_prodingerStarMat_single_zero`,
  `prodingerStarDet_mul_eq_of_mulVec`.
* Transposed matrix, $\tau_i$, second Cramer system (`lines 331–381`): `prodingerTransMat`,
  `prodingerTransDet_eq`, `tauSeq`, `tauSeq_gf`, `tauSeq_eq_sum_choose`,
  `cramer_prodingerTransMat_single_zero`, `prodingerDet_mul_eq_of_prodingerTransMat_mulVec`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01178

open scoped Matrix PowerSeries

section Matrices

variable {R : Type*} [CommRing R]

/-- The `h × h` banded Toeplitz matrix with diagonal `1`, first superdiagonal `-2 * z`, second
superdiagonal `z ^ 2`, first subdiagonal `-z ^ 2`, and `0` elsewhere. -/
def prodingerMat (z : R) (h : ℕ) : Matrix (Fin h) (Fin h) R :=
  Matrix.of fun (i j : Fin h) ↦
    if (j : ℕ) = (i : ℕ) then 1 else if (j : ℕ) = (i : ℕ) + 1 then -2 * z
    else if (j : ℕ) = (i : ℕ) + 2 then z ^ 2
    else if (i : ℕ) = (j : ℕ) + 1 then -z ^ 2 else 0

theorem prodingerMat_def (z : R) (h : ℕ) :
    prodingerMat z h = Matrix.of fun (i j : Fin h) ↦
      if (j : ℕ) = (i : ℕ) then 1 else if (j : ℕ) = (i : ℕ) + 1 then -2 * z
      else if (j : ℕ) = (i : ℕ) + 2 then z ^ 2
      else if (i : ℕ) = (j : ℕ) + 1 then -z ^ 2 else 0 := rfl

theorem prodingerMat_apply (z : R) (h : ℕ) (i j : Fin h) :
    prodingerMat z h i j =
      if (j : ℕ) = (i : ℕ) then 1 else if (j : ℕ) = (i : ℕ) + 1 then -2 * z
      else if (j : ℕ) = (i : ℕ) + 2 then z ^ 2
      else if (i : ℕ) = (j : ℕ) + 1 then -z ^ 2 else 0 := rfl

@[simp] theorem prodingerMat_diag (z : R) (h : ℕ) (i : Fin h) : prodingerMat z h i i = 1 := by
  simp [prodingerMat_apply]

theorem prodingerMat_super_one (z : R) (h : ℕ) {i j : Fin h} (hij : (j : ℕ) = (i : ℕ) + 1) :
    prodingerMat z h i j = -2 * z := by
  rw [prodingerMat_apply, ite_eq_right (by omega), ite_eq_left hij]

theorem prodingerMat_super_two (z : R) (h : ℕ) {i j : Fin h} (hij : (j : ℕ) = (i : ℕ) + 2) :
    prodingerMat z h i j = z ^ 2 := by
  rw [prodingerMat_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hij]

theorem prodingerMat_sub_one (z : R) (h : ℕ) {i j : Fin h} (hij : (i : ℕ) = (j : ℕ) + 1) :
    prodingerMat z h i j = -z ^ 2 := by
  rw [prodingerMat_apply, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left hij]

theorem prodingerMat_eq_zero_of_lt (z : R) (h : ℕ) {i j : Fin h}
    (hij : (j : ℕ) + 1 < (i : ℕ)) : prodingerMat z h i j = 0 := by
  rw [prodingerMat_apply, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem prodingerMat_eq_zero_of_gt (z : R) (h : ℕ) {i j : Fin h}
    (hij : (i : ℕ) + 2 < (j : ℕ)) : prodingerMat z h i j = 0 := by
  rw [prodingerMat_apply, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

@[simp] theorem prodingerMat_submatrix_succ (z : R) (h : ℕ) :
    (prodingerMat z (h + 1)).submatrix Fin.succ Fin.succ = prodingerMat z h := by
  ext i j; simp [prodingerMat_apply]

@[simp] theorem prodingerMat_at_zero (h : ℕ) : prodingerMat (0 : R) h = 1 := by
  ext i j; rw [prodingerMat_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (j : ℕ) ≠ (i : ℕ) := fun hval ↦ hij (Fin.ext hval.symm)
    simp [hij, hne]

@[simp] theorem map_prodingerMat {S : Type*} [CommRing S] (f : R →+* S) (z : R) (h : ℕ) :
    (prodingerMat z h).map f = prodingerMat (f z) h := by
  ext i j; rw [Matrix.map_apply, prodingerMat_apply, prodingerMat_apply]
  split_ifs <;> simp [map_ofNat]

/-- The `h × h` modified matrix agreeing with `prodingerMat z h` on rows `i ≥ 1`, with row `0`
having `(0, 0) = 1`, `(0, 1) = -z`, and `0` elsewhere. -/
def prodingerStarMat (z : R) (h : ℕ) : Matrix (Fin h) (Fin h) R :=
  Matrix.of fun (i j : Fin h) ↦
    if (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then -z else 0
    else prodingerMat z h i j

theorem prodingerStarMat_def (z : R) (h : ℕ) :
    prodingerStarMat z h = Matrix.of fun (i j : Fin h) ↦
      if (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then -z else 0
      else prodingerMat z h i j := rfl

theorem prodingerStarMat_apply (z : R) (h : ℕ) (i j : Fin h) :
    prodingerStarMat z h i j =
      if (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then -z else 0
      else prodingerMat z h i j := rfl

@[simp] theorem prodingerStarMat_submatrix_succ (z : R) (h : ℕ) :
    (prodingerStarMat z (h + 1)).submatrix Fin.succ Fin.succ = prodingerMat z h := by
  ext i j; simp [prodingerStarMat_apply, prodingerMat_apply]

@[simp]
theorem prodingerStarMat_at_zero (h : ℕ) : prodingerStarMat (0 : R) h = 1 := by
  ext i j
  rw [prodingerStarMat_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi0 : (i : ℕ) = 0 <;> simp [hi0]
  · by_cases hi0 : (i : ℕ) = 0
    · have hj0 : (j : ℕ) ≠ 0 := fun hval ↦ hij (Fin.ext (hi0.trans hval.symm))
      simp [hij, hi0, hj0]
    · have hmat : prodingerMat (0 : R) h i j = 0 := by
        rw [prodingerMat_at_zero, Matrix.one_apply_ne hij]
      simp [hij, hi0, hmat]

@[simp] theorem map_prodingerStarMat {S : Type*} [CommRing S] (f : R →+* S) (z : R) (h : ℕ) :
    (prodingerStarMat z h).map f = prodingerStarMat (f z) h := by
  ext i j
  rw [Matrix.map_apply, prodingerStarMat_apply, prodingerStarMat_apply]
  split_ifs <;> first
    | simp
    | rw [← Matrix.map_apply (f := f), map_prodingerMat]

/-- The transpose `(prodingerMat z h)ᵀ` governing the reverse S-Motzkin recurrence. -/
def prodingerTransMat (z : R) (h : ℕ) : Matrix (Fin h) (Fin h) R := (prodingerMat z h)ᵀ

theorem prodingerTransMat_def (z : R) (h : ℕ) :
    prodingerTransMat z h = (prodingerMat z h)ᵀ := rfl

theorem prodingerTransMat_apply (z : R) (h : ℕ) (i j : Fin h) :
    prodingerTransMat z h i j = prodingerMat z h j i := rfl

@[simp] theorem prodingerTransMat_submatrix_succ (z : R) (h : ℕ) :
    (prodingerTransMat z (h + 1)).submatrix Fin.succ Fin.succ = prodingerTransMat z h := by
  ext i j; simp [prodingerTransMat_apply, prodingerMat_apply]

@[simp] theorem map_prodingerTransMat {S : Type*} [CommRing S] (f : R →+* S) (z : R) (h : ℕ) :
    (prodingerTransMat z h).map f = prodingerTransMat (f z) h := by
  ext i j
  rw [Matrix.map_apply, prodingerTransMat_apply, prodingerTransMat_apply,
    ← Matrix.map_apply (f := f), map_prodingerMat]

end Matrices

section Helpers

variable {R : Type*} [CommRing R]

private lemma succAbove_val_of_lt {n : ℕ} (i : Fin (n + 1)) (c : Fin n)
    (hc : (c : ℕ) < (i : ℕ)) : (i.succAbove c : ℕ) = c := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hc)]; rfl

private lemma succAbove_val_of_le {n : ℕ} (i : Fin (n + 1)) (c : Fin n)
    (hc : (i : ℕ) ≤ (c : ℕ)) : (i.succAbove c : ℕ) = c + 1 := by
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hc)]; rfl

private lemma lt_of_ite_lt {m : ℕ} (x : Fin (m - 1)) (r : Fin m) :
    (if (x : ℕ) < (r : ℕ) then (x : ℕ) else (x : ℕ) + 1) < m := by
  have hx := x.isLt; have hr := r.isLt; split_ifs <;> omega

private lemma prodingerMat_eq_of_val {z : R} {h₁ h₂ : ℕ} (d : ℕ)
    {i₁ j₁ : Fin h₁} {i₂ j₂ : Fin h₂}
    (hi : (i₁ : ℕ) = (i₂ : ℕ) + d) (hj : (j₁ : ℕ) = (j₂ : ℕ) + d) :
    prodingerMat z h₁ i₁ j₁ = prodingerMat z h₂ i₂ j₂ := by
  simp only [prodingerMat_apply, hi, hj]
  have h1 : (j₂ : ℕ) + d = (i₂ : ℕ) + d ↔ (j₂ : ℕ) = (i₂ : ℕ) := by omega
  have h2 : (j₂ : ℕ) + d = (i₂ : ℕ) + d + 1 ↔ (j₂ : ℕ) = (i₂ : ℕ) + 1 := by omega
  have h3 : (j₂ : ℕ) + d = (i₂ : ℕ) + d + 2 ↔ (j₂ : ℕ) = (i₂ : ℕ) + 2 := by omega
  have h4 : (i₂ : ℕ) + d = (j₂ : ℕ) + d + 1 ↔ (i₂ : ℕ) = (j₂ : ℕ) + 1 := by omega
  simp only [h1, h2, h3, h4]

private lemma det_eq_apply_zero_mul_of_col_zero {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hcol : ∀ i : Fin m, M i.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have htail : (∑ i : Fin m, (-1 : R) ^ ((i.succ : ℕ)) * M i.succ 0 *
      (M.submatrix i.succ.succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hcol i, mul_zero, zero_mul]
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]

private lemma det_eq_apply_zero_mul_of_row_zero {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hrow : ∀ j : Fin m, M 0 j.succ = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [← Matrix.det_transpose, det_eq_apply_zero_mul_of_col_zero Mᵀ hrow, Matrix.transpose_apply,
    ← Matrix.det_transpose]; rfl

private lemma det_eq_of_row_single {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (r c : Fin m)
    (val : R) (hval : M r c = val) (hzero : ∀ j : Fin m, j ≠ c → M r j = 0) :
    M.det = (-1 : R) ^ ((r : ℕ) + (c : ℕ)) * val *
      (Matrix.of fun x y : Fin (m - 1) ↦
        M ⟨if (x : ℕ) < (r : ℕ) then (x : ℕ) else (x : ℕ) + 1, lt_of_ite_lt x r⟩
          ⟨if (y : ℕ) < (c : ℕ) then (y : ℕ) else (y : ℕ) + 1, lt_of_ite_lt y c⟩).det := by
  have hm : m = (m - 1) + 1 := by have := r.isLt; omega
  let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm.symm
  let M' := M.submatrix e e; let r' := e.symm r; let c' := e.symm c
  rw [← Matrix.det_submatrix_equiv_self e M, Matrix.det_succ_row M' r']
  have honly : ∀ j' : Fin ((m - 1) + 1), j' ≠ c' → (-1 : R) ^ ((r' : ℕ) + (j' : ℕ)) * M' r' j' *
      (M'.submatrix r'.succAbove j'.succAbove).det = 0 := fun j' hj' ↦ by
    have hz : M' r' j' = 0 := by
      simp only [M', Matrix.submatrix_apply, r', e.apply_symm_apply]
      exact hzero (e j') fun h ↦ hj' ((Equiv.eq_symm_apply e).mpr h)
    rw [hz, mul_zero, zero_mul]
  rw [Finset.sum_eq_single c' (fun j' _ hj' ↦ honly j' hj') (by simp)]
  have hM'rc : M' r' c' = val := by
    simp only [M', Matrix.submatrix_apply, r', c', e.apply_symm_apply, hval]
  have hsub : M'.submatrix r'.succAbove c'.succAbove = Matrix.of fun x y : Fin (m - 1) ↦
      M ⟨if (x : ℕ) < (r : ℕ) then (x : ℕ) else (x : ℕ) + 1, lt_of_ite_lt x r⟩
        ⟨if (y : ℕ) < (c : ℕ) then (y : ℕ) else (y : ℕ) + 1, lt_of_ite_lt y c⟩ := by
    ext x y; simp only [M', Matrix.submatrix_apply, Matrix.of_apply]
    have h1 : (e (r'.succAbove x) : ℕ) = if (x : ℕ) < (r : ℕ) then (x : ℕ) else (x : ℕ) + 1 := by
      split_ifs with hx
      · exact succAbove_val_of_lt r' x hx
      · exact succAbove_val_of_le r' x (Nat.le_of_not_lt hx)
    have h2 : (e (c'.succAbove y) : ℕ) = if (y : ℕ) < (c : ℕ) then (y : ℕ) else (y : ℕ) + 1 := by
      split_ifs with hy
      · exact succAbove_val_of_lt c' y hy
      · exact succAbove_val_of_le c' y (Nat.le_of_not_lt hy)
    exact congrArg₂ (M · ·) (Fin.ext h1) (Fin.ext h2)
  rw [show (r' : ℕ) = (r : ℕ) from rfl, show (c' : ℕ) = (c : ℕ) from rfl, hM'rc, hsub]

private lemma det_updateCol_single_zero {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)) :
    (A.updateCol i (Pi.single 0 1)).det =
      (-1 : R) ^ (i : ℕ) * (A.submatrix Fin.succ i.succAbove).det := by
  let M := A.updateCol i (Pi.single 0 1)
  rw [← Matrix.det_transpose, det_eq_of_row_single Mᵀ i 0 1
    (by simp [M, Matrix.updateCol_self]) (fun r hr ↦ by simp [M, Matrix.updateCol_self, hr])]
  have hsign : (-1 : R) ^ ((i : ℕ) + ((0 : Fin (m + 1)) : ℕ)) = (-1 : R) ^ (i : ℕ) := by simp
  rw [hsign, mul_one]; congr 1; rw [← Matrix.det_transpose]; congr 1; ext r c
  simp only [Matrix.transpose_apply, Matrix.of_apply, M, Matrix.submatrix_apply]
  have hr : (⟨if (r : ℕ) < ((0 : Fin (m + 1)) : ℕ) then (r : ℕ) else (r : ℕ) + 1,
      lt_of_ite_lt r 0⟩ : Fin (m + 1)) = r.succ := Fin.ext (by simp)
  have hc : (⟨if (c : ℕ) < (i : ℕ) then (c : ℕ) else (c : ℕ) + 1,
      lt_of_ite_lt c i⟩ : Fin (m + 1)) = i.succAbove c := by
    apply Fin.ext; split_ifs with hci
    · exact (succAbove_val_of_lt i c hci).symm
    · exact (succAbove_val_of_le i c (Nat.le_of_not_lt hci)).symm
  rw [hr, hc, Matrix.updateCol_ne (Fin.succAbove_ne i c)]

private lemma det_split_lowerZero_add {k l : ℕ} (M : Matrix (Fin (k + l)) (Fin (k + l)) R)
    (hzero : ∀ i j : Fin (k + l), k ≤ (i : ℕ) → (j : ℕ) < k → M i j = 0) :
    M.det = (Matrix.of fun r c : Fin k ↦ M (Fin.castAdd l r) (Fin.castAdd l c)).det *
      (Matrix.of fun r c : Fin l ↦ M (Fin.natAdd k r) (Fin.natAdd k c)).det := by
  let p : Fin (k + l) → Prop := fun j ↦ (j : ℕ) < k
  rw [Matrix.twoBlockTriangular_det M p fun i hi j hj ↦ hzero i j (Nat.le_of_not_lt hi) hj]
  let e₁ : Fin k ≃ {j : Fin (k + l) // p j} :=
    ⟨fun r ↦ ⟨Fin.castAdd l r, r.isLt⟩, fun j ↦ ⟨j.1, j.2⟩, fun _ ↦ rfl,
      fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  let e₂ : Fin l ≃ {j : Fin (k + l) // ¬p j} :=
    ⟨fun r ↦ ⟨Fin.natAdd k r, by simp [p]⟩,
      fun j ↦ ⟨j.1 - k, by have := j.2; simp only [p, not_lt] at this; omega⟩,
      fun _ ↦ Fin.ext (by simp), fun j ↦ by
        apply Subtype.ext; apply Fin.ext
        have := j.2; simp only [p, not_lt] at this; simp [Nat.add_sub_cancel' this]⟩
  rw [← Matrix.det_submatrix_equiv_self e₁ (M.toSquareBlockProp p),
    ← Matrix.det_submatrix_equiv_self e₂ (M.toSquareBlockProp fun i ↦ ¬p i)]; rfl

private lemma det_split_upperZero_add {k l : ℕ} (M : Matrix (Fin (k + l)) (Fin (k + l)) R)
    (hzero : ∀ i j : Fin (k + l), (i : ℕ) < k → k ≤ (j : ℕ) → M i j = 0) :
    M.det = (Matrix.of fun r c : Fin k ↦ M (Fin.castAdd l r) (Fin.castAdd l c)).det *
      (Matrix.of fun r c : Fin l ↦ M (Fin.natAdd k r) (Fin.natAdd k c)).det := by
  rw [← Matrix.det_transpose, det_split_lowerZero_add Mᵀ fun i j hi hj ↦ hzero j i hj hi]
  congr 1 <;> (rw [← Matrix.det_transpose]; rfl)

private lemma det_mul_apply_eq_cramer_of_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    {v b : Fin n → R} (hv : A *ᵥ v = b) (i : Fin n) : A.det * v i = A.cramer b i := by
  have h : A.det • v = A.cramer b := by
    calc A.det • v = (A.det • (1 : Matrix (Fin n) (Fin n) R)) *ᵥ v := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (A.adjugate * A) *ᵥ v := by rw [Matrix.adjugate_mul]
      _ = A.adjugate *ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = A.adjugate *ᵥ b := by rw [hv]
      _ = A.cramer b := (Matrix.cramer_eq_adjugate_mulVec A b).symm
  simpa [Pi.smul_apply, smul_eq_mul] using congrFun h i

end Helpers

section Determinants

variable {R : Type*} [CommRing R]

/-- Determinant of the `h × h` banded matrix `prodingerMat z h`. -/
def prodingerDet (z : R) (h : ℕ) : R := (prodingerMat z h).det

/-- Determinant of the `h × h` modified banded matrix `prodingerStarMat z h`. -/
def prodingerStarDet (z : R) (h : ℕ) : R := (prodingerStarMat z h).det

theorem prodingerDet_def (z : R) (h : ℕ) : prodingerDet z h = (prodingerMat z h).det := rfl

theorem prodingerStarDet_def (z : R) (h : ℕ) :
    prodingerStarDet z h = (prodingerStarMat z h).det := rfl

@[simp] theorem map_prodingerDet {S : Type*} [CommRing S] (f : R →+* S) (z : R) (h : ℕ) :
    f (prodingerDet z h) = prodingerDet (f z) h := by
  rw [prodingerDet_def, prodingerDet_def, RingHom.map_det, RingHom.mapMatrix_apply,
    map_prodingerMat]

@[simp] theorem map_prodingerStarDet {S : Type*} [CommRing S] (f : R →+* S) (z : R) (h : ℕ) :
    f (prodingerStarDet z h) = prodingerStarDet (f z) h := by
  rw [prodingerStarDet_def, prodingerStarDet_def, RingHom.map_det, RingHom.mapMatrix_apply,
    map_prodingerStarMat]

@[simp] theorem prodingerTransDet_eq (z : R) (n : ℕ) :
    (prodingerTransMat z n).det = prodingerDet z n := by
  rw [prodingerTransMat_def, Matrix.det_transpose, prodingerDet_def]

@[simp] theorem prodingerDet_zero (z : R) : prodingerDet z 0 = 1 := by
  rw [prodingerDet_def, Matrix.det_isEmpty]

@[simp] theorem prodingerDet_one (z : R) : prodingerDet z 1 = 1 := by
  rw [prodingerDet_def, Matrix.det_unique]; simp

/-- Closed form for the `2 × 2` determinant `D_2 = 1 - 2 z^3` (`main.tex:276`). -/
theorem prodingerDet_two (z : R) : prodingerDet z 2 = 1 - 2 * z ^ 3 := by
  rw [prodingerDet_def, Matrix.det_fin_two, prodingerMat_diag, prodingerMat_diag,
    prodingerMat_super_one z 2 rfl, prodingerMat_sub_one z 2 rfl]; ring

@[simp] theorem prodingerStarDet_zero (z : R) : prodingerStarDet z 0 = 1 := by
  rw [prodingerStarDet_def, Matrix.det_isEmpty]

@[simp] theorem prodingerStarDet_one (z : R) : prodingerStarDet z 1 = 1 := by
  rw [prodingerStarDet_def, Matrix.det_unique]; simp [prodingerStarMat_apply]

@[simp] theorem prodingerDet_at_zero (h : ℕ) : prodingerDet (0 : R) h = 1 := by
  rw [prodingerDet_def, prodingerMat_at_zero, Matrix.det_one]

@[simp] theorem prodingerStarDet_at_zero (h : ℕ) : prodingerStarDet (0 : R) h = 1 := by
  rw [prodingerStarDet_def, prodingerStarMat_at_zero, Matrix.det_one]

private lemma det_prodingerMat_sub_succ_col1 (z : R) (m : ℕ) :
    ((prodingerMat z (m + 2)).submatrix Fin.succ
      (Fin.succ (0 : Fin (m + 1))).succAbove).det = -z ^ 2 * prodingerDet z m := by
  let j₁ : Fin (m + 2) := Fin.succ (0 : Fin (m + 1))
  let B := (prodingerMat z (m + 2)).submatrix Fin.succ j₁.succAbove
  have h0col := succAbove_val_of_lt j₁ 0 (by simp [j₁])
  rw [det_eq_apply_zero_mul_of_col_zero B fun i ↦ by
    simp only [B, Matrix.submatrix_apply]
    exact prodingerMat_eq_zero_of_lt z (m + 2) (by rw [h0col]; simp)]
  have hB00 : B 0 0 = -z ^ 2 := by
    simp only [B, Matrix.submatrix_apply]
    exact prodingerMat_sub_one z (m + 2) (by rw [h0col]; simp)
  have hBsub : B.submatrix Fin.succ Fin.succ = prodingerMat z m := by
    ext r c; simp only [B, Matrix.submatrix_apply]
    exact prodingerMat_eq_of_val 2 (by simp) (succAbove_val_of_le j₁ c.succ (by simp [j₁]))
  rw [hB00, hBsub, ← prodingerDet_def]

/-- Expansion of `prodingerStarDet` along the first row: `D*_{h+2} = D_{h+1} - z^3 D_h`. -/
theorem prodingerStarDet_add_two (z : R) (h : ℕ) :
    prodingerStarDet z (h + 2) = prodingerDet z (h + 1) - z ^ 3 * prodingerDet z h := by
  rw [prodingerStarDet_def, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h00 : prodingerStarMat z (h + 2) 0 0 = 1 := by simp [prodingerStarMat_apply]
  have h01 : prodingerStarMat z (h + 2) 0 (Fin.succ 0) = -z := by simp [prodingerStarMat_apply]
  have htail : (∑ j : Fin h, (-1 : R) ^ ((j.succ.succ : ℕ)) *
      prodingerStarMat z (h + 2) 0 j.succ.succ *
      ((prodingerStarMat z (h + 2)).submatrix Fin.succ j.succ.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [show prodingerStarMat z (h + 2) 0 j.succ.succ = 0 by
        rw [prodingerStarMat_apply]; split_ifs <;> simp at *, mul_zero, zero_mul]
  have hsubmat : (prodingerStarMat z (h + 2)).submatrix Fin.succ
      (Fin.succ (0 : Fin (h + 1))).succAbove =
      (prodingerMat z (h + 2)).submatrix Fin.succ (Fin.succ (0 : Fin (h + 1))).succAbove := by
    ext r c; simp [prodingerStarMat_apply]
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, h00, one_mul, Fin.succAbove_zero,
    prodingerStarMat_submatrix_succ, ← prodingerDet_def, hsubmat, det_prodingerMat_sub_succ_col1,
    Fin.val_succ, Fin.val_zero, pow_one, h01]; ring

/-- Third-order recurrence for `prodingerDet`:
`D_{k+3} - D_{k+2} + 2 z^3 D_{k+1} - z^6 D_k = 0`. -/
theorem prodingerDet_add_three (z : R) (k : ℕ) :
    prodingerDet z (k + 3) - prodingerDet z (k + 2) + 2 * z ^ 3 * prodingerDet z (k + 1) -
      z ^ 6 * prodingerDet z k = 0 := by
  have hexp : prodingerDet z (k + 3) =
      prodingerDet z (k + 2) - 2 * z ^ 3 * prodingerDet z (k + 1) + z ^ 6 * prodingerDet z k := by
    rw [prodingerDet_def, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    have h00 : prodingerMat z (k + 3) 0 0 = 1 := prodingerMat_diag z (k + 3) 0
    have h01 : prodingerMat z (k + 3) 0 (Fin.succ 0) = -2 * z :=
      prodingerMat_super_one z (k + 3) rfl
    have h02 : prodingerMat z (k + 3) 0 (Fin.succ (Fin.succ 0)) = z ^ 2 :=
      prodingerMat_super_two z (k + 3) rfl
    have htail : (∑ j : Fin k, (-1 : R) ^ ((j.succ.succ.succ : ℕ)) *
        prodingerMat z (k + 3) 0 j.succ.succ.succ *
        ((prodingerMat z (k + 3)).submatrix Fin.succ j.succ.succ.succ.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [prodingerMat_eq_zero_of_gt z (k + 3) (by simp), mul_zero, zero_mul]
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, h00, one_mul, Fin.succAbove_zero,
      prodingerMat_submatrix_succ, ← prodingerDet_def, det_prodingerMat_sub_succ_col1]
    have hsub2 : ((prodingerMat z (k + 3)).submatrix Fin.succ
        (Fin.succ (Fin.succ (0 : Fin (k + 1)))).succAbove).det = z ^ 4 * prodingerDet z k := by
      let j₂ : Fin (k + 3) := Fin.succ (Fin.succ (0 : Fin (k + 1)))
      have hj₂ : (j₂ : ℕ) = 2 := by simp [j₂]
      let B₂ := (prodingerMat z (k + 3)).submatrix Fin.succ j₂.succAbove
      have h0col := succAbove_val_of_lt j₂ 0 (by rw [hj₂, Fin.val_zero]; omega)
      have h1col := succAbove_val_of_lt j₂ (Fin.succ 0) (by rw [hj₂]; simp)
      rw [det_eq_apply_zero_mul_of_col_zero B₂ fun i ↦ by
        simp only [B₂, Matrix.submatrix_apply]
        exact prodingerMat_eq_zero_of_lt z (k + 3) (by rw [h0col]; simp)]
      have hB200 : B₂ 0 0 = -z ^ 2 := by
        simp only [B₂, Matrix.submatrix_apply]
        exact prodingerMat_sub_one z (k + 3) (by rw [h0col]; simp)
      let B₂' := B₂.submatrix Fin.succ Fin.succ
      have hB2' : B₂'.det = -z ^ 2 * prodingerDet z k := by
        rw [det_eq_apply_zero_mul_of_col_zero B₂' fun i ↦ by
          simp only [B₂', B₂, Matrix.submatrix_apply]
          exact prodingerMat_eq_zero_of_lt z (k + 3) (by rw [h1col]; simp)]
        have hB2'00 : B₂' 0 0 = -z ^ 2 := by
          simp only [B₂', B₂, Matrix.submatrix_apply]
          exact prodingerMat_sub_one z (k + 3) (by rw [h1col]; simp)
        have hB2'sub : B₂'.submatrix Fin.succ Fin.succ = prodingerMat z k := by
          ext r c; simp only [B₂', B₂, Matrix.submatrix_apply]
          exact prodingerMat_eq_of_val 3 (by simp)
            (succAbove_val_of_le j₂ c.succ.succ (by rw [hj₂]; simp))
        rw [hB2'00, hB2'sub, ← prodingerDet_def]
      rw [hB200, show B₂.submatrix Fin.succ Fin.succ = B₂' from rfl, hB2']; ring
    have hsign2 : (-1 : R) ^ ((Fin.succ (Fin.succ (0 : Fin (k + 1))) : ℕ)) = 1 := by
      rw [Fin.val_succ, Fin.val_succ, Fin.val_zero]; norm_num
    rw [Fin.val_succ, Fin.val_zero, pow_one, h01, hsign2, one_mul, h02, hsub2]; ring
  rw [hexp]; ring

/-- Closed form for the `3 × 3` determinant `D_3 = 1 - 4 z^3 + z^6`. -/
theorem prodingerDet_three (z : R) : prodingerDet z 3 = 1 - 4 * z ^ 3 + z ^ 6 := by
  have hrec := prodingerDet_add_three z 0
  rw [prodingerDet_two, prodingerDet_one, prodingerDet_zero] at hrec; linear_combination hrec

end Determinants

section CramerStar

variable {R : Type*} [CommRing R]

/-- Cramer's rule determinant formula for `prodingerStarMat z h` with right-hand side
`Pi.single 0 1`. -/
theorem cramer_prodingerStarMat_single_zero (z : R) (h : ℕ) [NeZero h] (i : Fin h) :
    ((prodingerStarMat z h).cramer (Pi.single 0 1)) i =
      z ^ (2 * (i : ℕ)) * prodingerDet z (h - 1 - i) := by
  cases h with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Matrix.cramer_apply, det_updateCol_single_zero]
    let e : Fin ((i : ℕ) + (m - i)) ≃ Fin m := finCongr (by omega)
    let S : Matrix (Fin ((i : ℕ) + (m - i))) (Fin ((i : ℕ) + (m - i))) R :=
      ((prodingerStarMat z (m + 1)).submatrix Fin.succ i.succAbove).submatrix e e
    have hzero : ∀ r c : Fin ((i : ℕ) + (m - i)),
        (i : ℕ) ≤ (r : ℕ) → (c : ℕ) < (i : ℕ) → S r c = 0 := fun r c hr hc ↦ by
      simp only [S, Matrix.submatrix_apply, prodingerStarMat_apply, Fin.val_succ, add_eq_zero,
        one_ne_zero, and_false, ↓reduceIte]
      have hcol := succAbove_val_of_lt i (e c) hc
      exact prodingerMat_eq_zero_of_lt z (m + 1) (by rw [hcol, Fin.val_succ]; simp [e]; omega)
    have hS : S.det = (-1 : R) ^ (i : ℕ) * z ^ (2 * (i : ℕ)) * prodingerDet z (m - i) := by
      rw [det_split_lowerZero_add S hzero]
      let U : Matrix (Fin (i : ℕ)) (Fin (i : ℕ)) R :=
        Matrix.of fun r c ↦ S (Fin.castAdd (m - i) r) (Fin.castAdd (m - i) c)
      have hUtri : U.IsUpperTriangular := fun r c hcr ↦ by
        simp only [U, Matrix.of_apply, S, Matrix.submatrix_apply, prodingerStarMat_apply,
          Fin.val_succ, add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
        have hcol := succAbove_val_of_lt i (e (Fin.castAdd (m - i) c)) (by simp [e])
        rw [prodingerMat_eq_zero_of_lt z (m + 1)]; rw [hcol, Fin.val_succ]
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        exact Nat.succ_lt_succ (Fin.lt_def.mp hcr)
      have hU : U.det = (-1 : R) ^ (i : ℕ) * z ^ (2 * (i : ℕ)) := by
        rw [Matrix.det_of_isUpperTriangular hUtri]
        have hdiag : ∀ r : Fin (i : ℕ), U r r = -z ^ 2 := fun r ↦ by
          simp only [U, Matrix.of_apply, S, Matrix.submatrix_apply, prodingerStarMat_apply,
            Fin.val_succ, add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
          have hcol := succAbove_val_of_lt i (e (Fin.castAdd (m - i) r)) (by simp [e])
          exact prodingerMat_sub_one z (m + 1) (by rw [hcol]; simp [e])
        simp_rw [hdiag, Finset.prod_const, Finset.card_fin]
        rw [show (-z ^ 2 : R) = (-1 : R) * z ^ 2 by ring, mul_pow, ← pow_mul]
      have hL : (Matrix.of fun r c : Fin (m - i) ↦
          S (Fin.natAdd (i : ℕ) r) (Fin.natAdd (i : ℕ) c)) = prodingerMat z (m - i) := by
        ext r c; simp only [Matrix.of_apply, S, Matrix.submatrix_apply, prodingerStarMat_apply,
          Fin.val_succ, add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
        have hcol := succAbove_val_of_le i (e (Fin.natAdd (i : ℕ) c)) (by simp [e])
        exact prodingerMat_eq_of_val ((i : ℕ) + 1)
          (by simp [e]; omega) (by rw [hcol]; simp [e]; omega)
      rw [show (Matrix.of fun r c : Fin (i : ℕ) ↦
        S (Fin.castAdd (m - i) r) (Fin.castAdd (m - i) c)) = U from rfl, hU, hL, ← prodingerDet_def]
    rw [← Matrix.det_submatrix_equiv_self e
      ((prodingerStarMat z (m + 1)).submatrix Fin.succ i.succAbove)]
    change (-1 : R) ^ (i : ℕ) * S.det = _; rw [hS]
    have hsign : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← mul_assoc, ← mul_assoc, hsign, one_mul]; rfl

/-- `mulVec` form of Cramer's rule for `prodingerStarMat z h`. -/
theorem prodingerStarDet_mul_eq_of_mulVec (z : R) (h : ℕ) [NeZero h] {v : Fin h → R}
    (hv : prodingerStarMat z h *ᵥ v = Pi.single 0 1) (i : Fin h) :
    prodingerStarDet z h * v i = z ^ (2 * (i : ℕ)) * prodingerDet z (h - 1 - i) := by
  rw [prodingerStarDet_def, det_mul_apply_eq_cramer_of_mulVec _ hv i,
    cramer_prodingerStarMat_single_zero]

end CramerStar

section TauSeq

variable {R : Type*} [CommRing R]

/-- The auxiliary third-order sequence `τ_i(z)` satisfying `τ_0 = 0`, `τ_1 = 1`, `τ_2 = 2`, and
`τ_{k+3} = 2 τ_{k+2} - τ_{k+1} + z^3 τ_k`. -/
def tauSeq (z : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | k + 3 => 2 * tauSeq z (k + 2) - tauSeq z (k + 1) + z ^ 3 * tauSeq z k

theorem tauSeq_def (z : R) (n : ℕ) :
    tauSeq z n =
      match n with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | k + 3 => 2 * tauSeq z (k + 2) - tauSeq z (k + 1) + z ^ 3 * tauSeq z k := by
  rcases n with _ | _ | _ | k <;> rfl

@[simp] theorem tauSeq_zero (z : R) : tauSeq z 0 = 0 := rfl
@[simp] theorem tauSeq_one (z : R) : tauSeq z 1 = 1 := rfl
@[simp] theorem tauSeq_two (z : R) : tauSeq z 2 = 2 := rfl
theorem tauSeq_add_three (z : R) (k : ℕ) :
    tauSeq z (k + 3) = 2 * tauSeq z (k + 2) - tauSeq z (k + 1) + z ^ 3 * tauSeq z k := rfl

@[simp]
theorem map_tauSeq {S : Type*} [CommRing S] (f : R →+* S) (z : R) (n : ℕ) :
    f (tauSeq z n) = tauSeq (f z) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · simp
    · simp
    · rw [show (0 : ℕ) + 1 + 1 = 2 from rfl, tauSeq_two, tauSeq_two, map_ofNat]
    · rw [tauSeq_add_three, tauSeq_add_three, map_add, map_sub, map_mul, map_mul, map_pow,
        map_ofNat, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]

/-- Rational generating function identity for `tauSeq z`:
`(∑ τ_i w^i) * (1 - 2 w + w^2 - z^3 w^3) = w`. -/
theorem tauSeq_gf (z : R) :
    PowerSeries.mk (tauSeq z) *
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.C (z ^ 3) * PowerSeries.X ^ 3) =
      PowerSeries.X := by
  let P : R⟦X⟧ := PowerSeries.mk (tauSeq z)
  have hmul : P * (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 -
      PowerSeries.C (z ^ 3) * PowerSeries.X ^ 3) =
      P - (P * PowerSeries.X + P * PowerSeries.X) + P * PowerSeries.X ^ 2 -
        PowerSeries.C (z ^ 3) * (P * PowerSeries.X ^ 3) := by ring
  rw [hmul]; ext n; simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | _ | k
  · simp [P]
  · simp [P, PowerSeries.coeff_mul_X_pow']
  · simp only [P, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_X_pow', show (2 : ℕ) ≤ 2 from le_rfl, ↓reduceIte,
      tsub_self, show ¬(3 : ℕ) ≤ 2 by decide, PowerSeries.coeff_X, show (2 : ℕ) ≠ 1 by decide]
    rw [show (0 : ℕ) + 1 + 1 = 2 from rfl, tauSeq_two, tauSeq_one, tauSeq_zero]; ring
  · have h3 : 3 ≤ k + 3 := by omega
    have h2 : 2 ≤ k + 3 := by omega
    simp only [P, PowerSeries.coeff_mk, tauSeq_add_three, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_X_pow', h2, h3, ↓reduceIte, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 3 = k by omega, PowerSeries.coeff_X, show k + 3 ≠ 1 by omega]; ring

private lemma sum_choose_range_eq (z : R) (i N : ℕ) (hN : (i + 2) / 3 ≤ N) :
    (∑ l ∈ Finset.range ((i + 2) / 3), ((i - l).choose (2 * l + 1) : R) * z ^ (3 * l)) =
      ∑ l ∈ Finset.range N, ((i - l).choose (2 * l + 1) : R) * z ^ (3 * l) := by
  refine Finset.sum_subset (Finset.range_mono hN) fun l hl hnot ↦ ?_
  simp only [Finset.mem_range, not_lt] at hl hnot
  rw [Nat.choose_eq_zero_of_lt (by omega : i - l < 2 * l + 1), Nat.cast_zero, zero_mul]

private lemma sum_choose_range_split (z : R) (a k : ℕ) (ha : (a + 2) / 3 ≤ k + 3) :
    (∑ l ∈ Finset.range ((a + 2) / 3), ((a - l).choose (2 * l + 1) : R) * z ^ (3 * l)) =
      (a : R) + ∑ m ∈ Finset.range (k + 2),
        ((a - (m + 1)).choose (2 * (m + 1) + 1) : R) * z ^ (3 * (m + 1)) := by
  rw [sum_choose_range_eq z a (k + 3) ha, Finset.sum_range_succ', add_comm]; simp

private lemma choose_second_diff_eq (k m : ℕ) :
    ((k + 3 - (m + 1)).choose (2 * (m + 1) + 1) : R) -
      2 * ((k + 2 - (m + 1)).choose (2 * (m + 1) + 1) : R) +
      ((k + 1 - (m + 1)).choose (2 * (m + 1) + 1) : R) = ((k - m).choose (2 * m + 1) : R) := by
  by_cases hmk : m ≤ k
  · let n := k - m
    rw [show k + 3 - (m + 1) = n + 2 by omega, show k + 2 - (m + 1) = n + 1 by omega,
      show k + 1 - (m + 1) = n by omega, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
      Nat.choose_succ_succ (n + 1) ((2 * m + 1) + 1), Nat.choose_succ_succ n (2 * m + 1),
      Nat.choose_succ_succ n ((2 * m + 1) + 1)]; push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Closed binomial sum formula for `tauSeq z i`. -/
theorem tauSeq_eq_sum_choose (z : R) (i : ℕ) :
    tauSeq z i =
      ∑ l ∈ Finset.range ((i + 2) / 3), ((i - l).choose (2 * l + 1) : R) * z ^ (3 * l) := by
  let S : ℕ → R := fun n ↦
    ∑ l ∈ Finset.range ((n + 2) / 3), ((n - l).choose (2 * l + 1) : R) * z ^ (3 * l)
  have hSrec : ∀ k : ℕ, S (k + 3) = 2 * S (k + 2) - S (k + 1) + z ^ 3 * S k := by
    intro k
    have hdiff : S (k + 3) - 2 * S (k + 2) + S (k + 1) = z ^ 3 * S k := by
      dsimp only [S]
      rw [sum_choose_range_split z (k + 3) k (by omega),
        sum_choose_range_split z (k + 2) k (by omega),
        sum_choose_range_split z (k + 1) k (by omega), sum_choose_range_eq z k (k + 2) (by omega)]
      have hl0 : ((k + 3 : ℕ) : R) - 2 * ((k + 2 : ℕ) : R) + ((k + 1 : ℕ) : R) = 0 := by
        push_cast; ring
      have hbody : (∑ m ∈ Finset.range (k + 2),
          (((k + 3 - (m + 1)).choose (2 * (m + 1) + 1) : R) * z ^ (3 * (m + 1)) -
            2 * (((k + 2 - (m + 1)).choose (2 * (m + 1) + 1) : R) * z ^ (3 * (m + 1))) +
            ((k + 1 - (m + 1)).choose (2 * (m + 1) + 1) : R) * z ^ (3 * (m + 1)))) =
          z ^ 3 * ∑ l ∈ Finset.range (k + 2), ((k - l).choose (2 * l + 1) : R) * z ^ (3 * l) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hpow : z ^ (3 * (m + 1)) = z ^ 3 * z ^ (3 * m) := by
          rw [mul_add, mul_one, pow_add, mul_comm (z ^ (3 * m))]
        rw [← mul_assoc 2, ← sub_mul, ← add_mul, choose_second_diff_eq, hpow]; ring
      rw [← hbody]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination hl0
    linear_combination hdiff
  change tauSeq z i = S i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | _ | k
    · simp [S]
    · simp [S]
    · simp [S]
    · rw [tauSeq_add_three, hSrec, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]

end TauSeq

section CramerTrans

variable {R : Type*} [CommRing R]

private def uMat (z : R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun (r c : Fin k) ↦ prodingerTransMat z (k + 1) r.succ c.castSucc

private lemma uMat_apply (z : R) (k : ℕ) (r c : Fin k) :
    uMat z k r c = prodingerTransMat z (k + 1) r.succ c.castSucc := rfl

private lemma uMat_submatrix_succ (z : R) (k : ℕ) :
    (uMat z (k + 1)).submatrix Fin.succ Fin.succ = uMat z k := by
  ext r c; simp only [Matrix.submatrix_apply, uMat_apply, prodingerTransMat_apply]
  exact prodingerMat_eq_of_val 1 (by simp) (by simp)

private lemma uMat_det_eq (z : R) (k : ℕ) :
    (uMat z k).det = (-1 : R) ^ k * z ^ k * tauSeq z (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · rw [Matrix.det_isEmpty, pow_zero, pow_zero, one_mul, one_mul, zero_add, tauSeq_one]
    · change (uMat z 1).det = (-1 : R) ^ 1 * z ^ 1 * tauSeq z 2
      simp only [uMat_apply, Matrix.det_unique, Fin.default_eq_zero, prodingerTransMat_apply,
        Fin.succ_zero_eq_one, Fin.castSucc_zero, pow_one, tauSeq_two]
      rw [prodingerMat_super_one z 2 rfl]; ring
    · change (uMat z 2).det = (-1 : R) ^ 2 * z ^ 2 * tauSeq z 3
      rw [Matrix.det_fin_two]
      have h00 : uMat z 2 0 0 = -2 * z := by
        rw [uMat_apply, prodingerTransMat_apply]; exact prodingerMat_super_one z 3 rfl
      have h11 : uMat z 2 1 1 = -2 * z := by
        rw [uMat_apply, prodingerTransMat_apply]; exact prodingerMat_super_one z 3 rfl
      have h01 : uMat z 2 0 1 = 1 := by
        rw [uMat_apply, prodingerTransMat_apply]; exact prodingerMat_diag z 3 1
      have h10 : uMat z 2 1 0 = z ^ 2 := by
        rw [uMat_apply, prodingerTransMat_apply]; exact prodingerMat_super_two z 3 rfl
      rw [h00, h11, h01, h10, tauSeq_add_three, tauSeq_two, tauSeq_one, tauSeq_zero]; ring
    · have hexp : (uMat z (k + 3)).det = -2 * z * (uMat z (k + 2)).det -
          z ^ 2 * (uMat z (k + 1)).det - z ^ 6 * (uMat z k).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h00 : uMat z (k + 3) 0 0 = -2 * z := by
          rw [uMat_apply, prodingerTransMat_apply]; exact prodingerMat_super_one z (k + 4) rfl
        have h10 : uMat z (k + 3) (Fin.succ 0) 0 = z ^ 2 := by
          rw [uMat_apply, prodingerTransMat_apply]; exact prodingerMat_super_two z (k + 4) rfl
        have htail : (∑ i : Fin (k + 1), (-1 : R) ^ ((i.succ.succ : ℕ)) *
            uMat z (k + 3) i.succ.succ 0 *
            ((uMat z (k + 3)).submatrix i.succ.succ.succAbove Fin.succ).det) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [uMat_apply, prodingerTransMat_apply,
              prodingerMat_eq_zero_of_gt z (k + 4) (by simp), mul_zero, zero_mul]
        rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, h00, Fin.succAbove_zero,
          uMat_submatrix_succ]
        let i₁ : Fin (k + 3) := Fin.succ (0 : Fin (k + 2))
        let B₁ := (uMat z (k + 3)).submatrix i₁.succAbove Fin.succ
        have hsub1 : B₁.det = (uMat z (k + 1)).det + z ^ 4 * (uMat z k).det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have h0r := succAbove_val_of_lt i₁ 0 (by simp [i₁])
          have hB100 : B₁ 0 0 = 1 := by
            simp only [B₁, Matrix.submatrix_apply, uMat_apply, prodingerTransMat_apply]
            exact (prodingerMat_eq_of_val (d := 0) (i₂ := ⟨1, by omega⟩) (j₂ := ⟨1, by omega⟩)
              (by simp) (by simp [h0r])).trans (prodingerMat_diag z (k + 4) 1)
          have hB101 : B₁ 0 (Fin.succ 0) = -z ^ 2 := by
            simp only [B₁, Matrix.submatrix_apply, uMat_apply, prodingerTransMat_apply]
            exact prodingerMat_sub_one z (k + 4) (by simp [h0r])
          have hB1tail : (∑ j : Fin k, (-1 : R) ^ ((j.succ.succ : ℕ)) * B₁ 0 j.succ.succ *
              (B₁.submatrix Fin.succ j.succ.succ.succAbove).det) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hz : B₁ 0 j.succ.succ = 0 := by
                simp only [B₁, Matrix.submatrix_apply, uMat_apply, prodingerTransMat_apply]
                exact prodingerMat_eq_zero_of_lt z (k + 4) (by simp [h0r])
              rw [hz, mul_zero, zero_mul]
          have hB1sub0 : B₁.submatrix Fin.succ (0 : Fin (k + 2)).succAbove = uMat z (k + 1) := by
            ext r c; simp only [B₁, Matrix.submatrix_apply, Fin.succAbove_zero, uMat_apply,
              prodingerTransMat_apply]
            exact prodingerMat_eq_of_val 2 (by simp)
              (by simp [succAbove_val_of_le i₁ r.succ (by simp [i₁])])
          have hB1sub1 : (B₁.submatrix Fin.succ (Fin.succ (0 : Fin (k + 1))).succAbove).det =
              z ^ 2 * (uMat z k).det := by
            let j₁ : Fin (k + 2) := Fin.succ (0 : Fin (k + 1))
            let B₂ := B₁.submatrix Fin.succ j₁.succAbove
            have h1r : (i₁.succAbove 1 : ℕ) = 2 := by
              rw [← Fin.succ_zero_eq_one, succAbove_val_of_le i₁ (Fin.succ 0) (by simp [i₁])]; simp
            have h0c := succAbove_val_of_lt j₁ 0 (by simp [j₁])
            rw [det_eq_apply_zero_mul_of_col_zero B₂ fun i ↦ by
              simp only [B₂, B₁, Matrix.submatrix_apply, uMat_apply, prodingerTransMat_apply]
              have hr := succAbove_val_of_le i₁ i.succ.succ (by simp [i₁])
              exact prodingerMat_eq_zero_of_gt z (k + 4) (by simp [hr, h0c])]
            have hB200 : B₂ 0 0 = z ^ 2 := by
              simp only [B₂, B₁, Matrix.submatrix_apply, uMat_apply, prodingerTransMat_apply]
              exact prodingerMat_super_two z (k + 4)
                (by simp [Fin.val_castSucc, Fin.val_succ, h0c, h1r])
            have hB2sub : B₂.submatrix Fin.succ Fin.succ = uMat z k := by
              ext r c
              simp only [B₂, B₁, Matrix.submatrix_apply, uMat_apply, prodingerTransMat_apply]
              have hr := succAbove_val_of_le i₁ r.succ.succ (by simp [i₁])
              have hc := succAbove_val_of_le j₁ c.succ (by simp [j₁])
              exact prodingerMat_eq_of_val 3 (by simp [hc]) (by simp [hr])
            rw [hB200, hB2sub]
          rw [hB1tail, add_zero, Fin.val_zero, pow_zero, one_mul, hB100, one_mul, hB1sub0,
            Fin.val_succ, Fin.val_zero, pow_one, hB101, hB1sub1]; ring
        rw [Fin.val_succ, Fin.val_zero, pow_one, h10, show ((uMat z (k + 3)).submatrix
          (Fin.succ (0 : Fin (k + 2))).succAbove Fin.succ).det = B₁.det from rfl, hsub1]; ring
      rw [hexp, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega),
        show (k + 3 + 1 : ℕ) = (k + 1) + 3 by omega, tauSeq_add_three z (k + 1),
        show (k + 2 + 1 : ℕ) = k + 3 by omega, show (k + 1 + 1 : ℕ) = k + 2 by omega]
      simp only [pow_add, pow_one]; ring

private lemma det_S_updateRow_v1 {z : R} {m k : ℕ} (i : Fin (m + 1)) (hik : (i : ℕ) = k)
    (hkm : k < m) :
    let S := (prodingerTransMat z (m + 1)).submatrix Fin.succ i.succAbove
    let rowK : Fin m := ⟨k, hkm⟩
    let v₁ : Fin m → R := fun c ↦ if (c : ℕ) < k then 0 else S rowK c
    (S.updateRow rowK v₁).det =
      (-1 : R) ^ k * z ^ k * tauSeq z (k + 1) * prodingerDet z (m - k) := by
  intro S rowK v₁; let e : Fin (k + (m - k)) ≃ Fin m := finCongr (by omega)
  let S₁ := (S.updateRow rowK v₁).submatrix e e
  have hzero₁ : ∀ r c : Fin (k + (m - k)), k ≤ (r : ℕ) → (c : ℕ) < k → S₁ r c = 0 := by
    intro r c hr hc; have hec : (e c : ℕ) = c := rfl
    by_cases hrk : e r = rowK
    · simp [S₁, Matrix.submatrix_apply, hrk, Matrix.updateRow_self, v₁, hec, hc]
    · simp only [S₁, Matrix.submatrix_apply, Matrix.updateRow_ne hrk, prodingerTransMat_apply, S]
      have hcol := succAbove_val_of_lt i (e c) (hik ▸ hc)
      have hrne : (r : ℕ) ≠ k := fun h ↦ hrk (Fin.ext (by simp [e, rowK, h]))
      exact prodingerMat_eq_zero_of_gt z (m + 1) (by rw [hcol]; simp [e]; omega)
  rw [← Matrix.det_submatrix_equiv_self e (S.updateRow rowK v₁)]
  change S₁.det = _; rw [det_split_lowerZero_add S₁ hzero₁]
  have hU₁ : (Matrix.of fun r c : Fin k ↦ S₁ (Fin.castAdd (m - k) r) (Fin.castAdd (m - k) c)) =
      uMat z k := by
    ext r c
    have hne : e (Fin.castAdd (m - k) r) ≠ rowK := by simp [Fin.ext_iff, e, rowK, r.isLt.ne]
    simp only [S₁, Matrix.of_apply, Matrix.submatrix_apply, Matrix.updateRow_ne hne, S,
      uMat_apply, prodingerTransMat_apply]
    have hcol := succAbove_val_of_lt i (e (Fin.castAdd (m - k) c)) (by simp [e, hik])
    exact prodingerMat_eq_of_val 0 (by rw [hcol]; simp [e]) (by simp [e])
  have hL₁ : (Matrix.of fun r c : Fin (m - k) ↦
      S₁ (Fin.natAdd k r) (Fin.natAdd k c)) = prodingerTransMat z (m - k) := by
    ext r c; simp only [Matrix.of_apply, S₁, Matrix.submatrix_apply]
    have hcol := succAbove_val_of_le i (e (Fin.natAdd k c)) (by simp [e, hik])
    by_cases hr0 : (r : ℕ) = 0
    · rw [show e (Fin.natAdd k r) = rowK from Fin.ext (by simp [e, rowK, hr0]),
        Matrix.updateRow_self]
      simp only [v₁, ite_eq_right (by simp [e] : ¬(e (Fin.natAdd k c) : ℕ) < k), S,
        Matrix.submatrix_apply, prodingerTransMat_apply]
      exact prodingerMat_eq_of_val (k + 1) (by rw [hcol]; simp [e]; omega) (by simp [rowK, hr0])
    · have hrne : e (Fin.natAdd k r) ≠ rowK := by simp [Fin.ext_iff, e, rowK, hr0]
      rw [Matrix.updateRow_ne hrne]; simp only [S, Matrix.submatrix_apply, prodingerTransMat_apply]
      exact prodingerMat_eq_of_val (k + 1) (by rw [hcol]; simp [e]; omega) (by simp [e]; omega)
  rw [hU₁, hL₁, uMat_det_eq, prodingerTransDet_eq]

private lemma det_S_updateRow_v2 {z : R} {m k : ℕ} (i : Fin (m + 1)) (hik : (i : ℕ) = k)
    (hkpos : 0 < k) (hkm : k < m) :
    let S := (prodingerTransMat z (m + 1)).submatrix Fin.succ i.succAbove
    let rowK : Fin m := ⟨k, hkm⟩
    let v₂ : Fin m → R := fun c ↦ if (c : ℕ) = k - 1 then z ^ 2 else 0
    (S.updateRow rowK v₂).det =
      -((-1 : R) ^ k * z ^ (k + 3) * tauSeq z k * prodingerDet z (m - k - 1)) := by
  intro S rowK v₂
  let S₂ := S.updateRow rowK v₂; let colKm1 : Fin m := ⟨k - 1, by omega⟩
  let R' : Matrix (Fin (m - 1)) (Fin (m - 1)) R := Matrix.of fun x y ↦
    S₂ ⟨if (x : ℕ) < k then (x : ℕ) else (x : ℕ) + 1, lt_of_ite_lt x rowK⟩
      ⟨if (y : ℕ) < k - 1 then (y : ℕ) else (y : ℕ) + 1, lt_of_ite_lt y colKm1⟩
  have hexp2 : S₂.det = -z ^ 2 * R'.det := by
    rw [det_eq_of_row_single S₂ rowK colKm1 (z ^ 2)
      (by simp [S₂, Matrix.updateRow_self, v₂, colKm1]) (fun c hc ↦ by
        simp only [S₂, Matrix.updateRow_self, v₂]; exact ite_eq_right fun h ↦ hc (Fin.ext h))]
    have hsign : (-1 : R) ^ ((rowK : ℕ) + (colKm1 : ℕ)) = -1 := by
      rw [show (rowK : ℕ) + (colKm1 : ℕ) = 2 * (k - 1) + 1 by simp [rowK, colKm1]; omega,
        pow_add, pow_mul]; norm_num
    rw [hsign]; ring
  rw [hexp2]
  let l : ℕ := m - k - 1; let eR : Fin ((k - 1) + (l + 1)) ≃ Fin (m - 1) := finCongr (by omega)
  let R'' := R'.submatrix eR eR; rw [← Matrix.det_submatrix_equiv_self eR R']
  have hne_rowK : ∀ (x : ℕ) (hx : x < m), x ≠ k → (⟨x, hx⟩ : Fin m) ≠ rowK :=
    fun _ _ hne h ↦ hne (congrArg Fin.val h)
  have hRzero : ∀ r c : Fin ((k - 1) + (l + 1)),
      (r : ℕ) < k - 1 → k - 1 ≤ (c : ℕ) → R'' r c = 0 := fun r c hr hc ↦ by
    simp only [R'', Matrix.submatrix_apply, R', Matrix.of_apply, eR, finCongr_apply, Fin.val_cast,
      ite_eq_left (by omega : (r : ℕ) < k), ite_eq_right (by omega : ¬(c : ℕ) < k - 1)]
    simp only [S₂, Matrix.updateRow_ne (hne_rowK r (by omega) (by omega)), S,
      Matrix.submatrix_apply, prodingerTransMat_apply]
    have hcol := succAbove_val_of_le i ⟨(c : ℕ) + 1, by omega⟩ (by simp [hik]; omega)
    exact prodingerMat_eq_zero_of_lt z (m + 1) (by rw [hcol]; simp; omega)
  rw [det_split_upperZero_add R'' hRzero]
  have hU' : (Matrix.of fun r c : Fin (k - 1) ↦
      R'' (Fin.castAdd (l + 1) r) (Fin.castAdd (l + 1) c)) = uMat z (k - 1) := by
    ext r c; simp only [Matrix.of_apply, R'', Matrix.submatrix_apply, R', eR, finCongr_apply,
      Fin.val_cast, Fin.val_castAdd, ite_eq_left (by omega : (r : ℕ) < k), ite_eq_left c.isLt]
    simp only [S₂, Matrix.updateRow_ne (hne_rowK r (by omega) (by omega)), S,
      Matrix.submatrix_apply, uMat_apply, prodingerTransMat_apply]
    have hcol := succAbove_val_of_lt i ⟨c, by omega⟩ (by simp [hik]; omega)
    exact prodingerMat_eq_of_val 0 (by rw [hcol]; simp) (by simp)
  let L' : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
    Matrix.of fun r c ↦ R'' (Fin.natAdd (k - 1) r) (Fin.natAdd (k - 1) c)
  have hLrow : ∀ c : Fin l, L' 0 c.succ = 0 := fun c ↦ by
    simp only [L', Matrix.of_apply, R'', Matrix.submatrix_apply, R', eR, finCongr_apply,
      Fin.val_cast, Fin.val_natAdd, Fin.val_zero, add_zero, Fin.val_succ,
      ite_eq_left (by omega : k - 1 < k), ite_eq_right (by omega : ¬k - 1 + ((c : ℕ) + 1) < k - 1)]
    simp only [S₂, Matrix.updateRow_ne (hne_rowK (k - 1) (by omega) (by omega)), S,
      Matrix.submatrix_apply, prodingerTransMat_apply]
    have hcol := succAbove_val_of_le i ⟨k - 1 + ((c : ℕ) + 1) + 1, by omega⟩ (by simp [hik]; omega)
    exact prodingerMat_eq_zero_of_lt z (m + 1) (by rw [hcol]; simp)
  have hL' : L'.det = -z ^ 2 * prodingerDet z l := by
    rw [det_eq_apply_zero_mul_of_row_zero L' hLrow]
    have hL00 : L' 0 0 = -z ^ 2 := by
      simp only [L', Matrix.of_apply, R'', Matrix.submatrix_apply, R', eR, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd, Fin.val_zero, add_zero,
        ite_eq_left (by omega : k - 1 < k), ite_eq_right (by omega : ¬k - 1 < k - 1)]
      simp only [S₂, Matrix.updateRow_ne (hne_rowK (k - 1) (by omega) (by omega)), S,
        Matrix.submatrix_apply, prodingerTransMat_apply]
      have hcol := succAbove_val_of_le i ⟨k - 1 + 1, by omega⟩ (by simp [hik]; omega)
      exact prodingerMat_sub_one z (m + 1) (by rw [hcol]; simp)
    have hLsub : L'.submatrix Fin.succ Fin.succ = prodingerTransMat z l := by
      ext r c; simp only [L', Matrix.submatrix_apply, Matrix.of_apply, R'', R', eR, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd, Fin.val_succ,
        ite_eq_right (by omega : ¬k - 1 + ((r : ℕ) + 1) < k),
        ite_eq_right (by omega : ¬k - 1 + ((c : ℕ) + 1) < k - 1)]
      simp only [S₂, Matrix.updateRow_ne
        (hne_rowK (k - 1 + ((r : ℕ) + 1) + 1) (by omega) (by omega)), S,
        Matrix.submatrix_apply, prodingerTransMat_apply]
      have hcol := succAbove_val_of_le i
        ⟨k - 1 + ((c : ℕ) + 1) + 1, by omega⟩ (by simp [hik]; omega)
      exact prodingerMat_eq_of_val (k + 2) (by rw [hcol]; simp; omega) (by simp; omega)
    rw [hL00, hLsub, prodingerTransDet_eq]
  rw [hU', uMat_det_eq, show (k - 1) + 1 = k by omega]
  change -z ^ 2 * (((-1 : R) ^ (k - 1) * z ^ (k - 1) * tauSeq z k) * L'.det) = _; rw [hL']
  have hpow1 : (-1 : R) ^ k = -((-1 : R) ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hpowz : z ^ (k + 3) = z ^ 2 * z ^ (k - 1) * z ^ 2 := by
    rw [← pow_add, ← pow_add, show 2 + (k - 1) + 2 = k + 3 by omega]
  rw [hpow1, hpowz]; ring

/-- Cramer's rule determinant formula for `prodingerTransMat z n` with right-hand side
`Pi.single 0 1`. -/
theorem cramer_prodingerTransMat_single_zero (z : R) (n : ℕ) [NeZero n] (i : Fin n) :
    ((prodingerTransMat z n).cramer (Pi.single 0 1)) i =
      z ^ (i : ℕ) * tauSeq z (i + 1) * prodingerDet z (n - 1 - i) -
        if (i : ℕ) + 1 < n then
          z ^ ((i : ℕ) + 3) * tauSeq z i * prodingerDet z (n - 2 - i)
        else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Matrix.cramer_apply, det_updateCol_single_zero]
    let S := (prodingerTransMat z (m + 1)).submatrix Fin.succ i.succAbove
    change (-1 : R) ^ (i : ℕ) * S.det = _
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi : i = 0 := Fin.ext hi0; subst hi
      have hS : S = prodingerTransMat z m := by
        ext r c; simp [S, Fin.succAbove_zero, prodingerTransMat_apply, prodingerMat_apply]
      rw [hS, prodingerTransDet_eq]; simp
    · by_cases him : (i : ℕ) = m
      · rw [ite_eq_right (by omega : ¬((i : ℕ) + 1 < m + 1)), sub_zero]
        have hS : S = uMat z m := by
          ext r c
          simp only [S, Matrix.submatrix_apply, uMat_apply, (Fin.ext him : i = Fin.last m),
            Fin.succAbove_last]
        rw [hS, uMat_det_eq, him]
        have hsign : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [← mul_assoc, ← mul_assoc, hsign, one_mul,
          show m + 1 - 1 - m = 0 by omega, prodingerDet_zero, mul_one]
      · rw [ite_eq_left (by omega : (i : ℕ) + 1 < m + 1)]
        let k : ℕ := (i : ℕ); have hkm : k < m := by omega
        let rowK : Fin m := ⟨k, hkm⟩
        let v₁ : Fin m → R := fun c ↦ if (c : ℕ) < k then 0 else S rowK c
        let v₂ : Fin m → R := fun c ↦ if (c : ℕ) = k - 1 then z ^ 2 else 0
        have hrow : S rowK = v₁ + v₂ := by
          ext c; simp only [Pi.add_apply, v₁, v₂]
          by_cases hck : (c : ℕ) < k
          · rw [ite_eq_left hck, zero_add]
            have hcol := succAbove_val_of_lt i c hck
            by_cases hc1 : (c : ℕ) = k - 1
            · rw [ite_eq_left hc1]
              simp only [S, Matrix.submatrix_apply, prodingerTransMat_apply, rowK]
              exact prodingerMat_super_two z (m + 1) (by rw [hcol, hc1]; simp; omega)
            · rw [ite_eq_right hc1]
              simp only [S, Matrix.submatrix_apply, prodingerTransMat_apply, rowK]
              exact prodingerMat_eq_zero_of_gt z (m + 1) (by rw [hcol]; simp [k]; omega)
          · rw [ite_eq_right hck, ite_eq_right (by omega : (c : ℕ) ≠ k - 1), add_zero]
        have hSsplit : S.det = (S.updateRow rowK v₁).det + (S.updateRow rowK v₂).det := by
          rw [← Matrix.det_updateRow_add, ← hrow, Matrix.updateRow_eq_self]
        rw [hSsplit, det_S_updateRow_v1 i rfl hkm, det_S_updateRow_v2 i rfl hipos hkm]
        have hsign : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        change (-1 : R) ^ k * _ = _
        rw [show m + 1 - 1 - k = m - k by omega, show m + 1 - 2 - k = m - k - 1 by omega]
        linear_combination (z ^ k * tauSeq z (k + 1) * prodingerDet z (m - k) -
          z ^ (k + 3) * tauSeq z k * prodingerDet z (m - k - 1)) * hsign

/-- `mulVec` form of Cramer's rule for `prodingerTransMat z n`. -/
theorem prodingerDet_mul_eq_of_prodingerTransMat_mulVec (z : R) (n : ℕ) [NeZero n]
    {v : Fin n → R} (hv : prodingerTransMat z n *ᵥ v = Pi.single 0 1) (i : Fin n) :
    prodingerDet z n * v i =
      z ^ (i : ℕ) * tauSeq z (i + 1) * prodingerDet z (n - 1 - i) -
        if (i : ℕ) + 1 < n then
          z ^ ((i : ℕ) + 3) * tauSeq z i * prodingerDet z (n - 2 - i)
        else 0 := by
  rw [← prodingerTransDet_eq z n, det_mul_apply_eq_cramer_of_mulVec _ hv i,
    cramer_prodingerTransMat_single_zero]

end CramerTrans

section PowerSeriesUnits

variable {R : Type*} [CommRing R]

/-- Constant coefficient of `prodingerDet X h` in `R⟦X⟧`. -/
theorem constantCoeff_prodingerDet_X (h : ℕ) :
    PowerSeries.constantCoeff (prodingerDet (PowerSeries.X : R⟦X⟧) h) = 1 := by
  rw [map_prodingerDet, PowerSeries.constantCoeff_X, prodingerDet_at_zero]

/-- Constant coefficient of `prodingerStarDet X h` in `R⟦X⟧`. -/
theorem constantCoeff_prodingerStarDet_X (h : ℕ) :
    PowerSeries.constantCoeff (prodingerStarDet (PowerSeries.X : R⟦X⟧) h) = 1 := by
  rw [map_prodingerStarDet, PowerSeries.constantCoeff_X, prodingerStarDet_at_zero]

/-- Invertibility of `prodingerDet X h` in `R⟦X⟧`. -/
@[simp] theorem isUnit_prodingerDet_X (h : ℕ) :
    IsUnit (prodingerDet (PowerSeries.X : R⟦X⟧) h) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_prodingerDet_X]; exact isUnit_one

/-- Invertibility of `prodingerStarDet X h` in `R⟦X⟧`. -/
@[simp] theorem isUnit_prodingerStarDet_X (h : ℕ) :
    IsUnit (prodingerStarDet (PowerSeries.X : R⟦X⟧) h) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_prodingerStarDet_X]; exact isUnit_one

end PowerSeriesUnits
end Papers.arxiv_2012_01178
