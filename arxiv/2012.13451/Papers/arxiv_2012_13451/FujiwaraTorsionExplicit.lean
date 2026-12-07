module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Sajad Salami and Arman Shamsi Zargar, "The θ-congruent
numbers elliptic curves via a Fermat-type theorem", arXiv:2012.13451v1 (2020),
https://arxiv.org/abs/2012.13451v1. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13451.FermatTransform

import Mathlib.Tactic.IntervalCases

/-!
# Explicit Torsion Subgroups and Table 1 for $E_N^\theta(\mathbb{Q})$

This module formalizes the eight explicit Fujiwara parameter families for torsion subgroups of
$\theta$-congruent number elliptic curves $E_N^\theta(\mathbb{Q})$, their rational
$\theta$-triples and generalized Fermat iterates in Table 1, and the right-to-left (`⇐`)
direction of Fujiwara's classification theorem:

1. **Fujiwara parameter families**:
   - Order-8 families (`T_N^θ(ℚ) ≃ ℤ/2ℤ × ℤ/8ℤ`): `IsFujiwaraCase1i` ($N = 1$),
     `IsFujiwaraCase1ii` ($N = 2$).
   - Order-6 families (`T_N^θ(ℚ) ≃ ℤ/2ℤ × ℤ/6ℤ`): `IsFujiwaraCase2i` ($N = 1$),
     `IsFujiwaraCase2ii` ($N = 2$), `IsFujiwaraCase2iii` ($N = 3$), `IsFujiwaraCase2iv` ($N = 6$).
   - Order-4 families (`T_N^θ(ℚ) ≃ ℤ/2ℤ × ℤ/4ℤ`): `IsFujiwaraCase3i` ($N = 1$),
     `IsFujiwaraCase3ii` ($N = 2$).
2. **Explicit rational $\theta$-triples, Table 1 `fermatStep` iterates, and torsion points**:
   `fujiwaraCase1i_triple_and_torsion`, `fujiwaraCase1ii_triple_and_torsion`,
   `fujiwaraCase2i_iii_triple_and_torsion`, `fujiwaraCase2ii_iv_triple_and_torsion`,
   `fujiwaraCase3i_triple_and_torsion`, `fujiwaraCase3ii_triple_and_torsion`.
3. **Right-to-left torsion isomorphisms (`⇐`)**:
   `isFujiwaraCase1_torsion_addEquiv`, `isFujiwaraCase2_torsion_addEquiv`,
   `isFujiwaraCase3_exists_half_ptPos`, and `isFujiwaraCase3_torsion_addEquiv`.

## Main declarations

* `Papers.arxiv_2012_13451.IsFujiwaraCase1i`, `Papers.arxiv_2012_13451.IsFujiwaraCase1ii`,
  `Papers.arxiv_2012_13451.IsFujiwaraCase2i`, `Papers.arxiv_2012_13451.IsFujiwaraCase2ii`,
  `Papers.arxiv_2012_13451.IsFujiwaraCase2iii`, `Papers.arxiv_2012_13451.IsFujiwaraCase2iv`,
  `Papers.arxiv_2012_13451.IsFujiwaraCase3i`, `Papers.arxiv_2012_13451.IsFujiwaraCase3ii`
* `Papers.arxiv_2012_13451.fujiwaraCase1i_triple_and_torsion`,
  `Papers.arxiv_2012_13451.fujiwaraCase1ii_triple_and_torsion`,
  `Papers.arxiv_2012_13451.fujiwaraCase2i_iii_triple_and_torsion`,
  `Papers.arxiv_2012_13451.fujiwaraCase2ii_iv_triple_and_torsion`,
  `Papers.arxiv_2012_13451.fujiwaraCase3i_triple_and_torsion`,
  `Papers.arxiv_2012_13451.fujiwaraCase3ii_triple_and_torsion`
* `Papers.arxiv_2012_13451.isFujiwaraCase1_torsion_addEquiv`,
  `Papers.arxiv_2012_13451.isFujiwaraCase2_torsion_addEquiv`,
  `Papers.arxiv_2012_13451.isFujiwaraCase3_exists_half_ptPos`,
  `Papers.arxiv_2012_13451.isFujiwaraCase3_torsion_addEquiv`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  `fuj2`, `fujproof`, `tab:1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### Fujiwara's eight explicit torsion parameter families -/

section CaseDefinitions

/-- Fujiwara Case (1)(i): `N = 1` with `r = 8 u ^ 4 v ^ 4`, `r - s = (u ^ 2 - v ^ 2) ^ 4`,
`0 < v < u < (1 + √2) v`, `gcd(u, v) = 1`, and opposite parity. -/
@[expose] def IsFujiwaraCase1i (θ : RationalCosineAngle) (N : ℕ) : Prop :=
  N = 1 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ ¬ (u % 2 = v % 2) ∧
    v < u ∧ (u : ℝ) < (1 + Real.sqrt 2) * (v : ℝ) ∧
    θ.r = 8 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4 ∧ θ.r - θ.s = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4

theorem isFujiwaraCase1i_def (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase1i θ N = (N = 1 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
      ¬ (u % 2 = v % 2) ∧ v < u ∧ (u : ℝ) < (1 + Real.sqrt 2) * (v : ℝ) ∧
      θ.r = 8 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4 ∧ θ.r - θ.s = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4) := rfl

@[simp] theorem isFujiwaraCase1i_iff (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase1i θ N ↔ N = 1 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
      ¬ (u % 2 = v % 2) ∧ v < u ∧ (u : ℝ) < (1 + Real.sqrt 2) * (v : ℝ) ∧
      θ.r = 8 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4 ∧ θ.r - θ.s = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4 := Iff.rfl

/-- Fujiwara Case (1)(ii): `N = 2` with `r = (u ^ 2 - v ^ 2) ^ 4`, `r - s = 32 u ^ 4 v ^ 4`,
`0 < v`, `(1 + √2) v < u`, `gcd(u, v) = 1`, and opposite parity. -/
@[expose] def IsFujiwaraCase1ii (θ : RationalCosineAngle) (N : ℕ) : Prop :=
  N = 2 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ ¬ (u % 2 = v % 2) ∧
    (1 + Real.sqrt 2) * (v : ℝ) < (u : ℝ) ∧
    θ.r = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4 ∧ θ.r - θ.s = 32 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4

theorem isFujiwaraCase1ii_def (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase1ii θ N = (N = 2 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
      ¬ (u % 2 = v % 2) ∧ (1 + Real.sqrt 2) * (v : ℝ) < (u : ℝ) ∧
      θ.r = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4 ∧ θ.r - θ.s = 32 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4) := rfl

@[simp] theorem isFujiwaraCase1ii_iff (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase1ii θ N ↔ N = 2 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
      ¬ (u % 2 = v % 2) ∧ (1 + Real.sqrt 2) * (v : ℝ) < (u : ℝ) ∧
      θ.r = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4 ∧ θ.r - θ.s = 32 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4 := Iff.rfl

/-- Fujiwara Case (2)(i): `N = 1` with `2 r = (u - v) ^ 3 (u + v)`, `r + s = u ^ 3 (u - 2 v)`,
`0 < v`, `2 v < u`, and `gcd(u, v) = 1`. -/
@[expose] def IsFujiwaraCase2i (θ : RationalCosineAngle) (N : ℕ) : Prop :=
  N = 1 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
    2 * θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ θ.r + θ.s = (u : ℤ) ^ 3 * (u - 2 * v)

theorem isFujiwaraCase2i_def (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase2i θ N = (N = 1 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
      2 * θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ θ.r + θ.s = (u : ℤ) ^ 3 * (u - 2 * v)) := rfl

@[simp] theorem isFujiwaraCase2i_iff (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase2i θ N ↔ N = 1 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
      2 * θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ θ.r + θ.s = (u : ℤ) ^ 3 * (u - 2 * v) := Iff.rfl

/-- Fujiwara Case (2)(ii): `N = 2` with `r = (u - v) ^ 3 (u + v)`, `r + s = 2 u ^ 3 (u - 2 v)`,
`0 < v`, `2 v < u`, and `gcd(u, v) = 1`. -/
@[expose] def IsFujiwaraCase2ii (θ : RationalCosineAngle) (N : ℕ) : Prop :=
  N = 2 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
    θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ θ.r + θ.s = 2 * (u : ℤ) ^ 3 * (u - 2 * v)

theorem isFujiwaraCase2ii_def (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase2ii θ N = (N = 2 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
      θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ θ.r + θ.s = 2 * (u : ℤ) ^ 3 * (u - 2 * v)) := rfl

@[simp] theorem isFujiwaraCase2ii_iff (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase2ii θ N ↔ N = 2 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
      θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ θ.r + θ.s = 2 * (u : ℤ) ^ 3 * (u - 2 * v) := Iff.rfl

/-- Fujiwara Case (2)(iii): `N = 3` with `6 r = (u - v) ^ 3 (u + v)`,
`3 (r + s) = u ^ 3 (u - 2 v)`, `0 < v`, `2 v < u`, and `gcd(u, v) = 1`. -/
@[expose] def IsFujiwaraCase2iii (θ : RationalCosineAngle) (N : ℕ) : Prop :=
  N = 3 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
    6 * θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ 3 * (θ.r + θ.s) = (u : ℤ) ^ 3 * (u - 2 * v)

theorem isFujiwaraCase2iii_def (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase2iii θ N = (N = 3 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
      6 * θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ 3 * (θ.r + θ.s) = (u : ℤ) ^ 3 * (u - 2 * v)) := rfl

@[simp] theorem isFujiwaraCase2iii_iff (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase2iii θ N ↔ N = 3 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
      6 * θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ 3 * (θ.r + θ.s) = (u : ℤ) ^ 3 * (u - 2 * v) := Iff.rfl

/-- Fujiwara Case (2)(iv): `N = 6` with `3 r = (u - v) ^ 3 (u + v)`,
`3 (r + s) = 2 u ^ 3 (u - 2 v)`, `0 < v`, `2 v < u`, and `gcd(u, v) = 1`. -/
@[expose] def IsFujiwaraCase2iv (θ : RationalCosineAngle) (N : ℕ) : Prop :=
  N = 6 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
    3 * θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ 3 * (θ.r + θ.s) = 2 * (u : ℤ) ^ 3 * (u - 2 * v)

theorem isFujiwaraCase2iv_def (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase2iv θ N = (N = 6 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
      3 * θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧
      3 * (θ.r + θ.s) = 2 * (u : ℤ) ^ 3 * (u - 2 * v)) := rfl

@[simp] theorem isFujiwaraCase2iv_iff (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase2iv θ N ↔ N = 6 ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ 2 * v < u ∧
      3 * θ.r = ((u : ℤ) - v) ^ 3 * (u + v) ∧
      3 * (θ.r + θ.s) = 2 * (u : ℤ) ^ 3 * (u - 2 * v) := Iff.rfl

/-- Fujiwara Case (3)(i): `N = 1`, `2 r` and `r - s` are squares, and Case (1)(i) fails. -/
@[expose] def IsFujiwaraCase3i (θ : RationalCosineAngle) (N : ℕ) : Prop :=
  N = 1 ∧ IsSquare (2 * θ.r) ∧ IsSquare (θ.r - θ.s) ∧ ¬ IsFujiwaraCase1i θ N

theorem isFujiwaraCase3i_def (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase3i θ N =
      (N = 1 ∧ IsSquare (2 * θ.r) ∧ IsSquare (θ.r - θ.s) ∧ ¬ IsFujiwaraCase1i θ N) := rfl

@[simp] theorem isFujiwaraCase3i_iff (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase3i θ N ↔
      N = 1 ∧ IsSquare (2 * θ.r) ∧ IsSquare (θ.r - θ.s) ∧ ¬ IsFujiwaraCase1i θ N := Iff.rfl

/-- Fujiwara Case (3)(ii): `N = 2`, `r` and `2 (r - s)` are squares, and Case (1)(ii) fails. -/
@[expose] def IsFujiwaraCase3ii (θ : RationalCosineAngle) (N : ℕ) : Prop :=
  N = 2 ∧ IsSquare θ.r ∧ IsSquare (2 * (θ.r - θ.s)) ∧ ¬ IsFujiwaraCase1ii θ N

theorem isFujiwaraCase3ii_def (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase3ii θ N =
      (N = 2 ∧ IsSquare θ.r ∧ IsSquare (2 * (θ.r - θ.s)) ∧ ¬ IsFujiwaraCase1ii θ N) := rfl

@[simp] theorem isFujiwaraCase3ii_iff (θ : RationalCosineAngle) (N : ℕ) :
    IsFujiwaraCase3ii θ N ↔
      N = 2 ∧ IsSquare θ.r ∧ IsSquare (2 * (θ.r - θ.s)) ∧ ¬ IsFujiwaraCase1ii θ N := Iff.rfl

end CaseDefinitions

/-! ### Private torsion-order and group-identification helpers -/

section Helpers

private lemma four_nsmul_psi_eq_ptPos {θ : RationalCosineAngle} {N : ℕ}
    (T : ThetaTriple θ N) (hN : 0 < N) (hd : T.b ^ 2 - T.a ^ 2 ≠ 0)
    (hd₁ : (fermatStep T hN hd).b ^ 2 - (fermatStep T hN hd).a ^ 2 = 0) :
    (4 : ℕ) • (psi θ N T hN).1 = ptPos θ N hN := by
  have hstep := (psi_fermatStep T hN hd).1
  have ht₁ := ((two_nsmul_psi_xCoord_and_squares (fermatStep T hN hd) hN).1 hd₁).1
  calc (4 : ℕ) • (psi θ N T hN).1
      = (2 : ℕ) • ((2 : ℕ) • (psi θ N T hN).1) := by rw [← mul_nsmul]
    _ = (2 : ℕ) • (-(psi θ N (fermatStep T hN hd) hN).1) := by rw [hstep]
    _ = -((2 : ℕ) • (psi θ N (fermatStep T hN hd) hN).1) := smul_neg (2 : ℕ) _
    _ = -ptPos θ N hN := by rw [ht₁]
    _ = ptPos θ N hN := neg_eq_iff_add_eq_zero.mpr (ptPos_add_self θ N hN)

private lemma three_nsmul_eq_ptPos_of_coords {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    {P : (thetaCurve θ N).toAffine.Point} {x₁ y₁ x₂ y₂ lam : ℚ}
    (h₁ : (thetaCurve θ N).toAffine.Nonsingular x₁ y₁)
    (h₂ : (thetaCurve θ N).toAffine.Nonsingular x₂ y₂)
    (hP₁ : P = .some x₁ y₁ h₁) (hP₂ : (2 : ℕ) • P = .some x₂ y₂ h₂)
    (hx : x₂ ≠ x₁) (hlam : (y₁ - y₂) / (x₁ - x₂) = lam)
    (hx₃ : lam ^ 2 - 2 * θ.s * N - x₂ - x₁ = ((θ.r : ℚ) - θ.s) * N)
    (hy₃ : -(lam * (lam ^ 2 - 2 * θ.s * N - x₂ - x₁) + (y₂ - lam * x₂)) = 0) :
    (3 : ℕ) • P = ptPos θ N hN := by
  obtain ⟨h₃, hadd⟩ := thetaCurve_add_of_X_ne h₂ h₁ hx
  have hns_pos : (thetaCurve θ N).toAffine.Nonsingular (((θ.r : ℚ) - θ.s) * N) 0 := by
    rw [← hx₃, ← hy₃]; rwa [hlam] at h₃
  calc (3 : ℕ) • P
      = (2 : ℕ) • P + P := by rw [succ_nsmul]
    _ = .some x₂ y₂ h₂ + .some x₁ y₁ h₁ := by rw [hP₂, hP₁]
    _ = .some _ _ h₃ := hadd
    _ = .some (((θ.r : ℚ) - θ.s) * N) 0 hns_pos := by
          rw [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨by rw [hlam]; exact hx₃, by rw [hlam]; exact hy₃⟩
    _ = ptPos θ N hN := (ptPos_eq θ N hN hns_pos).symm

private lemma exists_zmod_two_prod_of_pt_order {θ : RationalCosineAngle} {N m k : ℕ} (hN : 0 < N)
    (hk : 0 < k) (P : (thetaCurve θ N).toAffine.Point) (hm_ne : m • P ≠ 0) (hk_eq : k • P = 0) :
    ∃ n ∈ ({1, 2, 3, 4} : Finset ℕ),
      Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod (2 * n)) ∧
      ∃ q : ZMod 2 × ZMod (2 * n), m • q ≠ 0 ∧ k • q = 0 := by
  let Pt : AddCommGroup.torsion (thetaCurve θ N).toAffine.Point :=
    ⟨P, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, hk_eq⟩⟩
  obtain ⟨n, hn, ⟨e⟩⟩ := exists_torsion_addEquiv_zmod_two_prod θ N hN
  refine ⟨n, hn, ⟨e⟩, e Pt, ?_, ?_⟩
  · intro hq0
    exact hm_ne (congrArg Subtype.val
      (e.injective ((map_nsmul e m Pt).trans (hq0.trans (map_zero e).symm))))
  · rw [← map_nsmul, show k • Pt = 0 from Subtype.ext hk_eq, map_zero]

private lemma exists_nat_sq_of_isSquare_int {z : ℤ} (hz : 0 < z) (hsq : IsSquare z) :
    ∃ n : ℕ, 0 < n ∧ z = (n : ℤ) ^ 2 := by
  rcases hsq with ⟨k, rfl⟩
  refine ⟨k.natAbs, Int.natAbs_pos.mpr (by rintro rfl; simp at hz), ?_⟩
  rw [← sq, Int.natAbs_sq]

private lemma exists_even_nat_sq_of_two_mul_eq_sq {z : ℤ} (hz : 0 < z) (hsq : IsSquare (2 * z)) :
    ∃ n : ℕ, 0 < n ∧ z = 2 * (n : ℤ) ^ 2 := by
  obtain ⟨w, hw_pos, hw⟩ := exists_nat_sq_of_isSquare_int (by omega) hsq
  have hdvd_nat : 2 ∣ w := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (Int.ofNat_dvd.mp ⟨z, hw.symm⟩)
  rcases hdvd_nat with ⟨n, rfl⟩
  refine ⟨n, by omega, ?_⟩
  push_cast at hw; linarith

private lemma fujiwaraCase2_scaled_aux {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    {u v : ℕ} (hv : 0 < v) (h2vu : 2 * v < u) {k : ℚ} (hk : 0 < k)
    (hrNQ : 2 * (θ.r : ℚ) * N = k ^ 2 * ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v))
    (hsNQ : 2 * (θ.s : ℚ) * N =
      k ^ 2 * (2 * (u : ℚ) ^ 3 * ((u : ℚ) - 2 * v) - ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v))) :
    ∃ (T₀ : ThetaTriple θ N) (hd : T₀.b ^ 2 - T₀.a ^ 2 ≠ 0),
      (T₀.a, T₀.b, T₀.c) =
        (k * ((u : ℚ) ^ 2 - v ^ 2), k * ((u : ℚ) - v) ^ 2, 2 * k * (u : ℚ) * v) ∧
      (let T₁ := fermatStep T₀ hN hd
       (T₁.a, T₁.b, T₁.c) = (-T₀.b, -T₀.a, -T₀.c)) ∧
      (let x₁ := k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v
       ∃ h₁ : (thetaCurve θ N).toAffine.Nonsingular x₁ (k * ((u : ℚ) ^ 2 - v ^ 2) * x₁),
         (psi θ N T₀ hN).1 = .some x₁ (k * ((u : ℚ) ^ 2 - v ^ 2) * x₁) h₁) ∧
      (3 : ℕ) • (psi θ N T₀ hN).1 = ptPos θ N hN := by
  have huQ : (0 : ℚ) < u := Nat.cast_pos.mpr (by omega)
  have hvQ : (0 : ℚ) < v := Nat.cast_pos.mpr hv
  have huv : (0 : ℚ) < u - v := by
    have h2vuQ : 2 * (v : ℚ) < u := by exact_mod_cast h2vu
    linarith
  have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  let T₀ : ThetaTriple θ N :=
    ⟨k * ((u : ℚ) ^ 2 - v ^ 2), k * ((u : ℚ) - v) ^ 2, 2 * k * (u : ℚ) * v, by
      rw [isThetaTriple_iff]
      have hab : (k * ((u : ℚ) ^ 2 - v ^ 2)) * (k * ((u : ℚ) - v) ^ 2) = 2 * (θ.r : ℚ) * N := by
        rw [hrNQ]; ring
      refine ⟨?_, hab⟩
      have hmid : 2 * (θ.s : ℚ) / θ.r * (k * ((u : ℚ) ^ 2 - v ^ 2)) * (k * ((u : ℚ) - v) ^ 2) =
          2 * (2 * (θ.s : ℚ) * N) := by
        calc 2 * (θ.s : ℚ) / θ.r * (k * ((u : ℚ) ^ 2 - v ^ 2)) * (k * ((u : ℚ) - v) ^ 2)
            = 2 * (θ.s : ℚ) / θ.r *
                ((k * ((u : ℚ) ^ 2 - v ^ 2)) * (k * ((u : ℚ) - v) ^ 2)) := by ring
          _ = 2 * (θ.s : ℚ) / θ.r * (2 * (θ.r : ℚ) * N) := by rw [hab]
          _ = 2 * (2 * (θ.s : ℚ) * N) := by field_simp
      rw [hmid, hsNQ]; ring⟩
  have hd_eq : T₀.b ^ 2 - T₀.a ^ 2 = -4 * k ^ 2 * (u : ℚ) * v * ((u : ℚ) - v) ^ 2 := by
    dsimp [T₀]; ring
  have hd : T₀.b ^ 2 - T₀.a ^ 2 ≠ 0 := by rw [hd_eq]; positivity
  let T₁ := fermatStep T₀ hN hd
  have hT₁ : (T₁.a, T₁.b, T₁.c) = (-T₀.b, -T₀.a, -T₀.c) := by
    simp only [T₁, fermatStep_a, fermatStep_b, fermatStep_c, hd_eq, Prod.mk.injEq]
    have hrs_sq : 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) =
        16 * k ^ 4 * (u : ℚ) ^ 3 * v ^ 3 * ((u : ℚ) - 2 * v) * (2 * (u : ℚ) - v) := by
      have hmul : (2 * (θ.r : ℚ) * N + 2 * (θ.s : ℚ) * N) *
          (2 * (θ.r : ℚ) * N - 2 * (θ.s : ℚ) * N) =
          4 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) := by ring
      rw [hrNQ, hsNQ] at hmul; linarith
    refine ⟨?_, ?_, ?_⟩
    · dsimp [T₀]; field_simp; ring
    · rw [show 4 * (θ.r : ℚ) * T₀.c * N = 2 * T₀.c * (2 * (θ.r : ℚ) * N) by ring, hrNQ]
      dsimp [T₀]; field_simp; ring
    · rw [hrs_sq]; dsimp [T₀]
      have hden3 : 2 * (2 * k * (u : ℚ) * v) *
          (-4 * k ^ 2 * (u : ℚ) * v * ((u : ℚ) - v) ^ 2) ≠ 0 := by positivity
      rw [div_eq_iff hden3]; ring
  obtain ⟨h₁_raw, hsome₁, _, _⟩ := psi_alt_simplified T₀ hN
  have hx₁ : T₀.a * (T₀.a + T₀.c) / 2 - θ.s * N =
      k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v := by dsimp [T₀]; linarith [hsNQ]
  have hy₁ : T₀.a * (T₀.a * (T₀.a + T₀.c) / 2 - θ.s * N) =
      k * ((u : ℚ) ^ 2 - v ^ 2) * (k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v) := by rw [hx₁]
  have h₁ : (thetaCurve θ N).toAffine.Nonsingular
      (k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v)
      (k * ((u : ℚ) ^ 2 - v ^ 2) * (k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v)) :=
    hx₁ ▸ hy₁ ▸ h₁_raw
  have hP₁ : (psi θ N T₀ hN).1 = .some (k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v)
      (k * ((u : ℚ) ^ 2 - v ^ 2) * (k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v)) h₁ := by
    rw [hsome₁, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₁, hy₁⟩
  obtain ⟨⟨h₂_raw, h2P₁⟩, _⟩ := two_nsmul_psi_coords T₀ hN
  have hx₂ : T₀.c ^ 2 / 4 = k ^ 2 * (u : ℚ) ^ 2 * v ^ 2 := by dsimp [T₀]; ring
  have hy₂ : -T₀.c * (T₀.b ^ 2 - T₀.a ^ 2) / 8 =
      k ^ 3 * (u : ℚ) ^ 2 * v ^ 2 * ((u : ℚ) - v) ^ 2 := by rw [hd_eq]; dsimp [T₀]; ring
  have h₂ : (thetaCurve θ N).toAffine.Nonsingular (k ^ 2 * (u : ℚ) ^ 2 * v ^ 2)
      (k ^ 3 * (u : ℚ) ^ 2 * v ^ 2 * ((u : ℚ) - v) ^ 2) := by
    have htmp := h₂_raw; rwa [hx₂, hy₂] at htmp
  have hP₂ : (2 : ℕ) • (psi θ N T₀ hN).1 =
      .some (k ^ 2 * (u : ℚ) ^ 2 * v ^ 2) (k ^ 3 * (u : ℚ) ^ 2 * v ^ 2 * ((u : ℚ) - v) ^ 2) h₂ := by
    rw [h2P₁, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₂, hy₂⟩
  have hx_ne : k ^ 2 * (u : ℚ) ^ 2 * v ^ 2 ≠ k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v := by
    intro heq
    have hdiff : 2 * k ^ 2 * (u : ℚ) ^ 2 * v * ((u : ℚ) - v) = 0 := by linear_combination -heq
    have hpos : 0 < 2 * k ^ 2 * (u : ℚ) ^ 2 * v * ((u : ℚ) - v) := by positivity
    linarith
  have hlam : (k * ((u : ℚ) ^ 2 - v ^ 2) * (k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v) -
      k ^ 3 * (u : ℚ) ^ 2 * v ^ 2 * ((u : ℚ) - v) ^ 2) /
      (k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v - k ^ 2 * (u : ℚ) ^ 2 * v ^ 2) =
      k * (u : ℚ) ^ 2 := by
    rw [div_eq_iff (sub_ne_zero.mpr hx_ne.symm)]; ring
  have hrs_diff : ((θ.r : ℚ) - θ.s) * N = k ^ 2 * v ^ 3 * (2 * (u : ℚ) - v) := by
    linarith [hrNQ, hsNQ]
  have hx₃ : (k * (u : ℚ) ^ 2) ^ 2 - 2 * θ.s * N - k ^ 2 * (u : ℚ) ^ 2 * v ^ 2 -
      k ^ 2 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v = ((θ.r : ℚ) - θ.s) * N := by
    linarith [hrNQ, hsNQ]
  refine ⟨T₀, hd, rfl, hT₁, ⟨h₁, hP₁⟩,
    three_nsmul_eq_ptPos_of_coords hN h₁ h₂ hP₁ hP₂ hx_ne hlam hx₃ ?_⟩
  rw [hx₃, hrs_diff]; ring

end Helpers

/-! ### Explicit $\theta$-triples, Table 1 iterates, and torsion points -/

section ExplicitFamilies

/-- Fujiwara Case (1)(i): explicit rational $\theta$-triple `(4 u v^3, 4 u^3 v, 2(u^4 - v^4))`,
its Table 1 `fermatStep` iterate `(4 u^2 v^2, 4 u^2 v^2, 2(u^2 - v^2)^2)` with equal legs, and the
order-8 torsion point `P₁ = ψ(T₀)` satisfying `[4] P₁ = ptPos θ 1`. -/
theorem fujiwaraCase1i_triple_and_torsion {θ : RationalCosineAngle} {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hvu : v < u)
    (hr : θ.r = 8 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4)
    (hrs : θ.r - θ.s = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4) :
    ∃ (T₀ : ThetaTriple θ 1) (hd : T₀.b ^ 2 - T₀.a ^ 2 ≠ 0),
      (T₀.a, T₀.b, T₀.c) =
        (4 * (u : ℚ) * v ^ 3, 4 * (u : ℚ) ^ 3 * v, 2 * ((u : ℚ) ^ 4 - v ^ 4)) ∧
      (let T₁ := fermatStep T₀ (by decide) hd
       (T₁.a, T₁.b, T₁.c) =
         (4 * (u : ℚ) ^ 2 * v ^ 2, 4 * (u : ℚ) ^ 2 * v ^ 2, 2 * ((u : ℚ) ^ 2 - v ^ 2) ^ 2) ∧
       T₁.b ^ 2 - T₁.a ^ 2 = 0) ∧
      (let x₁ := ((u : ℚ) + v) * ((u : ℚ) ^ 2 + v ^ 2) *
          (-(v : ℚ) ^ 2 + 2 * u * v + u ^ 2) * ((u : ℚ) - v) ^ 3
       ∃ h₁ : (thetaCurve θ 1).toAffine.Nonsingular x₁ (4 * (u : ℚ) * v ^ 3 * x₁),
         (psi θ 1 T₀ (by decide)).1 = .some x₁ (4 * (u : ℚ) * v ^ 3 * x₁) h₁) ∧
      (4 : ℕ) • (psi θ 1 T₀ (by decide)).1 = ptPos θ 1 (by decide) := by
  have hrQ : (θ.r : ℚ) = 8 * (u : ℚ) ^ 4 * v ^ 4 := by exact_mod_cast hr
  have hsQ : (θ.s : ℚ) = 8 * (u : ℚ) ^ 4 * v ^ 4 - ((u : ℚ) ^ 2 - v ^ 2) ^ 4 := by
    have hsZ : θ.s = 8 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4 - ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4 := by omega
    exact_mod_cast hsZ
  have huQ : (0 : ℚ) < u := Nat.cast_pos.mpr hu
  have hvQ : (0 : ℚ) < v := Nat.cast_pos.mpr hv
  have hvuQ : (v : ℚ) < u := Nat.cast_lt.mpr hvu
  have h4ne : (u : ℚ) ^ 4 - v ^ 4 ≠ 0 := by
    have h2 : (v : ℚ) ^ 2 < (u : ℚ) ^ 2 := by nlinarith
    have h4 : (v : ℚ) ^ 4 < (u : ℚ) ^ 4 := by nlinarith
    linarith
  let T₀ : ThetaTriple θ 1 :=
    ⟨4 * (u : ℚ) * v ^ 3, 4 * (u : ℚ) ^ 3 * v, 2 * ((u : ℚ) ^ 4 - v ^ 4), by
      rw [isThetaTriple_iff, hrQ, hsQ]; push_cast
      have hr0 : (8 * (u : ℚ) ^ 4 * v ^ 4) ≠ 0 := by positivity
      exact ⟨by field_simp; ring, by ring⟩⟩
  have hd_eq : T₀.b ^ 2 - T₀.a ^ 2 = 16 * (u : ℚ) ^ 2 * v ^ 2 * ((u : ℚ) ^ 4 - v ^ 4) := by
    dsimp [T₀]; ring
  have hd : T₀.b ^ 2 - T₀.a ^ 2 ≠ 0 := by rw [hd_eq]; positivity
  let T₁ := fermatStep T₀ (by decide) hd
  have hT₁ : (T₁.a, T₁.b, T₁.c) =
      (4 * (u : ℚ) ^ 2 * v ^ 2, 4 * (u : ℚ) ^ 2 * v ^ 2, 2 * ((u : ℚ) ^ 2 - v ^ 2) ^ 2) := by
    simp only [T₁, fermatStep_a, fermatStep_b, fermatStep_c, hd_eq, hrQ, hsQ, Prod.mk.injEq]
    dsimp [T₀]
    refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  have hd₁ : T₁.b ^ 2 - T₁.a ^ 2 = 0 := by
    have ha1 : T₁.a = 4 * (u : ℚ) ^ 2 * v ^ 2 := congrArg Prod.fst hT₁
    have hb1 : T₁.b = 4 * (u : ℚ) ^ 2 * v ^ 2 := congrArg (fun p ↦ p.2.1) hT₁
    rw [ha1, hb1]; ring
  obtain ⟨h₀, hsome₀, _, _⟩ := psi_alt_simplified T₀ (by decide)
  have hx₁ : T₀.a * (T₀.a + T₀.c) / 2 - θ.s * (1 : ℕ) =
      ((u : ℚ) + v) * ((u : ℚ) ^ 2 + v ^ 2) *
        (-(v : ℚ) ^ 2 + 2 * u * v + u ^ 2) * ((u : ℚ) - v) ^ 3 := by
    dsimp [T₀]; rw [hsQ]; ring
  have hy₁ : T₀.a * (T₀.a * (T₀.a + T₀.c) / 2 - θ.s * (1 : ℕ)) =
      4 * (u : ℚ) * v ^ 3 * (((u : ℚ) + v) * ((u : ℚ) ^ 2 + v ^ 2) *
        (-(v : ℚ) ^ 2 + 2 * u * v + u ^ 2) * ((u : ℚ) - v) ^ 3) := by rw [hx₁]
  refine ⟨T₀, hd, rfl, ⟨hT₁, hd₁⟩, ⟨hx₁ ▸ hy₁ ▸ h₀, ?_⟩,
    four_nsmul_psi_eq_ptPos T₀ (by decide) hd hd₁⟩
  rw [hsome₀, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₁, hy₁⟩

/-- Fujiwara Case (1)(ii): explicit rational $\theta$-triple
`(2(u+v)(u-v)^3, 2(u+v)^3(u-v), 8uv(u^2+v^2))`, its Table 1 `fermatStep` iterate
`(2(u^2 - v^2)^2, 2(u^2 - v^2)^2, 16 u^2 v^2)` with equal legs, and the order-8 torsion point
`P₁ = ψ(T₀)` satisfying `[4] P₁ = ptPos θ 2`. -/
theorem fujiwaraCase1ii_triple_and_torsion {θ : RationalCosineAngle} {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hvu : v < u)
    (hr : θ.r = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4)
    (hrs : θ.r - θ.s = 32 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4) :
    ∃ (T₀ : ThetaTriple θ 2) (hd : T₀.b ^ 2 - T₀.a ^ 2 ≠ 0),
      (T₀.a, T₀.b, T₀.c) =
        (2 * ((u : ℚ) + v) * ((u : ℚ) - v) ^ 3,
         2 * ((u : ℚ) + v) ^ 3 * ((u : ℚ) - v),
         8 * (u : ℚ) * v * ((u : ℚ) ^ 2 + v ^ 2)) ∧
      (let T₁ := fermatStep T₀ (by decide) hd
       (T₁.a, T₁.b, T₁.c) =
         (2 * ((u : ℚ) ^ 2 - v ^ 2) ^ 2, 2 * ((u : ℚ) ^ 2 - v ^ 2) ^ 2, 16 * (u : ℚ) ^ 2 * v ^ 2) ∧
       T₁.b ^ 2 - T₁.a ^ 2 = 0) ∧
      (let x₁ := 16 * (u : ℚ) * v ^ 3 * ((u : ℚ) ^ 2 + v ^ 2) *
          ((u : ℚ) ^ 2 + 2 * u * v - v ^ 2)
       ∃ h₁ : (thetaCurve θ 2).toAffine.Nonsingular x₁
           (2 * ((u : ℚ) + v) * ((u : ℚ) - v) ^ 3 * x₁),
         (psi θ 2 T₀ (by decide)).1 =
           .some x₁ (2 * ((u : ℚ) + v) * ((u : ℚ) - v) ^ 3 * x₁) h₁) ∧
      (4 : ℕ) • (psi θ 2 T₀ (by decide)).1 = ptPos θ 2 (by decide) := by
  have hrQ : (θ.r : ℚ) = ((u : ℚ) ^ 2 - v ^ 2) ^ 4 := by exact_mod_cast hr
  have hsQ : (θ.s : ℚ) = ((u : ℚ) ^ 2 - v ^ 2) ^ 4 - 32 * (u : ℚ) ^ 4 * v ^ 4 := by
    have hsZ : θ.s = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4 - 32 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4 := by omega
    exact_mod_cast hsZ
  have huQ : (0 : ℚ) < u := Nat.cast_pos.mpr hu
  have hvQ : (0 : ℚ) < v := Nat.cast_pos.mpr hv
  have hvuQ : (v : ℚ) < u := Nat.cast_lt.mpr hvu
  have h2ne : (u : ℚ) ^ 2 - v ^ 2 ≠ 0 := by nlinarith
  let T₀ : ThetaTriple θ 2 :=
    ⟨2 * ((u : ℚ) + v) * ((u : ℚ) - v) ^ 3, 2 * ((u : ℚ) + v) ^ 3 * ((u : ℚ) - v),
     8 * (u : ℚ) * v * ((u : ℚ) ^ 2 + v ^ 2), by
      rw [isThetaTriple_iff, hrQ, hsQ]; push_cast
      have hr0 : (((u : ℚ) ^ 2 - v ^ 2) ^ 4) ≠ 0 := pow_ne_zero 4 h2ne
      exact ⟨by field_simp; ring, by ring⟩⟩
  have hd_eq : T₀.b ^ 2 - T₀.a ^ 2 =
      32 * (u : ℚ) * v * ((u : ℚ) ^ 2 + v ^ 2) * ((u : ℚ) ^ 2 - v ^ 2) ^ 2 := by
    dsimp [T₀]; ring
  have hd : T₀.b ^ 2 - T₀.a ^ 2 ≠ 0 := by rw [hd_eq]; positivity
  let T₁ := fermatStep T₀ (by decide) hd
  have hT₁ : (T₁.a, T₁.b, T₁.c) =
      (2 * ((u : ℚ) ^ 2 - v ^ 2) ^ 2, 2 * ((u : ℚ) ^ 2 - v ^ 2) ^ 2, 16 * (u : ℚ) ^ 2 * v ^ 2) := by
    simp only [T₁, fermatStep_a, fermatStep_b, fermatStep_c, hd_eq, hrQ, hsQ, Prod.mk.injEq]
    dsimp [T₀]
    refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  have hd₁ : T₁.b ^ 2 - T₁.a ^ 2 = 0 := by
    have ha1 : T₁.a = 2 * ((u : ℚ) ^ 2 - v ^ 2) ^ 2 := congrArg Prod.fst hT₁
    have hb1 : T₁.b = 2 * ((u : ℚ) ^ 2 - v ^ 2) ^ 2 := congrArg (fun p ↦ p.2.1) hT₁
    rw [ha1, hb1]; ring
  obtain ⟨h₀, hsome₀, _, _⟩ := psi_alt_simplified T₀ (by decide)
  have hx₁ : T₀.a * (T₀.a + T₀.c) / 2 - θ.s * (2 : ℕ) =
      16 * (u : ℚ) * v ^ 3 * ((u : ℚ) ^ 2 + v ^ 2) * ((u : ℚ) ^ 2 + 2 * u * v - v ^ 2) := by
    dsimp [T₀]; rw [hsQ]; ring
  have hy₁ : T₀.a * (T₀.a * (T₀.a + T₀.c) / 2 - θ.s * (2 : ℕ)) =
      2 * ((u : ℚ) + v) * ((u : ℚ) - v) ^ 3 *
        (16 * (u : ℚ) * v ^ 3 * ((u : ℚ) ^ 2 + v ^ 2) * ((u : ℚ) ^ 2 + 2 * u * v - v ^ 2)) := by
    rw [hx₁]
  refine ⟨T₀, hd, rfl, ⟨hT₁, hd₁⟩, ⟨hx₁ ▸ hy₁ ▸ h₀, ?_⟩,
    four_nsmul_psi_eq_ptPos T₀ (by decide) hd hd₁⟩
  rw [hsome₀, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₁, hy₁⟩

/-- Fujiwara Cases (2)(i) and (2)(iii): explicit rational $\theta$-triple
`(u^2 - v^2, (u - v)^2, 2 u v)`, its Table 1 `fermatStep` iterate
`(-(u - v)^2, -(u^2 - v^2), -2 u v)` (matching `(u^2 - v^2, (u - v)^2, 2 u v)` up to sign and
leg swap), and the order-6 torsion point `P₁ = ψ(T₀)` satisfying `[3] P₁ = ptPos θ N`. -/
theorem fujiwaraCase2i_iii_triple_and_torsion {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    {u v : ℕ} (hv : 0 < v) (h2vu : 2 * v < u)
    (hrN : 2 * θ.r * (N : ℤ) = ((u : ℤ) - (v : ℤ)) ^ 3 * ((u : ℤ) + (v : ℤ)))
    (hrsN : (θ.r + θ.s) * (N : ℤ) = (u : ℤ) ^ 3 * ((u : ℤ) - 2 * (v : ℤ))) :
    ∃ (T₀ : ThetaTriple θ N) (hd : T₀.b ^ 2 - T₀.a ^ 2 ≠ 0),
      (T₀.a, T₀.b, T₀.c) = ((u : ℚ) ^ 2 - v ^ 2, ((u : ℚ) - v) ^ 2, 2 * (u : ℚ) * v) ∧
      (let T₁ := fermatStep T₀ hN hd
       (T₁.a, T₁.b, T₁.c) = (-T₀.b, -T₀.a, -T₀.c)) ∧
      (let x₁ := (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v
       ∃ h₁ : (thetaCurve θ N).toAffine.Nonsingular x₁ (((u : ℚ) ^ 2 - v ^ 2) * x₁),
         (psi θ N T₀ hN).1 = .some x₁ (((u : ℚ) ^ 2 - v ^ 2) * x₁) h₁) ∧
      (3 : ℕ) • (psi θ N T₀ hN).1 = ptPos θ N hN := by
  have hrNQ : 2 * (θ.r : ℚ) * N = ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v) := by exact_mod_cast hrN
  have hsNQ : 2 * (θ.s : ℚ) * N =
      2 * (u : ℚ) ^ 3 * ((u : ℚ) - 2 * v) - ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v) := by
    have hsNZ : 2 * θ.s * (N : ℤ) =
        2 * (u : ℤ) ^ 3 * ((u : ℤ) - 2 * (v : ℤ)) -
          ((u : ℤ) - (v : ℤ)) ^ 3 * ((u : ℤ) + (v : ℤ)) := by linarith
    exact_mod_cast hsNZ
  simpa using fujiwaraCase2_scaled_aux hN hv h2vu (k := 1) zero_lt_one (by simpa using hrNQ)
    (by simpa using hsNQ)

/-- Fujiwara Cases (2)(ii) and (2)(iv): explicit rational $\theta$-triple
`(2(u^2 - v^2), 2(u - v)^2, 4 u v)`, its Table 1 `fermatStep` iterate
`(-2(u - v)^2, -2(u^2 - v^2), -4 u v)`, and the order-6 torsion point `P₁ = ψ(T₀)` satisfying
`[3] P₁ = ptPos θ N`. -/
theorem fujiwaraCase2ii_iv_triple_and_torsion {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    {u v : ℕ} (hv : 0 < v) (h2vu : 2 * v < u)
    (hrN : θ.r * (N : ℤ) = 2 * ((u : ℤ) - (v : ℤ)) ^ 3 * ((u : ℤ) + (v : ℤ)))
    (hrsN : (θ.r + θ.s) * (N : ℤ) = 4 * (u : ℤ) ^ 3 * ((u : ℤ) - 2 * (v : ℤ))) :
    ∃ (T₀ : ThetaTriple θ N) (hd : T₀.b ^ 2 - T₀.a ^ 2 ≠ 0),
      (T₀.a, T₀.b, T₀.c) =
        (2 * ((u : ℚ) ^ 2 - v ^ 2), 2 * ((u : ℚ) - v) ^ 2, 4 * (u : ℚ) * v) ∧
      (let T₁ := fermatStep T₀ hN hd
       (T₁.a, T₁.b, T₁.c) = (-T₀.b, -T₀.a, -T₀.c)) ∧
      (let x₁ := 4 * (2 * (u : ℚ) - v) * (u : ℚ) ^ 2 * v
       ∃ h₁ : (thetaCurve θ N).toAffine.Nonsingular x₁ (2 * ((u : ℚ) ^ 2 - v ^ 2) * x₁),
         (psi θ N T₀ hN).1 = .some x₁ (2 * ((u : ℚ) ^ 2 - v ^ 2) * x₁) h₁) ∧
      (3 : ℕ) • (psi θ N T₀ hN).1 = ptPos θ N hN := by
  have hrNQ : (θ.r : ℚ) * N = 2 * ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v) := by exact_mod_cast hrN
  have hsNQ : (θ.s : ℚ) * N =
      4 * (u : ℚ) ^ 3 * ((u : ℚ) - 2 * v) - 2 * ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v) := by
    have hsNZ : θ.s * (N : ℤ) =
        4 * (u : ℤ) ^ 3 * ((u : ℤ) - 2 * (v : ℤ)) -
          2 * ((u : ℤ) - (v : ℤ)) ^ 3 * ((u : ℤ) + (v : ℤ)) := by linarith
    exact_mod_cast hsNZ
  simpa [show (2 : ℚ) ^ 2 = 4 by norm_num, show (2 : ℚ) * 2 = 4 by norm_num] using
    fujiwaraCase2_scaled_aux hN hv h2vu (k := 2) (by norm_num)
      (by linarith) (by linarith)

/-- Fujiwara Case (3)(i): explicit equal-leg rational $\theta$-triple `(2 u, 2 u, 2 v)` (terminating
Table 1 at `b₀ ^ 2 - a₀ ^ 2 = 0`) and order-4 torsion point `P₁ = ψ(T₀)` satisfying
`[2] P₁ = ptPos θ 1`. -/
theorem fujiwaraCase3i_triple_and_torsion {θ : RationalCosineAngle} {u v : ℕ}
    (hu : 0 < u) (hr : θ.r = 2 * (u : ℤ) ^ 2) (hrs : θ.r - θ.s = (v : ℤ) ^ 2) :
    ∃ T₀ : ThetaTriple θ 1,
      (T₀.a, T₀.b, T₀.c) = (2 * (u : ℚ), 2 * (u : ℚ), 2 * (v : ℚ)) ∧
      T₀.b ^ 2 - T₀.a ^ 2 = 0 ∧
      (let x₁ := (2 * (u : ℚ) + v) * v
       ∃ h₁ : (thetaCurve θ 1).toAffine.Nonsingular x₁ (2 * (u : ℚ) * v * (2 * u + v)),
         (psi θ 1 T₀ (by decide)).1 = .some x₁ (2 * (u : ℚ) * v * (2 * u + v)) h₁) ∧
      (2 : ℕ) • (psi θ 1 T₀ (by decide)).1 = ptPos θ 1 (by decide) := by
  have hrQ : (θ.r : ℚ) = 2 * (u : ℚ) ^ 2 := by exact_mod_cast hr
  have hsQ : (θ.s : ℚ) = 2 * (u : ℚ) ^ 2 - (v : ℚ) ^ 2 := by
    have hsZ : θ.s = 2 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by omega
    exact_mod_cast hsZ
  have huQ : (0 : ℚ) < u := Nat.cast_pos.mpr hu
  let T₀ : ThetaTriple θ 1 :=
    ⟨2 * (u : ℚ), 2 * (u : ℚ), 2 * (v : ℚ), by
      rw [isThetaTriple_iff, hrQ, hsQ]; push_cast
      have hr0 : (2 * (u : ℚ) ^ 2) ≠ 0 := by positivity
      exact ⟨by field_simp; ring, by ring⟩⟩
  have hd0 : T₀.b ^ 2 - T₀.a ^ 2 = 0 := by dsimp [T₀]; ring
  obtain ⟨h₀, hsome₀, _, _⟩ := psi_alt_simplified T₀ (by decide)
  have hx₁ : T₀.a * (T₀.a + T₀.c) / 2 - θ.s * (1 : ℕ) = (2 * (u : ℚ) + v) * v := by
    dsimp [T₀]; rw [hsQ]; ring
  have hy₁ : T₀.a * (T₀.a * (T₀.a + T₀.c) / 2 - θ.s * (1 : ℕ)) =
      2 * (u : ℚ) * v * (2 * u + v) := by rw [hx₁]; dsimp [T₀]; ring
  refine ⟨T₀, rfl, hd0, ⟨hx₁ ▸ hy₁ ▸ h₀, ?_⟩,
    ((two_nsmul_psi_xCoord_and_squares T₀ (by decide)).1 hd0).1⟩
  rw [hsome₀, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₁, hy₁⟩

/-- Fujiwara Case (3)(ii): explicit equal-leg rational $\theta$-triple `(2 u, 2 u, 4 v)`
(terminating Table 1 at `b₀ ^ 2 - a₀ ^ 2 = 0`) and order-4 torsion point `P₁ = ψ(T₀)` satisfying
`[2] P₁ = ptPos θ 2`. -/
theorem fujiwaraCase3ii_triple_and_torsion {θ : RationalCosineAngle} {u v : ℕ}
    (hu : 0 < u) (hr : θ.r = (u : ℤ) ^ 2) (hrs : θ.r - θ.s = 2 * (v : ℤ) ^ 2) :
    ∃ T₀ : ThetaTriple θ 2,
      (T₀.a, T₀.b, T₀.c) = (2 * (u : ℚ), 2 * (u : ℚ), 4 * (v : ℚ)) ∧
      T₀.b ^ 2 - T₀.a ^ 2 = 0 ∧
      (let x₁ := 4 * ((u : ℚ) + v) * v
       ∃ h₁ : (thetaCurve θ 2).toAffine.Nonsingular x₁ (8 * ((u : ℚ) + v) * u * v),
         (psi θ 2 T₀ (by decide)).1 = .some x₁ (8 * ((u : ℚ) + v) * u * v) h₁) ∧
      (2 : ℕ) • (psi θ 2 T₀ (by decide)).1 = ptPos θ 2 (by decide) := by
  have hrQ : (θ.r : ℚ) = (u : ℚ) ^ 2 := by exact_mod_cast hr
  have hsQ : (θ.s : ℚ) = (u : ℚ) ^ 2 - 2 * (v : ℚ) ^ 2 := by
    have hsZ : θ.s = (u : ℤ) ^ 2 - 2 * (v : ℤ) ^ 2 := by omega
    exact_mod_cast hsZ
  have huQ : (0 : ℚ) < u := Nat.cast_pos.mpr hu
  let T₀ : ThetaTriple θ 2 :=
    ⟨2 * (u : ℚ), 2 * (u : ℚ), 4 * (v : ℚ), by
      rw [isThetaTriple_iff, hrQ, hsQ]; push_cast
      have hr0 : ((u : ℚ) ^ 2) ≠ 0 := by positivity
      exact ⟨by field_simp; ring, by ring⟩⟩
  have hd0 : T₀.b ^ 2 - T₀.a ^ 2 = 0 := by dsimp [T₀]; ring
  obtain ⟨h₀, hsome₀, _, _⟩ := psi_alt_simplified T₀ (by decide)
  have hx₁ : T₀.a * (T₀.a + T₀.c) / 2 - θ.s * (2 : ℕ) = 4 * ((u : ℚ) + v) * v := by
    dsimp [T₀]; rw [hsQ]; ring
  have hy₁ : T₀.a * (T₀.a * (T₀.a + T₀.c) / 2 - θ.s * (2 : ℕ)) =
      8 * ((u : ℚ) + v) * u * v := by rw [hx₁]; dsimp [T₀]; ring
  refine ⟨T₀, rfl, hd0, ⟨hx₁ ▸ hy₁ ▸ h₀, ?_⟩,
    ((two_nsmul_psi_xCoord_and_squares T₀ (by decide)).1 hd0).1⟩
  rw [hsome₀, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₁, hy₁⟩

end ExplicitFamilies

/-! ### Right-to-left (`⇐`) torsion isomorphism theorems -/

section TorsionIsomorphisms

/-- Right-to-left (`⇐`) direction of Fujiwara's Theorem 2.3(1): in Case (1)(i) or Case (1)(ii),
the torsion subgroup of `thetaCurve θ N` is isomorphic to `ZMod 2 × ZMod 8`. -/
theorem isFujiwaraCase1_torsion_addEquiv {θ : RationalCosineAngle} {N : ℕ}
    (h1 : IsFujiwaraCase1i θ N ∨ IsFujiwaraCase1ii θ N) :
    Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 8) := by
  have hex : ∃ hN : 0 < N, ∃ P : (thetaCurve θ N).toAffine.Point,
      (4 : ℕ) • P = ptPos θ N hN := by
    rcases h1 with ⟨rfl, u, v, hu, hv, _, _, hvu, _, hr, hrs⟩ |
        ⟨rfl, u, v, hu, hv, _, _, _, hr, hrs⟩
    · obtain ⟨T₀, _, _, _, _, h4⟩ := fujiwaraCase1i_triple_and_torsion hu hv hvu hr hrs
      exact ⟨by decide, (psi θ 1 T₀ (by decide)).1, h4⟩
    · have hvu : v < u := by
        have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
        exact Nat.cast_lt.mp (by nlinarith : (v : ℝ) < u)
      obtain ⟨T₀, _, _, _, _, h4⟩ := fujiwaraCase1ii_triple_and_torsion hu hv hvu hr hrs
      exact ⟨by decide, (psi θ 2 T₀ (by decide)).1, h4⟩
  obtain ⟨hN, P, h4P⟩ := hex
  have h4_ne : (4 : ℕ) • P ≠ 0 := by rw [h4P]; exact ptPos_ne_zero θ N hN
  have h8_eq : (2 * 4) • P = 0 := by
    calc (2 * 4) • P = (2 : ℕ) • ((4 : ℕ) • P) := mul_nsmul' P 2 4
      _ = (2 : ℕ) • ptPos θ N hN := by rw [h4P]
      _ = 0 := by rw [two_nsmul, ptPos_add_self]
  obtain ⟨n, hn, he, q, hq4, hq8⟩ := exists_zmod_two_prod_of_pt_order hN (by decide) P h4_ne h8_eq
  fin_cases hn
  · exact absurd ((by decide : ∀ x : ZMod 2 × ZMod (2 * 1), (4 : ℕ) • x = 0) q) hq4
  · exact absurd ((by decide : ∀ x : ZMod 2 × ZMod (2 * 2), (4 : ℕ) • x = 0) q) hq4
  · exact absurd ((by decide : ∀ x : ZMod 2 × ZMod (2 * 3),
      (2 * 4) • x = 0 → (4 : ℕ) • x = 0) q hq8) hq4
  · exact he

/-- Right-to-left (`⇐`) direction of Fujiwara's Theorem 2.3(2): in any of Cases (2)(i)–(iv),
the torsion subgroup of `thetaCurve θ N` is isomorphic to `ZMod 2 × ZMod 6`. -/
theorem isFujiwaraCase2_torsion_addEquiv {θ : RationalCosineAngle} {N : ℕ}
    (h2 : IsFujiwaraCase2i θ N ∨ IsFujiwaraCase2ii θ N ∨
      IsFujiwaraCase2iii θ N ∨ IsFujiwaraCase2iv θ N) :
    Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 6) := by
  have hex : ∃ hN : 0 < N, ∃ P : (thetaCurve θ N).toAffine.Point,
      (3 : ℕ) • P = ptPos θ N hN ∧ (2 : ℕ) • P ≠ 0 := by
    rcases h2 with ⟨rfl, u, v, _, hv, _, h2vu, hr, hrs⟩ |
        ⟨rfl, u, v, _, hv, _, h2vu, hr, hrs⟩ |
        ⟨rfl, u, v, _, hv, _, h2vu, hr, hrs⟩ |
        ⟨rfl, u, v, _, hv, _, h2vu, hr, hrs⟩
    · obtain ⟨T₀, _, _, _, _, h3⟩ := fujiwaraCase2i_iii_triple_and_torsion (N := 1) (by decide)
        hv h2vu (by linear_combination hr) (by linear_combination hrs)
      exact ⟨by decide, (psi θ 1 T₀ (by decide)).1, h3, by
        rw [(two_nsmul_psi_coords T₀ (by decide)).1.2]
        exact WeierstrassCurve.Affine.Point.some_ne_zero _⟩
    · obtain ⟨T₀, _, _, _, _, h3⟩ := fujiwaraCase2ii_iv_triple_and_torsion (N := 2) (by decide)
        hv h2vu (by linear_combination 2 * hr) (by linear_combination 2 * hrs)
      exact ⟨by decide, (psi θ 2 T₀ (by decide)).1, h3, by
        rw [(two_nsmul_psi_coords T₀ (by decide)).1.2]
        exact WeierstrassCurve.Affine.Point.some_ne_zero _⟩
    · obtain ⟨T₀, _, _, _, _, h3⟩ := fujiwaraCase2i_iii_triple_and_torsion (N := 3) (by decide)
        hv h2vu (by linear_combination hr) (by linear_combination hrs)
      exact ⟨by decide, (psi θ 3 T₀ (by decide)).1, h3, by
        rw [(two_nsmul_psi_coords T₀ (by decide)).1.2]
        exact WeierstrassCurve.Affine.Point.some_ne_zero _⟩
    · obtain ⟨T₀, _, _, _, _, h3⟩ := fujiwaraCase2ii_iv_triple_and_torsion (N := 6) (by decide)
        hv h2vu (by linear_combination 2 * hr) (by linear_combination 2 * hrs)
      exact ⟨by decide, (psi θ 6 T₀ (by decide)).1, h3, by
        rw [(two_nsmul_psi_coords T₀ (by decide)).1.2]
        exact WeierstrassCurve.Affine.Point.some_ne_zero _⟩
  obtain ⟨hN, P, h3P, h2_ne⟩ := hex
  have h6_eq : (6 : ℕ) • P = 0 := by
    calc (6 : ℕ) • P = (2 : ℕ) • ((3 : ℕ) • P) := by rw [← mul_nsmul]
      _ = (2 : ℕ) • ptPos θ N hN := by rw [h3P]
      _ = 0 := by rw [two_nsmul, ptPos_add_self]
  obtain ⟨n, hn, he, q, hq2, hq6⟩ := exists_zmod_two_prod_of_pt_order hN (by decide) P h2_ne h6_eq
  fin_cases hn
  · exact absurd ((by decide : ∀ x : ZMod 2 × ZMod (2 * 1),
      (6 : ℕ) • x = 0 → (2 : ℕ) • x = 0) q hq6) hq2
  · exact absurd ((by decide : ∀ x : ZMod 2 × ZMod (2 * 2),
      (6 : ℕ) • x = 0 → (2 : ℕ) • x = 0) q hq6) hq2
  · exact he
  · exact absurd ((by decide : ∀ x : ZMod 2 × ZMod (2 * 4),
      (6 : ℕ) • x = 0 → (2 : ℕ) • x = 0) q hq6) hq2

/-- In Case (3)(i) or Case (3)(ii), there exists a rational point `P` on `thetaCurve θ N`
doubling to `ptPos θ N`. -/
theorem isFujiwaraCase3_exists_half_ptPos {θ : RationalCosineAngle} {N : ℕ}
    (h3 : IsFujiwaraCase3i θ N ∨ IsFujiwaraCase3ii θ N) :
    ∃ hN : 0 < N, ∃ P : (thetaCurve θ N).toAffine.Point, (2 : ℕ) • P = ptPos θ N hN := by
  rcases h3 with ⟨rfl, hr, hrs, _⟩ | ⟨rfl, hr, hrs, _⟩
  · obtain ⟨u, hu_pos, hu⟩ := exists_even_nat_sq_of_two_mul_eq_sq θ.r_pos hr
    obtain ⟨v, _, hv⟩ := exists_nat_sq_of_isSquare_int θ.r_sub_s_pos hrs
    obtain ⟨T₀, _, _, _, h2⟩ := fujiwaraCase3i_triple_and_torsion hu_pos hu hv
    exact ⟨by decide, (psi θ 1 T₀ (by decide)).1, h2⟩
  · obtain ⟨u, hu_pos, hu⟩ := exists_nat_sq_of_isSquare_int θ.r_pos hr
    obtain ⟨v, _, hv⟩ := exists_even_nat_sq_of_two_mul_eq_sq θ.r_sub_s_pos hrs
    obtain ⟨T₀, _, _, _, h2⟩ := fujiwaraCase3ii_triple_and_torsion hu_pos hu hv
    exact ⟨by decide, (psi θ 2 T₀ (by decide)).1, h2⟩

/-- Right-to-left (`⇐`) direction of Fujiwara's Theorem 2.3(3): in Case (3)(i) or Case (3)(ii),
provided the torsion subgroup is not `ZMod 2 × ZMod 8`, it is isomorphic to
`ZMod 2 × ZMod 4`. -/
theorem isFujiwaraCase3_torsion_addEquiv {θ : RationalCosineAngle} {N : ℕ}
    (h3 : IsFujiwaraCase3i θ N ∨ IsFujiwaraCase3ii θ N)
    (hnot8 : ¬ Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 8)) :
    Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 4) := by
  obtain ⟨hN, P, h2P⟩ := isFujiwaraCase3_exists_half_ptPos h3
  have h2_ne : (2 : ℕ) • P ≠ 0 := by rw [h2P]; exact ptPos_ne_zero θ N hN
  have h4_eq : (4 : ℕ) • P = 0 := by
    calc (4 : ℕ) • P = (2 : ℕ) • ((2 : ℕ) • P) := by rw [← mul_nsmul]
      _ = (2 : ℕ) • ptPos θ N hN := by rw [h2P]
      _ = 0 := by rw [two_nsmul, ptPos_add_self]
  obtain ⟨n, hn, he, q, hq2, hq4⟩ := exists_zmod_two_prod_of_pt_order hN (by decide) P h2_ne h4_eq
  fin_cases hn
  · exact absurd ((by decide : ∀ x : ZMod 2 × ZMod (2 * 1), (2 : ℕ) • x = 0) q) hq2
  · exact he
  · exact absurd ((by decide : ∀ x : ZMod 2 × ZMod (2 * 3),
      (4 : ℕ) • x = 0 → (2 : ℕ) • x = 0) q hq4) hq2
  · exact absurd he hnot8

end TorsionIsomorphisms

end Papers.arxiv_2012_13451
