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

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2012_13451.Basic

import PaperLib.AlgebraicGeometry.AbelianVariety.MazurConsequences
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# The $\theta$-Congruent Number Elliptic Curve $E_N^\theta$

This module formalizes the $\theta$-congruent number elliptic curve
$E_N^\theta : y^2 = x(x + (r+s)N)(x - (r-s)N)$ over $\mathbb{Q}$, its group law,
$2$-torsion subgroup, Mazur torsion constraint, and Mordell–Weil splitting:

1. **Curve definition & smoothness**: `thetaCurve`, discriminant `thetaCurve_Δ`, ellipticity
   `isElliptic_thetaCurve`, affine equations `thetaCurve_equation_iff` and
   `thetaCurve_equation_factored_iff`.
2. **Group law & scaling**: chord addition (`thetaCurve_add_of_X_ne`), tangent duplication
   (`thetaCurve_add_self_of_Y_ne`), same-$x$-coordinate dichotomy
   (`thetaCurve_point_eq_or_eq_neg_of_X_eq`), and scaling isomorphism `thetaCurveScaleAddEquiv`.
3. **Complete $2$-torsion classification**: `ptZero`, `ptNeg`, `ptPos`, addition table,
   `two_nsmul_eq_zero_iff`, and `twoTorsionAddEquiv` identifying $E_N^\theta(\mathbb{Q})[2]$
   with $(\mathbb{Z}/2\mathbb{Z})^2$.
4. **Mazur constraint & Mordell–Weil splitting**: `exists_torsion_addEquiv_zmod_two_prod`
   ($T_N^\theta(\mathbb{Q}) \simeq \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2n\mathbb{Z}$ for
   $n \in \{1,2,3,4\}$ via Mazur's torsion theorem), `thetaCurve_mordellWeil_addEquiv`, and
   `exists_not_isOfFinAddOrder_iff_finrank_pos`.

## Main declarations

* `Papers.arxiv_2012_13451.thetaCurve`, `Papers.arxiv_2012_13451.thetaCurve_Δ`,
  `Papers.arxiv_2012_13451.isElliptic_thetaCurve`,
  `Papers.arxiv_2012_13451.thetaCurve_equation_iff`,
  `Papers.arxiv_2012_13451.thetaCurve_equation_factored_iff`,
  `Papers.arxiv_2012_13451.thetaCurve_negY`,
  `Papers.arxiv_2012_13451.thetaCurve_nonsingular_of_equation`,
  `Papers.arxiv_2012_13451.thetaCurve_point_eq_or_eq_neg_of_X_eq`,
  `Papers.arxiv_2012_13451.thetaCurve_add_of_X_ne`,
  `Papers.arxiv_2012_13451.thetaCurve_add_self_of_Y_ne`,
  `Papers.arxiv_2012_13451.thetaCurveScaleAddEquiv`
* `Papers.arxiv_2012_13451.ptZero`, `Papers.arxiv_2012_13451.ptNeg`,
  `Papers.arxiv_2012_13451.ptPos`,
  `Papers.arxiv_2012_13451.two_nsmul_eq_zero_iff`,
  `Papers.arxiv_2012_13451.twoTorsionAddEquiv`,
  `Papers.arxiv_2012_13451.exists_torsion_addEquiv_zmod_two_prod`,
  `Papers.arxiv_2012_13451.thetaCurve_mordellWeil_addEquiv`,
  `Papers.arxiv_2012_13451.exists_not_isOfFinAddOrder_iff_finrank_pos`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  `intro`, `ell-cong`, `maz`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### The $\theta$-congruent number elliptic curve -/

section ThetaCurve

/-- The $\theta$-congruent number elliptic curve $E_N^\theta : y^2 = x(x + (r+s)N)(x - (r-s)N)$
over `ℚ`, in Weierstrass form $y^2 = x^3 + 2sN x^2 - (r^2 - s^2) N^2 x$. -/
@[expose]
def thetaCurve (θ : RationalCosineAngle) (N : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 2 * θ.s * N, 0, -((θ.r ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2), 0⟩

/-- Unfolded formula for `thetaCurve`. -/
theorem thetaCurve_def (θ : RationalCosineAngle) (N : ℕ) :
    thetaCurve θ N = ⟨0, 2 * θ.s * N, 0, -((θ.r ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2), 0⟩ := rfl

@[simp] theorem thetaCurve_a₁ (θ : RationalCosineAngle) (N : ℕ) : (thetaCurve θ N).a₁ = 0 := rfl
@[simp] theorem thetaCurve_a₂ (θ : RationalCosineAngle) (N : ℕ) :
    (thetaCurve θ N).a₂ = 2 * θ.s * N := rfl
@[simp] theorem thetaCurve_a₃ (θ : RationalCosineAngle) (N : ℕ) : (thetaCurve θ N).a₃ = 0 := rfl
@[simp] theorem thetaCurve_a₄ (θ : RationalCosineAngle) (N : ℕ) :
    (thetaCurve θ N).a₄ = -((θ.r ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2) := rfl
@[simp] theorem thetaCurve_a₆ (θ : RationalCosineAngle) (N : ℕ) : (thetaCurve θ N).a₆ = 0 := rfl

/-- `thetaCurve θ N` is in characteristic-`≠ 2` normal form (`a₁ = a₃ = 0`). -/
instance instIsCharNeTwoNFThetaCurve (θ : RationalCosineAngle) (N : ℕ) :
    (thetaCurve θ N).IsCharNeTwoNF := ⟨rfl, rfl⟩

/-- The discriminant of `thetaCurve θ N` is `64 * r ^ 2 * (r ^ 2 - s ^ 2) ^ 2 * N ^ 6`. -/
theorem thetaCurve_Δ (θ : RationalCosineAngle) (N : ℕ) :
    (thetaCurve θ N).Δ =
      64 * (θ.r : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) ^ 2 * (N : ℚ) ^ 6 := by
  rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
  simp only [thetaCurve_a₂, thetaCurve_a₄, thetaCurve_a₆]; ring

/-- For `0 < N`, `thetaCurve θ N` is an elliptic curve over `ℚ`. -/
theorem isElliptic_thetaCurve (θ : RationalCosineAngle) {N : ℕ} (hN : 0 < N) :
    (thetaCurve θ N).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, thetaCurve_Δ, isUnit_iff_ne_zero]
  have hr := θ.r_rat_ne_zero
  have hrs := θ.r_sq_sub_s_sq_rat_ne_zero
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  positivity

/-- For `[NeZero N]`, `thetaCurve θ N` is an elliptic curve over `ℚ`. -/
instance instIsEllipticThetaCurve (θ : RationalCosineAngle) (N : ℕ) [NeZero N] :
    (thetaCurve θ N).IsElliptic :=
  isElliptic_thetaCurve θ (Nat.pos_of_ne_zero (NeZero.ne N))

/-- Expanded affine equation of `thetaCurve θ N`. -/
theorem thetaCurve_equation_iff (θ : RationalCosineAngle) (N : ℕ) (x y : ℚ) :
    (thetaCurve θ N).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 2 * θ.s * N * x ^ 2 - (θ.r ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [thetaCurve_a₁, thetaCurve_a₂, thetaCurve_a₃, thetaCurve_a₄, thetaCurve_a₆]
  constructor <;> intro h <;> linear_combination h

/-- Factored affine equation of `thetaCurve θ N`: `y^2 = x(x + (r+s)N)(x - (r-s)N)`. -/
theorem thetaCurve_equation_factored_iff (θ : RationalCosineAngle) (N : ℕ) (x y : ℚ) :
    (thetaCurve θ N).toAffine.Equation x y ↔
      y ^ 2 = x * (x + (θ.r + θ.s) * N) * (x - (θ.r - θ.s) * N) := by
  rw [thetaCurve_equation_iff]; constructor <;> intro h <;> linear_combination h

/-- Negation on `thetaCurve θ N` negates the `y`-coordinate (`a₁ = a₃ = 0`). -/
theorem thetaCurve_negY (θ : RationalCosineAngle) (N : ℕ) (x y : ℚ) :
    (thetaCurve θ N).toAffine.negY x y = -y := by simp [WeierstrassCurve.Affine.negY]

/-- For `0 < N`, any affine solution of `thetaCurve θ N` is nonsingular. -/
theorem thetaCurve_nonsingular_of_equation {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    {x y : ℚ} (h : (thetaCurve θ N).toAffine.Equation x y) :
    (thetaCurve θ N).toAffine.Nonsingular x y := by
  have : (thetaCurve θ N).IsElliptic := isElliptic_thetaCurve θ hN
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp h

/-- Any two affine points on `thetaCurve θ N` with the same `x`-coordinate are equal or negatives
of each other. -/
theorem thetaCurve_point_eq_or_eq_neg_of_X_eq {θ : RationalCosineAngle} {N : ℕ} {x y₁ y₂ : ℚ}
    (h₁ : (thetaCurve θ N).toAffine.Nonsingular x y₁)
    (h₂ : (thetaCurve θ N).toAffine.Nonsingular x y₂) :
    WeierstrassCurve.Affine.Point.some x y₁ h₁ = .some x y₂ h₂ ∨
      WeierstrassCurve.Affine.Point.some x y₁ h₁ = -(.some x y₂ h₂) := by
  have heq₁ := (thetaCurve_equation_iff θ N x y₁).mp h₁.1
  have heq₂ := (thetaCurve_equation_iff θ N x y₂).mp h₂.1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : y₁ ^ 2 = y₂ ^ 2) with rfl | rfl
  · exact Or.inl rfl
  · right
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      thetaCurve_negY]
    exact ⟨rfl, rfl⟩

/-- Explicit chord addition law on `thetaCurve θ N` for affine points with `x₀ ≠ x₁`. -/
theorem thetaCurve_add_of_X_ne {θ : RationalCosineAngle} {N : ℕ} {x₀ y₀ x₁ y₁ : ℚ}
    (h₀ : (thetaCurve θ N).toAffine.Nonsingular x₀ y₀)
    (h₁ : (thetaCurve θ N).toAffine.Nonsingular x₁ y₁) (hx : x₀ ≠ x₁) :
    let lam := (y₁ - y₀) / (x₁ - x₀)
    let nu := y₀ - lam * x₀
    let x₂ := lam ^ 2 - 2 * θ.s * N - x₀ - x₁
    let y₂ := -(lam * x₂ + nu)
    ∃ h₂ : (thetaCurve θ N).toAffine.Nonsingular x₂ y₂,
      WeierstrassCurve.Affine.Point.some x₀ y₀ h₀ +
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  intro lam nu x₂ y₂
  set W := (thetaCurve θ N).toAffine
  have hx_eq : W.addX x₀ x₁ (W.slope x₀ x₁ y₀ y₁) = x₂ := by
    simp only [W, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx,
      thetaCurve_a₁, thetaCurve_a₂, lam, x₂]
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]; ring
  have hy_eq : W.addY x₀ x₁ y₀ (W.slope x₀ x₁ y₀ y₁) = y₂ := by
    simp only [W, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx,
      thetaCurve_negY, thetaCurve_a₁, thetaCurve_a₂, lam, nu, x₂, y₂]
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]; ring
  refine ⟨by rw [← hx_eq, ← hy_eq]; exact (WeierstrassCurve.Affine.nonsingular_add h₀ h₁
      fun hxy ↦ hx hxy.1), ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₀) (h₂ := h₁) hx,
    WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

/-- Explicit tangent duplication law on `thetaCurve θ N` for affine points with `y₀ ≠ 0`. -/
theorem thetaCurve_add_self_of_Y_ne {θ : RationalCosineAngle} {N : ℕ} {x₀ y₀ : ℚ}
    (h₀ : (thetaCurve θ N).toAffine.Nonsingular x₀ y₀) (hy : y₀ ≠ 0) :
    let lam := (3 * x₀ ^ 2 + 4 * θ.s * N * x₀ - (θ.r ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2) / (2 * y₀)
    let x₂ := lam ^ 2 - 2 * θ.s * N - 2 * x₀
    let y₂ := -lam ^ 3 + (3 * x₀ + 2 * θ.s * N) * lam - y₀
    ∃ h₂ : (thetaCurve θ N).toAffine.Nonsingular x₂ y₂,
      WeierstrassCurve.Affine.Point.some x₀ y₀ h₀ +
        WeierstrassCurve.Affine.Point.some x₀ y₀ h₀ =
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  intro lam x₂ y₂
  have hy' : y₀ ≠ (thetaCurve θ N).toAffine.negY x₀ y₀ := by
    rw [thetaCurve_negY]; intro heq; exact hy (by linarith)
  set W := (thetaCurve θ N).toAffine
  have hx_eq : W.addX x₀ x₀ (W.slope x₀ x₀ y₀ y₀) = x₂ := by
    simp only [W, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
      thetaCurve_negY, thetaCurve_a₁, thetaCurve_a₂, thetaCurve_a₄, lam, x₂]
    field_simp; ring
  have hy_eq : W.addY x₀ x₀ y₀ (W.slope x₀ x₀ y₀ y₀) = y₂ := by
    simp only [W, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
      thetaCurve_negY, thetaCurve_a₁, thetaCurve_a₂, thetaCurve_a₄, lam, y₂]
    field_simp; ring
  refine ⟨by rw [← hx_eq, ← hy_eq]; exact (WeierstrassCurve.Affine.nonsingular_add h₀ h₀
      fun hxy ↦ hy' hxy.2), ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h₀) hy',
    WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

private def scaleVariableChange (m : ℕ) (hm : 0 < m) : WeierstrassCurve.VariableChange ℚ :=
  ⟨Units.mk0 (m : ℚ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')), 0, 0, 0⟩

private lemma scaleVariableChange_smul (θ : RationalCosineAngle) (N : ℕ) {m : ℕ} (hm : 0 < m) :
    scaleVariableChange m hm • thetaCurve θ N = thetaCurve θ (N * m ^ 2) := by
  ext <;> simp [scaleVariableChange, WeierstrassCurve.variableChange_def, thetaCurve] <;> ring

/-- Group isomorphism `(thetaCurve θ (N * m ^ 2)).toAffine.Point ≃+ (thetaCurve θ N).toAffine.Point`
for `0 < m`, mapping `(x, y)` to `(x / m ^ 2, y / m ^ 3)`. -/
noncomputable def thetaCurveScaleAddEquiv (θ : RationalCosineAngle) (N : ℕ) {m : ℕ}
    (hm : 0 < m) :
    (thetaCurve θ (N * m ^ 2)).toAffine.Point ≃+ (thetaCurve θ N).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
    (scaleVariableChange_smul θ N hm).symm).trans
    (WeierstrassCurve.Affine.Point.addEquivVariableChange
      (thetaCurve θ N) (scaleVariableChange m hm))

/-- Image of `0` under `thetaCurveScaleAddEquiv`. -/
theorem thetaCurveScaleAddEquiv_zero (θ : RationalCosineAngle) (N : ℕ) {m : ℕ}
    (hm : 0 < m) : thetaCurveScaleAddEquiv θ N hm 0 = 0 := map_zero _

/-- Image of `0` under `(thetaCurveScaleAddEquiv θ N hm).symm`. -/
theorem thetaCurveScaleAddEquiv_symm_zero (θ : RationalCosineAngle) (N : ℕ) {m : ℕ}
    (hm : 0 < m) : (thetaCurveScaleAddEquiv θ N hm).symm 0 = 0 := map_zero _

/-- Forward action of `thetaCurveScaleAddEquiv` on affine points. -/
theorem thetaCurveScaleAddEquiv_some (θ : RationalCosineAngle) (N : ℕ) {m : ℕ} (hm : 0 < m)
    {x y : ℚ} (h : (thetaCurve θ (N * m ^ 2)).toAffine.Nonsingular x y) :
    ∃ h' : (thetaCurve θ N).toAffine.Nonsingular (x / (m : ℚ) ^ 2) (y / (m : ℚ) ^ 3),
      thetaCurveScaleAddEquiv θ N hm (.some x y h) =
        .some (x / (m : ℚ) ^ 2) (y / (m : ℚ) ^ 3) h' := by
  have heq := scaleVariableChange_smul θ N hm
  rw [thetaCurveScaleAddEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply,
    WeierstrassCurve.Affine.Point.cast_some heq.symm,
    WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
    WeierstrassCurve.Affine.Point.equivVariableChange_some]
  have hx : ((scaleVariableChange m hm).u : ℚ) ^ 2 * x + (scaleVariableChange m hm).r =
      x / (m : ℚ) ^ 2 := by simp [scaleVariableChange, div_eq_inv_mul, mul_comm]
  have hy : ((scaleVariableChange m hm).u : ℚ) ^ 3 * y +
      ((scaleVariableChange m hm).u : ℚ) ^ 2 * (scaleVariableChange m hm).s * x +
      (scaleVariableChange m hm).t = y / (m : ℚ) ^ 3 := by
    simp [scaleVariableChange, div_eq_inv_mul, mul_comm]
  refine ⟨by rw [← hx, ← hy]; exact (WeierstrassCurve.Affine.variableChange_nonsingular
      (thetaCurve θ N) (scaleVariableChange m hm) x y).mpr (heq.symm ▸ h), ?_⟩
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx, hy⟩

/-- Inverse action of `thetaCurveScaleAddEquiv` on affine points. -/
theorem thetaCurveScaleAddEquiv_symm_some (θ : RationalCosineAngle) (N : ℕ) {m : ℕ}
    (hm : 0 < m) {x y : ℚ} (h : (thetaCurve θ N).toAffine.Nonsingular x y) :
    ∃ h' : (thetaCurve θ (N * m ^ 2)).toAffine.Nonsingular
        ((m : ℚ) ^ 2 * x) ((m : ℚ) ^ 3 * y),
      (thetaCurveScaleAddEquiv θ N hm).symm (.some x y h) =
        .some ((m : ℚ) ^ 2 * x) ((m : ℚ) ^ 3 * y) h' := by
  have heq := scaleVariableChange_smul θ N hm
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hx : ((scaleVariableChange m hm).u : ℚ) ^ 2 * ((m : ℚ) ^ 2 * x) +
      (scaleVariableChange m hm).r = x := by
    simp [scaleVariableChange]; field_simp
  have hy : ((scaleVariableChange m hm).u : ℚ) ^ 3 * ((m : ℚ) ^ 3 * y) +
      ((scaleVariableChange m hm).u : ℚ) ^ 2 * (scaleVariableChange m hm).s * ((m : ℚ) ^ 2 * x) +
      (scaleVariableChange m hm).t = y := by
    simp [scaleVariableChange]; field_simp
  have hns : (thetaCurve θ (N * m ^ 2)).toAffine.Nonsingular
      ((m : ℚ) ^ 2 * x) ((m : ℚ) ^ 3 * y) := by
    rw [← heq, ← WeierstrassCurve.Affine.variableChange_nonsingular
      (thetaCurve θ N) (scaleVariableChange m hm)]
    rw [hx, hy]; exact h
  refine ⟨hns, ?_⟩
  rw [AddEquiv.symm_apply_eq]
  obtain ⟨_, hmap⟩ := thetaCurveScaleAddEquiv_some θ N hm hns
  rw [hmap, WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨by field_simp, by field_simp⟩

end ThetaCurve

/-! ### Complete $2$-torsion classification -/

section TwoTorsion

/-- The $2$-torsion point `(0, 0)` on `thetaCurve θ N` for `0 < N`. -/
@[expose]
def ptZero (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    (thetaCurve θ N).toAffine.Point :=
  .some 0 0 (thetaCurve_nonsingular_of_equation hN ((thetaCurve_equation_factored_iff θ N 0 0).mpr
    (by ring)))

/-- The $2$-torsion point `(-(r + s) * N, 0)` on `thetaCurve θ N` for `0 < N`. -/
@[expose]
def ptNeg (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    (thetaCurve θ N).toAffine.Point :=
  .some (-(((θ.r : ℚ) + θ.s) * N)) 0
    (thetaCurve_nonsingular_of_equation hN ((thetaCurve_equation_factored_iff θ N _ 0).mpr
      (by ring)))

/-- The $2$-torsion point `((r - s) * N, 0)` on `thetaCurve θ N` for `0 < N`. -/
@[expose]
def ptPos (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    (thetaCurve θ N).toAffine.Point :=
  .some (((θ.r : ℚ) - θ.s) * N) 0
    (thetaCurve_nonsingular_of_equation hN ((thetaCurve_equation_factored_iff θ N _ 0).mpr
      (by ring)))

/-- Coordinate characterization of `ptZero`. -/
theorem ptZero_eq (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N)
    (h : (thetaCurve θ N).toAffine.Nonsingular 0 0) :
    ptZero θ N hN = .some 0 0 h := rfl

/-- Coordinate characterization of `ptNeg`. -/
theorem ptNeg_eq (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N)
    (h : (thetaCurve θ N).toAffine.Nonsingular (-(((θ.r : ℚ) + θ.s) * N)) 0) :
    ptNeg θ N hN = .some (-(((θ.r : ℚ) + θ.s) * N)) 0 h := rfl

/-- Coordinate characterization of `ptPos`. -/
theorem ptPos_eq (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N)
    (h : (thetaCurve θ N).toAffine.Nonsingular (((θ.r : ℚ) - θ.s) * N) 0) :
    ptPos θ N hN = .some (((θ.r : ℚ) - θ.s) * N) 0 h := rfl

@[simp] theorem ptZero_ne_zero (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptZero θ N hN ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
@[simp] theorem ptNeg_ne_zero (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptNeg θ N hN ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
@[simp] theorem ptPos_ne_zero (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptPos θ N hN ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _

@[simp]
theorem ptZero_ne_ptNeg (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptZero θ N hN ≠ ptNeg θ N hN := by
  intro h; simp only [ptZero, ptNeg, WeierstrassCurve.Affine.Point.some.injEq] at h
  have hN0 : (0 : ℚ) < N := by exact_mod_cast hN
  linarith [mul_pos θ.r_add_s_rat_pos hN0, h.1]

@[simp]
theorem ptZero_ne_ptPos (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptZero θ N hN ≠ ptPos θ N hN := by
  intro h; simp only [ptZero, ptPos, WeierstrassCurve.Affine.Point.some.injEq] at h
  have hN0 : (0 : ℚ) < N := by exact_mod_cast hN
  linarith [mul_pos θ.r_sub_s_rat_pos hN0, h.1]

@[simp]
theorem ptNeg_ne_ptPos (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptNeg θ N hN ≠ ptPos θ N hN := by
  intro h; simp only [ptNeg, ptPos, WeierstrassCurve.Affine.Point.some.injEq] at h
  have hN0 : (0 : ℚ) < N := by exact_mod_cast hN
  linarith [mul_pos θ.r_add_s_rat_pos hN0, mul_pos θ.r_sub_s_rat_pos hN0, h.1]

@[simp] theorem ptZero_add_self (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptZero θ N hN + ptZero θ N hN = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp)
@[simp] theorem ptNeg_add_self (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptNeg θ N hN + ptNeg θ N hN = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp)
@[simp] theorem ptPos_add_self (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptPos θ N hN + ptPos θ N hN = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp)

@[simp]
theorem ptZero_add_ptPos (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptZero θ N hN + ptPos θ N hN = ptNeg θ N hN := by
  have hx : (0 : ℚ) ≠ ((θ.r : ℚ) - θ.s) * N := by
    have hN0 : (0 : ℚ) < N := by exact_mod_cast hN
    exact ne_of_lt (mul_pos θ.r_sub_s_rat_pos hN0)
  rw [ptZero, ptPos, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  simp only [ptNeg, WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨by simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx]; ring,
    by simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.slope_of_X_ne hx]⟩

@[simp]
theorem ptZero_add_ptNeg (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptZero θ N hN + ptNeg θ N hN = ptPos θ N hN := by
  rw [← ptZero_add_ptPos, ← add_assoc, ptZero_add_self, zero_add]

@[simp]
theorem ptNeg_add_ptPos (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ptNeg θ N hN + ptPos θ N hN = ptZero θ N hN := by
  rw [← ptZero_add_ptPos, add_assoc, ptPos_add_self, add_zero]

/-- Complete classification of $2$-torsion points on `thetaCurve θ N` for `0 < N`. -/
theorem two_nsmul_eq_zero_iff (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N)
    (P : (thetaCurve θ N).toAffine.Point) :
    (2 : ℕ) • P = 0 ↔
      P = 0 ∨ P = ptZero θ N hN ∨ P = ptNeg θ N hN ∨ P = ptPos θ N hN := by
  rw [two_nsmul]
  cases P with
  | zero => simp [← WeierstrassCurve.Affine.Point.zero_def]
  | some x y h =>
    constructor
    · intro hP
      have hy : y = 0 := by
        by_contra hy0
        obtain ⟨_, hadd⟩ := thetaCurve_add_self_of_Y_ne h hy0
        rw [hadd] at hP
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hP
      subst hy
      have heq := (thetaCurve_equation_factored_iff θ N x 0).mp h.1
      have hprod : x * (x + (θ.r + θ.s) * N) * (x - (θ.r - θ.s) * N) = 0 := by
        linear_combination -heq
      rcases mul_eq_zero.mp hprod with h01 | h2
      · rcases mul_eq_zero.mp h01 with rfl | h1
        · exact Or.inr (Or.inl (by simp [ptZero]))
        · exact Or.inr (Or.inr (Or.inl (by
            simp only [ptNeg, WeierstrassCurve.Affine.Point.some.injEq, and_true]
            linear_combination h1)))
      · exact Or.inr (Or.inr (Or.inr (by
          simp only [ptPos, WeierstrassCurve.Affine.Point.some.injEq, and_true]
          linear_combination h2)))
    · rintro (h0 | h0 | h0 | h0)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
      · rw [h0, ptZero_add_self]
      · rw [h0, ptNeg_add_self]
      · rw [h0, ptPos_add_self]

private def zmodTwoHom {G : Type*} [AddCommGroup G] (g : G) (hg : g + g = 0) : ZMod 2 →+ G where
  toFun a := if a = 0 then 0 else g
  map_zero' := by simp
  map_add' a b := by
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [h11, hg]

private lemma mem_torsionBy_two_iff {G : Type*} [AddCommGroup G] (x : G) :
    x ∈ AddSubgroup.torsionBy G (2 : ℤ) ↔ (2 : ℕ) • x = 0 := by
  change x ∈ AddSubgroup.torsionBy G ((2 : ℕ) : ℤ) ↔ (2 : ℕ) • x = 0
  exact AddSubgroup.torsionBy.nsmul_iff

private def thetaCurveTwoTorsionHom (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ZMod 2 × ZMod 2 →+ AddSubgroup.torsionBy (thetaCurve θ N).toAffine.Point (2 : ℤ) :=
  (zmodTwoHom ⟨ptZero θ N hN, (mem_torsionBy_two_iff _).mpr
      (by rw [two_nsmul, ptZero_add_self])⟩
      (Subtype.ext (ptZero_add_self θ N hN))).coprod
    (zmodTwoHom ⟨ptPos θ N hN, (mem_torsionBy_two_iff _).mpr
        (by rw [two_nsmul, ptPos_add_self])⟩
      (Subtype.ext (ptPos_add_self θ N hN)))

private lemma thetaCurveTwoTorsionHom_bijective (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    Function.Bijective (thetaCurveTwoTorsionHom θ N hN) := by
  refine ⟨(injective_iff_map_eq_zero (thetaCurveTwoTorsionHom θ N hN)).mpr ?_, ?_⟩
  · rintro ⟨a, b⟩ h
    have hval : (thetaCurveTwoTorsionHom θ N hN (a, b)).1 = 0 := congrArg Subtype.val h
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
    · rfl
    · simp only [thetaCurveTwoTorsionHom, AddMonoidHom.coprod_apply, zmodTwoHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, ↓reduceIte, one_ne_zero, zero_add] at hval
      exact absurd hval (ptPos_ne_zero θ N hN)
    · simp only [thetaCurveTwoTorsionHom, AddMonoidHom.coprod_apply, zmodTwoHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_ne_zero, ↓reduceIte, add_zero] at hval
      exact absurd hval (ptZero_ne_zero θ N hN)
    · simp only [thetaCurveTwoTorsionHom, AddMonoidHom.coprod_apply, zmodTwoHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_ne_zero, ↓reduceIte,
        AddSubgroup.coe_add, ptZero_add_ptPos] at hval
      exact absurd hval (ptNeg_ne_zero θ N hN)
  · rintro ⟨Q, hQ⟩
    rw [mem_torsionBy_two_iff, two_nsmul_eq_zero_iff θ N hN] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨(1, 0), Subtype.ext (by simp [thetaCurveTwoTorsionHom, zmodTwoHom])⟩
    · exact ⟨(1, 1), Subtype.ext (by simp [thetaCurveTwoTorsionHom, zmodTwoHom])⟩
    · exact ⟨(0, 1), Subtype.ext (by simp [thetaCurveTwoTorsionHom, zmodTwoHom])⟩

/-- Explicit isomorphism identifying the $2$-torsion subgroup of `thetaCurve θ N` (`0 < N`)
with `ZMod 2 × ZMod 2`. -/
noncomputable def twoTorsionAddEquiv (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    AddSubgroup.torsionBy (thetaCurve θ N).toAffine.Point (2 : ℤ) ≃+ ZMod 2 × ZMod 2 :=
  (AddEquiv.ofBijective (thetaCurveTwoTorsionHom θ N hN)
    (thetaCurveTwoTorsionHom_bijective θ N hN)).symm

@[simp] theorem twoTorsionAddEquiv_symm_one_zero (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ((twoTorsionAddEquiv θ N hN).symm (1, 0)).1 = ptZero θ N hN := by
  simp [twoTorsionAddEquiv, thetaCurveTwoTorsionHom, zmodTwoHom]

@[simp] theorem twoTorsionAddEquiv_symm_zero_one (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ((twoTorsionAddEquiv θ N hN).symm (0, 1)).1 = ptPos θ N hN := by
  simp [twoTorsionAddEquiv, thetaCurveTwoTorsionHom, zmodTwoHom]

@[simp] theorem twoTorsionAddEquiv_symm_one_one (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ((twoTorsionAddEquiv θ N hN).symm (1, 1)).1 = ptNeg θ N hN := by
  simp [twoTorsionAddEquiv, thetaCurveTwoTorsionHom, zmodTwoHom]

end TwoTorsion

/-! ### Mazur's torsion constraint and Mordell–Weil splitting -/

section MazurAndMordellWeil

/-- By Mazur's torsion theorem and the full $2$-torsion subgroup `ZMod 2 × ZMod 2`, for `0 < N`
the rational torsion subgroup of `thetaCurve θ N` is isomorphic to `ZMod 2 × ZMod (2 * n)` for
some `n ∈ {1, 2, 3, 4}`. -/
theorem exists_torsion_addEquiv_zmod_two_prod (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    ∃ n ∈ ({1, 2, 3, 4} : Finset ℕ),
      Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod (2 * n)) := by
  have : (thetaCurve θ N).IsElliptic := isElliptic_thetaCurve θ hN
  have hM := PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion (thetaCurve θ N)
  have hnot_cyc : ¬ IsAddCyclic (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point) := by
    intro hcyc
    have h2 := TauCeti.AlgebraicGeometry.AbelianVariety.IsAddCyclic.isAddLCyclic hcyc 2
    let f : ZMod 2 × ZMod 2 →+ AddCommGroup.torsion (thetaCurve θ N).toAffine.Point :=
      { toFun := fun p ↦ ⟨((twoTorsionAddEquiv θ N hN).symm p).1,
          isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide,
            (mem_torsionBy_two_iff _).mp ((twoTorsionAddEquiv θ N hN).symm p).2⟩⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun p q ↦ Subtype.ext (by simp) }
    have hf : Function.Injective f := fun p q hpq ↦ by
      have hval : ((twoTorsionAddEquiv θ N hN).symm p).1 =
          ((twoTorsionAddEquiv θ N hN).symm q).1 :=
        congrArg (fun x : AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ↦ x.1) hpq
      exact (twoTorsionAddEquiv θ N hN).symm.injective (Subtype.ext hval)
    exact TauCeti.AlgebraicGeometry.AbelianVariety.not_isAddLCyclic_two_zmod_two_prod
      (h2.of_injective f hf)
  obtain ⟨n, hn, heq⟩ :=
    (TauCeti.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup.not_isAddCyclic_iff hM).mp
      hnot_cyc
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.mazurBicyclicHalves_def] at hn
  exact ⟨n, hn, heq⟩

/-- Mordell–Weil splitting for `thetaCurve θ N` (`0 < N`): the group of rational points is
additively isomorphic to `(Fin r → ℤ) × T_N^θ(ℚ)`, where
`r = Module.finrank ℤ (thetaCurve θ N).toAffine.Point`. -/
theorem thetaCurve_mordellWeil_addEquiv (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    Nonempty ((thetaCurve θ N).toAffine.Point ≃+
      (Fin (Module.finrank ℤ (thetaCurve θ N).toAffine.Point) → ℤ) ×
        AddCommGroup.torsion (thetaCurve θ N).toAffine.Point) := by
  have : (thetaCurve θ N).IsElliptic := isElliptic_thetaCurve θ hN
  exact TauCeti.AlgebraicGeometry.AbelianVariety.nonempty_addEquiv_fin_finrank_prod_torsion_point
    (thetaCurve θ N)

/-- For `0 < N`, `thetaCurve θ N` has a rational point of infinite order if and only if its
Mordell–Weil rank `Module.finrank ℤ (thetaCurve θ N).toAffine.Point` is strictly positive. -/
theorem exists_not_isOfFinAddOrder_iff_finrank_pos (θ : RationalCosineAngle) (N : ℕ)
    (hN : 0 < N) :
    (∃ P : (thetaCurve θ N).toAffine.Point, ¬ IsOfFinAddOrder P) ↔
      0 < Module.finrank ℤ (thetaCurve θ N).toAffine.Point := by
  obtain ⟨e⟩ := thetaCurve_mordellWeil_addEquiv θ N hN
  constructor
  · rintro ⟨P, hP⟩
    by_contra hle
    have hr0 : Module.finrank ℤ (thetaCurve θ N).toAffine.Point = 0 := by omega
    let v := (e P).1
    let t := (e P).2
    have hv0 : v = 0 := by
      funext i
      exact Fin.elim0 (hr0 ▸ i)
    obtain ⟨m, hm_pos, hm_t⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t.2
    have hm_t' : m • t = 0 := Subtype.ext hm_t
    have hm_eP : m • e P = 0 := by
      apply Prod.ext
      · change m • v = 0; rw [hv0, smul_zero]
      · exact hm_t'
    have hm_P : m • P = 0 := e.injective (by rw [map_nsmul, map_zero]; exact hm_eP)
    exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm_pos, hm_P⟩)
  · intro hr_pos
    let v : Fin (Module.finrank ℤ (thetaCurve θ N).toAffine.Point) → ℤ := fun _ ↦ 1
    refine ⟨e.symm (v, 0), fun hfin ↦ ?_⟩
    obtain ⟨m, hm_pos, hm_eq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have hfst : m • v = 0 := by
      have hm' : m • (v, (0 : AddCommGroup.torsion (thetaCurve θ N).toAffine.Point)) = 0 := by
        simpa [map_nsmul] using congrArg e hm_eq
      exact congrArg Prod.fst hm'
    have h0 := congrFun hfst ⟨0, hr_pos⟩
    change (m : ℕ) • (1 : ℤ) = 0 at h0
    simp only [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h0
    omega

end MazurAndMordellWeil

end Papers.arxiv_2012_13451
