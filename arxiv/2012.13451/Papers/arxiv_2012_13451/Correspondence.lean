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

public import Papers.arxiv_2012_13451.EllipticCurve

/-!
# Bijection Between Non-$2$-Torsion Rational Points and Rational $\theta$-Triples

This module formalizes the birational bijection between non-$2$-torsion points on
$E_N^\theta(\mathbb{Q})$ and rational $\theta$-triples for $N > 0$:

1. **Non-$2$-torsion points**: `NonTwoTorsionPoint` and its characterization
   `nonTwoTorsionPoint_iff_some_y_ne_zero` ($2 P \neq \infty \iff P = (x, y)$ with $y \neq 0$).
2. **Forward and inverse maps**: `phi` ($\phi(x,y) = (y/x,\, 2rxN/y,\, (x^2 + (r^2-s^2)N^2)/y)$)
   and `psi` ($\psi(a,b,c) = (r N w / b,\, 2 r^2 N^2 w / b^2)$ where $w = a + c - s b / r$), with
   simplified coordinate form `psi_alt_simplified`.
3. **Bijection & sign properties**: `nonTwoTorsionEquivThetaTriple`, positivity of `psi` on
   rational $\theta$-triangles (`psi_pos_of_isThetaTriangle`), and negation compatibility
   (`psi_neg_triple`, `phi_neg`).

## Main declarations

* `Papers.arxiv_2012_13451.NonTwoTorsionPoint`,
  `Papers.arxiv_2012_13451.nonTwoTorsionPoint_iff_some_y_ne_zero`
* `Papers.arxiv_2012_13451.phi`, `Papers.arxiv_2012_13451.phi_some_a`,
  `Papers.arxiv_2012_13451.phi_some_b`, `Papers.arxiv_2012_13451.phi_some_c`
* `Papers.arxiv_2012_13451.psi`, `Papers.arxiv_2012_13451.psi_eq`,
  `Papers.arxiv_2012_13451.psi_alt`, `Papers.arxiv_2012_13451.psi_alt_simplified`
* `Papers.arxiv_2012_13451.nonTwoTorsionEquivThetaTriple`,
  `Papers.arxiv_2012_13451.psi_pos_of_isThetaTriangle`,
  `Papers.arxiv_2012_13451.psi_neg_triple`, `Papers.arxiv_2012_13451.phi_neg`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  `ell-cong`, `tran2`, `tran1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### Bijection between non-$2$-torsion points and rational $\theta$-triples -/

section Correspondence

/-- Rational points `P` on `thetaCurve θ N` with `(2 : ℕ) • P ≠ 0`. -/
abbrev NonTwoTorsionPoint (θ : RationalCosineAngle) (N : ℕ) : Type :=
  {P : (thetaCurve θ N).toAffine.Point // (2 : ℕ) • P ≠ 0}

/-- A rational point on `thetaCurve θ N` satisfies `(2 : ℕ) • P ≠ 0` if and only if it is an
affine point `(x, y)` with `y ≠ 0`. -/
theorem nonTwoTorsionPoint_iff_some_y_ne_zero {θ : RationalCosineAngle} {N : ℕ}
    (P : (thetaCurve θ N).toAffine.Point) :
    (2 : ℕ) • P ≠ 0 ↔
      ∃ x y : ℚ, ∃ h : (thetaCurve θ N).toAffine.Nonsingular x y, P = .some x y h ∧ y ≠ 0 := by
  rw [two_nsmul]
  cases P with
  | zero => simp [← WeierstrassCurve.Affine.Point.zero_def]
  | some x y h =>
    constructor
    · intro hP
      refine ⟨x, y, h, rfl, fun hy ↦ ?_⟩
      subst hy; exact hP (WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp))
    · rintro ⟨x', y', h', hsome, hy'⟩
      rw [WeierstrassCurve.Affine.Point.some.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      obtain ⟨_, hadd⟩ := thetaCurve_add_self_of_Y_ne h hy'
      rw [hadd]
      exact WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma some_x_ne_zero_of_y_ne_zero {θ : RationalCosineAngle} {N : ℕ} {x y : ℚ}
    (h : (thetaCurve θ N).toAffine.Equation x y) (hy : y ≠ 0) : x ≠ 0 := by
  intro hx; subst hx; rw [thetaCurve_equation_factored_iff] at h
  exact hy (sq_eq_zero_iff.mp (by linear_combination h))

private lemma y_ne_zero_of_nonTwoTorsion {θ : RationalCosineAngle} {N : ℕ}
    {x y : ℚ} {h : (thetaCurve θ N).toAffine.Nonsingular x y}
    (hP : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y h ≠ 0) : y ≠ 0 := by
  obtain ⟨x', y', h', hsome, hy'⟩ := (nonTwoTorsionPoint_iff_some_y_ne_zero _).mp hP
  rw [WeierstrassCurve.Affine.Point.some.injEq] at hsome
  exact hsome.2 ▸ hy'

/-- Map `φ` sending a non-$2$-torsion rational point `(x, y)` on `thetaCurve θ N` to the
rational `θ`-triple `(y / x, 2 * r * x * N / y, (x ^ 2 + (r ^ 2 - s ^ 2) * N ^ 2) / y)`. -/
def phi (θ : RationalCosineAngle) (N : ℕ) (P : NonTwoTorsionPoint θ N) :
    ThetaTriple θ N :=
  match hP : P.1 with
  | .zero => False.elim (P.2 (by rw [← WeierstrassCurve.Affine.Point.zero_def] at hP; simp [hP]))
  | .some x y h =>
    have hy : y ≠ 0 := y_ne_zero_of_nonTwoTorsion (hP ▸ P.2)
    have hx : x ≠ 0 := some_x_ne_zero_of_y_ne_zero h.1 hy
    have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
    { a := y / x
      b := 2 * θ.r * x * N / y
      c := (x ^ 2 + ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2) / y
      prop := by
        have heq := (thetaCurve_equation_iff θ N x y).mp h.1
        have hmul :
            y ^ 4 + 4 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 * x ^ 4 - 4 * θ.s * N * x ^ 2 * y ^ 2 =
              x ^ 2 * (x ^ 2 + ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2) ^ 2 := by
          linear_combination
            (y ^ 2 + x ^ 3 - 2 * θ.s * N * x ^ 2 -
              ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2 * x) * heq
        rw [isThetaTriple_iff]
        exact ⟨by field_simp; linear_combination hmul, by field_simp⟩ }

@[simp]
theorem phi_some_a {θ : RationalCosineAngle} {N : ℕ} {x y : ℚ}
    {hns : (thetaCurve θ N).toAffine.Nonsingular x y}
    (hP : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns ≠ 0) :
    (phi θ N ⟨.some x y hns, hP⟩).a = y / x := by rw [phi]

@[simp]
theorem phi_some_b {θ : RationalCosineAngle} {N : ℕ} {x y : ℚ}
    {hns : (thetaCurve θ N).toAffine.Nonsingular x y}
    (hP : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns ≠ 0) :
    (phi θ N ⟨.some x y hns, hP⟩).b = 2 * θ.r * x * N / y := by rw [phi]

@[simp]
theorem phi_some_c {θ : RationalCosineAngle} {N : ℕ} {x y : ℚ}
    {hns : (thetaCurve θ N).toAffine.Nonsingular x y}
    (hP : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns ≠ 0) :
    (phi θ N ⟨.some x y hns, hP⟩).c =
      (x ^ 2 + ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2) / y := by rw [phi]

private lemma triple_factor_ne_zero {θ : RationalCosineAngle} {N : ℕ}
    (T : ThetaTriple θ N) (hN : 0 < N) :
    T.a + T.c - (θ.s : ℚ) * T.b / θ.r ≠ 0 := by
  obtain ⟨_, hb, _⟩ := isThetaTriple_ne_zero hN T.prop
  have h1 := T.prop.1
  have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  have hrs : (θ.r : ℚ) ^ 2 - (θ.s : ℚ) ^ 2 ≠ 0 := θ.r_sq_sub_s_sq_rat_ne_zero
  intro hw
  have hc_eq : T.c = (θ.s : ℚ) * T.b / θ.r - T.a := by linarith
  rw [hc_eq] at h1
  have hzero : ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * T.b ^ 2 = 0 := by
    field_simp at h1 ⊢; linear_combination h1
  rcases mul_eq_zero.mp hzero with hleft | hb2
  · exact div_ne_zero hrs (pow_ne_zero 2 hr) hleft
  · exact hb (sq_eq_zero_iff.mp hb2)

private lemma psi_coords_eq {θ : RationalCosineAngle} {N : ℕ}
    (T : ThetaTriple θ N) (hN : 0 < N) :
    let w := T.a + T.c - (θ.s : ℚ) * T.b / θ.r
    (θ.r : ℚ) * N * w / T.b = T.a * w / 2 ∧
      2 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 * w / T.b ^ 2 = T.a ^ 2 * w / 2 := by
  obtain ⟨_, hb, _⟩ := isThetaTriple_ne_zero hN T.prop
  have h2' : (θ.r : ℚ) * N = T.a * T.b / 2 := by linarith [T.prop.2]
  refine ⟨by rw [h2']; field_simp, ?_⟩
  rw [show 2 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 * (T.a + T.c - ↑θ.s * T.b / ↑θ.r) / T.b ^ 2 =
    2 * ((θ.r : ℚ) * N) ^ 2 * (T.a + T.c - ↑θ.s * T.b / ↑θ.r) / T.b ^ 2 by ring, h2']
  field_simp

private lemma psi_equation {θ : RationalCosineAngle} {N : ℕ}
    (T : ThetaTriple θ N) (hN : 0 < N) :
    let w := T.a + T.c - (θ.s : ℚ) * T.b / θ.r
    let x := (θ.r : ℚ) * N * w / T.b
    let y := 2 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 * w / T.b ^ 2
    (thetaCurve θ N).toAffine.Equation x y := by
  dsimp only
  obtain ⟨hx_alt, hy_alt⟩ := psi_coords_eq T hN
  rw [thetaCurve_equation_iff, hx_alt, hy_alt]
  rcases T.prop with ⟨h1, h2⟩
  have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  set σ : ℚ := (θ.s : ℚ) / θ.r
  set w : ℚ := T.a + T.c - σ * T.b
  have hw_eq : T.a + T.c - (θ.s : ℚ) * T.b / θ.r = w := by dsimp [w, σ]; ring
  rw [hw_eq]
  have h1' : T.a ^ 2 + T.b ^ 2 - 2 * σ * T.a * T.b = T.c ^ 2 := by
    dsimp [σ]; linear_combination h1
  have hrN : (θ.r : ℚ) * N = T.a * T.b / 2 := by linarith
  have h2sN : 2 * (θ.s : ℚ) * N = σ * T.a * T.b := by
    calc 2 * (θ.s : ℚ) * N = 2 * σ * ((θ.r : ℚ) * N) := by dsimp [σ]; field_simp
      _ = σ * T.a * T.b := by rw [hrN]; ring
  have hrsN : ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2 = (1 - σ ^ 2) * (T.a * T.b / 2) ^ 2 := by
    calc ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2
        = (1 - σ ^ 2) * ((θ.r : ℚ) * N) ^ 2 := by dsimp [σ]; field_simp
      _ = (1 - σ ^ 2) * (T.a * T.b / 2) ^ 2 := by rw [hrN]
  rw [h2sN, hrsN]
  linear_combination (T.a * w / 2) * (T.a ^ 2 / 4 * h1')

/-- Map `ψ` sending a rational `θ`-triple `(a, b, c)` for `N` (`0 < N`) to the
non-$2$-torsion rational point `(r * N * w / b, 2 * r ^ 2 * N ^ 2 * w / b ^ 2)` on
`thetaCurve θ N`, where `w = a + c - s * b / r`. -/
def psi (θ : RationalCosineAngle) (N : ℕ) (T : ThetaTriple θ N) (hN : 0 < N) :
    NonTwoTorsionPoint θ N :=
  let w := T.a + T.c - (θ.s : ℚ) * T.b / θ.r
  let x := (θ.r : ℚ) * N * w / T.b
  let y := 2 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 * w / T.b ^ 2
  have hns : (thetaCurve θ N).toAffine.Nonsingular x y :=
    thetaCurve_nonsingular_of_equation hN (psi_equation T hN)
  have hy : y ≠ 0 := by
    have ha : T.a ≠ 0 := (isThetaTriple_ne_zero hN T.prop).1
    have hw : w ≠ 0 := triple_factor_ne_zero T hN
    dsimp only [y]
    rw [(psi_coords_eq T hN).2]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hw) (by norm_num)
  ⟨.some x y hns, (nonTwoTorsionPoint_iff_some_y_ne_zero _).mpr ⟨x, y, hns, rfl, hy⟩⟩

/-- Coordinate formula for `psi` matching `(r * N * w / b, 2 * r ^ 2 * N ^ 2 * w / b ^ 2)`. -/
theorem psi_eq (θ : RationalCosineAngle) (N : ℕ) (T : ThetaTriple θ N) (hN : 0 < N) :
    let w := T.a + T.c - (θ.s : ℚ) * T.b / θ.r
    let x := (θ.r : ℚ) * N * w / T.b
    let y := 2 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 * w / T.b ^ 2
    ∃ h : (thetaCurve θ N).toAffine.Nonsingular x y,
      (psi θ N T hN).1 = .some x y h := by
  dsimp only; rw [psi]; exact ⟨_, rfl⟩

/-- Alternative coordinate formula for `psi` using `a / 2 = r * N / b`:
`(a * (a + c - s * b / r) / 2, a ^ 2 * (a + c - s * b / r) / 2)`. -/
theorem psi_alt (θ : RationalCosineAngle) (N : ℕ) (T : ThetaTriple θ N) (hN : 0 < N) :
    let w := T.a + T.c - (θ.s : ℚ) * T.b / θ.r
    let x := T.a * w / 2
    let y := T.a ^ 2 * w / 2
    ∃ h : (thetaCurve θ N).toAffine.Nonsingular x y,
      (psi θ N T hN).1 = .some x y h := by
  dsimp only
  obtain ⟨hx_alt, hy_alt⟩ := psi_coords_eq T hN
  obtain ⟨h, hsome⟩ := psi_eq θ N T hN
  refine ⟨by rw [← hx_alt, ← hy_alt]; exact h, ?_⟩
  rw [hsome, WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx_alt, hy_alt⟩

/-- Simplified coordinate formula for `psi` matching
`(a * (a + c) / 2 - s * N, a * (a * (a + c) / 2 - s * N))`, with both coordinates nonzero. -/
theorem psi_alt_simplified {θ : RationalCosineAngle} {N : ℕ}
    (T : ThetaTriple θ N) (hN : 0 < N) :
    let x₀ := T.a * (T.a + T.c) / 2 - θ.s * N
    let y₀ := T.a * x₀
    ∃ h₀ : (thetaCurve θ N).toAffine.Nonsingular x₀ y₀,
      (psi θ N T hN).1 = .some x₀ y₀ h₀ ∧ x₀ ≠ 0 ∧ y₀ ≠ 0 := by
  intro x₀ y₀
  have h2 := ((isThetaTriple_iff θ N T.a T.b T.c).mp T.prop).2
  have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  obtain ⟨hns, hsome⟩ := psi_alt θ N T hN
  have hx_eq : T.a * (T.a + T.c - (θ.s : ℚ) * T.b / θ.r) / 2 = x₀ := by
    have hab : T.a * ((θ.s : ℚ) * T.b / θ.r) / 2 = θ.s * N := by
      calc T.a * ((θ.s : ℚ) * T.b / θ.r) / 2
          = (θ.s : ℚ) * (T.a * T.b) / (2 * θ.r) := by ring
        _ = (θ.s : ℚ) * (2 * θ.r * N) / (2 * θ.r) := by rw [h2]
        _ = θ.s * N := by field_simp
    rw [show T.a * (T.a + T.c - (θ.s : ℚ) * T.b / θ.r) / 2 =
      T.a * (T.a + T.c) / 2 - T.a * ((θ.s : ℚ) * T.b / θ.r) / 2 by ring, hab]
  have hy_eq : T.a ^ 2 * (T.a + T.c - (θ.s : ℚ) * T.b / θ.r) / 2 = y₀ := by
    dsimp only [y₀]; rw [← hx_eq]; ring
  have hns' : (thetaCurve θ N).toAffine.Nonsingular x₀ y₀ := hx_eq ▸ hy_eq ▸ hns
  have hsome' : (psi θ N T hN).1 = .some x₀ y₀ hns' := by
    rw [hsome, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx_eq, hy_eq⟩
  obtain ⟨x', y', _, hsome2, hy'⟩ :=
    (nonTwoTorsionPoint_iff_some_y_ne_zero (psi θ N T hN).1).mp (psi θ N T hN).2
  rw [hsome', WeierstrassCurve.Affine.Point.some.injEq] at hsome2
  have hy₀ : y₀ ≠ 0 := hsome2.2.symm ▸ hy'
  have hx₀ : x₀ ≠ 0 := right_ne_zero_of_mul (by dsimp only [y₀] at hy₀; exact hy₀)
  exact ⟨hns', hsome', hx₀, hy₀⟩

/-- Explicit bijection between non-$2$-torsion rational points on `thetaCurve θ N` (`0 < N`) and
rational `θ`-triples `ThetaTriple θ N`. -/
def nonTwoTorsionEquivThetaTriple (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N) :
    NonTwoTorsionPoint θ N ≃ ThetaTriple θ N where
  toFun P := phi θ N P
  invFun T := psi θ N T hN
  left_inv P := by
    rcases P with ⟨P, hP⟩
    obtain ⟨x, y, hns, rfl, hy⟩ := (nonTwoTorsionPoint_iff_some_y_ne_zero P).mp hP
    have hx : x ≠ 0 := some_x_ne_zero_of_y_ne_zero hns.1 hy
    have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
    have heq := (thetaCurve_equation_iff θ N x y).mp hns.1
    set T := phi θ N ⟨.some x y hns, hP⟩
    obtain ⟨h', hsome⟩ := psi_alt θ N T hN
    apply Subtype.ext
    rw [hsome, WeierstrassCurve.Affine.Point.some.injEq]
    have hw : T.a + T.c - (θ.s : ℚ) * T.b / θ.r = 2 * x ^ 2 / y := by
      simp only [T, phi_some_a, phi_some_b, phi_some_c]
      field_simp; linear_combination heq
    refine ⟨?_, ?_⟩
    · rw [show T.a * (T.a + T.c - (θ.s : ℚ) * T.b / θ.r) / 2 = T.a * (2 * x ^ 2 / y) / 2 by
        rw [hw]]
      simp only [T, phi_some_a]; field_simp
    · rw [show T.a ^ 2 * (T.a + T.c - (θ.s : ℚ) * T.b / θ.r) / 2 =
        T.a ^ 2 * (2 * x ^ 2 / y) / 2 by rw [hw]]
      simp only [T, phi_some_a]; field_simp
  right_inv T := by
    dsimp only
    obtain ⟨ha, _, _⟩ := isThetaTriple_ne_zero hN T.prop
    have hw : T.a + T.c - (θ.s : ℚ) * T.b / θ.r ≠ 0 := triple_factor_ne_zero T hN
    obtain ⟨hns, hsome⟩ := psi_alt θ N T hN
    have hP2 : (2 : ℕ) • WeierstrassCurve.Affine.Point.some
        (T.a * (T.a + T.c - (θ.s : ℚ) * T.b / θ.r) / 2)
        (T.a ^ 2 * (T.a + T.c - (θ.s : ℚ) * T.b / θ.r) / 2) hns ≠ 0 := by
      rw [← hsome]; exact (psi θ N T hN).2
    have hphi : phi θ N (psi θ N T hN) = phi θ N ⟨.some _ _ hns, hP2⟩ := by
      congr 1; exact Subtype.ext hsome
    rw [hphi]
    rcases T.prop with ⟨h1, h2⟩
    have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
    set σ : ℚ := (θ.s : ℚ) / θ.r
    have hw_sig : T.a + T.c - (θ.s : ℚ) * T.b / θ.r = T.a + T.c - σ * T.b := by
      dsimp [σ]; ring
    have hw' : T.a + T.c - σ * T.b ≠ 0 := hw_sig ▸ hw
    have hrN : (θ.r : ℚ) * N = T.a * T.b / 2 := by linarith
    ext
    · simp only [phi_some_a]; rw [hw_sig]; field_simp
    · simp only [phi_some_b]; rw [hw_sig]
      have hmul : 2 * (θ.r : ℚ) * (T.a * (T.a + T.c - σ * T.b) / 2) * N =
          T.a * ((θ.r : ℚ) * N) * (T.a + T.c - σ * T.b) := by ring
      rw [hmul, hrN]
      have hw'' : T.a + T.c - T.b * σ ≠ 0 := by rwa [mul_comm]
      field_simp [hw'']
    · simp only [phi_some_c]; rw [hw_sig]
      have hrsN : ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2 = (1 - σ ^ 2) * (T.a * T.b / 2) ^ 2 := by
        calc ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2
            = (1 - σ ^ 2) * ((θ.r : ℚ) * N) ^ 2 := by dsimp [σ]; field_simp
          _ = (1 - σ ^ 2) * (T.a * T.b / 2) ^ 2 := by rw [hrN]
      have h1' : T.a ^ 2 + T.b ^ 2 - 2 * σ * T.a * T.b = T.c ^ 2 := by
        dsimp [σ]; linear_combination h1
      rw [hrsN]; field_simp
      linear_combination h1'

@[simp]
theorem nonTwoTorsionEquivThetaTriple_apply (θ : RationalCosineAngle) (N : ℕ) (hN : 0 < N)
    (P : NonTwoTorsionPoint θ N) :
    nonTwoTorsionEquivThetaTriple θ N hN P = phi θ N P := by
  simp [nonTwoTorsionEquivThetaTriple]

@[simp]
theorem nonTwoTorsionEquivThetaTriple_symm_apply (θ : RationalCosineAngle) (N : ℕ)
    (hN : 0 < N) (T : ThetaTriple θ N) :
    (nonTwoTorsionEquivThetaTriple θ N hN).symm T = psi θ N T hN := by
  simp [nonTwoTorsionEquivThetaTriple]

/-- Every rational `θ`-triangle (`0 < a, b, c`) maps under `psi` to an affine point with
strictly positive coordinates `0 < x` and `0 < y`. -/
theorem psi_pos_of_isThetaTriangle {θ : RationalCosineAngle} {N : ℕ}
    (T : ThetaTriple θ N) (hN : 0 < N)
    (ha : 0 < T.a) (hb : 0 < T.b) (hc : 0 < T.c) :
    ∃ x y : ℚ, ∃ h : (thetaCurve θ N).toAffine.Nonsingular x y,
      (psi θ N T hN).1 = .some x y h ∧ 0 < x ∧ 0 < y := by
  have hw_pos : 0 < T.a + T.c - (θ.s : ℚ) * T.b / θ.r := by
    have hsr : (θ.s : ℚ) / θ.r < 1 := θ.s_div_r_lt_one
    have hsb : (θ.s : ℚ) * T.b / θ.r < T.b := by
      have hmul : (θ.s : ℚ) / θ.r * T.b < 1 * T.b := mul_lt_mul_of_pos_right hsr hb
      rw [div_mul_eq_mul_div] at hmul; linarith
    have hbc : T.b < T.a + T.c := by
      rcases le_or_gt T.b T.a with hba | hab
      · linarith
      · have hdiff : 0 < T.c ^ 2 - (T.b - T.a) ^ 2 := by
          rw [show T.c ^ 2 - (T.b - T.a) ^ 2 = 2 * (1 - (θ.s : ℚ) / θ.r) * (T.a * T.b) by
            linear_combination -T.prop.1]
          have h1sr : 0 < 1 - (θ.s : ℚ) / θ.r := sub_pos.mpr hsr
          positivity
        have hba_lt : T.b - T.a < T.c := by nlinarith [sub_pos.mp hdiff]
        linarith
    linarith
  obtain ⟨hns, hsome⟩ := psi_alt θ N T hN
  exact ⟨_, _, hns, hsome, by positivity, by positivity⟩

/-- Negating a rational `θ`-triple `T ↦ -T` corresponds under `psi` to point negation
`P ↦ -P` on `thetaCurve θ N`. -/
theorem psi_neg_triple (θ : RationalCosineAngle) (N : ℕ) (T : ThetaTriple θ N) (hN : 0 < N) :
    (psi θ N (-T) hN).1 = -(psi θ N T hN).1 := by
  obtain ⟨_, hs1⟩ := psi_alt θ N (-T) hN
  obtain ⟨_, hs2⟩ := psi_alt θ N T hN
  rw [hs1, hs2, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
  simp only [ThetaTriple.neg_a, ThetaTriple.neg_b, ThetaTriple.neg_c, thetaCurve_negY]
  exact ⟨by ring, by ring⟩

/-- Negating a non-$2$-torsion rational point `P ↦ -P` corresponds under `phi` to triple
negation `T ↦ -T`. -/
theorem phi_neg (θ : RationalCosineAngle) (N : ℕ) (P : NonTwoTorsionPoint θ N)
    (hneg : (2 : ℕ) • (-P.1) ≠ 0) :
    phi θ N ⟨-P.1, hneg⟩ = -(phi θ N P) := by
  rcases P with ⟨P, hP⟩
  obtain ⟨x, y, hns, rfl, _⟩ := (nonTwoTorsionPoint_iff_some_y_ne_zero P).mp hP
  have hneg' : -WeierstrassCurve.Affine.Point.some x y hns =
      WeierstrassCurve.Affine.Point.some x (-y) (by
        rw [← thetaCurve_negY θ N x y]
        exact (WeierstrassCurve.Affine.nonsingular_neg ..).mpr hns) := by
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, thetaCurve_negY θ N x y⟩
  have hsub : (⟨-WeierstrassCurve.Affine.Point.some x y hns, hneg⟩ : NonTwoTorsionPoint θ N) =
      ⟨WeierstrassCurve.Affine.Point.some x (-y) (by
        rw [← thetaCurve_negY θ N x y]
        exact (WeierstrassCurve.Affine.nonsingular_neg ..).mpr hns), by
        simpa [hneg'] using hneg⟩ := Subtype.ext hneg'
  rw [hsub]
  ext <;> simp <;> ring

end Correspondence

end Papers.arxiv_2012_13451
