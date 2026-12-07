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

public import Papers.arxiv_2012_13451.Correspondence

/-!
# Generalized Fermat Transformation and Duplication on $E_N^\theta(\mathbb{Q})$

This module formalizes the single-step generalized Fermat transformation on rational
$\theta$-triples and its correspondence with point doubling on $E_N^\theta(\mathbb{Q})$:

1. **Generalized Fermat transformation**: `fermatDenom`, `fermatStepRaw`, its simplified form
   `fermatStepRaw_eq_simplified`, preservation of `IsThetaTriple`, fixed-point characterization
   `fermatStepRaw_ne_self_iff`, equal-leg criterion `fermatStepRaw_eq_legs_iff`, and bundled
   `fermatStep`.
2. **Duplication correspondence**: `two_nsmul_psi_coords`, `psi_fermatStep` proving
   $[2] P_0 = -P_1$ together with explicit affine coordinates
   $(c_0^2 / 4, c_0 (b_0^2 - a_0^2) / 8)$ and tangent slope $(2 a_0 + c_0) / 2$, plus
   `two_nsmul_psi_xCoord_and_squares` covering both $b_0^2 - a_0^2 = 0$ and $b_0^2 - a_0^2 \neq 0$,
   and the concrete example `fermatStep_thetaTriplePiDivThreeSix`.

## Main declarations

* `Papers.arxiv_2012_13451.isThetaTriple_sq_sum`,
  `Papers.arxiv_2012_13451.isThetaTriple_denom_sq_eq`
* `Papers.arxiv_2012_13451.fermatDenom`, `Papers.arxiv_2012_13451.fermatDenom_sq_eq`,
  `Papers.arxiv_2012_13451.fermatStepRaw`,
  `Papers.arxiv_2012_13451.fermatStepRaw_eq_simplified`,
  `Papers.arxiv_2012_13451.fermatStepRaw_isThetaTriple`,
  `Papers.arxiv_2012_13451.fermatStepRaw_ne_self_iff`,
  `Papers.arxiv_2012_13451.fermatStepRaw_abs_isThetaTriangle`,
  `Papers.arxiv_2012_13451.fermatStepRaw_eq_legs_iff`,
  `Papers.arxiv_2012_13451.fermatStep`,
  `Papers.arxiv_2012_13451.fermatStep_ne_self_iff`,
  `Papers.arxiv_2012_13451.fermatStep_eq_legs_iff`
* `Papers.arxiv_2012_13451.two_nsmul_psi_coords`,
  `Papers.arxiv_2012_13451.psi_fermatStep`,
  `Papers.arxiv_2012_13451.two_nsmul_psi_xCoord_and_squares`,
  `Papers.arxiv_2012_13451.fermatStep_thetaTriplePiDivThreeSix`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  `fer1`, `eq3`, `eq4`, `eq4a`, `fer3`, `dup`.

## Formalization notes

* In `eq4a`, $d_0 := b_0^2 - a_0^2$ can be negative when $|a_0| > |b_0|$; the squared identity
  $d_0^2 = c_0^4 + 8 s N c_0^2 - 16 N^2 (r^2 - s^2)$ holds unconditionally
  (`isThetaTriple_denom_sq_eq`, `fermatDenom_sq_eq`).
* In the proof of `dup`, the displayed tangent slope writes
  $(3 x_0^4 + 4 s N x_0^2 - 4 N^2 (r^2 - s^2)) / (2 y_0)$ in place of the Weierstrass slope
  $(3 x_0^2 + 4 s N x_0 - (r^2 - s^2) N^2) / (2 y_0)$, which simplifies to
  $(2 a_0 + c_0) / 2$ (`psi_fermatStep`).
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### Generalized Fermat transformation -/

section GeneralizedFermat

/-- Eliminating `a * b = 2 * r * N` from the cosine identity yields
`a ^ 2 + b ^ 2 - 4 * s * N = c ^ 2`. -/
theorem isThetaTriple_sq_sum {θ : RationalCosineAngle} {N : ℕ} {a b c : ℚ}
    (h : IsThetaTriple θ N a b c) :
    a ^ 2 + b ^ 2 - 4 * θ.s * N = c ^ 2 := by
  obtain ⟨h1, h2⟩ := (isThetaTriple_iff θ N a b c).mp h
  have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  have hs : 2 * (θ.s : ℚ) / θ.r * a * b = 4 * θ.s * N := by
    calc 2 * (θ.s : ℚ) / θ.r * a * b
        = 2 * (θ.s : ℚ) / θ.r * (a * b) := by ring
      _ = 2 * (θ.s : ℚ) / θ.r * (2 * θ.r * N) := by rw [h2]
      _ = 4 * θ.s * N := by field_simp; ring
  linarith

/-- Squared denominator identity for any rational `θ`-triple `(a₀, b₀, c₀)`:
`(b₀ ^ 2 - a₀ ^ 2) ^ 2 = c₀ ^ 4 + 8 * s * N * c₀ ^ 2 - 16 * N ^ 2 * (r ^ 2 - s ^ 2)`. -/
theorem isThetaTriple_denom_sq_eq {θ : RationalCosineAngle} {N : ℕ} {a₀ b₀ c₀ : ℚ}
    (h : IsThetaTriple θ N a₀ b₀ c₀) :
    (b₀ ^ 2 - a₀ ^ 2) ^ 2 =
      c₀ ^ 4 + 8 * θ.s * N * c₀ ^ 2 - 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) := by
  have h1' := isThetaTriple_sq_sum h
  have h2 := ((isThetaTriple_iff θ N a₀ b₀ c₀).mp h).2
  linear_combination (a₀ ^ 2 + b₀ ^ 2 + c₀ ^ 2 + 4 * θ.s * N) * h1' -
    4 * (a₀ * b₀ + 2 * θ.r * N) * h2

/-- The denominator factor `d = b ^ 2 - a ^ 2` of the generalized Fermat transformation on a
rational `θ`-triple `T`. -/
@[expose]
def fermatDenom {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) : ℚ :=
  T.b ^ 2 - T.a ^ 2

/-- Unfolded formula for `fermatDenom`. -/
theorem fermatDenom_def {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) :
    fermatDenom T = T.b ^ 2 - T.a ^ 2 := rfl

/-- For every rational `θ`-triple `T`, `fermatDenom T ^ 2` equals
`T.c ^ 4 + 8 * s * N * T.c ^ 2 - 16 * N ^ 2 * (r ^ 2 - s ^ 2)`. -/
theorem fermatDenom_sq_eq {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) :
    fermatDenom T ^ 2 =
      T.c ^ 4 + 8 * θ.s * N * T.c ^ 2 - 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) := by
  rw [fermatDenom_def]
  exact isThetaTriple_denom_sq_eq T.prop

/-- Raw rational transformation `(a₀, b₀, c₀) ↦ (a₁, b₁, c₁)` generalizing Fermat's right-triangle
transformation to an angle `θ` with rational cosine `s / r`. -/
@[expose]
def fermatStepRaw (θ : RationalCosineAngle) (a₀ b₀ c₀ : ℚ) : ℚ × ℚ × ℚ :=
  ((c₀ ^ 4 - 4 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * a₀ ^ 2 * b₀ ^ 2 +
      4 * (θ.s : ℚ) / θ.r * a₀ * b₀ * c₀ ^ 2) / (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2)),
   4 * c₀ ^ 2 * a₀ * b₀ / (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2)),
   (c₀ ^ 4 + 4 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * a₀ ^ 2 * b₀ ^ 2) /
     (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2)))

/-- Unfolded formula for `fermatStepRaw`. -/
theorem fermatStepRaw_def (θ : RationalCosineAngle) (a₀ b₀ c₀ : ℚ) :
    fermatStepRaw θ a₀ b₀ c₀ =
      ((c₀ ^ 4 - 4 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * a₀ ^ 2 * b₀ ^ 2 +
          4 * (θ.s : ℚ) / θ.r * a₀ * b₀ * c₀ ^ 2) / (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2)),
       4 * c₀ ^ 2 * a₀ * b₀ / (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2)),
       (c₀ ^ 4 + 4 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * a₀ ^ 2 * b₀ ^ 2) /
         (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2))) := rfl

/-- Simplified coordinate form of `fermatStepRaw` for any rational `θ`-triple `(a₀, b₀, c₀)`
with `0 < N` and `b₀ ^ 2 - a₀ ^ 2 ≠ 0`. -/
theorem fermatStepRaw_eq_simplified {θ : RationalCosineAngle} {N : ℕ} {a₀ b₀ c₀ : ℚ}
    (hN : 0 < N) (h : IsThetaTriple θ N a₀ b₀ c₀) (hd : b₀ ^ 2 - a₀ ^ 2 ≠ 0) :
    fermatStepRaw θ a₀ b₀ c₀ =
      ((b₀ ^ 2 - a₀ ^ 2) / (2 * c₀),
       4 * θ.r * c₀ * N / (b₀ ^ 2 - a₀ ^ 2),
       (c₀ ^ 4 + 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2)) /
         (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2))) := by
  obtain ⟨_, _, hc₀⟩ := isThetaTriple_ne_zero hN h
  obtain ⟨h1, h2⟩ := (isThetaTriple_iff θ N a₀ b₀ c₀).mp h
  have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  rw [fermatStepRaw_def, Prod.mk.injEq, Prod.mk.injEq]
  have hnum1 : c₀ ^ 4 - 4 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * a₀ ^ 2 * b₀ ^ 2 +
      4 * (θ.s : ℚ) / θ.r * a₀ * b₀ * c₀ ^ 2 = (b₀ ^ 2 - a₀ ^ 2) ^ 2 := by
    have h1r : (θ.r : ℚ) * (a₀ ^ 2 + b₀ ^ 2 - c₀ ^ 2) = 2 * θ.s * a₀ * b₀ := by
      field_simp at h1; linear_combination h1
    field_simp
    linear_combination -((a₀ ^ 2 + b₀ ^ 2 + c₀ ^ 2) * (θ.r : ℚ) + 2 * θ.s * a₀ * b₀) * h1r
  have hab2 : 4 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * a₀ ^ 2 * b₀ ^ 2 =
      16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) := by
    calc 4 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * a₀ ^ 2 * b₀ ^ 2
        = 4 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * (a₀ * b₀) ^ 2 := by ring
      _ = 4 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * (2 * θ.r * N) ^ 2 := by rw [h2]
      _ = 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) := by field_simp; ring
  refine ⟨by rw [hnum1]; field_simp, ?_, by rw [hab2]⟩
  rw [show 4 * c₀ ^ 2 * a₀ * b₀ = 4 * c₀ ^ 2 * (a₀ * b₀) by ring, h2]
  field_simp

/-- If `(a₀, b₀, c₀)` is a rational `θ`-triple for `N` (`0 < N`) with `b₀ ^ 2 - a₀ ^ 2 ≠ 0`, then
`fermatStepRaw θ a₀ b₀ c₀` is also a rational `θ`-triple for `N`. -/
theorem fermatStepRaw_isThetaTriple {θ : RationalCosineAngle} {N : ℕ} {a₀ b₀ c₀ : ℚ}
    (hN : 0 < N) (h : IsThetaTriple θ N a₀ b₀ c₀) (hd : b₀ ^ 2 - a₀ ^ 2 ≠ 0) :
    IsThetaTriple θ N (fermatStepRaw θ a₀ b₀ c₀).1 (fermatStepRaw θ a₀ b₀ c₀).2.1
      (fermatStepRaw θ a₀ b₀ c₀).2.2 := by
  obtain ⟨_, _, hc₀⟩ := isThetaTriple_ne_zero hN h
  have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  have hd_sq := isThetaTriple_denom_sq_eq h
  rw [fermatStepRaw_eq_simplified hN h hd, isThetaTriple_iff]
  dsimp only
  set d₀ := b₀ ^ 2 - a₀ ^ 2
  have hab₁ : d₀ / (2 * c₀) * (4 * θ.r * c₀ * N / d₀) = 2 * θ.r * N := by field_simp; ring
  refine ⟨?_, hab₁⟩
  have hmid : 2 * (θ.s : ℚ) / θ.r * (d₀ / (2 * c₀)) * (4 * θ.r * c₀ * N / d₀) =
      4 * θ.s * N := by
    calc 2 * (θ.s : ℚ) / θ.r * (d₀ / (2 * c₀)) * (4 * θ.r * c₀ * N / d₀)
        = 2 * (θ.s : ℚ) / θ.r * (d₀ / (2 * c₀) * (4 * θ.r * c₀ * N / d₀)) := by ring
      _ = 2 * (θ.s : ℚ) / θ.r * (2 * θ.r * N) := by rw [hab₁]
      _ = 4 * θ.s * N := by field_simp; ring
  rw [hmid]
  field_simp
  rw [show d₀ ^ 4 = (d₀ ^ 2) ^ 2 by ring, hd_sq]
  ring

/-- Fixed-point characterization of `fermatStepRaw`: for `0 < N`, a rational `θ`-triple
`(a₀, b₀, c₀)` with `b₀ ^ 2 - a₀ ^ 2 ≠ 0` maps to a distinct triple under `fermatStepRaw` if and
only if `b₀ ^ 2 - a₀ ^ 2 ≠ 2 * a₀ * c₀`. -/
theorem fermatStepRaw_ne_self_iff {θ : RationalCosineAngle} {N : ℕ} {a₀ b₀ c₀ : ℚ}
    (hN : 0 < N) (h : IsThetaTriple θ N a₀ b₀ c₀) (hd : b₀ ^ 2 - a₀ ^ 2 ≠ 0) :
    fermatStepRaw θ a₀ b₀ c₀ ≠ (a₀, b₀, c₀) ↔ b₀ ^ 2 - a₀ ^ 2 ≠ 2 * a₀ * c₀ := by
  apply not_iff_not.mpr
  obtain ⟨ha₀, _, hc₀⟩ := isThetaTriple_ne_zero hN h
  have h2 := ((isThetaTriple_iff θ N a₀ b₀ c₀).mp h).2
  have hd_sq := isThetaTriple_denom_sq_eq h
  have h4sN : 4 * (θ.s : ℚ) * N = a₀ ^ 2 + b₀ ^ 2 - c₀ ^ 2 := by linarith [isThetaTriple_sq_sum h]
  rw [fermatStepRaw_eq_simplified hN h hd, Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨ha₁, _, _⟩
    field_simp at ha₁; linear_combination ha₁
  · intro hfix
    refine ⟨by rw [hfix]; field_simp, ?_, ?_⟩
    · rw [show 4 * (θ.r : ℚ) * c₀ * N = 2 * c₀ * (2 * θ.r * N) by ring, ← h2, hfix]
      field_simp
    · have hc_num : c₀ ^ 4 + 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) = 4 * a₀ * c₀ ^ 3 := by
        linear_combination hd_sq + 2 * c₀ ^ 2 * h4sN -
          (b₀ ^ 2 - a₀ ^ 2 + 2 * a₀ * c₀ - 2 * c₀ ^ 2) * hfix
      rw [hc_num, hfix]; field_simp; ring

/-- Taking absolute values of `fermatStepRaw θ a₀ b₀ c₀` yields a rational `θ`-triangle for `N`
whenever `0 < N`, `IsThetaTriple θ N a₀ b₀ c₀`, and `b₀ ^ 2 - a₀ ^ 2 ≠ 0`. -/
theorem fermatStepRaw_abs_isThetaTriangle {θ : RationalCosineAngle} {N : ℕ} {a₀ b₀ c₀ : ℚ}
    (hN : 0 < N) (h : IsThetaTriple θ N a₀ b₀ c₀) (hd : b₀ ^ 2 - a₀ ^ 2 ≠ 0) :
    IsThetaTriangle θ N |(fermatStepRaw θ a₀ b₀ c₀).1| |(fermatStepRaw θ a₀ b₀ c₀).2.1|
      |(fermatStepRaw θ a₀ b₀ c₀).2.2| :=
  abs_isThetaTriangle hN (fermatStepRaw_isThetaTriple hN h hd)

/-- For `0 < N` and a rational `θ`-triple `(a₀, b₀, c₀)` with `b₀ ^ 2 - a₀ ^ 2 ≠ 0`, the two legs
of `fermatStepRaw θ a₀ b₀ c₀` coincide if and only if `(a₀ - b₀) ^ 4 = 32 * r * (r - s) * N ^ 2`. -/
theorem fermatStepRaw_eq_legs_iff {θ : RationalCosineAngle} {N : ℕ} {a₀ b₀ c₀ : ℚ}
    (hN : 0 < N) (h : IsThetaTriple θ N a₀ b₀ c₀) (hd : b₀ ^ 2 - a₀ ^ 2 ≠ 0) :
    (fermatStepRaw θ a₀ b₀ c₀).1 = (fermatStepRaw θ a₀ b₀ c₀).2.1 ↔
      (a₀ - b₀) ^ 4 = 32 * (θ.r : ℚ) * ((θ.r : ℚ) - θ.s) * (N : ℚ) ^ 2 := by
  obtain ⟨_, _, hc₀⟩ := isThetaTriple_ne_zero hN h
  have h2 := ((isThetaTriple_iff θ N a₀ b₀ c₀).mp h).2
  have hc2 : c₀ ^ 2 = a₀ ^ 2 + b₀ ^ 2 - 4 * θ.s * N := (isThetaTriple_sq_sum h).symm
  rw [fermatStepRaw_eq_simplified hN h hd]
  dsimp only
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hc₀) hd]
  have hpoly : (b₀ ^ 2 - a₀ ^ 2) * (b₀ ^ 2 - a₀ ^ 2) - 4 * θ.r * c₀ * N * (2 * c₀) =
      (a₀ - b₀) ^ 4 - 32 * (θ.r : ℚ) * ((θ.r : ℚ) - θ.s) * (N : ℚ) ^ 2 := by
    rw [show 4 * (θ.r : ℚ) * c₀ * N * (2 * c₀) = 4 * (2 * θ.r * N) * c₀ ^ 2 by ring, hc2,
      show 32 * (θ.r : ℚ) * ((θ.r : ℚ) - θ.s) * (N : ℚ) ^ 2 =
        8 * (2 * θ.r * N) ^ 2 - 16 * (2 * θ.r * N) * θ.s * N by ring, ← h2]
    ring
  constructor <;> intro heq <;> linarith [hpoly]

/-- Bundled generalized Fermat transformation sending a rational `θ`-triple `T` with `0 < N` and
`T.b ^ 2 - T.a ^ 2 ≠ 0` to a rational `θ`-triple for `N`. -/
@[expose]
def fermatStep {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) (hN : 0 < N)
    (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) : ThetaTriple θ N where
  a := (T.b ^ 2 - T.a ^ 2) / (2 * T.c)
  b := 4 * θ.r * T.c * N / (T.b ^ 2 - T.a ^ 2)
  c := (T.c ^ 4 + 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2)) /
    (2 * T.c * (T.b ^ 2 - T.a ^ 2))
  prop := by
    have htr := fermatStepRaw_isThetaTriple hN T.prop hd
    rwa [fermatStepRaw_eq_simplified hN T.prop hd] at htr

@[simp]
theorem fermatStep_a {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) (hN : 0 < N)
    (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) :
    (fermatStep T hN hd).a = (T.b ^ 2 - T.a ^ 2) / (2 * T.c) := rfl

@[simp]
theorem fermatStep_b {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) (hN : 0 < N)
    (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) :
    (fermatStep T hN hd).b = 4 * θ.r * T.c * N / (T.b ^ 2 - T.a ^ 2) := rfl

@[simp]
theorem fermatStep_c {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) (hN : 0 < N)
    (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) :
    (fermatStep T hN hd).c =
      (T.c ^ 4 + 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2)) /
        (2 * T.c * (T.b ^ 2 - T.a ^ 2)) := rfl

/-- Fixed-point characterization of the bundled `fermatStep` transformation. -/
theorem fermatStep_ne_self_iff {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N)
    (hN : 0 < N) (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) :
    fermatStep T hN hd ≠ T ↔ T.b ^ 2 - T.a ^ 2 ≠ 2 * T.a * T.c := by
  rw [← fermatStepRaw_ne_self_iff hN T.prop hd, fermatStepRaw_eq_simplified hN T.prop hd]
  apply not_iff_not.mpr
  constructor
  · intro heq
    rw [← fermatStep_a T hN hd, ← fermatStep_b T hN hd, ← fermatStep_c T hN hd, heq]
  · intro heq
    rw [Prod.mk.injEq, Prod.mk.injEq] at heq
    ext <;> [exact heq.1; exact heq.2.1; exact heq.2.2]

/-- Equal-leg characterization for the bundled `fermatStep` transformation. -/
theorem fermatStep_eq_legs_iff {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N)
    (hN : 0 < N) (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) :
    (fermatStep T hN hd).a = (fermatStep T hN hd).b ↔
      (T.a - T.b) ^ 4 = 32 * (θ.r : ℚ) * ((θ.r : ℚ) - θ.s) * (N : ℚ) ^ 2 := by
  have hiff := fermatStepRaw_eq_legs_iff hN T.prop hd
  rwa [fermatStepRaw_eq_simplified hN T.prop hd] at hiff

end GeneralizedFermat

/-! ### Duplication correspondence on $E_N^\theta(\mathbb{Q})$ -/

section Duplication

/-- Explicit affine coordinates of `[2] ψ(T)` and tangent slope `(2 * T.a + T.c) / 2` at
`ψ(T)` on `thetaCurve θ N`. -/
theorem two_nsmul_psi_coords {θ : RationalCosineAngle} {N : ℕ}
    (T : ThetaTriple θ N) (hN : 0 < N) :
    (∃ h₂ : (thetaCurve θ N).toAffine.Nonsingular (T.c ^ 2 / 4)
        (-T.c * (T.b ^ 2 - T.a ^ 2) / 8),
      (2 : ℕ) • (psi θ N T hN).1 =
        .some (T.c ^ 2 / 4) (-T.c * (T.b ^ 2 - T.a ^ 2) / 8) h₂) ∧
    (∀ (x₀ y₀ : ℚ) (h₀ : (thetaCurve θ N).toAffine.Nonsingular x₀ y₀),
      (psi θ N T hN).1 = .some x₀ y₀ h₀ →
      (3 * x₀ ^ 2 + 4 * θ.s * N * x₀ - ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2) /
        (2 * y₀) = (2 * T.a + T.c) / 2) := by
  obtain ⟨h₀, hsome₀, hx₀, hy₀⟩ := psi_alt_simplified T hN
  set x₀ := T.a * (T.a + T.c) / 2 - θ.s * N
  set y₀ := T.a * x₀
  have heq₀ := (thetaCurve_equation_iff θ N x₀ y₀).mp h₀.1
  have hcurve_div : ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2 =
      x₀ ^ 2 + 2 * θ.s * N * x₀ - T.a ^ 2 * x₀ := by
    apply mul_left_cancel₀ hx₀; dsimp only [y₀] at heq₀; linear_combination heq₀
  have hlam : (3 * x₀ ^ 2 + 4 * θ.s * N * x₀ - ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2) /
      (2 * y₀) = (2 * T.a + T.c) / 2 := by
    have hnum : 3 * x₀ ^ 2 + 4 * θ.s * N * x₀ - ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2 =
        y₀ * (2 * T.a + T.c) := by rw [hcurve_div]; dsimp only [x₀, y₀]; ring
    rw [hnum]; field_simp
  have h4sN : 4 * (θ.s : ℚ) * N = T.a ^ 2 + T.b ^ 2 - T.c ^ 2 := by
    linarith [isThetaTriple_sq_sum T.prop]
  obtain ⟨h₂_raw, hadd⟩ := thetaCurve_add_self_of_Y_ne h₀ hy₀
  set lam := (3 * x₀ ^ 2 + 4 * θ.s * N * x₀ - ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2) / (2 * y₀)
  have hx₂ : lam ^ 2 - 2 * θ.s * N - 2 * x₀ = T.c ^ 2 / 4 := by
    rw [show lam = (2 * T.a + T.c) / 2 from hlam]; dsimp only [x₀]; ring
  have hy₂ : -lam ^ 3 + (3 * x₀ + 2 * θ.s * N) * lam - y₀ =
      -T.c * (T.b ^ 2 - T.a ^ 2) / 8 := by
    rw [show lam = (2 * T.a + T.c) / 2 from hlam]; dsimp only [x₀, y₀]
    linear_combination -T.c / 8 * h4sN
  have hns₂ : (thetaCurve θ N).toAffine.Nonsingular
      (T.c ^ 2 / 4) (-T.c * (T.b ^ 2 - T.a ^ 2) / 8) := hx₂ ▸ hy₂ ▸ h₂_raw
  refine ⟨⟨hns₂, ?_⟩, ?_⟩
  · rw [two_nsmul, hsome₀, hadd, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx₂, hy₂⟩
  · intro x' y' _ hsome'
    rw [hsome₀, WeierstrassCurve.Affine.Point.some.injEq] at hsome'
    rcases hsome' with ⟨rfl, rfl⟩
    exact hlam

/-- Duplication correspondence for `fermatStep`: for `0 < N` and any rational `θ`-triple `T` with
`T.b ^ 2 - T.a ^ 2 ≠ 0`, doubling `P₀ = ψ(T)` on `thetaCurve θ N` yields `-P₁` where
`P₁ = ψ(fermatStep T)` has coordinates `(c₀ ^ 2 / 4, c₀ * (b₀ ^ 2 - a₀ ^ 2) / 8)`, with tangent
slope `(2 * a₀ + c₀) / 2` at `P₀`. -/
theorem psi_fermatStep {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) (hN : 0 < N)
    (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) :
    (2 : ℕ) • (psi θ N T hN).1 = -(psi θ N (fermatStep T hN hd) hN).1 ∧
    (∃ h₁ : (thetaCurve θ N).toAffine.Nonsingular (T.c ^ 2 / 4)
        (T.c * (T.b ^ 2 - T.a ^ 2) / 8),
      (psi θ N (fermatStep T hN hd) hN).1 =
        .some (T.c ^ 2 / 4) (T.c * (T.b ^ 2 - T.a ^ 2) / 8) h₁) ∧
    (∀ (x₀ y₀ : ℚ) (h₀ : (thetaCurve θ N).toAffine.Nonsingular x₀ y₀),
      (psi θ N T hN).1 = .some x₀ y₀ h₀ →
      (3 * x₀ ^ 2 + 4 * θ.s * N * x₀ - ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2) /
        (2 * y₀) = (2 * T.a + T.c) / 2) := by
  obtain ⟨⟨h₂, h2P₀⟩, hslope⟩ := two_nsmul_psi_coords T hN
  obtain ⟨_, _, hc₀⟩ := isThetaTriple_ne_zero hN T.prop
  have hr : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  have hd_sq := isThetaTriple_denom_sq_eq T.prop
  obtain ⟨h₁_raw, hsome₁⟩ := psi_alt θ N (fermatStep T hN hd) hN
  set T₁ := fermatStep T hN hd
  have hw₁ : T₁.a + T₁.c - (θ.s : ℚ) * T₁.b / θ.r = T.c ^ 3 / (T.b ^ 2 - T.a ^ 2) := by
    simp only [T₁, fermatStep_a, fermatStep_b, fermatStep_c]
    field_simp
    rw [hd_sq]
    ring
  have hx₁ : T₁.a * (T₁.a + T₁.c - (θ.s : ℚ) * T₁.b / θ.r) / 2 = T.c ^ 2 / 4 := by
    rw [hw₁]; simp only [T₁, fermatStep_a]; field_simp; ring
  have hy₁ : T₁.a ^ 2 * (T₁.a + T₁.c - (θ.s : ℚ) * T₁.b / θ.r) / 2 =
      T.c * (T.b ^ 2 - T.a ^ 2) / 8 := by
    rw [hw₁]; simp only [T₁, fermatStep_a]; field_simp; ring
  have h₁ : (thetaCurve θ N).toAffine.Nonsingular (T.c ^ 2 / 4)
      (T.c * (T.b ^ 2 - T.a ^ 2) / 8) := hx₁ ▸ hy₁ ▸ h₁_raw
  have hP₁ : (psi θ N T₁ hN).1 = .some (T.c ^ 2 / 4) (T.c * (T.b ^ 2 - T.a ^ 2) / 8) h₁ := by
    rw [hsome₁, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx₁, hy₁⟩
  refine ⟨?_, ⟨h₁, hP₁⟩, hslope⟩
  rw [h2P₀, hP₁, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.some.injEq, thetaCurve_negY]
  exact ⟨rfl, by ring⟩

/-- Universal duplication `x`-coordinate and square identities for `P₀ = ψ(T)` (`0 < N`):
`(2 : ℕ) • P₀` always has `x`-coordinate `T.c ^ 2 / 4`; when `T.b ^ 2 - T.a ^ 2 = 0`,
`(2 : ℕ) • P₀ = ptPos θ N hN` and `T.c ^ 2 / 4 = (r - s) * N`; and in all cases
`T.c ^ 2 / 4 - (r - s) * N = ((T.a - T.b) / 2) ^ 2` and
`T.c ^ 2 / 4 + (r + s) * N = ((T.a + T.b) / 2) ^ 2`. -/
theorem two_nsmul_psi_xCoord_and_squares {θ : RationalCosineAngle} {N : ℕ}
    (T : ThetaTriple θ N) (hN : 0 < N) :
    (T.b ^ 2 - T.a ^ 2 = 0 →
      (2 : ℕ) • (psi θ N T hN).1 = ptPos θ N hN ∧
        T.c ^ 2 / 4 = ((θ.r : ℚ) - θ.s) * N) ∧
    (∃ (y₂ : ℚ) (h₂ : (thetaCurve θ N).toAffine.Nonsingular (T.c ^ 2 / 4) y₂),
      (2 : ℕ) • (psi θ N T hN).1 = .some (T.c ^ 2 / 4) y₂ h₂) ∧
    T.c ^ 2 / 4 - ((θ.r : ℚ) - θ.s) * N = ((T.a - T.b) / 2) ^ 2 ∧
    T.c ^ 2 / 4 + ((θ.r : ℚ) + θ.s) * N = ((T.a + T.b) / 2) ^ 2 := by
  obtain ⟨⟨h₂, h2P₀⟩, _⟩ := two_nsmul_psi_coords T hN
  have h1' := isThetaTriple_sq_sum T.prop
  have h2 := ((isThetaTriple_iff θ N T.a T.b T.c).mp T.prop).2
  have hsq_sub : T.c ^ 2 / 4 - ((θ.r : ℚ) - θ.s) * N = ((T.a - T.b) / 2) ^ 2 := by
    linear_combination -1 / 4 * h1' + 1 / 2 * h2
  have hsq_add : T.c ^ 2 / 4 + ((θ.r : ℚ) + θ.s) * N = ((T.a + T.b) / 2) ^ 2 := by
    linear_combination -1 / 4 * h1' - 1 / 2 * h2
  refine ⟨?_, ⟨-T.c * (T.b ^ 2 - T.a ^ 2) / 8, h₂, h2P₀⟩, hsq_sub, hsq_add⟩
  intro hd0
  have hab_eq : T.a = T.b := by
    have hprod : (T.b - T.a) * (T.b + T.a) = 0 := by linear_combination hd0
    rcases mul_eq_zero.mp hprod with hsub | hadd
    · linarith
    · exfalso
      have ha_eq : T.a = -T.b := by linarith
      rw [ha_eq] at h2
      have hN_pos : (0 : ℚ) < N := by exact_mod_cast hN
      have hr_pos : (0 : ℚ) < θ.r := θ.r_rat_pos
      have hrhs : 0 < 2 * (θ.r : ℚ) * N := by positivity
      nlinarith [sq_nonneg T.b]
  have hc_eq : T.c ^ 2 / 4 = ((θ.r : ℚ) - θ.s) * N := by
    have hzero : ((T.a - T.b) / 2) ^ 2 = 0 := by rw [hab_eq]; ring
    linarith [hsq_sub, hzero]
  have hy_eq : -T.c * (T.b ^ 2 - T.a ^ 2) / 8 = 0 := by rw [hd0]; ring
  refine ⟨?_, hc_eq⟩
  have hns_pos : (thetaCurve θ N).toAffine.Nonsingular (((θ.r : ℚ) - θ.s) * N) 0 :=
    hc_eq ▸ hy_eq ▸ h₂
  have hsome_pos : (2 : ℕ) • (psi θ N T hN).1 = .some (((θ.r : ℚ) - θ.s) * N) 0 hns_pos := by
    rw [h2P₀, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hc_eq, hy_eq⟩
  exact hsome_pos.trans (ptPos_eq θ N hN hns_pos).symm

/-- Concrete evaluation of `fermatStep` on the `(π / 3)`-triangle `(3, 8, 7)` for `N = 6`:
`fermatStep` produces the distinct positive `(π / 3)`-triangle `(55 / 14, 336 / 55, 4129 / 770)`. -/
theorem fermatStep_thetaTriplePiDivThreeSix :
    let T₁ := fermatStep thetaTriplePiDivThreeSix (by decide) (by norm_num)
    (T₁.a, T₁.b, T₁.c) = (55 / 14, 336 / 55, 4129 / 770) := by
  dsimp only
  simp only [fermatStep_a, fermatStep_b, fermatStep_c, thetaTriplePiDivThreeSix_a,
    thetaTriplePiDivThreeSix_b, thetaTriplePiDivThreeSix_c, RationalCosineAngle.piDivThree_r,
    RationalCosineAngle.piDivThree_s]
  norm_num

end Duplication

end Papers.arxiv_2012_13451
