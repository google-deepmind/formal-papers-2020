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

/-!
# Addition of Two Rational $\theta$-Triples via $E_N^\theta(\mathbb{Q})$

This module formalizes the addition law producing a new rational $\theta$-triple from two
distinct rational $\theta$-triples via chord addition on $E_N^\theta(\mathbb{Q})$:

1. **Chord addition on $E_N^\theta$**: `thetaTripleT` ($T = 4 r^2 N^2 - t_0 t_1 + a_0 a_1
   (t_0 + t_1 - 4 s N)$ with $t_i = a_i(a_i + c_i)$) and `add_psi_coords` computing the exact
   coordinates of $\psi(T_0) + \psi(T_1)$.
2. **Rational $\theta$-triple addition**: `thetaTripleAdd`, identification with $\phi(\psi(T_0) +
   \psi(T_1))$ (`thetaTripleAdd_eq_phi`, `psi_thetaTripleAdd`), distinctness from both inputs
   (`thetaTripleAdd_ne_left`, `thetaTripleAdd_ne_right`), automatic non-degeneracy for
   non-equivalent positive $\theta$-triangles (`thetaTriangleAdd_nondegenerate`), and the concrete
   example `nondegenerate_thetaTriplePiDivThreeSix_fermatStep`.

## Main declarations

* `Papers.arxiv_2012_13451.thetaTripleT`,
  `Papers.arxiv_2012_13451.add_psi_coords`,
  `Papers.arxiv_2012_13451.thetaTripleAdd`,
  `Papers.arxiv_2012_13451.thetaTripleAdd_eq_phi`,
  `Papers.arxiv_2012_13451.psi_thetaTripleAdd`,
  `Papers.arxiv_2012_13451.thetaTripleAdd_isThetaTriple`,
  `Papers.arxiv_2012_13451.thetaTripleAdd_ne_left`,
  `Papers.arxiv_2012_13451.thetaTripleAdd_ne_right`,
  `Papers.arxiv_2012_13451.thetaTripleAdd_abs_isThetaTriangle`,
  `Papers.arxiv_2012_13451.thetaTriangleAdd_nondegenerate`,
  `Papers.arxiv_2012_13451.nondegenerate_thetaTriplePiDivThreeSix_fermatStep`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  `Add-dup`, `t5`, `fer6`.

## Formalization notes

* In `t5` and `fer6`, the auxiliary quantity $T$ has a sign typo $+ t_0 t_1$ instead of
  $- t_0 t_1$ (`thetaTripleT`), the numerator of $c_2$ has $(t_0 - t_1)^2$ instead of
  $(t_0 - t_1)^4$ (`thetaTripleAdd`), and non-degeneracy requires $a_0 \neq a_1$,
  $t_0 \neq t_1$, and $T \neq 0$ (which hold automatically for any two positive rational
  $\theta$-triangles not equal up to swapping the legs $a$ and $b$, proved in
  `thetaTriangleAdd_nondegenerate`).
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### Addition of two rational $\theta$-triples -/

section TripleAddition

/-- Auxiliary quantity `T = 4 * r ^ 2 * N ^ 2 - t₀ * t₁ + a₀ * a₁ * (t₀ + t₁ - 4 * s * N)` for the
chord addition of two rational `θ`-triples `T₀, T₁`, where `tᵢ = aᵢ * (aᵢ + cᵢ)`. -/
@[expose]
def thetaTripleT (θ : RationalCosineAngle) (N : ℕ) (T₀ T₁ : ThetaTriple θ N) : ℚ :=
  let t₀ := T₀.a * (T₀.a + T₀.c)
  let t₁ := T₁.a * (T₁.a + T₁.c)
  4 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 - t₀ * t₁ + T₀.a * T₁.a * (t₀ + t₁ - 4 * θ.s * N)

/-- Unfolded formula for `thetaTripleT`. -/
theorem thetaTripleT_def (θ : RationalCosineAngle) (N : ℕ) (T₀ T₁ : ThetaTriple θ N) :
    thetaTripleT θ N T₀ T₁ =
      4 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 -
        T₀.a * (T₀.a + T₀.c) * (T₁.a * (T₁.a + T₁.c)) +
        T₀.a * T₁.a *
          (T₀.a * (T₀.a + T₀.c) + T₁.a * (T₁.a + T₁.c) - 4 * θ.s * N) := rfl

/-- Explicit affine coordinates `(x₂, y₂)` of `ψ(T₀) + ψ(T₁)` on `thetaCurve θ N` for `0 < N`
whenever `t₀ ≠ t₁` (`tᵢ = aᵢ * (aᵢ + cᵢ)`). -/
theorem add_psi_coords {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c)) :
    let t₀ := T₀.a * (T₀.a + T₀.c)
    let t₁ := T₁.a * (T₁.a + T₁.c)
    let x₂ := (T₀.a - T₁.a) ^ 2 * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) / (t₀ - t₁) ^ 2
    let y₂ := (T₀.a - T₁.a) * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) *
      thetaTripleT θ N T₀ T₁ / (t₀ - t₁) ^ 3
    ∃ h₂ : (thetaCurve θ N).toAffine.Nonsingular x₂ y₂,
      (psi θ N T₀ hN).1 + (psi θ N T₁ hN).1 = .some x₂ y₂ h₂ := by
  intro t₀ t₁ x₂ y₂
  obtain ⟨h₀, hsome₀, hx₀_ne, _⟩ := psi_alt_simplified T₀ hN
  obtain ⟨h₁, hsome₁, hx₁_ne, _⟩ := psi_alt_simplified T₁ hN
  set x₀ := T₀.a * (T₀.a + T₀.c) / 2 - θ.s * N
  set y₀ := T₀.a * x₀
  set x₁ := T₁.a * (T₁.a + T₁.c) / 2 - θ.s * N
  set y₁ := T₁.a * x₁
  have hx₀_t : t₀ - 2 * θ.s * N = 2 * x₀ := by
    change T₀.a * (T₀.a + T₀.c) - _ = _; dsimp only [x₀]; ring
  have hx₁_t : t₁ - 2 * θ.s * N = 2 * x₁ := by
    change T₁.a * (T₁.a + T₁.c) - _ = _; dsimp only [x₁]; ring
  have ht_sub_x : t₀ - t₁ = -2 * (x₁ - x₀) := by linarith [hx₀_t, hx₁_t]
  have hx_ne : x₀ ≠ x₁ := fun hxeq ↦ ht (sub_eq_zero.mp (by linarith [ht_sub_x, hxeq]))
  have hx_diff : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have heq₀ := (thetaCurve_equation_iff θ N x₀ y₀).mp h₀.1
  have heq₁ := (thetaCurve_equation_iff θ N x₁ y₁).mp h₁.1
  have hcurve₀ : T₀.a ^ 2 * x₀ = x₀ ^ 2 + 2 * θ.s * N * x₀ -
      ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2 :=
    mul_left_cancel₀ hx₀_ne (by dsimp only [y₀] at heq₀; linear_combination heq₀)
  have hcurve₁ : T₁.a ^ 2 * x₁ = x₁ ^ 2 + 2 * θ.s * N * x₁ -
      ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (N : ℚ) ^ 2 :=
    mul_left_cancel₀ hx₁_ne (by dsimp only [y₁] at heq₁; linear_combination heq₁)
  obtain ⟨h₂_raw, hadd⟩ := thetaCurve_add_of_X_ne h₀ h₁ hx_ne
  set lam := (y₁ - y₀) / (x₁ - x₀)
  set nu := y₀ - lam * x₀
  have hx₂_alt : x₂ = (T₀.a - T₁.a) ^ 2 * x₀ * x₁ / (x₁ - x₀) ^ 2 := by
    change (T₀.a - T₁.a) ^ 2 * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) / (t₀ - t₁) ^ 2 = _
    rw [hx₀_t, hx₁_t, ht_sub_x]; field_simp
  have hx₂_eq : lam ^ 2 - 2 * θ.s * N - x₀ - x₁ = x₂ := by
    rw [hx₂_alt]; dsimp only [lam, y₀, y₁]; field_simp
    linear_combination (x₁ - x₀) * (hcurve₁ - hcurve₀)
  have hT_alt : thetaTripleT θ N T₀ T₁ =
      2 * ((T₁.a * x₁ - T₀.a * x₀) * (T₀.a - T₁.a) + (x₁ - x₀) ^ 2) := by
    rw [thetaTripleT_def,
      show T₀.a * (T₀.a + T₀.c) = 2 * x₀ + 2 * θ.s * N by dsimp only [x₀]; ring,
      show T₁.a * (T₁.a + T₁.c) = 2 * x₁ + 2 * θ.s * N by dsimp only [x₁]; ring]
    linear_combination 2 * hcurve₀ + 2 * hcurve₁
  have hy₂_eq : -(lam * (lam ^ 2 - 2 * θ.s * N - x₀ - x₁) + nu) = y₂ := by
    rw [hx₂_eq, hx₂_alt]
    change _ = (T₀.a - T₁.a) * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) *
      thetaTripleT θ N T₀ T₁ / (t₀ - t₁) ^ 3
    rw [hx₀_t, hx₁_t, ht_sub_x, hT_alt]
    dsimp only [lam, nu, y₀, y₁]
    field_simp; ring
  have hns₂ : (thetaCurve θ N).toAffine.Nonsingular x₂ y₂ := hx₂_eq ▸ hy₂_eq ▸ h₂_raw
  refine ⟨hns₂, ?_⟩
  rw [hsome₀, hsome₁, hadd, WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx₂_eq, hy₂_eq⟩

private lemma thetaTripleAdd_aux {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    let t₀ := T₀.a * (T₀.a + T₀.c)
    let t₁ := T₁.a * (T₁.a + T₁.c)
    let a₂ := thetaTripleT θ N T₀ T₁ / ((T₀.a - T₁.a) * (t₀ - t₁))
    let b₂ := 2 * θ.r * N / a₂
    let c₂ := ((T₀.a - T₁.a) ^ 4 * (t₀ - 2 * θ.s * N) ^ 2 * (t₁ - 2 * θ.s * N) ^ 2 +
        ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (t₀ - t₁) ^ 4 * (N : ℚ) ^ 2) /
      ((T₀.a - T₁.a) * (t₀ - t₁) * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) *
        thetaTripleT θ N T₀ T₁)
    ∃ hP₂ : (2 : ℕ) • ((psi θ N T₀ hN).1 + (psi θ N T₁ hN).1) ≠ 0,
      (phi θ N ⟨(psi θ N T₀ hN).1 + (psi θ N T₁ hN).1, hP₂⟩).a = a₂ ∧
      (phi θ N ⟨(psi θ N T₀ hN).1 + (psi θ N T₁ hN).1, hP₂⟩).b = b₂ ∧
      (phi θ N ⟨(psi θ N T₀ hN).1 + (psi θ N T₁ hN).1, hP₂⟩).c = c₂ := by
  intro t₀ t₁ a₂ b₂ c₂
  obtain ⟨_, _, hx₀_ne, _⟩ := psi_alt_simplified T₀ hN
  obtain ⟨_, _, hx₁_ne, _⟩ := psi_alt_simplified T₁ hN
  have ht₀_ne : t₀ - 2 * θ.s * N ≠ 0 := fun h0 ↦
    hx₀_ne (by linarith [show t₀ = T₀.a * (T₀.a + T₀.c) from rfl, h0])
  have ht₁_ne : t₁ - 2 * θ.s * N ≠ 0 := fun h0 ↦
    hx₁_ne (by linarith [show t₁ = T₁.a * (T₁.a + T₁.c) from rfl, h0])
  have ha_sub : T₀.a - T₁.a ≠ 0 := sub_ne_zero.mpr ha
  have ht_sub : t₀ - t₁ ≠ 0 := sub_ne_zero.mpr ht
  obtain ⟨h₂, hsum⟩ := add_psi_coords T₀ T₁ hN ht
  set x₂ := (T₀.a - T₁.a) ^ 2 * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) / (t₀ - t₁) ^ 2
  set y₂ := (T₀.a - T₁.a) * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) *
    thetaTripleT θ N T₀ T₁ / (t₀ - t₁) ^ 3
  have hy₂_ne : y₂ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_sub ht₀_ne) ht₁_ne) hT)
      (pow_ne_zero 3 ht_sub)
  have hP₂_some : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ ≠ 0 :=
    (nonTwoTorsionPoint_iff_some_y_ne_zero _).mpr ⟨x₂, y₂, h₂, rfl, hy₂_ne⟩
  have hP₂ : (2 : ℕ) • ((psi θ N T₀ hN).1 + (psi θ N T₁ hN).1) ≠ 0 := by rwa [hsum]
  have hsub_eq : (⟨(psi θ N T₀ hN).1 + (psi θ N T₁ hN).1, hP₂⟩ : NonTwoTorsionPoint θ N) =
      ⟨.some x₂ y₂ h₂, hP₂_some⟩ := Subtype.ext hsum
  refine ⟨hP₂, ?_, ?_, ?_⟩
  · rw [hsub_eq, phi_some_a]; dsimp only [x₂, y₂]
    change _ = thetaTripleT θ N T₀ T₁ / _; field_simp
  · rw [hsub_eq, phi_some_b]; dsimp only [x₂, y₂]
    change _ = 2 * θ.r * N / (thetaTripleT θ N T₀ T₁ / ((T₀.a - T₁.a) * (t₀ - t₁)))
    field_simp
  · rw [hsub_eq, phi_some_c]; dsimp only [x₂, y₂]
    change _ = ((T₀.a - T₁.a) ^ 4 * (t₀ - 2 * θ.s * N) ^ 2 * (t₁ - 2 * θ.s * N) ^ 2 +
      ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (t₀ - t₁) ^ 4 * (N : ℚ) ^ 2) /
      ((T₀.a - T₁.a) * (t₀ - t₁) * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) *
        thetaTripleT θ N T₀ T₁)
    field_simp

/-- Bundled addition of two rational `θ`-triples `T₀, T₁` for `N` (`0 < N`) under the
non-degeneracy conditions `T₀.a ≠ T₁.a`, `t₀ ≠ t₁`, and `thetaTripleT θ N T₀ T₁ ≠ 0`. -/
@[expose]
def thetaTripleAdd {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) : ThetaTriple θ N where
  a := thetaTripleT θ N T₀ T₁ /
    ((T₀.a - T₁.a) * (T₀.a * (T₀.a + T₀.c) - T₁.a * (T₁.a + T₁.c)))
  b := 2 * θ.r * N /
    (thetaTripleT θ N T₀ T₁ /
      ((T₀.a - T₁.a) * (T₀.a * (T₀.a + T₀.c) - T₁.a * (T₁.a + T₁.c))))
  c := ((T₀.a - T₁.a) ^ 4 * (T₀.a * (T₀.a + T₀.c) - 2 * θ.s * N) ^ 2 *
      (T₁.a * (T₁.a + T₁.c) - 2 * θ.s * N) ^ 2 +
      ((θ.r : ℚ) ^ 2 - θ.s ^ 2) *
        (T₀.a * (T₀.a + T₀.c) - T₁.a * (T₁.a + T₁.c)) ^ 4 * (N : ℚ) ^ 2) /
    ((T₀.a - T₁.a) * (T₀.a * (T₀.a + T₀.c) - T₁.a * (T₁.a + T₁.c)) *
      (T₀.a * (T₀.a + T₀.c) - 2 * θ.s * N) * (T₁.a * (T₁.a + T₁.c) - 2 * θ.s * N) *
      thetaTripleT θ N T₀ T₁)
  prop := by
    obtain ⟨hP₂, ha_eq, hb_eq, hc_eq⟩ := thetaTripleAdd_aux T₀ T₁ hN ha ht hT
    rw [← hb_eq, ← ha_eq, ← hc_eq]
    exact (phi θ N ⟨(psi θ N T₀ hN).1 + (psi θ N T₁ hN).1, hP₂⟩).prop

@[simp]
theorem thetaTripleAdd_a {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    (thetaTripleAdd T₀ T₁ hN ha ht hT).a =
      thetaTripleT θ N T₀ T₁ /
        ((T₀.a - T₁.a) * (T₀.a * (T₀.a + T₀.c) - T₁.a * (T₁.a + T₁.c))) := rfl

@[simp]
theorem thetaTripleAdd_b {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    (thetaTripleAdd T₀ T₁ hN ha ht hT).b =
      2 * θ.r * N /
        (thetaTripleT θ N T₀ T₁ /
          ((T₀.a - T₁.a) * (T₀.a * (T₀.a + T₀.c) - T₁.a * (T₁.a + T₁.c)))) := rfl

/-- Relation `(thetaTripleAdd T₀ T₁ ...).b = 2 * r * N / (thetaTripleAdd T₀ T₁ ...).a`. -/
theorem thetaTripleAdd_b_eq_div_a {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    (thetaTripleAdd T₀ T₁ hN ha ht hT).b =
      2 * θ.r * N / (thetaTripleAdd T₀ T₁ hN ha ht hT).a := rfl

@[simp]
theorem thetaTripleAdd_c {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    (thetaTripleAdd T₀ T₁ hN ha ht hT).c =
      ((T₀.a - T₁.a) ^ 4 * (T₀.a * (T₀.a + T₀.c) - 2 * θ.s * N) ^ 2 *
          (T₁.a * (T₁.a + T₁.c) - 2 * θ.s * N) ^ 2 +
          ((θ.r : ℚ) ^ 2 - θ.s ^ 2) *
            (T₀.a * (T₀.a + T₀.c) - T₁.a * (T₁.a + T₁.c)) ^ 4 * (N : ℚ) ^ 2) /
        ((T₀.a - T₁.a) * (T₀.a * (T₀.a + T₀.c) - T₁.a * (T₁.a + T₁.c)) *
          (T₀.a * (T₀.a + T₀.c) - 2 * θ.s * N) * (T₁.a * (T₁.a + T₁.c) - 2 * θ.s * N) *
          thetaTripleT θ N T₀ T₁) := rfl

/-- `thetaTripleAdd` coincides with `φ(ψ(T₀) + ψ(T₁))` via the elliptic-curve group law on
`thetaCurve θ N`. -/
theorem thetaTripleAdd_eq_phi {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    ∃ hP₂ : (2 : ℕ) • ((psi θ N T₀ hN).1 + (psi θ N T₁ hN).1) ≠ 0,
      thetaTripleAdd T₀ T₁ hN ha ht hT =
        phi θ N ⟨(psi θ N T₀ hN).1 + (psi θ N T₁ hN).1, hP₂⟩ := by
  obtain ⟨hP₂, ha_eq, hb_eq, hc_eq⟩ := thetaTripleAdd_aux T₀ T₁ hN ha ht hT
  refine ⟨hP₂, ?_⟩
  ext <;> [exact ha_eq.symm; exact hb_eq.symm; exact hc_eq.symm]

/-- Applying `ψ` to `thetaTripleAdd T₀ T₁` recovers `ψ(T₀) + ψ(T₁)` in
`(thetaCurve θ N).toAffine.Point`. -/
theorem psi_thetaTripleAdd {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    (psi θ N (thetaTripleAdd T₀ T₁ hN ha ht hT) hN).1 =
      (psi θ N T₀ hN).1 + (psi θ N T₁ hN).1 := by
  obtain ⟨hP₂, hphi⟩ := thetaTripleAdd_eq_phi T₀ T₁ hN ha ht hT
  have heq := (nonTwoTorsionEquivThetaTriple θ N hN).symm_apply_apply
    ⟨(psi θ N T₀ hN).1 + (psi θ N T₁ hN).1, hP₂⟩
  rw [nonTwoTorsionEquivThetaTriple_apply, ← hphi,
    nonTwoTorsionEquivThetaTriple_symm_apply] at heq
  exact congrArg Subtype.val heq

/-- The coordinates of `thetaTripleAdd` satisfy `IsThetaTriple θ N`. -/
theorem thetaTripleAdd_isThetaTriple {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    IsThetaTriple θ N (thetaTripleAdd T₀ T₁ hN ha ht hT).a
      (thetaTripleAdd T₀ T₁ hN ha ht hT).b (thetaTripleAdd T₀ T₁ hN ha ht hT).c :=
  (thetaTripleAdd T₀ T₁ hN ha ht hT).prop

/-- `thetaTripleAdd T₀ T₁` is strictly distinct from its first input `T₀`. -/
theorem thetaTripleAdd_ne_left {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    thetaTripleAdd T₀ T₁ hN ha ht hT ≠ T₀ := by
  intro heq
  have hpsi := psi_thetaTripleAdd T₀ T₁ hN ha ht hT
  rw [heq] at hpsi
  have hP₁_zero : (psi θ N T₁ hN).1 = 0 :=
    add_left_cancel ((add_zero (psi θ N T₀ hN).1).trans hpsi).symm
  exact (psi θ N T₁ hN).2 (by rw [hP₁_zero, nsmul_zero])

/-- `thetaTripleAdd T₀ T₁` is strictly distinct from its second input `T₁`. -/
theorem thetaTripleAdd_ne_right {θ : RationalCosineAngle} {N : ℕ} (T₀ T₁ : ThetaTriple θ N)
    (hN : 0 < N) (ha : T₀.a ≠ T₁.a) (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
    (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    thetaTripleAdd T₀ T₁ hN ha ht hT ≠ T₁ := by
  intro heq
  have hpsi := psi_thetaTripleAdd T₀ T₁ hN ha ht hT
  rw [heq] at hpsi
  have hP₀_zero : (psi θ N T₀ hN).1 = 0 :=
    add_right_cancel ((zero_add (psi θ N T₁ hN).1).trans hpsi).symm
  exact (psi θ N T₀ hN).2 (by rw [hP₀_zero, nsmul_zero])

/-- Taking absolute values of `thetaTripleAdd T₀ T₁` yields a rational `θ`-triangle for `N`. -/
theorem thetaTripleAdd_abs_isThetaTriangle {θ : RationalCosineAngle} {N : ℕ}
    (T₀ T₁ : ThetaTriple θ N) (hN : 0 < N) (ha : T₀.a ≠ T₁.a)
    (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c)) (hT : thetaTripleT θ N T₀ T₁ ≠ 0) :
    IsThetaTriangle θ N |(thetaTripleAdd T₀ T₁ hN ha ht hT).a|
      |(thetaTripleAdd T₀ T₁ hN ha ht hT).b| |(thetaTripleAdd T₀ T₁ hN ha ht hT).c| :=
  abs_isThetaTriangle hN (thetaTripleAdd T₀ T₁ hN ha ht hT).prop

private lemma psi_add_psi_swap_eq_ptPos {θ : RationalCosineAngle} {N : ℕ}
    (T₀ : ThetaTriple θ N) (hN : 0 < N)
    (ha₀ : 0 < T₀.a) (hb₀ : 0 < T₀.b) (hc₀ : 0 < T₀.c) :
    (psi θ N T₀ hN).1 + (psi θ N ⟨T₀.b, T₀.a, T₀.c, swap_isThetaTriple T₀.prop⟩ hN).1 =
      ptPos θ N hN := by
  set T₀' : ThetaTriple θ N := ⟨T₀.b, T₀.a, T₀.c, swap_isThetaTriple T₀.prop⟩
  by_cases hab : T₀.a = T₀.b
  · have hswap_eq : T₀' = T₀ := by ext <;> simp [T₀', hab]
    rw [hswap_eq, ← two_nsmul]
    exact ((two_nsmul_psi_xCoord_and_squares T₀ hN).1 (by rw [hab]; ring)).1
  · have ht_swap : T₀.a * (T₀.a + T₀.c) ≠ T₀'.a * (T₀'.a + T₀'.c) := by
      dsimp only [T₀']
      intro heq
      have hfactor : (T₀.a - T₀.b) * (T₀.a + T₀.b + T₀.c) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hfactor with hsub | hsum
      · exact hab (sub_eq_zero.mp hsub)
      · linarith
    obtain ⟨h₂, hsum⟩ := add_psi_coords T₀ T₀' hN ht_swap
    have h1' := isThetaTriple_sq_sum T₀.prop
    have h2 := ((isThetaTriple_iff θ N T₀.a T₀.b T₀.c).mp T₀.prop).2
    have hsN : (θ.s : ℚ) * N = (T₀.a ^ 2 + T₀.b ^ 2 - T₀.c ^ 2) / 4 := by linarith
    have hrN : (θ.r : ℚ) * N = T₀.a * T₀.b / 2 := by linarith
    have hT_zero : thetaTripleT θ N T₀ T₀' = 0 := by
      rw [thetaTripleT_def]; dsimp only [T₀']
      linear_combination -(T₀.a * T₀.b + 2 * θ.r * N) * h2 + T₀.a * T₀.b * h1'
    set t₀ := T₀.a * (T₀.a + T₀.c)
    set t₁ := T₀'.a * (T₀'.a + T₀'.c)
    have hab_sub : T₀.a - T₀.b ≠ 0 := sub_ne_zero.mpr hab
    have habc_ne : T₀.a + T₀.b + T₀.c ≠ 0 := ne_of_gt (by positivity)
    have ht_diff : t₀ - t₁ = (T₀.a - T₀.b) * (T₀.a + T₀.b + T₀.c) := by
      dsimp only [t₀, t₁, T₀']; ring
    have hx₂_eq : (T₀.a - T₀'.a) ^ 2 * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) /
        (t₀ - t₁) ^ 2 = ((θ.r : ℚ) - θ.s) * N := by
      have hprod : (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) =
          (T₀.a + T₀.b + T₀.c) ^ 2 * (((θ.r : ℚ) - θ.s) * N) := by
        dsimp only [t₀, t₁, T₀']
        rw [show 2 * (θ.s : ℚ) * N = 2 * ((θ.s : ℚ) * N) by ring,
          sub_mul (θ.r : ℚ) (θ.s : ℚ) (N : ℚ), hsN, hrN]
        ring
      rw [show (T₀.a - T₀'.a) ^ 2 * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) =
        (T₀.a - T₀.b) ^ 2 * ((t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N)) by dsimp only [T₀']; ring,
        hprod, ht_diff]
      field_simp
    have hy₂_eq : (T₀.a - T₀'.a) * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) *
        thetaTripleT θ N T₀ T₀' / (t₀ - t₁) ^ 3 = 0 := by rw [hT_zero]; ring
    have hns_pos : (thetaCurve θ N).toAffine.Nonsingular (((θ.r : ℚ) - θ.s) * N) 0 :=
      hx₂_eq ▸ hy₂_eq ▸ h₂
    have hsome_pos : (psi θ N T₀ hN).1 + (psi θ N T₀' hN).1 =
        .some (((θ.r : ℚ) - θ.s) * N) 0 hns_pos := by
      rw [hsum, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx₂_eq, hy₂_eq⟩
    exact hsome_pos.trans (ptPos_eq θ N hN hns_pos).symm

/-- Automatic non-degeneracy for any two positive rational `θ`-triangles `T₀, T₁` that are
neither equal nor obtained from one another by swapping `a` and `b`: all hypotheses of
`thetaTripleAdd` (`0 < N`, `T₀.a ≠ T₁.a`, `t₀ ≠ t₁`, and `thetaTripleT θ N T₀ T₁ ≠ 0`) hold
automatically. -/
theorem thetaTriangleAdd_nondegenerate {θ : RationalCosineAngle} {N : ℕ}
    (T₀ T₁ : ThetaTriple θ N)
    (h₀ : IsThetaTriangle θ N T₀.a T₀.b T₀.c)
    (h₁ : IsThetaTriangle θ N T₁.a T₁.b T₁.c)
    (hne : ¬ (T₀ = T₁ ∨ (T₀.a = T₁.b ∧ T₀.b = T₁.a ∧ T₀.c = T₁.c))) :
    0 < N ∧ T₀.a ≠ T₁.a ∧ T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c) ∧
      thetaTripleT θ N T₀ T₁ ≠ 0 := by
  obtain ⟨ha₀, hb₀, hc₀, _⟩ := (isThetaTriangle_iff θ N T₀.a T₀.b T₀.c).mp h₀
  obtain ⟨ha₁, hb₁, hc₁, _⟩ := (isThetaTriangle_iff θ N T₁.a T₁.b T₁.c).mp h₁
  obtain ⟨h0_1, h0_2⟩ := (isThetaTriple_iff θ N T₀.a T₀.b T₀.c).mp T₀.prop
  obtain ⟨h1_1, h1_2⟩ := (isThetaTriple_iff θ N T₁.a T₁.b T₁.c).mp T₁.prop
  have hr_pos : (0 : ℚ) < θ.r := θ.r_rat_pos
  have hN : 0 < N := by
    have hprod_pos : (0 : ℚ) < 2 * (θ.r : ℚ) * N := by rw [← h0_2]; positivity
    have hN_rat : (0 : ℚ) < N := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℚ) ≤ 2 * θ.r) hle]
    exact_mod_cast hN_rat
  have ha_ne : T₀.a ≠ T₁.a := by
    intro ha_eq
    apply hne; left
    have hb_eq : T₀.b = T₁.b :=
      mul_left_cancel₀ (ne_of_gt ha₀) (by rw [h0_2, ha_eq, h1_2])
    have hc_sq : T₀.c ^ 2 = T₁.c ^ 2 := by rw [← h0_1, ← h1_1, ha_eq, hb_eq]
    have hc_eq : T₀.c = T₁.c := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hc_eq | hc_neg
      · exact hc_eq
      · exfalso; linarith
    ext <;> [exact ha_eq; exact hb_eq; exact hc_eq]
  obtain ⟨x₀, y₀, hns₀, hsome₀, hx₀_pos, hy₀_pos⟩ :=
    psi_pos_of_isThetaTriangle T₀ hN ha₀ hb₀ hc₀
  obtain ⟨x₁, y₁, hns₁, hsome₁, hx₁_pos, hy₁_pos⟩ :=
    psi_pos_of_isThetaTriangle T₁ hN ha₁ hb₁ hc₁
  obtain ⟨_, hsome₀_alt, _, _⟩ := psi_alt_simplified T₀ hN
  obtain ⟨_, hsome₁_alt, _, _⟩ := psi_alt_simplified T₁ hN
  have hx₀_eq : x₀ = (T₀.a * (T₀.a + T₀.c) - 2 * θ.s * N) / 2 := by
    rw [hsome₀, WeierstrassCurve.Affine.Point.some.injEq] at hsome₀_alt
    linarith [hsome₀_alt.1]
  have hx₁_eq : x₁ = (T₁.a * (T₁.a + T₁.c) - 2 * θ.s * N) / 2 := by
    rw [hsome₁, WeierstrassCurve.Affine.Point.some.injEq] at hsome₁_alt
    linarith [hsome₁_alt.1]
  have ht_ne : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c) := by
    intro ht_eq
    apply hne; left
    have hx_eq : x₀ = x₁ := by rw [hx₀_eq, hx₁_eq, ht_eq]
    have hns₀' : (thetaCurve θ N).toAffine.Nonsingular x₁ y₀ := hx_eq ▸ hns₀
    have hsome₀' : (psi θ N T₀ hN).1 = .some x₁ y₀ hns₀' := by
      rw [hsome₀, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx_eq, rfl⟩
    rcases thetaCurve_point_eq_or_eq_neg_of_X_eq hns₀' hns₁ with hpt_eq | hpt_neg
    · apply (nonTwoTorsionEquivThetaTriple θ N hN).symm.injective
      rw [nonTwoTorsionEquivThetaTriple_symm_apply, nonTwoTorsionEquivThetaTriple_symm_apply]
      exact Subtype.ext (hsome₀'.trans (hpt_eq.trans hsome₁.symm))
    · rw [WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq, thetaCurve_negY] at hpt_neg
      exfalso; linarith [hpt_neg.2]
  refine ⟨hN, ha_ne, ht_ne, ?_⟩
  intro hT_zero
  obtain ⟨h₂, hsum⟩ := add_psi_coords T₀ T₁ hN ht_ne
  set t₀ := T₀.a * (T₀.a + T₀.c)
  set t₁ := T₁.a * (T₁.a + T₁.c)
  set x₂ := (T₀.a - T₁.a) ^ 2 * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) / (t₀ - t₁) ^ 2
  have hy₂_zero : (T₀.a - T₁.a) * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) *
      thetaTripleT θ N T₀ T₁ / (t₀ - t₁) ^ 3 = 0 := by rw [hT_zero]; ring
  have ht₀_pos : 0 < t₀ - 2 * θ.s * N := by dsimp only [t₀]; linarith [hx₀_eq, hx₀_pos]
  have ht₁_pos : 0 < t₁ - 2 * θ.s * N := by dsimp only [t₁]; linarith [hx₁_eq, hx₁_pos]
  have ha_sq_pos : 0 < (T₀.a - T₁.a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha_ne)
  have ht_sq_pos : 0 < (t₀ - t₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht_ne)
  have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; positivity
  have hns₂' : (thetaCurve θ N).toAffine.Nonsingular x₂ 0 := hy₂_zero ▸ h₂
  have heq₂ := (thetaCurve_equation_factored_iff θ N x₂ 0).mp hns₂'.1
  have hN_rat_pos : (0 : ℚ) < N := by exact_mod_cast hN
  have hfac1_pos : 0 < x₂ + ((θ.r : ℚ) + θ.s) * N :=
    add_pos hx₂_pos (mul_pos θ.r_add_s_rat_pos hN_rat_pos)
  have hx₂_val : x₂ = ((θ.r : ℚ) - θ.s) * N := by
    have hprod_zero :
        (x₂ * (x₂ + ((θ.r : ℚ) + θ.s) * N)) * (x₂ - ((θ.r : ℚ) - θ.s) * N) = 0 := by
      linear_combination -heq₂
    rcases mul_eq_zero.mp hprod_zero with hleft | hright
    · exfalso; exact ne_of_gt (mul_pos hx₂_pos hfac1_pos) hleft
    · exact sub_eq_zero.mp hright
  have hns_pos : (thetaCurve θ N).toAffine.Nonsingular (((θ.r : ℚ) - θ.s) * N) 0 :=
    hx₂_val ▸ hns₂'
  have hsum_ptPos : (psi θ N T₀ hN).1 + (psi θ N T₁ hN).1 = ptPos θ N hN := by
    have hsome_pos : (psi θ N T₀ hN).1 + (psi θ N T₁ hN).1 =
        .some (((θ.r : ℚ) - θ.s) * N) 0 hns_pos := by
      rw [hsum, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx₂_val, hy₂_zero⟩
    exact hsome_pos.trans (ptPos_eq θ N hN hns_pos).symm
  have hswap_ptPos := psi_add_psi_swap_eq_ptPos T₀ hN ha₀ hb₀ hc₀
  have hP₁_eq : (psi θ N T₁ hN).1 =
      (psi θ N ⟨T₀.b, T₀.a, T₀.c, swap_isThetaTriple T₀.prop⟩ hN).1 :=
    add_left_cancel (hsum_ptPos.trans hswap_ptPos.symm)
  have hT₁_eq : T₁ = ⟨T₀.b, T₀.a, T₀.c, swap_isThetaTriple T₀.prop⟩ := by
    apply (nonTwoTorsionEquivThetaTriple θ N hN).symm.injective
    rw [nonTwoTorsionEquivThetaTriple_symm_apply, nonTwoTorsionEquivThetaTriple_symm_apply]
    exact Subtype.ext hP₁_eq
  apply hne; right
  rw [hT₁_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete non-vacuity witness for `thetaTriangleAdd_nondegenerate`: `(3, 8, 7)` and its Fermat
iterate `(55 / 14, 336 / 55, 4129 / 770)` for `θ = π / 3`, `N = 6` satisfy all non-degeneracy
hypotheses of `thetaTripleAdd`. -/
theorem nondegenerate_thetaTriplePiDivThreeSix_fermatStep :
    let T₀ := thetaTriplePiDivThreeSix
    let T₁ := fermatStep thetaTriplePiDivThreeSix (by decide) (by norm_num)
    0 < 6 ∧ T₀.a ≠ T₁.a ∧ T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c) ∧
      thetaTripleT RationalCosineAngle.piDivThree 6 T₀ T₁ ≠ 0 := by
  intro T₀ T₁
  have hT₁_coords : (T₁.a, T₁.b, T₁.c) = (55 / 14, 336 / 55, 4129 / 770) :=
    fermatStep_thetaTriplePiDivThreeSix
  rw [Prod.mk.injEq, Prod.mk.injEq] at hT₁_coords
  rcases hT₁_coords with ⟨ha₁, hb₁, hc₁⟩
  apply thetaTriangleAdd_nondegenerate T₀ T₁
  · rw [isThetaTriangle_iff]
    exact ⟨by simp [T₀], by simp [T₀], by simp [T₀], T₀.prop⟩
  · rw [isThetaTriangle_iff, ha₁, hb₁, hc₁]
    exact ⟨by norm_num, by norm_num, by norm_num, ha₁ ▸ hb₁ ▸ hc₁ ▸ T₁.prop⟩
  · rintro (heq | ⟨hswap_a, _, _⟩)
    · have ha_eq : T₀.a = T₁.a := congrArg ThetaTriple.a heq
      dsimp only [T₀] at ha_eq; rw [thetaTriplePiDivThreeSix_a, ha₁] at ha_eq; norm_num at ha_eq
    · dsimp only [T₀] at hswap_a; rw [thetaTriplePiDivThreeSix_a, hb₁] at hswap_a
      norm_num at hswap_a

end TripleAddition

end Papers.arxiv_2012_13451
