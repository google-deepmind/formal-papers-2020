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

public import Papers.arxiv_2012_13451.FermatIteration
public import Papers.arxiv_2012_13451.TripleAddition

import Mathlib.Data.Rat.Squarefree
import Mathlib.Tactic.IntervalCases

/-!
# Source Discrepancy Counterexamples for `arXiv:2012.13451v1`

This module formalizes concrete Lean 4 counterexamples on genuine `RationalCosineAngle`,
`IsThetaTriple`, `IsThetaTriangle`, and `ThetaTriple` carriers verifying the exact boundaries of
four printed claims and intermediate proof steps in `main.tex`
(`arXiv:2012.13451v1`):

1. **Equal-leg criterion (`crite`, lines 351–369)**: `errata_crite_piDivThree_one` shows that for
   $\theta = \pi / 3$ ($r = 2, s = 1$) and $N = 1$, the equilateral rational $(\pi / 3)$-triple
   $(2, 2, 2)$ satisfies $|a| = |b|$, even though $2 r (r + s) = 12$ is not a rational square.
2. **Sign of $d_n = b_n^2 - a_n^2$ (`eq4a` and `eq5`, lines 466–480)**:
   `errata_eq4a_sign_piDivThree_six` shows that for $\theta = \pi / 3$, $N = 6$, and the rational
   $(\pi / 3)$-triangle $(8, 3, 7)$, $b_0^2 - a_0^2 = -55$ whereas the principal square root on the
   right-hand side equals $55$.
3. **Case 1 of Theorem `fer2` ($u$ even, lines 485–503)**:
   `errata_fer2_case1_odd_N_and_valuation_gap` constructs two explicit squarefree-$N$ rational
   $\theta$-triangles with even third-side numerator:
   * $\theta = \arccos(-1 / 8)$ ($r = 8, s = -1$), $N = 1$ (odd), triple $(4, 4, 6)$;
   * $\theta = \arccos(11 / 16)$ ($r = 16, s = 11$), $N = 1$, triple $(8, 4, 6)$, where
     $v_2(d_0^2) = 8 \neq 7 = v_2(c_0^4 + 16 N^2 (r^2 - s^2))$ and $|c_1| = |c_0| = 6$.
4. **Printed triple-addition formulas (`t5` and `fer6`, lines 601–625)**:
   `printedThetaTripleT`, `printedThetaTripleAddRaw`, and `errata_t5_fer6_printed_formula` verify
   on $\theta = \pi / 3$, $N = 6$, $T_0 = (3, 8, 7)$, and $T_1 = (55 / 14, 336 / 55, 4129 / 770)$
   that the printed sign $+ t_0 t_1$ in $T$ and exponent $(t_0 - t_1)^2$ in the numerator of $c_2$
   fail `IsThetaTriple`, whereas `thetaTripleAdd` succeeds.

## Main declarations

* `Papers.arxiv_2012_13451.errata_crite_piDivThree_one`
* `Papers.arxiv_2012_13451.errata_eq4a_sign_piDivThree_six`
* `Papers.arxiv_2012_13451.errata_fer2_case1_odd_N_and_valuation_gap`
* `Papers.arxiv_2012_13451.printedThetaTripleT`,
  `Papers.arxiv_2012_13451.printedThetaTripleT_def`,
  `Papers.arxiv_2012_13451.printedThetaTripleAddRaw`,
  `Papers.arxiv_2012_13451.printedThetaTripleAddRaw_def`,
  `Papers.arxiv_2012_13451.errata_t5_fer6_printed_formula`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  `crite` (lines 351–369), `eq4a` (lines 466–471), `eq5` (lines 476–480),
  `fer2` Case 1 (lines 485–503), `t5` (lines 601–604), `fer6` (lines 613–626).
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### Arithmetic helpers for concrete counterexamples -/

section Helpers

private lemma squarefree_six : Squarefree (6 : ℕ) := by
  rintro x ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp at hk
  · have hx : x ≤ 6 := by nlinarith
    interval_cases x
    · simp at hk
    · exact isUnit_one
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega

private lemma not_isSquare_twelve_rat : ¬ IsSquare (12 : ℚ) := by
  rw [show (12 : ℚ) = ((12 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff]
  rintro ⟨k, hk⟩
  have hk_le : k ≤ 4 := by nlinarith
  interval_cases k <;> omega

private lemma padicValRat_two_pow_mul_nat (k n : ℕ) (hn_odd : ¬ 2 ∣ n) :
    padicValRat 2 ((2 : ℚ) ^ k * (n : ℚ)) = (k : ℤ) := by
  have h2_val : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by decide)
  have hn_ne_nat : n ≠ 0 := fun h0 ↦ hn_odd (h0 ▸ dvd_zero 2)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne_nat
  have h2_pow_ne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [padicValRat.mul h2_pow_ne hn_ne, padicValRat.pow, h2_val,
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hn_odd]
  ring

end Helpers

/-! ### Counterexample to Remark `crite` (`main.tex` lines 351–369) -/

section RemarkCrite

/-- Counterexample to the necessity of `IsSquare (2 * r * (r + s))` in Remark `crite` (`main.tex`
lines 351–369): for `θ = π / 3` (`r = 2, s = 1`) and `N = 1` (`Squarefree 1`, `0 < 1`), the
equilateral rational `(π / 3)`-triple `(2, 2, 2)` satisfies `IsThetaTriple θ 1 2 2 2` and
`|(2 : ℚ)| = |(2 : ℚ)|`, whereas `2 * (θ.r : ℚ) * (θ.r + θ.s) = 12` is not a rational square. -/
theorem errata_crite_piDivThree_one :
    let θ := RationalCosineAngle.piDivThree
    Squarefree (1 : ℕ) ∧ (0 : ℕ) < 1 ∧
      IsThetaTriple θ 1 2 2 2 ∧ |(2 : ℚ)| = |(2 : ℚ)| ∧
      ¬ IsSquare (2 * (θ.r : ℚ) * (θ.r + θ.s)) := by
  intro θ
  refine ⟨squarefree_one, by decide, ?_, rfl, ?_⟩
  · rw [isThetaTriple_iff]
    dsimp only [θ]
    norm_num
  · have hval : 2 * (θ.r : ℚ) * (θ.r + θ.s) = 12 := by simp [θ]; norm_num
    rw [hval]
    exact not_isSquare_twelve_rat

end RemarkCrite

/-! ### Counterexample to the sign in `(eq4a)` and `(eq5)` (`main.tex` lines 466–480) -/

section SignedDenom

/-- Counterexample to the positive square-root identity `d_n := b_n ^ 2 - a_n ^ 2 = √(...)` in
equations `(eq4a)` and `(eq5)` (`main.tex` lines 466–480): for `θ = π / 3` (`r = 2, s = 1`),
`N = 6` (`Squarefree 6`, `0 < 6`), and the rational `(π / 3)`-triangle `(8, 3, 7)`
(`IsThetaTriangle θ 6 8 3 7`), `b_0 ^ 2 - a_0 ^ 2 = -55` whereas the principal real square root
on the right-hand side equals `55`. -/
theorem errata_eq4a_sign_piDivThree_six :
    let θ := RationalCosineAngle.piDivThree
    Squarefree (6 : ℕ) ∧ (0 : ℕ) < 6 ∧
      IsThetaTriangle θ 6 8 3 7 ∧
      ((3 : ℚ) ^ 2 - 8 ^ 2 : ℝ) ≠
        √((7 : ℝ) ^ 4 + 8 * θ.s * 6 * 7 ^ 2 -
          16 * 6 ^ 2 * ((θ.r : ℝ) ^ 2 - θ.s ^ 2)) := by
  intro θ
  refine ⟨squarefree_six, by decide, ?_, ?_⟩
  · rw [isThetaTriangle_iff, isThetaTriple_iff]
    dsimp only [θ]
    norm_num
  · have hrad :
        (7 : ℝ) ^ 4 + 8 * (θ.s : ℝ) * 6 * 7 ^ 2 -
          16 * 6 ^ 2 * ((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2) = (55 : ℝ) ^ 2 := by
      simp [θ]
      norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num

end SignedDenom

/-! ### Counterexamples to Case 1 of Theorem `fer2` (`main.tex` lines 485–503) -/

section Fer2Case1

/-- Counterexamples to two intermediate assertions in Case 1 of the proof of Theorem `fer2`
(`main.tex` lines 485–503) when `|c_n| = u / v` has even numerator `u`:
* **(a) Odd `N` with even `u`**: for `θ = arccos(-1 / 8)` (`r = 8, s = -1`) and `N = 1`
  (`Squarefree 1`, `0 < 1`, `¬ Even 1`), `(4, 4, 6)` is a rational `θ`-triangle for `N = 1` with
  even third-side numerator `6`.
* **(b) `2`-adic valuation gap and non-decreasing `2`-adic exponent**: for
  `θ = arccos(11 / 16)` (`r = 16, s = 11`), `N = 1`, and `T₀ = (8, 4, 6)`, we have
  `v₂(d₀ ^ 2) = v₂(2304) = 8 ≠ 7 = v₂(3456) = v₂(c₀ ^ 4 + 16 N ^ 2 (r ^ 2 - s ^ 2))`, and a
  single `fermatStep` yields `|(fermatStep T₀ ...).c| = |-6| = 6 = |T₀.c|`. -/
theorem errata_fer2_case1_odd_N_and_valuation_gap :
    (let θ_a : RationalCosineAngle := ⟨8, -1, by norm_num, by decide⟩
     Squarefree (1 : ℕ) ∧ (0 : ℕ) < 1 ∧ ¬ Even (1 : ℕ) ∧
       IsThetaTriangle θ_a 1 4 4 6 ∧ (6 : ℚ).num % 2 = 0) ∧
    (let θ_b : RationalCosineAngle := ⟨16, 11, by norm_num, by decide⟩
     let T₀ : ThetaTriple θ_b 1 := ⟨8, 4, 6, by rw [isThetaTriple_iff]; norm_num⟩
     Squarefree (1 : ℕ) ∧ (0 : ℕ) < 1 ∧
       IsThetaTriangle θ_b 1 T₀.a T₀.b T₀.c ∧
       T₀.b ^ 2 - T₀.a ^ 2 ≠ 0 ∧
       T₀.c.num % 2 = 0 ∧
       padicValRat 2 (fermatDenom T₀ ^ 2) ≠
         padicValRat 2 (T₀.c ^ 4 + 16 * (1 : ℚ) ^ 2 * ((θ_b.r : ℚ) ^ 2 - θ_b.s ^ 2)) ∧
       |(fermatStep T₀ (by decide) (by norm_num)).c| = |T₀.c|) := by
  refine ⟨?_, ?_⟩
  · intro θ_a
    refine ⟨squarefree_one, by decide, by decide, ?_, by decide⟩
    rw [isThetaTriangle_iff, isThetaTriple_iff]
    norm_num
  · intro θ_b T₀
    refine ⟨squarefree_one, by decide, ?_, by norm_num, by decide, ?_, ?_⟩
    · rw [isThetaTriangle_iff]
      exact ⟨by norm_num, by norm_num, by norm_num, T₀.prop⟩
    · have hden_sq : fermatDenom T₀ ^ 2 = (2 : ℚ) ^ 8 * ((9 : ℕ) : ℚ) := by
        rw [fermatDenom_def]
        dsimp only [T₀]
        norm_num
      have hnum_eq :
          T₀.c ^ 4 + 16 * (1 : ℚ) ^ 2 * ((θ_b.r : ℚ) ^ 2 - θ_b.s ^ 2) =
            (2 : ℚ) ^ 7 * ((27 : ℕ) : ℚ) := by
        dsimp only [T₀, θ_b]
        norm_num
      rw [hden_sq, hnum_eq, padicValRat_two_pow_mul_nat 8 9 (by decide),
        padicValRat_two_pow_mul_nat 7 27 (by decide)]
      decide
    · rw [fermatStep_c]
      dsimp only [T₀, θ_b]
      norm_num

end Fer2Case1

/-! ### Counterexample to the printed formulas in `(t5)` and `fer6` (`main.tex` lines 601–625) -/

section PrintedTripleAddition

/-- Printed auxiliary quantity `T` from equation `(t5)` (`main.tex` line 603), which writes
`+ t₀ * t₁` in place of `- t₀ * t₁`. -/
@[expose]
def printedThetaTripleT (θ : RationalCosineAngle) (N : ℕ) (T₀ T₁ : ThetaTriple θ N) : ℚ :=
  let t₀ := T₀.a * (T₀.a + T₀.c)
  let t₁ := T₁.a * (T₁.a + T₁.c)
  4 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 + t₀ * t₁ + T₀.a * T₁.a * (t₀ + t₁ - 4 * θ.s * N)

/-- Unfolded formula for `printedThetaTripleT`. -/
theorem printedThetaTripleT_def (θ : RationalCosineAngle) (N : ℕ) (T₀ T₁ : ThetaTriple θ N) :
    printedThetaTripleT θ N T₀ T₁ =
      4 * (θ.r : ℚ) ^ 2 * (N : ℚ) ^ 2 +
        T₀.a * (T₀.a + T₀.c) * (T₁.a * (T₁.a + T₁.c)) +
        T₀.a * T₁.a *
          (T₀.a * (T₀.a + T₀.c) + T₁.a * (T₁.a + T₁.c) - 4 * θ.s * N) := rfl

/-- Printed triple `(a₂, b₂, c₂)` from Theorem `fer6` (`main.tex` lines 620–621), using
`printedThetaTripleT` and `(t₀ - t₁) ^ 2` in the numerator of `c₂`. -/
@[expose]
def printedThetaTripleAddRaw (θ : RationalCosineAngle) (N : ℕ)
    (T₀ T₁ : ThetaTriple θ N) : ℚ × ℚ × ℚ :=
  let t₀ := T₀.a * (T₀.a + T₀.c)
  let t₁ := T₁.a * (T₁.a + T₁.c)
  let T := printedThetaTripleT θ N T₀ T₁
  let a₂ := T / ((T₀.a - T₁.a) * (t₀ - t₁))
  (a₂, 2 * θ.r * N / a₂,
    ((T₀.a - T₁.a) ^ 4 * (t₀ - 2 * θ.s * N) ^ 2 * (t₁ - 2 * θ.s * N) ^ 2 +
      ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (t₀ - t₁) ^ 2 * (N : ℚ) ^ 2) /
      ((T₀.a - T₁.a) * (t₀ - t₁) * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) * T))

/-- Unfolded formula for `printedThetaTripleAddRaw`. -/
theorem printedThetaTripleAddRaw_def (θ : RationalCosineAngle) (N : ℕ)
    (T₀ T₁ : ThetaTriple θ N) :
    printedThetaTripleAddRaw θ N T₀ T₁ =
      let t₀ := T₀.a * (T₀.a + T₀.c)
      let t₁ := T₁.a * (T₁.a + T₁.c)
      let T := printedThetaTripleT θ N T₀ T₁
      let a₂ := T / ((T₀.a - T₁.a) * (t₀ - t₁))
      (a₂, 2 * θ.r * N / a₂,
        ((T₀.a - T₁.a) ^ 4 * (t₀ - 2 * θ.s * N) ^ 2 * (t₁ - 2 * θ.s * N) ^ 2 +
          ((θ.r : ℚ) ^ 2 - θ.s ^ 2) * (t₀ - t₁) ^ 2 * (N : ℚ) ^ 2) /
          ((T₀.a - T₁.a) * (t₀ - t₁) * (t₀ - 2 * θ.s * N) * (t₁ - 2 * θ.s * N) * T)) := rfl

/-- Counterexample to the printed triple-addition formulas in equation `(t5)` and Theorem `fer6`
(`main.tex` lines 601–625): for `θ = π / 3`, `N = 6`, `T₀ = thetaTriplePiDivThreeSix`
(`(3, 8, 7)`), and `T₁ = fermatStep T₀ (by decide) (by dsimp only [T₀]; norm_num)`
(`(55 / 14, 336 / 55, 4129 / 770)`), defining `T_printed` with `+ t₀ * t₁` and
`(a_2_printed, b_2_printed, c_2_printed)` with `(t₀ - t₁) ^ 2` fails
`IsThetaTriple θ 6 a_2_printed b_2_printed c_2_printed`, whereas `thetaTripleAdd` produces a valid
distinct rational `(π / 3)`-triple for `N = 6`. -/
theorem errata_t5_fer6_printed_formula :
    let θ := RationalCosineAngle.piDivThree
    let T₀ := thetaTriplePiDivThreeSix
    let T₁ := fermatStep T₀ (by decide) (by dsimp only [T₀]; norm_num)
    let printed := printedThetaTripleAddRaw θ 6 T₀ T₁
    ¬ IsThetaTriple θ 6 printed.1 printed.2.1 printed.2.2 ∧
      ∃ (hN : 0 < 6) (ha : T₀.a ≠ T₁.a)
        (ht : T₀.a * (T₀.a + T₀.c) ≠ T₁.a * (T₁.a + T₁.c))
        (hT : thetaTripleT θ 6 T₀ T₁ ≠ 0),
        let T₂ := thetaTripleAdd T₀ T₁ hN ha ht hT
        IsThetaTriple θ 6 T₂.a T₂.b T₂.c ∧ T₂ ≠ T₀ ∧ T₂ ≠ T₁ := by
  intro θ T₀ T₁ printed
  refine ⟨?_, ?_⟩
  · have hT₁ : (T₁.a, T₁.b, T₁.c) = (55 / 14, 336 / 55, 4129 / 770) :=
      fermatStep_thetaTriplePiDivThreeSix
    rw [Prod.mk.injEq, Prod.mk.injEq] at hT₁
    rcases hT₁ with ⟨ha₁, _, hc₁⟩
    rw [isThetaTriple_iff]
    dsimp only [printed, printedThetaTripleAddRaw, printedThetaTripleT]
    simp only [θ, T₀, RationalCosineAngle.piDivThree_r, RationalCosineAngle.piDivThree_s,
      thetaTriplePiDivThreeSix_a, thetaTriplePiDivThreeSix_c, ha₁, hc₁]
    norm_num
  · obtain ⟨hN, ha, ht, hT⟩ := nondegenerate_thetaTriplePiDivThreeSix_fermatStep
    exact ⟨hN, ha, ht, hT,
      thetaTripleAdd_isThetaTriple T₀ T₁ hN ha ht hT,
      thetaTripleAdd_ne_left T₀ T₁ hN ha ht hT,
      thetaTripleAdd_ne_right T₀ T₁ hN ha ht hT⟩

end PrintedTripleAddition

end Papers.arxiv_2012_13451
