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

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Data.Rat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Congruent Numbers, Rational-Cosine Angles, and Rational $\theta$-Triples

This module formalizes the geometric and arithmetic foundations for $\theta$-congruent numbers:

1. **Classical congruent numbers**: `IsRationalRightTriangle` and `IsCongruentNumber`.
2. **Angles with rational cosine**: `RationalCosineAngle` representing $\theta \in (0, \pi)$ with
   $\cos \theta = s / r$ ($r, s \in \mathbb{Z}$, $|s| < r$, $\gcd(r, s) = 1$), canonical angles
   `piDivTwo`, `piDivThree`, `twoPiDivThree`, and the bijection `realAngleEquiv` with
   $\{\theta \in (0, \pi) : \cos \theta \in \mathbb{Q}\}$.
3. **Rational $\theta$-triples and $\theta$-triangles**: `IsThetaTriple`, `IsThetaTriangle`,
   `IsThetaCongruent`, `ThetaTriple` with negation and concrete examples,
   `isThetaTriangle_area_iff`, `isThetaCongruent_piDivTwo_iff`, and the equal-leg and
   equilateral criteria (`isThetaTriple_eq_abs_legs_iff`, `exists_isThetaTriangle_equilateral_iff`).

## Main declarations

* `Papers.arxiv_2012_13451.IsRationalRightTriangle`,
  `Papers.arxiv_2012_13451.IsCongruentNumber`
* `Papers.arxiv_2012_13451.RationalCosineAngle`,
  `Papers.arxiv_2012_13451.RationalCosineAngle.piDivTwo`,
  `Papers.arxiv_2012_13451.RationalCosineAngle.piDivThree`,
  `Papers.arxiv_2012_13451.RationalCosineAngle.twoPiDivThree`,
  `Papers.arxiv_2012_13451.RationalCosineAngle.theta`,
  `Papers.arxiv_2012_13451.RationalCosineAngle.ofRealAngle`,
  `Papers.arxiv_2012_13451.RationalCosineAngle.realAngleEquiv`
* `Papers.arxiv_2012_13451.IsThetaTriple`, `Papers.arxiv_2012_13451.IsThetaTriangle`,
  `Papers.arxiv_2012_13451.IsThetaCongruent`, `Papers.arxiv_2012_13451.ThetaTriple`,
  `Papers.arxiv_2012_13451.thetaTriplePiDivThreeSix`,
  `Papers.arxiv_2012_13451.thetaTriplePiDivTwoSix`,
  `Papers.arxiv_2012_13451.isThetaTriple_ne_zero`,
  `Papers.arxiv_2012_13451.abs_isThetaTriangle`,
  `Papers.arxiv_2012_13451.swap_isThetaTriple`,
  `Papers.arxiv_2012_13451.swap_isThetaTriangle`,
  `Papers.arxiv_2012_13451.mul_sq_isThetaTriple`,
  `Papers.arxiv_2012_13451.mul_sq_isThetaCongruent`,
  `Papers.arxiv_2012_13451.isThetaTriangle_area_iff`,
  `Papers.arxiv_2012_13451.isThetaCongruent_piDivTwo_iff`,
  `Papers.arxiv_2012_13451.not_exists_isThetaTriple_neg_legs`,
  `Papers.arxiv_2012_13451.isThetaTriple_eq_abs_legs_iff`,
  `Papers.arxiv_2012_13451.isThetaTriangle_equilateral_eq`,
  `Papers.arxiv_2012_13451.exists_isThetaTriangle_equilateral_iff`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  `intro`, `eq2`, `crite`.

## Formalization notes

* In `crite`, the characterization of rational $\theta$-triples with $|a| = |b|$ asks for both
  $2r(r-s)$ and $2r(r+s)$ to be squares and writes an $a = -b$ branch with $2rN = a^2$;
  for $N > 0$, $a = -b$ is impossible (`not_exists_isThetaTriple_neg_legs`) and the sharp
  necessary and sufficient condition is that $2rN$ and $2r(r-s)$ are rational squares
  (`isThetaTriple_eq_abs_legs_iff`).
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### Classical congruent numbers -/

section ClassicalCongruent

/-- A rational right triangle of area `N` is a triple `(a, b, c)` of positive rationals with
`a < b < c`, `a ^ 2 + b ^ 2 = c ^ 2`, and `a * b = 2 * N`. -/
@[expose]
def IsRationalRightTriangle (N : ℕ) (a b c : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * N

/-- Unfolded equality for `IsRationalRightTriangle`. -/
theorem isRationalRightTriangle_def (N : ℕ) (a b c : ℚ) :
    IsRationalRightTriangle N a b c =
      (0 < a ∧ 0 < b ∧ 0 < c ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * N) := rfl

/-- Characterization of `IsRationalRightTriangle`. -/
@[simp, grind =]
theorem isRationalRightTriangle_iff (N : ℕ) (a b c : ℚ) :
    IsRationalRightTriangle N a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * N := Iff.rfl

/-- A natural number `N` is a congruent number if `0 < N` and there exists a rational right
triangle of area `N`. -/
@[expose]
def IsCongruentNumber (N : ℕ) : Prop :=
  0 < N ∧ ∃ a b c : ℚ, IsRationalRightTriangle N a b c

/-- Unfolded equality for `IsCongruentNumber`. -/
theorem isCongruentNumber_def (N : ℕ) :
    IsCongruentNumber N = (0 < N ∧ ∃ a b c : ℚ, IsRationalRightTriangle N a b c) := rfl

/-- Characterization of `IsCongruentNumber`. -/
theorem isCongruentNumber_iff (N : ℕ) :
    IsCongruentNumber N ↔ 0 < N ∧ ∃ a b c : ℚ, IsRationalRightTriangle N a b c := Iff.rfl

end ClassicalCongruent

/-! ### Angles with rational cosine -/

/-- An angle `θ ∈ (0, π)` with rational cosine `cos θ = s / r`, uniquely normalized by coprime
integers `r, s : ℤ` with `|s| < r`. -/
@[ext]
structure RationalCosineAngle where
  /-- Denominator `r` of `cos θ = s / r`. -/
  r : ℤ
  /-- Numerator `s` of `cos θ = s / r`. -/
  s : ℤ
  /-- Strict bound `|s| < r` ensuring `0 < r` and `-1 < s / r < 1`. -/
  abs_s_lt_r : |s| < r
  /-- Coprimality `gcd(|r|, |s|) = 1` normalizing the representation. -/
  coprime : Nat.Coprime r.natAbs s.natAbs

namespace RationalCosineAngle

/-- The right angle `π / 2`, represented by `(r, s) = (1, 0)`. -/
@[expose] def piDivTwo : RationalCosineAngle := ⟨1, 0, by norm_num, by decide⟩
@[simp] theorem piDivTwo_r : piDivTwo.r = 1 := rfl
@[simp] theorem piDivTwo_s : piDivTwo.s = 0 := rfl

/-- The angle `π / 3`, represented by `(r, s) = (2, 1)`. -/
@[expose] def piDivThree : RationalCosineAngle := ⟨2, 1, by norm_num, by decide⟩
@[simp] theorem piDivThree_r : piDivThree.r = 2 := rfl
@[simp] theorem piDivThree_s : piDivThree.s = 1 := rfl

/-- The angle `2 * π / 3`, represented by `(r, s) = (2, -1)`. -/
@[expose] def twoPiDivThree : RationalCosineAngle := ⟨2, -1, by norm_num, by decide⟩
@[simp] theorem twoPiDivThree_r : twoPiDivThree.r = 2 := rfl
@[simp] theorem twoPiDivThree_s : twoPiDivThree.s = -1 := rfl

/-- The denominator `θ.r` is strictly positive in `ℤ`. -/
theorem r_pos (θ : RationalCosineAngle) : 0 < θ.r :=
  lt_of_le_of_lt (abs_nonneg θ.s) θ.abs_s_lt_r

/-- The denominator `θ.r` is nonzero in `ℤ`. -/
theorem r_ne_zero (θ : RationalCosineAngle) : θ.r ≠ 0 := ne_of_gt θ.r_pos

/-- The sum `θ.r + θ.s` is strictly positive in `ℤ`. -/
theorem r_add_s_pos (θ : RationalCosineAngle) : 0 < θ.r + θ.s := by
  have h := abs_lt.mp θ.abs_s_lt_r; omega

/-- The difference `θ.r - θ.s` is strictly positive in `ℤ`. -/
theorem r_sub_s_pos (θ : RationalCosineAngle) : 0 < θ.r - θ.s := by
  have h := abs_lt.mp θ.abs_s_lt_r; omega

/-- The quantity `θ.r ^ 2 - θ.s ^ 2` is strictly positive in `ℤ`. -/
theorem r_sq_sub_s_sq_pos (θ : RationalCosineAngle) : 0 < θ.r ^ 2 - θ.s ^ 2 := by
  have h := mul_pos θ.r_add_s_pos θ.r_sub_s_pos; linarith

/-- The denominator `θ.r` is strictly positive in `ℚ`. -/
theorem r_rat_pos (θ : RationalCosineAngle) : (0 : ℚ) < θ.r := by exact_mod_cast θ.r_pos

/-- The denominator `θ.r` is nonzero in `ℚ`. -/
theorem r_rat_ne_zero (θ : RationalCosineAngle) : (θ.r : ℚ) ≠ 0 := ne_of_gt θ.r_rat_pos

/-- The sum `θ.r + θ.s` is strictly positive in `ℚ`. -/
theorem r_add_s_rat_pos (θ : RationalCosineAngle) : (0 : ℚ) < (θ.r : ℚ) + θ.s := by
  exact_mod_cast θ.r_add_s_pos

/-- The difference `θ.r - θ.s` is strictly positive in `ℚ`. -/
theorem r_sub_s_rat_pos (θ : RationalCosineAngle) : (0 : ℚ) < (θ.r : ℚ) - θ.s := by
  exact_mod_cast θ.r_sub_s_pos

/-- The quantity `θ.r ^ 2 - θ.s ^ 2` is strictly positive in `ℚ`. -/
theorem r_sq_sub_s_sq_rat_pos (θ : RationalCosineAngle) :
    (0 : ℚ) < (θ.r : ℚ) ^ 2 - θ.s ^ 2 := by exact_mod_cast θ.r_sq_sub_s_sq_pos

/-- The quantity `θ.r ^ 2 - θ.s ^ 2` is nonzero in `ℚ`. -/
theorem r_sq_sub_s_sq_rat_ne_zero (θ : RationalCosineAngle) :
    (θ.r : ℚ) ^ 2 - (θ.s : ℚ) ^ 2 ≠ 0 := ne_of_gt θ.r_sq_sub_s_sq_rat_pos

/-- The rational cosine `θ.s / θ.r` satisfies `-1 < θ.s / θ.r` in `ℚ`. -/
theorem neg_one_lt_s_div_r (θ : RationalCosineAngle) : (-1 : ℚ) < (θ.s : ℚ) / θ.r := by
  rw [lt_div_iff₀ θ.r_rat_pos]; linarith [θ.r_add_s_rat_pos]

/-- The rational cosine `θ.s / θ.r` satisfies `θ.s / θ.r < 1` in `ℚ`. -/
theorem s_div_r_lt_one (θ : RationalCosineAngle) : (θ.s : ℚ) / θ.r < 1 := by
  rw [div_lt_one θ.r_rat_pos]; linarith [θ.r_sub_s_rat_pos]

/-- The denominator `θ.r` is strictly positive in `ℝ`. -/
theorem r_real_pos (θ : RationalCosineAngle) : (0 : ℝ) < θ.r := by exact_mod_cast θ.r_pos

/-- The quantity `θ.r ^ 2 - θ.s ^ 2` is strictly positive in `ℝ`. -/
theorem r_sq_sub_s_sq_real_pos (θ : RationalCosineAngle) :
    (0 : ℝ) < (θ.r : ℝ) ^ 2 - θ.s ^ 2 := by exact_mod_cast θ.r_sq_sub_s_sq_pos

/-- The real angle `θ ∈ (0, π)` corresponding to `θ : RationalCosineAngle`. -/
@[expose]
noncomputable def theta (θ : RationalCosineAngle) : ℝ :=
  Real.arccos ((θ.s : ℝ) / θ.r)

/-- Unfolded formula for `RationalCosineAngle.theta`. -/
theorem theta_def (θ : RationalCosineAngle) :
    θ.theta = Real.arccos ((θ.s : ℝ) / θ.r) := rfl

private lemma s_div_r_real_bounds (θ : RationalCosineAngle) :
    (-1 : ℝ) < (θ.s : ℝ) / θ.r ∧ (θ.s : ℝ) / θ.r < 1 :=
  ⟨by have : ((-1 : ℚ) : ℝ) < (((θ.s : ℚ) / θ.r : ℚ) : ℝ) := by
        exact_mod_cast θ.neg_one_lt_s_div_r
      simpa using this,
   by have : (((θ.s : ℚ) / θ.r : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by exact_mod_cast θ.s_div_r_lt_one
      simpa using this⟩

/-- Every `RationalCosineAngle` realizes a real angle strictly inside `(0, π)`. -/
theorem theta_mem_Ioo (θ : RationalCosineAngle) : θ.theta ∈ Set.Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr θ.s_div_r_real_bounds.2, Real.arccos_lt_pi.mpr θ.s_div_r_real_bounds.1⟩

/-- Cosine of the real angle `θ.theta` equals `θ.s / θ.r`. -/
@[simp]
theorem cos_theta (θ : RationalCosineAngle) : Real.cos θ.theta = (θ.s : ℝ) / θ.r :=
  Real.cos_arccos (le_of_lt θ.s_div_r_real_bounds.1) (le_of_lt θ.s_div_r_real_bounds.2)

/-- Sine of the real angle `θ.theta` equals `√(θ.r ^ 2 - θ.s ^ 2) / θ.r`. -/
@[simp]
theorem sin_theta (θ : RationalCosineAngle) :
    Real.sin θ.theta = √((θ.r : ℝ) ^ 2 - θ.s ^ 2) / θ.r := by
  rw [theta, Real.sin_arccos]
  have hr := θ.r_real_pos
  have hsq : 1 - ((θ.s : ℝ) / θ.r) ^ 2 = ((θ.r : ℝ) ^ 2 - θ.s ^ 2) / (θ.r : ℝ) ^ 2 := by
    field_simp
  rw [hsq, Real.sqrt_div (le_of_lt θ.r_sq_sub_s_sq_real_pos), Real.sqrt_sq (le_of_lt hr)]

@[simp] theorem theta_piDivTwo : piDivTwo.theta = Real.pi / 2 := by simp [theta]

@[simp]
theorem theta_piDivThree : piDivThree.theta = Real.pi / 3 := by
  refine Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [Real.cos_pi_div_three]; norm_num

@[simp]
theorem theta_twoPiDivThree : twoPiDivThree.theta = 2 * Real.pi / 3 := by
  refine Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; norm_num

/-- Construct a `RationalCosineAngle` from a real angle `θ ∈ (0, π)` whose cosine is rational. -/
noncomputable def ofRealAngle
    (x : {θ : ℝ // θ ∈ Set.Ioo 0 Real.pi ∧ ∃ q : ℚ, Real.cos θ = q}) :
    RationalCosineAngle := by
  classical
  let q : ℚ := Classical.choose x.2.2
  have hq : Real.cos x.1 = (q : ℝ) := Classical.choose_spec x.2.2
  have hx' : x.1 ∈ Set.Icc 0 Real.pi := ⟨le_of_lt x.2.1.1, le_of_lt x.2.1.2⟩
  have hcos1 : (-1 : ℝ) < Real.cos x.1 := by
    simpa using Real.strictAntiOn_cos hx' ⟨le_of_lt Real.pi_pos, le_rfl⟩ x.2.1.2
  have hcos2 : Real.cos x.1 < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ hx' x.2.1.1
  have hq_rat : (-1 : ℚ) < q ∧ q < 1 :=
    ⟨by exact_mod_cast hq ▸ hcos1, by exact_mod_cast hq ▸ hcos2⟩
  have hnum_lt : |q.num| < (q.den : ℤ) := by
    have hden_pos : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    have hdiv : |(q.num : ℚ)| / (q.den : ℚ) < 1 := by
      have habs : |q| = |(q.num : ℚ)| / (q.den : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den q, abs_div]
        simp [abs_of_pos hden_pos]
      rwa [← habs, abs_lt]
    exact_mod_cast (div_lt_one hden_pos).mp hdiv
  exact ⟨q.den, q.num, hnum_lt, by simpa [Int.natAbs_natCast] using q.reduced.symm⟩

/-- The real angle associated to `ofRealAngle x` equals `x.1`. -/
@[simp]
theorem ofRealAngle_theta
    (x : {θ : ℝ // θ ∈ Set.Ioo 0 Real.pi ∧ ∃ q : ℚ, Real.cos θ = q}) :
    (ofRealAngle x).theta = x.1 := by
  classical
  let q : ℚ := Classical.choose x.2.2
  have hq : Real.cos x.1 = (q : ℝ) := Classical.choose_spec x.2.2
  have hdiv : (((ofRealAngle x).s : ℝ) / ((ofRealAngle x).r : ℝ)) = Real.cos x.1 := by
    change (q.num : ℝ) / (q.den : ℝ) = Real.cos x.1
    have hrat : (q.num : ℝ) / (q.den : ℝ) = (q : ℝ) := by exact_mod_cast Rat.num_div_den q
    rw [hrat, ← hq]
  rw [theta, hdiv]
  exact Real.arccos_cos (le_of_lt x.2.1.1) (le_of_lt x.2.1.2)

/-- Equivalence between `RationalCosineAngle` and real angles in `(0, π)` with rational cosine. -/
noncomputable def realAngleEquiv :
    RationalCosineAngle ≃ {θ : ℝ // θ ∈ Set.Ioo 0 Real.pi ∧ ∃ q : ℚ, Real.cos θ = q} where
  toFun θ := ⟨θ.theta, θ.theta_mem_Ioo, (θ.s : ℚ) / θ.r, by rw [θ.cos_theta]; push_cast; rfl⟩
  invFun := ofRealAngle
  left_inv θ := by
    classical
    let x : {t : ℝ // t ∈ Set.Ioo 0 Real.pi ∧ ∃ q : ℚ, Real.cos t = q} :=
      ⟨θ.theta, θ.theta_mem_Ioo, (θ.s : ℚ) / θ.r, by rw [θ.cos_theta]; push_cast; rfl⟩
    let q : ℚ := Classical.choose x.2.2
    have hq : Real.cos x.1 = (q : ℝ) := Classical.choose_spec x.2.2
    have hq_eq : q = (θ.s : ℚ) / θ.r := by
      apply Rat.cast_injective (α := ℝ)
      rw [← hq]
      change Real.cos θ.theta = (((θ.s : ℚ) / θ.r : ℚ) : ℝ)
      rw [θ.cos_theta]; push_cast; rfl
    ext
    · change (q.den : ℤ) = θ.r
      rw [hq_eq]; exact Rat.den_div_eq_of_coprime θ.r_pos θ.coprime.symm
    · change q.num = θ.s
      rw [hq_eq]; exact Rat.num_div_eq_of_coprime θ.r_pos θ.coprime.symm
  right_inv x := Subtype.ext (ofRealAngle_theta x)

@[simp]
theorem realAngleEquiv_apply_coe (θ : RationalCosineAngle) :
    (realAngleEquiv θ : ℝ) = θ.theta := by simp [realAngleEquiv]

@[simp]
theorem realAngleEquiv_symm_apply
    (x : {θ : ℝ // θ ∈ Set.Ioo 0 Real.pi ∧ ∃ q : ℚ, Real.cos θ = q}) :
    realAngleEquiv.symm x = ofRealAngle x := by simp [realAngleEquiv]

end RationalCosineAngle

/-! ### Rational $\theta$-triples, $\theta$-triangles, and $\theta$-congruent numbers -/

section ThetaTriples

/-- A rational `θ`-triple for `N` is a triple `(a, b, c) : ℚ × ℚ × ℚ` satisfying
`a ^ 2 + b ^ 2 - (2 * s / r) * a * b = c ^ 2` and `a * b = 2 * r * N`. -/
@[expose]
def IsThetaTriple (θ : RationalCosineAngle) (N : ℕ) (a b c : ℚ) : Prop :=
  a ^ 2 + b ^ 2 - 2 * (θ.s : ℚ) / θ.r * a * b = c ^ 2 ∧ a * b = 2 * θ.r * N

/-- Unfolded equality for `IsThetaTriple`. -/
theorem isThetaTriple_def (θ : RationalCosineAngle) (N : ℕ) (a b c : ℚ) :
    IsThetaTriple θ N a b c =
      (a ^ 2 + b ^ 2 - 2 * (θ.s : ℚ) / θ.r * a * b = c ^ 2 ∧ a * b = 2 * θ.r * N) := rfl

/-- Characterization of `IsThetaTriple`. -/
@[simp, grind =]
theorem isThetaTriple_iff (θ : RationalCosineAngle) (N : ℕ) (a b c : ℚ) :
    IsThetaTriple θ N a b c ↔
      a ^ 2 + b ^ 2 - 2 * (θ.s : ℚ) / θ.r * a * b = c ^ 2 ∧ a * b = 2 * θ.r * N := Iff.rfl

/-- A rational `θ`-triangle for `N` is a positive rational `θ`-triple `(a, b, c)` for `N`. -/
@[expose]
def IsThetaTriangle (θ : RationalCosineAngle) (N : ℕ) (a b c : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ IsThetaTriple θ N a b c

/-- Unfolded equality for `IsThetaTriangle`. -/
theorem isThetaTriangle_def (θ : RationalCosineAngle) (N : ℕ) (a b c : ℚ) :
    IsThetaTriangle θ N a b c = (0 < a ∧ 0 < b ∧ 0 < c ∧ IsThetaTriple θ N a b c) := rfl

/-- Characterization of `IsThetaTriangle`. -/
theorem isThetaTriangle_iff (θ : RationalCosineAngle) (N : ℕ) (a b c : ℚ) :
    IsThetaTriangle θ N a b c ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ IsThetaTriple θ N a b c := Iff.rfl

/-- A natural number `N` is `θ`-congruent if `0 < N` and there exists a rational `θ`-triangle
for `N`. -/
@[expose]
def IsThetaCongruent (θ : RationalCosineAngle) (N : ℕ) : Prop :=
  0 < N ∧ ∃ a b c : ℚ, IsThetaTriangle θ N a b c

/-- Unfolded equality for `IsThetaCongruent`. -/
theorem isThetaCongruent_def (θ : RationalCosineAngle) (N : ℕ) :
    IsThetaCongruent θ N = (0 < N ∧ ∃ a b c : ℚ, IsThetaTriangle θ N a b c) := rfl

/-- Characterization of `IsThetaCongruent`. -/
theorem isThetaCongruent_iff (θ : RationalCosineAngle) (N : ℕ) :
    IsThetaCongruent θ N ↔ 0 < N ∧ ∃ a b c : ℚ, IsThetaTriangle θ N a b c := Iff.rfl

/-- Bundled rational `θ`-triple for `N`. -/
@[ext]
structure ThetaTriple (θ : RationalCosineAngle) (N : ℕ) where
  /-- First side coordinate `a`. -/
  a : ℚ
  /-- Second side coordinate `b`. -/
  b : ℚ
  /-- Third side coordinate `c`. -/
  c : ℚ
  /-- Defining `IsThetaTriple` equations. -/
  prop : IsThetaTriple θ N a b c

namespace ThetaTriple

/-- Negation of a rational `θ`-triple `(a, b, c) ↦ (-a, -b, -c)`. -/
instance instNeg (θ : RationalCosineAngle) (N : ℕ) : Neg (ThetaTriple θ N) where
  neg T := ⟨-T.a, -T.b, -T.c, by
    rcases T.prop with ⟨h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩⟩

@[simp] theorem neg_a {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) :
    (-T).a = -T.a := rfl

@[simp] theorem neg_b {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) :
    (-T).b = -T.b := rfl

@[simp] theorem neg_c {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) :
    (-T).c = -T.c := rfl

/-- Negation on `ThetaTriple θ N` is an involution. -/
instance instInvolutiveNeg (θ : RationalCosineAngle) (N : ℕ) :
    InvolutiveNeg (ThetaTriple θ N) where
  neg_neg T := by ext <;> simp

end ThetaTriple

/-- Canonical rational `(π / 3)`-triangle `(3, 8, 7)` for `N = 6`. -/
@[expose]
def thetaTriplePiDivThreeSix : ThetaTriple RationalCosineAngle.piDivThree 6 :=
  ⟨3, 8, 7, by rw [isThetaTriple_iff]; norm_num⟩

@[simp] theorem thetaTriplePiDivThreeSix_a : thetaTriplePiDivThreeSix.a = 3 := rfl
@[simp] theorem thetaTriplePiDivThreeSix_b : thetaTriplePiDivThreeSix.b = 8 := rfl
@[simp] theorem thetaTriplePiDivThreeSix_c : thetaTriplePiDivThreeSix.c = 7 := rfl

/-- Canonical rational `(π / 2)`-triangle `(3, 4, 5)` for `N = 6`. -/
@[expose]
def thetaTriplePiDivTwoSix : ThetaTriple RationalCosineAngle.piDivTwo 6 :=
  ⟨3, 4, 5, by rw [isThetaTriple_iff]; norm_num⟩

@[simp] theorem thetaTriplePiDivTwoSix_a : thetaTriplePiDivTwoSix.a = 3 := rfl
@[simp] theorem thetaTriplePiDivTwoSix_b : thetaTriplePiDivTwoSix.b = 4 := rfl
@[simp] theorem thetaTriplePiDivTwoSix_c : thetaTriplePiDivTwoSix.c = 5 := rfl

/-- When `0 < N`, all three coordinates of any rational `θ`-triple `(a, b, c)` are nonzero. -/
theorem isThetaTriple_ne_zero {θ : RationalCosineAngle} {N : ℕ} {a b c : ℚ}
    (hN : 0 < N) (h : IsThetaTriple θ N a b c) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  rcases h with ⟨h1, h2⟩
  have hN_pos : (0 : ℚ) < N := by exact_mod_cast hN
  have hr : (0 : ℚ) < θ.r := θ.r_rat_pos
  have hab_pos : 0 < a * b := by rw [h2]; positivity
  have ha : a ≠ 0 := left_ne_zero_of_mul (ne_of_gt hab_pos)
  have hb : b ≠ 0 := right_ne_zero_of_mul (ne_of_gt hab_pos)
  have hc_sq : 0 < c ^ 2 := by
    have hr0 : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
    have hnum : (0 : ℚ) < (θ.r : ℚ) ^ 2 - θ.s ^ 2 := θ.r_sq_sub_s_sq_rat_pos
    have hdiff : 0 < ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * b ^ 2 := by
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb; positivity
    have hident : c ^ 2 = (a - (θ.s : ℚ) / θ.r * b) ^ 2 +
        ((θ.r : ℚ) ^ 2 - θ.s ^ 2) / (θ.r : ℚ) ^ 2 * b ^ 2 := by
      field_simp at h1 ⊢; linear_combination -((θ.r : ℚ) * h1)
    linarith [sq_nonneg (a - (θ.s : ℚ) / θ.r * b)]
  exact ⟨ha, hb, sq_pos_iff.mp hc_sq⟩

/-- Taking absolute values of any rational `θ`-triple for `0 < N` yields a rational `θ`-triangle
for `N`. -/
theorem abs_isThetaTriangle {θ : RationalCosineAngle} {N : ℕ} {a b c : ℚ}
    (hN : 0 < N) (h : IsThetaTriple θ N a b c) :
    IsThetaTriangle θ N |a| |b| |c| := by
  obtain ⟨ha, hb, hc⟩ := isThetaTriple_ne_zero hN h
  rcases h with ⟨h1, h2⟩
  have hN_pos : (0 : ℚ) < N := by exact_mod_cast hN
  have hr : (0 : ℚ) < θ.r := θ.r_rat_pos
  have hab_abs : |a| * |b| = a * b := by
    rw [← abs_mul, abs_of_nonneg (by rw [h2]; positivity)]
  refine ⟨abs_pos.mpr ha, abs_pos.mpr hb, abs_pos.mpr hc, ?_, ?_⟩
  · rw [sq_abs, sq_abs, sq_abs, mul_assoc (2 * (θ.s : ℚ) / θ.r) |a| |b|, hab_abs,
      ← mul_assoc (2 * (θ.s : ℚ) / θ.r) a b]
    exact h1
  · rwa [hab_abs]

/-- Symmetry of `IsThetaTriple` in the first two coordinates `a` and `b`. -/
theorem swap_isThetaTriple {θ : RationalCosineAngle} {N : ℕ} {a b c : ℚ}
    (h : IsThetaTriple θ N a b c) : IsThetaTriple θ N b a c :=
  ⟨by linear_combination h.1, by linear_combination h.2⟩

/-- Symmetry of `IsThetaTriangle` in the first two coordinates `a` and `b`. -/
theorem swap_isThetaTriangle {θ : RationalCosineAngle} {N : ℕ} {a b c : ℚ}
    (h : IsThetaTriangle θ N a b c) : IsThetaTriangle θ N b a c :=
  ⟨h.2.1, h.1, h.2.2.1, swap_isThetaTriple h.2.2.2⟩

/-- Scaling a rational `θ`-triple for `N` by `m : ℕ` yields a rational `θ`-triple for
`N * m ^ 2`. -/
theorem mul_sq_isThetaTriple {θ : RationalCosineAngle} {N : ℕ} (m : ℕ) {a b c : ℚ}
    (h : IsThetaTriple θ N a b c) :
    IsThetaTriple θ (N * m ^ 2) (m * a) (m * b) (m * c) :=
  ⟨by linear_combination (m : ℚ) ^ 2 * h.1,
    by push_cast; linear_combination (m : ℚ) ^ 2 * h.2⟩

/-- If `N` is `θ`-congruent and `0 < m`, then `N * m ^ 2` is also `θ`-congruent. -/
theorem mul_sq_isThetaCongruent {θ : RationalCosineAngle} {N m : ℕ} (hm : 0 < m)
    (h : IsThetaCongruent θ N) : IsThetaCongruent θ (N * m ^ 2) := by
  rcases h with ⟨hN, a, b, c, ha, hb, hc, htr⟩
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast hm
  exact ⟨Nat.mul_pos hN (pow_pos hm 2), m * a, m * b, m * c, mul_pos hm_pos ha,
    mul_pos hm_pos hb, mul_pos hm_pos hc, mul_sq_isThetaTriple m htr⟩

/-- Geometric characterization over `ℝ`: positive rationals `(a, b, c)` form a rational
`θ`-triangle for `N` if and only if they satisfy the law of cosines at `θ.theta` and the
triangle has area `N * √(r ^ 2 - s ^ 2)`. -/
theorem isThetaTriangle_area_iff (θ : RationalCosineAngle) (N : ℕ) (a b c : ℚ) :
    IsThetaTriangle θ N a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧
      (c : ℝ) ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 - 2 * (a : ℝ) * (b : ℝ) * Real.cos θ.theta ∧
      (1 / 2 : ℝ) * (a : ℝ) * (b : ℝ) * Real.sin θ.theta =
        (N : ℝ) * √((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2) := by
  rw [isThetaTriangle_iff, isThetaTriple_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hr_ne : (θ.r : ℝ) ≠ 0 := ne_of_gt θ.r_real_pos
  have hsqrt_ne : √((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr θ.r_sq_sub_s_sq_real_pos)
  constructor
  · rintro ⟨h1, h2⟩
    have h1R : ((a ^ 2 + b ^ 2 - 2 * (θ.s : ℚ) / θ.r * a * b : ℚ) : ℝ) = ((c ^ 2 : ℚ) : ℝ) :=
      congrArg (fun q : ℚ ↦ (q : ℝ)) h1
    have h2R : ((a * b : ℚ) : ℝ) = ((2 * θ.r * N : ℚ) : ℝ) :=
      congrArg (fun q : ℚ ↦ (q : ℝ)) h2
    push_cast at h1R h2R
    refine ⟨by rw [θ.cos_theta]; linear_combination -h1R, ?_⟩
    rw [θ.sin_theta]
    calc
      (1 / 2 : ℝ) * a * b * (√((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2) / θ.r)
          = (a * b) * √((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2) / (2 * θ.r) := by ring
      _ = (N : ℝ) * √((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2) := by rw [h2R]; field_simp
  · rintro ⟨hcos, hsin⟩
    rw [θ.cos_theta] at hcos; rw [θ.sin_theta] at hsin
    have h1R : ((a ^ 2 + b ^ 2 - 2 * (θ.s : ℚ) / θ.r * a * b : ℚ) : ℝ) = ((c ^ 2 : ℚ) : ℝ) := by
      push_cast; linear_combination -hcos
    have h2R : ((a * b : ℚ) : ℝ) = ((2 * θ.r * N : ℚ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ hsqrt_ne (by
        calc
          (a : ℝ) * (b : ℝ) * √((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2)
              = 2 * (θ.r : ℝ) * ((1 / 2 : ℝ) * a * b *
                  (√((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2) / θ.r)) := by field_simp
          _ = 2 * (θ.r : ℝ) * ((N : ℝ) * √((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2)) := by rw [hsin]
          _ = 2 * (θ.r : ℝ) * (N : ℝ) * √((θ.r : ℝ) ^ 2 - (θ.s : ℝ) ^ 2) := by ring)
    exact ⟨Rat.cast_injective h1R, Rat.cast_injective h2R⟩

/-- A natural number `N` is `(π / 2)`-congruent if and only if `N` is a classical congruent
number. -/
theorem isThetaCongruent_piDivTwo_iff (N : ℕ) :
    IsThetaCongruent RationalCosineAngle.piDivTwo N ↔ IsCongruentNumber N := by
  constructor
  · rintro ⟨hN, a, b, c, ha, hb, hc, h1, h2⟩
    simp only [RationalCosineAngle.piDivTwo_s, RationalCosineAngle.piDivTwo_r,
      Int.cast_zero, Int.cast_one, mul_zero, zero_div, zero_mul, sub_zero, mul_one] at h1 h2
    have hab_ne : a ≠ b := by
      rintro rfl
      have hsq : IsSquare (2 : ℚ) := ⟨c / a, by
        have ha0 : a ≠ 0 := ne_of_gt ha; field_simp; linear_combination h1⟩
      rw [Rat.isSquare_ofNat_iff] at hsq
      rcases hsq with ⟨k, hk⟩
      have hk_le : k ≤ 2 := by nlinarith
      interval_cases k <;> omega
    rcases lt_or_gt_of_ne hab_ne with hab | hba
    · exact ⟨hN, a, b, c, ha, hb, hc, hab,
        by by_contra hle; push Not at hle; nlinarith [sq_pos_of_pos ha], h1, h2⟩
    · exact ⟨hN, b, a, c, hb, ha, hc, hba,
        by by_contra hle; push Not at hle; nlinarith [sq_pos_of_pos hb],
        by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨hN, a, b, c, ha, hb, hc, _, _, h1, h2⟩
    exact ⟨hN, a, b, c, ha, hb, hc, by simp [h1], by simp [h2]⟩

/-! ### Equal-leg and equilateral $\theta$-triples -/

/-- For `0 < N`, no rational `θ`-triple `(a, b, c)` for `N` satisfies `a = -b`. -/
theorem not_exists_isThetaTriple_neg_legs {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N) :
    ¬ ∃ a b c : ℚ, IsThetaTriple θ N a b c ∧ a = -b := by
  rintro ⟨a, b, c, ⟨_, h2⟩, rfl⟩
  have hN_pos : (0 : ℚ) < N := by exact_mod_cast hN
  have hr : (0 : ℚ) < θ.r := θ.r_rat_pos
  have hpos : (0 : ℚ) < 2 * θ.r * N := by positivity
  nlinarith [sq_nonneg b]

/-- Sharp criterion for rational `θ`-triples with `|a| = |b|` (`0 < N`): such a triple exists if
and only if both `2 * r * N` and `2 * r * (r - s)` are rational squares (with `a = b`). -/
theorem isThetaTriple_eq_abs_legs_iff {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N) :
    (∃ a b c : ℚ, IsThetaTriple θ N a b c ∧ |a| = |b|) ↔
      IsSquare (2 * (θ.r : ℚ) * N) ∧ IsSquare (2 * (θ.r : ℚ) * (θ.r - θ.s)) := by
  have hr0 : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  constructor
  · rintro ⟨a, b, c, htr, habs⟩
    rcases abs_eq_abs.mp habs with rfl | hab_neg
    · have ha : a ≠ 0 := (isThetaTriple_ne_zero hN htr).1
      rcases htr with ⟨h1, h2⟩
      refine ⟨⟨a, h2.symm⟩, ⟨(θ.r : ℚ) * c / a, ?_⟩⟩
      have h1' : 2 * ((θ.r : ℚ) - θ.s) * a ^ 2 = (θ.r : ℚ) * c ^ 2 := by
        rw [← h1]; field_simp; ring
      field_simp; linear_combination h1'
    · exact False.elim (not_exists_isThetaTriple_neg_legs hN ⟨a, b, c, htr, hab_neg⟩)
  · rintro ⟨⟨a, ha⟩, ⟨d, hd⟩⟩
    have ha' : a ^ 2 = 2 * (θ.r : ℚ) * N := by rw [sq]; exact ha.symm
    have hd' : d ^ 2 = 2 * (θ.r : ℚ) * (θ.r - θ.s) := by rw [sq]; exact hd.symm
    refine ⟨a, a, a * d / θ.r, ⟨?_, by rw [← sq]; exact ha'⟩, rfl⟩
    have hc_sq : (a * d / θ.r) ^ 2 = 4 * N * (θ.r - θ.s) := by
      calc (a * d / θ.r) ^ 2 = a ^ 2 * d ^ 2 / (θ.r : ℚ) ^ 2 := by ring
        _ = (2 * (θ.r : ℚ) * N) * (2 * (θ.r : ℚ) * (θ.r - θ.s)) / (θ.r : ℚ) ^ 2 := by
            rw [ha', hd']
        _ = 4 * N * (θ.r - θ.s) := by field_simp; ring
    have hlhs : a ^ 2 + a ^ 2 - 2 * (θ.s : ℚ) / θ.r * a * a = 4 * N * (θ.r - θ.s) := by
      calc a ^ 2 + a ^ 2 - 2 * (θ.s : ℚ) / θ.r * a * a
          = (2 - 2 * (θ.s : ℚ) / θ.r) * a ^ 2 := by ring
        _ = (2 - 2 * (θ.s : ℚ) / θ.r) * (2 * (θ.r : ℚ) * N) := by rw [ha']
        _ = 4 * N * (θ.r - θ.s) := by field_simp; ring
    exact hlhs.trans hc_sq.symm

/-- For squarefree `N`, any equilateral rational `θ`-triangle `(a, b, c)` (`a = b = c`)
forces `θ = π / 3`, `N = 1`, and `(a, b, c) = (2, 2, 2)`. -/
theorem isThetaTriangle_equilateral_eq {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) {a b c : ℚ} (ht : IsThetaTriangle θ N a b c)
    (hab : a = b) (hbc : b = c) :
    θ = RationalCosineAngle.piDivThree ∧ N = 1 ∧ a = 2 ∧ b = 2 ∧ c = 2 := by
  subst hab; subst hbc
  obtain ⟨ha, -, -, h1, h2⟩ := (isThetaTriangle_iff θ N a a a).mp ht
  have hr0 : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hrs : θ.r = 2 * θ.s := by
    have hq : ((θ.r - 2 * θ.s : ℤ) : ℚ) * a ^ 2 = 0 := by
      have h1' : (θ.r : ℚ) * (a ^ 2 + a ^ 2 - 2 * (θ.s : ℚ) / θ.r * a * a) = θ.r * a ^ 2 := by
        rw [h1]
      have h1'' : ((θ.r : ℚ) - 2 * θ.s) * a ^ 2 = 0 := by
        calc ((θ.r : ℚ) - 2 * θ.s) * a ^ 2
            = (θ.r : ℚ) * (a ^ 2 + a ^ 2 - 2 * (θ.s : ℚ) / θ.r * a * a) - θ.r * a ^ 2 := by
              field_simp; ring
          _ = 0 := sub_eq_zero.mpr h1'
      push_cast; exact h1''
    have hdiff : ((θ.r - 2 * θ.s : ℤ) : ℚ) = 0 :=
      (mul_eq_zero.mp hq).resolve_right (pow_ne_zero 2 ha0)
    have hdiffZ : θ.r - 2 * θ.s = 0 := Int.cast_injective hdiff
    omega
  have hθ : θ = RationalCosineAngle.piDivThree := by
    have hs_pos : 0 < θ.s := by linarith [θ.r_pos]
    have hdvd : θ.s.natAbs ∣ θ.r.natAbs := ⟨2, by omega⟩
    have hs1 : θ.s.natAbs = 1 :=
      Nat.dvd_one.mp (θ.coprime.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hs_eq : θ.s = 1 := by omega
    ext <;> simp [hrs, hs_eq]
  subst hθ
  simp only [RationalCosineAngle.piDivThree_r, Int.cast_ofNat] at h2
  have hsq : IsSquare (N : ℚ) := ⟨a / 2, by linear_combination -h2 / 4⟩
  rw [Rat.isSquare_natCast_iff] at hsq
  rcases hsq with ⟨k, hk⟩
  have hk_unit : IsUnit k := hsf k ⟨1, by rw [hk, mul_one]⟩
  have hk1 : k = 1 := Nat.isUnit_iff.mp hk_unit
  have hN1 : N = 1 := by rw [hk, hk1]
  have ha2 : a = 2 := by
    have ha_sq : a ^ 2 = 4 := by rw [hN1] at h2; norm_num at h2; linarith
    nlinarith
  exact ⟨rfl, hN1, ha2, ha2, ha2⟩

/-- For squarefree `N`, an equilateral rational `θ`-triangle exists if and only if
`θ = π / 3` and `N = 1`. -/
theorem exists_isThetaTriangle_equilateral_iff {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) :
    (∃ a b c : ℚ, IsThetaTriangle θ N a b c ∧ a = b ∧ b = c) ↔
      θ = RationalCosineAngle.piDivThree ∧ N = 1 := by
  constructor
  · rintro ⟨a, b, c, ht, hab, hbc⟩
    have h := isThetaTriangle_equilateral_eq hsf ht hab hbc
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨2, 2, 2, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl⟩

end ThetaTriples

end Papers.arxiv_2012_13451
