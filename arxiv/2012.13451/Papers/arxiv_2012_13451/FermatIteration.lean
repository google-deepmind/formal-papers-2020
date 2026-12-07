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

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2012_13451.FermatTransform

import Mathlib.Tactic.IntervalCases

/-!
# Iteration of the Generalized Fermat Transformation and Classical Fermat's Algorithm

This module formalizes the iteration of `fermatStep` on rational $\theta$-triples, proving
infinitude of distinct $\theta$-triangles via $E_N^\theta(\mathbb{Q})$, the $2$-adic valuation
step, and the $\theta = \pi / 2$ specialization recovering classical Fermat's algorithm:

1. **Infinitude under iteration**: `abs_fermatStep_c`, `fermatSeq_abs_c_succ`,
   `fermatSeq_point_eq`, `fermatSeq_x_succ`, `fermatSeq_not_isOfFinAddOrder`,
   `fermatSeq_abs_c_pairwise_ne`, `infinite_thetaTriangles_of_fermatSeq`, and the $2$-adic
   valuation step `padicValRat_two_fermatStep_c` when $v_2(|c_n|) \le 0$.
2. **Classical Fermat's algorithm ($\theta = \pi / 2$)**: `classicalFermatRaw`,
   `classicalFermatStep`, automatic non-degeneracy `piDivTwo_triple_nondegenerate` and
   `isRationalRightTriangle_fermat_conditions`, agreement with $\sqrt{c_0^4 - 16 N^2}$ over
   $\mathbb{R}$ (`classicalFermatRaw_eq_real_sqrt`), strict distinctness
   `classicalFermatStep_isRationalRightTriangle`, and `infinite_setOf_isRationalRightTriangle`.

## Main declarations

* `Papers.arxiv_2012_13451.abs_fermatStep_c`,
  `Papers.arxiv_2012_13451.fermatSeq_abs_c_succ`,
  `Papers.arxiv_2012_13451.fermatSeq_point_eq`,
  `Papers.arxiv_2012_13451.fermatSeq_x_succ`,
  `Papers.arxiv_2012_13451.fermatSeq_not_isOfFinAddOrder`,
  `Papers.arxiv_2012_13451.fermatSeq_abs_c_pairwise_ne`,
  `Papers.arxiv_2012_13451.infinite_thetaTriangles_of_fermatSeq`,
  `Papers.arxiv_2012_13451.padicValRat_two_fermatStep_c`,
  `Papers.arxiv_2012_13451.fermatSeq_padicValRat_two_c_succ`
* `Papers.arxiv_2012_13451.classicalFermatRaw`,
  `Papers.arxiv_2012_13451.classicalFermatStep`,
  `Papers.arxiv_2012_13451.piDivTwo_triple_nondegenerate`,
  `Papers.arxiv_2012_13451.isRationalRightTriangle_fermat_conditions`,
  `Papers.arxiv_2012_13451.classicalFermatRaw_eq_real_sqrt`,
  `Papers.arxiv_2012_13451.classicalFermatStep_isRationalRightTriangle`,
  `Papers.arxiv_2012_13451.infinite_setOf_isRationalRightTriangle`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  Section 3, Theorems 3.1 and 3.3, Equations (7) and (8).

## Formalization notes

* In Equation (7), $d_n := b_n^2 - a_n^2$ can be negative when $|a_n| > |b_n|$; the magnitude
  formula $|c_{n+1}| = (c_n^4 + 16 N^2 (r^2 - s^2)) / (2 |d_n| |c_n|)$ holds unconditionally
  (`abs_fermatStep_c`, `fermatSeq_abs_c_succ`). In the proof of Theorem 3.3, Case 1 ($u$ even)
  assumes $N$ is even and equates $v_2(d_n^2) = v_2(c_n^4 + 16 N^2 (r^2 - s^2))$; the full
  statement of Theorem 3.3 under the all-$n$ non-degeneracy hypotheses is proved via the
  elliptic-curve group law (`fermatSeq_not_isOfFinAddOrder`, `fermatSeq_abs_c_pairwise_ne`,
  `infinite_thetaTriangles_of_fermatSeq`), which transitively depend on the `PaperLib`
  megatheorem `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion` via
  `exists_torsion_addEquiv_zmod_two_prod`. Meanwhile, Case 2 ($v_2(|c_n|) \le 0$,
  `padicValRat_two_fermatStep_c`) and classical Fermat's algorithm for $\theta = \pi / 2$
  (`infinite_setOf_isRationalRightTriangle`, Theorem 3.1) are proved directly by $2$-adic
  valuation strictly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### Infinitude under iteration -/

section Iteration

/-- Single-step absolute-value formula for the third coordinate of `fermatStep`. -/
theorem abs_fermatStep_c {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N) (hN : 0 < N)
    (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) :
    |(fermatStep T hN hd).c| =
      (T.c ^ 4 + 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2)) /
        (2 * |fermatDenom T| * |T.c|) := by
  have hN_pos : (0 : ℚ) < N := by exact_mod_cast hN
  have hrs_pos : (0 : ℚ) < (θ.r : ℚ) ^ 2 - θ.s ^ 2 := θ.r_sq_sub_s_sq_rat_pos
  have hnum_pos : 0 < T.c ^ 4 + 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2) := by positivity
  rw [fermatStep_c, fermatDenom_def, abs_div, abs_of_pos hnum_pos, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℚ) < 2)]
  ring

/-- Recurrence for `|(T (n + 1)).c|` along an iterated `fermatStep` sequence. -/
theorem fermatSeq_abs_c_succ {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    (T : ℕ → ThetaTriple θ N) (hd : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 0)
    (hstep : ∀ n, T (n + 1) = fermatStep (T n) hN (hd n)) (n : ℕ) :
    |(T (n + 1)).c| =
      ((T n).c ^ 4 + 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2)) /
        (2 * |fermatDenom (T n)| * |(T n).c|) := by
  rw [hstep n]
  exact abs_fermatStep_c (T n) hN (hd n)

/-- Along an iterated `fermatStep` sequence, `ψ(T n) = (-1) ^ n • (2 ^ n) • ψ(T 0)` in
`(thetaCurve θ N).toAffine.Point`. -/
theorem fermatSeq_point_eq {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    (T : ℕ → ThetaTriple θ N) (hd : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 0)
    (hstep : ∀ n, T (n + 1) = fermatStep (T n) hN (hd n)) (n : ℕ) :
    (psi θ N (T n) hN).1 = (-1 : ℤ) ^ n • (2 ^ n : ℕ) • (psi θ N (T 0) hN).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdup := (psi_fermatStep (T n) hN (hd n)).1
    have hnext : (psi θ N (T (n + 1)) hN).1 = -((2 : ℕ) • (psi θ N (T n) hN).1) := by
      rw [hstep n, hdup, neg_neg]
    have hcomm : (2 : ℕ) • ((-1 : ℤ) ^ n • (2 ^ n : ℕ) • (psi θ N (T 0) hN).1) =
        (-1 : ℤ) ^ n • ((2 : ℕ) • (2 ^ n : ℕ) • (psi θ N (T 0) hN).1) := by
      rw [two_nsmul, ← zsmul_add, ← two_nsmul]
    rw [hnext, ih, hcomm, ← neg_zsmul, pow_succ, mul_neg, mul_one, pow_succ, mul_nsmul]

/-- Explicit affine coordinates of `ψ(T (n + 1))` along an iterated `fermatStep` sequence. -/
theorem fermatSeq_x_succ {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    (T : ℕ → ThetaTriple θ N) (hd : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 0)
    (hstep : ∀ n, T (n + 1) = fermatStep (T n) hN (hd n)) (n : ℕ) :
    ∃ h₁ : (thetaCurve θ N).toAffine.Nonsingular ((T n).c ^ 2 / 4)
        ((T n).c * ((T n).b ^ 2 - (T n).a ^ 2) / 8),
      (psi θ N (T (n + 1)) hN).1 =
        .some ((T n).c ^ 2 / 4) ((T n).c * ((T n).b ^ 2 - (T n).a ^ 2) / 8) h₁ := by
  rw [hstep n]
  exact (psi_fermatStep (T n) hN (hd n)).2.1

private lemma two_mul_nsmul_zmod_prod_eq_zero (m : ℕ) (x : ZMod 2 × ZMod (2 * m)) :
    (2 * m : ℕ) • x = 0 := by
  rcases x with ⟨a, b⟩
  ext
  · change (2 * m : ℕ) • a = 0
    rw [mul_nsmul, zmod_nsmul_eq_zero, smul_zero]
  · change (2 * m : ℕ) • b = 0
    exact zmod_nsmul_eq_zero b
where
  zmod_nsmul_eq_zero {k : ℕ} (z : ZMod k) : k • z = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- If an iterated `fermatStep` sequence satisfies `b_n ^ 2 - a_n ^ 2 ≠ 0` and
`b_n ^ 2 - a_n ^ 2 ≠ 2 * a_n * c_n` at every step `n`, then `ψ(T 0)` has infinite order in
`(thetaCurve θ N).toAffine.Point`. -/
theorem fermatSeq_not_isOfFinAddOrder {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    (T : ℕ → ThetaTriple θ N) (hd : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 0)
    (hne : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 2 * (T n).a * (T n).c)
    (hstep : ∀ n, T (n + 1) = fermatStep (T n) hN (hd n)) :
    ¬ IsOfFinAddOrder (psi θ N (T 0) hN).1 := by
  intro hfin
  set P₀ := (psi θ N (T 0) hN).1
  set P₁ := (psi θ N (T 1) hN).1
  set P₂ := (psi θ N (T 2) hN).1
  have hdup0 : (2 : ℕ) • P₀ = -P₁ := by
    dsimp only [P₀, P₁]; rw [hstep 0]; exact (psi_fermatStep (T 0) hN (hd 0)).1
  have hdup1 : (2 : ℕ) • P₁ = -P₂ := by
    dsimp only [P₁, P₂]; rw [hstep 1]; exact (psi_fermatStep (T 1) hN (hd 1)).1
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_torsion_addEquiv_zmod_two_prod θ N hN
  have hann_sub :
      (2 * m : ℕ) • (⟨P₀, hfin⟩ : AddCommGroup.torsion (thetaCurve θ N).toAffine.Point) = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    exact two_mul_nsmul_zmod_prod_eq_zero m (e ⟨P₀, hfin⟩)
  have hann : (2 * m : ℕ) • P₀ = 0 := congrArg Subtype.val hann_sub
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (psi θ N (T 0) hN).2 hann
  · have h4 : (4 : ℕ) • P₀ = -((2 : ℕ) • P₁) := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, hdup0]; abel
    rw [show 2 * 2 = 4 by rfl, h4, neg_eq_zero] at hann
    exact (psi θ N (T 1) hN).2 hann
  · have h6 : (6 : ℕ) • P₀ = -(-P₂ + P₁) := by
      have h3neg : (3 : ℕ) • (-P₁) = -((2 : ℕ) • P₁ + P₁) := by abel
      rw [show (6 : ℕ) = 2 * 3 by rfl, mul_nsmul, hdup0, h3neg, hdup1]
    rw [show 2 * 3 = 6 by rfl, h6, neg_eq_zero] at hann
    have hP₂_eq : P₂ = P₁ := by
      calc P₂ = P₂ + (-P₂ + P₁) := by rw [hann, add_zero]
        _ = P₁ := by abel
    have hT_eq : T 2 = T 1 := by
      apply (nonTwoTorsionEquivThetaTriple θ N hN).symm.injective
      rw [nonTwoTorsionEquivThetaTriple_symm_apply, nonTwoTorsionEquivThetaTriple_symm_apply]
      exact Subtype.ext hP₂_eq
    rw [hstep 1] at hT_eq
    exact (fermatStep_ne_self_iff (T 1) hN (hd 1)).mpr (hne 1) hT_eq
  · have h8 : (8 : ℕ) • P₀ = (2 : ℕ) • P₂ := by
      have h22neg : (2 : ℕ) • (2 : ℕ) • (-P₁) = -((2 : ℕ) • (2 : ℕ) • P₁) := by abel
      rw [show (8 : ℕ) = 2 * (2 * 2) by rfl, mul_nsmul, mul_nsmul, hdup0, h22neg, hdup1]; abel
    rw [show 2 * 4 = 8 by rfl, h8] at hann
    exact (psi θ N (T 2) hN).2 hann

private lemma neg_one_pow_int_eq_or (k : ℕ) : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]

/-- Under the non-degeneracy conditions `b_n ^ 2 - a_n ^ 2 ≠ 0` and
`b_n ^ 2 - a_n ^ 2 ≠ 2 * a_n * c_n` for all `n`, all iterates of `fermatStep` have pairwise
distinct third-side magnitudes `|(T m).c| ≠ |(T n).c|`. -/
theorem fermatSeq_abs_c_pairwise_ne {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    (T : ℕ → ThetaTriple θ N) (hd : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 0)
    (hne : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 2 * (T n).a * (T n).c)
    (hstep : ∀ n, T (n + 1) = fermatStep (T n) hN (hd n)) {m n : ℕ} (hmn : m ≠ n) :
    |(T m).c| ≠ |(T n).c| := by
  wlog hlt : m < n generalizing m n
  · exact fun heq ↦ this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm) heq.symm
  intro habs
  have hc_sq : (T n).c ^ 2 / 4 = (T m).c ^ 2 / 4 := by
    rw [← sq_abs, ← sq_abs (T m).c, habs]
  obtain ⟨hn_ns, hPn⟩ := fermatSeq_x_succ hN T hd hstep n
  obtain ⟨hm_ns, hPm⟩ := fermatSeq_x_succ hN T hd hstep m
  have hn_ns' : (thetaCurve θ N).toAffine.Nonsingular ((T m).c ^ 2 / 4)
      ((T n).c * ((T n).b ^ 2 - (T n).a ^ 2) / 8) := hc_sq ▸ hn_ns
  have hPn' : (psi θ N (T (n + 1)) hN).1 =
      .some ((T m).c ^ 2 / 4) ((T n).c * ((T n).b ^ 2 - (T n).a ^ 2) / 8) hn_ns' := by
    rw [hPn, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hc_sq, rfl⟩
  have hpm_rel : (psi θ N (T (n + 1)) hN).1 = (psi θ N (T (m + 1)) hN).1 ∨
      (psi θ N (T (n + 1)) hN).1 = -(psi θ N (T (m + 1)) hN).1 := by
    rw [hPn', hPm]; exact thetaCurve_point_eq_or_eq_neg_of_X_eq hn_ns' hm_ns
  set P₀ := (psi θ N (T 0) hN).1
  have sign_elim : ∀ k : ℕ, (psi θ N (T k) hN).1 = (2 ^ k : ℕ) • P₀ ∨
      (psi θ N (T k) hN).1 = -((2 ^ k : ℕ) • P₀) := fun k ↦ by
    rw [fermatSeq_point_eq hN T hd hstep k]
    rcases neg_one_pow_int_eq_or k with hk | hk <;> rw [hk]
    · exact Or.inl (one_zsmul _)
    · exact Or.inr (neg_one_zsmul _)
  have hQ_rel : (2 ^ (n + 1) : ℕ) • P₀ = (2 ^ (m + 1) : ℕ) • P₀ ∨
      (2 ^ (n + 1) : ℕ) • P₀ = -((2 ^ (m + 1) : ℕ) • P₀) := by
    rcases sign_elim (n + 1) with hn_pos | hn_neg <;>
      rcases sign_elim (m + 1) with hm_pos | hm_neg <;>
      rcases hpm_rel with heq | hneg
    · left; rw [← hn_pos, ← hm_pos, heq]
    · right; rw [← hn_pos, ← hm_pos, hneg]
    · right; rw [← hn_pos, heq, hm_neg]
    · left; rw [← hn_pos, hneg, hm_neg, neg_neg]
    · right; rw [← neg_inj, ← hn_neg, heq, hm_pos, neg_neg]
    · left; rw [← neg_inj, ← hn_neg, hneg, hm_pos]
    · left; rw [← neg_inj, ← hn_neg, heq, hm_neg]
    · right; rw [← neg_inj, ← hn_neg, hneg, hm_neg]
  have hpow_lt : 2 ^ (m + 1) < 2 ^ (n + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ hlt)
  have hfin : IsOfFinAddOrder P₀ := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rcases hQ_rel with hplus | hminus
    · refine ⟨2 ^ (n + 1) - 2 ^ (m + 1), Nat.sub_pos_of_lt hpow_lt, ?_⟩
      have hsplit : (2 ^ (n + 1) - 2 ^ (m + 1) + 2 ^ (m + 1)) • P₀ =
          (2 ^ (m + 1) : ℕ) • P₀ := by
        rw [Nat.sub_add_cancel (le_of_lt hpow_lt), hplus]
      rw [add_nsmul] at hsplit
      exact add_right_cancel (hsplit.trans (zero_add _).symm)
    · refine ⟨2 ^ (n + 1) + 2 ^ (m + 1), by positivity, ?_⟩
      rw [add_nsmul, hminus, neg_add_cancel]
  exact fermatSeq_not_isOfFinAddOrder hN T hd hne hstep hfin

/-- Any non-degenerate `fermatStep` sequence yields infinitely many distinct rational
`θ`-triangles for `N` (even after ordering legs `t.1 ≤ t.2.1` to identify swapped triples). -/
theorem infinite_thetaTriangles_of_fermatSeq {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    (T : ℕ → ThetaTriple θ N) (hd : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 0)
    (hne : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 2 * (T n).a * (T n).c)
    (hstep : ∀ n, T (n + 1) = fermatStep (T n) hN (hd n)) :
    Set.Infinite {t : ℚ × ℚ × ℚ | IsThetaTriangle θ N t.1 t.2.1 t.2.2 ∧ t.1 ≤ t.2.1} := by
  let f : ℕ → ℚ × ℚ × ℚ := fun n ↦
    (min |(T n).a| |(T n).b|, max |(T n).a| |(T n).b|, |(T n).c|)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m n hmn_eq
    by_contra hmn
    exact fermatSeq_abs_c_pairwise_ne hN T hd hne hstep hmn (congrArg (fun x ↦ x.2.2) hmn_eq)
  · intro n
    have htri := abs_isThetaTriangle hN (T n).prop
    rcases le_total |(T n).a| |(T n).b| with hle | hle
    · refine ⟨?_, ?_⟩
      · simpa [f, min_eq_left hle, max_eq_right hle] using htri
      · simp [f]
    · refine ⟨?_, ?_⟩
      · simpa [f, min_eq_right hle, max_eq_left hle] using swap_isThetaTriangle htri
      · simp [f]

private lemma padicValRat_abs (p : ℕ) (q : ℚ) : padicValRat p |q| = padicValRat p q := by
  rcases abs_choice q with h | h <;> simp [h]

private lemma zero_le_padicValRat_int (p : ℕ) (z : ℤ) : 0 ≤ padicValRat p (z : ℚ) := by
  rw [padicValRat.of_int]; positivity

/-- When `padicValRat 2 |T.c| ≤ 0` (odd numerator in lowest terms), a single `fermatStep`
strictly decreases the `2`-adic valuation by `1`:
`padicValRat 2 |(fermatStep T hN hd).c| = padicValRat 2 |T.c| - 1`. -/
theorem padicValRat_two_fermatStep_c {θ : RationalCosineAngle} {N : ℕ} (T : ThetaTriple θ N)
    (hN : 0 < N) (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) (hv : padicValRat 2 |T.c| ≤ 0) :
    padicValRat 2 |(fermatStep T hN hd).c| = padicValRat 2 |T.c| - 1 := by
  obtain ⟨_, _, hc⟩ := isThetaTriple_ne_zero hN T.prop
  rw [padicValRat_abs] at hv
  rw [padicValRat_abs, padicValRat_abs]
  set v := padicValRat 2 T.c
  have h2_val : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
  have h8_val : padicValRat 2 (8 : ℚ) = 3 := by
    rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, padicValRat.pow, h2_val]; ring
  have h16_val : padicValRat 2 (16 : ℚ) = 4 := by
    rw [show (16 : ℚ) = (2 : ℚ) ^ 4 by norm_num, padicValRat.pow, h2_val]; ring
  have hN_pos : (0 : ℚ) < N := by exact_mod_cast hN
  have hrs_pos : (0 : ℚ) < (θ.r : ℚ) ^ 2 - θ.s ^ 2 := θ.r_sq_sub_s_sq_rat_pos
  set R₁ : ℚ := 8 * θ.s * N * T.c ^ 2
  set R₂ : ℚ := 16 * (N : ℚ) ^ 2 * ((θ.r : ℚ) ^ 2 - θ.s ^ 2)
  have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; positivity
  have hR₂_ne : R₂ ≠ 0 := ne_of_gt hR₂_pos
  have hR₂_val : 4 ≤ padicValRat 2 R₂ := by
    have hR₂_eq : R₂ = (16 : ℚ) * (((N : ℤ) ^ 2 * (θ.r ^ 2 - θ.s ^ 2) : ℤ) : ℚ) := by
      dsimp only [R₂]; push_cast; ring
    have hz_ne : (((N : ℤ) ^ 2 * (θ.r ^ 2 - θ.s ^ 2) : ℤ) : ℚ) ≠ 0 := by
      intro hz0; rw [hR₂_eq, hz0, mul_zero] at hR₂_ne; exact hR₂_ne rfl
    rw [hR₂_eq, padicValRat.mul (by norm_num) hz_ne, h16_val]
    linarith [zero_le_padicValRat_int 2 ((N : ℤ) ^ 2 * (θ.r ^ 2 - θ.s ^ 2))]
  have hc4_ne : T.c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hc4_val : padicValRat 2 (T.c ^ 4) = 4 * v := by simp [v]
  have hd_val : padicValRat 2 (T.b ^ 2 - T.a ^ 2) = 2 * v := by
    have hdsq_eq : (T.b ^ 2 - T.a ^ 2) ^ 2 = T.c ^ 4 + (R₁ - R₂) := by
      linear_combination isThetaTriple_denom_sq_eq T.prop
    have hd2_ne : (T.b ^ 2 - T.a ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have hdsq_val : padicValRat 2 ((T.b ^ 2 - T.a ^ 2) ^ 2) = 4 * v := by
      by_cases hR : R₁ - R₂ = 0
      · rw [hdsq_eq, hR, add_zero, hc4_val]
      · have hlt_rem : padicValRat 2 (T.c ^ 4) < padicValRat 2 (R₁ - R₂) := by
          by_cases hR₁ : R₁ = 0
          · rw [hc4_val, hR₁, zero_sub, padicValRat.neg]; omega
          · rw [sub_eq_add_neg]
            apply padicValRat.lt_add_of_lt (by rwa [← sub_eq_add_neg])
            · have hR₁_eq : R₁ = (8 : ℚ) * ((θ.s * (N : ℤ) : ℤ) : ℚ) * T.c ^ 2 := by
                dsimp only [R₁]; push_cast; ring
              have h8sN_ne : (8 : ℚ) * ((θ.s * (N : ℤ) : ℤ) : ℚ) ≠ 0 :=
                left_ne_zero_of_mul (hR₁_eq ▸ hR₁)
              have hsN_ne : ((θ.s * (N : ℤ) : ℤ) : ℚ) ≠ 0 := right_ne_zero_of_mul h8sN_ne
              rw [hc4_val, hR₁_eq, padicValRat.mul h8sN_ne (pow_ne_zero 2 hc),
                padicValRat.mul (by norm_num) hsN_ne, h8_val, padicValRat.pow]
              have hge := zero_le_padicValRat_int 2 (θ.s * (N : ℤ))
              change 4 * v < 3 + padicValRat 2 ((θ.s * (N : ℤ) : ℤ) : ℚ) + ↑2 * v
              omega
            · rw [hc4_val, padicValRat.neg]; omega
        rw [hdsq_eq, padicValRat.add_eq_of_lt (hdsq_eq ▸ hd2_ne) hc4_ne hR hlt_rem, hc4_val]
    rw [padicValRat.pow] at hdsq_val
    change (2 : ℤ) * padicValRat 2 (T.b ^ 2 - T.a ^ 2) = 4 * v at hdsq_val
    omega
  set M : ℚ := T.c ^ 4 + R₂
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hM_val : padicValRat 2 M = 4 * v := by
    dsimp only [M]
    rw [padicValRat.add_eq_of_lt hM_ne hc4_ne hR₂_ne (by rw [hc4_val]; omega), hc4_val]
  rw [fermatStep_c]
  change padicValRat 2 (M / (2 * T.c * (T.b ^ 2 - T.a ^ 2))) = v - 1
  have h2c_ne : 2 * T.c ≠ 0 := mul_ne_zero two_ne_zero hc
  have hden_ne : 2 * T.c * (T.b ^ 2 - T.a ^ 2) ≠ 0 := mul_ne_zero h2c_ne hd
  rw [padicValRat.div hM_ne hden_ne, padicValRat.mul h2c_ne hd,
    padicValRat.mul two_ne_zero hc, hM_val, h2_val, hd_val]
  ring

/-- Along an iterated `fermatStep` sequence, `padicValRat 2 |(T n).c| ≤ 0` implies
`padicValRat 2 |(T (n + 1)).c| = padicValRat 2 |(T n).c| - 1`. -/
theorem fermatSeq_padicValRat_two_c_succ {θ : RationalCosineAngle} {N : ℕ} (hN : 0 < N)
    (T : ℕ → ThetaTriple θ N) (hd : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 0)
    (hstep : ∀ n, T (n + 1) = fermatStep (T n) hN (hd n)) (n : ℕ)
    (hv : padicValRat 2 |(T n).c| ≤ 0) :
    padicValRat 2 |(T (n + 1)).c| = padicValRat 2 |(T n).c| - 1 := by
  rw [hstep n]
  exact padicValRat_two_fermatStep_c (T n) hN (hd n) hv

end Iteration

/-! ### Classical Fermat's algorithm ($\theta = \pi / 2$) -/

section ClassicalFermat

/-- Unsorted classical Fermat transformation `(a₀, b₀, c₀) ↦ (a₁, b₁, c₁)` for rational right
triangles. -/
@[expose]
def classicalFermatRaw (a₀ b₀ c₀ : ℚ) : ℚ × ℚ × ℚ :=
  (2 * c₀ * a₀ * b₀ / (b₀ ^ 2 - a₀ ^ 2),
   (c₀ ^ 4 - 4 * a₀ ^ 2 * b₀ ^ 2) / (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2)),
   (c₀ ^ 4 + 4 * a₀ ^ 2 * b₀ ^ 2) / (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2)))

/-- Unfolded formula for `classicalFermatRaw`. -/
theorem classicalFermatRaw_def (a₀ b₀ c₀ : ℚ) :
    classicalFermatRaw a₀ b₀ c₀ =
      (2 * c₀ * a₀ * b₀ / (b₀ ^ 2 - a₀ ^ 2),
       (c₀ ^ 4 - 4 * a₀ ^ 2 * b₀ ^ 2) / (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2)),
       (c₀ ^ 4 + 4 * a₀ ^ 2 * b₀ ^ 2) / (2 * c₀ * (b₀ ^ 2 - a₀ ^ 2))) := rfl

/-- Leg-sorted classical Fermat transformation `(a₀, b₀, c₀) ↦ (min a₁ b₁, max a₁ b₁, c₁)`
preserving the ordering `a < b < c` of `IsRationalRightTriangle`. -/
@[expose]
def classicalFermatStep (a₀ b₀ c₀ : ℚ) : ℚ × ℚ × ℚ :=
  let t := classicalFermatRaw a₀ b₀ c₀
  (min t.1 t.2.1, max t.1 t.2.1, t.2.2)

/-- Unfolded formula for `classicalFermatStep`. -/
theorem classicalFermatStep_def (a₀ b₀ c₀ : ℚ) :
    classicalFermatStep a₀ b₀ c₀ =
      (min (classicalFermatRaw a₀ b₀ c₀).1 (classicalFermatRaw a₀ b₀ c₀).2.1,
       max (classicalFermatRaw a₀ b₀ c₀).1 (classicalFermatRaw a₀ b₀ c₀).2.1,
       (classicalFermatRaw a₀ b₀ c₀).2.2) := rfl

/-- For `θ = π / 2` and `0 < N`, every rational `(π / 2)`-triple automatically satisfies
`b ^ 2 - a ^ 2 ≠ 0` and `b ^ 2 - a ^ 2 ≠ 2 * a * c`. -/
theorem piDivTwo_triple_nondegenerate {N : ℕ} {a b c : ℚ} (hN : 0 < N)
    (h : IsThetaTriple RationalCosineAngle.piDivTwo N a b c) :
    b ^ 2 - a ^ 2 ≠ 0 ∧ b ^ 2 - a ^ 2 ≠ 2 * a * c := by
  obtain ⟨ha, _, _⟩ := isThetaTriple_ne_zero hN h
  obtain ⟨h1, _⟩ := (isThetaTriple_iff RationalCosineAngle.piDivTwo N a b c).mp h
  simp only [RationalCosineAngle.piDivTwo_s, RationalCosineAngle.piDivTwo_r,
    Int.cast_zero, Int.cast_one, mul_zero, zero_div, zero_mul, sub_zero] at h1
  refine ⟨?_, ?_⟩
  · intro hd0
    have h2sq : IsSquare (2 : ℚ) := ⟨c / a, by field_simp; linarith⟩
    rw [Rat.isSquare_ofNat_iff] at h2sq
    rcases h2sq with ⟨k, hk⟩
    have hk_le : k ≤ 2 := by nlinarith
    interval_cases k <;> omega
  · intro hfix
    have h3sq : IsSquare (3 : ℚ) := ⟨(b ^ 2 - 3 * a ^ 2) / (2 * a ^ 2), by
      field_simp
      linear_combination -((b ^ 2 - a ^ 2 + 2 * a * c) * hfix - 4 * a ^ 2 * h1)⟩
    rw [Rat.isSquare_ofNat_iff] at h3sq
    rcases h3sq with ⟨k, hk⟩
    have hk_le : k ≤ 2 := by nlinarith
    interval_cases k <;> omega

private lemma isThetaTriple_piDivTwo_of_rightTriangle {N : ℕ} {a b c : ℚ}
    (ht : IsRationalRightTriangle N a b c) :
    IsThetaTriple RationalCosineAngle.piDivTwo N a b c := by
  obtain ⟨_, _, _, _, _, h1, h2⟩ := (isRationalRightTriangle_iff N a b c).mp ht
  rw [isThetaTriple_iff]; simp [h1, h2]

/-- Every rational right triangle `(a₀, b₀, c₀)` of area `N` automatically satisfies `0 < N`,
`0 < b₀ ^ 2 - a₀ ^ 2`, and `b₀ ^ 2 - a₀ ^ 2 ≠ 2 * a₀ * c₀`. -/
theorem isRationalRightTriangle_fermat_conditions {N : ℕ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRationalRightTriangle N a₀ b₀ c₀) :
    0 < N ∧ 0 < b₀ ^ 2 - a₀ ^ 2 ∧ b₀ ^ 2 - a₀ ^ 2 ≠ 2 * a₀ * c₀ := by
  obtain ⟨ha₀, hb₀, _, hab_lt, _, _, h2⟩ := (isRationalRightTriangle_iff N a₀ b₀ c₀).mp ht
  have hN_rat : (0 : ℚ) < 2 * (N : ℚ) := by rw [← h2]; positivity
  have hN : 0 < N := by exact_mod_cast (show (0 : ℚ) < N by linarith)
  exact ⟨hN, by nlinarith,
    (piDivTwo_triple_nondegenerate hN (isThetaTriple_piDivTwo_of_rightTriangle ht)).2⟩

/-- Agreement between the algebraic formulas of `classicalFermatRaw` and the radical formulas in
terms of `√(c₀ ^ 4 - 16 * N ^ 2)` over `ℝ`, with strictly positive radicand. -/
theorem classicalFermatRaw_eq_real_sqrt {N : ℕ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRationalRightTriangle N a₀ b₀ c₀) :
    0 < (c₀ : ℝ) ^ 4 - 16 * (N : ℝ) ^ 2 ∧
    ((classicalFermatRaw a₀ b₀ c₀).1 : ℝ) =
      4 * (c₀ : ℝ) * (N : ℝ) / √((c₀ : ℝ) ^ 4 - 16 * (N : ℝ) ^ 2) ∧
    ((classicalFermatRaw a₀ b₀ c₀).2.1 : ℝ) =
      √((c₀ : ℝ) ^ 4 - 16 * (N : ℝ) ^ 2) / (2 * (c₀ : ℝ)) ∧
    ((classicalFermatRaw a₀ b₀ c₀).2.2 : ℝ) =
      ((c₀ : ℝ) ^ 4 + 16 * (N : ℝ) ^ 2) /
        (2 * (c₀ : ℝ) * √((c₀ : ℝ) ^ 4 - 16 * (N : ℝ) ^ 2)) := by
  obtain ⟨_, hd_pos, _⟩ := isRationalRightTriangle_fermat_conditions ht
  obtain ⟨_, _, hc₀, _, _, h1, h2⟩ := (isRationalRightTriangle_iff N a₀ b₀ c₀).mp ht
  have hd_real_pos : (0 : ℝ) < (b₀ : ℝ) ^ 2 - (a₀ : ℝ) ^ 2 := by
    simpa using (show ((0 : ℚ) : ℝ) < ((b₀ ^ 2 - a₀ ^ 2 : ℚ) : ℝ) by exact_mod_cast hd_pos)
  have h1R : (a₀ : ℝ) ^ 2 + (b₀ : ℝ) ^ 2 = (c₀ : ℝ) ^ 2 := by exact_mod_cast h1
  have h2R : (a₀ : ℝ) * (b₀ : ℝ) = 2 * (N : ℝ) := by exact_mod_cast h2
  have hrad_eq : (c₀ : ℝ) ^ 4 - 16 * (N : ℝ) ^ 2 = ((b₀ : ℝ) ^ 2 - (a₀ : ℝ) ^ 2) ^ 2 := by
    linear_combination ((a₀ : ℝ) ^ 2 + (b₀ : ℝ) ^ 2 + (c₀ : ℝ) ^ 2) * h1R.symm -
      4 * ((a₀ : ℝ) * (b₀ : ℝ) + 2 * (N : ℝ)) * h2R.symm
  have hrad_pos : 0 < (c₀ : ℝ) ^ 4 - 16 * (N : ℝ) ^ 2 := by rw [hrad_eq]; positivity
  have hsqrt : √((c₀ : ℝ) ^ 4 - 16 * (N : ℝ) ^ 2) = (b₀ : ℝ) ^ 2 - (a₀ : ℝ) ^ 2 := by
    rw [hrad_eq, Real.sqrt_sq (le_of_lt hd_real_pos)]
  have hc₀R : (c₀ : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc₀
  have hdR : (b₀ : ℝ) ^ 2 - (a₀ : ℝ) ^ 2 ≠ 0 := ne_of_gt hd_real_pos
  have h4ab : 4 * (a₀ : ℝ) ^ 2 * (b₀ : ℝ) ^ 2 = 16 * (N : ℝ) ^ 2 := by
    linear_combination 4 * ((a₀ : ℝ) * (b₀ : ℝ) + 2 * (N : ℝ)) * h2R
  rw [classicalFermatRaw_def, hsqrt]
  refine ⟨hrad_pos, ?_, by push_cast; rw [h4ab, hrad_eq]; field_simp, by push_cast; rw [h4ab]⟩
  push_cast
  rw [show 2 * (c₀ : ℝ) * (a₀ : ℝ) * (b₀ : ℝ) = 2 * (c₀ : ℝ) * ((a₀ : ℝ) * (b₀ : ℝ)) by ring, h2R]
  ring

private lemma classicalFermatRaw_swap_eq_fermatStepRaw {a₀ b₀ c₀ : ℚ}
    (hc₀ : c₀ ≠ 0) (hd : b₀ ^ 2 - a₀ ^ 2 ≠ 0) :
    let t := classicalFermatRaw a₀ b₀ c₀
    (t.2.1, t.1, t.2.2) = fermatStepRaw RationalCosineAngle.piDivTwo a₀ b₀ c₀ := by
  rw [classicalFermatRaw_def, fermatStepRaw_def]
  simp only [RationalCosineAngle.piDivTwo_r, RationalCosineAngle.piDivTwo_s,
    Int.cast_one, Int.cast_zero, Prod.mk.injEq]
  exact ⟨by ring, by field_simp; ring, by ring⟩

private lemma min_max_isRationalRightTriangle {N : ℕ} {u v w : ℚ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (huv : u ≠ v)
    (hpyth : u ^ 2 + v ^ 2 = w ^ 2) (harea : u * v = 2 * N) :
    IsRationalRightTriangle N (min u v) (max u v) w := by
  have hmin_pos : 0 < min u v := lt_min hu hv
  have hmax_pos : 0 < max u v := lt_of_lt_of_le hu (le_max_left u v)
  have hmin_lt_max : min u v < max u v :=
    lt_of_le_of_ne min_le_max (fun h ↦ huv (by
      rcases le_total u v with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at h; exact h
      · rw [min_eq_right hle, max_eq_left hle] at h; exact h.symm))
  have hsq_sum : (min u v) ^ 2 + (max u v) ^ 2 = w ^ 2 := by
    rcases le_total u v with hle | hle <;>
      [rw [min_eq_left hle, max_eq_right hle]; rw [min_eq_right hle, max_eq_left hle]] <;> linarith
  have hmax_lt_w : max u v < w := by
    by_contra hle; push Not at hle; nlinarith [sq_pos_of_pos hmin_pos]
  exact (isRationalRightTriangle_iff N _ _ _).mpr
    ⟨hmin_pos, hmax_pos, hw, hmin_lt_max, hmax_lt_w, hsq_sum, by rw [min_mul_max, harea]⟩

/-- Applying `classicalFermatStep` to a rational right triangle `(a₀, b₀, c₀)` of area `N` yields
another, strictly distinct rational right triangle of area `N`. -/
theorem classicalFermatStep_isRationalRightTriangle {N : ℕ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRationalRightTriangle N a₀ b₀ c₀) :
    IsRationalRightTriangle N (classicalFermatStep a₀ b₀ c₀).1
      (classicalFermatStep a₀ b₀ c₀).2.1 (classicalFermatStep a₀ b₀ c₀).2.2 ∧
      classicalFermatStep a₀ b₀ c₀ ≠ (a₀, b₀, c₀) := by
  obtain ⟨hN, hd_pos, hne_fix⟩ := isRationalRightTriangle_fermat_conditions ht
  obtain ⟨ha₀, _, hc₀, _, _, _, _⟩ := (isRationalRightTriangle_iff N a₀ b₀ c₀).mp ht
  have hd : b₀ ^ 2 - a₀ ^ 2 ≠ 0 := ne_of_gt hd_pos
  have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀
  have htr₀ := isThetaTriple_piDivTwo_of_rightTriangle ht
  have htr₁ := fermatStepRaw_isThetaTriple hN htr₀ hd
  rw [← classicalFermatRaw_swap_eq_fermatStepRaw hc₀_ne hd] at htr₁
  have hsimp := fermatStepRaw_eq_simplified hN htr₀ hd
  rw [← classicalFermatRaw_swap_eq_fermatStepRaw hc₀_ne hd] at hsimp
  simp only [RationalCosineAngle.piDivTwo_r, RationalCosineAngle.piDivTwo_s,
    Int.cast_one, Int.cast_zero, one_pow, mul_one, Prod.mk.injEq] at hsimp
  rcases hsimp with ⟨hb₁_eq, ha₁_eq, hc₁_eq⟩
  set a₁ := (classicalFermatRaw a₀ b₀ c₀).1
  set b₁ := (classicalFermatRaw a₀ b₀ c₀).2.1
  set c₁ := (classicalFermatRaw a₀ b₀ c₀).2.2
  have hN_pos : (0 : ℚ) < N := by exact_mod_cast hN
  have ha₁_pos : 0 < a₁ := by rw [ha₁_eq]; positivity
  have hb₁_pos : 0 < b₁ := by rw [hb₁_eq]; positivity
  have hc₁_pos : 0 < c₁ := by rw [hc₁_eq]; positivity
  obtain ⟨hpyth₁, harea₁⟩ := (isThetaTriple_iff RationalCosineAngle.piDivTwo N b₁ a₁ c₁).mp htr₁
  simp only [RationalCosineAngle.piDivTwo_s, RationalCosineAngle.piDivTwo_r,
    Int.cast_zero, Int.cast_one, mul_zero, zero_div, zero_mul, sub_zero, mul_one] at hpyth₁ harea₁
  have hab₁_ne : a₁ ≠ b₁ := fun hab_eq ↦
    (piDivTwo_triple_nondegenerate hN htr₁).1 (by rw [hab_eq]; ring)
  rw [classicalFermatStep_def]
  change IsRationalRightTriangle N (min a₁ b₁) (max a₁ b₁) c₁ ∧ (min a₁ b₁, max a₁ b₁, c₁) ≠
    (a₀, b₀, c₀)
  refine ⟨min_max_isRationalRightTriangle ha₁_pos hb₁_pos hc₁_pos hab₁_ne
    (by linarith) (by linarith), ?_⟩
  intro heq
  rw [Prod.mk.injEq, Prod.mk.injEq] at heq
  rcases le_total a₁ b₁ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at heq
    have hb₁_b₀ : (b₀ ^ 2 - a₀ ^ 2) / (2 * c₀) = b₀ := hb₁_eq.symm.trans heq.2.1
    have hmul : b₀ ^ 2 - a₀ ^ 2 = 2 * b₀ * c₀ := by
      field_simp at hb₁_b₀; linear_combination hb₁_b₀
    nlinarith [sq_pos_of_pos ha₀]
  · rw [min_eq_right hle, max_eq_left hle] at heq
    have hb₁_a₀ : (b₀ ^ 2 - a₀ ^ 2) / (2 * c₀) = a₀ := hb₁_eq.symm.trans heq.1
    exact hne_fix (by field_simp at hb₁_a₀; linear_combination hb₁_a₀)

private noncomputable def piDivTwoFermatSeq {N : ℕ} (hN : 0 < N)
    (T₀ : ThetaTriple RationalCosineAngle.piDivTwo N) :
    ℕ → ThetaTriple RationalCosineAngle.piDivTwo N
  | 0 => T₀
  | n + 1 =>
    fermatStep (piDivTwoFermatSeq hN T₀ n) hN
      (piDivTwo_triple_nondegenerate hN (piDivTwoFermatSeq hN T₀ n).prop).1

private lemma padicValRat_two_one_add_sq_of_zero {q : ℚ} (hq : q ≠ 0)
    (hv : padicValRat 2 q = 0) : padicValRat 2 (1 + q ^ 2) = 1 := by
  have h2_val : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
  have hnum_ne_int : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hnum_ne : (q.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum_ne_int
  have hden_ne_int : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hval_eq : padicValInt 2 q.num = padicValInt 2 (q.den : ℤ) := by
    have hdiv := hv
    rw [← Rat.num_div_den q, padicValRat.div hnum_ne hden_ne, padicValRat.of_int,
      show (q.den : ℚ) = ((q.den : ℤ) : ℚ) by push_cast; rfl, padicValRat.of_int] at hdiv
    omega
  have hnum_val0 : padicValInt 2 q.num = 0 := by
    by_contra hne0
    have h1 : 1 ≤ padicValInt 2 q.num := by omega
    have h2 : 1 ≤ padicValInt 2 (q.den : ℤ) := by omega
    have hd1 : ((2 : ℕ) : ℤ) ^ 1 ∣ q.num :=
      (padicValInt_dvd_iff_of_ne_one (by decide) 1 q.num).mpr (Or.inr h1)
    have hd2 : ((2 : ℕ) : ℤ) ^ 1 ∣ (q.den : ℤ) :=
      (padicValInt_dvd_iff_of_ne_one (by decide) 1 (q.den : ℤ)).mpr (Or.inr h2)
    have hn1 : (2 : ℕ) ∣ q.num.natAbs := Int.natCast_dvd.mp (by simpa using hd1)
    have hn2 : (2 : ℕ) ∣ q.den := Int.natCast_dvd_natCast.mp (by simpa using hd2)
    have hg : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hn1 hn2
    rw [q.reduced] at hg
    omega
  have hden_val0 : padicValInt 2 (q.den : ℤ) = 0 := by omega
  have hnum_not_dvd : ¬ (2 : ℤ) ∣ q.num := by
    intro hd
    have h := (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) 1 q.num).mp (by simpa using hd)
    omega
  have hden_not_dvd : ¬ (2 : ℤ) ∣ (q.den : ℤ) := by
    intro hd
    have h := (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) 1 (q.den : ℤ)).mp
      (by simpa using hd)
    omega
  set a : ℤ := q.num / 2
  set b : ℤ := (q.den : ℤ) / 2
  set t : ℤ := a * (a + 1) + b * (b + 1)
  set w : ℤ := 2 * t + 1
  have hz_eq : q.num ^ 2 + (q.den : ℤ) ^ 2 = 2 * w := by
    have ha : q.num = 2 * a + 1 := by omega
    have hb : (q.den : ℤ) = 2 * b + 1 := by omega
    rw [ha, hb]; dsimp only [w, t]; ring
  have hw_ne_int : w ≠ 0 := by omega
  have hw_not_dvd : ¬ (2 : ℤ) ∣ w := by omega
  have hw_val0 : padicValInt 2 w = 0 := by
    by_contra hne0
    have h1 : 1 ≤ padicValInt 2 w := by omega
    have hd : ((2 : ℕ) : ℤ) ^ 1 ∣ w :=
      (padicValInt_dvd_iff_of_ne_one (by decide) 1 w).mpr (Or.inr h1)
    exact hw_not_dvd (by simpa using hd)
  have hw_ne : (w : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw_ne_int
  have hw_val : padicValRat 2 (w : ℚ) = 0 := by
    rw [padicValRat.of_int, hw_val0]; rfl
  have hden_val : padicValRat 2 (q.den : ℚ) = 0 := by
    rw [show (q.den : ℚ) = ((q.den : ℤ) : ℚ) by push_cast; rfl, padicValRat.of_int, hden_val0]
    rfl
  have hrew : 1 + q ^ 2 = (2 * (w : ℚ)) / (q.den : ℚ) ^ 2 := by
    have hzQ : (q.num : ℚ) ^ 2 + (q.den : ℚ) ^ 2 = 2 * (w : ℚ) := by exact_mod_cast hz_eq
    conv_lhs => rw [← Rat.num_div_den q]
    field_simp
    linear_combination hzQ
  rw [hrew, padicValRat.div (mul_ne_zero two_ne_zero hw_ne) (pow_ne_zero 2 hden_ne),
    padicValRat.mul two_ne_zero hw_ne, padicValRat.pow, h2_val, hw_val, hden_val]
  ring

private lemma padicValRat_two_piDivTwo_aux {u v c : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (hpyth : u ^ 2 + v ^ 2 = c ^ 2) (hdiff : v ^ 2 - u ^ 2 ≠ 0)
    (hlt : padicValRat 2 u < padicValRat 2 v) :
    padicValRat 2 c = padicValRat 2 u ∧
    padicValRat 2 (v ^ 2 - u ^ 2) = 2 * padicValRat 2 u ∧
    padicValRat 2 (c ^ 4 + 4 * u ^ 2 * v ^ 2) = 4 * padicValRat 2 u := by
  have h2_val : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
  set ku := padicValRat 2 u
  set kv := padicValRat 2 v
  have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hv2_ne : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hu2_val : padicValRat 2 (u ^ 2) = 2 * ku := by simp [ku]
  have hv2_val : padicValRat 2 (v ^ 2) = 2 * kv := by simp [kv]
  have hc2_val : padicValRat 2 (c ^ 2) = 2 * ku := by
    rw [← hpyth, padicValRat.add_eq_of_lt (hpyth.symm ▸ pow_ne_zero 2 hc) hu2_ne hv2_ne
      (by rw [hu2_val, hv2_val]; omega), hu2_val]
  have hc_val : padicValRat 2 c = ku := by
    rw [padicValRat.pow] at hc2_val
    change (2 : ℤ) * padicValRat 2 c = 2 * ku at hc2_val
    omega
  have hdiff_val : padicValRat 2 (v ^ 2 - u ^ 2) = 2 * ku := by
    have hrew : v ^ 2 - u ^ 2 = -u ^ 2 + v ^ 2 := by ring
    rw [hrew, padicValRat.add_eq_of_lt (hrew ▸ hdiff) (neg_ne_zero.mpr hu2_ne) hv2_ne
      (by rw [padicValRat.neg, hu2_val, hv2_val]; omega), padicValRat.neg, hu2_val]
  have hnum_eq : c ^ 4 + 4 * u ^ 2 * v ^ 2 = u ^ 4 + (6 * u ^ 2 * v ^ 2 + v ^ 4) := by
    linear_combination (c ^ 2 + u ^ 2 + v ^ 2) * hpyth.symm
  have hnum_pos : 0 < c ^ 4 + 4 * u ^ 2 * v ^ 2 := by positivity
  have hrem_pos : 0 < 6 * u ^ 2 * v ^ 2 + v ^ 4 := by positivity
  have hu4_val : padicValRat 2 (u ^ 4) = 4 * ku := by simp [ku]
  have hv4_val : padicValRat 2 (v ^ 4) = 4 * kv := by simp [kv]
  have h3_val0 : padicValInt 2 3 = 0 := by
    by_contra hne0
    have h1 : 1 ≤ padicValInt 2 3 := by omega
    have hd : ((2 : ℕ) : ℤ) ^ 1 ∣ (3 : ℤ) :=
      (padicValInt_dvd_iff_of_ne_one (by decide) 1 3).mpr (Or.inr h1)
    omega
  have h6_val : padicValRat 2 (6 : ℚ) = 1 := by
    rw [show (6 : ℚ) = 2 * ((3 : ℤ) : ℚ) by norm_num,
      padicValRat.mul two_ne_zero (by norm_num), h2_val, padicValRat.of_int, h3_val0]
    ring
  have h6uv_val : padicValRat 2 (6 * u ^ 2 * v ^ 2) = 1 + 2 * ku + 2 * kv := by
    rw [padicValRat.mul (mul_ne_zero (by norm_num) hu2_ne) hv2_ne,
      padicValRat.mul (by norm_num) hu2_ne, h6_val, hu2_val, hv2_val]
  have hlt_rem : padicValRat 2 (u ^ 4) < padicValRat 2 (6 * u ^ 2 * v ^ 2 + v ^ 4) := by
    apply padicValRat.lt_add_of_lt (ne_of_gt hrem_pos)
    · rw [hu4_val, h6uv_val]; omega
    · rw [hu4_val, hv4_val]; omega
  have hnum_val : padicValRat 2 (c ^ 4 + 4 * u ^ 2 * v ^ 2) = 4 * ku := by
    rw [hnum_eq, padicValRat.add_eq_of_lt (hnum_eq ▸ ne_of_gt hnum_pos)
      (pow_ne_zero 4 hu) (ne_of_gt hrem_pos) hlt_rem, hu4_val]
  exact ⟨hc_val, hdiff_val, hnum_val⟩

private lemma padicValRat_two_fermatStep_piDivTwo_c {N : ℕ}
    (T : ThetaTriple RationalCosineAngle.piDivTwo N) (hN : 0 < N)
    (hd : T.b ^ 2 - T.a ^ 2 ≠ 0) :
    padicValRat 2 |(fermatStep T hN hd).c| = padicValRat 2 |T.c| - 1 := by
  have h2_val : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
  obtain ⟨ha, hb, hc⟩ := isThetaTriple_ne_zero hN T.prop
  obtain ⟨hpyth, harea⟩ := (isThetaTriple_iff _ _ _ _ _).mp T.prop
  simp only [RationalCosineAngle.piDivTwo_s, RationalCosineAngle.piDivTwo_r,
    Int.cast_zero, Int.cast_one, mul_zero, zero_div, zero_mul, sub_zero, mul_one] at hpyth harea
  have hne_val : padicValRat 2 T.a ≠ padicValRat 2 T.b := by
    intro heq
    have hq_val : padicValRat 2 (T.b / T.a) = 0 := by
      rw [padicValRat.div hb ha, heq, sub_self]
    have h1 := padicValRat_two_one_add_sq_of_zero (div_ne_zero hb ha) hq_val
    have hsq : 1 + (T.b / T.a) ^ 2 = (T.c / T.a) ^ 2 := by field_simp; linarith [hpyth]
    rw [hsq, padicValRat.pow] at h1
    change (2 : ℤ) * padicValRat 2 (T.c / T.a) = 1 at h1
    omega
  have h4ab : 16 * (N : ℚ) ^ 2 * ((RationalCosineAngle.piDivTwo.r : ℚ) ^ 2 -
      RationalCosineAngle.piDivTwo.s ^ 2) = 4 * T.a ^ 2 * T.b ^ 2 := by
    simp only [RationalCosineAngle.piDivTwo_r, RationalCosineAngle.piDivTwo_s,
      Int.cast_one, Int.cast_zero]
    linear_combination -4 * (T.a * T.b + 2 * (N : ℚ)) * harea
  have hvals : padicValRat 2 (T.b ^ 2 - T.a ^ 2) = 2 * padicValRat 2 T.c ∧
      padicValRat 2 (T.c ^ 4 + 4 * T.a ^ 2 * T.b ^ 2) = 4 * padicValRat 2 T.c := by
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · obtain ⟨h1, h2, h3⟩ := padicValRat_two_piDivTwo_aux ha hb hc hpyth hd hlt
      exact ⟨by rw [h1, h2], by rw [h1, h3]⟩
    · have hpyth' : T.b ^ 2 + T.a ^ 2 = T.c ^ 2 := by linarith
      have hd' : T.a ^ 2 - T.b ^ 2 ≠ 0 := fun h ↦ hd (by linarith)
      obtain ⟨h1, h2, h3⟩ := padicValRat_two_piDivTwo_aux hb ha hc hpyth' hd' hgt
      have hneg : T.b ^ 2 - T.a ^ 2 = -(T.a ^ 2 - T.b ^ 2) := by ring
      have hcomm : T.c ^ 4 + 4 * T.a ^ 2 * T.b ^ 2 = T.c ^ 4 + 4 * T.b ^ 2 * T.a ^ 2 := by ring
      exact ⟨by rw [hneg, padicValRat.neg, h1, h2], by rw [hcomm, h1, h3]⟩
  rw [padicValRat_abs, padicValRat_abs, fermatStep_c, h4ab]
  have hnum_pos : 0 < T.c ^ 4 + 4 * T.a ^ 2 * T.b ^ 2 := by positivity
  have h2c_ne : 2 * T.c ≠ 0 := mul_ne_zero two_ne_zero hc
  have hden_ne : 2 * T.c * (T.b ^ 2 - T.a ^ 2) ≠ 0 := mul_ne_zero h2c_ne hd
  rw [padicValRat.div (ne_of_gt hnum_pos) hden_ne, padicValRat.mul h2c_ne hd,
    padicValRat.mul two_ne_zero hc, hvals.1, hvals.2, h2_val]
  ring

private lemma padicValRat_two_piDivTwoFermatSeq {N : ℕ} (hN : 0 < N)
    (T₀ : ThetaTriple RationalCosineAngle.piDivTwo N) (n : ℕ) :
    padicValRat 2 |(piDivTwoFermatSeq hN T₀ n).c| = padicValRat 2 |T₀.c| - n := by
  induction n with
  | zero => simp [piDivTwoFermatSeq]
  | succ n ih =>
    change padicValRat 2 |(fermatStep (piDivTwoFermatSeq hN T₀ n) hN _).c| =
      padicValRat 2 |T₀.c| - (n + 1 : ℕ)
    rw [padicValRat_two_fermatStep_piDivTwo_c, ih]
    push_cast
    ring

/-- Every congruent number `N` admits infinitely many distinct rational right triangles of area
`N`. Proved via the strict decrease of `padicValRat 2 |(T n).c|` along `piDivTwoFermatSeq`
under standard Lean axioms alone. -/
theorem infinite_setOf_isRationalRightTriangle {N : ℕ} (hN : IsCongruentNumber N) :
    Set.Infinite {t : ℚ × ℚ × ℚ | IsRationalRightTriangle N t.1 t.2.1 t.2.2} := by
  obtain ⟨hN_pos, a₀, b₀, c₀, ht₀⟩ := (isCongruentNumber_iff N).mp hN
  let T₀ : ThetaTriple RationalCosineAngle.piDivTwo N :=
    ⟨a₀, b₀, c₀, isThetaTriple_piDivTwo_of_rightTriangle ht₀⟩
  let T := piDivTwoFermatSeq hN_pos T₀
  have hd : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 0 := fun n ↦
    (piDivTwo_triple_nondegenerate hN_pos (T n).prop).1
  let f : ℕ → ℚ × ℚ × ℚ := fun n ↦
    (min |(T n).a| |(T n).b|, max |(T n).a| |(T n).b|, |(T n).c|)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m n hmn_eq
    have hc_eq : |(T m).c| = |(T n).c| := congrArg (fun x ↦ x.2.2) hmn_eq
    have hv_eq := congrArg (padicValRat 2) hc_eq
    rw [padicValRat_two_piDivTwoFermatSeq hN_pos T₀ m,
      padicValRat_two_piDivTwoFermatSeq hN_pos T₀ n] at hv_eq
    omega
  · intro n
    change IsRationalRightTriangle N (min |(T n).a| |(T n).b|) (max |(T n).a| |(T n).b|) |(T n).c|
    have htri := abs_isThetaTriangle hN_pos (T n).prop
    obtain ⟨ha, hb, hc, htr⟩ := (isThetaTriangle_iff _ _ _ _ _).mp htri
    obtain ⟨h1, h2⟩ := (isThetaTriple_iff _ _ _ _ _).mp htr
    simp only [RationalCosineAngle.piDivTwo_s, RationalCosineAngle.piDivTwo_r,
      Int.cast_zero, Int.cast_one, mul_zero, zero_div, zero_mul, sub_zero, mul_one] at h1 h2
    have hab_ne : |(T n).a| ≠ |(T n).b| := fun hab_eq ↦
      hd n (by have : (T n).a ^ 2 = (T n).b ^ 2 := by rw [← sq_abs, ← sq_abs (T n).b, hab_eq]
               linarith)
    exact min_max_isRationalRightTriangle ha hb hc hab_ne h1 h2

end ClassicalFermat

end Papers.arxiv_2012_13451
