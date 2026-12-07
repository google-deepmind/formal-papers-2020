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
public import Papers.arxiv_2012_13451.FujiwaraTorsionConverse

import Mathlib.Tactic.IntervalCases

/-!
# Fujiwara's Rank Criterion for $\theta$-Congruent Number Elliptic Curves

This module formalizes Fujiwara's characterization of $\theta$-congruent numbers via rational
points of order greater than $2$ and positive Mordell–Weil rank on $E_N^\theta(\mathbb{Q})$,
together with concrete intended-domain instantiations:

1. **Order-greater-than-$2$ criterion**:
   `isThetaCongruent_iff_exists_nonTwoTorsion` and `isThetaCongruent_iff_exists_order_gt_two`
   proving that for $N > 0$, $N$ is $\theta$-congruent if and only if $E_N^\theta(\mathbb{Q})$
   possesses a rational point of order greater than $2$ (either finite order $> 2$ or infinite
   order).
2. **Torsion collapse and Fermat non-degeneracy for squarefree $N \nmid 6$**:
   `not_dvd_six_torsion_addEquiv_zmod_two_two` ($T_N^\theta(\mathbb{Q}) \simeq
   \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$),
   `not_dvd_six_fermat_conditions` ($b^2 - a^2 \neq 0$ and $b^2 - a^2 \neq 2ac$ for every
   rational $\theta$-triple), `notDvdSixFermatSeq`, and
   `not_dvd_six_nonTwoTorsion_not_isOfFinAddOrder`.
3. **Positive Mordell–Weil rank criterion & concrete instantiations**:
   `isThetaCongruent_iff_finrank_pos` proving $N$ is $\theta$-congruent $\iff
   \mathrm{rank}_{\mathbb{Z}} E_N^\theta(\mathbb{Q}) > 0$ for squarefree $N \nmid 6$,
   `not_dvd_six_infinite_thetaTriangles_of_isThetaCongruent`, and concrete verifications on
   $(\theta, N) = (\pi / 3, 6)$, $(\pi / 3, 10)$, and $(\pi / 2, 5)$
   (`isThetaCongruent_piDivThree_six`, `isThetaCongruent_piDivThree_ten`,
   `finrank_pos_thetaCurve_piDivThree_ten`, `finrank_pos_thetaCurve_piDivTwo_five`).

## Main declarations

* `Papers.arxiv_2012_13451.isThetaCongruent_iff_exists_nonTwoTorsion`,
  `Papers.arxiv_2012_13451.isThetaCongruent_iff_exists_order_gt_two`
* `Papers.arxiv_2012_13451.not_dvd_six_torsion_addEquiv_zmod_two_two`,
  `Papers.arxiv_2012_13451.not_dvd_six_fermat_conditions`,
  `Papers.arxiv_2012_13451.notDvdSixFermatSeq`,
  `Papers.arxiv_2012_13451.not_dvd_six_nonTwoTorsion_not_isOfFinAddOrder`
* `Papers.arxiv_2012_13451.isThetaCongruent_iff_finrank_pos`,
  `Papers.arxiv_2012_13451.not_dvd_six_infinite_thetaTriangles_of_isThetaCongruent`
* `Papers.arxiv_2012_13451.isThetaCongruent_piDivThree_six`,
  `Papers.arxiv_2012_13451.isThetaCongruent_piDivThree_ten`,
  `Papers.arxiv_2012_13451.finrank_pos_thetaCurve_piDivThree_ten`,
  `Papers.arxiv_2012_13451.finrank_pos_thetaCurve_piDivTwo_five`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  `fuj1` (lines 289–298), `fujproof` (lines 731–766).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### Part (1): $\theta$-congruent numbers and points of order greater than $2$ -/

section OrderGtTwo

/-- For `0 < N`, `N` is `θ`-congruent if and only if `thetaCurve θ N` admits a rational point `P`
with `(2 : ℕ) • P ≠ 0`. -/
theorem isThetaCongruent_iff_exists_nonTwoTorsion (θ : RationalCosineAngle) (N : ℕ)
    (hN : 0 < N) :
    IsThetaCongruent θ N ↔ Nonempty (NonTwoTorsionPoint θ N) := by
  constructor
  · rintro ⟨_, a, b, c, _, _, _, htr⟩
    exact ⟨psi θ N ⟨a, b, c, htr⟩ hN⟩
  · rintro ⟨P⟩
    let T := phi θ N P
    obtain ⟨ha, hb, hc, htr⟩ := abs_isThetaTriangle hN T.prop
    exact ⟨hN, |T.a|, |T.b|, |T.c|, ha, hb, hc, htr⟩

private lemma nonTwoTorsion_iff_order_gt_two {G : Type*} [AddCommGroup G] (P : G) :
    (2 : ℕ) • P ≠ 0 ↔ (IsOfFinAddOrder P ∧ 2 < addOrderOf P) ∨ ¬ IsOfFinAddOrder P := by
  constructor
  · intro h2P
    by_cases hfin : IsOfFinAddOrder P
    · left
      refine ⟨hfin, ?_⟩
      have hpos : 0 < addOrderOf P := addOrderOf_pos_iff.mpr hfin
      have hne1 : addOrderOf P ≠ 1 := fun h1 ↦ by
        have hP0 : (1 : ℕ) • P = 0 := h1 ▸ addOrderOf_nsmul_eq_zero P
        rw [one_nsmul] at hP0
        exact h2P (by simp [hP0])
      have hne2 : addOrderOf P ≠ 2 := fun h2 ↦
        h2P (h2 ▸ addOrderOf_nsmul_eq_zero P)
      omega
    · exact Or.inr hfin
  · rintro (⟨_, hgt⟩ | hnfin) h2P
    · have hdvd : addOrderOf P ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2P
      have hle : addOrderOf P ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    · exact hnfin (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, h2P⟩)

/-- Fujiwara's criterion (part 1): for `0 < N`, `N` is `θ`-congruent if and only if
`thetaCurve θ N` has a rational point of order greater than `2` (either finite order `> 2` or
infinite order). -/
theorem isThetaCongruent_iff_exists_order_gt_two (θ : RationalCosineAngle) (N : ℕ)
    (hN : 0 < N) :
    IsThetaCongruent θ N ↔
      ∃ P : (thetaCurve θ N).toAffine.Point,
        (IsOfFinAddOrder P ∧ 2 < addOrderOf P) ∨ ¬ IsOfFinAddOrder P := by
  rw [isThetaCongruent_iff_exists_nonTwoTorsion θ N hN]
  constructor
  · rintro ⟨⟨P, h2P⟩⟩
    exact ⟨P, (nonTwoTorsion_iff_order_gt_two P).mp h2P⟩
  · rintro ⟨P, hord⟩
    exact ⟨⟨P, (nonTwoTorsion_iff_order_gt_two P).mpr hord⟩⟩

end OrderGtTwo

/-! ### Part (2): Torsion collapse, Fermat non-degeneracy, and positive rank for $N \nmid 6$ -/

section RankCriterion

/-- When `N` is squarefree and `¬ (N ∣ 6)`, the rational torsion subgroup of `thetaCurve θ N` is
isomorphic to `ZMod 2 × ZMod 2`. -/
theorem not_dvd_six_torsion_addEquiv_zmod_two_two {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) (hN6 : ¬ (N ∣ 6)) :
    Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 2) := by
  refine (torsion_addEquiv_zmod_two_two_iff hsf).mpr ⟨?_, ?_, ?_⟩
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact hN6 (by decide)
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact hN6 (by decide)
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact hN6 (by decide)

/-- When `N` is squarefree and `¬ (N ∣ 6)`, every rational `θ`-triple `T` for `N` satisfies
`T.b ^ 2 - T.a ^ 2 ≠ 0` and `T.b ^ 2 - T.a ^ 2 ≠ 2 * T.a * T.c`: equality in either relation
would force `[2] ψ(T) = ptPos` or `[3] ψ(T) = 0`, contradicting `T_N^θ(ℚ) ≃+ ZMod 2 × ZMod 2`. -/
theorem not_dvd_six_fermat_conditions {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) (hN6 : ¬ (N ∣ 6)) (T : ThetaTriple θ N) :
    T.b ^ 2 - T.a ^ 2 ≠ 0 ∧ T.b ^ 2 - T.a ^ 2 ≠ 2 * T.a * T.c := by
  have hN : 0 < N := Nat.pos_of_ne_zero hsf.ne_zero
  obtain ⟨e⟩ := not_dvd_six_torsion_addEquiv_zmod_two_two hsf hN6
  have htor2 : ∀ Q : (thetaCurve θ N).toAffine.Point, IsOfFinAddOrder Q → (2 : ℕ) • Q = 0 := by
    intro Q hfin
    have hsub :
        (2 : ℕ) • (⟨Q, hfin⟩ : AddCommGroup.torsion (thetaCurve θ N).toAffine.Point) = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero]
      rcases e ⟨Q, hfin⟩ with ⟨x, y⟩
      ext <;> fin_cases x <;> fin_cases y <;> decide
    exact congrArg Subtype.val hsub
  have hd : T.b ^ 2 - T.a ^ 2 ≠ 0 := by
    intro hd0
    have h2P : (2 : ℕ) • (psi θ N T hN).1 = ptPos θ N hN :=
      ((two_nsmul_psi_xCoord_and_squares T hN).1 hd0).1
    have h4P : (4 : ℕ) • (psi θ N T hN).1 = 0 := by
      calc (4 : ℕ) • (psi θ N T hN).1 = (2 : ℕ) • ((2 : ℕ) • (psi θ N T hN).1) := by
            rw [← mul_nsmul]
        _ = (2 : ℕ) • ptPos θ N hN := by rw [h2P]
        _ = ptPos θ N hN + ptPos θ N hN := two_nsmul _
        _ = 0 := ptPos_add_self θ N hN
    have hfin : IsOfFinAddOrder (psi θ N T hN).1 :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, h4P⟩
    exact (psi θ N T hN).2 (htor2 _ hfin)
  refine ⟨hd, ?_⟩
  intro hfix
  have hstep_eq : fermatStep T hN hd = T :=
    not_ne_iff.mp ((fermatStep_ne_self_iff T hN hd).not.mpr (not_not.mpr hfix))
  have h2P : (2 : ℕ) • (psi θ N T hN).1 = -(psi θ N T hN).1 := by
    have hdup := (psi_fermatStep T hN hd).1
    rwa [hstep_eq] at hdup
  have h3P : (3 : ℕ) • (psi θ N T hN).1 = 0 := by
    calc (3 : ℕ) • (psi θ N T hN).1 = (2 : ℕ) • (psi θ N T hN).1 + (psi θ N T hN).1 := by
          rw [succ_nsmul]
      _ = -(psi θ N T hN).1 + (psi θ N T hN).1 := by rw [h2P]
      _ = 0 := neg_add_cancel _
  have hfin : IsOfFinAddOrder (psi θ N T hN).1 :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by decide, h3P⟩
  exact (psi θ N T hN).2 (htor2 _ hfin)

/-- Iterated generalized Fermat sequence starting from a rational `θ`-triple `T₀` when `N` is
squarefree and `¬ (N ∣ 6)`. -/
@[expose]
def notDvdSixFermatSeq {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) (hN6 : ¬ (N ∣ 6)) (T₀ : ThetaTriple θ N) :
    ℕ → ThetaTriple θ N
  | 0 => T₀
  | n + 1 =>
    fermatStep (notDvdSixFermatSeq hsf hN6 T₀ n) (Nat.pos_of_ne_zero hsf.ne_zero)
      (not_dvd_six_fermat_conditions hsf hN6 (notDvdSixFermatSeq hsf hN6 T₀ n)).1

@[simp]
theorem notDvdSixFermatSeq_zero {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) (hN6 : ¬ (N ∣ 6)) (T₀ : ThetaTriple θ N) :
    notDvdSixFermatSeq hsf hN6 T₀ 0 = T₀ := rfl

@[simp]
theorem notDvdSixFermatSeq_succ {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) (hN6 : ¬ (N ∣ 6)) (T₀ : ThetaTriple θ N) (n : ℕ) :
    notDvdSixFermatSeq hsf hN6 T₀ (n + 1) =
      fermatStep (notDvdSixFermatSeq hsf hN6 T₀ n) (Nat.pos_of_ne_zero hsf.ne_zero)
        (not_dvd_six_fermat_conditions hsf hN6 (notDvdSixFermatSeq hsf hN6 T₀ n)).1 := rfl

/-- When `N` is squarefree and `¬ (N ∣ 6)`, iterating `fermatStep` from `phi θ N P₀` for any
`P₀ : NonTwoTorsionPoint θ N` produces `P_n = (-1) ^ n • (2 ^ n) • P₀.1` with pairwise distinct
third-side magnitudes `|(T n).c|` (`fermatSeq_abs_c_pairwise_ne`), proving that `P₀.1` has
infinite order. -/
theorem not_dvd_six_nonTwoTorsion_not_isOfFinAddOrder {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) (hN6 : ¬ (N ∣ 6)) (P₀ : NonTwoTorsionPoint θ N) :
    ¬ IsOfFinAddOrder P₀.1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero hsf.ne_zero
  let T := notDvdSixFermatSeq hsf hN6 (phi θ N P₀)
  have hd : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 0 := fun n ↦
    (not_dvd_six_fermat_conditions hsf hN6 (T n)).1
  have hne : ∀ n, (T n).b ^ 2 - (T n).a ^ 2 ≠ 2 * (T n).a * (T n).c := fun n ↦
    (not_dvd_six_fermat_conditions hsf hN6 (T n)).2
  have hstep : ∀ n, T (n + 1) = fermatStep (T n) hN (hd n) := fun _ ↦ rfl
  have hpsi0 : (psi θ N (T 0) hN).1 = P₀.1 := by
    simpa [T] using congrArg Subtype.val ((nonTwoTorsionEquivThetaTriple θ N hN).left_inv P₀)
  rw [← hpsi0]
  exact fermatSeq_not_isOfFinAddOrder hN T hd hne hstep

/-- Fujiwara's criterion (part 2): for squarefree `N` with `¬ (N ∣ 6)`, `N` is `θ`-congruent if and
only if the Mordell–Weil rank `Module.finrank ℤ (thetaCurve θ N).toAffine.Point` is strictly
positive. -/
theorem isThetaCongruent_iff_finrank_pos (θ : RationalCosineAngle) (N : ℕ)
    (hsf : Squarefree N) (hN6 : ¬ (N ∣ 6)) :
    IsThetaCongruent θ N ↔ 0 < Module.finrank ℤ (thetaCurve θ N).toAffine.Point := by
  have hN : 0 < N := Nat.pos_of_ne_zero hsf.ne_zero
  rw [isThetaCongruent_iff_exists_nonTwoTorsion θ N hN,
    ← exists_not_isOfFinAddOrder_iff_finrank_pos θ N hN]
  constructor
  · rintro ⟨P₀⟩
    exact ⟨P₀.1, not_dvd_six_nonTwoTorsion_not_isOfFinAddOrder hsf hN6 P₀⟩
  · rintro ⟨P, hfin⟩
    exact ⟨⟨P, fun h2P ↦ hfin (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, h2P⟩)⟩⟩

/-- For squarefree `N` with `¬ (N ∣ 6)`, every `θ`-congruent number `N` admits infinitely many
distinct rational `θ`-triangles (even after ordering legs `t.1 ≤ t.2.1`). -/
theorem not_dvd_six_infinite_thetaTriangles_of_isThetaCongruent {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) (hN6 : ¬ (N ∣ 6)) (hcong : IsThetaCongruent θ N) :
    Set.Infinite {t : ℚ × ℚ × ℚ | IsThetaTriangle θ N t.1 t.2.1 t.2.2 ∧ t.1 ≤ t.2.1} := by
  have hN : 0 < N := Nat.pos_of_ne_zero hsf.ne_zero
  obtain ⟨_, a, b, c, _, _, _, htr⟩ := hcong
  let T := notDvdSixFermatSeq hsf hN6 ⟨a, b, c, htr⟩
  exact infinite_thetaTriangles_of_fermatSeq hN T
    (fun n ↦ (not_dvd_six_fermat_conditions hsf hN6 (T n)).1)
    (fun n ↦ (not_dvd_six_fermat_conditions hsf hN6 (T n)).2)
    (fun _ ↦ rfl)

end RankCriterion

/-! ### Concrete intended-domain instantiations -/

section ConcreteExamples

private lemma squarefree_five : Squarefree (5 : ℕ) := by
  rintro x ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp at hk
  · have hx : x ≤ 5 := by nlinarith
    interval_cases x
    · simp at hk
    · exact isUnit_one
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega

private lemma squarefree_ten : Squarefree (10 : ℕ) := by
  rintro x ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp at hk
  · have hx : x ≤ 10 := by nlinarith
    interval_cases x
    · simp at hk
    · exact isUnit_one
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega
    · simp at hk; omega

/-- `N = 6` is `(π / 3)`-congruent, witnessed by the rational `(π / 3)`-triangle `(3, 8, 7)`. -/
theorem isThetaCongruent_piDivThree_six :
    IsThetaCongruent RationalCosineAngle.piDivThree 6 :=
  ⟨by decide, 3, 8, 7, by norm_num, by norm_num, by norm_num, thetaTriplePiDivThreeSix.prop⟩

/-- `N = 10` is `(π / 3)`-congruent, witnessed by the rational `(π / 3)`-triangle `(8, 5, 7)`. -/
theorem isThetaCongruent_piDivThree_ten :
    IsThetaCongruent RationalCosineAngle.piDivThree 10 :=
  ⟨by decide, 8, 5, 7, by norm_num, by norm_num, by norm_num, by rw [isThetaTriple_iff]; norm_num⟩

/-- The `(π / 3)`-congruent number elliptic curve `E_10^(π / 3)(ℚ)` has strictly positive
Mordell–Weil rank. -/
theorem finrank_pos_thetaCurve_piDivThree_ten :
    0 < Module.finrank ℤ (thetaCurve RationalCosineAngle.piDivThree 10).toAffine.Point :=
  (isThetaCongruent_iff_finrank_pos RationalCosineAngle.piDivThree 10
    squarefree_ten (by decide)).mp isThetaCongruent_piDivThree_ten

/-- The congruent number elliptic curve `E_5^(π / 2)(ℚ)` has strictly positive Mordell–Weil rank,
witnessed by the classical rational right triangle `(3 / 2, 20 / 3, 41 / 6)` of area `5`. -/
theorem finrank_pos_thetaCurve_piDivTwo_five :
    0 < Module.finrank ℤ (thetaCurve RationalCosineAngle.piDivTwo 5).toAffine.Point :=
  (isThetaCongruent_iff_finrank_pos RationalCosineAngle.piDivTwo 5
    squarefree_five (by decide)).mp
    ⟨by decide, 3 / 2, 20 / 3, 41 / 6, by norm_num, by norm_num, by norm_num,
      by rw [isThetaTriple_iff]; norm_num⟩

end ConcreteExamples

end Papers.arxiv_2012_13451
