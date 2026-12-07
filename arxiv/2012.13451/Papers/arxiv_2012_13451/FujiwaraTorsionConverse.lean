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

public import Papers.arxiv_2012_13451.FujiwaraTorsionExplicit

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Converse Direction and Full Torsion Classification for $E_N^\theta(\mathbb{Q})$

This module formalizes the left-to-right (`⇒`) implications and the resulting complete `iff`
classification of the rational torsion subgroup $T_N^\theta(\mathbb{Q})$ of the
$\theta$-congruent number elliptic curve $E_N^\theta(\mathbb{Q})$ for squarefree $N$:

1. **Order-4 converse (`torsion_addEquiv_zmod_two_four_imp`)**:
   If $N$ is squarefree and $T_N^\theta(\mathbb{Q}) \simeq \mathbb{Z}/2\mathbb{Z} \times
   \mathbb{Z}/4\mathbb{Z}$, then `(θ, N)` satisfies Fujiwara Case (3)(i) or Case (3)(ii).
2. **Order-8 converse (`torsion_addEquiv_zmod_two_eight_imp`)**:
   If $N$ is squarefree and $T_N^\theta(\mathbb{Q}) \simeq \mathbb{Z}/2\mathbb{Z} \times
   \mathbb{Z}/8\mathbb{Z}$, then `(θ, N)` satisfies Fujiwara Case (1)(i) or Case (1)(ii).
3. **Order-6 converse (`torsion_addEquiv_zmod_two_six_imp`)**:
   If $N$ is squarefree and $T_N^\theta(\mathbb{Q}) \simeq \mathbb{Z}/2\mathbb{Z} \times
   \mathbb{Z}/6\mathbb{Z}$, then `(θ, N)` satisfies one of Fujiwara Cases (2)(i)–(iv).
4. **Complete `iff` classification**:
   `torsion_addEquiv_zmod_two_eight_iff`, `torsion_addEquiv_zmod_two_six_iff`,
   `torsion_addEquiv_zmod_two_four_iff`, `torsion_addEquiv_zmod_two_two_iff`, and
   `fujiwara_torsion_classification`.

## Main declarations

* `Papers.arxiv_2012_13451.torsion_addEquiv_zmod_two_four_imp`
* `Papers.arxiv_2012_13451.torsion_addEquiv_zmod_two_eight_imp`
* `Papers.arxiv_2012_13451.torsion_addEquiv_zmod_two_six_imp`
* `Papers.arxiv_2012_13451.torsion_addEquiv_zmod_two_eight_iff`
* `Papers.arxiv_2012_13451.torsion_addEquiv_zmod_two_six_iff`
* `Papers.arxiv_2012_13451.torsion_addEquiv_zmod_two_four_iff`
* `Papers.arxiv_2012_13451.torsion_addEquiv_zmod_two_two_iff`
* `Papers.arxiv_2012_13451.fujiwara_torsion_classification`

## Source correspondence

* `main.tex` (`arXiv:2012.13451v1`):
  `fuj2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_13451

/-! ### Private arithmetic, Pythagorean, and torsion-order helpers -/

section ArithmeticHelpers

private lemma isSquare_int_of_rat_nonneg {z : ℤ} (hz : 0 ≤ z) (hsq : IsSquare (z : ℚ)) :
    IsSquare z := by
  have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  rw [← hz_eq, Int.cast_natCast, Rat.isSquare_natCast_iff] at hsq
  rcases hsq with ⟨k, hk⟩
  exact ⟨k, by rw [← hz_eq]; exact_mod_cast hk⟩

private lemma isSquare_nat_of_rat {n : ℕ} (hsq : IsSquare (n : ℚ)) : IsSquare n :=
  Rat.isSquare_natCast_iff.mp hsq

private lemma exists_nat_sq_of_isSquare_int {z : ℤ} (hz : 0 < z) (hsq : IsSquare z) :
    ∃ n : ℕ, 0 < n ∧ z = (n : ℤ) ^ 2 := by
  rcases hsq with ⟨k, rfl⟩
  refine ⟨k.natAbs, Int.natAbs_pos.mpr (by rintro rfl; simp at hz), ?_⟩
  rw [← sq, Int.natAbs_sq]

private lemma exists_even_nat_sq_of_two_mul_eq_sq {z : ℤ} (hz : 0 < z) (hsq : IsSquare (2 * z)) :
    ∃ n : ℕ, 0 < n ∧ z = 2 * (n : ℤ) ^ 2 := by
  obtain ⟨w, _, hw⟩ := exists_nat_sq_of_isSquare_int (by omega) hsq
  have hdvd : 2 ∣ w := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (Int.ofNat_dvd.mp ⟨z, hw.symm⟩)
  rcases hdvd with ⟨n, rfl⟩
  refine ⟨n, by omega, ?_⟩
  push_cast at hw; linarith

private lemma prime_dvd_of_squarefree_mul_isSquare {N d : ℕ} (hsf : Squarefree N)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hsq : IsSquare (d * N)) : p ∣ d := by
  rcases hsq with ⟨k, hk⟩
  rcases hpN with ⟨M, rfl⟩
  have hpk : p ∣ k := hp.dvd_of_dvd_pow (n := 2) ⟨d * M, by rw [sq, ← hk]; ring⟩
  rcases hpk with ⟨m, rfl⟩
  by_contra hndvd
  have hcop : Nat.Coprime (p ^ 2) d := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left 2
  have hp2M : p ^ 2 ∣ p * M := hcop.dvd_of_dvd_mul_left ⟨m ^ 2, by linarith⟩
  exact hp.not_isUnit (hsf p (by simpa [sq] using hp2M))

private lemma dvd_of_squarefree_of_prime_dvd {N d : ℕ} (hsf : Squarefree N)
    (h : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ d) : N ∣ d := by
  induction N using Nat.strong_induction_on generalizing d with
  | ind N ih =>
    by_cases hN1 : N = 1
    · subst hN1; exact one_dvd d
    · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hN1
      obtain ⟨M, rfl⟩ := hpN
      obtain ⟨e, rfl⟩ := h p hp (dvd_mul_right p M)
      have hsfM : Squarefree M := hsf.of_mul_right
      have hnpM : ¬ p ∣ M := fun hpM ↦
        hp.not_isUnit (hsf p ⟨M / p, by rw [mul_assoc, Nat.mul_div_cancel' hpM]⟩)
      refine mul_dvd_mul_left p
        (ih M (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hsfM.ne_zero) hp.one_lt) hsfM ?_)
      intro q hq hqM
      rcases hq.dvd_mul.mp (h q hq (dvd_mul_of_dvd_right hqM p)) with hqp | hqe
      · exact False.elim (hnpM ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ hqM))
      · exact hqe

private lemma gcd_sq_eq_of_coprime_mul {a b k : ℕ} (hcop : Nat.Coprime a b)
    (hk : a * b = k * k) : Nat.gcd a k ^ 2 = a := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_mul, ← sq] at hk
    have hk0 : k = 0 := sq_eq_zero_iff.mp hk.symm
    subst hk0; simp
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  set g := Nat.gcd a k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k ha_pos
  apply Nat.dvd_antisymm
  · have h1 : g ^ 2 ∣ a * b := ⟨(k / g) ^ 2, by
      have hmul : g * (k / g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right a k)
      calc a * b = k * k := hk
        _ = (g * (k / g)) * (g * (k / g)) := by rw [hmul]
        _ = g ^ 2 * (k / g) ^ 2 := by ring⟩
    have hcop_g2b : Nat.Coprime (g ^ 2) b :=
      Nat.Coprime.of_dvd_left (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a k) 2) (hcop.pow_left 2)
    exact hcop_g2b.dvd_of_dvd_mul_right h1
  · have hcop_ak : Nat.Coprime (a / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul_eq : (a / g) * b = g * (k / g) ^ 2 := by
      apply mul_left_cancel₀ hg_pos.ne'
      calc g * ((a / g) * b) = (g * (a / g)) * b := by ring
        _ = a * b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a k)]
        _ = k * k := hk
        _ = (g * (k / g)) * (g * (k / g)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a k)]
        _ = g * (g * (k / g) ^ 2) := by ring
    have hag_dvd_g : (a / g) ∣ g := (hcop_ak.pow_right 2).dvd_of_dvd_mul_right ⟨b, hmul_eq.symm⟩
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left a k), sq]
    exact mul_dvd_mul_left g hag_dvd_g

private lemma isSquare_of_coprime_mul {a b : ℕ} (hcop : Nat.Coprime a b)
    (hsq : IsSquare (a * b)) : IsSquare a ∧ IsSquare b := by
  rcases hsq with ⟨k, hk⟩
  have hga := gcd_sq_eq_of_coprime_mul hcop hk
  have hgb := gcd_sq_eq_of_coprime_mul hcop.symm (mul_comm b a ▸ hk)
  exact ⟨⟨Nat.gcd a k, by rw [← sq, hga]⟩, ⟨Nat.gcd b k, by rw [← sq, hgb]⟩⟩

private lemma pythagorean_odd_even_sq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (heven : Even a) (hodd : Odd b) (hcop : Nat.Coprime a b) (hpyth : b ^ 2 + a ^ 2 = c ^ 2) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ ¬ (u % 2 = v % 2) ∧
      b = u ^ 2 - v ^ 2 ∧ a = 2 * u * v := by
  have hbc : b < c := by nlinarith
  have hc_odd : Odd c := by
    refine Nat.odd_iff.mpr ?_
    rcases heven with ⟨k, rfl⟩
    rcases hodd with ⟨m, rfl⟩
    have hmod : (c * c) % 2 = 1 := by
      rw [← sq, ← hpyth]; ring_nf; omega
    have hc2 : c % 2 < 2 := Nat.mod_lt c (by decide)
    have hmul : (c * c) % 2 = ((c % 2) * (c % 2)) % 2 := Nat.mul_mod c c 2
    interval_cases h : c % 2 <;> simp_all
  have hcb_even : Even (c - b) := by
    rcases hodd with ⟨m, rfl⟩; rcases hc_odd with ⟨t, rfl⟩; exact ⟨t - m, by omega⟩
  have hcpb_even : Even (c + b) := by
    rcases hodd with ⟨m, rfl⟩; rcases hc_odd with ⟨t, rfl⟩; exact ⟨t + m + 1, by omega⟩
  rcases hcb_even with ⟨x, hx⟩
  rcases hcpb_even with ⟨y, hy⟩
  rcases heven with ⟨a', ha'⟩
  have hx_pos : 0 < x := by omega
  have hy_pos : 0 < y := by omega
  have hxy_lt : x < y := by omega
  have hxy_sq : x * y = a' ^ 2 := by
    have hdiff : (c - b) * (c + b) = a ^ 2 := by
      zify [le_of_lt hbc]; linarith
    rw [hx, hy, ha'] at hdiff
    nlinarith
  have hcop_xy : Nat.Coprime x y := by
    apply Nat.coprime_of_dvd
    intro p hp hpx hpy
    have hpb : p ∣ b := by
      have : b = y - x := by omega
      rw [this]; exact Nat.dvd_sub hpy hpx
    have hpa : p ∣ a := by
      rcases hpx with ⟨k, rfl⟩
      rw [ha', ← two_mul]
      refine dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow (n := 2) ⟨k * y, ?_⟩) 2
      calc a' ^ 2 = (p * k) * y := hxy_sq.symm
        _ = p * (k * y) := by ring
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  obtain ⟨⟨v, hv_sq⟩, ⟨u, hu_sq⟩⟩ := isSquare_of_coprime_mul hcop_xy ⟨a', by nlinarith [sq a']⟩
  rw [← sq] at hv_sq hu_sq
  have hv_pos : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv_sq; omega)
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu_sq; omega)
  have hvu : v < u := by nlinarith
  have hcop_uv : Nat.Coprime u v := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpv
    exact hp.not_dvd_one (hcop_xy.gcd_eq_one ▸
      Nat.dvd_gcd (hv_sq ▸ dvd_pow hpv (by decide)) (hu_sq ▸ dvd_pow hpu (by decide)))
  have hb_eq : b = u ^ 2 - v ^ 2 := by omega
  have ha_eq : a = 2 * u * v := by
    have ha2 : a ^ 2 = (2 * u * v) ^ 2 := by
      rw [ha', show (a' + a') ^ 2 = 4 * a' ^ 2 by ring, ← hxy_sq, hv_sq, hu_sq]; ring
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) ha2
  have hpar : ¬ (u % 2 = v % 2) := by
    intro hmod
    have hev_b : Even b := by
      rw [hb_eq]
      have hmod2 : u ^ 2 % 2 = v ^ 2 % 2 := by simp [Nat.mul_mod, sq, hmod]
      exact Nat.even_iff.mpr (by omega)
    exact (Nat.not_even_iff_odd.mpr hodd) hev_b
  exact ⟨u, v, hu_pos, hv_pos, hvu, hcop_uv, hpar, hb_eq, ha_eq⟩

private lemma coprime_r_r_sub_s (θ : RationalCosineAngle) :
    Nat.Coprime θ.r.natAbs (θ.r - θ.s).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpr hprs
  have hprZ : (p : ℤ) ∣ θ.r := Int.natCast_dvd.mpr hpr
  have hprsZ : (p : ℤ) ∣ θ.r - θ.s := Int.natCast_dvd.mpr hprs
  have hpsZ : (p : ℤ) ∣ θ.s := by
    have : θ.s = θ.r - (θ.r - θ.s) := by ring
    rw [this]; exact dvd_sub hprZ hprsZ
  exact hp.not_dvd_one (θ.coprime.gcd_eq_one ▸ Nat.dvd_gcd hpr (Int.natCast_dvd.mp hpsZ))

private lemma coprime_r_r_add_s (θ : RationalCosineAngle) :
    Nat.Coprime θ.r.natAbs (θ.r + θ.s).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpr hprs
  have hprZ : (p : ℤ) ∣ θ.r := Int.natCast_dvd.mpr hpr
  have hprsZ : (p : ℤ) ∣ θ.r + θ.s := Int.natCast_dvd.mpr hprs
  have hpsZ : (p : ℤ) ∣ θ.s := by
    have : θ.s = (θ.r + θ.s) - θ.r := by ring
    rw [this]; exact dvd_sub hprsZ hprZ
  exact hp.not_dvd_one (θ.coprime.gcd_eq_one ▸ Nat.dvd_gcd hpr (Int.natCast_dvd.mp hpsZ))

private lemma exists_pt_of_torsion_addEquiv {θ : RationalCosineAngle} {N k : ℕ}
    (he : Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod k)) :
    ∃ P : (thetaCurve θ N).toAffine.Point, ∀ m : ℕ, m • P = 0 ↔ k ∣ m := by
  obtain ⟨e⟩ := he
  let Pt := e.symm (0, (1 : ZMod k))
  refine ⟨Pt.1, fun m ↦ ?_⟩
  have h1 : m • Pt.1 = 0 ↔ m • Pt = 0 :=
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [h1, ← e.injective.eq_iff, map_nsmul, map_zero, e.apply_symm_apply,
    Prod.smul_mk, smul_zero, Prod.mk_eq_zero, eq_self, true_and, nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff]

private lemma half_ptPos_implies_N_one_or_two_and_squares {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) (P : (thetaCurve θ N).toAffine.Point)
    (h2P : (2 : ℕ) • P ≠ 0) (h4P : (4 : ℕ) • P = 0) :
    ∃ hN : 0 < N, (2 : ℕ) • P = ptPos θ N hN ∧
      ((N = 1 ∧ IsSquare (2 * θ.r) ∧ IsSquare (θ.r - θ.s)) ∨
       (N = 2 ∧ IsSquare θ.r ∧ IsSquare (2 * (θ.r - θ.s)))) := by
  have hN : 0 < N := Nat.pos_of_ne_zero hsf.ne_zero
  have h2_2P : (2 : ℕ) • ((2 : ℕ) • P) = 0 := by
    calc (2 : ℕ) • ((2 : ℕ) • P) = (4 : ℕ) • P := by rw [← mul_nsmul]
      _ = 0 := h4P
  let T := phi θ N ⟨P, h2P⟩
  have hpsiP : (psi θ N T hN).1 = P := by
    simpa using congrArg Subtype.val ((nonTwoTorsionEquivThetaTriple θ N hN).left_inv ⟨P, h2P⟩)
  obtain ⟨_, ⟨y₂, h₂, h2P_some⟩, hsq_sub, _⟩ := two_nsmul_psi_xCoord_and_squares T hN
  rw [hpsiP] at h2P_some
  have h2P_pos : (2 : ℕ) • P = ptPos θ N hN := by
    rcases (two_nsmul_eq_zero_iff θ N hN ((2 : ℕ) • P)).mp h2_2P with h0 | h0 | h0 | h0
    · exact absurd h0 h2P
    · exfalso
      have h0' := h2P_some.symm.trans h0
      rw [ptZero_eq θ N hN (thetaCurve_nonsingular_of_equation hN
            ((thetaCurve_equation_factored_iff θ N 0 0).mpr (by ring))),
        WeierstrassCurve.Affine.Point.some.injEq] at h0'
      have hc0 : T.c = 0 := sq_eq_zero_iff.mp (by linarith [h0'.1])
      exact (isThetaTriple_ne_zero hN T.prop).2.2 hc0
    · exfalso
      have h0' := h2P_some.symm.trans h0
      rw [ptNeg_eq θ N hN (thetaCurve_nonsingular_of_equation hN
            ((thetaCurve_equation_factored_iff θ N _ 0).mpr (by ring))),
        WeierstrassCurve.Affine.Point.some.injEq] at h0'
      have hN_pos : (0 : ℚ) < N := Nat.cast_pos.mpr hN
      have hr_s_pos := θ.r_add_s_rat_pos
      have hc_nn : (0 : ℚ) ≤ T.c ^ 2 / 4 := by positivity
      linarith [mul_pos hr_s_pos hN_pos, h0'.1]
    · exact h0
  have hc_eq : T.c ^ 2 / 4 = ((θ.r : ℚ) - θ.s) * N := by
    have h := h2P_some.symm.trans h2P_pos
    rw [ptPos_eq θ N hN (thetaCurve_nonsingular_of_equation hN
          ((thetaCurve_equation_factored_iff θ N _ 0).mpr (by ring))),
      WeierstrassCurve.Affine.Point.some.injEq] at h
    exact h.1
  have hab : T.a = T.b := by
    have h0 : ((T.a - T.b) / 2) ^ 2 = 0 := by linarith [hsq_sub, hc_eq]
    linarith [sq_eq_zero_iff.mp h0]
  have h2rN_sq : IsSquare (2 * θ.r * (N : ℤ)) := by
    refine isSquare_int_of_rat_nonneg (by have := θ.r_pos; positivity) ⟨T.a, ?_⟩
    have h2 := ((isThetaTriple_iff θ N T.a T.b T.c).mp T.prop).2
    push_cast; rw [← hab] at h2; linear_combination -h2
  have hrsN_sq : IsSquare ((θ.r - θ.s) * (N : ℤ)) := by
    refine isSquare_int_of_rat_nonneg (by have := θ.r_sub_s_pos; positivity) ⟨T.c / 2, ?_⟩
    push_cast; linear_combination -hc_eq
  have h2rN_nat : IsSquare (2 * θ.r.natAbs * N) := by
    rcases h2rN_sq with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [abs_of_nonneg (le_of_lt θ.r_pos), ← abs_mul, abs_of_nonneg (mul_self_nonneg k)]
    exact hk
  have hrsN_nat : IsSquare ((θ.r - θ.s).natAbs * N) := by
    rcases hrsN_sq with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [abs_of_nonneg (le_of_lt θ.r_sub_s_pos), ← abs_mul, abs_of_nonneg (mul_self_nonneg k)]
    exact hk
  have hN_dvd2 : N ∣ 2 := by
    apply dvd_of_squarefree_of_prime_dvd hsf
    intro p hp hpN
    have hp_2r : p ∣ 2 * θ.r.natAbs :=
      prime_dvd_of_squarefree_mul_isSquare hsf hp hpN h2rN_nat
    have hp_rs : p ∣ (θ.r - θ.s).natAbs :=
      prime_dvd_of_squarefree_mul_isSquare hsf hp hpN hrsN_nat
    rcases hp.dvd_mul.mp hp_2r with hp2 | hpr
    · exact hp2
    · exact False.elim (hp.not_dvd_one
        ((coprime_r_r_sub_s θ).gcd_eq_one ▸ Nat.dvd_gcd hpr hp_rs))
  have hN_le2 : N ≤ 2 := Nat.le_of_dvd (by decide) hN_dvd2
  refine ⟨hN, h2P_pos, ?_⟩
  interval_cases N
  · exact Or.inl ⟨rfl, by simpa using h2rN_sq, by simpa using hrsN_sq⟩
  · right
    refine ⟨rfl, ?_, by simpa [mul_comm] using hrsN_sq⟩
    rcases h2rN_sq with ⟨k, hk⟩
    push_cast at hk
    rw [← sq] at hk
    have hk2 : (2 : ℤ) ∣ k := Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * θ.r, by linarith⟩
    rcases hk2 with ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    have hm4 : 4 * θ.r = 4 * (m * m) := by linarith [show (2 * m) ^ 2 = 4 * (m * m) by ring]
    linarith

private lemma real_lt_one_add_sqrt_two_mul {u v : ℕ} (hv : 0 < v) (hvu : v < u)
    (hlt : ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4 < (2 * (u : ℤ) * v) ^ 4) :
    (u : ℝ) < (1 + Real.sqrt 2) * v := by
  have hltR : ((u : ℝ) ^ 2 - (v : ℝ) ^ 2) ^ 4 < (2 * (u : ℝ) * (v : ℝ)) ^ 4 := by
    exact_mod_cast hlt
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hvuR : (v : ℝ) < u := Nat.cast_lt.mpr hvu
  have hsub_pos : (0 : ℝ) < (u : ℝ) ^ 2 - (v : ℝ) ^ 2 := by nlinarith
  have h2uv_pos : (0 : ℝ) < 2 * (u : ℝ) * (v : ℝ) := by nlinarith
  have hsq2 : ((u : ℝ) ^ 2 - (v : ℝ) ^ 2) ^ 2 < (2 * (u : ℝ) * (v : ℝ)) ^ 2 := by nlinarith
  have hlin : (u : ℝ) ^ 2 - (v : ℝ) ^ 2 < 2 * (u : ℝ) * (v : ℝ) := by nlinarith
  have hsq_rt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have huv_sub_pos : (0 : ℝ) < (u : ℝ) - v := sub_pos.mpr hvuR
  have hsq_uv : ((u : ℝ) - v) ^ 2 < (Real.sqrt 2 * v) ^ 2 := by
    rw [mul_pow, hsq_rt]; linarith
  have huv_lt : (u : ℝ) - v < Real.sqrt 2 * v := by
    by_contra hge
    push Not at hge
    have hnonneg : 0 ≤ ((u : ℝ) - v) - Real.sqrt 2 * v := sub_nonneg.mpr hge
    have hsum_pos : 0 < ((u : ℝ) - v) + Real.sqrt 2 * v :=
      add_pos huv_sub_pos (mul_pos hsqrt_pos hvR)
    have hdiff_nn : 0 ≤ (((u : ℝ) - v) - Real.sqrt 2 * v) * (((u : ℝ) - v) + Real.sqrt 2 * v) :=
      mul_nonneg hnonneg (le_of_lt hsum_pos)
    linarith [show (((u : ℝ) - v) - Real.sqrt 2 * v) * (((u : ℝ) - v) + Real.sqrt 2 * v) =
      ((u : ℝ) - v) ^ 2 - (Real.sqrt 2 * v) ^ 2 by ring]
  linarith

private lemma real_one_add_sqrt_two_mul_lt {u v : ℕ} (hv : 0 < v) (hvu : v < u)
    (hlt : (2 * (u : ℤ) * v) ^ 4 < ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4) :
    (1 + Real.sqrt 2) * v < (u : ℝ) := by
  have hltR : (2 * (u : ℝ) * (v : ℝ)) ^ 4 < ((u : ℝ) ^ 2 - (v : ℝ) ^ 2) ^ 4 := by
    exact_mod_cast hlt
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hvuR : (v : ℝ) < u := Nat.cast_lt.mpr hvu
  have hsub_pos : (0 : ℝ) < (u : ℝ) ^ 2 - (v : ℝ) ^ 2 := by nlinarith
  have h2uv_pos : (0 : ℝ) < 2 * (u : ℝ) * (v : ℝ) := by nlinarith
  have hsq2 : (2 * (u : ℝ) * (v : ℝ)) ^ 2 < ((u : ℝ) ^ 2 - (v : ℝ) ^ 2) ^ 2 := by nlinarith
  have hlin : 2 * (u : ℝ) * (v : ℝ) < (u : ℝ) ^ 2 - (v : ℝ) ^ 2 := by nlinarith
  have hsq_rt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have huv_sub_pos : (0 : ℝ) < (u : ℝ) - v := sub_pos.mpr hvuR
  have hsq_uv : (Real.sqrt 2 * v) ^ 2 < ((u : ℝ) - v) ^ 2 := by
    rw [mul_pow, hsq_rt]; linarith
  have huv_gt : Real.sqrt 2 * v < (u : ℝ) - v := by nlinarith
  linarith

private lemma not_sq_two_mul_cases {m k : ℕ} (hk : m = k * k)
    (hm : m = 2 ∨ m = 6 ∨ m = 8 ∨ m = 12 ∨ m = 18 ∨ m = 24 ∨ m = 72) : False := by
  have hk9 : k < 9 := by
    by_contra hge
    push Not at hge
    have h9 : 9 * 9 ≤ k * k := Nat.mul_self_le_mul_self hge
    omega
  interval_cases k <;> omega

private lemma dvd_six_two_mul_isSquare_cases {d N : ℕ} (hd : d ∣ 6) (hN : N ∣ 6)
    (hsq : IsSquare (2 * d * N)) :
    (d = 1 ∧ N = 2) ∨ (d = 2 ∧ N = 1) ∨ (d = 3 ∧ N = 6) ∨ (d = 6 ∧ N = 3) := by
  have hd_le6 : d ≤ 6 := Nat.le_of_dvd (by decide) hd
  have hN_le6 : N ≤ 6 := Nat.le_of_dvd (by decide) hN
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
    interval_cases d <;> simp at hd <;> decide
  have hN_cases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 6 := by
    interval_cases N <;> simp at hN <;> decide
  rcases hsq with ⟨k, hk⟩
  rcases hd_cases with rfl | rfl | rfl | rfl <;>
    rcases hN_cases with rfl | rfl | rfl | rfl <;>
    norm_num at hk <;>
    first
    | exact False.elim (not_sq_two_mul_cases hk (by decide))
    | simp

end ArithmeticHelpers

/-! ### Left-to-right (`⇒`) converse implications -/

section ConverseImplications

/-- Left-to-right (`⇒`) direction of Fujiwara's order-4 classification: for squarefree `N`,
if the torsion subgroup of `thetaCurve θ N` is isomorphic to `ZMod 2 × ZMod 4`, then `(θ, N)`
satisfies Case (3)(i) or Case (3)(ii). -/
theorem torsion_addEquiv_zmod_two_four_imp {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N)
    (he : Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 4)) :
    IsFujiwaraCase3i θ N ∨ IsFujiwaraCase3ii θ N := by
  obtain ⟨P, hord⟩ := exists_pt_of_torsion_addEquiv he
  have h2P : (2 : ℕ) • P ≠ 0 := fun h ↦ by have := (hord 2).mp h; omega
  have h4P : (4 : ℕ) • P = 0 := (hord 4).mpr (dvd_refl 4)
  obtain ⟨_, _, hcases⟩ := half_ptPos_implies_N_one_or_two_and_squares hsf P h2P h4P
  obtain ⟨e4⟩ := he
  rcases hcases with ⟨rfl, hr_sq, hrs_sq⟩ | ⟨rfl, hr_sq, hrs_sq⟩
  · refine Or.inl ⟨rfl, hr_sq, hrs_sq, fun h1 ↦ ?_⟩
    obtain ⟨e8⟩ := isFujiwaraCase1_torsion_addEquiv (Or.inl h1)
    have hcard := Fintype.card_congr (e4.symm.trans e8).toEquiv
    simp at hcard
  · refine Or.inr ⟨rfl, hr_sq, hrs_sq, fun h1 ↦ ?_⟩
    obtain ⟨e8⟩ := isFujiwaraCase1_torsion_addEquiv (Or.inr h1)
    have hcard := Fintype.card_congr (e4.symm.trans e8).toEquiv
    simp at hcard

/-- Left-to-right (`⇒`) direction of Fujiwara's order-8 classification: for squarefree `N`,
if the torsion subgroup of `thetaCurve θ N` is isomorphic to `ZMod 2 × ZMod 8`, then `(θ, N)`
satisfies Case (1)(i) or Case (1)(ii). -/
theorem torsion_addEquiv_zmod_two_eight_imp {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N)
    (he : Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 8)) :
    IsFujiwaraCase1i θ N ∨ IsFujiwaraCase1ii θ N := by
  obtain ⟨Q, hord⟩ := exists_pt_of_torsion_addEquiv he
  have h2Q : (2 : ℕ) • Q ≠ 0 := fun h ↦ by have := (hord 2).mp h; omega
  have h4Q : (4 : ℕ) • Q ≠ 0 := fun h ↦ by have := (hord 4).mp h; omega
  have h8Q : (8 : ℕ) • Q = 0 := (hord 8).mpr (dvd_refl 8)
  let P := (2 : ℕ) • Q
  have h2P : (2 : ℕ) • P ≠ 0 := by
    rw [show (2 : ℕ) • P = (4 : ℕ) • Q by simp [P, ← mul_nsmul]]; exact h4Q
  have h4P : (4 : ℕ) • P = 0 := by
    rw [show (4 : ℕ) • P = (8 : ℕ) • Q by simp [P, ← mul_nsmul]]; exact h8Q
  obtain ⟨hN, h2P_pos, hcases⟩ := half_ptPos_implies_N_one_or_two_and_squares hsf P h2P h4P
  let T := phi θ N ⟨Q, h2Q⟩
  have hpsiQ : (psi θ N T hN).1 = Q := by
    simpa using congrArg Subtype.val ((nonTwoTorsionEquivThetaTriple θ N hN).left_inv ⟨Q, h2Q⟩)
  obtain ⟨⟨hP_ns, hP_some⟩, _⟩ := two_nsmul_psi_coords T hN
  rw [hpsiQ] at hP_some
  obtain ⟨_, _, hsq_sub, hsq_add⟩ := two_nsmul_psi_xCoord_and_squares T hN
  set xP := T.c ^ 2 / 4
  set yP := -T.c * (T.b ^ 2 - T.a ^ 2) / 8
  have hPP : P + P = (2 : ℕ) • P := (two_nsmul P).symm
  have hyP : yP ≠ 0 := by
    intro hy0
    apply h2P
    have hP_eq : P = WeierstrassCurve.Affine.Point.some xP yP hP_ns := hP_some
    have hnegY : yP = (thetaCurve θ N).toAffine.negY xP yP := by
      rw [thetaCurve_negY, hy0, neg_zero]
    rw [← hPP, hP_eq, WeierstrassCurve.Affine.Point.add_self_of_Y_eq hnegY]
  obtain ⟨h2P_ns, h2P_add⟩ := thetaCurve_add_self_of_Y_ne hP_ns hyP
  have h2P_eq : P + P = ptPos θ N hN := hPP.trans h2P_pos
  have h2P_some' : P + P = WeierstrassCurve.Affine.Point.some _ _ h2P_ns := by
    rw [show P = (2 : ℕ) • Q from rfl, hP_some, h2P_add]
  have h2P_ptPos := h2P_some'.symm.trans h2P_eq
  rw [ptPos_eq θ N hN (thetaCurve_nonsingular_of_equation hN
        ((thetaCurve_equation_factored_iff θ N _ 0).mpr (by ring))),
    WeierstrassCurve.Affine.Point.some.injEq] at h2P_ptPos
  have heqP := (thetaCurve_equation_iff θ N xP yP).mp hP_ns.1
  have hquad : (xP - ((θ.r : ℚ) - θ.s) * N) ^ 2 =
      2 * (θ.r : ℚ) * ((θ.r : ℚ) - θ.s) * (N : ℚ) ^ 2 := by
    have hyP2 : yP ^ 2 ≠ 0 := pow_ne_zero 2 hyP
    have hlam_eq := h2P_ptPos.1
    field_simp at hlam_eq
    have hsq0 : ((xP - ((θ.r : ℚ) - θ.s) * N) ^ 2 -
        2 * (θ.r : ℚ) * ((θ.r : ℚ) - θ.s) * (N : ℚ) ^ 2) ^ 2 = 0 := by
      linear_combination hlam_eq + 4 * (2 * θ.s * N + 2 * xP + ((θ.r : ℚ) - θ.s) * N) * heqP
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hxP_sub_nn : (0 : ℚ) ≤ xP - ((θ.r : ℚ) - θ.s) * N := by
    rw [hsq_sub]; positivity
  rcases hcases with ⟨rfl, hr_sq, hrs_sq⟩ | ⟨rfl, hr_sq, hrs_sq⟩
  · obtain ⟨U, hU, hrU⟩ := exists_even_nat_sq_of_two_mul_eq_sq θ.r_pos hr_sq
    obtain ⟨V, hV, hrsV⟩ := exists_nat_sq_of_isSquare_int θ.r_sub_s_pos hrs_sq
    have hrUQ : (θ.r : ℚ) = 2 * (U : ℚ) ^ 2 := by exact_mod_cast hrU
    have hrsVQ : (θ.r : ℚ) - θ.s = (V : ℚ) ^ 2 := by exact_mod_cast hrsV
    have hxP_val : xP - (V : ℚ) ^ 2 = 2 * (U : ℚ) * V := by
      have hsq' : (xP - (V : ℚ) ^ 2) ^ 2 = (2 * (U : ℚ) * V) ^ 2 := by
        rw [hrsVQ, hrUQ] at hquad; push_cast at hquad; linear_combination hquad
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
      · exact hpos
      · exfalso
        have hle : xP - (V : ℚ) ^ 2 ≤ 0 := by
          have : (0 : ℚ) < 2 * (U : ℚ) * V := by positivity
          linarith
        have hge : (0 : ℚ) ≤ xP - (V : ℚ) ^ 2 := by
          simpa [hrsVQ] using hxP_sub_nn
        have : (0 : ℚ) < 2 * (U : ℚ) * V := by positivity
        linarith
    have h2UV_sq : IsSquare (2 * U * V) := by
      refine isSquare_nat_of_rat ⟨(T.a - T.b) / 2, ?_⟩
      push_cast; linarith [hsq_sub, hrsVQ, hxP_val]
    have h2UV2U_sq : IsSquare (2 * U * (V + 2 * U)) := by
      refine isSquare_nat_of_rat ⟨(T.a + T.b) / 2, ?_⟩
      have hrs_add : (θ.r : ℚ) + θ.s = 4 * (U : ℚ) ^ 2 - (V : ℚ) ^ 2 := by linarith [hrUQ, hrsVQ]
      push_cast; linarith [hsq_add, hrs_add, hxP_val]
    have hodd_V : Odd V := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨k, rfl⟩
      have h2r : (2 : ℤ) ∣ θ.r := ⟨(U : ℤ) ^ 2, by linarith⟩
      have h2rs : (2 : ℤ) ∣ θ.r - θ.s := ⟨2 * (k : ℤ) ^ 2, by push_cast at hrsV; linarith⟩
      have h2s : (2 : ℤ) ∣ θ.s := by
        have : θ.s = θ.r - (θ.r - θ.s) := by ring
        rw [this]; exact dvd_sub h2r h2rs
      exact Nat.prime_two.not_dvd_one (θ.coprime.gcd_eq_one ▸
        Nat.dvd_gcd (Int.natCast_dvd.mp h2r) (Int.natCast_dvd.mp h2s))
    have hcop_UV : Nat.Coprime U V := by
      apply Nat.coprime_of_dvd
      intro p hp hpU hpV
      have hpU2 : (p : ℤ) ∣ (U : ℤ) ^ 2 :=
        dvd_trans (dvd_mul_right (p : ℤ) (p : ℤ))
          (by rw [← sq]; exact Int.ofNat_dvd.mpr (pow_dvd_pow_of_dvd hpU 2))
      have hpV2 : (p : ℤ) ∣ (V : ℤ) ^ 2 :=
        dvd_trans (dvd_mul_right (p : ℤ) (p : ℤ))
          (by rw [← sq]; exact Int.ofNat_dvd.mpr (pow_dvd_pow_of_dvd hpV 2))
      have hpr : (p : ℤ) ∣ θ.r := by rw [hrU]; exact dvd_mul_of_dvd_right hpU2 2
      have hprs : (p : ℤ) ∣ θ.r - θ.s := by rw [hrsV]; exact hpV2
      exact hp.not_dvd_one ((coprime_r_r_sub_s θ).gcd_eq_one ▸
        Nat.dvd_gcd (Int.natCast_dvd.mp hpr) (Int.natCast_dvd.mp hprs))
    have hcop_2UV : Nat.Coprime (2 * U) V :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h2V ↦ Nat.not_even_iff_odd.mpr hodd_V (even_iff_two_dvd.mpr h2V))).mul_left hcop_UV
    have hcop_2UV2 : Nat.Coprime (2 * U) (V + 2 * U) := by
      simpa [Nat.coprime_add_self_right] using hcop_2UV
    obtain ⟨⟨a, ha_sq⟩, ⟨b, hb_sq⟩⟩ := isSquare_of_coprime_mul hcop_2UV h2UV_sq
    obtain ⟨_, ⟨c, hc_sq⟩⟩ := isSquare_of_coprime_mul hcop_2UV2 h2UV2U_sq
    rw [← sq] at ha_sq hb_sq hc_sq
    have ha_pos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha_sq; omega)
    have hb_pos : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb_sq; omega)
    have heven_a : Even a := by
      have : 2 ∣ a ^ 2 := ⟨U, ha_sq.symm⟩
      exact even_iff_two_dvd.mpr (Nat.Prime.dvd_of_dvd_pow Nat.prime_two this)
    have hodd_b : Odd b := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨k, hbk⟩
      rcases hodd_V with ⟨m, hm⟩
      have h4 : V = 4 * k ^ 2 := by rw [hb_sq, hbk]; ring
      omega
    have hcop_ab : Nat.Coprime a b := by
      apply Nat.coprime_of_dvd
      intro p hp hpa hpb
      exact hp.not_dvd_one (hcop_2UV.gcd_eq_one ▸
        Nat.dvd_gcd (ha_sq ▸ dvd_pow hpa (by decide)) (hb_sq ▸ dvd_pow hpb (by decide)))
    have hpyth : b ^ 2 + a ^ 2 = c ^ 2 := by omega
    obtain ⟨u, v, hu, hv, hvu, hcop_uv, hpar, hb_eq, ha_eq⟩ :=
      pythagorean_odd_even_sq ha_pos hb_pos heven_a hodd_b hcop_ab hpyth
    have hU_eq : U = 2 * u ^ 2 * v ^ 2 := by
      have ha2 : a ^ 2 = 2 * (2 * u ^ 2 * v ^ 2) := by rw [ha_eq]; ring
      omega
    have hV_eq : V = (u ^ 2 - v ^ 2) ^ 2 := by rw [hb_sq, hb_eq]
    have hr_final : θ.r = 8 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4 := by
      rw [hrU, hU_eq]; push_cast; ring
    have hrs_final : θ.r - θ.s = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4 := by
      rw [hrsV, hV_eq]; zify [Nat.pow_le_pow_left (le_of_lt hvu) 2]; ring
    refine Or.inl ⟨rfl, u, v, hu, hv, hcop_uv, hpar, hvu, ?_, hr_final, hrs_final⟩
    have hrs_pos := θ.r_add_s_pos
    exact real_lt_one_add_sqrt_two_mul hv hvu (by linarith)
  · obtain ⟨U, hU, hrU⟩ := exists_nat_sq_of_isSquare_int θ.r_pos hr_sq
    obtain ⟨V, hV, hrsV⟩ := exists_even_nat_sq_of_two_mul_eq_sq θ.r_sub_s_pos hrs_sq
    have hrUQ : (θ.r : ℚ) = (U : ℚ) ^ 2 := by exact_mod_cast hrU
    have hrsVQ : (θ.r : ℚ) - θ.s = 2 * (V : ℚ) ^ 2 := by exact_mod_cast hrsV
    have hxP_val : xP - 4 * (V : ℚ) ^ 2 = 4 * (U : ℚ) * V := by
      have hsq' : (xP - 4 * (V : ℚ) ^ 2) ^ 2 = (4 * (U : ℚ) * V) ^ 2 := by
        rw [hrsVQ, hrUQ] at hquad; push_cast at hquad; linear_combination hquad
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
      · exact hpos
      · exfalso
        have hge : (0 : ℚ) ≤ xP - 4 * (V : ℚ) ^ 2 := by
          have : ((θ.r : ℚ) - θ.s) * (2 : ℕ) = 4 * (V : ℚ) ^ 2 := by rw [hrsVQ]; push_cast; ring
          linarith [hxP_sub_nn]
        have : (0 : ℚ) < 4 * (U : ℚ) * V := by positivity
        linarith
    have hUV_sq : IsSquare (U * V) := by
      refine isSquare_nat_of_rat ⟨(T.a - T.b) / 4, ?_⟩
      have : ((θ.r : ℚ) - θ.s) * (2 : ℕ) = 4 * (V : ℚ) ^ 2 := by rw [hrsVQ]; push_cast; ring
      push_cast; linarith [hsq_sub, hxP_val]
    have hUUV_sq : IsSquare (U * (U + V)) := by
      refine isSquare_nat_of_rat ⟨(T.a + T.b) / 4, ?_⟩
      have hrs_add : ((θ.r : ℚ) + θ.s) * (2 : ℕ) = 4 * (U : ℚ) ^ 2 - 4 * (V : ℚ) ^ 2 := by
        push_cast; linarith [hrUQ, hrsVQ]
      push_cast; linarith [hsq_add, hrs_add, hxP_val]
    have hodd_U : Odd U := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨k, rfl⟩
      have h2r : (2 : ℤ) ∣ θ.r := ⟨2 * (k : ℤ) ^ 2, by push_cast at hrU; linarith⟩
      have h2rs : (2 : ℤ) ∣ θ.r - θ.s := ⟨(V : ℤ) ^ 2, by linarith⟩
      have h2s : (2 : ℤ) ∣ θ.s := by
        have : θ.s = θ.r - (θ.r - θ.s) := by ring
        rw [this]; exact dvd_sub h2r h2rs
      exact Nat.prime_two.not_dvd_one (θ.coprime.gcd_eq_one ▸
        Nat.dvd_gcd (Int.natCast_dvd.mp h2r) (Int.natCast_dvd.mp h2s))
    have hcop_UV : Nat.Coprime U V := by
      apply Nat.coprime_of_dvd
      intro p hp hpU hpV
      have hpU2 : (p : ℤ) ∣ (U : ℤ) ^ 2 :=
        dvd_trans (dvd_mul_right (p : ℤ) (p : ℤ))
          (by rw [← sq]; exact Int.ofNat_dvd.mpr (pow_dvd_pow_of_dvd hpU 2))
      have hpV2 : (p : ℤ) ∣ (V : ℤ) ^ 2 :=
        dvd_trans (dvd_mul_right (p : ℤ) (p : ℤ))
          (by rw [← sq]; exact Int.ofNat_dvd.mpr (pow_dvd_pow_of_dvd hpV 2))
      have hpr : (p : ℤ) ∣ θ.r := by rw [hrU]; exact hpU2
      have hprs : (p : ℤ) ∣ θ.r - θ.s := by rw [hrsV]; exact dvd_mul_of_dvd_right hpV2 2
      exact hp.not_dvd_one ((coprime_r_r_sub_s θ).gcd_eq_one ▸
        Nat.dvd_gcd (Int.natCast_dvd.mp hpr) (Int.natCast_dvd.mp hprs))
    have hcop_UUV : Nat.Coprime U (U + V) := by
      simpa [Nat.coprime_self_add_right] using hcop_UV
    obtain ⟨⟨b, hb_sq⟩, ⟨a, ha_sq⟩⟩ := isSquare_of_coprime_mul hcop_UV hUV_sq
    obtain ⟨_, ⟨c, hc_sq⟩⟩ := isSquare_of_coprime_mul hcop_UUV hUUV_sq
    rw [← sq] at hb_sq ha_sq hc_sq
    have ha_pos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha_sq; omega)
    have hb_pos : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb_sq; omega)
    have hodd_b : Odd b := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨k, hbk⟩
      rcases hodd_U with ⟨m, hm⟩
      have h4 : U = 4 * k ^ 2 := by rw [hb_sq, hbk]; ring
      omega
    have heven_a : Even a := by
      rw [← Nat.not_odd_iff_even]
      rintro ⟨k, hak⟩
      rcases hodd_b with ⟨m, hbm⟩
      have hmod4 : (b ^ 2 + a ^ 2) % 4 = 2 := by
        have h4 : b ^ 2 + a ^ 2 = 4 * (m ^ 2 + m + k ^ 2 + k) + 2 := by rw [hbm, hak]; ring
        omega
      have hc4 : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
        rcases Nat.even_or_odd c with ⟨t, hct⟩ | ⟨t, hct⟩
        · left
          have h4 : c ^ 2 = 4 * t ^ 2 := by rw [hct]; ring
          omega
        · right
          have h4 : c ^ 2 = 4 * (t ^ 2 + t) + 1 := by rw [hct]; ring
          omega
      omega
    have hcop_ab : Nat.Coprime a b := by
      apply Nat.coprime_of_dvd
      intro p hp hpa hpb
      exact hp.not_dvd_one (hcop_UV.gcd_eq_one ▸
        Nat.dvd_gcd (hb_sq ▸ dvd_pow hpb (by decide)) (ha_sq ▸ dvd_pow hpa (by decide)))
    have hpyth : b ^ 2 + a ^ 2 = c ^ 2 := by omega
    obtain ⟨u, v, hu, hv, hvu, hcop_uv, hpar, hb_eq, ha_eq⟩ :=
      pythagorean_odd_even_sq ha_pos hb_pos heven_a hodd_b hcop_ab hpyth
    have hU_eq : U = (u ^ 2 - v ^ 2) ^ 2 := by rw [hb_sq, hb_eq]
    have hV_eq : V = 4 * u ^ 2 * v ^ 2 := by rw [ha_sq, ha_eq]; ring
    have hr_final : θ.r = ((u : ℤ) ^ 2 - (v : ℤ) ^ 2) ^ 4 := by
      rw [hrU, hU_eq]; zify [Nat.pow_le_pow_left (le_of_lt hvu) 2]; ring
    have hrs_final : θ.r - θ.s = 32 * (u : ℤ) ^ 4 * (v : ℤ) ^ 4 := by
      rw [hrsV, hV_eq]; push_cast; ring
    refine Or.inr ⟨rfl, u, v, hu, hv, hcop_uv, hpar, ?_, hr_final, hrs_final⟩
    have hrs_pos := θ.r_add_s_pos
    exact real_one_add_sqrt_two_mul_lt hv hvu (by linarith)

private lemma gcd_fujiwara2_numer_denom_dvd_six {u v : ℕ} (hv : 0 < v) (h2vu : 2 * v < u)
    (hcop : Nat.Coprime u v) :
    Nat.gcd (2 * u ^ 3 * (u - 2 * v)) ((u - v) ^ 3 * (u + v)) ∣ 6 := by
  set d := Nat.gcd (2 * u ^ 3 * (u - 2 * v)) ((u - v) ^ 3 * (u + v))
  have hdA : d ∣ 2 * u ^ 3 * (u - 2 * v) := Nat.gcd_dvd_left _ _
  have hdB : d ∣ (u - v) ^ 3 * (u + v) := Nat.gcd_dvd_right _ _
  have hnot4 : ¬ 4 ∣ d := by
    intro h4d
    have h2B : 2 ∣ (u - v) ^ 3 * (u + v) := (dvd_trans (by decide : 2 ∣ 4) h4d).trans hdB
    have hpar : u % 2 = v % 2 := by
      rcases Nat.prime_two.dvd_mul.mp h2B with h1 | h2
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h1; omega
      · omega
    have hu_odd : Odd u := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨k, rfl⟩
      exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸
        Nat.dvd_gcd ⟨k, by omega⟩ ⟨v / 2, by omega⟩)
    have h4A : 4 ∣ 2 * u ^ 3 * (u - 2 * v) := h4d.trans hdA
    rcases h4A with ⟨m, hm⟩
    have h2_prod : 2 ∣ u ^ 3 * (u - 2 * v) := ⟨m, by linarith⟩
    rcases Nat.prime_two.dvd_mul.mp h2_prod with h1 | h2
    · exact (Nat.not_even_iff_odd.mpr hu_odd)
        (even_iff_two_dvd.mpr (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h1))
    · rcases hu_odd with ⟨k, rfl⟩; omega
  have hnot9 : ¬ 9 ∣ d := by
    intro h9d
    have h3d : 3 ∣ d := dvd_trans (by decide : 3 ∣ 9) h9d
    have h3B : 3 ∣ (u - v) ^ 3 * (u + v) := h3d.trans hdB
    have h3A : 3 ∣ 2 * u ^ 3 * (u - 2 * v) := h3d.trans hdA
    have h3_not_u : ¬ 3 ∣ u := by
      intro h3u
      rcases Nat.prime_three.dvd_mul.mp h3B with h1 | h2
      · have h3uv := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h1
        exact Nat.prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3u ⟨v / 3, by omega⟩)
      · exact Nat.prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3u ⟨v / 3, by omega⟩)
    have h3_not_uv : ¬ 3 ∣ u - v := by
      intro h3uv
      rcases Nat.prime_three.dvd_mul.mp h3A with h1 | h2
      · rcases Nat.prime_three.dvd_mul.mp h1 with h23 | h3u3
        · omega
        · exact h3_not_u (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3u3)
      · exact h3_not_u ⟨u / 3, by omega⟩
    have hcop_9_left : Nat.Coprime 9 (2 * u ^ 3) := by
      have h3_2u3 : Nat.Coprime 3 (2 * u ^ 3) :=
        Nat.Coprime.mul_right (by decide)
          ((Nat.prime_three.coprime_iff_not_dvd.mpr h3_not_u).pow_right 3)
      simpa using h3_2u3.pow_left 2
    have h9_u2v : 9 ∣ u - 2 * v := hcop_9_left.dvd_of_dvd_mul_left (h9d.trans hdA)
    have hcop_9_uv3 : Nat.Coprime 9 ((u - v) ^ 3) := by
      have h3_uv3 : Nat.Coprime 3 ((u - v) ^ 3) :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3_not_uv).pow_right 3
      simpa using h3_uv3.pow_left 2
    have h9_upv : 9 ∣ u + v := hcop_9_uv3.dvd_of_dvd_mul_left (h9d.trans hdB)
    have h3_v : 3 ∣ v := by omega
    have h3_u : 3 ∣ u := by omega
    exact h3_not_u h3_u
  have hprime6 : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ 6 := by
    intro p hp hpd
    have hpB : p ∣ (u - v) ^ 3 * (u + v) := hpd.trans hdB
    have hpA : p ∣ 2 * u ^ 3 * (u - 2 * v) := hpd.trans hdA
    rcases hp.dvd_mul.mp hpB with h1 | h2
    · have hpuv := hp.dvd_of_dvd_pow h1
      rcases hp.dvd_mul.mp hpA with h2u3 | hpu2v
      · rcases hp.dvd_mul.mp h2u3 with hp2 | hpu3
        · exact dvd_trans hp2 (by decide)
        · exfalso
          have hpu := hp.dvd_of_dvd_pow hpu3
          have hpv : p ∣ v := by
            have : v = u - (u - v) := by omega
            rw [this]; exact Nat.dvd_sub hpu hpuv
          exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)
      · exfalso
        have hpv : p ∣ v := by
          have : v = (u - v) - (u - 2 * v) := by omega
          rw [this]; exact Nat.dvd_sub hpuv hpu2v
        have hpu : p ∣ u := by
          have : u = (u - v) + v := by omega
          rw [this]; exact dvd_add hpuv hpv
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)
    · rcases hp.dvd_mul.mp hpA with h2u3 | hpu2v
      · rcases hp.dvd_mul.mp h2u3 with hp2 | hpu3
        · exact dvd_trans hp2 (by decide)
        · exfalso
          have hpu := hp.dvd_of_dvd_pow hpu3
          have hpv : p ∣ v := by
            have : v = (u + v) - u := by omega
            rw [this]; exact Nat.dvd_sub h2 hpu
          exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)
      · have hp3v : p ∣ 3 * v := by
          have : 3 * v = (u + v) - (u - 2 * v) := by omega
          rw [this]; exact Nat.dvd_sub h2 hpu2v
        rcases hp.dvd_mul.mp hp3v with hp3 | hpv
        · exact dvd_trans hp3 (by decide)
        · exfalso
          have hpu : p ∣ u := by
            have : u = (u + v) - v := by omega
            rw [this]; exact Nat.dvd_sub h2 hpv
          exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)
  have hsf_d : Squarefree d := by
    intro p hp2
    by_cases hunit : IsUnit p
    · exact hunit
    · exfalso
      obtain ⟨q, hq, c, rfl⟩ := Nat.exists_prime_and_dvd (Nat.isUnit_iff.not.mp hunit)
      have hq2d : q * q ∣ d := dvd_trans ⟨c * c, by ring⟩ hp2
      have hqd : q ∣ d := dvd_trans (dvd_mul_right q q) hq2d
      have hq6 := hprime6 q hq hqd
      have hq_le : q ≤ 6 := Nat.le_of_dvd (by decide) hq6
      interval_cases q
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact hnot4 hq2d
      · exact hnot9 hq2d
      · exact absurd hq (by decide)
      · omega
      · exact absurd hq (by decide)
  exact dvd_of_squarefree_of_prime_dvd hsf_d hprime6

/-- Left-to-right (`⇒`) direction of Fujiwara's order-6 classification: for squarefree `N`,
if the torsion subgroup of `thetaCurve θ N` is isomorphic to `ZMod 2 × ZMod 6`, then `(θ, N)`
satisfies one of Cases (2)(i)–(iv). -/
theorem torsion_addEquiv_zmod_two_six_imp {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N)
    (he : Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 6)) :
    IsFujiwaraCase2i θ N ∨ IsFujiwaraCase2ii θ N ∨
      IsFujiwaraCase2iii θ N ∨ IsFujiwaraCase2iv θ N := by
  have hN : 0 < N := Nat.pos_of_ne_zero hsf.ne_zero
  obtain ⟨P₀, hord⟩ := exists_pt_of_torsion_addEquiv he
  have h2P : (2 : ℕ) • ((2 : ℕ) • P₀) ≠ 0 := by
    rw [← mul_nsmul]; intro h; have := (hord 4).mp h; omega
  have h3P : (3 : ℕ) • ((2 : ℕ) • P₀) = 0 := by
    rw [← mul_nsmul]; exact (hord 6).mpr (dvd_refl 6)
  generalize hP_def : (2 : ℕ) • P₀ = P at h2P h3P
  have h2P_neg : (2 : ℕ) • P = -P :=
    eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact h3P)
  have hpsiP0 : (psi θ N (phi θ N ⟨P, h2P⟩) hN).1 = P := by
    simpa using congrArg Subtype.val ((nonTwoTorsionEquivThetaTriple θ N hN).left_inv ⟨P, h2P⟩)
  generalize hT_def : phi θ N ⟨P, h2P⟩ = T at hpsiP0
  obtain ⟨h₀, hsome₀, _, _⟩ := psi_alt_simplified T hN
  obtain ⟨⟨h₂, h2P_some⟩, _⟩ := two_nsmul_psi_coords T hN
  rw [hpsiP0] at hsome₀ h2P_some
  have hx_eq : T.c ^ 2 / 4 = T.a * (T.a + T.c) / 2 - θ.s * N := by
    have h := h2P_some.symm.trans h2P_neg
    rw [hsome₀, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq] at h
    exact h.1
  have hfix : T.b ^ 2 - T.a ^ 2 = 2 * T.a * T.c := by
    linarith [hx_eq, isThetaTriple_sq_sum T.prop]
  obtain ⟨ha0, hb0, _⟩ := isThetaTriple_ne_zero hN T.prop
  have hr0 : (θ.r : ℚ) ≠ 0 := θ.r_rat_ne_zero
  have hquartic : 3 * T.a ^ 4 - 8 * ((θ.s : ℚ) / θ.r) * T.a ^ 3 * T.b +
      6 * T.a ^ 2 * T.b ^ 2 - T.b ^ 4 = 0 := by
    have hc2 := ((isThetaTriple_iff θ N T.a T.b T.c).mp T.prop).1
    have hsq : (T.b ^ 2 - T.a ^ 2) ^ 2 = (2 * T.a * T.c) ^ 2 := by rw [hfix]
    rw [show (2 * T.a * T.c) ^ 2 = 4 * T.a ^ 2 * T.c ^ 2 by ring, ← hc2] at hsq
    linear_combination -hsq
  set f : ℚ := T.b / T.a
  have hf_pos : 0 < f := by
    have h2 := ((isThetaTriple_iff θ N T.a T.b T.c).mp T.prop).2
    have hN_pos : (0 : ℚ) < N := Nat.cast_pos.mpr hN
    have hr_pos : (0 : ℚ) < θ.r := θ.r_rat_pos
    have hf_eq : f = 2 * (θ.r : ℚ) * N / T.a ^ 2 := by
      dsimp [f]; rw [← h2]; field_simp
    rw [hf_eq]; positivity
  have hfnum_pos : 0 < f.num := Rat.num_pos.mpr hf_pos
  have hq_pos : 0 < f.den := f.den_pos
  have hp_pos : 0 < f.num.toNat := Int.lt_toNat.mpr hfnum_pos
  have hcop_pq0 : Nat.Coprime f.num.toNat f.den := by
    have hred := f.reduced
    have hnatAbs : f.num.natAbs = f.num.toNat := by
      apply Int.ofNat_inj.mp
      rw [Int.natAbs_of_nonneg (le_of_lt hfnum_pos), Int.toNat_of_nonneg (le_of_lt hfnum_pos)]
    rwa [hnatAbs] at hred
  have hTb0 : T.b = (f.num.toNat : ℚ) / f.den * T.a := by
    have hnum_den : (f.num.toNat : ℚ) / f.den = f := by
      have hpZ : (f.num.toNat : ℤ) = f.num := Int.toNat_of_nonneg (le_of_lt hfnum_pos)
      rw [← Int.cast_natCast, hpZ]; exact Rat.num_div_den f
    rw [hnum_den]; dsimp [f]; field_simp
  generalize hp_def : f.num.toNat = p at hp_pos hcop_pq0 hTb0
  generalize hq_def : f.den = q at hq_pos hcop_pq0 hTb0
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hsr_pq : (θ.s : ℚ) / θ.r =
      (3 * (q : ℚ) ^ 4 + 6 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 - (p : ℚ) ^ 4) /
        (8 * (p : ℚ) * (q : ℚ) ^ 3) := by
    rw [hTb0] at hquartic
    have ha4 : T.a ^ 4 ≠ 0 := pow_ne_zero 4 ha0
    have hq4 : (q : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 hqQ
    have hpoly : 3 * (q : ℚ) ^ 4 - 8 * ((θ.s : ℚ) / θ.r) * (q : ℚ) ^ 3 * p +
        6 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 - (p : ℚ) ^ 4 = 0 := by
      apply mul_right_cancel₀ ha4
      rw [zero_mul]
      have hmul : (3 * (q : ℚ) ^ 4 - 8 * ((θ.s : ℚ) / θ.r) * (q : ℚ) ^ 3 * p +
          6 * (q : ℚ) ^ 2 * (p : ℚ) ^ 2 - (p : ℚ) ^ 4) * T.a ^ 4 =
          (q : ℚ) ^ 4 * (3 * T.a ^ 4 - 8 * ((θ.s : ℚ) / θ.r) * T.a ^ 3 * ((p : ℚ) / q * T.a) +
            6 * T.a ^ 2 * ((p : ℚ) / q * T.a) ^ 2 - ((p : ℚ) / q * T.a) ^ 4) := by
        field_simp
      rw [hmul, hquartic, mul_zero]
    rw [eq_div_iff (by positivity)]; linear_combination -hpoly
  have hadd_pq : ((θ.r : ℚ) + θ.s) / θ.r =
      ((q : ℚ) + p) ^ 3 * (3 * (q : ℚ) - p) / (8 * (p : ℚ) * (q : ℚ) ^ 3) := by
    rw [show ((θ.r : ℚ) + θ.s) / θ.r = 1 + (θ.s : ℚ) / θ.r by field_simp, hsr_pq]
    field_simp; ring
  have hsub_pq : ((θ.r : ℚ) - θ.s) / θ.r =
      ((p : ℚ) - q) ^ 3 * ((p : ℚ) + 3 * q) / (8 * (p : ℚ) * (q : ℚ) ^ 3) := by
    rw [show ((θ.r : ℚ) - θ.s) / θ.r = 1 - (θ.s : ℚ) / θ.r by field_simp, hsr_pq]
    field_simp; ring
  have hqp : q < p := by
    have hpos : 0 < ((θ.r : ℚ) - θ.s) / θ.r := div_pos θ.r_sub_s_rat_pos θ.r_rat_pos
    rw [hsub_pq, div_pos_iff_of_pos_right (by positivity)] at hpos
    have hnum_pos : 0 < ((p : ℚ) - q) ^ 3 :=
      (mul_pos_iff_of_pos_right (by positivity)).mp hpos
    have : (q : ℚ) < p := by nlinarith [sq_nonneg ((p : ℚ) - q)]
    exact Nat.cast_lt.mp this
  have hp3q : p < 3 * q := by
    have hpos : 0 < ((θ.r : ℚ) + θ.s) / θ.r := div_pos θ.r_add_s_rat_pos θ.r_rat_pos
    rw [hadd_pq, div_pos_iff_of_pos_right (by positivity)] at hpos
    have hnum_pos : 0 < 3 * (q : ℚ) - p :=
      (mul_pos_iff_of_pos_left (by positivity)).mp hpos
    have hltQ : (p : ℚ) < ((3 * q : ℕ) : ℚ) := by push_cast; linarith
    exact Nat.cast_lt.mp hltQ
  have hg_pos : 0 < Nat.gcd (p + q) (p - q) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgu : Nat.gcd (p + q) (p - q) * ((p + q) / Nat.gcd (p + q) (p - q)) = p + q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgv : Nat.gcd (p + q) (p - q) * ((p - q) / Nat.gcd (p + q) (p - q)) = p - q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop_uv : Nat.Coprime ((p + q) / Nat.gcd (p + q) (p - q))
      ((p - q) / Nat.gcd (p + q) (p - q)) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  generalize hg_def : Nat.gcd (p + q) (p - q) = g at hg_pos hgu hgv hcop_uv
  generalize hu_def : (p + q) / g = u at hgu hcop_uv
  generalize hv_def : (p - q) / g = v at hgv hcop_uv
  have hv_pos : 0 < v := by
    have hpq_pos : 0 < p - q := by omega
    nlinarith
  have h2vu : 2 * v < u := by
    have hmul_lt : g * (2 * v) < g * u := by
      have : g * (2 * v) = 2 * (g * v) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hp_uv : (p : ℚ) = (g : ℚ) * ((u : ℚ) + v) / 2 := by
    have hnat : g * (u + v) = 2 * p := by
      have hdist : g * (u + v) = g * u + g * v := by ring
      omega
    have hQ : (g : ℚ) * ((u : ℚ) + v) = 2 * (p : ℚ) := by exact_mod_cast hnat
    linarith
  have hq_uv : (q : ℚ) = (g : ℚ) * ((u : ℚ) - v) / 2 := by
    have hnat : g * (u - v) = 2 * q := by
      have hdist : g * (u - v) = g * u - g * v := Nat.mul_sub g u v
      omega
    have hQ : (g : ℚ) * ((u : ℚ) - v) = 2 * (q : ℚ) := by
      zify [show v ≤ u by omega] at hnat; exact_mod_cast hnat
    linarith
  have hu_sub : (u : ℚ) - v ≠ 0 := by
    have hv_lt_u : (v : ℚ) < u := Nat.cast_lt.mpr (by omega)
    linarith
  have hu_add : (u : ℚ) + v ≠ 0 := by positivity
  have hadd_uv : ((θ.r : ℚ) + θ.s) / θ.r =
      (2 * (u : ℚ) ^ 3 * ((u : ℚ) - 2 * v)) / (((u : ℚ) - v) ^ 3 * ((u : ℚ) + v)) := by
    have hnum_uv : ((g : ℚ) * ((u : ℚ) - v) / 2 + (g : ℚ) * ((u : ℚ) + v) / 2) ^ 3 *
        (3 * ((g : ℚ) * ((u : ℚ) - v) / 2) - (g : ℚ) * ((u : ℚ) + v) / 2) =
        (g : ℚ) ^ 4 * (u : ℚ) ^ 3 * ((u : ℚ) - 2 * v) := by ring
    have hden_uv : 8 * ((g : ℚ) * ((u : ℚ) + v) / 2) * ((g : ℚ) * ((u : ℚ) - v) / 2) ^ 3 =
        (g : ℚ) ^ 4 * ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v) / 2 := by ring
    have hden1 : (g : ℚ) ^ 4 * ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v) / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hgQ) (pow_ne_zero 3 hu_sub)) hu_add)
        (by norm_num)
    have hden2 : ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hu_sub) hu_add
    rw [hadd_pq, hp_uv, hq_uv, hnum_uv, hden_uv, div_eq_div_iff hden1 hden2]
    ring
  have h2rN_uv_sq : IsSquare (2 * (θ.r : ℚ) * ((u : ℚ) ^ 2 - v ^ 2) * N) := by
    refine ⟨T.a * ((u : ℚ) + v), ?_⟩
    have h2 := ((isThetaTriple_iff θ N T.a T.b T.c).mp T.prop).2
    rw [hTb0, hp_uv, hq_uv, div_div_div_cancel_right₀ (by norm_num : (2 : ℚ) ≠ 0)] at h2
    have h2_mul : T.a * (((g : ℚ) * ((u : ℚ) + v)) * T.a) =
        2 * (θ.r : ℚ) * N * ((g : ℚ) * ((u : ℚ) - v)) := by
      field_simp [hgQ, hu_sub] at h2
      linear_combination (g : ℚ) * h2
    have h2' : T.a ^ 2 * ((u : ℚ) + v) = 2 * (θ.r : ℚ) * N * ((u : ℚ) - v) := by
      apply mul_left_cancel₀ hgQ
      linear_combination h2_mul
    calc 2 * (θ.r : ℚ) * ((u : ℚ) ^ 2 - v ^ 2) * N
        = (2 * (θ.r : ℚ) * N * ((u : ℚ) - v)) * ((u : ℚ) + v) := by ring
      _ = (T.a ^ 2 * ((u : ℚ) + v)) * ((u : ℚ) + v) := by rw [← h2']
      _ = (T.a * ((u : ℚ) + v)) * (T.a * ((u : ℚ) + v)) := by ring
  set A : ℕ := 2 * u ^ 3 * (u - 2 * v)
  set B : ℕ := (u - v) ^ 3 * (u + v)
  have hrelZ : (θ.r + θ.s) * (B : ℤ) = θ.r * (A : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast [A, B]
    zify [le_of_lt h2vu, show v ≤ u by omega]
    rw [div_eq_div_iff hr0 (mul_ne_zero (pow_ne_zero 3 hu_sub) hu_add)] at hadd_uv
    linear_combination hadd_uv
  set d := Nat.gcd A B
  have hd_dvd6 : d ∣ 6 := gcd_fujiwara2_numer_denom_dvd_six hv_pos h2vu hcop_uv
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by decide) hd_dvd6)
  have hAd : d * (A / d) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have hBd : d * (B / d) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have hrel_red : (θ.r + θ.s).natAbs * (B / d) = θ.r.natAbs * (A / d) := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [abs_of_nonneg (le_of_lt θ.r_add_s_pos), abs_of_nonneg (le_of_lt θ.r_pos)]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne' : (d : ℤ) ≠ 0)
    have hAdZ : (d : ℤ) * ((A / d : ℕ) : ℤ) = (A : ℤ) := by exact_mod_cast hAd
    have hBdZ : (d : ℤ) * ((B / d : ℕ) : ℤ) = (B : ℤ) := by exact_mod_cast hBd
    calc (d : ℤ) * ((θ.r + θ.s) * ((B / d : ℕ) : ℤ))
        = (θ.r + θ.s) * ((d : ℤ) * ((B / d : ℕ) : ℤ)) := by ring
      _ = (θ.r + θ.s) * (B : ℤ) := by rw [hBdZ]
      _ = θ.r * (A : ℤ) := hrelZ
      _ = θ.r * ((d : ℤ) * ((A / d : ℕ) : ℤ)) := by rw [hAdZ]
      _ = (d : ℤ) * (θ.r * ((A / d : ℕ) : ℤ)) := by ring
  have hcop_red : Nat.Coprime (A / d) (B / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hr_eq_Bd : θ.r.natAbs = B / d := by
    apply Nat.dvd_antisymm
    · exact (coprime_r_r_add_s θ).dvd_of_dvd_mul_left ⟨A / d, by linarith [hrel_red]⟩
    · exact hcop_red.symm.dvd_of_dvd_mul_left ⟨(θ.r + θ.s).natAbs, by linarith [hrel_red]⟩
  have hrdZ : θ.r * (d : ℤ) = (B : ℤ) := by
    have : θ.r.natAbs * d = B := by rw [hr_eq_Bd, mul_comm, hBd]
    zify at this
    rwa [abs_of_nonneg (le_of_lt θ.r_pos)] at this
  have hrsdZ : (θ.r + θ.s) * (d : ℤ) = (A : ℤ) := by
    have hB_pos : (0 : ℤ) < B := by
      dsimp [B]
      have huv_pos : (0 : ℤ) < ((u - v : ℕ) : ℤ) := Nat.cast_pos.mpr (by omega)
      positivity
    apply mul_right_cancel₀ (ne_of_gt hB_pos)
    calc (θ.r + θ.s) * (d : ℤ) * (B : ℤ)
        = ((θ.r + θ.s) * (B : ℤ)) * (d : ℤ) := by ring
      _ = (θ.r * (A : ℤ)) * (d : ℤ) := by rw [hrelZ]
      _ = (θ.r * (d : ℤ)) * (A : ℤ) := by ring
      _ = (A : ℤ) * (B : ℤ) := by rw [hrdZ]; ring
  have h2dN_sq : IsSquare (2 * d * N) := by
    refine isSquare_nat_of_rat ?_
    rcases h2rN_uv_sq with ⟨w, hw⟩
    have hden_pos : (0 : ℚ) < ((u : ℚ) - v) ^ 2 * ((u : ℚ) + v) := by
      have : (v : ℚ) < u := Nat.cast_lt.mpr (by omega); positivity
    refine ⟨w * (d : ℚ) / (((u : ℚ) - v) ^ 2 * ((u : ℚ) + v)), ?_⟩
    have hrdQ : (θ.r : ℚ) * (d : ℚ) = (B : ℚ) := by exact_mod_cast hrdZ
    have hB_eq : (B : ℚ) = ((u : ℚ) - v) ^ 3 * ((u : ℚ) + v) := by
      dsimp [B]; zify [show v ≤ u by omega]
    push_cast
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (ne_of_gt hden_pos) (ne_of_gt hden_pos))]
    calc (2 * (d : ℚ) * N) * ((((u : ℚ) - v) ^ 2 * ((u : ℚ) + v)) *
            (((u : ℚ) - v) ^ 2 * ((u : ℚ) + v)))
        = (2 * (((u : ℚ) - v) ^ 3 * ((u : ℚ) + v))) *
            ((d : ℚ) * ((u : ℚ) ^ 2 - v ^ 2) * N) := by ring
      _ = (2 * ((θ.r : ℚ) * (d : ℚ))) * ((d : ℚ) * ((u : ℚ) ^ 2 - v ^ 2) * N) := by
          rw [← hB_eq, hrdQ]
      _ = (2 * (θ.r : ℚ) * ((u : ℚ) ^ 2 - v ^ 2) * N) * (d : ℚ) ^ 2 := by ring
      _ = (w * w) * (d : ℚ) ^ 2 := by rw [hw]
      _ = (w * (d : ℚ)) * (w * (d : ℚ)) := by ring
  have hN_dvd6 : N ∣ 6 := by
    apply dvd_of_squarefree_of_prime_dvd hsf
    intro p hp hpN
    have hp2d := prime_dvd_of_squarefree_mul_isSquare hsf hp hpN h2dN_sq
    rcases hp.dvd_mul.mp hp2d with hp2 | hpd
    · exact dvd_trans hp2 (by decide)
    · exact dvd_trans hpd hd_dvd6
  have hB_Z : (B : ℤ) = ((u : ℤ) - v) ^ 3 * ((u : ℤ) + v) := by
    dsimp [B]; zify [show v ≤ u by omega]
  have hA_Z : (A : ℤ) = 2 * (u : ℤ) ^ 3 * ((u : ℤ) - 2 * v) := by
    dsimp [A]; zify [le_of_lt h2vu]
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (by omega)
  rcases dvd_six_two_mul_isSquare_cases hd_dvd6 hN_dvd6 h2dN_sq with
    ⟨hd1, rfl⟩ | ⟨hd2, rfl⟩ | ⟨hd3, rfl⟩ | ⟨hd6, rfl⟩
  · have hdZ : (d : ℤ) = 1 := by exact_mod_cast hd1
    rw [hdZ, mul_one] at hrdZ hrsdZ
    exact Or.inr (Or.inl ⟨rfl, u, v, hu_pos, hv_pos, hcop_uv, h2vu,
      hrdZ.trans hB_Z, hrsdZ.trans hA_Z⟩)
  · have hdZ : (d : ℤ) = 2 := by exact_mod_cast hd2
    rw [hdZ, mul_comm] at hrdZ hrsdZ
    refine Or.inl ⟨rfl, u, v, hu_pos, hv_pos, hcop_uv, h2vu, hrdZ.trans hB_Z, ?_⟩
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    exact (hrsdZ.trans hA_Z).trans (mul_assoc _ _ _)
  · have hdZ : (d : ℤ) = 3 := by exact_mod_cast hd3
    rw [hdZ, mul_comm] at hrdZ hrsdZ
    exact Or.inr (Or.inr (Or.inr ⟨rfl, u, v, hu_pos, hv_pos, hcop_uv, h2vu,
      hrdZ.trans hB_Z, hrsdZ.trans hA_Z⟩))
  · have hdZ : (d : ℤ) = 6 := by exact_mod_cast hd6
    rw [hdZ, mul_comm] at hrdZ hrsdZ
    refine Or.inr (Or.inr (Or.inl ⟨rfl, u, v, hu_pos, hv_pos, hcop_uv, h2vu, hrdZ.trans hB_Z, ?_⟩))
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    calc 2 * (3 * (θ.r + θ.s)) = 6 * (θ.r + θ.s) := by ring
      _ = 2 * ((u : ℤ) ^ 3 * ((u : ℤ) - 2 * v)) :=
        (hrsdZ.trans hA_Z).trans (mul_assoc _ _ _)

end ConverseImplications

/-! ### Complete `iff` classification of $T_N^\theta(\mathbb{Q})$ -/

section Classification

/-- Complete characterization of `T_N^θ(ℚ) ≃ ZMod 2 × ZMod 8` for squarefree `N`. -/
theorem torsion_addEquiv_zmod_two_eight_iff {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) :
    Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 8) ↔
      IsFujiwaraCase1i θ N ∨ IsFujiwaraCase1ii θ N :=
  ⟨torsion_addEquiv_zmod_two_eight_imp hsf, isFujiwaraCase1_torsion_addEquiv⟩

/-- Complete characterization of `T_N^θ(ℚ) ≃ ZMod 2 × ZMod 6` for squarefree `N`. -/
theorem torsion_addEquiv_zmod_two_six_iff {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) :
    Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 6) ↔
      IsFujiwaraCase2i θ N ∨ IsFujiwaraCase2ii θ N ∨
        IsFujiwaraCase2iii θ N ∨ IsFujiwaraCase2iv θ N :=
  ⟨torsion_addEquiv_zmod_two_six_imp hsf, isFujiwaraCase2_torsion_addEquiv⟩

/-- Complete characterization of `T_N^θ(ℚ) ≃ ZMod 2 × ZMod 4` for squarefree `N`. -/
theorem torsion_addEquiv_zmod_two_four_iff {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) :
    Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 4) ↔
      IsFujiwaraCase3i θ N ∨ IsFujiwaraCase3ii θ N := by
  refine ⟨torsion_addEquiv_zmod_two_four_imp hsf, fun h3 ↦ ?_⟩
  refine isFujiwaraCase3_torsion_addEquiv h3 fun he8 ↦ ?_
  rcases (torsion_addEquiv_zmod_two_eight_iff hsf).mp he8 with h1i | h1ii
  · rcases h3 with ⟨_, _, _, hnot⟩ | ⟨rfl, _, _, _⟩
    · exact hnot h1i
    · rcases h1i with ⟨hN1, _⟩; omega
  · rcases h3 with ⟨rfl, _, _, _⟩ | ⟨_, _, _, hnot⟩
    · rcases h1ii with ⟨hN2, _⟩; omega
    · exact hnot h1ii

/-- Complete characterization of `T_N^θ(ℚ) ≃ ZMod 2 × ZMod 2` for squarefree `N`. -/
theorem torsion_addEquiv_zmod_two_two_iff {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) :
    Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 2) ↔
      ¬ (IsFujiwaraCase1i θ N ∨ IsFujiwaraCase1ii θ N) ∧
      ¬ (IsFujiwaraCase2i θ N ∨ IsFujiwaraCase2ii θ N ∨
           IsFujiwaraCase2iii θ N ∨ IsFujiwaraCase2iv θ N) ∧
      ¬ (IsFujiwaraCase3i θ N ∨ IsFujiwaraCase3ii θ N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero hsf.ne_zero
  constructor
  · rintro ⟨e2⟩
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
    · obtain ⟨e8⟩ := (torsion_addEquiv_zmod_two_eight_iff hsf).mpr h1
      have hcard := Fintype.card_congr (e2.symm.trans e8).toEquiv
      simp at hcard
    · obtain ⟨e6⟩ := (torsion_addEquiv_zmod_two_six_iff hsf).mpr h2
      have hcard := Fintype.card_congr (e2.symm.trans e6).toEquiv
      simp at hcard
    · obtain ⟨e4⟩ := (torsion_addEquiv_zmod_two_four_iff hsf).mpr h3
      have hcard := Fintype.card_congr (e2.symm.trans e4).toEquiv
      simp at hcard
  · rintro ⟨hnot1, hnot2, hnot3⟩
    obtain ⟨n, hn, he⟩ := exists_torsion_addEquiv_zmod_two_prod θ N hN
    fin_cases hn
    · exact he
    · exact absurd ((torsion_addEquiv_zmod_two_four_iff hsf).mp he) hnot3
    · exact absurd ((torsion_addEquiv_zmod_two_six_iff hsf).mp he) hnot2
    · exact absurd ((torsion_addEquiv_zmod_two_eight_iff hsf).mp he) hnot1

/-- Complete 4-case classification of the rational torsion subgroup `T_N^θ(ℚ)` of
`thetaCurve θ N` for squarefree `N`. -/
theorem fujiwara_torsion_classification {θ : RationalCosineAngle} {N : ℕ}
    (hsf : Squarefree N) :
    (Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 8) ∧
      (IsFujiwaraCase1i θ N ∨ IsFujiwaraCase1ii θ N)) ∨
    (Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 6) ∧
      (IsFujiwaraCase2i θ N ∨ IsFujiwaraCase2ii θ N ∨
        IsFujiwaraCase2iii θ N ∨ IsFujiwaraCase2iv θ N)) ∨
    (Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 4) ∧
      (IsFujiwaraCase3i θ N ∨ IsFujiwaraCase3ii θ N)) ∨
    (Nonempty (AddCommGroup.torsion (thetaCurve θ N).toAffine.Point ≃+ ZMod 2 × ZMod 2) ∧
      ¬ (IsFujiwaraCase1i θ N ∨ IsFujiwaraCase1ii θ N) ∧
      ¬ (IsFujiwaraCase2i θ N ∨ IsFujiwaraCase2ii θ N ∨
           IsFujiwaraCase2iii θ N ∨ IsFujiwaraCase2iv θ N) ∧
      ¬ (IsFujiwaraCase3i θ N ∨ IsFujiwaraCase3ii θ N)) := by
  by_cases h1 : IsFujiwaraCase1i θ N ∨ IsFujiwaraCase1ii θ N
  · exact Or.inl ⟨(torsion_addEquiv_zmod_two_eight_iff hsf).mpr h1, h1⟩
  · by_cases h2 : IsFujiwaraCase2i θ N ∨ IsFujiwaraCase2ii θ N ∨
        IsFujiwaraCase2iii θ N ∨ IsFujiwaraCase2iv θ N
    · exact Or.inr (Or.inl ⟨(torsion_addEquiv_zmod_two_six_iff hsf).mpr h2, h2⟩)
    · by_cases h3 : IsFujiwaraCase3i θ N ∨ IsFujiwaraCase3ii θ N
      · exact Or.inr (Or.inr (Or.inl ⟨(torsion_addEquiv_zmod_two_four_iff hsf).mpr h3, h3⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨(torsion_addEquiv_zmod_two_two_iff hsf).mpr ⟨h1, h2, h3⟩, h1, h2, h3⟩))

end Classification

end Papers.arxiv_2012_13451
