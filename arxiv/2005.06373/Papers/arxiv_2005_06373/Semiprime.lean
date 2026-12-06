module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Keller, Andrew Misseldine, Max
   Sullivan, "Counting Schur Rings over Cyclic Groups of Semi-prime Order", arXiv:2005.06373,
   https://arxiv.org/abs/2005.06373, DOI: https://doi.org/10.65908/gja.2026.8416.1028. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06373.SchurWedge

import Mathlib.Data.ZMod.QuotientGroup
import Papers.arxiv_2005_06373.SubgroupCounting

/-!
# Enumeration of Schur Rings over Cyclic Groups of Semiprime Order

This module formalizes Section 3 of Keller, Misseldine, and Sullivan,
*Counting Schur Rings over Cyclic Groups of Semi-prime Order* (`arXiv:2005.06373`), proving
Theorem 1.1 for $\Omega(pq)$ where $p \neq q$ are distinct primes.

## Main declarations

* `schurRingCount_semiprime_intermediate`: intermediate decomposition
  $\Omega(pq) = |\mathcal{L}(\mathrm{Aut}(\mathcal{Z}_{pq}))| + 2 \Omega(p) \Omega(q) + 1$
  (`\eqref{eq:mainalmost}`).
* `schurRingCount_semiprime`: **Theorem 1.1**: for distinct primes
  $p = \prod_{i=1}^n r_i^{k_i} + 1$ and $q = \prod_{i=1}^n r_i^{\ell_i} + 1$ with distinct primes
  $r_1, \dots, r_n$,
  $$\Omega(pq) = \prod_{i=1}^n \sum_{j=0}^{\min(k_i,\ell_i)}
      \phi(r_i^j)(k_i - j + 1)(\ell_i - j + 1) +
    2 \prod_{i=1}^n (k_i + 1)(\ell_i + 1) + 1.$$

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 3, `\eqref{eq:mainalmost}`, and Section 1 (`\label{thm:main}`,
    Theorem 1.1): `schurRingCount_semiprime_intermediate`, `schurRingCount_semiprime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (SupercharacterTheory subgroupAutProd)

section SemiprimeHelpers

private abbrev ZModMul (n : ℕ) := Multiplicative (ZMod n)

private lemma natCard_zmodMul (n : ℕ) : Nat.card (ZModMul n) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma eq_one_of_pow_prime_eq_one {G : Type*} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x : G} (hxp : x ^ p = 1) (hxq : x ^ q = 1) :
    x = 1 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hdvd_p : orderOf x ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hxp
  have hdvd_q : orderOf x ∣ q := orderOf_dvd_iff_pow_eq_one.mpr hxq
  have hdvd_1 : orderOf x ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_p hdvd_q
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd_1)

private def leftFactorSubgroup (A B : Type*) [Group A] [Group B] : Subgroup (A × B) :=
  MonoidHom.range (MonoidHom.inl A B)

private def rightFactorSubgroup (A B : Type*) [Group A] [Group B] : Subgroup (A × B) :=
  MonoidHom.range (MonoidHom.inr A B)

private noncomputable def leftFactorMulEquiv (A B : Type*) [Group A] [Group B] :
    A ≃* leftFactorSubgroup A B :=
  MulEquiv.ofBijective (MonoidHom.inl A B).rangeRestrict
    ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).1,
     fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩

private noncomputable def rightFactorMulEquiv (A B : Type*) [Group A] [Group B] :
    B ≃* rightFactorSubgroup A B :=
  MulEquiv.ofBijective (MonoidHom.inr A B).rangeRestrict
    ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).2,
     fun ⟨_, b, rfl⟩ ↦ ⟨b, rfl⟩⟩

private noncomputable def leftQuotientMulEquiv (A B : Type*) [CommGroup A] [CommGroup B] :
    ((A × B) ⧸ leftFactorSubgroup A B) ≃* B :=
  MulEquiv.ofBijective
    (QuotientGroup.lift (leftFactorSubgroup A B) (MonoidHom.snd A B) fun x hx ↦ by
      obtain ⟨a, rfl⟩ := hx; rfl)
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
      change b₁ = b₂ at h; subst h
      rw [QuotientGroup.eq]
      exact ⟨a₁⁻¹ * a₂, Prod.ext rfl (by simp)⟩,
     fun b ↦ ⟨QuotientGroup.mk (1, b), rfl⟩⟩

private noncomputable def rightQuotientMulEquiv (A B : Type*) [CommGroup A] [CommGroup B] :
    ((A × B) ⧸ rightFactorSubgroup A B) ≃* A :=
  MulEquiv.ofBijective
    (QuotientGroup.lift (rightFactorSubgroup A B) (MonoidHom.fst A B) fun x hx ↦ by
      obtain ⟨b, rfl⟩ := hx; rfl)
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
      change a₁ = a₂ at h; subst h
      rw [QuotientGroup.eq]
      exact ⟨b₁⁻¹ * b₂, Prod.ext (by simp) rfl⟩,
     fun a ↦ ⟨QuotientGroup.mk (a, 1), rfl⟩⟩

private def multiplicativeProdMulEquiv (A B : Type*) [Add A] [Add B] :
    Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B where
  toFun x := (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
    Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma subgroup_prod_prime_cases {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (H : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod q))) :
    H = ⊥ ∨ H = leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) ∨
      H = rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) ∨ H = ⊤ := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hdvd : Nat.card H ∣ p * q := by
    have h1 := H.card_subgroup_dvd_card
    rwa [Nat.card_prod, natCard_zmodMul p, natCard_zmodMul q] at h1
  by_cases h1 : Nat.card H = 1
  · exact Or.inl (Subgroup.card_eq_one.mp h1)
  · by_cases hpd : p ∣ Nat.card H
    · by_cases hqd : q ∣ Nat.card H
      · right; right; right
        have hmul_dvd : p * q ∣ Nat.card H := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
        refine Subgroup.eq_top_of_card_eq H ?_
        rw [Nat.card_prod, natCard_zmodMul p, natCard_zmodMul q]
        exact Nat.dvd_antisymm hdvd hmul_dvd
      · right; left
        have hcard_p : Nat.card H = p := by
          have hcop_Hq : Nat.Coprime (Nat.card H) q :=
            (hq.coprime_iff_not_dvd.mpr hqd).symm
          exact (hp.eq_one_or_self_of_dvd _ (hcop_Hq.dvd_of_dvd_mul_right hdvd)).resolve_left h1
        have hle : H ≤ leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) := by
          rintro ⟨a, b⟩ hab
          have hpow : (⟨(a, b), hab⟩ : H) ^ p = 1 := by
            have h0 : (⟨(a, b), hab⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
            rwa [hcard_p] at h0
          have hbp : b ^ p = 1 := congrArg (fun x : H ↦ x.1.2) hpow
          have hbq : b ^ q = 1 := by
            have h0 : b ^ Nat.card (Multiplicative (ZMod q)) = 1 := pow_card_eq_one'
            rwa [natCard_zmodMul q] at h0
          exact ⟨a, Prod.ext rfl (eq_one_of_pow_prime_eq_one hp hq hpq hbp hbq).symm⟩
        refine Subgroup.eq_of_le_of_card_ge hle ?_
        rw [hcard_p, ← Nat.card_congr
          (leftFactorMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).toEquiv,
          natCard_zmodMul p]
    · right; right; left
      have hcard_q : Nat.card H = q := by
        have hcop_Hp : Nat.Coprime (Nat.card H) p :=
          (hp.coprime_iff_not_dvd.mpr hpd).symm
        exact (hq.eq_one_or_self_of_dvd _ (hcop_Hp.dvd_of_dvd_mul_left hdvd)).resolve_left h1
      have hle : H ≤ rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) := by
        rintro ⟨a, b⟩ hab
        have hpow : (⟨(a, b), hab⟩ : H) ^ q = 1 := by
          have h0 : (⟨(a, b), hab⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
          rwa [hcard_q] at h0
        have haq : a ^ q = 1 := congrArg (fun x : H ↦ x.1.1) hpow
        have hap : a ^ p = 1 := by
          have h0 : a ^ Nat.card (Multiplicative (ZMod p)) = 1 := pow_card_eq_one'
          rwa [natCard_zmodMul p] at h0
        exact ⟨b, Prod.ext (eq_one_of_pow_prime_eq_one hp hq hpq hap haq).symm rfl⟩
      refine Subgroup.eq_of_le_of_card_ge hle ?_
      rw [hcard_q, ← Nat.card_congr
        (rightFactorMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).toEquiv,
        natCard_zmodMul q]

private lemma mulAut_preserves_factors {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (φ : MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod q))) :
    (∀ a : Multiplicative (ZMod p), (φ (a, 1)).2 = 1) ∧
      (∀ b : Multiplicative (ZMod q), (φ (1, b)).1 = 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · have ha0 : a ^ p = 1 := by
      have h0 : a ^ Nat.card (Multiplicative (ZMod p)) = 1 := pow_card_eq_one'
      rwa [natCard_zmodMul p] at h0
    have hap : (a, (1 : Multiplicative (ZMod q))) ^ p = 1 := Prod.ext ha0 (one_pow p)
    have hφp : (φ (a, 1)).2 ^ p = 1 := by
      have h := congrArg
        (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod q) ↦ x.2) (map_pow φ (a, 1) p)
      rw [hap, map_one] at h; exact h.symm
    have hφq : (φ (a, 1)).2 ^ q = 1 := by
      have h0 : (φ (a, 1)).2 ^ Nat.card (Multiplicative (ZMod q)) = 1 := pow_card_eq_one'
      rwa [natCard_zmodMul q] at h0
    exact eq_one_of_pow_prime_eq_one hp hq hpq hφp hφq
  · have hb0 : b ^ q = 1 := by
      have h0 : b ^ Nat.card (Multiplicative (ZMod q)) = 1 := pow_card_eq_one'
      rwa [natCard_zmodMul q] at h0
    have hbq : ((1 : Multiplicative (ZMod p)), b) ^ q = 1 := Prod.ext (one_pow q) hb0
    have hφq : (φ (1, b)).1 ^ q = 1 := by
      have h := congrArg
        (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod q) ↦ x.1) (map_pow φ (1, b) q)
      rw [hbq, map_one] at h; exact h.symm
    have hφp : (φ (1, b)).1 ^ p = 1 := by
      have h0 : (φ (1, b)).1 ^ Nat.card (Multiplicative (ZMod p)) = 1 := pow_card_eq_one'
      rwa [natCard_zmodMul p] at h0
    exact eq_one_of_pow_prime_eq_one hp hq hpq hφp hφq

private lemma isAutomorphismOrbit_of_isNontrivialDirectProduct_prod_prime
    {p q : ℕ} [NeZero p] [NeZero q] (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q))}
    (hS : S.IsNontrivialDirectProduct) :
    S.IsAutomorphismOrbit := by
  have hp_card : (Nat.card (Multiplicative (ZMod p))).Prime := by rw [natCard_zmodMul]; exact hp
  have hq_card : (Nat.card (Multiplicative (ZMod q))).Prime := by rw [natCard_zmodMul]; exact hq
  rw [SchurRing.isNontrivialDirectProduct_iff] at hS
  obtain ⟨K₁, K₂, _, _, e, S₁, S₂, rfl⟩ := hS
  have hcard : Nat.card K₁ * Nat.card K₂ = p * q := by
    rw [← Nat.card_prod, Nat.card_congr e.toEquiv, Nat.card_prod,
      natCard_zmodMul p, natCard_zmodMul q]
  have h1_gt : 1 < Nat.card K₁ := Finite.one_lt_card
  have h2_gt : 1 < Nat.card K₂ := Finite.one_lt_card
  have hcases : (Nat.card K₁ = p ∧ Nat.card K₂ = q) ∨ (Nat.card K₁ = q ∧ Nat.card K₂ = p) := by
    rcases hp.dvd_mul.mp ⟨q, hcard⟩ with hp1 | hp2
    · left
      have hk1 : Nat.card K₁ = p := by
        obtain ⟨c, hc⟩ := hp1
        rw [hc, mul_assoc] at hcard
        have hc_dvd : c * Nat.card K₂ = q := Nat.mul_left_cancel hp.pos hcard
        rcases (Nat.dvd_prime hq).mp ⟨Nat.card K₂, hc_dvd.symm⟩ with hc1 | hcq
        · rw [hc, hc1, mul_one]
        · have hq_one : q * Nat.card K₂ = q * 1 := by
            simpa [hcq] using hc_dvd
          have hk2 : Nat.card K₂ = 1 := Nat.mul_left_cancel hq.pos hq_one
          omega
      exact ⟨hk1, Nat.mul_left_cancel hp.pos (by rw [hk1] at hcard; exact hcard)⟩
    · right
      have hk2 : Nat.card K₂ = p := by
        obtain ⟨c, hc⟩ := hp2
        rw [hc, mul_left_comm] at hcard
        have hc_dvd : Nat.card K₁ * c = q := Nat.mul_left_cancel hp.pos hcard
        rcases (Nat.dvd_prime hq).mp ⟨Nat.card K₁, by rw [mul_comm]; exact hc_dvd.symm⟩ with
          hc1 | hcq
        · rw [hc, hc1, mul_one]
        · have hq_one : Nat.card K₁ * q = 1 * q := by
            simpa [hcq] using hc_dvd
          have hk1 : Nat.card K₁ = 1 := Nat.mul_right_cancel hq.pos hq_one
          omega
      exact ⟨Nat.mul_right_cancel hp.pos (by rw [hk2] at hcard; rw [hcard, mul_comm]), hk2⟩
  have hbuild : ∀ {U V : Type} [CommGroup U] [Finite U] [CommGroup V] [Finite V]
      (hU : Nat.card U = p) (hV : Nat.card V = q)
      (SU : SchurRing U) (SV : SchurRing V)
      (f : U × V ≃* Multiplicative (ZMod p) × Multiplicative (ZMod q)),
      ((SU.prod SV).map f).IsAutomorphismOrbit := by
    intro U V _ _ _ _ hU hV SU SV f
    let _ : Fintype U := Fintype.ofFinite U
    let _ : Fintype V := Fintype.ofFinite V
    have hU_p : (Nat.card U).Prime := by rw [hU]; exact hp
    have hV_q : (Nat.card V).Prime := by rw [hV]; exact hq
    have hf1 : ∀ u : U, (f (u, 1)).2 = 1 := fun u ↦ by
      have hu0 : u ^ p = 1 := by
        have h0 : u ^ Nat.card U = 1 := pow_card_eq_one'
        rwa [hU] at h0
      have hup : (f (u, 1)).2 ^ p = 1 := by
        have h := congrArg
          (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod q) ↦ x.2) (map_pow f (u, 1) p)
        have hu1 : (u, (1 : V)) ^ p = 1 := Prod.ext hu0 (one_pow p)
        rw [hu1, map_one] at h; exact h.symm
      have huq : (f (u, 1)).2 ^ q = 1 := by
        have h0 : (f (u, 1)).2 ^ Nat.card (Multiplicative (ZMod q)) = 1 := pow_card_eq_one'
        rwa [natCard_zmodMul q] at h0
      exact eq_one_of_pow_prime_eq_one hp hq hpq hup huq
    have hf2 : ∀ v : V, (f (1, v)).1 = 1 := fun v ↦ by
      have hv0 : v ^ q = 1 := by
        have h0 : v ^ Nat.card V = 1 := pow_card_eq_one'
        rwa [hV] at h0
      have hvq : (f (1, v)).1 ^ q = 1 := by
        have h := congrArg
          (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod q) ↦ x.1) (map_pow f (1, v) q)
        have hv1 : ((1 : U), v) ^ q = 1 := Prod.ext (one_pow q) hv0
        rw [hv1, map_one] at h; exact h.symm
      have hvp : (f (1, v)).1 ^ p = 1 := by
        have h0 : (f (1, v)).1 ^ Nat.card (Multiplicative (ZMod p)) = 1 := pow_card_eq_one'
        rwa [natCard_zmodMul p] at h0
      exact eq_one_of_pow_prime_eq_one hp hq hpq hvp hvq
    let g₁ : U →* Multiplicative (ZMod p) :=
      { toFun := fun u ↦ (f (u, 1)).1
        map_one' := by change (f 1).1 = 1; rw [map_one]; rfl
        map_mul' := fun u₁ u₂ ↦ by
          have hm : (u₁ * u₂, (1 : V)) = (u₁, 1) * (u₂, 1) := Prod.ext rfl (mul_one 1).symm
          rw [hm, map_mul]; rfl }
    let g₂ : V →* Multiplicative (ZMod q) :=
      { toFun := fun v ↦ (f (1, v)).2
        map_one' := by change (f 1).2 = 1; rw [map_one]; rfl
        map_mul' := fun v₁ v₂ ↦ by
          have hm : ((1 : U), v₁ * v₂) = (1, v₁) * (1, v₂) := Prod.ext (mul_one 1).symm rfl
          rw [hm, map_mul]; rfl }
    have hg₁_inj : Function.Injective g₁ := by
      rw [injective_iff_map_eq_one]
      intro u hu
      have hpair : f (u, 1) = 1 := Prod.ext hu (hf1 u)
      exact (Prod.ext_iff.mp (f.injective (hpair.trans (map_one f).symm))).1
    have hg₂_inj : Function.Injective g₂ := by
      rw [injective_iff_map_eq_one]
      intro v hv
      have hpair : f (1, v) = 1 := Prod.ext (hf2 v) hv
      exact (Prod.ext_iff.mp (f.injective (hpair.trans (map_one f).symm))).2
    let e₁ : U ≃* Multiplicative (ZMod p) := MulEquiv.ofBijective g₁
      ⟨hg₁_inj, (Fintype.bijective_iff_injective_and_card g₁).mpr
        ⟨hg₁_inj, by simp [← Nat.card_eq_fintype_card, hU, natCard_zmodMul p]⟩ |>.2⟩
    let e₂ : V ≃* Multiplicative (ZMod q) := MulEquiv.ofBijective g₂
      ⟨hg₂_inj, (Fintype.bijective_iff_injective_and_card g₂).mpr
        ⟨hg₂_inj, by simp [← Nat.card_eq_fintype_card, hV, natCard_zmodMul q]⟩ |>.2⟩
    have hf_eq : f = MulEquiv.prodCongr e₁ e₂ := MulEquiv.ext fun ⟨u, v⟩ ↦ by
      have hmul : (u, v) = (u, 1) * (1, v) := Prod.ext (mul_one u).symm (one_mul v).symm
      refine Prod.ext ?_ ?_
      · calc (f (u, v)).1 = (f ((u, 1) * (1, v))).1 := by rw [hmul]
          _ = (f (u, 1)).1 * (f (1, v)).1 := by rw [map_mul]; rfl
          _ = (f (u, 1)).1 := by rw [hf2 v, mul_one]
          _ = (MulEquiv.prodCongr e₁ e₂ (u, v)).1 := rfl
      · calc (f (u, v)).2 = (f ((u, 1) * (1, v))).2 := by rw [hmul]
          _ = (f (u, 1)).2 * (f (1, v)).2 := by rw [map_mul]; rfl
          _ = (f (1, v)).2 := by rw [hf1 u, one_mul]
          _ = (MulEquiv.prodCongr e₁ e₂ (u, v)).2 := rfl
    rw [hf_eq, SchurRing.map_prodCongr_prod]
    have hSU_aut : (SU.map e₁).IsAutomorphismOrbit := by
      rw [SchurRing.isAutomorphismOrbit_iff_supercharacter]
      exact SupercharacterTheory.isAutomorphismOrbit_of_prime_card hp_card _
    have hSV_aut : (SV.map e₂).IsAutomorphismOrbit := by
      rw [SchurRing.isAutomorphismOrbit_iff_supercharacter]
      exact SupercharacterTheory.isAutomorphismOrbit_of_prime_card hq_card _
    rw [SchurRing.isAutomorphismOrbit_iff] at hSU_aut hSV_aut
    obtain ⟨L₁, hL₁⟩ := hSU_aut
    obtain ⟨L₂, hL₂⟩ := hSV_aut
    rw [hL₁, hL₂, ← SchurRing.automorphic_subgroupAutProd]
    rw [SchurRing.isAutomorphismOrbit_iff]
    exact ⟨subgroupAutProd L₁ L₂, rfl⟩
  rcases hcases with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · exact hbuild hk1 hk2 S₁ S₂ e
  · have hswap : S₁.prod S₂ =
        (S₂.prod S₁).map (MulEquiv.prodComm (M := K₂) (N := K₁)) := by
      have hcomm : ∀ (A : Set K₁) (B : Set K₂),
          (MulEquiv.prodComm (M := K₂) (N := K₁)) '' (B ×ˢ A) = A ×ˢ B := fun A B ↦ by
        ext ⟨x, y⟩
        simp only [Set.mem_image, Set.mem_prod, Prod.exists]
        exact ⟨fun ⟨b, a, ⟨hb, ha⟩, h⟩ ↦ by cases h; exact ⟨ha, hb⟩,
          fun ⟨ha, hb⟩ ↦ ⟨y, x, ⟨hb, ha⟩, rfl⟩⟩
      apply SchurRing.ext_classes; ext C
      rw [SchurRing.mem_prod_classes_iff, SchurRing.mem_map_classes_iff]
      constructor
      · rintro ⟨A, hA, B, hB, rfl⟩
        exact ⟨B ×ˢ A, (SchurRing.mem_prod_classes_iff S₂ S₁).mpr ⟨B, hB, A, hA, rfl⟩, hcomm A B⟩
      · rintro ⟨D, hD, rfl⟩
        obtain ⟨B, hB, A, hA, rfl⟩ := (SchurRing.mem_prod_classes_iff S₂ S₁).mp hD
        exact ⟨A, hA, B, hB, hcomm A B⟩
    rw [hswap, ← SchurRing.map_trans]
    exact hbuild hk2 hk1 S₂ S₁ ((MulEquiv.prodComm (M := K₂) (N := K₁)).trans e)

private lemma isSubgroups_of_isAutomorphismOrbit {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q))}
    (haut : S.IsAutomorphismOrbit) :
    S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
      S.IsSubgroup (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) := by
  rw [SchurRing.isAutomorphismOrbit_iff] at haut
  obtain ⟨H, rfl⟩ := haut
  have hpres := mulAut_preserves_factors hp hq hpq
  refine ⟨SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mpr ?_,
    SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mpr ?_⟩
  · intro C hC hne
    rw [SchurRing.automorphic_classes] at hC
    obtain ⟨⟨a₀, b₀⟩, rfl⟩ := hC
    obtain ⟨x, hxC, hxA⟩ := hne
    obtain ⟨φ, _, rfl⟩ := hxC
    obtain ⟨a, ha⟩ := hxA
    have hb₀ : b₀ = 1 := by
      have hinv := congrArg
        (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod q) ↦ x.2)
        (φ.symm_apply_apply (a₀, b₀))
      change (φ⁻¹ (φ (a₀, b₀))).2 = b₀ at hinv
      rw [← ha] at hinv
      have hp1 := (hpres φ⁻¹).1 a
      exact hinv.symm.trans hp1
    subst hb₀
    rintro y ⟨ψ, _, rfl⟩
    exact ⟨(ψ (a₀, 1)).1, Prod.ext rfl ((hpres ψ).1 a₀).symm⟩
  · intro C hC hne
    rw [SchurRing.automorphic_classes] at hC
    obtain ⟨⟨a₀, b₀⟩, rfl⟩ := hC
    obtain ⟨x, hxC, hxB⟩ := hne
    obtain ⟨φ, _, rfl⟩ := hxC
    obtain ⟨b, hb⟩ := hxB
    have ha₀ : a₀ = 1 := by
      have hinv := congrArg
        (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod q) ↦ x.1)
        (φ.symm_apply_apply (a₀, b₀))
      change (φ⁻¹ (φ (a₀, b₀))).1 = a₀ at hinv
      rw [← hb] at hinv
      have hp2 := (hpres φ⁻¹).2 b
      exact hinv.symm.trans hp2
    subst ha₀
    rintro y ⟨ψ, _, rfl⟩
    exact ⟨(ψ (1, b₀)).2, Prod.ext ((hpres ψ).2 b₀).symm rfl⟩

private lemma not_isSubgroups_trivial {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) :
    ¬ (SchurRing.trivial (Multiplicative (ZMod p) × Multiplicative (ZMod q))).IsSubgroup
        (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
      ¬ (SchurRing.trivial (Multiplicative (ZMod p) × Multiplicative (ZMod q))).IsSubgroup
        (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  let HA := leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let HB := rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  have hAB_card : Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod q)) = p * q := by
    rw [Nat.card_prod, natCard_zmodMul p, natCard_zmodMul q]
  obtain ⟨a₀, ha₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  let _ : Nontrivial (Multiplicative (ZMod p) × Multiplicative (ZMod q)) :=
    ⟨⟨(1, 1), (a₀, 1), fun h ↦ ha₀ (Prod.ext_iff.mp h).1.symm⟩⟩
  have hprim := SchurRing.isPrimitive_trivial (Multiplicative (ZMod p) × Multiplicative (ZMod q))
  rw [SchurRing.isPrimitive_iff] at hprim
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · rcases hprim HA hA with hbot | htop
    · have hc : Nat.card HA = 1 := hbot ▸ Nat.card_unique
      rw [← Nat.card_congr
        (leftFactorMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).toEquiv,
        natCard_zmodMul p] at hc
      have := hp.one_lt; omega
    · have hc : Nat.card HA = p * q := by
        rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv]; exact hAB_card
      rw [← Nat.card_congr
        (leftFactorMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).toEquiv,
        natCard_zmodMul p] at hc
      have := hp.one_lt; have := hq.one_lt; nlinarith
  · rcases hprim HB hB with hbot | htop
    · have hc : Nat.card HB = 1 := hbot ▸ Nat.card_unique
      rw [← Nat.card_congr
        (rightFactorMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).toEquiv,
        natCard_zmodMul q] at hc
      have := hq.one_lt; omega
    · have hc : Nat.card HB = p * q := by
        rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv]; exact hAB_card
      rw [← Nat.card_congr
        (rightFactorMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).toEquiv,
        natCard_zmodMul q] at hc
      have := hp.one_lt; have := hq.one_lt; nlinarith

private lemma isAutomorphismOrbit_iff_isSubgroups {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q))) :
    S.IsAutomorphismOrbit ↔
      S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
        S.IsSubgroup (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  let HA := leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let HB := rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  constructor
  · exact isSubgroups_of_isAutomorphismOrbit hp hq hpq
  · rintro ⟨hA, hB⟩
    by_cases htriv : S = SchurRing.trivial (Multiplicative (ZMod p) × Multiplicative (ZMod q))
    · exact absurd (htriv ▸ hA) (not_isSubgroups_trivial hp hq).1
    · have _ : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod q)) :=
        Group.isCyclic_prod_iff.mpr
          ⟨inferInstance, inferInstance, by
            rw [natCard_zmodMul p, natCard_zmodMul q]
            exact (Nat.coprime_primes hp hq).mpr hpq⟩
      rcases S.cyclic_classification_of_ne_trivial htriv with haut | hprod | hwedge
      · exact haut
      · exact isAutomorphismOrbit_of_isNontrivialDirectProduct_prod_prime hp hq hpq hprod
      · exfalso
        obtain ⟨K, H, hKH, hK_bot, hH_top, hSK, hSH, hcoset⟩ :=
          (SchurRing.isWedgeDecomposable_iff_isSubgroup S).mp hwedge
        obtain ⟨a₀, ha₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
        obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod q))
        have hK_cases : K = HA ∨ K = HB := by
          rcases subgroup_prod_prime_cases hp hq hpq K with rfl | rfl | rfl | rfl
          · exact absurd rfl hK_bot
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (top_unique hKH) hH_top
        rcases hK_cases with rfl | rfl
        · have hH_eq : H = HA := by
            rcases subgroup_prod_prime_cases hp hq hpq H with rfl | rfl | rfl | rfl
            · exact absurd (le_bot_iff.mp hKH) hK_bot
            · rfl
            · exfalso
              have hmem : ((a₀, 1) : Multiplicative (ZMod p) × Multiplicative (ZMod q)) ∈ HB :=
                hKH ⟨a₀, rfl⟩
              obtain ⟨b', hb'⟩ := hmem
              exact ha₀ (Prod.ext_iff.mp hb').1.symm
            · exact absurd rfl hH_top
          subst hH_eq
          obtain ⟨C, ⟨hC, hb₀C⟩, _⟩ := S.isPartition_classes.2 (1, b₀)
          have hC_HB : C ⊆ (HB : Set _) :=
            SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hB C hC
              ⟨(1, b₀), hb₀C, ⟨b₀, rfl⟩⟩
          have hC_not_HA : ¬ C ⊆ (HA : Set _) := fun hsub ↦ by
            obtain ⟨a', ha'⟩ := hsub hb₀C
            exact hb₀ (Prod.ext_iff.mp ha').2.symm
          have hmem_C := hcoset C hC hC_not_HA (1, b₀) hb₀C (a₀, 1) ⟨a₀, rfl⟩
          obtain ⟨b', hb'⟩ := hC_HB hmem_C
          exact ha₀ (by simpa using (Prod.ext_iff.mp hb').1.symm)
        · have hH_eq : H = HB := by
            rcases subgroup_prod_prime_cases hp hq hpq H with rfl | rfl | rfl | rfl
            · exact absurd (le_bot_iff.mp hKH) hK_bot
            · exfalso
              have hmem : ((1, b₀) : Multiplicative (ZMod p) × Multiplicative (ZMod q)) ∈ HA :=
                hKH ⟨b₀, rfl⟩
              obtain ⟨a', ha'⟩ := hmem
              exact hb₀ (Prod.ext_iff.mp ha').2.symm
            · rfl
            · exact absurd rfl hH_top
          subst hH_eq
          obtain ⟨C, ⟨hC, ha₀C⟩, _⟩ := S.isPartition_classes.2 (a₀, 1)
          have hC_HA : C ⊆ (HA : Set _) :=
            SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hA C hC
              ⟨(a₀, 1), ha₀C, ⟨a₀, rfl⟩⟩
          have hC_not_HB : ¬ C ⊆ (HB : Set _) := fun hsub ↦ by
            obtain ⟨b', hb'⟩ := hsub ha₀C
            exact ha₀ (Prod.ext_iff.mp hb').1.symm
          have hmem_C := hcoset C hC hC_not_HB (a₀, 1) ha₀C (1, b₀) ⟨b₀, rfl⟩
          obtain ⟨a', ha'⟩ := hC_HA hmem_C
          exact hb₀ (by simpa using (Prod.ext_iff.mp ha').2.symm)

end SemiprimeHelpers

section SemiprimeEnumeration

private lemma natCard_wedge_left {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.card {S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q)) //
        S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
          ¬ S.IsSubgroup
            (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)))} =
      schurRingCount p * schurRingCount q := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  let G := Multiplicative (ZMod p) × Multiplicative (ZMod q)
  let HA := leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let HB := rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  have hHA_bot : HA ≠ ⊥ := by
    obtain ⟨a₀, ha₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
    intro hbot
    have hmem : ((a₀, 1) : G) ∈ (⊥ : Subgroup G) := hbot ▸ ⟨a₀, rfl⟩
    exact ha₀ (Prod.ext_iff.mp (Subgroup.mem_bot.mp hmem)).1
  have hHA_top : HA ≠ ⊤ := by
    obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod q))
    intro htop
    have hmem : ((1, b₀) : G) ∈ HA := htop.symm ▸ Subgroup.mem_top _
    obtain ⟨a', ha'⟩ := hmem
    exact hb₀ (Prod.ext_iff.mp ha').2.symm
  have hmem_wedge : ∀ (S₁ : SchurRing HA) (T₁ : SchurRing (G ⧸ HA)),
      (SchurRing.wedgeProductTrivial HA S₁ T₁).IsSubgroup HA ∧
        ¬ (SchurRing.wedgeProductTrivial HA S₁ T₁).IsSubgroup HB := by
    intro S₁ T₁
    refine ⟨SchurRing.isSubgroup_wedgeProductTrivial HA S₁ T₁, fun hB ↦ ?_⟩
    obtain ⟨a₀, ha₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
    obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod q))
    let R := SchurRing.wedgeProductTrivial HA S₁ T₁
    obtain ⟨C, ⟨hC, hb₀C⟩, _⟩ := R.isPartition_classes.2 (1, b₀)
    have hC_HB : C ⊆ (HB : Set G) :=
      SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hB C hC ⟨(1, b₀), hb₀C, ⟨b₀, rfl⟩⟩
    rcases (SchurRing.mem_wedgeProductTrivial_classes_iff HA S₁ T₁).mp hC with
      ⟨_, _, rfl⟩ | ⟨L, _, _, rfl⟩
    · obtain ⟨⟨x, hxHA⟩, _, hx_eq⟩ := hb₀C
      obtain ⟨a', ha'⟩ := hxHA
      exact hb₀ (Prod.ext_iff.mp (ha'.trans hx_eq)).2.symm
    · have hmul : ((1, b₀) : G) * (a₀, 1) ∈ (QuotientGroup.mk' HA) ⁻¹' L := by
        change QuotientGroup.mk' HA (((1, b₀) : G) * (a₀, 1)) ∈ L
        have ha_one : QuotientGroup.mk' HA (a₀, 1) = 1 :=
          (QuotientGroup.eq_one_iff ((a₀, 1) : G)).mpr ⟨a₀, rfl⟩
        rw [map_mul, ha_one, mul_one]
        exact hb₀C
      obtain ⟨b', hb'⟩ := hC_HB hmul
      exact ha₀ (by simpa using (Prod.ext_iff.mp hb').1.symm)
  let f : SchurRing HA × SchurRing (G ⧸ HA) →
      {S : SchurRing G // S.IsSubgroup HA ∧ ¬ S.IsSubgroup HB} :=
    fun p ↦ ⟨SchurRing.wedgeProductTrivial HA p.1 p.2, hmem_wedge p.1 p.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ hEq ↦ ?_, fun ⟨S, hA, hnB⟩ ↦ ?_⟩
    · have hR : SchurRing.wedgeProductTrivial HA S₁ T₁ = SchurRing.wedgeProductTrivial HA S₂ T₂ :=
        Subtype.ext_iff.mp hEq
      have hS : S₁ = S₂ := by
        rw [← SchurRing.subring_wedgeProductTrivial HA S₁ T₁,
          ← SchurRing.subring_wedgeProductTrivial HA S₂ T₂]
        congr 1
      have hT : T₁ = T₂ := by
        rw [← SchurRing.quotient_wedgeProductTrivial HA S₁ T₁,
          ← SchurRing.quotient_wedgeProductTrivial HA S₂ T₂]
        congr 1
      exact Prod.ext hS hT
    · have hnot_aut : ¬ S.IsAutomorphismOrbit := fun haut ↦
        hnB ((isAutomorphismOrbit_iff_isSubgroups hp hq hpq S).mp haut).2
      have hnot_triv : S ≠ SchurRing.trivial G := fun htriv ↦ by
        have hprim : S.IsPrimitive := by rw [htriv]; exact SchurRing.isPrimitive_trivial G
        rw [SchurRing.isPrimitive_iff] at hprim
        rcases hprim HA hA with hbot | htop
        · exact hHA_bot hbot
        · exact hHA_top htop
      have _ : IsCyclic G := Group.isCyclic_prod_iff.mpr
        ⟨inferInstance, inferInstance, by
          rw [natCard_zmodMul p, natCard_zmodMul q]
          exact (Nat.coprime_primes hp hq).mpr hpq⟩
      have hwedge : S.IsWedgeDecomposable := by
        rcases S.cyclic_classification_of_ne_trivial hnot_triv with haut | hprod | hw
        · exact absurd haut hnot_aut
        · exact absurd (isAutomorphismOrbit_of_isNontrivialDirectProduct_prod_prime
            hp hq hpq hprod) hnot_aut
        · exact hw
      obtain ⟨K, H, hKH, hK_bot, hH_top, hSK, hSH, hcoset⟩ :=
        (SchurRing.isWedgeDecomposable_iff_isSubgroup S).mp hwedge
      have hK_eq : K = HA := by
        rcases subgroup_prod_prime_cases hp hq hpq K with rfl | rfl | rfl | rfl
        · exact absurd rfl hK_bot
        · rfl
        · exact absurd hSK hnB
        · exact absurd (top_unique hKH) hH_top
      subst hK_eq
      have hH_eq : H = HA := by
        rcases subgroup_prod_prime_cases hp hq hpq H with rfl | rfl | rfl | rfl
        · exact absurd (le_bot_iff.mp hKH) hK_bot
        · rfl
        · exact absurd hSH hnB
        · exact absurd rfl hH_top
      subst hH_eq
      have hδ := (SupercharacterTheory.exists_eq_deltaProduct_iff
        (schurRingEquivSupercharacterTheory G S) (le_refl HA)).mpr
        ⟨(isSubgroup_iff_isSupernormal S HA).mp hA,
         (isSubgroup_iff_isSupernormal S HA).mp hA, by
          rw [schurRingEquivSupercharacterTheory_superclasses]
          exact hcoset⟩
      obtain ⟨𝒮, 𝒬, h𝒮, _, _, _, hEq𝒯⟩ := hδ
      let S_pre := (schurRingEquivSupercharacterTheory HA).symm 𝒮
      let T_pre := (schurRingEquivSupercharacterTheory (G ⧸ HA)).symm 𝒬
      have hS_eq : S = SchurRing.wedgeProductTrivial HA S_pre T_pre := by
        apply (schurRingEquivSupercharacterTheory G).injective
        rw [hEq𝒯, SupercharacterTheory.deltaProduct_self_eq_starProduct,
          SchurRing.wedgeProductTrivial_eq_of_supercharacter]
        dsimp only [S_pre, T_pre]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨(S_pre, T_pre), Subtype.ext hS_eq.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
    natCard_schurRing_eq_of_mulEquiv
      (leftFactorMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).symm,
    natCard_schurRing_eq_of_mulEquiv
      (leftQuotientMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))),
    schurRingCount_def p, schurRingCount_def q]

private lemma natCard_wedge_right {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.card {S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q)) //
        ¬ S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
          S.IsSubgroup (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)))} =
      schurRingCount p * schurRingCount q := by
  let swap := MulEquiv.prodComm (M := Multiplicative (ZMod p)) (N := Multiplicative (ZMod q))
  have hmap_HA :
      (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).map
          (swap : _ →* _) =
        rightFactorSubgroup (Multiplicative (ZMod q)) (Multiplicative (ZMod p)) := by
    ext ⟨b, a⟩
    simp only [Subgroup.mem_map, leftFactorSubgroup, rightFactorSubgroup, MonoidHom.mem_range]
    exact ⟨fun ⟨_, ⟨a', rfl⟩, hswap⟩ ↦ ⟨a', hswap⟩,
      fun ⟨a', ha'⟩ ↦ ⟨(a', 1), ⟨a', rfl⟩, ha'⟩⟩
  have hmap_HB :
      (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).map
          (swap : _ →* _) =
        leftFactorSubgroup (Multiplicative (ZMod q)) (Multiplicative (ZMod p)) := by
    ext ⟨b, a⟩
    simp only [Subgroup.mem_map, leftFactorSubgroup, rightFactorSubgroup, MonoidHom.mem_range]
    exact ⟨fun ⟨_, ⟨b', rfl⟩, hswap⟩ ↦ ⟨b', hswap⟩,
      fun ⟨b', hb'⟩ ↦ ⟨(1, b'), ⟨b', rfl⟩, hb'⟩⟩
  let eSub : {S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q)) //
      ¬ S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
        S.IsSubgroup (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)))} ≃
      {S : SchurRing (Multiplicative (ZMod q) × Multiplicative (ZMod p)) //
        S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod q)) (Multiplicative (ZMod p))) ∧
          ¬ S.IsSubgroup
            (rightFactorSubgroup (Multiplicative (ZMod q)) (Multiplicative (ZMod p)))} :=
    { toFun := fun ⟨S, hnA, hB⟩ ↦ ⟨S.map swap,
        ⟨hmap_HB ▸ (SchurRing.isSubgroup_map_iff swap S _).mpr hB,
         fun hA' ↦ hnA ((SchurRing.isSubgroup_map_iff swap S _).mp (hmap_HA.symm ▸ hA'))⟩⟩
      invFun := fun ⟨S', hA', hnB'⟩ ↦ ⟨S'.map swap.symm,
        ⟨fun hA ↦ by
           have h1 := (SchurRing.isSubgroup_map_iff swap (S'.map swap.symm) _).mpr hA
           rw [SchurRing.map_map_symm, hmap_HA] at h1
           exact hnB' h1,
         by
           have h1 : (S'.map swap.symm).map swap = S' := SchurRing.map_map_symm swap S'
           rw [← SchurRing.isSubgroup_map_iff swap (S'.map swap.symm), h1, hmap_HB]
           exact hA'⟩⟩
      left_inv := fun ⟨S, _, _⟩ ↦ Subtype.ext (SchurRing.map_symm_map swap S)
      right_inv := fun ⟨S', _, _⟩ ↦ Subtype.ext (SchurRing.map_map_symm swap S') }
  rw [Nat.card_congr eSub, natCard_wedge_left hq hp hpq.symm, mul_comm]

private lemma eq_trivial_iff_not_isSubgroups {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q))) :
    (¬ S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
      ¬ S.IsSubgroup (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)))) ↔
      S = SchurRing.trivial (Multiplicative (ZMod p) × Multiplicative (ZMod q)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  constructor
  · rintro ⟨hnA, hnB⟩
    by_contra hntriv
    have _ : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod q)) :=
      Group.isCyclic_prod_iff.mpr
        ⟨inferInstance, inferInstance, by
          rw [natCard_zmodMul p, natCard_zmodMul q]
          exact (Nat.coprime_primes hp hq).mpr hpq⟩
    rcases S.cyclic_classification_of_ne_trivial hntriv with haut | hprod | hwedge
    · exact hnA ((isAutomorphismOrbit_iff_isSubgroups hp hq hpq S).mp haut).1
    · exact hnA ((isAutomorphismOrbit_iff_isSubgroups hp hq hpq S).mp
        (isAutomorphismOrbit_of_isNontrivialDirectProduct_prod_prime hp hq hpq hprod)).1
    · obtain ⟨K, H, hKH, hK_bot, hH_top, hSK, hSH, -⟩ :=
        (SchurRing.isWedgeDecomposable_iff_isSubgroup S).mp hwedge
      rcases subgroup_prod_prime_cases hp hq hpq K with rfl | rfl | rfl | rfl
      · exact hK_bot rfl
      · exact hnA hSK
      · exact hnB hSK
      · exact hH_top (top_unique hKH)
  · rintro rfl
    exact not_isSubgroups_trivial hp hq

private lemma le_natCard_wedge_left {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) :
    schurRingCount p * schurRingCount q ≤
      Nat.card {S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q)) //
        S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
          ¬ S.IsSubgroup
            (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)))} := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  let G := Multiplicative (ZMod p) × Multiplicative (ZMod q)
  let HA := leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let HB := rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  have hmem_wedge : ∀ (S₁ : SchurRing HA) (T₁ : SchurRing (G ⧸ HA)),
      (SchurRing.wedgeProductTrivial HA S₁ T₁).IsSubgroup HA ∧
        ¬ (SchurRing.wedgeProductTrivial HA S₁ T₁).IsSubgroup HB := by
    intro S₁ T₁
    refine ⟨SchurRing.isSubgroup_wedgeProductTrivial HA S₁ T₁, fun hB ↦ ?_⟩
    obtain ⟨a₀, ha₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
    obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod q))
    let R := SchurRing.wedgeProductTrivial HA S₁ T₁
    obtain ⟨C, ⟨hC, hb₀C⟩, _⟩ := R.isPartition_classes.2 (1, b₀)
    have hC_HB : C ⊆ (HB : Set G) :=
      SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hB C hC ⟨(1, b₀), hb₀C, ⟨b₀, rfl⟩⟩
    rcases (SchurRing.mem_wedgeProductTrivial_classes_iff HA S₁ T₁).mp hC with
      ⟨_, _, rfl⟩ | ⟨L, _, _, rfl⟩
    · obtain ⟨⟨x, hxHA⟩, _, hx_eq⟩ := hb₀C
      obtain ⟨a', ha'⟩ := hxHA
      exact hb₀ (Prod.ext_iff.mp (ha'.trans hx_eq)).2.symm
    · have hmul : ((1, b₀) : G) * (a₀, 1) ∈ (QuotientGroup.mk' HA) ⁻¹' L := by
        change QuotientGroup.mk' HA (((1, b₀) : G) * (a₀, 1)) ∈ L
        have ha_one : QuotientGroup.mk' HA (a₀, 1) = 1 :=
          (QuotientGroup.eq_one_iff ((a₀, 1) : G)).mpr ⟨a₀, rfl⟩
        rw [map_mul, ha_one, mul_one]
        exact hb₀C
      obtain ⟨b', hb'⟩ := hC_HB hmul
      exact ha₀ (by simpa using (Prod.ext_iff.mp hb').1.symm)
  let f : SchurRing HA × SchurRing (G ⧸ HA) →
      {S : SchurRing G // S.IsSubgroup HA ∧ ¬ S.IsSubgroup HB} :=
    fun pr ↦ ⟨SchurRing.wedgeProductTrivial HA pr.1 pr.2, hmem_wedge pr.1 pr.2⟩
  have hinj : Function.Injective f := fun ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ hEq ↦ by
    have hR : SchurRing.wedgeProductTrivial HA S₁ T₁ = SchurRing.wedgeProductTrivial HA S₂ T₂ :=
      Subtype.ext_iff.mp hEq
    have hS : S₁ = S₂ := by
      rw [← SchurRing.subring_wedgeProductTrivial HA S₁ T₁,
        ← SchurRing.subring_wedgeProductTrivial HA S₂ T₂]
      congr 1
    have hT : T₁ = T₂ := by
      rw [← SchurRing.quotient_wedgeProductTrivial HA S₁ T₁,
        ← SchurRing.quotient_wedgeProductTrivial HA S₂ T₂]
      congr 1
    exact Prod.ext hS hT
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod,
    natCard_schurRing_eq_of_mulEquiv
      (leftFactorMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).symm,
    natCard_schurRing_eq_of_mulEquiv
      (leftQuotientMulEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))),
    ← schurRingCount_def p, ← schurRingCount_def q] at hle
  exact hle

private lemma le_natCard_wedge_right {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) :
    schurRingCount p * schurRingCount q ≤
      Nat.card {S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q)) //
        ¬ S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
          S.IsSubgroup
            (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)))} := by
  let swap := MulEquiv.prodComm (M := Multiplicative (ZMod p)) (N := Multiplicative (ZMod q))
  have hmap_HA :
      (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).map
          (swap : _ →* _) =
        rightFactorSubgroup (Multiplicative (ZMod q)) (Multiplicative (ZMod p)) := by
    ext ⟨b, a⟩
    simp only [Subgroup.mem_map, leftFactorSubgroup, rightFactorSubgroup, MonoidHom.mem_range]
    exact ⟨fun ⟨_, ⟨a', rfl⟩, hswap⟩ ↦ ⟨a', hswap⟩,
      fun ⟨a', ha'⟩ ↦ ⟨(a', 1), ⟨a', rfl⟩, ha'⟩⟩
  have hmap_HB :
      (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))).map
          (swap : _ →* _) =
        leftFactorSubgroup (Multiplicative (ZMod q)) (Multiplicative (ZMod p)) := by
    ext ⟨b, a⟩
    simp only [Subgroup.mem_map, leftFactorSubgroup, rightFactorSubgroup, MonoidHom.mem_range]
    exact ⟨fun ⟨_, ⟨b', rfl⟩, hswap⟩ ↦ ⟨b', hswap⟩,
      fun ⟨b', hb'⟩ ↦ ⟨(1, b'), ⟨b', rfl⟩, hb'⟩⟩
  let eSub : {S : SchurRing (Multiplicative (ZMod p) × Multiplicative (ZMod q)) //
      ¬ S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))) ∧
        S.IsSubgroup (rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)))} ≃
      {S : SchurRing (Multiplicative (ZMod q) × Multiplicative (ZMod p)) //
        S.IsSubgroup (leftFactorSubgroup (Multiplicative (ZMod q)) (Multiplicative (ZMod p))) ∧
          ¬ S.IsSubgroup
            (rightFactorSubgroup (Multiplicative (ZMod q)) (Multiplicative (ZMod p)))} :=
    { toFun := fun ⟨S, hnA, hB⟩ ↦ ⟨S.map swap,
        ⟨hmap_HB ▸ (SchurRing.isSubgroup_map_iff swap S _).mpr hB,
         fun hA' ↦ hnA ((SchurRing.isSubgroup_map_iff swap S _).mp (hmap_HA.symm ▸ hA'))⟩⟩
      invFun := fun ⟨S', hA', hnB'⟩ ↦ ⟨S'.map swap.symm,
        ⟨fun hA ↦ by
           have h1 := (SchurRing.isSubgroup_map_iff swap (S'.map swap.symm) _).mpr hA
           rw [SchurRing.map_map_symm, hmap_HA] at h1
           exact hnB' h1,
         by
           have h1 : (S'.map swap.symm).map swap = S' := SchurRing.map_map_symm swap S'
           rw [← SchurRing.isSubgroup_map_iff swap (S'.map swap.symm), h1, hmap_HB]
           exact hA'⟩⟩
      left_inv := fun ⟨S, _, _⟩ ↦ Subtype.ext (SchurRing.map_symm_map swap S)
      right_inv := fun ⟨S', _, _⟩ ↦ Subtype.ext (SchurRing.map_map_symm swap S') }
  rw [Nat.card_congr eSub, mul_comm]
  exact le_natCard_wedge_left hq hp

/-- Unconditional lower bound on $\Omega(pq)$ from the four pairwise-disjoint traditional families
(automorphic, left wedge, right wedge, and trivial), proved solely under standard Lean axioms. -/
theorem le_schurRingCount_semiprime_intermediate {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    Nat.card (Subgroup (MulAut (Multiplicative (ZMod (p * q))))) +
      2 * (schurRingCount p * schurRingCount q) + 1 ≤ schurRingCount (p * q) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  let e_crt : Multiplicative (ZMod (p * q)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod q) :=
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder hcop).toAddEquiv).trans
      (multiplicativeProdMulEquiv (ZMod p) (ZMod q))
  let G := Multiplicative (ZMod p) × Multiplicative (ZMod q)
  let HA := leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let HB := rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let P1 : SchurRing G → Prop := fun S ↦ S.IsSubgroup HA ∧ S.IsSubgroup HB
  let P2 : SchurRing G → Prop := fun S ↦ S.IsSubgroup HA ∧ ¬ S.IsSubgroup HB
  let P3 : SchurRing G → Prop := fun S ↦ ¬ S.IsSubgroup HA ∧ S.IsSubgroup HB
  let P4 : SchurRing G → Prop := fun S ↦ ¬ S.IsSubgroup HA ∧ ¬ S.IsSubgroup HB
  have hsplit1 : Nat.card (SchurRing G) =
      Nat.card {S : SchurRing G // S.IsSubgroup HA} +
        Nat.card {S : SchurRing G // ¬ S.IsSubgroup HA} := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun S : SchurRing G ↦ S.IsSubgroup HA)), Nat.card_sum]
  have hsplit2 : Nat.card {S : SchurRing G // S.IsSubgroup HA} =
      Nat.card {S : SchurRing G // P1 S} + Nat.card {S : SchurRing G // P2 S} := by
    rw [← Nat.card_congr
        (Equiv.sumCompl (fun x : {S : SchurRing G // S.IsSubgroup HA} ↦ x.1.IsSubgroup HB)),
      Nat.card_sum]
    have he1 : Nat.card {x : {S : SchurRing G // S.IsSubgroup HA} // x.1.IsSubgroup HB} =
        Nat.card {S : SchurRing G // P1 S} :=
      Nat.card_congr
        { toFun := fun ⟨⟨S, h1⟩, h2⟩ ↦ ⟨S, h1, h2⟩
          invFun := fun ⟨S, h1, h2⟩ ↦ ⟨⟨S, h1⟩, h2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have he2 : Nat.card {x : {S : SchurRing G // S.IsSubgroup HA} // ¬ x.1.IsSubgroup HB} =
        Nat.card {S : SchurRing G // P2 S} :=
      Nat.card_congr
        { toFun := fun ⟨⟨S, h1⟩, h2⟩ ↦ ⟨S, h1, h2⟩
          invFun := fun ⟨S, h1, h2⟩ ↦ ⟨⟨S, h1⟩, h2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [he1, he2]
  have hsplit3 : Nat.card {S : SchurRing G // ¬ S.IsSubgroup HA} =
      Nat.card {S : SchurRing G // P3 S} + Nat.card {S : SchurRing G // P4 S} := by
    rw [← Nat.card_congr
        (Equiv.sumCompl (fun x : {S : SchurRing G // ¬ S.IsSubgroup HA} ↦ x.1.IsSubgroup HB)),
      Nat.card_sum]
    have he3 : Nat.card {x : {S : SchurRing G // ¬ S.IsSubgroup HA} // x.1.IsSubgroup HB} =
        Nat.card {S : SchurRing G // P3 S} :=
      Nat.card_congr
        { toFun := fun ⟨⟨S, h1⟩, h2⟩ ↦ ⟨S, h1, h2⟩
          invFun := fun ⟨S, h1, h2⟩ ↦ ⟨⟨S, h1⟩, h2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have he4 : Nat.card {x : {S : SchurRing G // ¬ S.IsSubgroup HA} // ¬ x.1.IsSubgroup HB} =
        Nat.card {S : SchurRing G // P4 S} :=
      Nat.card_congr
        { toFun := fun ⟨⟨S, h1⟩, h2⟩ ↦ ⟨S, h1, h2⟩
          invFun := fun ⟨S, h1, h2⟩ ↦ ⟨⟨S, h1⟩, h2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [he3, he4]
  have _ : IsCyclic G := Group.isCyclic_prod_iff.mpr
    ⟨inferInstance, inferInstance, by rw [natCard_zmodMul p, natCard_zmodMul q]; exact hcop⟩
  have hc1 : Nat.card (Subgroup (MulAut (Multiplicative (ZMod (p * q))))) ≤
      Nat.card {S : SchurRing G // P1 S} := by
    let g : {S : SchurRing G // S.IsAutomorphismOrbit} → {S : SchurRing G // P1 S} :=
      fun ⟨S, haut⟩ ↦ ⟨S, isSubgroups_of_isAutomorphismOrbit hp hq hpq haut⟩
    have hginj : Function.Injective g := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (Subtype.val : {S : SchurRing G // P1 S} → SchurRing G) h)
    have hle := Nat.card_le_card_of_injective g hginj
    have haut_eq : Nat.card (Subgroup (MulAut G)) =
        Nat.card (Subgroup (MulAut (Multiplicative (ZMod (p * q))))) :=
      Nat.card_congr
        { toFun := fun H ↦ H.map
            (MulAut.congr e_crt.symm : MulAut G →* MulAut (Multiplicative (ZMod (p * q))))
          invFun := fun K ↦ K.map
            (MulAut.congr e_crt : MulAut (Multiplicative (ZMod (p * q))) →* MulAut G)
          left_inv := fun H ↦ by
            ext φ
            simp only [Subgroup.mem_map]
            refine ⟨?_, fun hφ ↦ ⟨MulAut.congr e_crt.symm φ, ⟨φ, hφ, rfl⟩,
              MulEquiv.ext fun x ↦ by simp [MulAut.congr_apply]⟩⟩
            rintro ⟨_, ⟨χ, hχ, rfl⟩, hEq⟩
            have hχ_eq : χ = φ := MulEquiv.ext fun x ↦ by
              simpa [MulAut.congr_apply] using DFunLike.congr_fun hEq x
            rwa [← hχ_eq]
          right_inv := fun K ↦ by
            ext ψ
            simp only [Subgroup.mem_map]
            refine ⟨?_, fun hψ ↦ ⟨MulAut.congr e_crt ψ, ⟨ψ, hψ, rfl⟩,
              MulEquiv.ext fun x ↦ by simp [MulAut.congr_apply]⟩⟩
            rintro ⟨_, ⟨χ, hχ, rfl⟩, hEq⟩
            have hχ_eq : χ = ψ := MulEquiv.ext fun x ↦ by
              simpa [MulAut.congr_apply] using DFunLike.congr_fun hEq x
            rwa [← hχ_eq] }
    rw [natCard_automorphic_of_isCyclic G, haut_eq] at hle
    exact hle
  have hc2 : schurRingCount p * schurRingCount q ≤ Nat.card {S : SchurRing G // P2 S} :=
    le_natCard_wedge_left hp hq
  have hc3 : schurRingCount p * schurRingCount q ≤ Nat.card {S : SchurRing G // P3 S} :=
    le_natCard_wedge_right hp hq
  have hc4 : 1 ≤ Nat.card {S : SchurRing G // P4 S} := by
    have : Nonempty {S : SchurRing G // P4 S} :=
      ⟨⟨SchurRing.trivial G, not_isSubgroups_trivial hp hq⟩⟩
    exact Nat.card_pos
  rw [schurRingCount_def (p * q), natCard_schurRing_eq_of_mulEquiv e_crt,
    hsplit1, hsplit2, hsplit3]
  omega

/-- For distinct primes `p ≠ q`, the number of Schur rings over $\mathcal{Z}_{pq}$ decomposes as
$\Omega(pq) = |\mathcal{L}(\mathrm{Aut}(\mathcal{Z}_{pq}))| + 2 \Omega(p) \Omega(q) + 1$. -/
theorem schurRingCount_semiprime_intermediate {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    schurRingCount (p * q) =
      Nat.card (Subgroup (MulAut (Multiplicative (ZMod (p * q))))) +
        2 * (schurRingCount p * schurRingCount q) + 1 := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  let e_crt : Multiplicative (ZMod (p * q)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod q) :=
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder hcop).toAddEquiv).trans
      (multiplicativeProdMulEquiv (ZMod p) (ZMod q))
  let G := Multiplicative (ZMod p) × Multiplicative (ZMod q)
  let HA := leftFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let HB := rightFactorSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  let P1 : SchurRing G → Prop := fun S ↦ S.IsSubgroup HA ∧ S.IsSubgroup HB
  let P2 : SchurRing G → Prop := fun S ↦ S.IsSubgroup HA ∧ ¬ S.IsSubgroup HB
  let P3 : SchurRing G → Prop := fun S ↦ ¬ S.IsSubgroup HA ∧ S.IsSubgroup HB
  let P4 : SchurRing G → Prop := fun S ↦ ¬ S.IsSubgroup HA ∧ ¬ S.IsSubgroup HB
  have hsplit1 : Nat.card (SchurRing G) =
      Nat.card {S : SchurRing G // S.IsSubgroup HA} +
        Nat.card {S : SchurRing G // ¬ S.IsSubgroup HA} := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun S : SchurRing G ↦ S.IsSubgroup HA)), Nat.card_sum]
  have hsplit2 : Nat.card {S : SchurRing G // S.IsSubgroup HA} =
      Nat.card {S : SchurRing G // P1 S} + Nat.card {S : SchurRing G // P2 S} := by
    rw [← Nat.card_congr
        (Equiv.sumCompl (fun x : {S : SchurRing G // S.IsSubgroup HA} ↦ x.1.IsSubgroup HB)),
      Nat.card_sum]
    have he1 : Nat.card {x : {S : SchurRing G // S.IsSubgroup HA} // x.1.IsSubgroup HB} =
        Nat.card {S : SchurRing G // P1 S} :=
      Nat.card_congr
        { toFun := fun ⟨⟨S, h1⟩, h2⟩ ↦ ⟨S, h1, h2⟩
          invFun := fun ⟨S, h1, h2⟩ ↦ ⟨⟨S, h1⟩, h2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have he2 : Nat.card {x : {S : SchurRing G // S.IsSubgroup HA} // ¬ x.1.IsSubgroup HB} =
        Nat.card {S : SchurRing G // P2 S} :=
      Nat.card_congr
        { toFun := fun ⟨⟨S, h1⟩, h2⟩ ↦ ⟨S, h1, h2⟩
          invFun := fun ⟨S, h1, h2⟩ ↦ ⟨⟨S, h1⟩, h2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [he1, he2]
  have hsplit3 : Nat.card {S : SchurRing G // ¬ S.IsSubgroup HA} =
      Nat.card {S : SchurRing G // P3 S} + Nat.card {S : SchurRing G // P4 S} := by
    rw [← Nat.card_congr
        (Equiv.sumCompl (fun x : {S : SchurRing G // ¬ S.IsSubgroup HA} ↦ x.1.IsSubgroup HB)),
      Nat.card_sum]
    have he3 : Nat.card {x : {S : SchurRing G // ¬ S.IsSubgroup HA} // x.1.IsSubgroup HB} =
        Nat.card {S : SchurRing G // P3 S} :=
      Nat.card_congr
        { toFun := fun ⟨⟨S, h1⟩, h2⟩ ↦ ⟨S, h1, h2⟩
          invFun := fun ⟨S, h1, h2⟩ ↦ ⟨⟨S, h1⟩, h2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have he4 : Nat.card {x : {S : SchurRing G // ¬ S.IsSubgroup HA} // ¬ x.1.IsSubgroup HB} =
        Nat.card {S : SchurRing G // P4 S} :=
      Nat.card_congr
        { toFun := fun ⟨⟨S, h1⟩, h2⟩ ↦ ⟨S, h1, h2⟩
          invFun := fun ⟨S, h1, h2⟩ ↦ ⟨⟨S, h1⟩, h2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [he3, he4]
  have _ : IsCyclic G := Group.isCyclic_prod_iff.mpr
    ⟨inferInstance, inferInstance, by rw [natCard_zmodMul p, natCard_zmodMul q]; exact hcop⟩
  have hc1 : Nat.card {S : SchurRing G // P1 S} =
      Nat.card (Subgroup (MulAut (Multiplicative (ZMod (p * q))))) := by
    have heq : {S : SchurRing G // P1 S} ≃ {S : SchurRing G // S.IsAutomorphismOrbit} :=
      Equiv.subtypeEquivRight fun S ↦ (isAutomorphismOrbit_iff_isSubgroups hp hq hpq S).symm
    have haut_eq : Nat.card (Subgroup (MulAut G)) =
        Nat.card (Subgroup (MulAut (Multiplicative (ZMod (p * q))))) :=
      Nat.card_congr
        { toFun := fun H ↦ H.map
            (MulAut.congr e_crt.symm : MulAut G →* MulAut (Multiplicative (ZMod (p * q))))
          invFun := fun K ↦ K.map
            (MulAut.congr e_crt : MulAut (Multiplicative (ZMod (p * q))) →* MulAut G)
          left_inv := fun H ↦ by
            ext φ
            simp only [Subgroup.mem_map]
            refine ⟨?_, fun hφ ↦ ⟨MulAut.congr e_crt.symm φ, ⟨φ, hφ, rfl⟩,
              MulEquiv.ext fun x ↦ by simp [MulAut.congr_apply]⟩⟩
            rintro ⟨_, ⟨χ, hχ, rfl⟩, hEq⟩
            have hχ_eq : χ = φ := MulEquiv.ext fun x ↦ by
              simpa [MulAut.congr_apply] using DFunLike.congr_fun hEq x
            rwa [← hχ_eq]
          right_inv := fun K ↦ by
            ext ψ
            simp only [Subgroup.mem_map]
            refine ⟨?_, fun hψ ↦ ⟨MulAut.congr e_crt ψ, ⟨ψ, hψ, rfl⟩,
              MulEquiv.ext fun x ↦ by simp [MulAut.congr_apply]⟩⟩
            rintro ⟨_, ⟨χ, hχ, rfl⟩, hEq⟩
            have hχ_eq : χ = ψ := MulEquiv.ext fun x ↦ by
              simpa [MulAut.congr_apply] using DFunLike.congr_fun hEq x
            rwa [← hχ_eq] }
    rw [Nat.card_congr heq, natCard_automorphic_of_isCyclic G, haut_eq]
  have hc2 : Nat.card {S : SchurRing G // P2 S} = schurRingCount p * schurRingCount q :=
    natCard_wedge_left hp hq hpq
  have hc3 : Nat.card {S : SchurRing G // P3 S} = schurRingCount p * schurRingCount q :=
    natCard_wedge_right hp hq hpq
  have hc4 : Nat.card {S : SchurRing G // P4 S} = 1 := by
    have heq : {S : SchurRing G // P4 S} ≃ {S : SchurRing G // S = SchurRing.trivial G} :=
      Equiv.subtypeEquivRight fun S ↦ eq_trivial_iff_not_isSubgroups hp hq hpq S
    rw [Nat.card_congr heq]
    exact Nat.card_unique
  rw [schurRingCount_def (p * q), natCard_schurRing_eq_of_mulEquiv e_crt,
    hsplit1, hsplit2, hsplit3, hc1, hc2, hc3, hc4]
  ring

private lemma card_divisors_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun d _ ↦ (Nat.gcd d a, Nat.gcd d b)) ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdvd, hab_ne⟩ := Nat.mem_divisors.mp hd
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul hab_ne
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha_ne⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb_ne⟩⟩
  · intro d₁ hd₁ d₂ hd₂ hEq
    obtain ⟨hdvd₁, _⟩ := Nat.mem_divisors.mp hd₁
    obtain ⟨hdvd₂, _⟩ := Nat.mem_divisors.mp hd₂
    have h₁ : d₁ = Nat.gcd d₁ a * Nat.gcd d₁ b := by
      rw [← Nat.Coprime.gcd_mul d₁ hcop, Nat.gcd_eq_left hdvd₁]
    have h₂ : d₂ = Nat.gcd d₂ a * Nat.gcd d₂ b := by
      rw [← Nat.Coprime.gcd_mul d₂ hcop, Nat.gcd_eq_left hdvd₂]
    have hg1 : Nat.gcd d₁ a = Nat.gcd d₂ a := (Prod.ext_iff.mp hEq).1
    have hg2 : Nat.gcd d₁ b = Nat.gcd d₂ b := (Prod.ext_iff.mp hEq).2
    rw [h₁, h₂, hg1, hg2]
  · rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨hua, ha_ne⟩ := Nat.mem_divisors.mp hu
    obtain ⟨hvb, hb_ne⟩ := Nat.mem_divisors.mp hv
    refine ⟨u * v, Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hua hvb, mul_ne_zero ha_ne hb_ne⟩,
      Prod.ext ?_ ?_⟩
    · dsimp only
      rw [Nat.Coprime.gcd_mul_right_cancel u (hcop.symm.coprime_dvd_left hvb),
        Nat.gcd_eq_left hua]
    · dsimp only
      rw [mul_comm u v,
        Nat.Coprime.gcd_mul_right_cancel v (hcop.coprime_dvd_left hua),
        Nat.gcd_eq_left hvb]

private lemma card_divisors_prod_prime_pow {n : ℕ} {r k : Fin n → ℕ}
    (hr_inj : Function.Injective r) (hr : ∀ i, (r i).Prime) :
    (∏ i : Fin n, r i ^ k i).divisors.card = ∏ i : Fin n, (k i + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hcop : Nat.Coprime (r 0 ^ k 0) (∏ i : Fin m, r i.succ ^ k i.succ) :=
      Nat.Coprime.prod_right fun i _ ↦
        ((Nat.coprime_primes (hr 0) (hr i.succ)).mpr
          (hr_inj.ne (Fin.succ_ne_zero i).symm)).pow _ _
    rw [card_divisors_mul_of_coprime hcop, Nat.divisors_prime_pow (hr 0) (k 0),
      Finset.card_map, Finset.card_range,
      ih (fun i j hij ↦ Fin.succ_injective _ (hr_inj hij)) (fun i ↦ hr i.succ)]

/-- For distinct primes $p = \prod_{i=1}^n r_i^{k_i} + 1$ and $q = \prod_{i=1}^n r_i^{\ell_i} + 1$
with distinct primes $r_1, \dots, r_n$,
$$\Omega(pq) = \prod_{i=1}^n \sum_{j=0}^{\min(k_i,\ell_i)}
    \phi(r_i^j)(k_i - j + 1)(\ell_i - j + 1) +
  2 \prod_{i=1}^n (k_i + 1)(\ell_i + 1) + 1.$$ -/
theorem schurRingCount_semiprime {n : ℕ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {r k ℓ : Fin n → ℕ} (hr_inj : Function.Injective r)
    (hr : ∀ i, (r i).Prime) (hp_eq : p = (∏ i, r i ^ k i) + 1)
    (hq_eq : q = (∏ i, r i ^ ℓ i) + 1) :
    schurRingCount (p * q) =
      (∏ i : Fin n, ∑ j ∈ Finset.range (min (k i) (ℓ i) + 1),
        Nat.totient (r i ^ j) * (k i - j + 1) * (ℓ i - j + 1)) +
        2 * (∏ i : Fin n, (k i + 1) * (ℓ i + 1)) + 1 := by
  rw [schurRingCount_semiprime_intermediate hp hq hpq,
    natCard_subgroup_mulAut_semiprime hp hq hpq hr_inj hr hp_eq hq_eq,
    schurRingCount_prime p hp, schurRingCount_prime q hq,
    hp_eq, Nat.add_sub_cancel, hq_eq, Nat.add_sub_cancel,
    card_divisors_prod_prime_pow hr_inj hr, card_divisors_prod_prime_pow hr_inj hr,
    Finset.prod_mul_distrib]

end SemiprimeEnumeration

end Papers.arxiv_2005_06373
