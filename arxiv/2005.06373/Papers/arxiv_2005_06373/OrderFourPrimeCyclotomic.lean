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

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Papers.arxiv_2005_06373.OrderFourPrimeSubgroups

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Representation and Diagonal Automorphic Schur Rings of Order $4p$

This module formalizes the cyclotomic representation $\omega : \mathbb{Q}[\mathcal{Z}_n] \to
\mathbb{Q}(\zeta_n)$, the forward cyclotomic subfield criterion for wedge-decomposable Schur rings,
the automorphism-group structure of $\mathcal{Z}_4 \times \mathcal{Z}_p$ ($p$ an odd prime), and
the wedge-indecomposability of diagonal automorphic Schur rings from Section 4 of Keller,
Misseldine, and Sullivan, *Counting Schur Rings over Cyclic Groups of Semi-prime Order*
(`arXiv:2005.06373`).

All results in this module depend only on standard Lean axioms.

## Main declarations

* `cyclotomicChar`, `cyclotomicChar_apply`, `cyclotomicChar_ofAdd_one`,
  `cyclotomicChar_ne_one_of_ne_one`, `cyclotomicRep`, `cyclotomicRep_def`, `cyclotomicRep_single`,
  `cyclotomicRep_of`, `cyclotomicRep_setSum`, `cyclotomicImage`, `cyclotomicImage_def`,
  `cyclotomicImage_le_iff`: cyclotomic representation $\omega : \mathbb{Q}[\mathcal{Z}_n] \to
  \mathbb{Q}(\zeta_n)$ and Schur-ring image subalgebra.
* `cyclotomicRep_setSum_eq_zero_of_isCosetInvariant`,
  `cyclotomicImage_le_adjoin_of_isCosetInvariant`,
  `exists_dvd_lt_cyclotomicImage_le_of_isWedgeDecomposable`: forward cyclotomic subfield criterion
  for wedge-decomposable Schur rings.
* `crt4pEquiv`, `crt4pEquiv_apply`, `IsDiagonalAutSubgroup`, `isDiagonalAutSubgroup_iff`,
  `coprime_four_prime`, `eq_one_of_pow_four_pow_prime`, `mulAut4p_preserves_factors`,
  `exists_mulAutProdHom_eq`, `mulAutProdHom_injective`, `mulAut_zmod4_cases`,
  `subgroup_mulAut_zmod4_cases`, `autConjEquiv`, `map_automorphic_eq`: automorphism-group
  structure and conjugation equivalences for $\mathcal{Z}_4 \times \mathcal{Z}_p$.
* `cyclotomicRep_automorphic_not_le_subfield`, `isWedgeIndecomposable_automorphic_of_isDiagonal`:
  every diagonal automorphic Schur ring over $\mathcal{Z}_4 \times \mathcal{Z}_p$ is
  wedge-indecomposable.
* `isCosetInvariant_zmod4Wedge_prod`, `isWedgeDecomposable_zmod4Wedge_prod`,
  `cyclotomicRep_zmod4Wedge_prod_eq_zero_of_not_subset`, `cyclotomicImage_zmod4Wedge_prod_le`:
  wedge-decomposability and cyclotomic image bounds for $\mathcal{Z}_4^\pm \times \mathfrak{S}'$.

## Source correspondence

* `main.tex` (`arXiv:2005.06373`):
  - Section 4 (`\label{sec:4p}`, lines 314--321): cyclotomic representation $\omega$, forward
    cyclotomic criterion for wedge-decomposability, and wedge-indecomposability of diagonal
    automorphic Schur rings over $\mathcal{Z}_4 \times \mathcal{Z}_p$.

## Formalization Notes

* In Section 4 (`main.tex` line 317), the cited criterion for an automorphic Schur ring over
  $\mathcal{Z}_n$ ($n$ composite) is stated as a biconditional ("wedge-decomposable if and only if
  $\omega(\mathfrak{S}) \le \mathbb{Q}(\zeta_d)$ for some proper divisor $d \mid n$"). This
  module proves the unconditional forward implication
  `exists_dvd_lt_cyclotomicImage_le_of_isWedgeDecomposable`, which is the only direction used in
  the proof of Theorem 1.6; the converse counterexample at $n = 12$ is proved in
  `Papers.arxiv_2005_06373.OrderFourPrime`.
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (setSum setSum_def mulAutProdHom
  mulAutProdHom_apply subgroupAutProd mem_subgroupAutProd_iff)

private local instance (n : ℕ) [n.AtLeastTwo] : Nontrivial (ZMod n) :=
  ZMod.nontrivial_iff.mpr (Nat.ne_of_gt Nat.AtLeastTwo.one_lt)

/-- Scoped cyclotomic-extension instance on `CyclotomicField n ℚ` compatible with the canonical
`DivisionRing.toRatAlgebra` instance on `ℚ`-algebras. -/
scoped instance instIsCyclotomicExtensionRat (n : ℕ) :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := by
  have h : CyclotomicField.algebra n ℚ = DivisionRing.toRatAlgebra :=
    Subsingleton.elim _ _
  exact h ▸ CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero n ℚ

section CyclotomicRepresentation

private lemma zeta_pow_mod (n m : ℕ) [NeZero n] :
    (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ (m % n) =
      (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ m := by
  have hpow : (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ n = 1 :=
    IsCyclotomicExtension.zeta_pow n ℚ (CyclotomicField n ℚ)
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hpow, one_pow, one_mul]

/-- The canonical character $\mathcal{Z}_n \to \mathbb{Q}(\zeta_n)^\times$ sending the generator
`Multiplicative.ofAdd (1 : ZMod n)` to `IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)`. -/
noncomputable def cyclotomicChar (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) →* CyclotomicField n ℚ where
  toFun g := (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ g.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    change (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ (x.toAdd + y.toAdd).val = _
    rw [ZMod.val_add, zeta_pow_mod, pow_add]

@[simp]
theorem cyclotomicChar_apply (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n)) :
    cyclotomicChar n g = (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ g.toAdd.val :=
  (rfl)

/-- Evaluating `cyclotomicChar n` at the canonical generator yields the primitive `n`-th root
`IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)`. -/
theorem cyclotomicChar_ofAdd_one (n : ℕ) [NeZero n] :
    cyclotomicChar n (Multiplicative.ofAdd (1 : ZMod n)) =
      IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ) := by
  rw [cyclotomicChar_apply, toAdd_ofAdd]
  by_cases hn : n = 1
  · subst hn
    have h1 : (IsCyclotomicExtension.zeta 1 ℚ (CyclotomicField 1 ℚ)) ^ 1 = 1 :=
      IsCyclotomicExtension.zeta_pow 1 ℚ (CyclotomicField 1 ℚ)
    rw [pow_one] at h1
    simp [h1]
  · have : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
    rw [ZMod.val_one, pow_one]

/-- The canonical cyclotomic character sends every nontrivial element of $\mathcal{Z}_n$ to a
value distinct from `1`. -/
theorem cyclotomicChar_ne_one_of_ne_one {n : ℕ} [NeZero n]
    {g : Multiplicative (ZMod n)} (hg : g ≠ 1) : cyclotomicChar n g ≠ 1 := by
  rw [cyclotomicChar_apply]
  have hne : g.toAdd.val ≠ 0 := fun h0 ↦ hg <| by
    have : g.toAdd = 0 := (ZMod.val_eq_zero g.toAdd).mp h0
    exact (toAdd_eq_zero.mp this)
  exact (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).pow_ne_one_of_pos_of_lt
    hne (ZMod.val_lt g.toAdd)

/-- The cyclotomic algebra representation $\omega : \mathbb{Q}[\mathcal{Z}_n] \to
\mathbb{Q}(\zeta_n)$ induced by `cyclotomicChar n`. -/
noncomputable def cyclotomicRep (n : ℕ) [NeZero n] :
    MonoidAlgebra ℚ (Multiplicative (ZMod n)) →ₐ[ℚ] CyclotomicField n ℚ :=
  MonoidAlgebra.lift ℚ (CyclotomicField n ℚ) (Multiplicative (ZMod n)) (cyclotomicChar n)

/-- Definitional formula for `cyclotomicRep`. -/
theorem cyclotomicRep_def (n : ℕ) [NeZero n] :
    cyclotomicRep n =
      MonoidAlgebra.lift ℚ (CyclotomicField n ℚ) (Multiplicative (ZMod n)) (cyclotomicChar n) :=
  (rfl)

@[simp]
theorem cyclotomicRep_single (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n)) (r : ℚ) :
    cyclotomicRep n (MonoidAlgebra.single g r) =
      algebraMap ℚ (CyclotomicField n ℚ) r *
        (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ g.toAdd.val := by
  rw [cyclotomicRep_def, MonoidAlgebra.lift_single, Algebra.smul_def, cyclotomicChar_apply]

theorem cyclotomicRep_of (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n)) :
    cyclotomicRep n (MonoidAlgebra.of ℚ (Multiplicative (ZMod n)) g) =
      (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ g.toAdd.val := by
  rw [MonoidAlgebra.of_apply, cyclotomicRep_single, map_one, one_mul]

@[simp]
theorem cyclotomicRep_setSum (n : ℕ) [NeZero n] (C : Set (Multiplicative (ZMod n))) :
    cyclotomicRep n (setSum ℚ C) =
      ∑ g ∈ (Set.toFinite C).toFinset,
        (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ g.toAdd.val := by
  let _ : Fintype C := Fintype.ofFinite C
  rw [setSum_def, map_sum]
  refine Finset.sum_congr (by ext g; simp) fun g _ ↦ cyclotomicRep_of n g

/-- The image $\omega(\mathfrak{S}) \le \mathbb{Q}(\zeta_n)$ of a Schur ring `S` over
`Multiplicative (ZMod n)` under the cyclotomic representation `cyclotomicRep n`. -/
noncomputable def cyclotomicImage {n : ℕ} [NeZero n]
    (S : SchurRing (Multiplicative (ZMod n))) : Subalgebra ℚ (CyclotomicField n ℚ) :=
  Algebra.adjoin ℚ ((fun C ↦ cyclotomicRep n (setSum ℚ C)) '' S.classes)

/-- Definitional formula for `cyclotomicImage`. -/
theorem cyclotomicImage_def {n : ℕ} [NeZero n] (S : SchurRing (Multiplicative (ZMod n))) :
    cyclotomicImage S =
      Algebra.adjoin ℚ ((fun C ↦ cyclotomicRep n (setSum ℚ C)) '' S.classes) :=
  (rfl)

/-- A subalgebra contains `cyclotomicImage S` if and only if it contains the image of every
`S`-class sum under `cyclotomicRep n`. -/
theorem cyclotomicImage_le_iff {n : ℕ} [NeZero n] (S : SchurRing (Multiplicative (ZMod n)))
    (A : Subalgebra ℚ (CyclotomicField n ℚ)) :
    cyclotomicImage S ≤ A ↔ ∀ C ∈ S.classes, cyclotomicRep n (setSum ℚ C) ∈ A := by
  rw [cyclotomicImage_def, Algebra.adjoin_le_iff]
  exact ⟨fun h C hC ↦ h ⟨C, hC, rfl⟩, fun h _ ⟨C, hC, hEq⟩ ↦ hEq ▸ h C hC⟩

/-- If a Schur ring `S` over $\mathcal{Z}_n$ is coset-invariant on `(K, M)` with `K ≠ ⊥`, then
`cyclotomicRep n` annihilates every `S`-class sum not contained in `M`. -/
theorem cyclotomicRep_setSum_eq_zero_of_isCosetInvariant {n : ℕ} [NeZero n]
    {S : SchurRing (Multiplicative (ZMod n))} {K M : Subgroup (Multiplicative (ZMod n))}
    (hK : K ≠ ⊥) (hci : IsCosetInvariant S K M)
    {C : Set (Multiplicative (ZMod n))} (hC : C ∈ S.classes) (hnot : ¬ C ⊆ (M : Set _)) :
    cyclotomicRep n (setSum ℚ C) = 0 := by
  obtain ⟨k₀, hk₀K, hk₀1⟩ : ∃ k₀ ∈ K, k₀ ≠ 1 := by
    by_contra hall; push Not at hall
    exact hK (le_antisymm (fun k hk ↦ Subgroup.mem_bot.mpr (hall k hk)) bot_le)
  have hshift : cyclotomicChar n k₀ * cyclotomicRep n (setSum ℚ C) =
      cyclotomicRep n (setSum ℚ C) := by
    rw [cyclotomicRep_setSum, Finset.mul_sum]
    refine Finset.sum_bij (fun g _ ↦ g * k₀)
      (fun g hg ↦ (Set.toFinite C).mem_toFinset.mpr
        (hci.mul_mem hC hnot ((Set.toFinite C).mem_toFinset.mp hg) hk₀K))
      (fun g₁ _ g₂ _ h ↦ mul_right_cancel h)
      (fun g hg ↦ ⟨g * k₀⁻¹, (Set.toFinite C).mem_toFinset.mpr
        (hci.mul_mem hC hnot ((Set.toFinite C).mem_toFinset.mp hg) (K.inv_mem hk₀K)), by simp⟩)
      (fun g _ ↦ by
        change cyclotomicChar n k₀ * cyclotomicChar n g = cyclotomicChar n (g * k₀)
        rw [map_mul, mul_comm])
  have hmul : (cyclotomicChar n k₀ - 1) * cyclotomicRep n (setSum ℚ C) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left
    (sub_ne_zero.mpr (cyclotomicChar_ne_one_of_ne_one hk₀1))

/-- If a Schur ring `S` over $\mathcal{Z}_n$ is coset-invariant on `(K, M)` with `K ≠ ⊥`, then
`cyclotomicImage S` lies inside the subalgebra generated by $\zeta_n^{n / |M|}$. -/
theorem cyclotomicImage_le_adjoin_of_isCosetInvariant {n : ℕ} [NeZero n]
    {S : SchurRing (Multiplicative (ZMod n))} {K M : Subgroup (Multiplicative (ZMod n))}
    (hK : K ≠ ⊥) (hci : IsCosetInvariant S K M) :
    cyclotomicImage S ≤
      Algebra.adjoin ℚ
        {(IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ (n / Nat.card M)} := by
  let ζ := IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)
  let d := Nat.card M
  have hd_dvd : d ∣ n := by
    have h := M.card_subgroup_dvd_card
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  have hd_pos : 0 < d := Nat.card_pos
  rw [cyclotomicImage_le_iff]
  intro C hC
  by_cases hsub : C ⊆ (M : Set _)
  · rw [cyclotomicRep_setSum]
    refine Subalgebra.sum_mem _ fun g hg ↦ ?_
    have hgM : g ∈ M := hsub ((Set.toFinite C).mem_toFinset.mp hg)
    have hpow : g ^ d = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨g, hgM⟩ : M)))
    have hnsmul : d • g.toAdd = 0 := by
      have h1 : (g ^ d).toAdd = 0 := by rw [hpow]; rfl
      simpa [toAdd_pow] using h1
    have hmul_zero : ((d * g.toAdd.val : ℕ) : ZMod n) = 0 := by
      simpa [nsmul_eq_mul] using hnsmul
    have hndvd : n ∣ d * g.toAdd.val := (ZMod.natCast_eq_zero_iff _ _).mp hmul_zero
    have hqdvd : n / d ∣ g.toAdd.val := by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hndvd' : d * (n / d) ∣ d * g.toAdd.val := (dvd_of_eq hmul).trans hndvd
      exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hndvd'
    obtain ⟨t, ht⟩ := hqdvd
    rw [ht, pow_mul]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) t
  · rw [cyclotomicRep_setSum_eq_zero_of_isCosetInvariant hK hci hC hsub]
    exact Subalgebra.zero_mem _

/-- Every wedge-decomposable Schur ring `S` over $\mathcal{Z}_n$ maps under `cyclotomicRep n`
into the proper cyclotomic subalgebra $\mathbb{Q}(\zeta_n^{n/d})$ for some proper divisor
`d ∣ n` with `d < n`. -/
theorem exists_dvd_lt_cyclotomicImage_le_of_isWedgeDecomposable {n : ℕ} [NeZero n]
    {S : SchurRing (Multiplicative (ZMod n))} (hS : S.IsWedgeDecomposable) :
    ∃ d : ℕ, d ∣ n ∧ d < n ∧
      cyclotomicImage S ≤
        Algebra.adjoin ℚ
          {(IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^ (n / d)} := by
  obtain ⟨K, M, _, hK, hM, hci⟩ := (isWedgeDecomposable_iff_exists_isCosetInvariant S).mp hS
  have hcardG : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hd_dvd : Nat.card M ∣ n := by
    have h := M.card_subgroup_dvd_card
    rwa [hcardG] at h
  have hd_lt : Nat.card M < n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos n) hd_dvd) fun heq ↦ ?_
    exact hM (Subgroup.eq_top_of_card_eq M (heq.trans hcardG.symm))
  exact ⟨Nat.card M, hd_dvd, hd_lt, cyclotomicImage_le_adjoin_of_isCosetInvariant hK hci⟩

private noncomputable def mulAutEquivCyclotomicGal (n : ℕ) [NeZero n] :
    MulAut (Multiplicative (ZMod n)) ≃* (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) :=
  (MulAutMultiplicative (ZMod n)).trans <|
    (ZMod.AddAutEquivUnits n).toMultiplicative.trans <|
      (IsCyclotomicExtension.autEquivPow (CyclotomicField n ℚ)
        (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm

private lemma mulAutEquivCyclotomicGal_cyclotomicChar (n : ℕ) [NeZero n]
    (φ : MulAut (Multiplicative (ZMod n))) (g : Multiplicative (ZMod n)) :
    mulAutEquivCyclotomicGal n φ (cyclotomicChar n g) = cyclotomicChar n (φ g) := by
  let u : (ZMod n)ˣ :=
    (ZMod.AddAutEquivUnits n).toMultiplicative (MulAutMultiplicative (ZMod n) φ)
  have hmul : (φ g).toAdd = (u : ZMod n) * g.toAdd := by
    have hdef : (u : ZMod n) = (φ (Multiplicative.ofAdd (1 : ZMod n))).toAdd := rfl
    rw [hdef, mul_comm, ← ZMod.intCast_zmod_cast g.toAdd, ← zsmul_eq_mul]
    have hpow : g = (Multiplicative.ofAdd (1 : ZMod n)) ^ (ZMod.cast g.toAdd : ℤ) := by
      rw [← ofAdd_zsmul, zsmul_one, ZMod.intCast_zmod_cast]; rfl
    conv_lhs => rw [hpow, map_zpow, toAdd_zpow]
  rw [cyclotomicChar_apply, cyclotomicChar_apply, map_pow]
  change ((IsCyclotomicExtension.autEquivPow (CyclotomicField n ℚ)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm u
      (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ))) ^ g.toAdd.val = _
  rw [IsCyclotomicExtension.autEquivPow_symm_apply_zeta, ← pow_mul, ← zeta_pow_mod,
    ← ZMod.val_mul, ← hmul]

private lemma cyclotomicRep_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (cyclotomicRep n) := by
  have htop : (cyclotomicRep n).range = ⊤ := by
    refine top_unique ?_
    rw [← IsCyclotomicExtension.adjoin_primitive_root_eq_top
      (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ))]
    refine Algebra.adjoin_le fun x hx ↦ ?_
    rw [Set.mem_singleton_iff.mp hx]
    refine ⟨MonoidAlgebra.of ℚ (Multiplicative (ZMod n)) (Multiplicative.ofAdd (1 : ZMod n)), ?_⟩
    change cyclotomicRep n _ = _
    rw [cyclotomicRep_of, ← cyclotomicChar_apply, cyclotomicChar_ofAdd_one]
  intro z
  have hz : z ∈ (cyclotomicRep n).range := htop.symm ▸ Algebra.mem_top
  exact hz

private lemma cyclotomicImage_automorphic_eq_fixedField (n : ℕ) [NeZero n]
    (H : Subgroup (MulAut (Multiplicative (ZMod n)))) :
    cyclotomicImage (SchurRing.automorphic H) =
      (IntermediateField.fixedField
        (H.map (mulAutEquivCyclotomicGal n).toMonoidHom)).toSubalgebra := by
  classical
  let G_H := H.map (mulAutEquivCyclotomicGal n).toMonoidHom
  refine le_antisymm ?_ ?_
  · rw [cyclotomicImage_le_iff]
    rintro C hC
    rw [SchurRing.automorphic_classes] at hC
    obtain ⟨g₀, rfl⟩ := hC
    change _ ∈ IntermediateField.fixedField G_H
    rw [IntermediateField.mem_fixedField_iff]
    rintro σ ⟨φ, hφH, rfl⟩
    rw [cyclotomicRep_setSum, map_sum]
    refine Finset.sum_bij (fun g _ ↦ φ g)
      (fun g hg ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
      (fun y hy ↦ ?_) (fun g _ ↦ mulAutEquivCyclotomicGal_cyclotomicChar n φ g)
    · obtain ⟨ψ, hψH, rfl⟩ := (Set.toFinite _).mem_toFinset.mp hg
      exact (Set.toFinite _).mem_toFinset.mpr ⟨φ * ψ, H.mul_mem hφH hψH, rfl⟩
    · obtain ⟨ψ, hψH, rfl⟩ := (Set.toFinite _).mem_toFinset.mp hy
      exact ⟨φ⁻¹ (ψ g₀), (Set.toFinite _).mem_toFinset.mpr
        ⟨φ⁻¹ * ψ, H.mul_mem (H.inv_mem hφH) hψH, rfl⟩, by simp⟩
  · intro z hz
    change z ∈ IntermediateField.fixedField G_H at hz
    rw [IntermediateField.mem_fixedField_iff] at hz
    obtain ⟨x, rfl⟩ := cyclotomicRep_surjective n z
    let _ : Fintype H := Fintype.ofFinite H
    have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
    have hcard_ne : (Fintype.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hsum_eq : algebraMap ℚ (CyclotomicField n ℚ) (Fintype.card H : ℚ) *
        cyclotomicRep n x =
        ∑ φ : H, mulAutEquivCyclotomicGal n φ.1 (cyclotomicRep n x) := by
      have hconst : ∀ φ : H, mulAutEquivCyclotomicGal n φ.1 (cyclotomicRep n x) =
          cyclotomicRep n x := fun φ ↦ hz _ ⟨φ.1, φ.2, rfl⟩
      rw [Finset.sum_congr rfl fun φ _ ↦ hconst φ, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, map_natCast]
    have hx_decomp :
        x = ∑ g : Multiplicative (ZMod n), MonoidAlgebra.single g (x.coeff g) := by
      conv_lhs =>
        rw [← MonoidAlgebra.sum_coeff_single x,
          Finsupp.sum_fintype _ _ (fun g ↦ MonoidAlgebra.single_zero g)]
    have hterm : ∀ g : Multiplicative (ZMod n),
        (∑ φ : H, cyclotomicChar n (φ.1 g)) ∈ cyclotomicImage (SchurRing.automorphic H) := by
      intro g
      let C : Set (Multiplicative (ZMod n)) := {y | ∃ φ ∈ H, φ g = y}
      have hC_mem : C ∈ (SchurRing.automorphic H).classes := by
        rw [SchurRing.automorphic_classes]; exact ⟨g, rfl⟩
      let m := (Finset.univ.filter (fun ψ : H ↦ ψ.1 g = g)).card
      have hfib : ∀ y ∈ (Set.toFinite C).toFinset,
          (Finset.univ.filter (fun φ : H ↦ φ.1 g = y)).card = m := by
        intro y hy
        obtain ⟨φ₀, hφ₀H, rfl⟩ := (Set.toFinite C).mem_toFinset.mp hy
        refine Finset.card_bij (fun φ _ ↦ (⟨φ₀⁻¹, H.inv_mem hφ₀H⟩ : H) * φ)
          (fun φ hφ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
            change φ₀⁻¹ (φ.1 g) = g; rw [hφ]; simp)
          (fun φ₁ _ φ₂ _ h ↦ mul_left_cancel h)
          (fun ψ hψ ↦ ⟨⟨φ₀, hφ₀H⟩ * ψ, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
            change φ₀ (ψ.1 g) = φ₀ g; rw [hψ], by simp [← mul_assoc]⟩)
      have hsum_orb : (∑ φ : H, cyclotomicChar n (φ.1 g)) =
          algebraMap ℚ (CyclotomicField n ℚ) (m : ℚ) *
            cyclotomicRep n (setSum ℚ C) := by
        rw [cyclotomicRep_setSum, Finset.mul_sum,
          ← Finset.sum_fiberwise_of_maps_to (t := (Set.toFinite C).toFinset)
            (g := fun φ : H ↦ φ.1 g)
            (fun φ _ ↦ (Set.toFinite C).mem_toFinset.mpr ⟨φ.1, φ.2, rfl⟩)]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hEq : (∑ φ ∈ Finset.univ.filter (fun φ : H ↦ φ.1 g = y),
              cyclotomicChar n (φ.1 g)) =
            ∑ _ ∈ Finset.univ.filter (fun φ : H ↦ φ.1 g = y), cyclotomicChar n y :=
          Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]
        rw [hEq, Finset.sum_const, nsmul_eq_mul, hfib y hy, map_natCast, cyclotomicChar_apply]
      have hmemC :
          cyclotomicRep n (setSum ℚ C) ∈ cyclotomicImage (SchurRing.automorphic H) := by
        rw [cyclotomicImage_def]
        exact Algebra.subset_adjoin ⟨C, hC_mem, rfl⟩
      rw [hsum_orb]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hmemC
    have hsmul_mem : algebraMap ℚ (CyclotomicField n ℚ) (Fintype.card H : ℚ) *
        cyclotomicRep n x ∈ cyclotomicImage (SchurRing.automorphic H) := by
      rw [hsum_eq]
      have hrep : ∀ φ : H, mulAutEquivCyclotomicGal n φ.1 (cyclotomicRep n x) =
          ∑ g : Multiplicative (ZMod n),
            algebraMap ℚ (CyclotomicField n ℚ) (x.coeff g) * cyclotomicChar n (φ.1 g) :=
        fun φ ↦ by
          conv_lhs => rw [hx_decomp, map_sum, map_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [cyclotomicRep_single, map_mul, AlgEquiv.commutes, ← cyclotomicChar_apply,
            mulAutEquivCyclotomicGal_cyclotomicChar]
      simp_rw [hrep]
      rw [Finset.sum_comm]
      refine Subalgebra.sum_mem _ fun g _ ↦ ?_
      rw [← Finset.mul_sum]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hterm g)
    have hinv : algebraMap ℚ (CyclotomicField n ℚ) (Fintype.card H : ℚ)⁻¹ *
        (algebraMap ℚ (CyclotomicField n ℚ) (Fintype.card H : ℚ) * cyclotomicRep n x) =
        cyclotomicRep n x := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcard_ne, map_one, one_mul]
    rw [← hinv]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hsmul_mem

end CyclotomicRepresentation

section FourPrimeAutomorphismsAndDiagonal

private abbrev G4p (p : ℕ) := Multiplicative (ZMod 4) × Multiplicative (ZMod p)

private lemma natCard_zmodMul (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Every odd prime `p` is coprime to `4`. -/
theorem coprime_four_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Nat.Coprime 4 p :=
  ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left 2

private def multiplicativeProdEquiv (A B : Type*) [Add A] [Add B] :
    Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B where
  toFun x := (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
    Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The canonical Chinese Remainder Theorem isomorphism
$\mathcal{Z}_{4p} \simeq^* \mathcal{Z}_4 \times \mathcal{Z}_p$ for an odd prime `p`. -/
def crt4pEquiv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Multiplicative (ZMod (4 * p)) ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod p) :=
  (AddEquiv.toMultiplicative (ZMod.chineseRemainder (coprime_four_prime hp hp2)).toAddEquiv).trans
    (multiplicativeProdEquiv (ZMod 4) (ZMod p))

@[simp]
theorem crt4pEquiv_apply {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (x : Multiplicative (ZMod (4 * p))) :
    crt4pEquiv hp hp2 x =
      (Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 4 p) (ZMod 4) x.toAdd),
        Multiplicative.ofAdd (ZMod.castHom (dvd_mul_left p 4) (ZMod p) x.toAdd)) := by
  refine Prod.ext ?_ ?_
  · change Multiplicative.ofAdd
      ((ZMod.chineseRemainder (coprime_four_prime hp hp2) x.toAdd).1) = _
    simp only [ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk, ZMod.castHom_apply,
      Prod.fst_zmod_cast]
  · change Multiplicative.ofAdd
      ((ZMod.chineseRemainder (coprime_four_prime hp hp2) x.toAdd).2) = _
    simp only [ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk, ZMod.castHom_apply,
      Prod.snd_zmod_cast]

/-- A subgroup of $\mathrm{Aut}(\mathcal{Z}_4 \times \mathcal{Z}_p)$ is **diagonal** if it is
not a direct product of a subgroup of $\mathrm{Aut}(\mathcal{Z}_4)$ and a subgroup of
$\mathrm{Aut}(\mathcal{Z}_p)$. -/
def IsDiagonalAutSubgroup {p : ℕ}
    (H : Subgroup (MulAut (Multiplicative (ZMod 4) × Multiplicative (ZMod p)))) : Prop :=
  ∀ (H₄ : Subgroup (MulAut (Multiplicative (ZMod 4))))
    (Hp : Subgroup (MulAut (Multiplicative (ZMod p)))),
    H ≠ subgroupAutProd H₄ Hp

/-- Characterization of `IsDiagonalAutSubgroup`. -/
theorem isDiagonalAutSubgroup_iff {p : ℕ}
    (H : Subgroup (MulAut (Multiplicative (ZMod 4) × Multiplicative (ZMod p)))) :
    IsDiagonalAutSubgroup H ↔
      ∀ (H₄ : Subgroup (MulAut (Multiplicative (ZMod 4))))
        (Hp : Subgroup (MulAut (Multiplicative (ZMod p)))),
        H ≠ subgroupAutProd H₄ Hp :=
  Iff.rfl

/-- An element of a group killed by both `4`-th and `p`-th powers (for an odd prime `p`) is `1`. -/
theorem eq_one_of_pow_four_pow_prime {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {x : G} (hx4 : x ^ 4 = 1) (hxp : x ^ p = 1) : x = 1 := by
  have hcop := coprime_four_prime hp hp2
  have hd4 : orderOf x ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hx4
  have hdp : orderOf x ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hxp
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd4 hdp))

/-- Every automorphism of $\mathcal{Z}_4 \times \mathcal{Z}_p$ (`p` an odd prime) preserves the
two coprime direct factors. -/
theorem mulAut4p_preserves_factors {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : MulAut (Multiplicative (ZMod 4) × Multiplicative (ZMod p))) :
    (∀ a : Multiplicative (ZMod 4), (φ (a, 1)).2 = 1) ∧
      (∀ b : Multiplicative (ZMod p), (φ (1, b)).1 = 1) := by
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · have ha4 : a ^ 4 = 1 := by
      have h0 : a ^ Nat.card (Multiplicative (ZMod 4)) = 1 := pow_card_eq_one'
      rwa [natCard_zmodMul 4] at h0
    have h4 : (φ (a, 1)).2 ^ 4 = 1 := by
      have h := congrArg (fun x : G4p p ↦ x.2) (map_pow φ (a, 1) 4)
      have ha1 : (a, (1 : Multiplicative (ZMod p))) ^ 4 = 1 := Prod.ext ha4 (one_pow 4)
      rw [ha1, map_one] at h; exact h.symm
    have hp' : (φ (a, 1)).2 ^ p = 1 := by
      have h0 : (φ (a, 1)).2 ^ Nat.card (Multiplicative (ZMod p)) = 1 := pow_card_eq_one'
      rwa [natCard_zmodMul p] at h0
    exact eq_one_of_pow_four_pow_prime hp hp2 h4 hp'
  · have hbp : b ^ p = 1 := by
      have h0 : b ^ Nat.card (Multiplicative (ZMod p)) = 1 := pow_card_eq_one'
      rwa [natCard_zmodMul p] at h0
    have hp' : (φ (1, b)).1 ^ p = 1 := by
      have h := congrArg (fun x : G4p p ↦ x.1) (map_pow φ (1, b) p)
      have hb1 : ((1 : Multiplicative (ZMod 4)), b) ^ p = 1 := Prod.ext (one_pow p) hbp
      rw [hb1, map_one] at h; exact h.symm
    have h4 : (φ (1, b)).1 ^ 4 = 1 := by
      have h0 : (φ (1, b)).1 ^ Nat.card (Multiplicative (ZMod 4)) = 1 := pow_card_eq_one'
      rwa [natCard_zmodMul 4] at h0
    exact eq_one_of_pow_four_pow_prime hp hp2 h4 hp'

/-- Every automorphism of $\mathcal{Z}_4 \times \mathcal{Z}_p$ (`p` an odd prime) splits as a
product of automorphisms of the two factors via `mulAutProdHom`. -/
theorem exists_mulAutProdHom_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : MulAut (Multiplicative (ZMod 4) × Multiplicative (ZMod p))) :
    ∃ (φ₄ : MulAut (Multiplicative (ZMod 4))) (φp : MulAut (Multiplicative (ZMod p))),
      mulAutProdHom (φ₄, φp) = φ := by
  have hpres := mulAut4p_preserves_factors hp hp2 φ
  have hpres_inv := mulAut4p_preserves_factors hp hp2 φ⁻¹
  let φ₄ : MulAut (Multiplicative (ZMod 4)) :=
    { toFun := fun a ↦ (φ (a, 1)).1
      invFun := fun a ↦ (φ⁻¹ (a, 1)).1
      left_inv := fun a ↦ by
        have h : φ (a, 1) = ((φ (a, 1)).1, 1) := Prod.ext rfl (hpres.1 a)
        calc (φ⁻¹ ((φ (a, 1)).1, 1)).1 = (φ⁻¹ (φ (a, 1))).1 := by rw [← h]
          _ = a := by simp
      right_inv := fun a ↦ by
        have h : φ⁻¹ (a, 1) = ((φ⁻¹ (a, 1)).1, 1) := Prod.ext rfl (hpres_inv.1 a)
        calc (φ ((φ⁻¹ (a, 1)).1, 1)).1 = (φ (φ⁻¹ (a, 1))).1 := by rw [← h]
          _ = a := by simp
      map_mul' := fun a₁ a₂ ↦ by
        have hm : (a₁ * a₂, (1 : Multiplicative (ZMod p))) = (a₁, 1) * (a₂, 1) :=
          Prod.ext rfl (mul_one 1).symm
        rw [hm, map_mul]; rfl }
  let φp : MulAut (Multiplicative (ZMod p)) :=
    { toFun := fun b ↦ (φ (1, b)).2
      invFun := fun b ↦ (φ⁻¹ (1, b)).2
      left_inv := fun b ↦ by
        have h : φ (1, b) = (1, (φ (1, b)).2) := Prod.ext (hpres.2 b) rfl
        calc (φ⁻¹ (1, (φ (1, b)).2)).2 = (φ⁻¹ (φ (1, b))).2 := by rw [← h]
          _ = b := by simp
      right_inv := fun b ↦ by
        have h : φ⁻¹ (1, b) = (1, (φ⁻¹ (1, b)).2) := Prod.ext (hpres_inv.2 b) rfl
        calc (φ (1, (φ⁻¹ (1, b)).2)).2 = (φ (φ⁻¹ (1, b))).2 := by rw [← h]
          _ = b := by simp
      map_mul' := fun b₁ b₂ ↦ by
        have hm : ((1 : Multiplicative (ZMod 4)), b₁ * b₂) = (1, b₁) * (1, b₂) :=
          Prod.ext (mul_one 1).symm rfl
        rw [hm, map_mul]; rfl }
  refine ⟨φ₄, φp, MulEquiv.ext fun ⟨a, b⟩ ↦ ?_⟩
  have hmul : (a, b) = (a, 1) * (1, b) := Prod.ext (mul_one a).symm (one_mul b).symm
  rw [mulAutProdHom_apply]
  refine Prod.ext ?_ ?_
  · calc (φ (a, 1)).1 = (φ (a, 1)).1 * (φ (1, b)).1 := by rw [hpres.2 b, mul_one]
      _ = (φ ((a, 1) * (1, b))).1 := by rw [map_mul]; rfl
      _ = (φ (a, b)).1 := by rw [← hmul]
  · calc (φ (1, b)).2 = (φ (a, 1)).2 * (φ (1, b)).2 := by rw [hpres.1 a, one_mul]
      _ = (φ ((a, 1) * (1, b))).2 := by rw [map_mul]; rfl
      _ = (φ (a, b)).2 := by rw [← hmul]

/-- The product homomorphism `mulAutProdHom` is injective. -/
theorem mulAutProdHom_injective {A B : Type*} [Group A] [Group B] :
    Function.Injective (mulAutProdHom (G₁ := A) (G₂ := B)) := by
  rintro ⟨φ₁, φ₂⟩ ⟨ψ₁, ψ₂⟩ h
  refine Prod.ext (MulEquiv.ext fun a ↦ ?_) (MulEquiv.ext fun b ↦ ?_)
  · simpa [mulAutProdHom_apply] using
      congrArg (fun f : MulAut (A × B) ↦ (f (a, 1)).1) h
  · simpa [mulAutProdHom_apply] using
      congrArg (fun f : MulAut (A × B) ↦ (f (1, b)).2) h

/-- The automorphism group of $\mathcal{Z}_4$ consists solely of the identity and inversion. -/
theorem mulAut_zmod4_cases (φ : MulAut (Multiplicative (ZMod 4))) :
    φ = 1 ∨ φ = MulEquiv.inv (Multiplicative (ZMod 4)) := by
  have h1 : φ (Multiplicative.ofAdd (1 : ZMod 4)) = Multiplicative.ofAdd (1 : ZMod 4) ∨
      φ (Multiplicative.ofAdd (1 : ZMod 4)) = Multiplicative.ofAdd (3 : ZMod 4) := by
    have hpow : (φ (Multiplicative.ofAdd (1 : ZMod 4))) ^ 2 ≠ 1 := fun h ↦ by
      rw [← map_pow] at h
      have h2 := φ.injective (h.trans (map_one φ).symm)
      exact absurd h2 (by decide)
    have hcases : ∀ x : Multiplicative (ZMod 4),
        x ^ 2 ≠ 1 → x = Multiplicative.ofAdd (1 : ZMod 4) ∨
          x = Multiplicative.ofAdd (3 : ZMod 4) := by decide
    exact hcases _ hpow
  rcases h1 with h1 | h3
  · left; apply MulEquiv.ext; intro x
    have hgen : ∀ a : Multiplicative (ZMod 4),
        a = (Multiplicative.ofAdd (1 : ZMod 4)) ^ a.toAdd.val := by decide
    rw [hgen x, map_pow, h1]; rfl
  · right; apply MulEquiv.ext; intro x
    have hgen : ∀ a : Multiplicative (ZMod 4),
        a = (Multiplicative.ofAdd (1 : ZMod 4)) ^ a.toAdd.val := by decide
    have hinv1 : (MulEquiv.inv (Multiplicative (ZMod 4))) (Multiplicative.ofAdd (1 : ZMod 4)) =
        Multiplicative.ofAdd (3 : ZMod 4) := by decide
    rw [hgen x, map_pow, map_pow, h3, hinv1]

/-- The only subgroups of $\mathrm{Aut}(\mathcal{Z}_4)$ are `⊥` and `⊤`. -/
theorem subgroup_mulAut_zmod4_cases (H₄ : Subgroup (MulAut (Multiplicative (ZMod 4)))) :
    H₄ = ⊥ ∨ H₄ = ⊤ := by
  by_cases hinv : MulEquiv.inv (Multiplicative (ZMod 4)) ∈ H₄
  · right; rw [eq_top_iff]; intro φ _
    rcases mulAut_zmod4_cases φ with rfl | rfl
    · exact H₄.one_mem
    · exact hinv
  · left; rw [eq_bot_iff]; intro φ hφ
    rcases mulAut_zmod4_cases φ with rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exact absurd hφ hinv

/-- Conjugation isomorphism $\mathrm{Aut}(G_1) \simeq^* \mathrm{Aut}(G_2)$ induced by a group
isomorphism `e : G₁ ≃* G₂`. -/
def autConjEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    MulAut G₁ ≃* MulAut G₂ where
  toFun φ := e.symm.trans (φ.trans e)
  invFun ψ := e.trans (ψ.trans e.symm)
  left_inv φ := MulEquiv.ext fun x ↦ by simp
  right_inv ψ := MulEquiv.ext fun y ↦ by simp
  map_mul' φ₁ φ₂ := MulEquiv.ext fun y ↦ by simp

@[simp]
theorem autConjEquiv_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (φ : MulAut G₁) (y : G₂) : autConjEquiv e φ y = e (φ (e.symm y)) :=
  (rfl)

@[simp]
theorem autConjEquiv_symm_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (ψ : MulAut G₂) (x : G₁) : (autConjEquiv e).symm ψ x = e.symm (ψ (e x)) :=
  (rfl)

/-- Transporting an automorphic Schur ring along a group isomorphism `e` conjugates its
automorphism subgroup by `autConjEquiv e`. -/
theorem map_automorphic_eq {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (H : Subgroup (MulAut G₁)) :
    (SchurRing.automorphic H).map e =
      SchurRing.automorphic (H.map (autConjEquiv e).toMonoidHom) := by
  apply SchurRing.ext_classes; ext C
  rw [SchurRing.mem_map_classes_iff, SchurRing.automorphic_classes,
    SchurRing.automorphic_classes, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨e g, Set.ext fun y ↦ ?_⟩
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      obtain ⟨φ, hφH, rfl⟩ := Subgroup.mem_map.mp hψ
      exact ⟨φ g, ⟨φ, hφH, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨φ, hφH, rfl⟩, rfl⟩
      exact ⟨autConjEquiv e φ, Subgroup.mem_map.mpr ⟨φ, hφH, rfl⟩, by simp⟩
  · rintro ⟨y, rfl⟩
    refine ⟨{x | ∃ φ ∈ H, φ (e.symm y) = x},
      by rw [Set.mem_range]; exact ⟨_, rfl⟩, Set.ext fun z ↦ ?_⟩
    constructor
    · rintro ⟨_, ⟨φ, hφH, rfl⟩, rfl⟩
      exact ⟨autConjEquiv e φ, Subgroup.mem_map.mpr ⟨φ, hφH, rfl⟩, by simp⟩
    · rintro ⟨ψ, hψ, rfl⟩
      obtain ⟨φ, hφH, rfl⟩ := Subgroup.mem_map.mp hψ
      exact ⟨φ (e.symm y), ⟨φ, hφH, rfl⟩, by simp⟩

private lemma adjoin_zeta_sq_eq_adjoin_zeta_pow_four {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    Algebra.adjoin ℚ
        {(IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ 2} =
      Algebra.adjoin ℚ
        {(IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ 4} := by
  let _ : NeZero (4 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  let ζ := IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)
  refine le_antisymm ?_ ?_
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hsq : (ζ ^ (2 * p)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * p * 2 = 4 * p by ring]
      exact IsCyclotomicExtension.zeta_pow (4 * p) ℚ (CyclotomicField (4 * p) ℚ)
    have hne : ζ ^ (2 * p) ≠ 1 :=
      (IsCyclotomicExtension.zeta_spec (4 * p) ℚ _).pow_ne_one_of_pos_of_lt
        (by have := hp.pos; omega) (by have := hp.pos; omega)
    have hneg : ζ ^ (2 * p) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne
    have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
    obtain ⟨m, rfl⟩ := hodd
    have heq : ζ ^ 2 = -((ζ ^ 4) ^ (m + 1)) := by
      rw [← pow_mul, show 4 * (m + 1) = 2 * (2 * m + 1) + 2 by ring, pow_add, hneg]
      ring
    rw [heq]
    exact Subalgebra.neg_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have h4 : ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
    rw [h4]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) 2

/-- For an odd prime `p` and a diagonal subgroup `H` of $\mathrm{Aut}(\mathcal{Z}_4 \times
\mathcal{Z}_p)$, the image of the corresponding automorphic Schur ring over $\mathcal{Z}_{4p}$
under `cyclotomicRep (4 * p)` is contained neither in $\mathbb{Q}(\zeta_4)$ nor in
$\mathbb{Q}(\zeta_p)$. -/
theorem cyclotomicRep_automorphic_not_le_subfield {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2)
    {H : Subgroup (MulAut (Multiplicative (ZMod 4) × Multiplicative (ZMod p)))}
    (hH : IsDiagonalAutSubgroup H) :
    let _ : NeZero (4 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
    let S := (SchurRing.automorphic H).map (crt4pEquiv hp hp2).symm
    ¬ (cyclotomicImage S ≤
        Algebra.adjoin ℚ
          {(IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ p}) ∧
      ¬ (cyclotomicImage S ≤
        Algebra.adjoin ℚ
          {(IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ 4}) := by
  let _ : NeZero (4 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  let e := crt4pEquiv hp hp2
  let H_zmod : Subgroup (MulAut (Multiplicative (ZMod (4 * p)))) :=
    H.map (autConjEquiv e.symm).toMonoidHom
  let G_H := H_zmod.map (mulAutEquivCyclotomicGal (4 * p)).toMonoidHom
  have hS : (SchurRing.automorphic H).map e.symm = SchurRing.automorphic H_zmod :=
    map_automorphic_eq e.symm H
  have hmem_of_fix : ∀ (k : ℕ)
      (hle : cyclotomicImage (SchurRing.automorphic H_zmod) ≤
        Algebra.adjoin ℚ
          {(IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ k})
      (φ : MulAut (G4p p)),
      mulAutEquivCyclotomicGal (4 * p) (autConjEquiv e.symm φ)
          ((IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ k) =
        (IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ k →
      φ ∈ H := by
    intro k hle φ hfix
    let σ := mulAutEquivCyclotomicGal (4 * p) (autConjEquiv e.symm φ)
    have hfix_sub : Algebra.adjoin ℚ
        {(IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ k} ≤
        AlgHom.equalizer σ.toAlgHom (AlgHom.id ℚ _) := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact hfix
    have hσ_fix : σ ∈ (IntermediateField.fixedField G_H).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hx_img : x ∈ cyclotomicImage (SchurRing.automorphic H_zmod) := by
        rw [cyclotomicImage_automorphic_eq_fixedField]; exact hx
      exact hfix_sub (hle hx_img)
    rw [IntermediateField.fixingSubgroup_fixedField] at hσ_fix
    obtain ⟨ψ, hψ, hψ_eq⟩ := hσ_fix
    have hconj : autConjEquiv e.symm φ ∈ H_zmod :=
      (mulAutEquivCyclotomicGal (4 * p)).injective hψ_eq.symm ▸ hψ
    obtain ⟨φ', hφ'H, hφ'_eq⟩ := hconj
    exact ((autConjEquiv e.symm).injective hφ'_eq) ▸ hφ'H
  have hchar_pow : ∀ k : ℕ,
      (IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ k =
        cyclotomicChar (4 * p) (Multiplicative.ofAdd (k : ZMod (4 * p))) := fun k ↦ by
    rw [cyclotomicChar_apply, toAdd_ofAdd, ZMod.val_natCast, zeta_pow_mod]
  dsimp only
  rw [hS]
  constructor
  · intro hle
    have hbot_top : subgroupAutProd ⊥ ⊤ ≤ H := by
      intro φ hφ
      obtain ⟨φ₄, hφ₄, φp, _, rfl⟩ := (mem_subgroupAutProd_iff ⊥ ⊤).mp hφ
      rw [Subgroup.mem_bot.mp hφ₄]
      refine hmem_of_fix p hle (mulAutProdHom (1, φp)) ?_
      rw [hchar_pow p, mulAutEquivCyclotomicGal_cyclotomicChar]
      congr 1
      apply e.injective
      change e (e.symm (mulAutProdHom (1, φp)
          (e (Multiplicative.ofAdd (p : ZMod (4 * p)))))) =
        e (Multiplicative.ofAdd (p : ZMod (4 * p)))
      rw [e.apply_symm_apply]
      have he_p : e (Multiplicative.ofAdd (p : ZMod (4 * p))) =
          (Multiplicative.ofAdd (p : ZMod 4), 1) := by
        rw [crt4pEquiv_apply]; simp
      rw [he_p, mulAutProdHom_apply, MulAut.one_apply, map_one]
    by_cases hinv : mulAutProdHom (MulEquiv.inv _, 1) ∈ H
    · refine hH ⊤ ⊤ (le_antisymm (fun φ _ ↦ ?_) (fun φ _ ↦ ?_))
      · obtain ⟨φ₄, φp, rfl⟩ := exists_mulAutProdHom_eq hp hp2 φ
        exact (mem_subgroupAutProd_iff ⊤ ⊤).mpr ⟨φ₄, trivial, φp, trivial, rfl⟩
      · obtain ⟨φ₄, φp, rfl⟩ := exists_mulAutProdHom_eq hp hp2 φ
        have h2 : mulAutProdHom (1, φp) ∈ H :=
          hbot_top ((mem_subgroupAutProd_iff ⊥ ⊤).mpr ⟨1, rfl, φp, trivial, rfl⟩)
        have h1 : mulAutProdHom (φ₄, 1) ∈ H := by
          rcases mulAut_zmod4_cases φ₄ with rfl | rfl
          · rw [show mulAutProdHom
                ((1 : MulAut (Multiplicative (ZMod 4))),
                  (1 : MulAut (Multiplicative (ZMod p)))) = 1 from map_one mulAutProdHom]
            exact H.one_mem
          · exact hinv
        simpa [← map_mul] using H.mul_mem h1 h2
    · refine hH ⊥ ⊤ (le_antisymm (fun φ hφ ↦ ?_) hbot_top)
      obtain ⟨φ₄, φp, rfl⟩ := exists_mulAutProdHom_eq hp hp2 φ
      rcases mulAut_zmod4_cases φ₄ with rfl | rfl
      · exact (mem_subgroupAutProd_iff ⊥ ⊤).mpr ⟨1, rfl, φp, trivial, rfl⟩
      · exfalso
        have h2 : mulAutProdHom (1, φp⁻¹) ∈ H :=
          hbot_top ((mem_subgroupAutProd_iff ⊥ ⊤).mpr ⟨1, rfl, φp⁻¹, trivial, rfl⟩)
        exact hinv (by simpa [← map_mul] using H.mul_mem hφ h2)
  · intro hle
    have hinv_mem : mulAutProdHom (MulEquiv.inv (Multiplicative (ZMod 4)), 1) ∈ H := by
      refine hmem_of_fix 4 hle (mulAutProdHom (MulEquiv.inv _, 1)) ?_
      rw [hchar_pow 4, mulAutEquivCyclotomicGal_cyclotomicChar]
      congr 1
      apply e.injective
      change e (e.symm (mulAutProdHom (MulEquiv.inv _, 1)
          (e (Multiplicative.ofAdd (4 : ZMod (4 * p)))))) =
        e (Multiplicative.ofAdd (4 : ZMod (4 * p)))
      rw [e.apply_symm_apply]
      have he_4 : e (Multiplicative.ofAdd (4 : ZMod (4 * p))) =
          (1, Multiplicative.ofAdd (4 : ZMod p)) := by
        rw [crt4pEquiv_apply, toAdd_ofAdd]
        refine Prod.ext ?_ ?_
        · change Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 4 p) (ZMod 4) 4) = 1
          rw [map_ofNat]; decide
        · change Multiplicative.ofAdd (ZMod.castHom (dvd_mul_left p 4) (ZMod p) 4) =
            Multiplicative.ofAdd (4 : ZMod p)
          rw [map_ofNat]
      rw [he_4, mulAutProdHom_apply, map_one, MulAut.one_apply]
    let Hp : Subgroup (MulAut (Multiplicative (ZMod p))) :=
      H.comap (mulAutProdHom.comp (MonoidHom.inr _ _))
    refine hH ⊤ Hp (le_antisymm (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_))
    · obtain ⟨φ₄, φp, rfl⟩ := exists_mulAutProdHom_eq hp hp2 φ
      refine (mem_subgroupAutProd_iff ⊤ Hp).mpr ⟨φ₄, trivial, φp, ?_, rfl⟩
      change mulAutProdHom (1, φp) ∈ H
      rcases mulAut_zmod4_cases φ₄ with rfl | rfl
      · exact hφ
      · have hinv2 : (MulEquiv.inv (Multiplicative (ZMod 4))) *
            (MulEquiv.inv (Multiplicative (ZMod 4))) = 1 := MulEquiv.ext fun x ↦ inv_inv x
        simpa [← map_mul, hinv2] using H.mul_mem hinv_mem hφ
    · obtain ⟨φ₄, _, φp, hφp, rfl⟩ := (mem_subgroupAutProd_iff ⊤ Hp).mp hφ
      have h1 : mulAutProdHom (φ₄, 1) ∈ H := by
        rcases mulAut_zmod4_cases φ₄ with rfl | rfl
        · rw [show mulAutProdHom
              ((1 : MulAut (Multiplicative (ZMod 4))),
                (1 : MulAut (Multiplicative (ZMod p)))) = 1 from map_one mulAutProdHom]
          exact H.one_mem
        · exact hinv_mem
      simpa [← map_mul] using H.mul_mem h1 hφp

/-- Every diagonal automorphic Schur ring over $\mathcal{Z}_4 \times \mathcal{Z}_p$ (`p` an odd
prime) is wedge-indecomposable. -/
theorem isWedgeIndecomposable_automorphic_of_isDiagonal {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2)
    {H : Subgroup (MulAut (Multiplicative (ZMod 4) × Multiplicative (ZMod p)))}
    (hH : IsDiagonalAutSubgroup H) :
    (SchurRing.automorphic H).IsWedgeIndecomposable := by
  let _ : NeZero (4 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  rw [SchurRing.isWedgeIndecomposable_iff]
  intro hwedge
  have hwedge_zmod :
      ((SchurRing.automorphic H).map (crt4pEquiv hp hp2).symm).IsWedgeDecomposable :=
    (SchurRing.isWedgeDecomposable_map_iff (crt4pEquiv hp hp2).symm _).mpr hwedge
  obtain ⟨d, hd_dvd, hd_lt, hle⟩ :=
    exists_dvd_lt_cyclotomicImage_le_of_isWedgeDecomposable hwedge_zmod
  obtain ⟨hn4, hnp⟩ := cyclotomicRep_automorphic_not_le_subfield hp hp2 hH
  let ζ := IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (mul_pos (by decide) hp.pos)
  have hd_cases : d ∣ 4 ∨ d = p ∨ d = 2 * p := by
    by_cases hpd : p ∣ d
    · obtain ⟨c, rfl⟩ := hpd
      have hc4 : c ∣ 4 := by
        rw [mul_comm p c] at hd_dvd
        exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hd_dvd
      have hclt : c < 4 := by nlinarith [hp.pos]
      have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hc4 (by decide)
      interval_cases c
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (by ring))
      · omega
    · left
      have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      exact hcop.dvd_of_dvd_mul_right hd_dvd
  rcases hd_cases with hd4 | hdp | hd2p
  · apply hn4
    refine hle.trans ?_
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    obtain ⟨m, hm⟩ := hd4
    have hdiv : 4 * p / d = p * m := by
      refine Nat.div_eq_of_eq_mul_left hd_pos ?_
      calc 4 * p = (d * m) * p := by rw [← hm]
        _ = (p * m) * d := by ring
    rw [hdiv, pow_mul]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) m
  · apply hnp
    have hdiv : 4 * p / d = 4 := by rw [hdp]; exact Nat.mul_div_cancel 4 hp.pos
    simpa only [hdiv] using hle
  · apply hnp
    have hdiv : 4 * p / d = 2 := by
      rw [hd2p, show 4 * p = 2 * (2 * p) by ring]
      exact Nat.mul_div_cancel 2 (mul_pos (by decide) hp.pos)
    rw [hdiv, adjoin_zeta_sq_eq_adjoin_zeta_pow_four hp hp2] at hle
    exact hle

/-- Every Schur ring of the form `zmod4Wedge.prod S'` over $\mathcal{Z}_4 \times \mathcal{Z}_p$
is coset-invariant on `(sub4pTwo p, sub4pTwoPrime p)`. -/
theorem isCosetInvariant_zmod4Wedge_prod {p : ℕ} [NeZero p]
    (S' : SchurRing (Multiplicative (ZMod p))) :
    IsCosetInvariant (zmod4Wedge.prod S') (sub4pTwo p) (sub4pTwoPrime p) := by
  have hsub2 : (zmod4Wedge.prod S').IsSubgroup (sub4pTwo p) := by
    rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset]
    rintro C hC ⟨⟨a, b⟩, habC, hab2⟩
    obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := (SchurRing.mem_prod_classes_iff zmod4Wedge S').mp hC
    obtain ⟨haC₁, hbC₂⟩ := habC
    obtain ⟨ha2, hb1⟩ := (mem_sub4pTwo_iff (a, b)).mp hab2
    have hC₁_sub : C₁ ⊆ (zmod4Subgroup2 : Set _) :=
      SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp
        zmod4Wedge_isCosetInvariant_two.isSubgroup_left C₁ hC₁ ⟨a, haC₁, ha2⟩
    have hC₂_eq : C₂ = {1} :=
      S'.eq_of_mem_classes_of_mem hC₂ S'.singleton_one_mem_classes hbC₂ hb1
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact (mem_sub4pTwo_iff (x, y)).mpr ⟨hC₁_sub hx, Set.mem_singleton_iff.mp (hC₂_eq ▸ hy)⟩
  have hsub2p : (zmod4Wedge.prod S').IsSubgroup (sub4pTwoPrime p) := by
    rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset]
    rintro C hC ⟨⟨a, b⟩, habC, hab2p⟩
    obtain ⟨C₁, hC₁, C₂, _, rfl⟩ := (SchurRing.mem_prod_classes_iff zmod4Wedge S').mp hC
    obtain ⟨haC₁, _⟩ := habC
    have hC₁_sub : C₁ ⊆ (zmod4Subgroup2 : Set _) :=
      SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp
        zmod4Wedge_isCosetInvariant_two.isSubgroup_left C₁ hC₁
        ⟨a, haC₁, (mem_sub4pTwoPrime_iff (a, b)).mp hab2p⟩
    rintro ⟨x, y⟩ ⟨hx, _⟩
    exact (mem_sub4pTwoPrime_iff (x, y)).mpr (hC₁_sub hx)
  rw [isCosetInvariant_iff]
  refine ⟨hsub2, hsub2p, fun C hC hnot ⟨a, b⟩ hab ⟨k₁, k₂⟩ hk ↦ ?_⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := (SchurRing.mem_prod_classes_iff zmod4Wedge S').mp hC
  obtain ⟨ha, hb⟩ := hab
  obtain ⟨hk₁, rfl⟩ := (mem_sub4pTwo_iff (k₁, k₂)).mp hk
  have hnot₁ : ¬ C₁ ⊆ (zmod4Subgroup2 : Set _) := fun hsub ↦
    hnot fun ⟨x, y⟩ ⟨hx, _⟩ ↦ (mem_sub4pTwoPrime_iff (x, y)).mpr (hsub hx)
  exact ⟨zmod4Wedge_isCosetInvariant_two.mul_mem hC₁ hnot₁ ha hk₁, by simpa using hb⟩

/-- Every Schur ring of the form `zmod4Wedge.prod S'` over $\mathcal{Z}_4 \times \mathcal{Z}_p$
is wedge-decomposable. -/
theorem isWedgeDecomposable_zmod4Wedge_prod {p : ℕ} [NeZero p]
    (S' : SchurRing (Multiplicative (ZMod p))) :
    (zmod4Wedge.prod S').IsWedgeDecomposable := by
  refine (isWedgeDecomposable_iff_exists_isCosetInvariant _).mpr
    ⟨sub4pTwo p, sub4pTwoPrime p, sub4pTwo_le_twoPrime p, ?_, ?_,
      isCosetInvariant_zmod4Wedge_prod S'⟩
  · intro hbot
    have hmem : ((Multiplicative.ofAdd (2 : ZMod 4), (1 : Multiplicative (ZMod p))) : G4p p) ∈
        (⊥ : Subgroup (G4p p)) := hbot ▸ (mem_sub4pTwo_iff _).mpr ⟨by simp, rfl⟩
    have h1 : Multiplicative.ofAdd (2 : ZMod 4) = 1 :=
      (Prod.ext_iff.mp (Subgroup.mem_bot.mp hmem)).1
    exact absurd h1 (by decide)
  · intro htop
    have hmem : ((Multiplicative.ofAdd (1 : ZMod 4), (1 : Multiplicative (ZMod p))) : G4p p) ∈
        sub4pTwoPrime p := htop.symm ▸ Subgroup.mem_top _
    have h1 := (mem_sub4pTwoPrime_iff _).mp hmem
    simp [show (1 : ZMod 4) ≠ 2 by decide] at h1

/-- For every class `C` of `zmod4Wedge.prod S'` outside `sub4pTwoPrime p`, the cyclotomic
representation `cyclotomicRep (4 * p)` annihilates the corresponding class sum over
$\mathcal{Z}_{4p}$. -/
theorem cyclotomicRep_zmod4Wedge_prod_eq_zero_of_not_subset {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (S' : SchurRing (Multiplicative (ZMod p)))
    {C : Set (Multiplicative (ZMod 4) × Multiplicative (ZMod p))}
    (hC : C ∈ (zmod4Wedge.prod S').classes) (hnot : ¬ C ⊆ (sub4pTwoPrime p : Set _)) :
    let _ : NeZero (4 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
    cyclotomicRep (4 * p) (setSum ℚ ((crt4pEquiv hp hp2).symm '' C)) = 0 := by
  let _ : NeZero (4 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  let e := (crt4pEquiv hp hp2).symm
  have hci := (isCosetInvariant_map_iff e (zmod4Wedge.prod S') (sub4pTwo p)
    (sub4pTwoPrime p)).mpr (isCosetInvariant_zmod4Wedge_prod S')
  have hK : (sub4pTwo p).map e.toMonoidHom ≠ ⊥ := by
    intro hbot
    have hmem : e (Multiplicative.ofAdd (2 : ZMod 4), 1) ∈ (⊥ : Subgroup _) :=
      hbot ▸ ⟨(Multiplicative.ofAdd (2 : ZMod 4), 1), by simp, rfl⟩
    have h1 : Multiplicative.ofAdd (2 : ZMod 4) = 1 :=
      (Prod.ext_iff.mp (e.injective ((Subgroup.mem_bot.mp hmem).trans (map_one e).symm))).1
    exact absurd h1 (by decide)
  have hnot' : ¬ e '' C ⊆ (((sub4pTwoPrime p).map e.toMonoidHom : Subgroup _) : Set _) := by
    intro hsub
    refine hnot fun x hx ↦ ?_
    obtain ⟨y, hy, hye⟩ := hsub ⟨x, hx, rfl⟩
    exact e.injective hye ▸ hy
  exact cyclotomicRep_setSum_eq_zero_of_isCosetInvariant hK hci
    ((SchurRing.mem_map_classes_iff e _).mpr ⟨C, hC, rfl⟩) hnot'

/-- The cyclotomic image of `(zmod4Wedge.prod S').map (crt4pEquiv hp hp2).symm` lies in the
$\zeta_{2p}$-subfield $\mathbb{Q}(\zeta_{2p}) = \mathbb{Q}(\zeta_p)$. -/
theorem cyclotomicImage_zmod4Wedge_prod_le {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) (S' : SchurRing (Multiplicative (ZMod p))) :
    let _ : NeZero (4 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
    cyclotomicImage ((zmod4Wedge.prod S').map (crt4pEquiv hp hp2).symm) ≤
      Algebra.adjoin ℚ
        {(IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^ 4} := by
  let _ : NeZero (4 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  let e := (crt4pEquiv hp hp2).symm
  have hci := (isCosetInvariant_map_iff e (zmod4Wedge.prod S') (sub4pTwo p)
    (sub4pTwoPrime p)).mpr (isCosetInvariant_zmod4Wedge_prod S')
  have hK : (sub4pTwo p).map e.toMonoidHom ≠ ⊥ := by
    intro hbot
    have hmem : e (Multiplicative.ofAdd (2 : ZMod 4), 1) ∈ (⊥ : Subgroup _) :=
      hbot ▸ ⟨(Multiplicative.ofAdd (2 : ZMod 4), 1), by simp, rfl⟩
    have h1 : Multiplicative.ofAdd (2 : ZMod 4) = 1 :=
      (Prod.ext_iff.mp (e.injective ((Subgroup.mem_bot.mp hmem).trans (map_one e).symm))).1
    exact absurd h1 (by decide)
  have hcard : Nat.card ((sub4pTwoPrime p).map e.toMonoidHom) = 2 * p := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective (sub4pTwoPrime p) e.toMonoidHom
      e.injective).toEquiv.symm, Nat.card_congr (sub4pTwoPrimeEquiv p).toEquiv, Nat.card_prod,
      natCard_zmodMul 2, natCard_zmodMul p]
  have hle := cyclotomicImage_le_adjoin_of_isCosetInvariant hK hci
  change cyclotomicImage _ ≤ Algebra.adjoin ℚ
      {(IsCyclotomicExtension.zeta (4 * p) ℚ (CyclotomicField (4 * p) ℚ)) ^
        (4 * p / Nat.card ((sub4pTwoPrime p).map e.toMonoidHom))} at hle
  rw [hcard, show 4 * p / (2 * p) = 2 by
      rw [show 4 * p = 2 * (2 * p) by ring]
      exact Nat.mul_div_cancel 2 (mul_pos (by decide) hp.pos),
    adjoin_zeta_sq_eq_adjoin_zeta_pow_four hp hp2] at hle
  exact hle

end FourPrimeAutomorphismsAndDiagonal

end Papers.arxiv_2005_06373
