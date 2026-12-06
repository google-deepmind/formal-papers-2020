module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Keller, Andrew Misseldine, Max
   Sullivan, "Counting Schur Rings over Cyclic Groups of Semiprime Order", arXiv:2005.06373v2,
   https://arxiv.org/abs/2005.06373. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06373.OrderFourPrimeCyclotomic
public import Papers.arxiv_2005_06373.OrderFourPrimeWedge
public import Papers.arxiv_2005_06373.SemiprimeCorollaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2005_06373.SubgroupCounting

/-!
# Schur Ring Enumeration for Cyclic Groups of Order $4p$

This module formalizes the wedge-indecomposable classification, main counting formula, Fermat- and
safe-prime specializations, and numerical table for cyclic groups of order $4p$ ($p$ an odd prime)
from Keller, Misseldine, and Sullivan, *Counting Schur Rings over Cyclic Groups of Semiprime
Order* (`arXiv:2005.06373v2`). The cyclotomic representation and diagonal automorphic
wedge-indecomposability prerequisites are formalized in
`Papers.arxiv_2005_06373.OrderFourPrimeCyclotomic`.

All `schurRingCount` results are proved solely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `isWedgeIndecomposable_trivial_four_mul_prime`, `isWedgeIndecomposable_discrete_prod`,
  `cyclotomicCriterion_converse_counterexample`, `not_isSubgroup_two_trivial_prod`,
  `not_isAutomorphismOrbit_trivial_prod`, `isWedgeIndecomposable_trivial_prod`,
  `natCard_wedgeIndecomposable_four_mul_prime`: classification and exact count
  $1 + |\mathcal{L}(\mathrm{Aut}(\mathcal{Z}_{4p}))|$ of wedge-indecomposable Schur rings over
  $\mathcal{Z}_4 \times \mathcal{Z}_p$, together with the $n = 12$ converse counterexample to the
  cyclotomic criterion.
* `schurRingCount_four_mul_prime_nat`, `schurRingCount_four_mul_prime`: **Theorem 1.6**,
  $\Omega(4p) = \frac{15k+14}{k+1} d(p - 1) + 3$.
* `schurRingCount_four_mul_fermat`, `schurRingCount_four_mul_safe`: Fermat-prime formula
  $\Omega(4p) = 15k + 17$ and safe-prime formula $\Omega(4p) = 61$.
* `table_four_mul_prime_values`: all 8 entries of **Table 1.2**.

## Source correspondence

* `main.tex` (`arXiv:2005.06373v2`):
  - Section 4 (lines 314--321): wedge-indecomposable classification,
    wedge-indecomposable count, and proof of Theorem 1.6.
  - Section 1 (lines 208--224): Theorem 1.6,
    Fermat-prime and safe-prime specializations, and Table 1.2.

## Formalization notes

* In Section 4 (`main.tex` line 317), the cited criterion for an automorphic Schur ring over
  $\mathcal{Z}_n$ ($n$ composite) is stated as a biconditional ("wedge-decomposable if and only if
  $\omega(\mathfrak{S}) \le \mathbb{Q}(\zeta_d)$ for some proper divisor $d \mid n$"). While the
  forward implication—the only direction used in the proof of Theorem 1.6—holds unconditionally for
  all Schur rings over $\mathcal{Z}_n$ (`exists_dvd_lt_cyclotomicImage_le_of_isWedgeDecomposable`),
  the converse fails for composite $n$ with distinct prime factors: at $n = 12$, the automorphic
  Schur ring $\mathcal{Z}_4 \times \mathcal{Z}_3^0$ maps into $\mathbb{Q}(\zeta_4)$ (for the proper
  divisor $4 \mid 12$) yet is wedge-indecomposable (`cyclotomicCriterion_converse_counterexample`).
-/

public section

namespace Papers.arxiv_2005_06373

open PaperLib.RepresentationTheory.Rep.Supercharacter (SupercharacterTheory setSum_singleton
  mulAutProdHom mulAutProdHom_apply subgroupAutProd mem_subgroupAutProd_iff)

private local instance (n : ℕ) [n.AtLeastTwo] : Nontrivial (ZMod n) :=
  ZMod.nontrivial_iff.mpr (Nat.ne_of_gt Nat.AtLeastTwo.one_lt)

section WedgeIndecomposableClassification

private abbrev G4p (p : ℕ) := Multiplicative (ZMod 4) × Multiplicative (ZMod p)

private lemma natCard_zmodMul (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma isSubgroup_sub4pTwo_of_isAutomorphismOrbit {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) {S : SchurRing (G4p p)} (hS : S.IsAutomorphismOrbit) :
    S.IsSubgroup (sub4pTwo p) := by
  obtain ⟨H, rfl⟩ := (SchurRing.isAutomorphismOrbit_iff S).mp hS
  rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset]
  rintro C hC ⟨x, hxC, hx2⟩
  rw [SchurRing.automorphic_classes] at hC
  obtain ⟨g₀, rfl⟩ := hC
  obtain ⟨φ, _, rfl⟩ := hxC
  have hpres_two : ∀ (ψ : MulAut (G4p p)) (u : G4p p), u ∈ sub4pTwo p → ψ u ∈ sub4pTwo p := by
    intro ψ ⟨a, b⟩ hu
    obtain ⟨ha, rfl⟩ := (mem_sub4pTwo_iff (a, b)).mp hu
    obtain ⟨ψ₄, ψp, rfl⟩ := exists_mulAutProdHom_eq hp hp2 ψ
    rw [mulAutProdHom_apply, map_one, mem_sub4pTwo_iff]
    refine ⟨?_, rfl⟩
    rcases (mem_zmod4Subgroup2_iff a).mp ha with rfl | rfl
    · rw [map_one]; exact zmod4Subgroup2.one_mem
    · rw [mem_zmod4Subgroup2_iff]
      rcases mulAut_zmod4_cases ψ₄ with rfl | rfl
      · right; rfl
      · right; dsimp only; decide
  have hg₀ : g₀ ∈ sub4pTwo p := by
    have := hpres_two φ⁻¹ (φ g₀) hx2
    simpa using this
  rintro _ ⟨ψ, _, rfl⟩
  exact hpres_two ψ g₀ hg₀

private lemma isSubgroup_sub4pFour_of_isAutomorphismOrbit {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) {S : SchurRing (G4p p)} (hS : S.IsAutomorphismOrbit) :
    S.IsSubgroup (sub4pFour p) := by
  obtain ⟨H, rfl⟩ := (SchurRing.isAutomorphismOrbit_iff S).mp hS
  rw [SchurRing.isSubgroup_iff_forall_inter_nonempty_subset]
  rintro C hC ⟨x, hxC, hx4⟩
  rw [SchurRing.automorphic_classes] at hC
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := hC
  obtain ⟨φ, _, rfl⟩ := hxC
  have hb₀ : b₀ = 1 := by
    have hinv := congrArg (fun u : G4p p ↦ u.2) (show φ⁻¹ (φ (a₀, b₀)) = (a₀, b₀) by simp)
    have hφ4 : φ (a₀, b₀) = ((φ (a₀, b₀)).1, 1) := Prod.ext rfl ((mem_sub4pFour_iff _).mp hx4)
    rw [hφ4] at hinv
    exact hinv.symm.trans ((mulAut4p_preserves_factors hp hp2 φ⁻¹).1 _)
  subst hb₀
  rintro _ ⟨ψ, _, rfl⟩
  exact (mem_sub4pFour_iff _).mpr ((mulAut4p_preserves_factors hp hp2 ψ).1 a₀)

/-- The trivial Schur ring over $\mathcal{Z}_4 \times \mathcal{Z}_p$ (`p` an odd prime) is
wedge-indecomposable. -/
theorem isWedgeIndecomposable_trivial_four_mul_prime {p : ℕ} [NeZero p] :
    (SchurRing.trivial (Multiplicative (ZMod 4) × Multiplicative (ZMod p))).IsWedgeIndecomposable
      := by
  rw [SchurRing.isWedgeIndecomposable_iff]
  intro hwedge
  obtain ⟨K, H, hKH, hK_bot, hH_top, hci⟩ :=
    (isWedgeDecomposable_iff_exists_isCosetInvariant _).mp hwedge
  rcases (SchurRing.isPrimitive_iff _).mp (SchurRing.isPrimitive_trivial _) K hci.isSubgroup_left
    with rfl | hK_top
  · exact hK_bot rfl
  · exact hH_top (top_unique (hK_top ▸ hKH))

/-- Every direct product of the discrete Schur ring over $\mathcal{Z}_4$ with a Schur ring over
$\mathcal{Z}_p$ (`p` an odd prime) is wedge-indecomposable. -/
theorem isWedgeIndecomposable_discrete_prod {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (S' : SchurRing (Multiplicative (ZMod p))) :
    ((SchurRing.discrete (Multiplicative (ZMod 4))).prod S').IsWedgeIndecomposable := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  rw [SchurRing.isWedgeIndecomposable_iff]
  intro hwedge
  obtain ⟨K, M, hKH, hK_bot, hM_top, hci⟩ :=
    (isWedgeDecomposable_iff_exists_isCosetInvariant _).mp hwedge
  obtain ⟨C₂, ⟨hC₂, hb₀C₂⟩, _⟩ := S'.isPartition_classes.2 b₀
  have h1_not_C₂ : (1 : Multiplicative (ZMod p)) ∉ C₂ := fun h1 ↦
    hb₀ (Set.mem_singleton_iff.mp
      ((S'.eq_of_mem_classes_of_mem hC₂ S'.singleton_one_mem_classes h1 rfl) ▸ hb₀C₂))
  let C : Set (G4p p) := {Multiplicative.ofAdd (1 : ZMod 4)} ×ˢ C₂
  have hC : C ∈ ((SchurRing.discrete (Multiplicative (ZMod 4))).prod S').classes :=
    (SchurRing.mem_prod_classes_iff _ S').mpr
      ⟨_, by rw [SchurRing.discrete_classes]; exact ⟨_, rfl⟩, C₂, hC₂, rfl⟩
  have hnot : ¬ C ⊆ (M : Set (G4p p)) := fun hsub ↦ by
    have hmem : (Multiplicative.ofAdd (1 : ZMod 4), b₀) ∈ M := hsub ⟨rfl, hb₀C₂⟩
    rcases subgroup_four_prime_cases hp hp2 M with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (Prod.ext_iff.mp (Subgroup.mem_bot.mp hmem)).2 hb₀
    · exact absurd ((mem_sub4pTwo_iff _).mp hmem).2 hb₀
    · exact absurd ((mem_sub4pFour_iff _).mp hmem) hb₀
    · have h1 := (mem_sub4pPrime_iff _).mp hmem; dsimp only at h1
      exact absurd h1 (by decide)
    · have h1 := (mem_zmod4Subgroup2_iff _).mp ((mem_sub4pTwoPrime_iff _).mp hmem)
      dsimp only at h1
      rcases h1 with h | h <;> exact absurd h (by decide)
    · exact hM_top rfl
  have hK_case : sub4pTwo p ≤ K ∨ sub4pPrime p ≤ K := by
    rcases subgroup_four_prime_cases hp hp2 K with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hK_bot
    · exact Or.inl le_rfl
    · exact Or.inl (sub4pTwo_le_four p)
    · exact Or.inr le_rfl
    · exact Or.inl (sub4pTwo_le_twoPrime p)
    · exact absurd (top_unique hKH) hM_top
  rcases hK_case with h2K | hpK
  · have hmem := hci.mul_mem hC hnot (x := (Multiplicative.ofAdd (1 : ZMod 4), b₀))
      ⟨rfl, hb₀C₂⟩ (k := (Multiplicative.ofAdd (2 : ZMod 4), 1)) (h2K (by simp))
    have h1 : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (2 : ZMod 4) =
        Multiplicative.ofAdd (1 : ZMod 4) := Set.mem_singleton_iff.mp hmem.1
    exact absurd h1 (by decide)
  · have hmem := hci.mul_mem hC hnot (x := (Multiplicative.ofAdd (1 : ZMod 4), b₀))
      ⟨rfl, hb₀C₂⟩ (k := (1, b₀⁻¹)) (hpK (by simp))
    have h1 : (1 : Multiplicative (ZMod p)) ∈ C₂ := by simpa using hmem.2
    exact h1_not_C₂ h1

/-- Counterexample showing that the converse of the cyclotomic criterion fails for composite order
$n = 12$: the automorphic Schur ring $\mathcal{Z}_4 \times \mathcal{Z}_3^0$ maps into the proper
cyclotomic subfield $\mathbb{Q}(\zeta_4)$ (for the proper divisor $4 \mid 12$) yet is
wedge-indecomposable. -/
theorem cyclotomicCriterion_converse_counterexample :
    let e := crt4pEquiv (p := 3) (by norm_num) (by norm_num)
    let S : SchurRing (Multiplicative (ZMod (4 * 3))) :=
      ((SchurRing.discrete (Multiplicative (ZMod 4))).prod
        (SchurRing.trivial (Multiplicative (ZMod 3)))).map e.symm
    S.IsAutomorphismOrbit ∧
      S.IsWedgeIndecomposable ∧
      (4 ∣ 4 * 3 ∧ 4 < 4 * 3 ∧
        cyclotomicImage S ≤
          Algebra.adjoin ℚ
            {(IsCyclotomicExtension.zeta (4 * 3) ℚ (CyclotomicField (4 * 3) ℚ)) ^
              (4 * 3 / 4)}) := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp32 : (3 : ℕ) ≠ 2 := by norm_num
  let e := crt4pEquiv hp3 hp32
  let S₀ : SchurRing (G4p 3) :=
    (SchurRing.discrete (Multiplicative (ZMod 4))).prod
      (SchurRing.trivial (Multiplicative (ZMod 3)))
  let S : SchurRing (Multiplicative (ZMod (4 * 3))) := S₀.map e.symm
  have htriv3 : SchurRing.trivial (Multiplicative (ZMod 3)) =
      SchurRing.automorphic (⊤ : Subgroup (MulAut (Multiplicative (ZMod 3)))) := by
    have h3 : (Nat.card (Multiplicative (ZMod 3))).Prime := by rw [natCard_zmodMul]; exact hp3
    have haut : (SchurRing.trivial (Multiplicative (ZMod 3))).IsAutomorphismOrbit := by
      rw [SchurRing.isAutomorphismOrbit_iff_supercharacter]
      exact SupercharacterTheory.isAutomorphismOrbit_of_prime_card h3 _
    obtain ⟨K, hK⟩ := (SchurRing.isAutomorphismOrbit_iff _).mp haut
    have hKtop : K = ⊤ := by
      rw [eq_top_iff]; intro φ _
      have hsame : ∃ C ∈ (SchurRing.automorphic K).classes,
          Multiplicative.ofAdd (1 : ZMod 3) ∈ C ∧ φ (Multiplicative.ofAdd (1 : ZMod 3)) ∈ C := by
        rw [← hK, SchurRing.trivial_classes_of_nontrivial]
        refine ⟨({1} : Set (Multiplicative (ZMod 3)))ᶜ, Or.inr rfl, by decide, ?_⟩
        intro h1; exact absurd (φ.injective (h1.trans (map_one φ).symm)) (by decide)
      obtain ⟨ψ, hψK, hψ1⟩ := (SchurRing.same_automorphic_class_iff K).mp hsame
      have hφψ : φ = ψ := MulEquiv.ext fun x ↦ by
        have hgen : ∀ a : Multiplicative (ZMod 3),
            a = (Multiplicative.ofAdd (1 : ZMod 3)) ^ a.toAdd.val := by decide
        rw [hgen x, map_pow, map_pow, hψ1]
      rwa [hφψ]
    rwa [hKtop] at hK
  have hS_aut : S.IsAutomorphismOrbit := by
    have hS₀ : S₀ = SchurRing.automorphic (subgroupAutProd ⊥ ⊤) := by
      rw [SchurRing.automorphic_subgroupAutProd, SchurRing.automorphic_bot_eq_discrete, ← htriv3]
    rw [show S = S₀.map e.symm from rfl, hS₀, map_automorphic_eq]
    exact SchurRing.isAutomorphismOrbit_automorphic _
  have hS_indec : S.IsWedgeIndecomposable := by
    rw [SchurRing.isWedgeIndecomposable_iff]
    intro h
    exact (SchurRing.isWedgeIndecomposable_iff _).mp
      (isWedgeIndecomposable_discrete_prod hp3 hp32 _)
      ((SchurRing.isWedgeDecomposable_map_iff e.symm S₀).mp h)
  refine ⟨hS_aut, hS_indec, dvd_mul_right 4 3, by norm_num, ?_⟩
  rw [cyclotomicImage_le_iff]
  intro C hC
  obtain ⟨D, hD, rfl⟩ := (SchurRing.mem_map_classes_iff e.symm S₀).mp hC
  obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := (SchurRing.mem_prod_classes_iff _ _).mp hD
  rw [SchurRing.discrete_classes] at hC₁
  obtain ⟨a, rfl⟩ := hC₁
  let ζ := IsCyclotomicExtension.zeta (4 * 3) ℚ (CyclotomicField (4 * 3) ℚ)
  have hA_mem : cyclotomicChar (4 * 3) (e.symm (a, 1)) ∈ Algebra.adjoin ℚ {ζ ^ (4 * 3 / 4)} := by
    have hpow4 : (e.symm (a, 1)) ^ 4 = 1 := by
      rw [← map_pow]
      have ha4 : a ^ 4 = 1 := by
        have h0 : a ^ Nat.card (Multiplicative (ZMod 4)) = 1 := pow_card_eq_one'
        rwa [natCard_zmodMul 4] at h0
      rw [show (a, (1 : Multiplicative (ZMod 3))) ^ 4 = 1 from Prod.ext ha4 (one_pow 4), map_one]
    have hnsmul : (4 : ℕ) • (e.symm (a, 1)).toAdd = 0 := by
      have h1 : ((e.symm (a, 1)) ^ 4).toAdd = 0 := by rw [hpow4]; rfl
      simpa [toAdd_pow] using h1
    have hndvd : 12 ∣ 4 * (e.symm (a, 1)).toAdd.val :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [nsmul_eq_mul] using hnsmul)
    have h3dvd : 3 ∣ (e.symm (a, 1)).toAdd.val := by omega
    obtain ⟨t, ht⟩ := h3dvd
    rw [cyclotomicChar_apply, ht, pow_mul]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) t
  rw [SchurRing.trivial_classes_of_nontrivial] at hC₂
  rcases hC₂ with rfl | rfl
  · have himg : e.symm '' (({a} : Set (Multiplicative (ZMod 4))) ×ˢ
        ({(1 : Multiplicative (ZMod 3))} : Set (Multiplicative (ZMod 3)))) = {e.symm (a, 1)} := by
      ext x; simp
    rw [himg, setSum_singleton, cyclotomicRep_of, ← cyclotomicChar_apply]
    exact hA_mem
  · let b₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
    let b₂ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (2 : ZMod 3)
    have hcompl :
        ({(1 : Multiplicative (ZMod 3))} : Set (Multiplicative (ZMod 3)))ᶜ = {b₁, b₂} := by
      ext b
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      revert b; decide
    have himg : e.symm '' (({a} : Set (Multiplicative (ZMod 4))) ×ˢ
        ({(1 : Multiplicative (ZMod 3))} : Set (Multiplicative (ZMod 3)))ᶜ) =
        {e.symm (a, b₁), e.symm (a, b₂)} := by
      rw [hcompl]; ext x; constructor
      · rintro ⟨⟨u, v⟩, ⟨rfl, rfl | rfl⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨(a, b₁), ⟨rfl, Or.inl rfl⟩, rfl⟩
        · exact ⟨(a, b₂), ⟨rfl, Or.inr rfl⟩, rfl⟩
    have hne : e.symm (a, b₁) ≠ e.symm (a, b₂) := fun h ↦ by
      have hb : b₁ = b₂ := (Prod.ext_iff.mp (e.symm.injective h)).2
      exact absurd hb (by decide)
    rw [himg, cyclotomicRep_setSum,
      show (Set.toFinite ({e.symm (a, b₁), e.symm (a, b₂)} :
        Set (Multiplicative (ZMod (4 * 3))))).toFinset = {e.symm (a, b₁), e.symm (a, b₂)} by
        ext x; simp,
      Finset.sum_pair hne]
    let ω := cyclotomicChar (4 * 3) (e.symm (1, b₁))
    have hω3 : ω ^ 3 = 1 := by
      rw [← map_pow, ← map_pow]
      have hb3 : ((1 : Multiplicative (ZMod 4)), b₁) ^ 3 = 1 := by decide
      rw [hb3, map_one, map_one]
    have hω_ne : ω ≠ 1 := cyclotomicChar_ne_one_of_ne_one fun h ↦ by
      have hb1 : b₁ = 1 :=
        (Prod.ext_iff.mp (e.symm.injective (h.trans (map_one e.symm).symm))).2
      exact absurd hb1 (by decide)
    have hω_sum : ω + ω ^ 2 = -1 := by
      have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
        calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
          _ = 0 := by rw [hω3, sub_self]
      have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
      calc ω + ω ^ 2 = (1 + ω + ω ^ 2) - 1 := by ring
        _ = -1 := by rw [h0]; ring
    have hval : cyclotomicChar (4 * 3) (e.symm (a, b₁)) +
        cyclotomicChar (4 * 3) (e.symm (a, b₂)) = -cyclotomicChar (4 * 3) (e.symm (a, 1)) := by
      have hb2_eq : b₂ = b₁ ^ 2 := by decide
      have h1 : e.symm (a, b₁) = e.symm (a, 1) * e.symm (1, b₁) := by
        rw [← map_mul]; congr 1; simp
      have h2 : e.symm (a, b₂) = e.symm (a, 1) * (e.symm (1, b₁)) ^ 2 := by
        rw [← map_pow, ← map_mul, hb2_eq]; congr 1; simp
      rw [h1, h2, map_mul, map_mul, map_pow]
      change cyclotomicChar (4 * 3) (e.symm (a, 1)) * ω +
          cyclotomicChar (4 * 3) (e.symm (a, 1)) * ω ^ 2 = _
      rw [← mul_add, hω_sum, mul_neg_one]
    rw [← cyclotomicChar_apply, ← cyclotomicChar_apply, hval]
    exact Subalgebra.neg_mem _ hA_mem

/-- Every direct product `(SchurRing.trivial (Multiplicative (ZMod 4))).prod S'` over
$\mathcal{Z}_4 \times \mathcal{Z}_p$ (`p` an odd prime) fails to have `sub4pTwo p` as a subgroup,
and hence is not automorphic. -/
theorem not_isSubgroup_two_trivial_prod {p : ℕ} [NeZero p]
    (S' : SchurRing (Multiplicative (ZMod p))) :
    ¬ ((SchurRing.trivial (Multiplicative (ZMod 4))).prod S').IsSubgroup (sub4pTwo p) := by
  intro hsub
  have hC : ({(1 : Multiplicative (ZMod 4))}ᶜ ×ˢ {(1 : Multiplicative (ZMod p))}) ∈
      ((SchurRing.trivial (Multiplicative (ZMod 4))).prod S').classes :=
    (SchurRing.mem_prod_classes_iff _ S').mpr
      ⟨_, by rw [SchurRing.trivial_classes_of_nontrivial]; exact Or.inr rfl,
        {1}, S'.singleton_one_mem_classes, rfl⟩
  have hle := SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hsub _ hC
    ⟨(Multiplicative.ofAdd (2 : ZMod 4), 1),
      ⟨show Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 by decide, rfl⟩, by simp⟩
  have h1 := ((mem_sub4pTwo_iff _).mp (hle
    ⟨show Multiplicative.ofAdd (1 : ZMod 4) ≠ 1 by decide, rfl⟩ :
      (Multiplicative.ofAdd (1 : ZMod 4), 1) ∈ sub4pTwo p)).1
  dsimp only at h1
  rcases (mem_zmod4Subgroup2_iff _).mp h1 with h | h <;> exact absurd h (by decide)

/-- Every direct product `(SchurRing.trivial (Multiplicative (ZMod 4))).prod S'` over
$\mathcal{Z}_4 \times \mathcal{Z}_p$ (`p` an odd prime) is not automorphic. -/
theorem not_isAutomorphismOrbit_trivial_prod {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (S' : SchurRing (Multiplicative (ZMod p))) :
    ¬ ((SchurRing.trivial (Multiplicative (ZMod 4))).prod S').IsAutomorphismOrbit := fun h ↦
  not_isSubgroup_two_trivial_prod S' (isSubgroup_sub4pTwo_of_isAutomorphismOrbit hp hp2 h)

/-- Every direct product `(SchurRing.trivial (Multiplicative (ZMod 4))).prod S'` over
$\mathcal{Z}_4 \times \mathcal{Z}_p$ (`p` an odd prime) is wedge-indecomposable. -/
theorem isWedgeIndecomposable_trivial_prod {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (S' : SchurRing (Multiplicative (ZMod p))) :
    ((SchurRing.trivial (Multiplicative (ZMod 4))).prod S').IsWedgeIndecomposable := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
  rw [SchurRing.isWedgeIndecomposable_iff]
  intro hwedge
  obtain ⟨K, M, hKH, hK_bot, hM_top, hci⟩ :=
    (isWedgeDecomposable_iff_exists_isCosetInvariant _).mp hwedge
  have hnot2p : ¬ ((SchurRing.trivial (Multiplicative (ZMod 4))).prod S').IsSubgroup
      (sub4pTwoPrime p) := by
    intro hsub
    have hC : ({(1 : Multiplicative (ZMod 4))}ᶜ ×ˢ {(1 : Multiplicative (ZMod p))}) ∈
        ((SchurRing.trivial (Multiplicative (ZMod 4))).prod S').classes :=
      (SchurRing.mem_prod_classes_iff _ S').mpr
        ⟨_, by rw [SchurRing.trivial_classes_of_nontrivial]; exact Or.inr rfl,
          {1}, S'.singleton_one_mem_classes, rfl⟩
    have hle := SchurRing.isSubgroup_iff_forall_inter_nonempty_subset.mp hsub _ hC
      ⟨(Multiplicative.ofAdd (2 : ZMod 4), 1),
        ⟨show Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 by decide, rfl⟩, by simp⟩
    have h1 := (mem_sub4pTwoPrime_iff _).mp (hle
      ⟨show Multiplicative.ofAdd (1 : ZMod 4) ≠ 1 by decide, rfl⟩ :
        (Multiplicative.ofAdd (1 : ZMod 4), 1) ∈ sub4pTwoPrime p)
    dsimp only at h1
    rcases (mem_zmod4Subgroup2_iff _).mp h1 with h | h <;> exact absurd h (by decide)
  have hK_cases : K = sub4pFour p ∨ K = sub4pPrime p := by
    rcases subgroup_four_prime_cases hp hp2 K with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hK_bot
    · exact absurd hci.isSubgroup_left (not_isSubgroup_two_trivial_prod S')
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hci.isSubgroup_left hnot2p
    · exact absurd (top_unique hKH) hM_top
  have hM_cases : M = sub4pFour p ∨ M = sub4pPrime p := by
    rcases subgroup_four_prime_cases hp hp2 M with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (le_bot_iff.mp hKH) hK_bot
    · exact absurd hci.isSubgroup_right (not_isSubgroup_two_trivial_prod S')
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hci.isSubgroup_right hnot2p
    · exact absurd rfl hM_top
  rcases hK_cases with rfl | rfl <;> rcases hM_cases with rfl | rfl
  · obtain ⟨C₂, ⟨hC₂, hb₀C₂⟩, _⟩ := S'.isPartition_classes.2 b₀
    have hC : ({(1 : Multiplicative (ZMod 4))} ×ˢ C₂) ∈
        ((SchurRing.trivial (Multiplicative (ZMod 4))).prod S').classes :=
      (SchurRing.mem_prod_classes_iff _ S').mpr
        ⟨{1}, (SchurRing.trivial _).singleton_one_mem_classes, C₂, hC₂, rfl⟩
    have hnot : ¬ ({(1 : Multiplicative (ZMod 4))} ×ˢ C₂) ⊆ (sub4pFour p : Set (G4p p)) :=
      fun hsub ↦ hb₀ ((mem_sub4pFour_iff _).mp (hsub (a := (1, b₀)) ⟨rfl, hb₀C₂⟩))
    have hmem := hci.mul_mem hC hnot (x := (1, b₀)) ⟨rfl, hb₀C₂⟩
      (k := (Multiplicative.ofAdd (1 : ZMod 4), 1)) (by simp)
    have h1 : Multiplicative.ofAdd (1 : ZMod 4) = 1 := by simpa using hmem.1
    exact absurd h1 (by decide)
  · have hmem : (Multiplicative.ofAdd (1 : ZMod 4), (1 : Multiplicative (ZMod p))) ∈
        sub4pPrime p := hKH (by simp)
    have h1 := (mem_sub4pPrime_iff _).mp hmem; dsimp only at h1
    exact absurd h1 (by decide)
  · have hmem : ((1 : Multiplicative (ZMod 4)), b₀) ∈ sub4pFour p := hKH (by simp)
    exact hb₀ ((mem_sub4pFour_iff _).mp hmem)
  · have hC : ({(1 : Multiplicative (ZMod 4))}ᶜ ×ˢ {(1 : Multiplicative (ZMod p))}) ∈
        ((SchurRing.trivial (Multiplicative (ZMod 4))).prod S').classes :=
      (SchurRing.mem_prod_classes_iff _ S').mpr
        ⟨_, by rw [SchurRing.trivial_classes_of_nontrivial]; exact Or.inr rfl,
          {1}, S'.singleton_one_mem_classes, rfl⟩
    have hnot : ¬ ({(1 : Multiplicative (ZMod 4))}ᶜ ×ˢ {(1 : Multiplicative (ZMod p))}) ⊆
        (sub4pPrime p : Set (G4p p)) := fun hsub ↦ by
      have h1 := (mem_sub4pPrime_iff _).mp (hsub
        ⟨show Multiplicative.ofAdd (1 : ZMod 4) ≠ 1 by decide, rfl⟩ :
          (Multiplicative.ofAdd (1 : ZMod 4), 1) ∈ sub4pPrime p)
      dsimp only at h1
      exact absurd h1 (by decide)
    have hmem := hci.mul_mem hC hnot (x := (Multiplicative.ofAdd (1 : ZMod 4), 1))
      ⟨show Multiplicative.ofAdd (1 : ZMod 4) ≠ 1 by decide, rfl⟩ (k := (1, b₀)) (by simp)
    exact hb₀ (by simpa using hmem.2)

private lemma exists_prod_of_isNontrivialDirectProduct_four_mul_prime {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) {S : SchurRing (G4p p)} (hS : S.IsNontrivialDirectProduct) :
    ∃ (S₄ : SchurRing (Multiplicative (ZMod 4))) (Sp : SchurRing (Multiplicative (ZMod p))),
      S = S₄.prod Sp := by
  rw [SchurRing.isNontrivialDirectProduct_iff] at hS
  obtain ⟨K₁, K₂, _, _, e, S₁, S₂, rfl⟩ := hS
  have hcycG : IsCyclic (G4p p) := Group.isCyclic_prod_iff.mpr
    ⟨inferInstance, inferInstance, by
      rw [natCard_zmodMul 4, natCard_zmodMul p]; exact coprime_four_prime hp hp2⟩
  have hcycP : IsCyclic (K₁ × K₂) := e.isCyclic.mpr hcycG
  have hcopK : Nat.Coprime (Nat.card K₁) (Nat.card K₂) :=
    (Group.isCyclic_prod_iff.mp hcycP).2.2
  have hcard : Nat.card K₁ * Nat.card K₂ = 4 * p := by
    rw [← Nat.card_prod, Nat.card_congr e.toEquiv, Nat.card_prod,
      natCard_zmodMul 4, natCard_zmodMul p]
  have h1_gt : 1 < Nat.card K₁ := Finite.one_lt_card
  have h2_gt : 1 < Nat.card K₂ := Finite.one_lt_card
  have hcases : (Nat.card K₁ = 4 ∧ Nat.card K₂ = p) ∨ (Nat.card K₁ = p ∧ Nat.card K₂ = 4) := by
    have hp_dvd : p ∣ Nat.card K₁ * Nat.card K₂ := ⟨4, by rw [hcard, mul_comm]⟩
    rcases hp.dvd_mul.mp hp_dvd with hp1 | hp2'
    · right
      have hcop4 : Nat.Coprime (Nat.card K₂) p := hcopK.symm.coprime_dvd_right hp1
      have hk2_dvd4 : Nat.card K₂ ∣ 4 :=
        hcop4.dvd_of_dvd_mul_right ⟨Nat.card K₁, by rw [← hcard, mul_comm]⟩
      have hk2_not2 : Nat.card K₂ ≠ 2 := fun h2 ↦ by
        have h2_dvd1 : 2 ∣ Nat.card K₁ := by
          have : Nat.card K₁ * 2 = 4 * p := h2 ▸ hcard
          exact ⟨p, by omega⟩
        have h2_dvd2 : 2 ∣ Nat.card K₂ := h2 ▸ dvd_rfl
        exact absurd (Nat.dvd_gcd h2_dvd1 h2_dvd2) (by rw [hcopK.gcd_eq_one]; decide)
      have hk2_eq4 : Nat.card K₂ = 4 := by
        have hle := Nat.le_of_dvd (by decide) hk2_dvd4
        interval_cases h : Nat.card K₂ <;> omega
      exact ⟨by rw [hk2_eq4] at hcard; omega, hk2_eq4⟩
    · left
      have hcop4 : Nat.Coprime (Nat.card K₁) p := hcopK.coprime_dvd_right hp2'
      have hk1_dvd4 : Nat.card K₁ ∣ 4 :=
        hcop4.dvd_of_dvd_mul_right ⟨Nat.card K₂, hcard.symm⟩
      have hk1_not2 : Nat.card K₁ ≠ 2 := fun h2 ↦ by
        have h2_dvd2 : 2 ∣ Nat.card K₂ := by
          have : 2 * Nat.card K₂ = 4 * p := h2 ▸ hcard
          exact ⟨p, by omega⟩
        have h2_dvd1 : 2 ∣ Nat.card K₁ := h2 ▸ dvd_rfl
        exact absurd (Nat.dvd_gcd h2_dvd1 h2_dvd2) (by rw [hcopK.gcd_eq_one]; decide)
      have hk1_eq4 : Nat.card K₁ = 4 := by
        have hle := Nat.le_of_dvd (by decide) hk1_dvd4
        interval_cases h : Nat.card K₁ <;> omega
      exact ⟨hk1_eq4, by rw [hk1_eq4] at hcard; omega⟩
  have hbuild : ∀ {U V : Type} [CommGroup U] [Finite U] [CommGroup V] [Finite V]
      (hU : Nat.card U = 4) (hV : Nat.card V = p) (SU : SchurRing U) (SV : SchurRing V)
      (f : U × V ≃* G4p p),
      ∃ (S₄ : SchurRing (Multiplicative (ZMod 4))) (Sp : SchurRing (Multiplicative (ZMod p))),
        (SU.prod SV).map f = S₄.prod Sp := by
    intro U V _ _ _ _ hU hV SU SV f
    let _ : Fintype U := Fintype.ofFinite U
    let _ : Fintype V := Fintype.ofFinite V
    have hf1 : ∀ u : U, (f (u, 1)).2 = 1 := fun u ↦ by
      have hu4 : u ^ 4 = 1 := by
        have h0 : u ^ Nat.card U = 1 := pow_card_eq_one'; rwa [hU] at h0
      have h4 : (f (u, 1)).2 ^ 4 = 1 := by
        have h := congrArg (fun x : G4p p ↦ x.2) (map_pow f (u, 1) 4)
        have hu1 : (u, (1 : V)) ^ 4 = 1 := Prod.ext hu4 (one_pow 4)
        rw [hu1, map_one] at h; exact h.symm
      have hp' : (f (u, 1)).2 ^ p = 1 := by
        have h0 : (f (u, 1)).2 ^ Nat.card (Multiplicative (ZMod p)) = 1 := pow_card_eq_one'
        rwa [natCard_zmodMul p] at h0
      exact eq_one_of_pow_four_pow_prime hp hp2 h4 hp'
    have hf2 : ∀ v : V, (f (1, v)).1 = 1 := fun v ↦ by
      have hvp : v ^ p = 1 := by
        have h0 : v ^ Nat.card V = 1 := pow_card_eq_one'; rwa [hV] at h0
      have hp' : (f (1, v)).1 ^ p = 1 := by
        have h := congrArg (fun x : G4p p ↦ x.1) (map_pow f (1, v) p)
        have hv1 : ((1 : U), v) ^ p = 1 := Prod.ext (one_pow p) hvp
        rw [hv1, map_one] at h; exact h.symm
      have h4 : (f (1, v)).1 ^ 4 = 1 := by
        have h0 : (f (1, v)).1 ^ Nat.card (Multiplicative (ZMod 4)) = 1 := pow_card_eq_one'
        rwa [natCard_zmodMul 4] at h0
      exact eq_one_of_pow_four_pow_prime hp hp2 h4 hp'
    let g₁ : U →* Multiplicative (ZMod 4) :=
      { toFun := fun u ↦ (f (u, 1)).1
        map_one' := by change (f 1).1 = 1; rw [map_one]; rfl
        map_mul' := fun u₁ u₂ ↦ by
          have hm : (u₁ * u₂, (1 : V)) = (u₁, 1) * (u₂, 1) := Prod.ext rfl (mul_one 1).symm
          rw [hm, map_mul]; rfl }
    let g₂ : V →* Multiplicative (ZMod p) :=
      { toFun := fun v ↦ (f (1, v)).2
        map_one' := by change (f 1).2 = 1; rw [map_one]; rfl
        map_mul' := fun v₁ v₂ ↦ by
          have hm : ((1 : U), v₁ * v₂) = (1, v₁) * (1, v₂) := Prod.ext (mul_one 1).symm rfl
          rw [hm, map_mul]; rfl }
    have hg₁_inj : Function.Injective g₁ := by
      rw [injective_iff_map_eq_one]; intro u hu
      exact (Prod.ext_iff.mp (f.injective ((Prod.ext hu (hf1 u)).trans (map_one f).symm))).1
    have hg₂_inj : Function.Injective g₂ := by
      rw [injective_iff_map_eq_one]; intro v hv
      exact (Prod.ext_iff.mp (f.injective ((Prod.ext (hf2 v) hv).trans (map_one f).symm))).2
    let e₁ : U ≃* Multiplicative (ZMod 4) := MulEquiv.ofBijective g₁
      ⟨hg₁_inj, ((Fintype.bijective_iff_injective_and_card g₁).mpr
        ⟨hg₁_inj, by simp [← Nat.card_eq_fintype_card, hU, natCard_zmodMul 4]⟩).2⟩
    let e₂ : V ≃* Multiplicative (ZMod p) := MulEquiv.ofBijective g₂
      ⟨hg₂_inj, ((Fintype.bijective_iff_injective_and_card g₂).mpr
        ⟨hg₂_inj, by simp [← Nat.card_eq_fintype_card, hV, natCard_zmodMul p]⟩).2⟩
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
    exact ⟨SU.map e₁, SV.map e₂, by rw [hf_eq, SchurRing.map_prodCongr_prod]⟩
  rcases hcases with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · exact hbuild hk1 hk2 S₁ S₂ e
  · have hswap : S₁.prod S₂ =
        (S₂.prod S₁).map (MulEquiv.prodComm (M := K₂) (N := K₁)) := by
      have hcomm : ∀ (A : Set K₁) (B : Set K₂),
          (MulEquiv.prodComm (M := K₂) (N := K₁)) '' (B ×ˢ A) = A ×ˢ B := fun A B ↦ by
        ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_prod, Prod.exists]
        exact ⟨fun ⟨b, a, ⟨hb, ha⟩, h⟩ ↦ by cases h; exact ⟨ha, hb⟩,
          fun ⟨ha, hb⟩ ↦ ⟨y, x, ⟨hb, ha⟩, rfl⟩⟩
      apply SchurRing.ext_classes; ext C
      rw [SchurRing.mem_prod_classes_iff, SchurRing.mem_map_classes_iff]
      constructor
      · rintro ⟨A, hA, B, hB, hC⟩
        subst hC
        exact ⟨B ×ˢ A,
          (SchurRing.mem_prod_classes_iff S₂ S₁).mpr ⟨B, hB, A, hA, rfl⟩, hcomm A B⟩
      · rintro ⟨D, hD, hC⟩
        subst hC
        obtain ⟨B, hB, A, hA, hD'⟩ := (SchurRing.mem_prod_classes_iff S₂ S₁).mp hD
        subst hD'
        exact ⟨A, hA, B, hB, hcomm A B⟩
    rw [hswap, ← SchurRing.map_trans]
    exact hbuild hk2 hk1 S₂ S₁ ((MulEquiv.prodComm (M := K₂) (N := K₁)).trans e)

private lemma trivial_zmod4_prod_injective {p : ℕ} [NeZero p] :
    Function.Injective (fun S' : SchurRing (Multiplicative (ZMod p)) ↦
      (SchurRing.trivial (Multiplicative (ZMod 4))).prod S') := by
  intro S₁ S₂ hEq
  have h1 := SchurRing.subring_range_inr_prod (SchurRing.trivial (Multiplicative (ZMod 4))) S₁
  have h2 := SchurRing.subring_range_inr_prod (SchurRing.trivial (Multiplicative (ZMod 4))) S₂
  let e : Multiplicative (ZMod p) ≃*
      MonoidHom.range (MonoidHom.inr (Multiplicative (ZMod 4)) (Multiplicative (ZMod p))) :=
    MulEquiv.ofBijective (MonoidHom.inr _ _).rangeRestrict
      ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).2, fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
  have hsub : (S₁.map e) = (S₂.map e) := by
    rw [← h1, ← h2]
    congr 1
  simpa only [SchurRing.map_symm_map] using congrArg (SchurRing.map e.symm) hsub

/-- For an odd prime `p`, the number of wedge-indecomposable Schur rings over
$\mathcal{Z}_4 \times \mathcal{Z}_p$ equals $1 + |\mathcal{L}(\mathrm{Aut}(\mathcal{Z}_{4p}))|$. -/
theorem natCard_wedgeIndecomposable_four_mul_prime {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {S : SchurRing (Multiplicative (ZMod 4) × Multiplicative (ZMod p)) //
        S.IsWedgeIndecomposable} =
      1 + Nat.card (Subgroup (MulAut (Multiplicative (ZMod (4 * p))))) := by
  classical
  have hcycG : IsCyclic (G4p p) := Group.isCyclic_prod_iff.mpr
    ⟨inferInstance, inferInstance, by
      rw [natCard_zmodMul 4, natCard_zmodMul p]; exact coprime_four_prime hp hp2⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let isBottom : Subgroup (MulAut (G4p p)) → Prop := fun H ↦
    ∃ K : Subgroup (MulAut (Multiplicative (ZMod p))), H = subgroupAutProd ⊤ K
  let Kof : Subgroup (MulAut (G4p p)) → Subgroup (MulAut (Multiplicative (ZMod p))) :=
    fun H ↦ H.comap (mulAutProdHom.comp (MonoidHom.inr _ _))
  have hKof_eq : ∀ K : Subgroup (MulAut (Multiplicative (ZMod p))),
      Kof (subgroupAutProd (⊤ : Subgroup (MulAut (Multiplicative (ZMod 4)))) K) = K := by
    intro K; ext φp
    change mulAutProdHom (1, φp) ∈ subgroupAutProd ⊤ K ↔ φp ∈ K
    rw [mem_subgroupAutProd_iff]
    exact ⟨fun ⟨_, _, ψp, hψp, hprod⟩ ↦ by
        have h2 : ψp = φp := (Prod.ext_iff.mp (mulAutProdHom_injective hprod)).2
        exact h2 ▸ hψp,
      fun h ↦ ⟨1, trivial, φp, h, rfl⟩⟩
  have hnot_bot_indec : ∀ H : Subgroup (MulAut (G4p p)), ¬ isBottom H →
      (SchurRing.automorphic H).IsWedgeIndecomposable := by
    intro H hnb
    by_cases hdiag : IsDiagonalAutSubgroup H
    · exact isWedgeIndecomposable_automorphic_of_isDiagonal hp hp2 hdiag
    · rw [isDiagonalAutSubgroup_iff] at hdiag; push Not at hdiag
      obtain ⟨H₄, Hp, rfl⟩ := hdiag
      rcases subgroup_mulAut_zmod4_cases H₄ with rfl | rfl
      · rw [SchurRing.automorphic_subgroupAutProd, SchurRing.automorphic_bot_eq_discrete]
        exact isWedgeIndecomposable_discrete_prod hp hp2 _
      · exact absurd ⟨Hp, rfl⟩ hnb
  let F : Unit ⊕ Subgroup (MulAut (G4p p)) →
      {S : SchurRing (G4p p) // S.IsWedgeIndecomposable} := fun x ↦
    match x with
    | Sum.inl () => ⟨SchurRing.trivial (G4p p), isWedgeIndecomposable_trivial_four_mul_prime⟩
    | Sum.inr H =>
      if h : isBottom H then
        ⟨(SchurRing.trivial (Multiplicative (ZMod 4))).prod (SchurRing.automorphic (Kof H)),
          isWedgeIndecomposable_trivial_prod hp hp2 _⟩
      else
        ⟨SchurRing.automorphic H, hnot_bot_indec H h⟩
  have htriv_not_four : ¬ (SchurRing.trivial (G4p p)).IsSubgroup (sub4pFour p) := by
    obtain ⟨b₀, hb₀⟩ := exists_ne (1 : Multiplicative (ZMod p))
    exact not_isSubgroup_trivial
      (fun hbot ↦ by
        have hmem : (Multiplicative.ofAdd (1 : ZMod 4), (1 : Multiplicative (ZMod p))) ∈
            (⊥ : Subgroup (G4p p)) := hbot ▸ (mem_sub4pFour_iff _).mpr rfl
        have h1 : Multiplicative.ofAdd (1 : ZMod 4) = 1 :=
          (Prod.ext_iff.mp (Subgroup.mem_bot.mp hmem)).1
        exact absurd h1 (by decide))
      (fun htop ↦ hb₀ ((mem_sub4pFour_iff ((1 : Multiplicative (ZMod 4)), b₀)).mp
        (htop.symm ▸ Subgroup.mem_top _)))
  have hbij : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hval := Subtype.ext_iff.mp hxy
      cases x with
      | inl u =>
        cases y with
        | inl v => rfl
        | inr H =>
          dsimp only [F] at hval
          split_ifs at hval with h
          · dsimp only at hval
            exact absurd (hval ▸ (sub4pFour_def p).symm ▸ isSubgroup_top_prod_bot_prod _ _)
              htriv_not_four
          · dsimp only at hval
            exact absurd (hval ▸ isSubgroup_sub4pFour_of_isAutomorphismOrbit hp hp2
              (SchurRing.isAutomorphismOrbit_automorphic H)) htriv_not_four
      | inr H₁ =>
        cases y with
        | inl v =>
          dsimp only [F] at hval
          split_ifs at hval with h
          · dsimp only at hval
            exact absurd (hval.symm ▸ (sub4pFour_def p).symm ▸ isSubgroup_top_prod_bot_prod _ _)
              htriv_not_four
          · dsimp only at hval
            exact absurd (hval.symm ▸ isSubgroup_sub4pFour_of_isAutomorphismOrbit hp hp2
              (SchurRing.isAutomorphismOrbit_automorphic H₁)) htriv_not_four
        | inr H₂ =>
          congr 1
          dsimp only [F] at hval
          split_ifs at hval with h1 h2
          · dsimp only at hval
            obtain ⟨K₁, rfl⟩ := h1
            obtain ⟨K₂, rfl⟩ := h2
            rw [hKof_eq, hKof_eq] at hval
            have hKeq := SchurRing.automorphic_injective_of_isCyclic _
              (trivial_zmod4_prod_injective hval)
            rw [hKeq]
          · dsimp only at hval
            exact absurd (hval ▸ isSubgroup_sub4pTwo_of_isAutomorphismOrbit hp hp2
              (SchurRing.isAutomorphismOrbit_automorphic H₂))
              (not_isSubgroup_two_trivial_prod _)
          · dsimp only at hval
            exact absurd (hval.symm ▸ isSubgroup_sub4pTwo_of_isAutomorphismOrbit hp hp2
              (SchurRing.isAutomorphismOrbit_automorphic H₁))
              (not_isSubgroup_two_trivial_prod _)
          · dsimp only at hval
            exact SchurRing.automorphic_injective_of_isCyclic (G4p p) hval
    · rintro ⟨S, hS⟩
      by_cases htriv : S = SchurRing.trivial (G4p p)
      · exact ⟨Sum.inl (), Subtype.ext htriv.symm⟩
      · rcases S.cyclic_classification_of_ne_trivial htriv with haut | hprod | hwedge
        · obtain ⟨H, rfl⟩ := (SchurRing.isAutomorphismOrbit_iff S).mp haut
          have hnb : ¬ isBottom H := by
            rintro ⟨K, rfl⟩
            rw [SchurRing.automorphic_subgroupAutProd, ← zmod4Wedge_eq_automorphic_top] at hS
            exact (SchurRing.isWedgeIndecomposable_iff _).mp hS
              (isWedgeDecomposable_zmod4Wedge_prod _)
          exact ⟨Sum.inr H, Subtype.ext (by simp [F, hnb])⟩
        · obtain ⟨S₄, Sp, rfl⟩ :=
            exists_prod_of_isNontrivialDirectProduct_four_mul_prime hp hp2 hprod
          have hSp_aut : Sp.IsAutomorphismOrbit := by
            rw [SchurRing.isAutomorphismOrbit_iff_supercharacter]
            have hp_card : (Nat.card (Multiplicative (ZMod p))).Prime := by
              rw [natCard_zmodMul]; exact hp
            exact SupercharacterTheory.isAutomorphismOrbit_of_prime_card hp_card _
          obtain ⟨K, rfl⟩ := (SchurRing.isAutomorphismOrbit_iff Sp).mp hSp_aut
          rcases schurRing_zmod4_cases S₄ with rfl | rfl | rfl
          · refine ⟨Sum.inr (subgroupAutProd ⊤ K), Subtype.ext ?_⟩
            have hb : isBottom (subgroupAutProd ⊤ K) := ⟨K, rfl⟩
            simp [F, hb, hKof_eq]
          · exact False.elim ((SchurRing.isWedgeIndecomposable_iff _).mp hS
              (isWedgeDecomposable_zmod4Wedge_prod _))
          · let H := subgroupAutProd
              (⊥ : Subgroup (MulAut (Multiplicative (ZMod 4)))) K
            have hnb : ¬ isBottom H := by
              rintro ⟨K', hEq⟩
              have hinv : mulAutProdHom (MulEquiv.inv _, 1) ∈ H := by
                rw [hEq]
                exact (mem_subgroupAutProd_iff ⊤ K').mpr
                  ⟨MulEquiv.inv _, trivial, 1, K'.one_mem, rfl⟩
              obtain ⟨φ₄, hφ₄, φp, _, hprod⟩ := (mem_subgroupAutProd_iff ⊥ K).mp hinv
              have h1 : φ₄ = MulEquiv.inv _ := (Prod.ext_iff.mp (mulAutProdHom_injective hprod)).1
              rw [Subgroup.mem_bot.mp hφ₄] at h1
              exact absurd
                (DFunLike.congr_fun h1 (Multiplicative.ofAdd (1 : ZMod 4))) (by decide)
            refine ⟨Sum.inr H, Subtype.ext ?_⟩
            simp [F, hnb, H, SchurRing.automorphic_subgroupAutProd,
              SchurRing.automorphic_bot_eq_discrete]
        · exact False.elim ((SchurRing.isWedgeIndecomposable_iff _).mp hS hwedge)
  have heAut :
      Subgroup (MulAut (G4p p)) ≃ Subgroup (MulAut (Multiplicative (ZMod (4 * p)))) :=
    let eA := autConjEquiv (crt4pEquiv hp hp2).symm
    { toFun := fun H ↦ H.map eA.toMonoidHom
      invFun := fun K ↦ K.comap eA.toMonoidHom
      left_inv := fun H ↦ by ext x; simp
      right_inv := fun K ↦ by
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
          fun hy ↦ ⟨eA.symm y, by simpa using hy, eA.apply_symm_apply y⟩⟩ }
  rw [← Nat.card_congr (Equiv.ofBijective F hbij), Nat.card_sum, Nat.card_unique,
    Nat.card_congr heAut]

end WedgeIndecomposableClassification

section MainTheoremAndCorollaries

private lemma ne_two_of_odd {p : ℕ} (hp_odd : Odd p) : p ≠ 2 := by
  obtain ⟨m, rfl⟩ := hp_odd; omega

/-- Cleared-denominator natural-number form of the Schur ring counting formula for cyclic groups of
order `4 * p`: for an odd prime `p = 2 ^ k * a + 1` with `a` odd,
$\Omega(4p)(k + 1) = (15k + 14) d(p - 1) + 3(k + 1)$. -/
theorem schurRingCount_four_mul_prime_nat {p k a : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (ha : Odd a) (hp_eq : p = 2 ^ k * a + 1) :
    schurRingCount (4 * p) * (k + 1) =
      (15 * k + 14) * (p - 1).divisors.card + 3 * (k + 1) := by
  classical
  have hp2 : p ≠ 2 := ne_two_of_odd hp_odd
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (4 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  have hsplit : Nat.card (SchurRing (G4p p)) =
      Nat.card {S : SchurRing (G4p p) // S.IsWedgeDecomposable} +
        Nat.card {S : SchurRing (G4p p) // S.IsWedgeIndecomposable} := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun S : SchurRing (G4p p) ↦ S.IsWedgeDecomposable)),
      Nat.card_sum]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun S ↦
      (SchurRing.isWedgeIndecomposable_iff S).symm)
  have hcount : schurRingCount (4 * p) =
      12 * (p - 1).divisors.card + 3 +
        Nat.card (Subgroup (MulAut (Multiplicative (ZMod (4 * p))))) := by
    rw [schurRingCount_def (4 * p), natCard_schurRing_eq_of_mulEquiv (crt4pEquiv hp hp2), hsplit,
      natCard_wedgeDecomposable_four_mul_prime hp hp2,
      natCard_wedgeIndecomposable_four_mul_prime hp hp2, schurRingCount_prime p hp]
    omega
  have haut := natCard_subgroup_mulAut_four_mul_prime hp hp2 ha hp_eq
  rw [hcount, add_mul, haut]
  ring

/-- Rational form of the Schur ring counting formula for cyclic groups of order `4 * p`: for an odd
prime `p = 2 ^ k * a + 1` with `a` odd,
$\Omega(4p) = \frac{15k + 14}{k + 1} d(p - 1) + 3$. -/
theorem schurRingCount_four_mul_prime {p k a : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (ha : Odd a) (hp_eq : p = 2 ^ k * a + 1) :
    (schurRingCount (4 * p) : ℚ) =
      ((15 * k + 14 : ℚ) / (k + 1 : ℚ)) * ((p - 1).divisors.card : ℚ) + 3 := by
  have hq : (schurRingCount (4 * p) : ℚ) * ((k : ℚ) + 1) =
      (15 * (k : ℚ) + 14) * ((p - 1).divisors.card : ℚ) + 3 * ((k : ℚ) + 1) := by
    exact_mod_cast schurRingCount_four_mul_prime_nat hp hp_odd ha hp_eq
  have hden : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  linarith

/-- Fermat-prime specialization: for any odd Fermat prime `p = 2 ^ k + 1`,
$\Omega(4p) = 15k + 17$. -/
theorem schurRingCount_four_mul_fermat {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hp_eq : p = 2 ^ k + 1) :
    schurRingCount (4 * p) = 15 * k + 17 := by
  have hnat := schurRingCount_four_mul_prime_nat (k := k) (a := 1) hp hp_odd ⟨0, rfl⟩
    (by simpa using hp_eq)
  have hdiv : (p - 1).divisors.card = k + 1 := by
    rw [hp_eq, Nat.add_sub_cancel, Nat.divisors_prime_pow Nat.prime_two k,
      Finset.card_map, Finset.card_range]
  rw [hdiv] at hnat
  exact Nat.mul_right_cancel (Nat.succ_pos k) (by linarith)

/-- Safe-prime specialization: for any safe prime `p = 2r + 1` (`r` an odd prime),
$\Omega(4p) = 61$. -/
theorem schurRingCount_four_mul_safe {p : ℕ} (hp : IsSafePrime p) :
    schurRingCount (4 * p) = 61 := by
  have hdiv : (p - 1).divisors.card = 4 := hp.card_divisors_sub_one
  obtain ⟨hp_prime, r, hr, hr2, rfl⟩ := (isSafePrime_iff p).mp hp
  have hr_odd : Odd r := Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left hr2)
  have hp_odd : Odd (2 * r + 1) := ⟨r, rfl⟩
  have hnat := schurRingCount_four_mul_prime_nat (k := 1) hp_prime hp_odd hr_odd (by ring)
  rw [hdiv] at hnat
  omega

private lemma isSafePrime_7 : IsSafePrime 7 :=
  (isSafePrime_iff 7).mpr ⟨by norm_num, 3, by norm_num, by norm_num, by norm_num⟩

private lemma isSafePrime_11 : IsSafePrime 11 :=
  (isSafePrime_iff 11).mpr ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num⟩

private lemma isSafePrime_23 : IsSafePrime 23 :=
  (isSafePrime_iff 23).mpr ⟨by norm_num, 11, by norm_num, by norm_num, by norm_num⟩

private lemma count_four_mul (p k a d n : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (ha : Odd a) (hp_eq : p = 2 ^ k * a + 1) (hd : (p - 1).divisors.card = d)
    (hcalc : n * (k + 1) = (15 * k + 14) * d + 3 * (k + 1)) :
    schurRingCount (4 * p) = n := by
  have h := schurRingCount_four_mul_prime_nat hp hp_odd ha hp_eq
  rw [hd] at h
  exact Nat.mul_right_cancel (Nat.succ_pos k) (h.trans hcalc.symm)

/-- Exact values of $\Omega(4p)$ for all eight integers of the form $4p < 100$ with $p$ an odd
prime. -/
theorem table_four_mul_prime_values :
    schurRingCount 12 = 32 ∧ schurRingCount 20 = 47 ∧ schurRingCount 28 = 61 ∧
    schurRingCount 44 = 61 ∧ schurRingCount 52 = 91 ∧ schurRingCount 68 = 77 ∧
    schurRingCount 76 = 90 ∧ schurRingCount 92 = 61 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact schurRingCount_four_mul_fermat (p := 3) (k := 1)
      (by norm_num) ⟨1, rfl⟩ (by norm_num)
  · exact schurRingCount_four_mul_fermat (p := 5) (k := 2)
      (by norm_num) ⟨2, rfl⟩ (by norm_num)
  · exact schurRingCount_four_mul_safe isSafePrime_7
  · exact schurRingCount_four_mul_safe isSafePrime_11
  · exact count_four_mul 13 2 3 6 91 (by norm_num) ⟨6, rfl⟩ ⟨1, rfl⟩
      (by norm_num) (by decide) (by norm_num)
  · exact schurRingCount_four_mul_fermat (p := 17) (k := 4)
      (by norm_num) ⟨8, rfl⟩ (by norm_num)
  · exact count_four_mul 19 1 9 6 90 (by norm_num) ⟨9, rfl⟩ ⟨4, rfl⟩
      (by norm_num) (by decide) (by norm_num)
  · exact schurRingCount_four_mul_safe isSafePrime_23

end MainTheoremAndCorollaries

end Papers.arxiv_2005_06373
