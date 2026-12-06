module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Combined Algebraic
   Properties in Gaussian and Quaternion Ring", arXiv:2010.10306,
   https://arxiv.org/abs/2010.10306v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2010_10306/README.md.
-/

public import Papers.arxiv_2010_10306.Defs
public import Mathlib.Algebra.Quaternion
public import PaperLib.NumberTheory.QuadraticForm.LipschitzQuaternion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval

/-!
# Combined Additive and Multiplicative Structures in Lipschitz Integer Quaternions

This module formalizes Section 3 of Aninda Chakraborty, *Combined Algebraic Properties in Gaussian
and Quaternion Ring* (`arXiv:2010.10306`), working directly on the canonical ring of Lipschitz
integer quaternions `ℍ[ℤ]` (`Quaternion ℤ`).

## Main declarations

- `interleaveLipschitz`, `interleaveLipschitz_def`, `interleaveLipschitz_four_mul_add_one`,
  `interleaveLipschitz_four_mul_add_two`, `interleaveLipschitz_four_mul_add_two_eq_basisI`,
  `interleaveLipschitz_four_mul_add_three`, `interleaveLipschitz_four_mul_add_three_eq_basisJ`,
  `interleaveLipschitz_four_mul`, `interleaveLipschitz_four_mul_eq_basisK`,
  `interleaveLipschitz_four_mul_add_four`, `interleaveLipschitz_prod_subset_tailFinsetSums`,
  `interleaveLipschitz_prod_subset_finiteSums`, `isMinimalSeq_interleaveLipschitz`: 4-way
  interleaving of a minimal sequence in `ℤ` into a minimal sequence in `ℍ[ℤ]`.
- `lipschitz_normSq_pos`, `lipschitz_mul_ne_zero`, `lipschitz_leftMul_syndetic`,
  `lipschitz_rightMul_syndetic`: positivity of the reduced norm on nonzero elements, absence of
  zero divisors, and additive syndeticity of nonzero left and right principal ideals `a * ℍ[ℤ]` and
  `ℍ[ℤ] * b` via coordinatewise Euclidean division by `a.normSq`.
- `isAddCentralSet_leftMul_lipschitz`, `isAddCentralSet_rightMul_lipschitz`,
  `isAddCentralSet_twoSidedMul_lipschitz`: preservation of additively central sets under left,
  right, and two-sided multiplication by nonzero Lipschitz quaternions.
- `isAddCentralStarSet_leftMulPreimage_lipschitz`,
  `isAddCentralStarSet_rightMulPreimage_lipschitz`,
  `isAddCentralStarSet_twoSidedMulPreimage_lipschitz`: repaired preservation of additively
  $\mathrm{central}^\ast$ sets under multiplicative preimages for nonzero `a, b : ℍ[ℤ]`.
- `isAddCentralStarSet_ne_zero_lipschitz`,
  `not_isAddCentralStarSet_zero_leftMulPreimage_lipschitz`,
  `not_isAddCentralStarSet_zero_rightMulPreimage_lipschitz`,
  `not_isAddCentralStarSet_zero_twoSidedMulPreimage_lipschitz`,
  `not_isAddCentralStarSet_twoSidedMulPreimage_zero_lipschitz`: counterexamples demonstrating
  necessity of the nonzero hypotheses `a ≠ 0` and `b ≠ 0`.
- `centralStar_minimalSeq_allProducts_sum_lipschitz`,
  `centralStar_minimalSeq_fs_and_ap_mul_lipschitz`,
  `centralStar_minimalSeq_fs_union_ap_lipschitz`: sum-subsystem theorems combining finite sums
  and all-order products (`AP`) inside any additively $\mathrm{central}^\ast$ set of `ℍ[ℤ]`.
- `isMinimalSeq_pnatCast_int`, `exists_nontrivial_lipschitz_main_witnesses`: intended-domain joint
  non-vacuity witnesses inhabiting the main theorems with a minimal sequence and a proper
  additively $\mathrm{central}^\ast$ subset of `ℍ[ℤ]`.

## Source correspondence

- `main.tex` (`arXiv:2010.10306`, Section 3):
  - Lines 599–611: `interleaveLipschitz`, `interleaveLipschitz_prod_subset_tailFinsetSums`,
    `isMinimalSeq_interleaveLipschitz`.
  - Lines 612–630 (Lemma 3.1): `isAddCentralSet_leftMul_lipschitz`,
    `isAddCentralSet_rightMul_lipschitz`, `isAddCentralSet_twoSidedMul_lipschitz`.
  - Lines 631–646 (Lemma 3.2): `isAddCentralStarSet_leftMulPreimage_lipschitz`,
    `isAddCentralStarSet_rightMulPreimage_lipschitz`,
    `isAddCentralStarSet_twoSidedMulPreimage_lipschitz` (repaired with `a ≠ 0` / `b ≠ 0`),
    together with the counterexamples at `0`.
  - Lines 658–730 (Theorem 3.4): `centralStar_minimalSeq_allProducts_sum_lipschitz` and
    `centralStar_minimalSeq_fs_and_ap_mul_lipschitz`.
  - Lines 731–761 (Theorem 3.5): `centralStar_minimalSeq_fs_union_ap_lipschitz`.

## Formalization Notes

Lemma 3.2 (`main.tex:631-646`) omits the nonzero assumptions `a ≠ 0` and `b ≠ 0`. When `a = 0` or
`b = 0`, the proper additively $\mathrm{central}^\ast$ set `{q : ℍ[ℤ] | q ≠ 0}` has empty preimage
`0⁻¹ A`, `A 0⁻¹`, or `0⁻¹ A b⁻¹` / `a⁻¹ A 0⁻¹`, which is not $\mathrm{central}^\ast$. The repaired
lemmas require `a ≠ 0` and `b ≠ 0` and are accompanied by explicit counterexamples at `0`.
-/

@[expose] public section

namespace Papers.arxiv_2010_10306

open scoped Quaternion PaperLib.UltrafilterSemigroup

/-! ### 1. Minimal Sequence Interleaving in `ℍ[ℤ]` -/

section MinimalSeqInterleaving

/-- Four-way interleaving of an integer sequence `x : ℕ+ → ℤ` into `ℍ[ℤ]` given by
`w_{4p+1} = x_{p+1}`, `w_{4p+2} = i x_{p+1}`, `w_{4p+3} = j x_{p+1}`, and `w_{4p} = k x_p`. -/
def interleaveLipschitz (x : ℕ+ → ℤ) (n : ℕ+) : ℍ[ℤ] :=
  if h₁ : (n : ℕ) % 4 = 1 then ⟨x ⟨(n : ℕ) / 4 + 1, Nat.succ_pos _⟩, 0, 0, 0⟩
  else if h₂ : (n : ℕ) % 4 = 2 then ⟨0, x ⟨(n : ℕ) / 4 + 1, Nat.succ_pos _⟩, 0, 0⟩
  else if h₃ : (n : ℕ) % 4 = 3 then ⟨0, 0, x ⟨(n : ℕ) / 4 + 1, Nat.succ_pos _⟩, 0⟩
  else ⟨0, 0, 0, x ⟨(n : ℕ) / 4, by
    have hn : 0 < (n : ℕ) := n.pos
    have hlt : (n : ℕ) % 4 < 4 := Nat.mod_lt (n : ℕ) (by decide)
    exact Nat.div_pos (by omega) (by decide)⟩⟩

/-- Definitional unfolding of `interleaveLipschitz`. -/
theorem interleaveLipschitz_def (x : ℕ+ → ℤ) (n : ℕ+) :
    interleaveLipschitz x n =
      if h₁ : (n : ℕ) % 4 = 1 then ⟨x ⟨(n : ℕ) / 4 + 1, Nat.succ_pos _⟩, 0, 0, 0⟩
      else if h₂ : (n : ℕ) % 4 = 2 then ⟨0, x ⟨(n : ℕ) / 4 + 1, Nat.succ_pos _⟩, 0, 0⟩
      else if h₃ : (n : ℕ) % 4 = 3 then ⟨0, 0, x ⟨(n : ℕ) / 4 + 1, Nat.succ_pos _⟩, 0⟩
      else ⟨0, 0, 0, x ⟨(n : ℕ) / 4, by
        have hn : 0 < (n : ℕ) := n.pos
        have hlt : (n : ℕ) % 4 < 4 := Nat.mod_lt (n : ℕ) (by decide)
        exact Nat.div_pos (by omega) (by decide)⟩⟩ := rfl

private lemma interleaveLipschitz_of_mod_one (x : ℕ+ → ℤ) (n : ℕ+) (hmod : (n : ℕ) % 4 = 1) :
    interleaveLipschitz x n = ⟨x ⟨(n : ℕ) / 4 + 1, Nat.succ_pos _⟩, 0, 0, 0⟩ := by
  rw [interleaveLipschitz_def]
  split_ifs
  rfl

private lemma interleaveLipschitz_of_mod_two (x : ℕ+ → ℤ) (n : ℕ+) (hmod : (n : ℕ) % 4 = 2) :
    interleaveLipschitz x n = ⟨0, x ⟨(n : ℕ) / 4 + 1, Nat.succ_pos _⟩, 0, 0⟩ := by
  rw [interleaveLipschitz_def]
  split_ifs <;> first | rfl | omega

private lemma interleaveLipschitz_of_mod_three (x : ℕ+ → ℤ) (n : ℕ+) (hmod : (n : ℕ) % 4 = 3) :
    interleaveLipschitz x n = ⟨0, 0, x ⟨(n : ℕ) / 4 + 1, Nat.succ_pos _⟩, 0⟩ := by
  rw [interleaveLipschitz_def]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `interleaveLipschitz x` at indices `4 * p + 1`. -/
theorem interleaveLipschitz_four_mul_add_one (x : ℕ+ → ℤ) (p : ℕ) :
    interleaveLipschitz x ⟨4 * p + 1, Nat.succ_pos _⟩ =
      ⟨x ⟨p + 1, Nat.succ_pos p⟩, 0, 0, 0⟩ := by
  let n : ℕ+ := ⟨4 * p + 1, Nat.succ_pos _⟩
  have hmod : (n : ℕ) % 4 = 1 := by change (4 * p + 1) % 4 = 1; omega
  have hdiv : (n : ℕ) / 4 = p := by change (4 * p + 1) / 4 = p; omega
  change interleaveLipschitz x n = _
  rw [interleaveLipschitz_of_mod_one x n hmod]
  refine QuaternionAlgebra.ext (congrArg x (PNat.eq ?_)) rfl rfl rfl
  change (n : ℕ) / 4 + 1 = p + 1
  omega

/-- Evaluation of `interleaveLipschitz x` at indices `4 * p + 2`. -/
theorem interleaveLipschitz_four_mul_add_two (x : ℕ+ → ℤ) (p : ℕ) :
    interleaveLipschitz x ⟨4 * p + 2, Nat.succ_pos _⟩ =
      ⟨0, x ⟨p + 1, Nat.succ_pos p⟩, 0, 0⟩ := by
  let n : ℕ+ := ⟨4 * p + 2, Nat.succ_pos _⟩
  have hmod : (n : ℕ) % 4 = 2 := by change (4 * p + 2) % 4 = 2; omega
  have hdiv : (n : ℕ) / 4 = p := by change (4 * p + 2) / 4 = p; omega
  change interleaveLipschitz x n = _
  rw [interleaveLipschitz_of_mod_two x n hmod]
  refine QuaternionAlgebra.ext rfl (congrArg x (PNat.eq ?_)) rfl rfl
  change (n : ℕ) / 4 + 1 = p + 1
  omega

/-- Evaluation of `interleaveLipschitz x` at `4 * p + 2` as `i * x_{p+1}`. -/
theorem interleaveLipschitz_four_mul_add_two_eq_basisI (x : ℕ+ → ℤ) (p : ℕ) :
    interleaveLipschitz x ⟨4 * p + 2, Nat.succ_pos _⟩ =
      Quaternion.basisI ℤ * (x ⟨p + 1, Nat.succ_pos p⟩ : ℍ[ℤ]) := by
  rw [interleaveLipschitz_four_mul_add_two]
  ext <;> simp

/-- Evaluation of `interleaveLipschitz x` at indices `4 * p + 3`. -/
theorem interleaveLipschitz_four_mul_add_three (x : ℕ+ → ℤ) (p : ℕ) :
    interleaveLipschitz x ⟨4 * p + 3, Nat.succ_pos _⟩ =
      ⟨0, 0, x ⟨p + 1, Nat.succ_pos p⟩, 0⟩ := by
  let n : ℕ+ := ⟨4 * p + 3, Nat.succ_pos _⟩
  have hmod : (n : ℕ) % 4 = 3 := by change (4 * p + 3) % 4 = 3; omega
  have hdiv : (n : ℕ) / 4 = p := by change (4 * p + 3) / 4 = p; omega
  change interleaveLipschitz x n = _
  rw [interleaveLipschitz_of_mod_three x n hmod]
  refine QuaternionAlgebra.ext rfl rfl (congrArg x (PNat.eq ?_)) rfl
  change (n : ℕ) / 4 + 1 = p + 1
  omega

/-- Evaluation of `interleaveLipschitz x` at `4 * p + 3` as `j * x_{p+1}`. -/
theorem interleaveLipschitz_four_mul_add_three_eq_basisJ (x : ℕ+ → ℤ) (p : ℕ) :
    interleaveLipschitz x ⟨4 * p + 3, Nat.succ_pos _⟩ =
      Quaternion.basisJ ℤ * (x ⟨p + 1, Nat.succ_pos p⟩ : ℍ[ℤ]) := by
  rw [interleaveLipschitz_four_mul_add_three]
  ext <;> simp

/-- Evaluation of `interleaveLipschitz x` at indices `4 * p` (`p : ℕ+`). -/
theorem interleaveLipschitz_four_mul (x : ℕ+ → ℤ) (p : ℕ+) :
    interleaveLipschitz x (4 * p) = ⟨0, 0, 0, x p⟩ := by
  rw [interleaveLipschitz_def]
  have hmod : ((4 * p : ℕ+) : ℕ) % 4 = 0 := by change 4 * (p : ℕ) % 4 = 0; omega
  have hdiv : ((4 * p : ℕ+) : ℕ) / 4 = (p : ℕ) := by change 4 * (p : ℕ) / 4 = (p : ℕ); omega
  split_ifs with h₁ h₂ h₃
  · omega
  · omega
  · omega
  · congr 2
    exact PNat.eq (by dsimp; exact hdiv)

/-- Evaluation of `interleaveLipschitz x` at `4 * p` as `k * x_p`. -/
theorem interleaveLipschitz_four_mul_eq_basisK (x : ℕ+ → ℤ) (p : ℕ+) :
    interleaveLipschitz x (4 * p) = Quaternion.basisK ℤ * (x p : ℍ[ℤ]) := by
  rw [interleaveLipschitz_four_mul]
  ext <;> simp

/-- Evaluation of `interleaveLipschitz x` at indices `4 * p + 4`. -/
theorem interleaveLipschitz_four_mul_add_four (x : ℕ+ → ℤ) (p : ℕ) :
    interleaveLipschitz x ⟨4 * p + 4, Nat.succ_pos _⟩ =
      ⟨0, 0, 0, x ⟨p + 1, Nat.succ_pos p⟩⟩ := by
  let n : ℕ+ := ⟨4 * p + 4, Nat.succ_pos _⟩
  let q : ℕ+ := ⟨p + 1, Nat.succ_pos p⟩
  have h4 : n = (4 : ℕ+) * q := PNat.eq (by change 4 * p + 4 = 4 * (p + 1); omega)
  change interleaveLipschitz x n = ⟨0, 0, 0, x q⟩
  rw [h4, interleaveLipschitz_four_mul]

private def lipschitzCoordAddEquiv : (ℤ × ℤ) × (ℤ × ℤ) ≃+ ℍ[ℤ] where
  toFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  invFun q := ((q.re, q.imI), (q.imJ, q.imK))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma sum_mk_quaternion {ι : Type*} (s : Finset ι) (f₀ f₁ f₂ f₃ : ι → ℤ) :
    (∑ i ∈ s, (⟨f₀ i, f₁ i, f₂ i, f₃ i⟩ : ℍ[ℤ])) =
      ⟨∑ i ∈ s, f₀ i, ∑ i ∈ s, f₁ i, ∑ i ∈ s, f₂ i, ∑ i ∈ s, f₃ i⟩ := by
  have heq : (∑ i ∈ s, (⟨f₀ i, f₁ i, f₂ i, f₃ i⟩ : ℍ[ℤ])) =
      lipschitzCoordAddEquiv (∑ i ∈ s, ((f₀ i, f₁ i), (f₂ i, f₃ i))) := by
    rw [map_sum]; rfl
  rw [heq]
  simp only [lipschitzCoordAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Prod.fst_sum, Prod.snd_sum]

private def embModOne : ℕ+ ↪ ℕ+ :=
  ⟨fun p ↦ ⟨4 * ((p : ℕ) - 1) + 1, Nat.succ_pos _⟩, fun a b h ↦ by
    have hv := congrArg PNat.val h
    have ha := a.pos; have hb := b.pos
    exact PNat.eq (by dsimp at hv; omega)⟩

private def embModTwo : ℕ+ ↪ ℕ+ :=
  ⟨fun p ↦ ⟨4 * ((p : ℕ) - 1) + 2, Nat.succ_pos _⟩, fun a b h ↦ by
    have hv := congrArg PNat.val h
    have ha := a.pos; have hb := b.pos
    exact PNat.eq (by dsimp at hv; omega)⟩

private def embModThree : ℕ+ ↪ ℕ+ :=
  ⟨fun p ↦ ⟨4 * ((p : ℕ) - 1) + 3, Nat.succ_pos _⟩, fun a b h ↦ by
    have hv := congrArg PNat.val h
    have ha := a.pos; have hb := b.pos
    exact PNat.eq (by dsimp at hv; omega)⟩

private def embModZero : ℕ+ ↪ ℕ+ :=
  ⟨fun p ↦ 4 * p, fun a b h ↦ by
    have hv := congrArg PNat.val h
    change 4 * (a : ℕ) = 4 * (b : ℕ) at hv
    exact PNat.eq (by omega)⟩

private lemma interleave_embModOne (x : ℕ+ → ℤ) (p : ℕ+) :
    interleaveLipschitz x (embModOne p) = ⟨x p, 0, 0, 0⟩ := by
  have hp : (⟨(p : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = p :=
    PNat.eq (by dsimp; have := p.pos; omega)
  change interleaveLipschitz x (⟨4 * ((p : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = _
  rw [interleaveLipschitz_four_mul_add_one, hp]

private lemma interleave_embModTwo (x : ℕ+ → ℤ) (p : ℕ+) :
    interleaveLipschitz x (embModTwo p) = ⟨0, x p, 0, 0⟩ := by
  have hp : (⟨(p : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = p :=
    PNat.eq (by dsimp; have := p.pos; omega)
  change interleaveLipschitz x (⟨4 * ((p : ℕ) - 1) + 2, Nat.succ_pos _⟩ : ℕ+) = _
  rw [interleaveLipschitz_four_mul_add_two, hp]

private lemma interleave_embModThree (x : ℕ+ → ℤ) (p : ℕ+) :
    interleaveLipschitz x (embModThree p) = ⟨0, 0, x p, 0⟩ := by
  have hp : (⟨(p : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = p :=
    PNat.eq (by dsimp; have := p.pos; omega)
  change interleaveLipschitz x (⟨4 * ((p : ℕ) - 1) + 3, Nat.succ_pos _⟩ : ℕ+) = _
  rw [interleaveLipschitz_four_mul_add_three, hp]

private lemma interleave_embModZero (x : ℕ+ → ℤ) (p : ℕ+) :
    interleaveLipschitz x (embModZero p) = ⟨0, 0, 0, x p⟩ :=
  interleaveLipschitz_four_mul x p

private lemma disjoint_map_modFour {e₁ e₂ : ℕ+ ↪ ℕ+} {r₁ r₂ : ℕ} (hr : r₁ ≠ r₂)
    (h₁ : ∀ p : ℕ+, ((e₁ p : ℕ+) : ℕ) % 4 = r₁) (h₂ : ∀ p : ℕ+, ((e₂ p : ℕ+) : ℕ) % 4 = r₂)
    (s₁ s₂ : Finset ℕ+) : Disjoint (s₁.map e₁) (s₂.map e₂) := by
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rcases Finset.mem_map.mp ht₁ with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp ht₂ with ⟨b, _, hab⟩
  have hmod := congrArg (fun u : ℕ+ ↦ (u : ℕ) % 4) hab
  rw [h₂ b, h₁ a] at hmod
  exact hr hmod.symm

/-- Every quaternion whose four coordinates lie in `Set.tailFinsetSums x m` belongs to
`Set.tailFinsetSums (interleaveLipschitz x) ⟨4 * ((m : ℕ) - 1) + 1, _⟩`. -/
theorem interleaveLipschitz_prod_subset_tailFinsetSums (x : ℕ+ → ℤ) (m : ℕ+) :
    {q : ℍ[ℤ] | q.re ∈ Set.tailFinsetSums x m ∧ q.imI ∈ Set.tailFinsetSums x m ∧
        q.imJ ∈ Set.tailFinsetSums x m ∧ q.imK ∈ Set.tailFinsetSums x m} ⊆
      Set.tailFinsetSums (interleaveLipschitz x) ⟨4 * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ := by
  rintro ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd⟩
  obtain ⟨H₀, hH₀, hm₀, rfl⟩ := mem_tailFinsetSums_iff_sum.mp ha
  obtain ⟨H₁, hH₁, hm₁, rfl⟩ := mem_tailFinsetSums_iff_sum.mp hb
  obtain ⟨H₂, hH₂, hm₂, rfl⟩ := mem_tailFinsetSums_iff_sum.mp hc
  obtain ⟨H₃, hH₃, hm₃, rfl⟩ := mem_tailFinsetSums_iff_sum.mp hd
  let S₀ := H₀.map embModOne
  let S₁ := H₁.map embModTwo
  let S₂ := H₂.map embModThree
  let S₃ := H₃.map embModZero
  have hm_one : ∀ p : ℕ+, ((embModOne p : ℕ+) : ℕ) % 4 = 1 := fun p ↦ by
    change (4 * ((p : ℕ) - 1) + 1) % 4 = 1; omega
  have hm_two : ∀ p : ℕ+, ((embModTwo p : ℕ+) : ℕ) % 4 = 2 := fun p ↦ by
    change (4 * ((p : ℕ) - 1) + 2) % 4 = 2; omega
  have hm_three : ∀ p : ℕ+, ((embModThree p : ℕ+) : ℕ) % 4 = 3 := fun p ↦ by
    change (4 * ((p : ℕ) - 1) + 3) % 4 = 3; omega
  have hm_zero : ∀ p : ℕ+, ((embModZero p : ℕ+) : ℕ) % 4 = 0 := fun p ↦ by
    change 4 * (p : ℕ) % 4 = 0; omega
  have hd01 : Disjoint S₀ S₁ := disjoint_map_modFour (by decide) hm_one hm_two H₀ H₁
  have hd02 : Disjoint S₀ S₂ := disjoint_map_modFour (by decide) hm_one hm_three H₀ H₂
  have hd12 : Disjoint S₁ S₂ := disjoint_map_modFour (by decide) hm_two hm_three H₁ H₂
  have hd03 : Disjoint S₀ S₃ := disjoint_map_modFour (by decide) hm_one hm_zero H₀ H₃
  have hd13 : Disjoint S₁ S₃ := disjoint_map_modFour (by decide) hm_two hm_zero H₁ H₃
  have hd23 : Disjoint S₂ S₃ := disjoint_map_modFour (by decide) hm_three hm_zero H₂ H₃
  have hd01_2 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hd012_3 : Disjoint (S₀ ∪ S₁ ∪ S₂) S₃ :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  refine mem_tailFinsetSums_iff_sum.mpr
    ⟨S₀ ∪ S₁ ∪ S₂ ∪ S₃, ((hH₀.map).mono Finset.subset_union_left).mono
      (Finset.subset_union_left.trans Finset.subset_union_left), ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_union, Finset.mem_map, S₀, S₁, S₂, S₃] at ht
    rcases ht with ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · have : (m : ℕ) ≤ (p : ℕ) := hm₀ p hp
      change 4 * ((m : ℕ) - 1) + 1 ≤ 4 * ((p : ℕ) - 1) + 1; omega
    · have : (m : ℕ) ≤ (p : ℕ) := hm₁ p hp
      change 4 * ((m : ℕ) - 1) + 1 ≤ 4 * ((p : ℕ) - 1) + 2; omega
    · have : (m : ℕ) ≤ (p : ℕ) := hm₂ p hp
      change 4 * ((m : ℕ) - 1) + 1 ≤ 4 * ((p : ℕ) - 1) + 3; omega
    · have : (m : ℕ) ≤ (p : ℕ) := hm₃ p hp
      change 4 * ((m : ℕ) - 1) + 1 ≤ 4 * (p : ℕ)
      have hp1 := p.pos; omega
  · rw [Finset.sum_union hd012_3, Finset.sum_union hd01_2, Finset.sum_union hd01]
    simp only [S₀, S₁, S₂, S₃, Finset.sum_map, interleave_embModOne, interleave_embModTwo,
      interleave_embModThree, interleave_embModZero, sum_mk_quaternion, Finset.sum_const_zero]
    ext <;> simp

/-- Specialization of `interleaveLipschitz_prod_subset_tailFinsetSums` at `m = 1`:
`FS(x)^4 ⊆ FS(interleaveLipschitz x)`. -/
theorem interleaveLipschitz_prod_subset_finiteSums (x : ℕ+ → ℤ) :
    {q : ℍ[ℤ] | q.re ∈ finiteSums x ∧ q.imI ∈ finiteSums x ∧
        q.imJ ∈ finiteSums x ∧ q.imK ∈ finiteSums x} ⊆
      finiteSums (interleaveLipschitz x) := by
  have h1 : (⟨4 * (((1 : ℕ+) : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = 1 := PNat.eq rfl
  rw [finiteSums_def, finiteSums_def]
  exact h1 ▸ interleaveLipschitz_prod_subset_tailFinsetSums x 1

/-- If `x : ℕ+ → ℤ` is a minimal sequence in `(ℤ, +)`, then `interleaveLipschitz x` is a minimal
sequence in `(ℍ[ℤ], +)`. -/
theorem isMinimalSeq_interleaveLipschitz {x : ℕ+ → ℤ} (hx : IsMinimalSeq x) :
    IsMinimalSeq (interleaveLipschitz x) := by
  rw [isMinimalSeq_def] at hx ⊢
  obtain ⟨p, hp_tail, hpK⟩ := hx
  obtain ⟨q₁₂, hq₁₂K, hq₁₂_fst, hq₁₂_snd⟩ := Ultrafilter.exists_mem_minimalIdeal_prod_map hpK hpK
  obtain ⟨q, hqK, hq_fst, hq_snd⟩ := Ultrafilter.exists_mem_minimalIdeal_prod_map hq₁₂K hq₁₂K
  let φ : (ℤ × ℤ) × (ℤ × ℤ) →ₙ+ ℍ[ℤ] :=
    { toFun := lipschitzCoordAddEquiv
      map_add' := map_add lipschitzCoordAddEquiv }
  have hφ_surj : Function.Surjective φ := lipschitzCoordAddEquiv.surjective
  have hps : Set.IsAddPiecewiseSyndeticSet (Set.range φ) := by
    rw [hφ_surj.range_eq]
    exact Set.isAddPiecewiseSyndeticSet_univ
  refine ⟨q.map φ, Ultrafilter.mem_tailFinsetSumsClosure_iff.mpr fun k ↦ ?_,
    Ultrafilter.map_mem_minimalIdeal_of_isAddPiecewiseSyndeticSet φ hps hqK⟩
  let m : ℕ+ := k + 1
  let T : Set ℤ := Set.tailFinsetSums x m
  have hTm : T ∈ p := (Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hp_tail) m
  have hT₂ : T ×ˢ T ∈ q₁₂ :=
    Ultrafilter.prod_mem_of_map_fst_snd (hq₁₂_fst.symm ▸ hTm) (hq₁₂_snd.symm ▸ hTm)
  have hT₄ : (T ×ˢ T) ×ˢ (T ×ˢ T) ∈ q :=
    Ultrafilter.prod_mem_of_map_fst_snd (hq_fst.symm ▸ hT₂) (hq_snd.symm ▸ hT₂)
  have hle : k ≤ ⟨4 * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ := by
    change (k : ℕ) ≤ 4 * ((k : ℕ) + 1 - 1) + 1
    omega
  have hsub : {r : ℍ[ℤ] | r.re ∈ T ∧ r.imI ∈ T ∧ r.imJ ∈ T ∧ r.imK ∈ T} ⊆
      Set.tailFinsetSums (interleaveLipschitz x) k :=
    (interleaveLipschitz_prod_subset_tailFinsetSums x m).trans
      (Set.tailFinsetSums_anti (interleaveLipschitz x) hle)
  have hpre : {r : ℍ[ℤ] | r.re ∈ T ∧ r.imI ∈ T ∧ r.imJ ∈ T ∧ r.imK ∈ T} ∈ q.map φ :=
    Ultrafilter.mem_map.mpr <| Filter.mem_of_superset hT₄ fun u hu ↦
      ⟨hu.1.1, hu.1.2, hu.2.1, hu.2.2⟩
  exact Filter.mem_of_superset hpre hsub

end MinimalSeqInterleaving

/-! ### 2. Zero-Divisor Freedom, Syndeticity, and Central/Central* Transport -/

section SyndeticityAndTransport

/-- Every nonzero Lipschitz integer quaternion has strictly positive reduced norm. -/
theorem lipschitz_normSq_pos {a : ℍ[ℤ]} (ha : a ≠ 0) : 0 < a.normSq :=
  lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr ha).symm

/-- The ring `ℍ[ℤ]` of Lipschitz integer quaternions has no zero divisors. -/
theorem lipschitz_mul_ne_zero {a b : ℍ[ℤ]} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  have hpos : 0 < (a * b).normSq := by
    rw [map_mul]
    exact mul_pos (lipschitz_normSq_pos ha) (lipschitz_normSq_pos hb)
  intro hab
  rw [hab, map_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma lipschitz_exists_finset_add_mem_coe_mul {N : ℤ} (hN : 0 < N) :
    ∃ F : Finset ℍ[ℤ],
      ∀ y : ℍ[ℤ], ∃ t ∈ F, ∃ q : ℍ[ℤ], t + y = Quaternion.coe N * q := by
  let B : Finset ℤ := Finset.Ico 0 N
  let F : Finset ℍ[ℤ] := (B ×ˢ B ×ˢ B ×ˢ B).image fun u ↦ -⟨u.1, u.2.1, u.2.2.1, u.2.2.2⟩
  refine ⟨F, fun y ↦ ?_⟩
  let r : ℍ[ℤ] := ⟨y.re % N, y.imI % N, y.imJ % N, y.imK % N⟩
  let q : ℍ[ℤ] := ⟨y.re / N, y.imI / N, y.imJ / N, y.imK / N⟩
  refine ⟨-r, Finset.mem_image.mpr ⟨(y.re % N, y.imI % N, y.imJ % N, y.imK % N), ?_, rfl⟩, q, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_Ico, B]
    refine ⟨⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩,
      ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩,
      ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩,
      ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩⟩
  · ext
    · simp only [r, q, Quaternion.re_add, Quaternion.re_neg, Quaternion.re_mul,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
        zero_mul, sub_zero]
      have hdiv := Int.mul_ediv_add_emod y.re N
      omega
    · simp only [r, q, Quaternion.imI_add, Quaternion.imI_neg, Quaternion.imI_mul,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
        zero_mul, add_zero, sub_zero]
      have hdiv := Int.mul_ediv_add_emod y.imI N
      omega
    · simp only [r, q, Quaternion.imJ_add, Quaternion.imJ_neg, Quaternion.imJ_mul,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
        zero_mul, add_zero, sub_zero]
      have hdiv := Int.mul_ediv_add_emod y.imJ N
      omega
    · simp only [r, q, Quaternion.imK_add, Quaternion.imK_neg, Quaternion.imK_mul,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
        zero_mul, add_zero, sub_zero]
      have hdiv := Int.mul_ediv_add_emod y.imK N
      omega

/-- For any nonzero `a : ℍ[ℤ]`, the left ideal `a * ℍ[ℤ]` is additively syndetic in `ℍ[ℤ]`. -/
theorem lipschitz_leftMul_syndetic {a : ℍ[ℤ]} (ha : a ≠ 0) :
    Set.IsAddSyndeticSet (Set.range (a * ·)) := by
  rw [Set.isAddSyndeticSet_iff]
  obtain ⟨F, hF⟩ := lipschitz_exists_finset_add_mem_coe_mul (lipschitz_normSq_pos ha)
  refine ⟨F, fun y ↦ ?_⟩
  obtain ⟨t, htF, q, hty⟩ := hF y
  refine ⟨t, htF, star a * q, ?_⟩
  dsimp only
  rw [← mul_assoc, Quaternion.self_mul_star a]
  exact hty.symm

/-- For any nonzero `b : ℍ[ℤ]`, the right ideal `ℍ[ℤ] * b` is additively syndetic in `ℍ[ℤ]`. -/
theorem lipschitz_rightMul_syndetic {b : ℍ[ℤ]} (hb : b ≠ 0) :
    Set.IsAddSyndeticSet (Set.range (· * b)) := by
  rw [Set.isAddSyndeticSet_iff]
  obtain ⟨F, hF⟩ := lipschitz_exists_finset_add_mem_coe_mul (lipschitz_normSq_pos hb)
  refine ⟨F, fun y ↦ ?_⟩
  obtain ⟨t, htF, q, hty⟩ := hF y
  refine ⟨t, htF, q * star b, ?_⟩
  dsimp only
  rw [mul_assoc, Quaternion.star_mul_self b, ← Quaternion.coe_commutes]
  exact hty.symm

/-- If `A` is additively central in `ℍ[ℤ]` and `a ≠ 0`, then `(a * ·) '' A` is additively
central in `ℍ[ℤ]`. -/
theorem isAddCentralSet_leftMul_lipschitz {A : Set ℍ[ℤ]} (hA : Set.IsAddCentralSet A)
    {a : ℍ[ℤ]} (ha : a ≠ 0) : Set.IsAddCentralSet ((a * ·) '' A) :=
  hA.image_of_isAddPiecewiseSyndeticSet ⟨(a * ·), mul_add a⟩
    (lipschitz_leftMul_syndetic ha).isAddPiecewiseSyndeticSet

/-- If `A` is additively central in `ℍ[ℤ]` and `b ≠ 0`, then `(· * b) '' A` is additively
central in `ℍ[ℤ]`. -/
theorem isAddCentralSet_rightMul_lipschitz {A : Set ℍ[ℤ]} (hA : Set.IsAddCentralSet A)
    {b : ℍ[ℤ]} (hb : b ≠ 0) : Set.IsAddCentralSet ((· * b) '' A) :=
  hA.image_of_isAddPiecewiseSyndeticSet ⟨(· * b), fun x y ↦ add_mul x y b⟩
    (lipschitz_rightMul_syndetic hb).isAddPiecewiseSyndeticSet

/-- If `A` is additively central in `ℍ[ℤ]` and `a ≠ 0`, `b ≠ 0`, then `(fun x ↦ a * x * b) '' A`
is additively central in `ℍ[ℤ]`. -/
theorem isAddCentralSet_twoSidedMul_lipschitz {A : Set ℍ[ℤ]} (hA : Set.IsAddCentralSet A)
    {a b : ℍ[ℤ]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.IsAddCentralSet ((fun x ↦ a * x * b) '' A) := by
  have himg : (fun x ↦ a * x * b) '' A = (· * b) '' ((a * ·) '' A) := by
    ext z
    simp only [Set.mem_image, exists_exists_and_eq_and]
  rw [himg]
  exact isAddCentralSet_rightMul_lipschitz (isAddCentralSet_leftMul_lipschitz hA ha) hb

private lemma isAddCentralStarSet_preimage_of_image_central {A : Set ℍ[ℤ]}
    (hA : Set.IsAddCentralStarSet A) {f : ℍ[ℤ] → ℍ[ℤ]}
    (hf : ∀ {C : Set ℍ[ℤ]}, Set.IsAddCentralSet C → Set.IsAddCentralSet (f '' C)) :
    Set.IsAddCentralStarSet (f ⁻¹' A) := by
  rw [Set.isAddCentralStarSet_iff_forall_inter_isAddCentralSet_nonempty]
  intro C hC
  obtain ⟨_, hyA, c, hcC, rfl⟩ :=
    (Set.isAddCentralStarSet_iff_forall_inter_isAddCentralSet_nonempty.mp hA) (f '' C) (hf hC)
  exact ⟨c, hyA, hcC⟩

/-- If `A` is additively $\mathrm{central}^\ast$ in `ℍ[ℤ]` and `a ≠ 0`, then
`Set.leftPreimageSet a A` is additively $\mathrm{central}^\ast$ in `ℍ[ℤ]`. -/
theorem isAddCentralStarSet_leftMulPreimage_lipschitz {A : Set ℍ[ℤ]}
    (hA : Set.IsAddCentralStarSet A) {a : ℍ[ℤ]} (ha : a ≠ 0) :
    Set.IsAddCentralStarSet (Set.leftPreimageSet a A) := by
  rw [Set.leftPreimageSet_eq_preimage]
  exact isAddCentralStarSet_preimage_of_image_central hA
    fun hC ↦ isAddCentralSet_leftMul_lipschitz hC ha

/-- If `A` is additively $\mathrm{central}^\ast$ in `ℍ[ℤ]` and `b ≠ 0`, then
`rightMulPreimage A b` is additively $\mathrm{central}^\ast$ in `ℍ[ℤ]`. -/
theorem isAddCentralStarSet_rightMulPreimage_lipschitz {A : Set ℍ[ℤ]}
    (hA : Set.IsAddCentralStarSet A) {b : ℍ[ℤ]} (hb : b ≠ 0) :
    Set.IsAddCentralStarSet (rightMulPreimage A b) := by
  have hpre : rightMulPreimage A b = (· * b) ⁻¹' A := by
    ext x
    simp [mem_rightMulPreimage_iff]
  rw [hpre]
  exact isAddCentralStarSet_preimage_of_image_central hA
    fun hC ↦ isAddCentralSet_rightMul_lipschitz hC hb

/-- If `A` is additively $\mathrm{central}^\ast$ in `ℍ[ℤ]` and `a ≠ 0`, `b ≠ 0`, then
`twoSidedMulPreimage a A b` is additively $\mathrm{central}^\ast$ in `ℍ[ℤ]`. -/
theorem isAddCentralStarSet_twoSidedMulPreimage_lipschitz {A : Set ℍ[ℤ]}
    (hA : Set.IsAddCentralStarSet A) {a b : ℍ[ℤ]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.IsAddCentralStarSet (twoSidedMulPreimage a A b) := by
  have hpre : twoSidedMulPreimage a A b = (fun x ↦ a * x * b) ⁻¹' A := by
    ext x
    simp [mem_twoSidedMulPreimage_iff]
  rw [hpre]
  exact isAddCentralStarSet_preimage_of_image_central hA
    fun hC ↦ isAddCentralSet_twoSidedMul_lipschitz hC ha hb

/-- The set `{q : ℍ[ℤ] | q ≠ 0}` is additively $\mathrm{central}^\ast$ in `ℍ[ℤ]`. -/
theorem isAddCentralStarSet_ne_zero_lipschitz :
    Set.IsAddCentralStarSet ({q : ℍ[ℤ] | q ≠ 0}) := by
  have _ : Infinite ℍ[ℤ] := Infinite.of_injective Quaternion.coe Quaternion.coe_injective
  rw [Set.isAddCentralStarSet_def]
  intro p hp
  have hpK : p ∈ AddSemigroup.minimalIdeal (Ultrafilter ℍ[ℤ]) :=
    (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp).1
  have hp_rem : p ∈ Ultrafilter.remainderSet ℍ[ℤ] :=
    Ultrafilter.addMinimalIdeal_subset_remainderSet_of_isCancelAdd hpK
  have hnot0 : ({(0 : ℍ[ℤ])} : Set ℍ[ℤ]) ∉ p :=
    Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp_rem {0} (Set.finite_singleton 0)
  have hcompl : ({(0 : ℍ[ℤ])} : Set ℍ[ℤ])ᶜ = {q : ℍ[ℤ] | q ≠ 0} := by
    ext q
    simp
  exact hcompl ▸ Ultrafilter.compl_mem_iff_notMem.mpr hnot0

/-- Counterexample showing `a ≠ 0` is necessary for left preimages of $\mathrm{central}^\ast$ sets
in `ℍ[ℤ]`. -/
theorem not_isAddCentralStarSet_zero_leftMulPreimage_lipschitz :
    ¬ Set.IsAddCentralStarSet (Set.leftPreimageSet (0 : ℍ[ℤ]) {q : ℍ[ℤ] | q ≠ 0}) := by
  have hempty : Set.leftPreimageSet (0 : ℍ[ℤ]) {q : ℍ[ℤ] | q ≠ 0} = ∅ := by
    ext x
    simp [Set.mem_leftPreimageSet_iff]
  rw [hempty]
  exact Set.not_isAddCentralStarSet_empty

/-- Counterexample showing `b ≠ 0` is necessary for right preimages of $\mathrm{central}^\ast$
sets in `ℍ[ℤ]`. -/
theorem not_isAddCentralStarSet_zero_rightMulPreimage_lipschitz :
    ¬ Set.IsAddCentralStarSet (rightMulPreimage {q : ℍ[ℤ] | q ≠ 0} (0 : ℍ[ℤ])) := by
  have hempty : rightMulPreimage {q : ℍ[ℤ] | q ≠ 0} (0 : ℍ[ℤ]) = ∅ := by
    ext x
    simp [mem_rightMulPreimage_iff]
  rw [hempty]
  exact Set.not_isAddCentralStarSet_empty

/-- Counterexample showing `a ≠ 0` is necessary for two-sided preimages of
$\mathrm{central}^\ast$ sets in `ℍ[ℤ]`. -/
theorem not_isAddCentralStarSet_zero_twoSidedMulPreimage_lipschitz (b : ℍ[ℤ]) :
    ¬ Set.IsAddCentralStarSet (twoSidedMulPreimage (0 : ℍ[ℤ]) {q : ℍ[ℤ] | q ≠ 0} b) := by
  have hempty : twoSidedMulPreimage (0 : ℍ[ℤ]) {q : ℍ[ℤ] | q ≠ 0} b = ∅ := by
    ext x
    simp [mem_twoSidedMulPreimage_iff]
  rw [hempty]
  exact Set.not_isAddCentralStarSet_empty

/-- Counterexample showing `b ≠ 0` is necessary for two-sided preimages of
$\mathrm{central}^\ast$ sets in `ℍ[ℤ]`. -/
theorem not_isAddCentralStarSet_twoSidedMulPreimage_zero_lipschitz (a : ℍ[ℤ]) :
    ¬ Set.IsAddCentralStarSet (twoSidedMulPreimage a {q : ℍ[ℤ] | q ≠ 0} (0 : ℍ[ℤ])) := by
  have hempty : twoSidedMulPreimage a {q : ℍ[ℤ] | q ≠ 0} (0 : ℍ[ℤ]) = ∅ := by
    ext x
    simp [mem_twoSidedMulPreimage_iff]
  rw [hempty]
  exact Set.not_isAddCentralStarSet_empty

end SyndeticityAndTransport

/-! ### 3. Combined Sum and All-Product Theorems in `ℍ[ℤ]` -/

section MainLipschitzTheorems

private lemma nonemptyListProd_ne_zero :
    ∀ (l : List ℍ[ℤ]) (hl : l ≠ []), (∀ a ∈ l, a ≠ 0) → nonemptyListProd l hl ≠ 0
  | [], hl, _ => absurd rfl hl
  | [a], _, ha => ha a List.mem_cons_self
  | a :: b :: t, _, ha => by
    rw [nonemptyListProd_cons_cons]
    refine lipschitz_mul_ne_zero (ha a List.mem_cons_self) ?_
    exact nonemptyListProd_ne_zero (b :: t) (List.cons_ne_nil b t)
      fun c hc ↦ ha c (List.mem_cons_of_mem a hc)

private lemma allProductsPrefix_ne_zero {x : ℕ+ → ℍ[ℤ]} {k : ℕ+}
    (hx : ∀ i : ℕ+, i ≤ k → x i ≠ 0) {a : ℍ[ℤ]} (ha : a ∈ allProductsPrefix x k) : a ≠ 0 := by
  rcases mem_allProductsPrefix_iff.mp ha with ⟨l, hl, _, hle, rfl⟩
  refine nonemptyListProd_ne_zero (l.map x) (by simpa using hl) fun u hu ↦ ?_
  rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
  exact hx t (hle t ht)

private lemma allProductsPrefix_congr {x₁ x₂ : ℕ+ → ℍ[ℤ]} {k : ℕ+}
    (hx : ∀ i : ℕ+, i ≤ k → x₁ i = x₂ i) :
    allProductsPrefix x₁ k = allProductsPrefix x₂ k := by
  ext s
  simp only [mem_allProductsPrefix_iff]
  constructor <;> rintro ⟨l, hl, hnd, hle, rfl⟩
  · have hmap : l.map x₁ = l.map x₂ := List.map_congr_left fun t ht ↦ hx t (hle t ht)
    exact ⟨l, hl, hnd, hle, by simp [hmap]⟩
  · have hmap : l.map x₂ = l.map x₁ := List.map_congr_left fun t ht ↦ (hx t (hle t ht)).symm
    exact ⟨l, hl, hnd, hle, by simp [hmap]⟩

private def pnatIicBox (n : ℕ+) : Finset ℕ+ :=
  (Finset.Icc 1 (n : ℕ)).attach.image fun ⟨k, hk⟩ ↦
    ⟨k, Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hk).1; omega)⟩

private lemma mem_pnatIicBox {n t : ℕ+} : t ∈ pnatIicBox n ↔ t ≤ n := by
  constructor
  · intro ht
    rcases Finset.mem_image.mp ht with ⟨⟨k, hk⟩, _, rfl⟩
    exact Subtype.mk_le_mk.mpr (Finset.mem_Icc.mp hk).2
  · intro ht
    refine Finset.mem_image.mpr ⟨⟨(t : ℕ), Finset.mem_Icc.mpr ⟨t.pos, ht⟩⟩,
      Finset.mem_attach _ _, PNat.eq rfl⟩

private structure PartialLipschitzState (y : ℕ+ → ℍ[ℤ]) (p : Ultrafilter ℍ[ℤ]) (A : Set ℍ[ℤ])
    (extra : (ℕ+ → ℍ[ℤ]) → ℕ+ → Set ℍ[ℤ]) (n : ℕ) where
  x : ℕ+ → ℍ[ℤ]
  H : ℕ+ → Finset ℕ+
  B : ℕ+ → Set ℍ[ℤ]
  hH_ne : ∀ i : ℕ+, (H i).Nonempty
  hx_eq : ∀ i : ℕ+, (i : ℕ) ≤ n → x i = ∑ t ∈ H i, y t
  hH_lt : ∀ i : ℕ+, (i : ℕ) + 1 ≤ n → (H i).max' (hH_ne i) < (H (i + 1)).min' (hH_ne (i + 1))
  hB_mem : ∀ i : ℕ+, (i : ℕ) ≤ n → B i ∈ p
  hB_sub_A : ∀ i : ℕ+, (i : ℕ) ≤ n → B i ⊆ A
  hB_ne_zero : ∀ i : ℕ+, (i : ℕ) ≤ n → B i ⊆ {q : ℍ[ℤ] | q ≠ 0}
  hsum_star : ∀ i : ℕ+, (i : ℕ) ≤ n → ∀ (F : Finset ℕ+) (hF : F.Nonempty),
    (∀ t ∈ F, t ≤ i) → ∑ j ∈ F, x j ∈ Ultrafilter.betaAddStar p (B (F.min' hF))
  hB_extra : ∀ (i : ℕ+) (hi2 : 2 ≤ (i : ℕ)), (i : ℕ) ≤ n →
    B i ⊆ extra x ⟨(i : ℕ) - 1, Nat.sub_pos_of_lt hi2⟩

private lemma partialLipschitzState_step {y : ℕ+ → ℍ[ℤ]} {p : Ultrafilter ℍ[ℤ]}
    (hpK : AddSemigroup.IsMinimalIdempotentElem p)
    (hy_tail : p ∈ Ultrafilter.tailFinsetSumsClosure y)
    {A : Set ℍ[ℤ]} (hA : Set.IsAddCentralStarSet A)
    {extra : (ℕ+ → ℍ[ℤ]) → ℕ+ → Set ℍ[ℤ]}
    (hextra_congr : ∀ {x₁ x₂ : ℕ+ → ℍ[ℤ]} {k : ℕ+},
      (∀ i : ℕ+, i ≤ k → x₁ i = x₂ i) → extra x₁ k = extra x₂ k)
    (hextra_mem : ∀ {x : ℕ+ → ℍ[ℤ]} {k : ℕ+}, (∀ i : ℕ+, i ≤ k → x i ≠ 0) → extra x k ∈ p)
    (n : ℕ) (s : PartialLipschitzState y p A extra n) :
    ∃ s' : PartialLipschitzState y p A extra (n + 1),
      ∀ i : ℕ+, (i : ℕ) ≤ n → s'.x i = s.x i ∧ s'.H i = s.H i ∧ s'.B i = s.B i := by
  classical
  let _ : Infinite ℍ[ℤ] := Infinite.of_injective Quaternion.coe Quaternion.coe_injective
  have hA_mem : A ∈ p := hA p hpK
  have hne0_mem : {q : ℍ[ℤ] | q ≠ 0} ∈ p := isAddCentralStarSet_ne_zero_lipschitz p hpK
  let k : ℕ+ := match n with
    | 0 => 1
    | m + 1 => (s.H ⟨m + 1, Nat.succ_pos m⟩).max' (s.hH_ne _) + 1
  have hk_tail : Set.tailFinsetSums y k ∈ p :=
    (Ultrafilter.mem_tailFinsetSumsClosure_iff.mp hy_tail) k
  let D_extra : Set ℍ[ℤ] := if hn : 0 < n then extra s.x ⟨n, hn⟩ else Set.univ
  have hD_extra : D_extra ∈ p := by
    dsimp only [D_extra]
    split_ifs with hn
    · refine hextra_mem fun i hi ↦ ?_
      have hi_le : (i : ℕ) ≤ n := hi
      have hmem := s.hsum_star i hi_le {i} (Finset.singleton_nonempty i) fun _ ht ↦
        (Finset.mem_singleton.mp ht) ▸ le_rfl
      rw [Finset.sum_singleton, Finset.min'_singleton] at hmem
      exact s.hB_ne_zero i hi_le (Ultrafilter.betaAddStar_subset p (s.B i) hmem)
    · exact Filter.univ_mem
  let Fdom : Finset (Finset ℕ+) :=
    if hn : 0 < n then (pnatIicBox ⟨n, hn⟩).powerset.filter Finset.Nonempty else ∅
  let shiftSet : Finset ℕ+ → Set ℍ[ℤ] := fun F ↦
    if hF : F.Nonempty then
      Set.leftAddPreimageSet (∑ j ∈ F, s.x j) (Ultrafilter.betaAddStar p (s.B (F.min' hF)))
    else Set.univ
  let D_shifts : Set ℍ[ℤ] := ⋂ F ∈ Fdom, shiftSet F
  have hD_shifts : D_shifts ∈ p := by
    refine (Filter.biInter_finset_mem Fdom).mpr fun F hFF ↦ ?_
    dsimp only [shiftSet]
    split_ifs with hF
    · dsimp only [Fdom] at hFF
      split_ifs at hFF with hn
      · have hFle : ∀ t ∈ F, t ≤ (⟨n, hn⟩ : ℕ+) := fun t ht ↦
          mem_pnatIicBox.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hFF).1 ht)
        have hsum_mem := s.hsum_star ⟨n, hn⟩ le_rfl F hF hFle
        exact Ultrafilter.leftAddPreimageSet_betaAddStar_mem hpK.add_self hsum_mem
      · exact False.elim (Finset.notMem_empty F hFF)
    · exact Filter.univ_mem
  let Bnew : Set ℍ[ℤ] := A ∩ {q : ℍ[ℤ] | q ≠ 0} ∩ Set.tailFinsetSums y k ∩ D_extra ∩ D_shifts
  have hBnew_mem : Bnew ∈ p :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hA_mem hne0_mem)
      hk_tail) hD_extra) hD_shifts
  obtain ⟨xnew, hxnew_star⟩ :=
    Ultrafilter.nonempty_of_mem (Ultrafilter.betaAddStar_mem_of_add_self hpK.add_self hBnew_mem)
  have hxnew_B : xnew ∈ Bnew := Ultrafilter.betaAddStar_subset p Bnew hxnew_star
  obtain ⟨Hnew, hHnew_ne, hHnew_ge, hHnew_sum⟩ :=
    mem_tailFinsetSums_iff_sum.mp hxnew_B.1.1.2
  let np1 : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let x' : ℕ+ → ℍ[ℤ] := fun i ↦ if i = np1 then xnew else s.x i
  let H' : ℕ+ → Finset ℕ+ := fun i ↦ if i = np1 then Hnew else s.H i
  let B' : ℕ+ → Set ℍ[ℤ] := fun i ↦ if i = np1 then Bnew else s.B i
  have hagree : ∀ i : ℕ+, (i : ℕ) ≤ n → x' i = s.x i ∧ H' i = s.H i ∧ B' i = s.B i := by
    intro i hi
    have hne : i ≠ np1 := fun h ↦ by
      have hv := congrArg PNat.val h
      dsimp [np1] at hv
      omega
    simp [x', H', B', hne]
  have hH'_ne : ∀ i : ℕ+, (H' i).Nonempty := fun i ↦ by
    dsimp only [H']
    split_ifs
    · exact hHnew_ne
    · exact s.hH_ne i
  refine ⟨⟨x', H', B', hH'_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hagree⟩
  · intro i hi
    by_cases htop : i = np1
    · subst htop
      simp [x', H', hHnew_sum]
    · have hin : (i : ℕ) ≤ n := by
        have hne_val : (i : ℕ) ≠ n + 1 := fun h ↦ htop (PNat.eq h)
        omega
      rw [(hagree i hin).1, (hagree i hin).2.1]
      exact s.hx_eq i hin
  · intro i hi
    by_cases htop : (i : ℕ) + 1 = n + 1
    · have hi_eq : (i : ℕ) = n := by omega
      have hn_pos : 0 < n := by have := i.pos; omega
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hi_pnat : i = ⟨m + 1, Nat.succ_pos m⟩ := PNat.eq (by dsimp; omega)
      have hi1_pnat : i + 1 = np1 := PNat.eq (by change (i : ℕ) + 1 = n + 1; omega)
      have hk_eq : k = (s.H ⟨m + 1, Nat.succ_pos m⟩).max' (s.hH_ne _) + 1 := by
        dsimp only [k]; subst hm; rfl
      have hH_i : H' i = s.H ⟨m + 1, Nat.succ_pos m⟩ := (hagree i (by omega)).2.1.trans
        (congrArg s.H hi_pnat)
      have hH_i1 : H' (i + 1) = Hnew := by simp [H', hi1_pnat]
      have hmin_ge : k ≤ (H' (i + 1)).min' (hH'_ne (i + 1)) := by
        have hmem_min : (H' (i + 1)).min' (hH'_ne (i + 1)) ∈ Hnew := by
          rw [← hH_i1]; exact Finset.min'_mem _ _
        exact hHnew_ge _ hmem_min
      have hlt_k : (H' i).max' (hH'_ne i) < k := by
        rw [hk_eq]
        have hmax_eq : (H' i).max' (hH'_ne i) =
            (s.H ⟨m + 1, Nat.succ_pos m⟩).max' (s.hH_ne _) := by
          simp only [hH_i]
        rw [hmax_eq]
        exact PNat.lt_add_one_iff.mpr le_rfl
      exact lt_of_lt_of_le hlt_k hmin_ge
    · have hin : (i : ℕ) + 1 ≤ n := by omega
      have hne_i : i ≠ np1 := fun h ↦ by
        have hv := congrArg PNat.val h; dsimp [np1] at hv; omega
      have hne_i1 : i + 1 ≠ np1 := fun h ↦ by
        have hv := congrArg PNat.val h; dsimp [np1] at hv; change (i : ℕ) + 1 = n + 1 at hv; omega
      have h_eq := s.hH_lt i hin
      simpa only [H', hne_i, hne_i1, ↓reduceIte] using h_eq
  · intro i hi
    by_cases htop : i = np1
    · subst htop; simp [B', hBnew_mem]
    · have hin : (i : ℕ) ≤ n := by
        have hne_val : (i : ℕ) ≠ n + 1 := fun h ↦ htop (PNat.eq h)
        omega
      rw [(hagree i hin).2.2]; exact s.hB_mem i hin
  · intro i hi
    by_cases htop : i = np1
    · subst htop
      simpa [B'] using (Set.inter_subset_left.trans Set.inter_subset_left |>.trans
        Set.inter_subset_left |>.trans Set.inter_subset_left : Bnew ⊆ A)
    · have hin : (i : ℕ) ≤ n := by
        have hne_val : (i : ℕ) ≠ n + 1 := fun h ↦ htop (PNat.eq h)
        omega
      rw [(hagree i hin).2.2]; exact s.hB_sub_A i hin
  · intro i hi
    by_cases htop : i = np1
    · subst htop
      simpa [B'] using (Set.inter_subset_left.trans Set.inter_subset_left |>.trans
        Set.inter_subset_left |>.trans Set.inter_subset_right : Bnew ⊆ {q : ℍ[ℤ] | q ≠ 0})
    · have hin : (i : ℕ) ≤ n := by
        have hne_val : (i : ℕ) ≠ n + 1 := fun h ↦ htop (PNat.eq h)
        omega
      rw [(hagree i hin).2.2]; exact s.hB_ne_zero i hin
  · intro i hi F hF hFle
    by_cases hmem : np1 ∈ F
    · by_cases hsing : F = {np1}
      · subst hsing
        rw [Finset.sum_singleton, Finset.min'_singleton]
        simpa [x', B'] using hxnew_star
      · let G := F.erase np1
        have hGne : G.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hsing
          ext t
          simp only [Finset.mem_singleton]
          refine ⟨fun ht ↦ by_contra fun hne ↦ ?_, fun ht ↦ ht ▸ hmem⟩
          have hmemG : t ∈ G := Finset.mem_erase.mpr ⟨hne, ht⟩
          rw [hempty] at hmemG
          exact Finset.notMem_empty t hmemG
        have hG_sub : G ⊆ F := Finset.erase_subset np1 F
        have hG_le : ∀ t ∈ G, (t : ℕ) ≤ n := fun t ht ↦ by
          have htF := hG_sub ht
          have hti : (t : ℕ) ≤ (i : ℕ) := hFle t htF
          have hne_t : t ≠ np1 := (Finset.mem_erase.mp ht).1
          have hne_val : (t : ℕ) ≠ n + 1 := fun h ↦ hne_t (PNat.eq h)
          omega
        have hn_pos : 0 < n := by
          obtain ⟨t₀, ht₀⟩ := hGne
          have := t₀.pos
          have := hG_le t₀ ht₀
          omega
        have hmin_eq : F.min' hF = G.min' hGne := by
          apply le_antisymm
          · exact Finset.min'_le F _ (hG_sub (Finset.min'_mem G hGne))
          · have hmin_lt : F.min' hF < np1 := by
              have hle1 : F.min' hF ≤ G.min' hGne :=
                Finset.min'_le F _ (hG_sub (Finset.min'_mem G hGne))
              have hlt2 : (G.min' hGne : ℕ) ≤ n := hG_le _ (Finset.min'_mem G hGne)
              exact lt_of_le_of_lt hle1 (by change (G.min' hGne : ℕ) < n + 1; omega)
            exact Finset.min'_le G _ (Finset.mem_erase.mpr ⟨hmin_lt.ne, Finset.min'_mem F hF⟩)
        let m := G.min' hGne
        have hm_le : (m : ℕ) ≤ n := hG_le m (Finset.min'_mem G hGne)
        have hG_Fdom : G ∈ Fdom := by
          dsimp only [Fdom]
          split_ifs
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr fun t ht ↦ mem_pnatIicBox.mpr (hG_le t ht), hGne⟩
        have hshift := Set.mem_iInter₂.mp hxnew_B.2 G hG_Fdom
        dsimp only [shiftSet] at hshift
        split_ifs at hshift
        rw [Set.mem_leftAddPreimageSet_iff] at hshift
        have hsum_split : ∑ j ∈ F, x' j = (∑ j ∈ G, s.x j) + xnew := by
          rw [← Finset.sum_erase_add F x' hmem]
          have hxnp1 : x' np1 = xnew := by simp [x']
          rw [hxnp1]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ (hagree j (hG_le j hj)).1
        rw [hsum_split, hmin_eq, (hagree m hm_le).2.2]
        exact hshift
    · have hFle_n : ∀ t ∈ F, (t : ℕ) ≤ n := fun t ht ↦ by
        have hti : (t : ℕ) ≤ (i : ℕ) := hFle t ht
        have hne_t : t ≠ np1 := fun h ↦ hmem (h ▸ ht)
        have hne_val : (t : ℕ) ≠ n + 1 := fun h ↦ hne_t (PNat.eq h)
        omega
      have hn_pos : 0 < n := by
        obtain ⟨t₀, ht₀⟩ := hF
        have := t₀.pos
        have := hFle_n t₀ ht₀
        omega
      let np : ℕ+ := ⟨n, hn_pos⟩
      have hF_sum : ∑ j ∈ F, x' j = ∑ j ∈ F, s.x j :=
        Finset.sum_congr rfl fun j hj ↦ (hagree j (hFle_n j hj)).1
      have hmin_le : (F.min' hF : ℕ) ≤ n := hFle_n _ (Finset.min'_mem F hF)
      rw [hF_sum, (hagree (F.min' hF) hmin_le).2.2]
      exact s.hsum_star np le_rfl F hF hFle_n
  · intro i hi2 hi
    have hex_congr : ∀ k' : ℕ+, (k' : ℕ) ≤ n → extra s.x k' = extra x' k' := fun k' hk' ↦
      hextra_congr fun j hj ↦ ((hagree j (le_trans hj hk')).1).symm
    by_cases htop : i = np1
    · subst htop
      have hn_pos : 0 < n := by dsimp [np1] at hi2; omega
      have hpred : (⟨(np1 : ℕ) - 1, Nat.sub_pos_of_lt hi2⟩ : ℕ+) = ⟨n, hn_pos⟩ :=
        PNat.eq (by change (n + 1) - 1 = n; omega)
      rw [hpred, ← hex_congr ⟨n, hn_pos⟩ le_rfl]
      have hsub_extra : B' np1 ⊆ D_extra := by
        simpa [B'] using (Set.inter_subset_left.trans Set.inter_subset_right : Bnew ⊆ D_extra)
      simpa [D_extra, hn_pos] using hsub_extra
    · have hin : (i : ℕ) ≤ n := by
        have hne_val : (i : ℕ) ≠ n + 1 := fun h ↦ htop (PNat.eq h)
        omega
      have hpred_le : ((⟨(i : ℕ) - 1, Nat.sub_pos_of_lt hi2⟩ : ℕ+) : ℕ) ≤ n := by
        dsimp; omega
      rw [(hagree i hin).2.2, ← hex_congr _ hpred_le]
      exact s.hB_extra i hi2 hin

private lemma exists_lipschitz_subsystem_core {A : Set ℍ[ℤ]} (hA : Set.IsAddCentralStarSet A)
    {y : ℕ+ → ℍ[ℤ]} (hy : IsMinimalSeq y)
    {extra : (ℕ+ → ℍ[ℤ]) → ℕ+ → Set ℍ[ℤ]}
    (hextra_congr : ∀ {x₁ x₂ : ℕ+ → ℍ[ℤ]} {k : ℕ+},
      (∀ i : ℕ+, i ≤ k → x₁ i = x₂ i) → extra x₁ k = extra x₂ k)
    (hextra_mem : ∀ {p : Ultrafilter ℍ[ℤ]}, AddSemigroup.IsMinimalIdempotentElem p →
      ∀ {x : ℕ+ → ℍ[ℤ]} {k : ℕ+}, (∀ i : ℕ+, i ≤ k → x i ≠ 0) → extra x k ∈ p) :
    ∃ (x : ℕ+ → ℍ[ℤ]) (B : ℕ+ → Set ℍ[ℤ]),
      IsSumSubsystem x y ∧
      (∀ i : ℕ+, B i ⊆ A) ∧
      (∀ (F : Finset ℕ+) (hF : F.Nonempty), ∑ j ∈ F, x j ∈ B (F.min' hF)) ∧
      (∀ (i : ℕ+) (hi2 : 2 ≤ (i : ℕ)),
        B i ⊆ extra x ⟨(i : ℕ) - 1, Nat.sub_pos_of_lt hi2⟩) := by
  obtain ⟨p, hp_tail, hpK⟩ := isMinimalSeq_iff_exists_minimalIdempotent.mp hy
  let s₀ : PartialLipschitzState y p A extra 0 :=
    { x := fun _ ↦ 0
      H := fun _ ↦ {1}
      B := fun _ ↦ A
      hH_ne := fun _ ↦ Finset.singleton_nonempty 1
      hx_eq := fun i hi ↦ by have := i.pos; omega
      hH_lt := fun i hi ↦ by have := i.pos; omega
      hB_mem := fun i hi ↦ by have := i.pos; omega
      hB_sub_A := fun i hi ↦ by have := i.pos; omega
      hB_ne_zero := fun i hi ↦ by have := i.pos; omega
      hsum_star := fun i hi ↦ by have := i.pos; omega
      hB_extra := fun i _ hi ↦ by have := i.pos; omega }
  let tower : (n : ℕ) → PartialLipschitzState y p A extra n :=
    Nat.rec s₀ fun n sn ↦
      (partialLipschitzState_step hpK hp_tail hA hextra_congr (hextra_mem hpK) n sn).choose
  have hstep : ∀ n : ℕ, ∀ i : ℕ+, (i : ℕ) ≤ n →
      (tower (n + 1)).x i = (tower n).x i ∧
        (tower (n + 1)).H i = (tower n).H i ∧ (tower (n + 1)).B i = (tower n).B i :=
    fun n ↦ (partialLipschitzState_step hpK hp_tail hA hextra_congr (hextra_mem hpK) n
      (tower n)).choose_spec
  have hcoh : ∀ {n m : ℕ}, n ≤ m → ∀ i : ℕ+, (i : ℕ) ≤ n →
      (tower m).x i = (tower n).x i ∧
        (tower m).H i = (tower n).H i ∧ (tower m).B i = (tower n).B i := by
    intro n m hnm i hin
    induction hnm with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | @step k hnk ih =>
      obtain ⟨hxk, hHk, hBk⟩ := hstep k i (le_trans hin hnk)
      exact ⟨hxk.trans ih.1, hHk.trans ih.2.1, hBk.trans ih.2.2⟩
  let x : ℕ+ → ℍ[ℤ] := fun i ↦ (tower (i : ℕ)).x i
  let H : ℕ+ → Finset ℕ+ := fun i ↦ (tower (i : ℕ)).H i
  let B : ℕ+ → Set ℍ[ℤ] := fun i ↦ (tower (i : ℕ)).B i
  have hH_ne : ∀ i : ℕ+, (H i).Nonempty := fun i ↦ (tower (i : ℕ)).hH_ne i
  refine ⟨x, B, isSumSubsystem_iff_sum.mpr ⟨H, hH_ne, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    have hi1 : (tower ((i : ℕ) + 1)).H i = H i := (hcoh (Nat.le_succ _) i le_rfl).2.1
    have hi2 : (tower ((i : ℕ) + 1)).H (i + 1) = H (i + 1) := rfl
    have hlt := (tower ((i : ℕ) + 1)).hH_lt i le_rfl
    simpa only [hi1, hi2] using hlt
  · intro i
    exact (tower (i : ℕ)).hx_eq i le_rfl
  · intro i
    exact (tower (i : ℕ)).hB_sub_A i le_rfl
  · intro F hF
    let N : ℕ := (F.max' hF : ℕ)
    have hFleN : ∀ t ∈ F, (t : ℕ) ≤ N := fun t ht ↦ Finset.le_max' F t ht
    have hm_le : (F.min' hF : ℕ) ≤ N := hFleN _ (Finset.min'_mem F hF)
    have hsum_eq : ∑ j ∈ F, x j = ∑ j ∈ F, (tower N).x j :=
      Finset.sum_congr rfl fun j hj ↦ ((hcoh (hFleN j hj) j le_rfl).1).symm
    have hB_eq : B (F.min' hF) = (tower N).B (F.min' hF) :=
      ((hcoh hm_le (F.min' hF) le_rfl).2.2).symm
    rw [hsum_eq, hB_eq]
    refine Ultrafilter.betaAddStar_subset p _ ?_
    exact (tower N).hsum_star ⟨N, (F.max' hF).pos⟩ le_rfl F hF fun t ht ↦ hFleN t ht
  · intro i hi2
    have hsub := (tower (i : ℕ)).hB_extra i hi2 le_rfl
    have hcongr := hextra_congr (x₁ := (tower (i : ℕ)).x) (x₂ := x)
      (k := ⟨(i : ℕ) - 1, Nat.sub_pos_of_lt hi2⟩) fun j hj ↦ by
        have hj_nat : (j : ℕ) ≤ (i : ℕ) - 1 := hj
        have hj_le : (j : ℕ) ≤ (i : ℕ) := by omega
        exact (hcoh hj_le j le_rfl).1
    exact hcongr ▸ hsub

/-- Every additively $\mathrm{central}^\ast$ set `A ⊆ ℍ[ℤ]` and minimal sequence `y : ℕ+ → ℍ[ℤ]`
admit a sum subsystem `x` of `y` with `FS(x) ⊆ A` and `b * ∑ t ∈ F, x t ∈ A` whenever `m ≥ 2`,
`min F ≥ m`, and `b ∈ AP(x₁, ..., x_{m-1})`. -/
theorem centralStar_minimalSeq_allProducts_sum_lipschitz {A : Set ℍ[ℤ]}
    (hA : Set.IsAddCentralStarSet A) {y : ℕ+ → ℍ[ℤ]} (hy : IsMinimalSeq y) :
    ∃ x : ℕ+ → ℍ[ℤ], IsSumSubsystem x y ∧ finiteSums x ⊆ A ∧
      ∀ (m : ℕ+) (hm : 2 ≤ (m : ℕ)) (F : Finset ℕ+), F.Nonempty → (∀ t ∈ F, m ≤ t) →
        ∀ b ∈ allProductsPrefix x ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm⟩, b * ∑ t ∈ F, x t ∈ A := by
  let extra : (ℕ+ → ℍ[ℤ]) → ℕ+ → Set ℍ[ℤ] :=
    fun x k ↦ ⋂ a ∈ allProductsPrefix x k, Set.leftPreimageSet a A
  have hextra_congr : ∀ {x₁ x₂ : ℕ+ → ℍ[ℤ]} {k : ℕ+},
      (∀ i : ℕ+, i ≤ k → x₁ i = x₂ i) → extra x₁ k = extra x₂ k := fun h ↦ by
    dsimp only [extra]
    rw [allProductsPrefix_congr h]
  have hextra_mem : ∀ {p : Ultrafilter ℍ[ℤ]}, AddSemigroup.IsMinimalIdempotentElem p →
      ∀ {x : ℕ+ → ℍ[ℤ]} {k : ℕ+}, (∀ i : ℕ+, i ≤ k → x i ≠ 0) → extra x k ∈ p := by
    intro p hpK x k hx
    refine (Filter.biInter_mem (finite_allProductsPrefix x k)).mpr fun a ha ↦ ?_
    exact isAddCentralStarSet_leftMulPreimage_lipschitz hA (allProductsPrefix_ne_zero hx ha) p hpK
  obtain ⟨x, B, hsub, hBA, hsumB, hBext⟩ :=
    exists_lipschitz_subsystem_core hA hy hextra_congr hextra_mem
  refine ⟨x, hsub, ?_, ?_⟩
  · intro s hs
    obtain ⟨F, hF, rfl⟩ := mem_finiteSums_iff_sum.mp hs
    exact hBA (F.min' hF) (hsumB F hF)
  · intro m hm F hF hFm b hb
    let r := F.min' hF
    have hmr : m ≤ r := hFm r (Finset.min'_mem F hF)
    have hr2 : 2 ≤ (r : ℕ) := le_trans hm hmr
    have hpred_le : (⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm⟩ : ℕ+) ≤
        ⟨(r : ℕ) - 1, Nat.sub_pos_of_lt hr2⟩ := by
      change (m : ℕ) - 1 ≤ (r : ℕ) - 1
      have : (m : ℕ) ≤ (r : ℕ) := hmr
      omega
    have hb' : b ∈ allProductsPrefix x ⟨(r : ℕ) - 1, Nat.sub_pos_of_lt hr2⟩ :=
      allProductsPrefix_mono x hpred_le hb
    have hmem_ext := hBext r hr2 (hsumB F hF)
    exact Set.mem_leftPreimageSet_iff.mp (Set.mem_iInter₂.mp hmem_ext b hb')

/-- Explicit corollary: for any additively $\mathrm{central}^\ast$ set `A ⊆ ℍ[ℤ]` and minimal
sequence `y : ℕ+ → ℍ[ℤ]`, there is a sum subsystem `x` of `y` with
`FS(x) ∪ {b * x_m | m ≥ 2, b ∈ AP(x₁, ..., x_{m-1})} ⊆ A`. -/
theorem centralStar_minimalSeq_fs_and_ap_mul_lipschitz {A : Set ℍ[ℤ]}
    (hA : Set.IsAddCentralStarSet A) {y : ℕ+ → ℍ[ℤ]} (hy : IsMinimalSeq y) :
    ∃ x : ℕ+ → ℍ[ℤ], IsSumSubsystem x y ∧
      finiteSums x ∪ {s : ℍ[ℤ] | ∃ (m : ℕ+) (hm : 2 ≤ (m : ℕ)) (b : ℍ[ℤ]),
        b ∈ allProductsPrefix x ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm⟩ ∧ s = b * x m} ⊆ A := by
  obtain ⟨x, hsub, hfs, hall⟩ := centralStar_minimalSeq_allProducts_sum_lipschitz hA hy
  refine ⟨x, hsub, Set.union_subset hfs ?_⟩
  rintro s ⟨m, hm, b, hb, rfl⟩
  have h1 := hall m hm {m} (Finset.singleton_nonempty m)
    (fun _ ht ↦ (Finset.mem_singleton.mp ht) ▸ le_rfl) b hb
  simpa using h1

/-- Every additively $\mathrm{central}^\ast$ set `A ⊆ ℍ[ℤ]` and minimal sequence `y : ℕ+ → ℍ[ℤ]`
admit a sum subsystem `x` of `y` such that `FS(x) ∪ AP(x) ⊆ A`. -/
theorem centralStar_minimalSeq_fs_union_ap_lipschitz {A : Set ℍ[ℤ]}
    (hA : Set.IsAddCentralStarSet A) {y : ℕ+ → ℍ[ℤ]} (hy : IsMinimalSeq y) :
    ∃ x : ℕ+ → ℍ[ℤ], IsSumSubsystem x y ∧ finiteSums x ∪ allProducts x ⊆ A := by
  let extra : (ℕ+ → ℍ[ℤ]) → ℕ+ → Set ℍ[ℤ] := fun x k ↦
    (⋂ a ∈ allProductsPrefix x k, Set.leftPreimageSet a A) ∩
      (⋂ b ∈ allProductsPrefix x k, rightMulPreimage A b) ∩
      (⋂ a ∈ allProductsPrefix x k, ⋂ b ∈ allProductsPrefix x k, twoSidedMulPreimage a A b)
  have hextra_congr : ∀ {x₁ x₂ : ℕ+ → ℍ[ℤ]} {k : ℕ+},
      (∀ i : ℕ+, i ≤ k → x₁ i = x₂ i) → extra x₁ k = extra x₂ k := fun h ↦ by
    dsimp only [extra]
    rw [allProductsPrefix_congr h]
  have hextra_mem : ∀ {p : Ultrafilter ℍ[ℤ]}, AddSemigroup.IsMinimalIdempotentElem p →
      ∀ {x : ℕ+ → ℍ[ℤ]} {k : ℕ+}, (∀ i : ℕ+, i ≤ k → x i ≠ 0) → extra x k ∈ p := by
    intro p hpK x k hx
    have hfin := finite_allProductsPrefix x k
    have h1 : (⋂ a ∈ allProductsPrefix x k, Set.leftPreimageSet a A) ∈ p :=
      (Filter.biInter_mem hfin).mpr fun a ha ↦
        isAddCentralStarSet_leftMulPreimage_lipschitz hA (allProductsPrefix_ne_zero hx ha) p hpK
    have h2 : (⋂ b ∈ allProductsPrefix x k, rightMulPreimage A b) ∈ p :=
      (Filter.biInter_mem hfin).mpr fun b hb ↦
        isAddCentralStarSet_rightMulPreimage_lipschitz hA (allProductsPrefix_ne_zero hx hb) p hpK
    have h3 : (⋂ a ∈ allProductsPrefix x k,
        ⋂ b ∈ allProductsPrefix x k, twoSidedMulPreimage a A b) ∈ p :=
      (Filter.biInter_mem hfin).mpr fun a ha ↦ (Filter.biInter_mem hfin).mpr fun b hb ↦
        isAddCentralStarSet_twoSidedMulPreimage_lipschitz hA
          (allProductsPrefix_ne_zero hx ha) (allProductsPrefix_ne_zero hx hb) p hpK
    exact Filter.inter_mem (Filter.inter_mem h1 h2) h3
  obtain ⟨x, B, hsub, hBA, hsumB, hBext⟩ :=
    exists_lipschitz_subsystem_core hA hy hextra_congr hextra_mem
  refine ⟨x, hsub, Set.union_subset ?_ ?_⟩
  · intro s hs
    obtain ⟨F, hF, rfl⟩ := mem_finiteSums_iff_sum.mp hs
    exact hBA (F.min' hF) (hsumB F hF)
  · intro s hs
    have hxr_mem : ∀ r : ℕ+, x r ∈ B r := fun r ↦ by
      simpa using hsumB {r} (Finset.singleton_nonempty r)
    rcases mem_allProducts_decomp hs with
      ⟨r, rfl⟩ | ⟨r, hr, b, hb, rfl⟩ | ⟨r, hr, a, ha, rfl⟩ | ⟨r, hr, a, b, ha, hb, rfl⟩
    · exact hBA r (hxr_mem r)
    · have hext := hBext r hr (hxr_mem r)
      exact mem_rightMulPreimage_iff.mp (Set.mem_iInter₂.mp hext.1.2 b hb)
    · have hext := hBext r hr (hxr_mem r)
      exact Set.mem_leftPreimageSet_iff.mp (Set.mem_iInter₂.mp hext.1.1 a ha)
    · have hext := hBext r hr (hxr_mem r)
      exact mem_twoSidedMulPreimage_iff.mp
        (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hext.2 a ha) b hb)

end MainLipschitzTheorems

/-! ### 4. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The canonical sequence `n ↦ (n : ℤ)` is a minimal sequence in `(ℤ, +)`. -/
theorem isMinimalSeq_pnatCast_int : IsMinimalSeq (fun n : ℕ+ ↦ (n : ℤ)) := by
  let posSet : Set ℤ := {z : ℤ | 0 < z}
  have hthick : Set.IsAddThickSet posSet := by
    rw [Set.isAddThickSet_iff]
    intro F
    have hbd : ∃ M : ℤ, ∀ t ∈ F, M ≤ t := by
      induction F using Finset.cons_induction with
      | empty => exact ⟨0, by simp⟩
      | cons a s _ ih =>
        obtain ⟨M, hM⟩ := ih
        exact ⟨min a M, fun t ht ↦ by
          rcases Finset.mem_cons.mp ht with rfl | hts
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hM t hts)⟩
    obtain ⟨M, hM⟩ := hbd
    refine ⟨1 - M, fun t ht ↦ ?_⟩
    have hMt := hM t ht
    change (0 : ℤ) < t + (1 - M)
    omega
  obtain ⟨p, hpK, hp_pos⟩ :=
    Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp
      hthick.isAddPiecewiseSyndeticSet
  have hp_rem : p ∈ Ultrafilter.remainderSet ℤ :=
    Ultrafilter.addMinimalIdeal_subset_remainderSet_of_isCancelAdd hpK
  refine ⟨p, Ultrafilter.mem_tailFinsetSumsClosure_iff.mpr fun m ↦ ?_, hpK⟩
  have hfin : (Finset.Ico (1 : ℤ) (m : ℤ) : Set ℤ) ∉ p :=
    Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp_rem _ (Finset.finite_toSet _)
  have hdiff : posSet \ (Finset.Ico (1 : ℤ) (m : ℤ) : Set ℤ) ⊆
      Set.tailFinsetSums (fun n : ℕ+ ↦ (n : ℤ)) m := by
    rintro z ⟨hzpos, hznot⟩
    simp only [Finset.mem_coe, Finset.mem_Ico, not_and, not_lt] at hznot
    have hzpos' : (0 : ℤ) < z := hzpos
    have hmpos : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr m.pos
    have hmz : (m : ℤ) ≤ z := hznot hzpos'
    have hz_pos : 0 < z.toNat := by omega
    let k : ℕ+ := ⟨z.toNat, hz_pos⟩
    have hmk : m ≤ k := by change (m : ℕ) ≤ z.toNat; omega
    have hkz : (k : ℤ) = z := by change (z.toNat : ℤ) = z; omega
    exact hkz ▸ Set.apply_mem_tailFinsetSums (fun n : ℕ+ ↦ (n : ℤ)) hmk
  exact Filter.mem_of_superset
    (Filter.sdiff_mem hp_pos (Ultrafilter.compl_mem_iff_notMem.mpr hfin)) hdiff

/-- Intended-domain joint non-vacuity witness: there exist a minimal sequence `y : ℕ+ → ℍ[ℤ]`
and a proper additively $\mathrm{central}^\ast$ subset `A ⊆ ℍ[ℤ]` (`A ≠ Set.univ`) jointly
inhabiting the main Lipschitz quaternion sum-subsystem and all-product theorems. -/
theorem exists_nontrivial_lipschitz_main_witnesses :
    ∃ (y : ℕ+ → ℍ[ℤ]) (A : Set ℍ[ℤ]),
      IsMinimalSeq y ∧ Set.IsAddCentralStarSet A ∧ A ≠ Set.univ ∧
      (∃ x₁ : ℕ+ → ℍ[ℤ], IsSumSubsystem x₁ y ∧ finiteSums x₁ ⊆ A ∧
        ∀ (m : ℕ+) (hm : 2 ≤ (m : ℕ)) (F : Finset ℕ+), F.Nonempty → (∀ t ∈ F, m ≤ t) →
          ∀ b ∈ allProductsPrefix x₁ ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm⟩,
            b * ∑ t ∈ F, x₁ t ∈ A) ∧
      (∃ x₂ : ℕ+ → ℍ[ℤ], IsSumSubsystem x₂ y ∧ finiteSums x₂ ∪ allProducts x₂ ⊆ A) := by
  let y : ℕ+ → ℍ[ℤ] := interleaveLipschitz fun n : ℕ+ ↦ (n : ℤ)
  let A : Set ℍ[ℤ] := {q : ℍ[ℤ] | q ≠ 0}
  have hy : IsMinimalSeq y := isMinimalSeq_interleaveLipschitz isMinimalSeq_pnatCast_int
  have hA : Set.IsAddCentralStarSet A := isAddCentralStarSet_ne_zero_lipschitz
  have hAne : A ≠ Set.univ := fun huniv ↦ by
    have h0 : (0 : ℍ[ℤ]) ∈ A := by rw [huniv]; trivial
    exact h0 rfl
  exact ⟨y, A, hy, hA, hAne,
    centralStar_minimalSeq_allProducts_sum_lipschitz hA hy,
    centralStar_minimalSeq_fs_union_ap_lipschitz hA hy⟩

end NonVacuityWitnesses

end Papers.arxiv_2010_10306
