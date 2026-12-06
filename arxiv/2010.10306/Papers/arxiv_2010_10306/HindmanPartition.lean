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

public import Papers.arxiv_2010_10306.PartitionColoring

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hindman's Finite-Sums and Pairwise Sum/Product Partition Theorems

This module formalizes the two Section 1 background Ramsey theorems of Aninda Chakraborty,
*Combined Algebraic Properties in Gaussian and Quaternion Ring* (`arXiv:2010.10306`):

1. Hindman's Finite-Sums Theorem (`hindman_theorem`) on `(ℕ+, +)`.
2. Hindman's Pairwise Sum/Product Partition Theorem (`hindman_pairwise_sum_prod_partition`),
   constructing a finite nonempty-cell partition of `ℕ+` such that no cell contains
   `PS(x) ∪ PP(x)` for any injective sequence `x : ℕ+ → ℕ+`.

## Main declarations

- `hindman_theorem`: Hindman's theorem for finite colorings of `ℕ+`.
- `hindman_pairwise_sum_prod_partition`: finite partition of `ℕ+` avoiding `PS ∪ PP` of any
  injective sequence.

## Source correspondence

- `main.tex` (`arXiv:2010.10306`, Section 1):
  - Theorem 1.1 (`main.tex:56-65`): `hindman_theorem`.
  - Theorem 1.2 (`main.tex:79-84`, citing Hindman 1984, Theorem 2.11):
    `hindman_pairwise_sum_prod_partition`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2010_10306

open PartitionColoring

private lemma mul_pow_le_pow {k a b : ℕ} (h : a + k ≤ b) : 2 ^ k * 2 ^ a ≤ 2 ^ b := by
  rw [mul_comm, ← pow_add]; exact Nat.pow_le_pow_right (by decide) h

private lemma mem_finiteSums_pnat_iff_hindman_fs {x : ℕ+ → ℕ+} {s : ℕ+} :
    s ∈ finiteSums x ↔ Hindman.FS (show Stream' ℕ+ from fun n ↦ x n.succPNat) s := by
  rw [mem_finiteSums_iff, Hindman.fs_pnat_iff_exists_finsetSum]
  constructor
  · rintro ⟨H, hH, rfl⟩
    let e : ℕ+ ↪ ℕ := ⟨fun n ↦ (n : ℕ) - 1, fun a b h ↦ by
      apply PNat.eq; have ha := a.pos; have hb := b.pos; dsimp only at h; omega⟩
    refine ⟨H.map e, hH.map, ?_⟩
    rw [Finset.sum_map]
    change ∑ t ∈ H, (x (e t).succPNat : ℕ) = PNat.coeAddHom (H.nonemptyAddSum hH x)
    rw [Finset.map_nonemptyAddSum PNat.coeAddHom H hH x, Finset.nonemptyAddSum_eq_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 2; apply PNat.eq; have hn := n.pos; change (n : ℕ) - 1 + 1 = (n : ℕ); omega
  · rintro ⟨H, hH, hs⟩
    let e : ℕ ↪ ℕ+ := ⟨Nat.succPNat, fun a b h ↦ by
      have : a + 1 = b + 1 := congrArg PNat.val h; omega⟩
    refine ⟨H.map e, hH.map, PNat.eq ?_⟩
    change PNat.coeAddHom ((H.map e).nonemptyAddSum hH.map x) = (s : ℕ)
    rw [Finset.map_nonemptyAddSum PNat.coeAddHom (H.map e) hH.map x,
      Finset.nonemptyAddSum_eq_sum, Finset.sum_map]
    exact hs

/-- **Hindman's Theorem** on `(ℕ+, +)`: for every finite coloring `ℕ+ = ⋃ i : Fin r, A i`
(`0 < r`), there exist a sequence `x : ℕ+ → ℕ+` and a color `i : Fin r` with `finiteSums x ⊆ A i`.
-/
theorem hindman_theorem {r : ℕ} (hr : 0 < r) (A : Fin r → Set ℕ+)
    (hcov : (Set.univ : Set ℕ+) = ⋃ i : Fin r, A i) :
    ∃ (x : ℕ+ → ℕ+) (i : Fin r), finiteSums x ⊆ A i := by
  rcases r with _ | r
  · exact absurd hr (Nat.not_lt_zero 0)
  · have hsub : (Set.univ : Set ℕ+) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin (r + 1))), A i := by
      intro n _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ n)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
    obtain ⟨i, _, hiC⟩ := Set.isAddCentralSet_univ.exists_mem_inter_isAddCentralSet hsub
    obtain ⟨a, ha⟩ := hiC.exists_FS
    let x : ℕ+ → ℕ+ := fun n ↦ a.get ((n : ℕ) - 1)
    have hstream : (fun n : ℕ ↦ x n.succPNat) = a := by
      funext n; change a.get ((n.succPNat : ℕ) - 1) = a.get n; rw [Nat.succPNat_coe]; simp
    refine ⟨x, i, fun s hs ↦ ?_⟩
    rw [mem_finiteSums_pnat_iff_hindman_fs, hstream] at hs
    exact (ha s hs).2

private lemma case2c_low_bin_bdd {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) (hy_mono : StrictMono y)
    {c₀ : PartitionColor} (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀)
    {cOf dOf qOf : ℕ → ℕ}
    (hd_def : ∀ k, dOf k = aLog (y k) - cOf k)
    (hparams : ∀ k, 5 ≤ dOf k ∧ qOf k < 4 ∧ 2 ^ cOf k ≤ y k - 2 ^ aLog (y k) ∧
      y k - 2 ^ aLog (y k) < 2 ^ (cOf k + 1) ∧
      (4 + qOf k) * 2 ^ cOf k ≤ 4 * (y k - 2 ^ aLog (y k)) ∧
      4 * (y k - 2 ^ aLog (y k)) < (5 + qOf k) * 2 ^ cOf k ∧
      (c5Val (y k)).1.1 = dOf k % 3 ∧ (c5Val (y k)).2.1.1 = qOf k ∧
      (c5Val (y k)).2.2 = decide (dOf k < bVal (y k)))
    (hc_le : ∀ k, cOf k + dOf k = aLog (y k))
    (h16r : ∀ k, 16 * (y k - 2 ^ aLog (y k)) < 2 ^ aLog (y k))
    (hbdd : BddAbove (Set.range dOf)) : False := by
  obtain ⟨D, Q, i, j, hij, hDi, hDj, hQi, hQj, ha_gap⟩ :=
    exists_pair_const_d_q hy_mono (fun k ↦ by have := hy3 k; omega) hbdd
      (fun k ↦ (hparams k).2.1) 8
  have hD5 : 5 ≤ D := hDi ▸ (hparams i).1
  have hai := aLog_spec (by have := hy3 i; omega : 0 < y i)
  have haj := aLog_spec (by have := hy3 j; omega : 0 < y j)
  have hpi := hparams i; have hpj := hparams j; rw [hDi, hQi] at hpi; rw [hDj, hQj] at hpj
  have hci_le : cOf i + D = aLog (y i) := hDi ▸ hc_le i
  have hcj_le : cOf j + D = aLog (y j) := hDj ▸ hc_le j
  have h4yi_lt : 4 * y i < 2 ^ cOf j := by
    have h1 := mul_pow_le_pow (show aLog (y i) + 4 ≤ cOf j by omega)
    rw [pow_succ'] at hai; change 16 * 2 ^ aLog (y i) ≤ 2 ^ cOf j at h1; omega
  have hsum_in : 2 ^ aLog (y j) ≤ y i + y j ∧ y i + y j < 2 ^ (aLog (y j) + 1) := by
    have : 2 ^ (aLog (y j) + 1) = 2 * 2 ^ aLog (y j) := by ring
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show cOf j ≤ aLog (y j) by omega)
    have := h16r j; omega
  have hsum_pos : 0 < (y i + y j) - 2 ^ aLog (y j) := by omega
  obtain ⟨hmul_eq, hR_lt⟩ := prod_remainder_lt_pow hai.1 haj.1 (h16r i) (h16r j)
  let ri := y i - 2 ^ aLog (y i); let rj := y j - 2 ^ aLog (y j)
  let R := 2 ^ aLog (y i) * rj + 2 ^ aLog (y j) * ri + ri * rj
  have hmul_R : y i * y j - 2 ^ (aLog (y i) + aLog (y j)) = R := by
    rw [hmul_eq, Nat.add_sub_cancel_left]
  have hmul_in : 2 ^ (aLog (y i) + aLog (y j)) ≤ y i * y j ∧
      y i * y j < 2 ^ (aLog (y i) + aLog (y j) + 1) := by
    have : 2 ^ (aLog (y i) + aLog (y j) + 1) = 2 * 2 ^ (aLog (y i) + aLog (y j)) := by ring
    omega
  let C := aLog (y i) + aLog (y j) - D
  have hC_i : aLog (y j) + cOf i = C := by omega
  have hC_j : aLog (y i) + cOf j = C := by omega
  have h8rirj : 8 * (ri * rj) < 2 ^ C := by
    calc 8 * (ri * rj) < 8 * (2 ^ (cOf i + 1) * 2 ^ (cOf j + 1)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hpi.2.2.2.1 hpj.2.2.2.1) (by decide)
      _ = 2 ^ (cOf i + cOf j + 5) := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ C := Nat.pow_le_pow_right (by decide) (by omega)
  have hb1 := scale_pow_bounds C (2 ^ aLog (y i)) (pow_pos (by decide) _)
    (by rw [← hC_j, pow_add]) hpj.2.2.2.2.1 hpj.2.2.2.2.2.1
  have hb2 := scale_pow_bounds C (2 ^ aLog (y j)) (pow_pos (by decide) _)
    (by rw [← hC_i, pow_add]) hpi.2.2.2.2.1 hpi.2.2.2.2.2.1
  have hR_lo : (8 + 2 * Q) * 2 ^ C ≤ 4 * R := by
    calc (8 + 2 * Q) * 2 ^ C = (4 + Q) * 2 ^ C + (4 + Q) * 2 ^ C := by ring
      _ ≤ 4 * (2 ^ aLog (y i) * rj) + 4 * (2 ^ aLog (y j) * ri) := Nat.add_le_add hb1.1 hb2.1
      _ ≤ 4 * R := by dsimp only [R, ri, rj]; omega
  have hR_hi : 8 * R < (21 + 4 * Q) * 2 ^ C := by
    calc 8 * R = 2 * (4 * (2 ^ aLog (y i) * rj)) + 2 * (4 * (2 ^ aLog (y j) * ri)) +
          8 * (ri * rj) := by dsimp only [R, ri, rj]; ring
      _ < 2 * ((5 + Q) * 2 ^ C) + 2 * ((5 + Q) * 2 ^ C) + 2 ^ C := by
          have h1 := Nat.mul_lt_mul_of_pos_left hb1.2 (by decide : 0 < 2)
          have h2 := Nat.mul_lt_mul_of_pos_left hb2.2 (by decide : 0 < 2)
          dsimp only [ri, rj] at h8rirj ⊢; omega
      _ = (21 + 4 * Q) * 2 ^ C := by ring
  have heq_c5 := colNat_c5Val ((hcol i j hij.ne).1.trans (hcol i j hij.ne).2.symm)
  have h2C1 : 2 ^ (C + 1) = 2 * 2 ^ C := by ring
  have h2C2 : 2 ^ (C + 2) = 4 * 2 ^ C := by ring
  have hR_pos : 0 < R := by
    have h1 := le_trans (Nat.mul_le_mul_right _ (by omega : 8 ≤ 8 + 2 * Q)) hR_lo
    have := pow_pos (by decide : 0 < 2) C; omega
  have hc_sub : aLog (y j) - cOf j = D := by rw [← hDj, hd_def]
  rcases Nat.lt_or_ge Q 3 with hQ3 | hQ3
  · have hc_s1 : 2 ^ cOf j ≤ (y i + y j) - 2 ^ aLog (y j) := by
      have h1 := le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ 4 + Q)) hpj.2.2.2.2.1; omega
    have hc_s2 : (y i + y j) - 2 ^ aLog (y j) < 2 ^ (cOf j + 1) := by
      have h1 := lt_of_lt_of_le hpj.2.2.2.2.2.1 (Nat.mul_le_mul_right _ (by omega : 5 + Q ≤ 7))
      rw [pow_succ']; omega
    have hsum_fst := (c5Val_fst_eq hsum_in.1 hsum_in.2 hsum_pos hc_s1 hc_s2).1
    have hc_m1 : 2 ^ (C + 1) ≤ y i * y j - 2 ^ (aLog (y i) + aLog (y j)) := by
      have h1 := le_trans (Nat.mul_le_mul_right _ (by omega : 8 ≤ 8 + 2 * Q)) hR_lo
      rw [hmul_R, h2C1]; omega
    have hc_m2 : y i * y j - 2 ^ (aLog (y i) + aLog (y j)) < 2 ^ (C + 2) := by
      have h1 := lt_of_lt_of_le hR_hi (Nat.mul_le_mul_right _ (by omega : 21 + 4 * Q ≤ 29))
      rw [hmul_R, h2C2]; omega
    have hmul_fst := (c5Val_fst_eq hmul_in.1 hmul_in.2 (by rw [hmul_R]; exact hR_pos)
      hc_m1 hc_m2).1
    have heq1 := congrArg (fun p : Fin 3 × Fin 4 × Bool ↦ p.1.1) heq_c5
    rw [hsum_fst, hmul_fst, hc_sub, show aLog (y i) + aLog (y j) - (C + 1) = D - 1 by omega] at heq1
    omega
  · have hQ_eq : Q = 3 := by omega
    subst hQ_eq
    have hsum_q : (c5Val (y i + y j)).1.1 = D % 3 ∧ (c5Val (y i + y j)).2.1.1 = 3 ∨
        (c5Val (y i + y j)).1.1 = (D - 1) % 3 ∧ (c5Val (y i + y j)).2.1.1 = 0 := by
      by_cases hlt8 : 4 * (y i + y j - 2 ^ aLog (y j)) < 8 * 2 ^ cOf j
      · have e := c5Val_eq_of_bounds (c := cOf j) (q := 3)
          hsum_in.1 hsum_in.2 hsum_pos (by omega) (by omega) (by decide)
        exact Or.inl ⟨by rw [e.1, hc_sub], e.2.1⟩
      · have e := c5Val_eq_of_bounds (c := cOf j + 1) (q := 0) hsum_in.1 hsum_in.2 hsum_pos
          (by rw [pow_succ']; omega) (by rw [pow_succ']; omega) (by decide)
        exact Or.inr ⟨by rw [e.1, show aLog (y j) - (cOf j + 1) = D - 1 by omega], e.2.1⟩
    have hmul_q : (c5Val (y i * y j)).1.1 = (D - 1) % 3 ∧ (c5Val (y i * y j)).2.1.1 = 3 ∨
        (c5Val (y i * y j)).1.1 = (D - 2) % 3 ∧ (c5Val (y i * y j)).2.1.1 = 0 := by
      by_cases hlt16 : 4 * (y i * y j - 2 ^ (aLog (y i) + aLog (y j))) < 16 * 2 ^ C
      · have e := c5Val_eq_of_bounds (c := C + 1) (q := 3) hmul_in.1 hmul_in.2
          (by rw [hmul_R]; exact hR_pos) (by rw [hmul_R, h2C1]; omega)
          (by rw [hmul_R, h2C1]; omega) (by decide)
        exact Or.inl ⟨by rw [e.1, show aLog (y i) + aLog (y j) - (C + 1) = D - 1 by omega], e.2.1⟩
      · have e := c5Val_eq_of_bounds (c := C + 2) (q := 0) hmul_in.1 hmul_in.2
          (by rw [hmul_R]; exact hR_pos) (by rw [hmul_R, h2C2]; omega)
          (by rw [hmul_R, h2C2]; omega) (by decide)
        exact Or.inr ⟨by rw [e.1, show aLog (y i) + aLog (y j) - (C + 2) = D - 2 by omega], e.2.1⟩
    have heq1 := congrArg (fun p : Fin 3 × Fin 4 × Bool ↦ p.1.1) heq_c5
    have heq2 := congrArg (fun p : Fin 3 × Fin 4 × Bool ↦ p.2.1.1) heq_c5
    rcases hsum_q with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;>
      rcases hmul_q with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;> omega

private lemma case2c_low_bin_unbdd {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) (hy_mono : StrictMono y)
    (hb_mono : StrictMono (bVal ∘ y)) {c₀ : PartitionColor}
    (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀)
    {cOf dOf qOf : ℕ → ℕ}
    (hd_def : ∀ k, dOf k = aLog (y k) - cOf k)
    (hparams : ∀ k, 5 ≤ dOf k ∧ qOf k < 4 ∧ 2 ^ cOf k ≤ y k - 2 ^ aLog (y k) ∧
      y k - 2 ^ aLog (y k) < 2 ^ (cOf k + 1) ∧
      (4 + qOf k) * 2 ^ cOf k ≤ 4 * (y k - 2 ^ aLog (y k)) ∧
      4 * (y k - 2 ^ aLog (y k)) < (5 + qOf k) * 2 ^ cOf k ∧
      (c5Val (y k)).1.1 = dOf k % 3 ∧ (c5Val (y k)).2.1.1 = qOf k ∧
      (c5Val (y k)).2.2 = decide (dOf k < bVal (y k)))
    (hc_le : ∀ k, cOf k + dOf k = aLog (y k))
    (h16r : ∀ k, 16 * (y k - 2 ^ aLog (y k)) < 2 ^ aLog (y k))
    (hunb : ¬ BddAbove (Set.range dOf)) : False := by
  obtain ⟨j, hj0, haj_gt, hbj_gt, hdj_gt⟩ := exists_large_unbounded hy_mono hb_mono hunb
    0 (aLog (y 0) + bVal (y 0) + 10) (aLog (y 0) + dOf 0 + 10) (bVal (y 0) + 10)
  have hd0 := hc_le 0; have hdj := hc_le j
  rw [hd_def 0] at hd0 hbj_gt; rw [hd_def j] at hdj hdj_gt
  have hy0_pos : 0 < y 0 := by have := hy3 0; omega
  have hyj_pos : 0 < y j := by have := hy3 j; omega
  have ha0 := aLog_spec hy0_pos; have haj := aLog_spec hyj_pos
  have hp0 := hparams 0; have hpj := hparams j
  have hy0_small : 16 * y 0 < 2 ^ aLog (y j) := by
    have h1 := mul_pow_le_pow (show aLog (y 0) + 5 ≤ aLog (y j) by omega)
    rw [pow_succ'] at ha0; change 32 * 2 ^ aLog (y 0) ≤ 2 ^ aLog (y j) at h1; omega
  have hsum_in : 2 ^ aLog (y j) ≤ y 0 + y j ∧ y 0 + y j < 2 ^ (aLog (y j) + 1) := by
    have : 2 ^ (aLog (y j) + 1) = 2 * 2 ^ aLog (y j) := by ring
    have := h16r j; omega
  let rsum := (y 0 + y j) - 2 ^ aLog (y j)
  have hrsum_pos : 0 < rsum := by omega
  have hrsum_lt : rsum < 2 ^ (max (cOf j) (aLog (y 0)) + 2) := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (Nat.add_le_add_right (le_max_left (cOf j) (aLog (y 0))) 1)
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (Nat.add_le_add_right (le_max_right (cOf j) (aLog (y 0))) 1)
    rw [show max (cOf j) (aLog (y 0)) + 2 = (max (cOf j) (aLog (y 0)) + 1) + 1 by omega,
      pow_succ']
    dsimp only [rsum]; omega
  have hcsum_spec := aLog_spec hrsum_pos
  have hcsum_lt :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hcsum_spec.1 hrsum_lt)
  have hsum_false : (c5Val (y 0 + y j)).2.2 = false := by
    rw [(c5Val_fst_eq hsum_in.1 hsum_in.2 hrsum_pos hcsum_spec.1 hcsum_spec.2).2,
      bVal_add_of_lt hy0_pos hyj_pos (hb_mono hj0)]
    simp [show ¬ aLog (y j) - aLog rsum < bVal (y 0) by omega]
  obtain ⟨hmul_eq, hR_lt⟩ := prod_remainder_lt_pow ha0.1 haj.1 (h16r 0) (h16r j)
  let r0 := y 0 - 2 ^ aLog (y 0); let rj := y j - 2 ^ aLog (y j)
  let R := 2 ^ aLog (y 0) * rj + 2 ^ aLog (y j) * r0 + r0 * rj
  have hmul_in : 2 ^ (aLog (y 0) + aLog (y j)) ≤ y 0 * y j ∧
      y 0 * y j < 2 ^ (aLog (y 0) + aLog (y j) + 1) := by
    have : 2 ^ (aLog (y 0) + aLog (y j) + 1) = 2 * 2 ^ (aLog (y 0) + aLog (y j)) := by ring
    omega
  have hR_ge : 2 ^ (aLog (y j) + cOf 0) ≤ R := by
    calc 2 ^ (aLog (y j) + cOf 0) = 2 ^ aLog (y j) * 2 ^ cOf 0 := pow_add _ _ _
      _ ≤ 2 ^ aLog (y j) * r0 := Nat.mul_le_mul_left _ hp0.2.2.1
      _ ≤ R := by dsimp only [R]; omega
  have hR_pos : 0 < R := lt_of_lt_of_le (pow_pos (by decide) _) hR_ge
  have hcmul_spec := aLog_spec hR_pos
  have hcmul_ge : aLog (y j) + cOf 0 ≤ aLog R := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt hR_ge hcmul_spec.2); omega
  have hmul_diff : y 0 * y j - 2 ^ (aLog (y 0) + aLog (y j)) = R := by
    rw [hmul_eq, Nat.add_sub_cancel_left]
  have hmul_true : (c5Val (y 0 * y j)).2.2 = true := by
    rw [(c5Val_fst_eq hmul_in.1 hmul_in.2 (hmul_diff ▸ hR_pos)
      (hmul_diff ▸ hcmul_spec.1) (hmul_diff ▸ hcmul_spec.2)).2, bVal_mul hy0_pos hyj_pos,
      hmul_diff]
    simp [show aLog (y 0) + aLog (y j) - aLog R < bVal (y 0) + bVal (y j) by omega]
  have heq2 := congrArg (fun p : Fin 3 × Fin 4 × Bool ↦ p.2.2)
    (colNat_c5Val ((hcol 0 j hj0.ne).1.trans (hcol 0 j hj0.ne).2.symm))
  rw [hsum_false, hmul_true] at heq2; contradiction

private lemma case2c_low_bin {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) (hy_mono : StrictMono y)
    (hb_mono : StrictMono (bVal ∘ y)) (hu : ∀ k, 1 < uPart (y k))
    (hc4 : ∀ k, (c4Val (y k)).1 < 4) {c₀ : PartitionColor}
    (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀) : False := by
  let cOf : ℕ → ℕ := fun k ↦ Nat.log 2 (y k - 2 ^ aLog (y k))
  let dOf : ℕ → ℕ := fun k ↦ aLog (y k) - cOf k
  let qOf : ℕ → ℕ := fun k ↦ (4 * (y k - 2 ^ aLog (y k))) / 2 ^ cOf k - 4
  have hparams : ∀ k, 5 ≤ dOf k ∧ qOf k < 4 ∧ 2 ^ cOf k ≤ y k - 2 ^ aLog (y k) ∧
      y k - 2 ^ aLog (y k) < 2 ^ (cOf k + 1) ∧
      (4 + qOf k) * 2 ^ cOf k ≤ 4 * (y k - 2 ^ aLog (y k)) ∧
      4 * (y k - 2 ^ aLog (y k)) < (5 + qOf k) * 2 ^ cOf k ∧
      (c5Val (y k)).1.1 = dOf k % 3 ∧ (c5Val (y k)).2.1.1 = qOf k ∧
      (c5Val (y k)).2.2 = decide (dOf k < bVal (y k)) := fun k ↦
    c5_params_of_c4_lt (by have := hy3 k; omega) (hu k) (hc4 k)
  have hc_le : ∀ k, cOf k + dOf k = aLog (y k) := fun k ↦ by
    have hk := aLog_spec (by have := hy3 k; omega : 0 < y k)
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt
      (hparams k).2.2.1 (by rw [pow_succ'] at hk; omega : y k - 2 ^ aLog (y k) < 2 ^ aLog (y k)))
    dsimp only [dOf]; omega
  have h16r : ∀ k, 16 * (y k - 2 ^ aLog (y k)) < 2 ^ aLog (y k) := fun k ↦ by
    have hpk := hparams k; have := hc_le k
    have h1 := mul_pow_le_pow (show cOf k + 5 ≤ aLog (y k) by omega)
    have h2 := hpk.2.2.2.1; rw [pow_succ'] at h2
    change 32 * 2 ^ cOf k ≤ 2 ^ aLog (y k) at h1; omega
  by_cases hbdd : BddAbove (Set.range dOf)
  · exact case2c_low_bin_bdd hy3 hy_mono hcol (fun _ ↦ rfl) hparams hc_le h16r hbdd
  · exact case2c_low_bin_unbdd hy3 hy_mono hb_mono hcol (fun _ ↦ rfl) hparams hc_le h16r hbdd

private lemma case2d_high_bin_split {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) {c₀ : PartitionColor}
    (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀)
    {sOf : ℕ → ℕ} (hs_def : ∀ k, sOf k = 2 ^ (aLog (y k) + 1) - y k)
    (h16s : ∀ k, 16 * sOf k ≤ 2 ^ aLog (y k))
    {i j : ℕ} (hij : i < j) (hagap : aLog (y i) + 10 < aLog (y j)) (hsle : sOf j ≤ y i) :
    False := by
  have hai := aLog_spec (by have := hy3 i; omega : 0 < y i)
  have haj := aLog_spec (by have := hy3 j; omega : 0 < y j)
  have hsi_eq := hs_def i; have hsj_eq := hs_def j
  have h16si := h16s i; have h16sj := h16s j
  have hyi_small : 128 * y i < 2 ^ (aLog (y j) + 1) := by
    have h1 := mul_pow_le_pow (show aLog (y i) + 8 ≤ aLog (y j) + 1 by omega)
    rw [pow_succ'] at hai; change 256 * 2 ^ aLog (y i) ≤ 2 ^ (aLog (y j) + 1) at h1; omega
  have hsum_in : 2 ^ (aLog (y j) + 1) ≤ y i + y j ∧ y i + y j < 2 ^ (aLog (y j) + 2) := by
    have : 2 ^ (aLog (y j) + 2) = 2 * 2 ^ (aLog (y j) + 1) := by ring
    omega
  have hc4_sum : (c4Val (y i + y j)).1 = 0 := by
    rw [c4Val_val_eq hsum_in.1 hsum_in.2]
    exact Nat.div_eq_of_lt (by omega)
  obtain ⟨hmul_lo, hmul_hi, _, _⟩ := prod_deficit_bounds hai.2 haj.2
    (hsi_eq ▸ h16si) (hsj_eq ▸ h16sj)
  have h256mul := Nat.mul_le_mul
    (by have : 2 ^ (aLog (y i) + 1) = 2 * 2 ^ aLog (y i) := by ring
        omega : 31 * 2 ^ aLog (y i) ≤ 16 * y i)
    (by have : 2 ^ (aLog (y j) + 1) = 2 * 2 ^ aLog (y j) := by ring
        omega : 31 * 2 ^ aLog (y j) ≤ 16 * y j)
  rw [show 31 * 2 ^ aLog (y i) * (31 * 2 ^ aLog (y j)) =
      961 * 2 ^ (aLog (y i) + aLog (y j)) by rw [pow_add]; ring,
    show 16 * y i * (16 * y j) = 256 * (y i * y j) by ring] at h256mul
  have hc4_mul : 56 ≤ (c4Val (y i * y j)).1 := by
    rw [c4Val_val_eq hmul_lo hmul_hi]
    refine (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr ?_
    have h21 : 2 ^ (aLog (y i) + aLog (y j) + 1) = 2 * 2 ^ (aLog (y i) + aLog (y j)) := by ring
    rw [h21] at hmul_lo ⊢; omega
  have heq := colNat_c4Val ((hcol i j hij.ne).1.trans (hcol i j hij.ne).2.symm)
  omega

private lemma case2d_high_bin_bdd {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) (hy_mono : StrictMono y)
    {c₀ : PartitionColor} (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀)
    {sOf cOf dOf qOf : ℕ → ℕ}
    (hs_def : ∀ k, sOf k = 2 ^ (aLog (y k) + 1) - y k)
    (hd_def : ∀ k, dOf k = aLog (y k) + 1 - cOf k)
    (hparams : ∀ k, 5 ≤ dOf k ∧ qOf k < 4 ∧ 2 ^ cOf k ≤ sOf k ∧ sOf k < 2 ^ (cOf k + 1) ∧
      (4 + qOf k) * 2 ^ cOf k ≤ 4 * sOf k ∧ 4 * sOf k < (5 + qOf k) * 2 ^ cOf k ∧
      (c6Val (y k)).1.1 = dOf k % 3 ∧ (c6Val (y k)).2.1.1 = qOf k ∧
      (c6Val (y k)).2.2 = decide (dOf k < bVal (y k)))
    (h16s : ∀ k, 16 * sOf k ≤ 2 ^ aLog (y k))
    (hc_le : ∀ k, cOf k + dOf k = aLog (y k) + 1)
    (hsplit : ∀ i j : ℕ, i < j → aLog (y i) + 10 < aLog (y j) → y i < sOf j)
    (hbdd : BddAbove (Set.range dOf)) : False := by
  obtain ⟨D, Q, i, j, hij, hDi, hDj, hQi, hQj, ha_gap⟩ :=
    exists_pair_const_d_q hy_mono (fun k ↦ by have := hy3 k; omega) hbdd
      (fun k ↦ (hparams k).2.1) 11
  have hD5 : 5 ≤ D := hDi ▸ (hparams i).1
  have hai := aLog_spec (by have := hy3 i; omega : 0 < y i)
  have haj := aLog_spec (by have := hy3 j; omega : 0 < y j)
  have hpi := hparams i; have hpj := hparams j; rw [hDi, hQi] at hpi; rw [hDj, hQj] at hpj
  have hyi_lt_sj : y i < sOf j := hsplit i j hij (by omega)
  have hci_le : cOf i + D = aLog (y i) + 1 := hDi ▸ hc_le i
  have hcj_le : cOf j + D = aLog (y j) + 1 := hDj ▸ hc_le j
  have h4yi_lt : 32 * y i < 2 ^ cOf j := by
    have h1 := mul_pow_le_pow (show aLog (y i) + 6 ≤ cOf j by omega)
    rw [pow_succ'] at hai; change 64 * 2 ^ aLog (y i) ≤ 2 ^ cOf j at h1; omega
  have hsi_eq := hs_def i; have hsj_eq := hs_def j
  have hsum_in : 2 ^ aLog (y j) ≤ y i + y j ∧ y i + y j < 2 ^ (aLog (y j) + 1) :=
    ⟨le_trans haj.1 (Nat.le_add_left _ _), by omega⟩
  have hsum_diff : 2 ^ (aLog (y j) + 1) - (y i + y j) = sOf j - y i := by omega
  obtain ⟨hmul_lo, hmul_hi, _, hmul_diffZ⟩ :=
    prod_deficit_bounds hai.2 haj.2 (hsi_eq ▸ h16s i) (hsj_eq ▸ h16s j)
  let S := 2 ^ (aLog (y i) + aLog (y j) + 2) - y i * y j
  let C := aLog (y i) + aLog (y j) + 2 - D
  have hC_i : aLog (y j) + 1 + cOf i = C := by omega
  have hC_j : aLog (y i) + 1 + cOf j = C := by omega
  have h16sisj : 16 * (sOf i * sOf j) < 2 ^ C := by
    by_cases hD5eq : D = 5
    · have hsi_pos : 0 < sOf i := by have := hai.2; omega
      have hsj_pos : 0 < sOf j := by have := haj.2; omega
      have hmul_s := Nat.mul_le_mul (h16s i) (h16s j)
      have hpowC : 2 ^ (aLog (y i) + aLog (y j)) = 8 * 2 ^ C := by
        rw [show aLog (y i) + aLog (y j) = C + 3 by dsimp only [C]; omega, pow_add]; ring
      rw [show 16 * sOf i * (16 * sOf j) = 256 * (sOf i * sOf j) by ring, ← pow_add, hpowC]
        at hmul_s
      have := Nat.mul_pos hsi_pos hsj_pos; omega
    · calc 16 * (sOf i * sOf j) < 16 * (2 ^ (cOf i + 1) * 2 ^ (cOf j + 1)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hpi.2.2.2.1 hpj.2.2.2.1) (by decide)
        _ = 2 ^ (cOf i + cOf j + 6) := by rw [pow_add, pow_add]; ring
        _ ≤ 2 ^ C := Nat.pow_le_pow_right (by decide) (by dsimp only [C]; omega)
  have hb1 := scale_pow_bounds C (2 ^ (aLog (y i) + 1)) (pow_pos (by decide) _)
    (by rw [← hC_j, pow_add]) hpj.2.2.2.2.1 hpj.2.2.2.2.2.1
  have hb2 := scale_pow_bounds C (2 ^ (aLog (y j) + 1)) (pow_pos (by decide) _)
    (by rw [← hC_i, pow_add]) hpi.2.2.2.2.1 hpi.2.2.2.2.2.1
  have hsiZ : (sOf i : ℤ) = 2 ^ (aLog (y i) + 1) - y i := by rw [hsi_eq]; zify [hai.2.le]
  have hsjZ : (sOf j : ℤ) = 2 ^ (aLog (y j) + 1) - y j := by rw [hsj_eq]; zify [haj.2.le]
  have hSZ : (S : ℤ) = 2 ^ (aLog (y i) + 1) * (sOf j : ℤ) +
      2 ^ (aLog (y j) + 1) * (sOf i : ℤ) - (sOf i : ℤ) * (sOf j : ℤ) := by
    dsimp only [S]; zify [hmul_hi.le]; rw [hsiZ, hsjZ]; exact hmul_diffZ
  have hS_lo : (15 + 4 * Q) * 2 ^ C < 8 * S := by
    have h8_lo : (16 + 4 * Q) * 2 ^ C ≤ 8 * (2 ^ (aLog (y i) + 1) * sOf j) +
        8 * (2 ^ (aLog (y j) + 1) * sOf i) := by
      calc (16 + 4 * Q) * 2 ^ C = 2 * ((4 + Q) * 2 ^ C) + 2 * ((4 + Q) * 2 ^ C) := by ring
        _ ≤ 2 * (4 * (2 ^ (aLog (y i) + 1) * sOf j)) +
            2 * (4 * (2 ^ (aLog (y j) + 1) * sOf i)) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hb1.1) (Nat.mul_le_mul_left 2 hb2.1)
        _ = 8 * (2 ^ (aLog (y i) + 1) * sOf j) + 8 * (2 ^ (aLog (y j) + 1) * sOf i) := by ring
    have h8_loZ : (16 + 4 * (Q : ℤ)) * (2 ^ C : ℤ) ≤
        8 * ((2 ^ (aLog (y i) + 1) : ℤ) * (sOf j : ℤ)) +
          8 * ((2 ^ (aLog (y j) + 1) : ℤ) * (sOf i : ℤ)) := by exact_mod_cast h8_lo
    have h16Z : 16 * ((sOf i : ℤ) * (sOf j : ℤ)) < (2 ^ C : ℤ) := by exact_mod_cast h16sisj
    have hnonneg : (0 : ℤ) ≤ (sOf i : ℤ) * (sOf j : ℤ) := by positivity
    have h8SZ : (15 + 4 * (Q : ℤ)) * (2 ^ C : ℤ) < 8 * (S : ℤ) := by rw [hSZ]; linarith
    exact_mod_cast h8SZ
  have hS_hi : 4 * S < (10 + 2 * Q) * 2 ^ C := by
    have hS_le : S ≤ 2 ^ (aLog (y i) + 1) * sOf j + 2 ^ (aLog (y j) + 1) * sOf i := by
      have hnonneg : (0 : ℤ) ≤ (sOf i : ℤ) * (sOf j : ℤ) := by positivity
      have hSZ_le : (S : ℤ) ≤ (2 ^ (aLog (y i) + 1) : ℤ) * (sOf j : ℤ) +
          (2 ^ (aLog (y j) + 1) : ℤ) * (sOf i : ℤ) := by rw [hSZ]; linarith
      exact_mod_cast hSZ_le
    calc 4 * S ≤ 4 * (2 ^ (aLog (y i) + 1) * sOf j) + 4 * (2 ^ (aLog (y j) + 1) * sOf i) := by
          omega
      _ < (5 + Q) * 2 ^ C + (5 + Q) * 2 ^ C := Nat.add_lt_add hb1.2 hb2.2
      _ = (10 + 2 * Q) * 2 ^ C := by ring
  have heq_c6 := colNat_c6Val ((hcol i j hij.ne).1.trans (hcol i j hij.ne).2.symm)
  have h2C1 : 2 ^ (C + 1) = 2 * 2 ^ C := by ring
  have h2C2 : 2 ^ (C + 2) = 4 * 2 ^ C := by ring
  have hcofj_pos : 1 ≤ cOf j := by
    by_contra h0; rw [show cOf j = 0 by omega] at h4yi_lt; have := hy3 i; omega
  have hc_sub : aLog (y j) + 1 - cOf j = D := by rw [← hDj, hd_def]
  rcases eq_or_lt_of_le (Nat.zero_le Q) with rfl | hQ_pos
  · have hcj_sub : 2 ^ cOf j = 2 * 2 ^ (cOf j - 1) := by rw [← pow_succ']; congr 1; omega
    have hsum_q : (c6Val (y i + y j)).1.1 = D % 3 ∧ (c6Val (y i + y j)).2.1.1 = 0 ∨
        (c6Val (y i + y j)).1.1 = (D + 1) % 3 ∧ (c6Val (y i + y j)).2.1.1 = 3 := by
      by_cases hge4 : 4 * 2 ^ cOf j ≤ 4 * (2 ^ (aLog (y j) + 1) - (y i + y j))
      · have e := c6Val_eq_of_bounds (c := cOf j) (q := 0)
          hsum_in.1 hsum_in.2 hge4 (by rw [hsum_diff]; omega) (by decide)
        exact Or.inl ⟨by rw [e.1, hc_sub], e.2.1⟩
      · have hlo_s := hpj.2.2.2.2.1; rw [hcj_sub] at hlo_s
        have h4yi := h4yi_lt; rw [hcj_sub] at h4yi
        have hsum_ge : (4 + 3) * 2 ^ (cOf j - 1) ≤ 4 * (2 ^ (aLog (y j) + 1) - (y i + y j)) := by
          rw [hsum_diff]; omega
        have hsum_lt : 4 * (2 ^ (aLog (y j) + 1) - (y i + y j)) < (5 + 3) * 2 ^ (cOf j - 1) := by
          have h8 : (5 + 3) * 2 ^ (cOf j - 1) = 4 * 2 ^ cOf j := by rw [hcj_sub]; ring
          omega
        have e := c6Val_eq_of_bounds (c := cOf j - 1) (q := 3) hsum_in.1 hsum_in.2
          hsum_ge hsum_lt (by decide)
        exact Or.inr ⟨by rw [e.1, show aLog (y j) + 1 - (cOf j - 1) = D + 1 by omega], e.2.1⟩
    have hmul_q : (c6Val (y i * y j)).1.1 = D % 3 ∧ (c6Val (y i * y j)).2.1.1 = 3 ∨
        (c6Val (y i * y j)).1.1 = (D - 1) % 3 ∧ (c6Val (y i * y j)).2.1.1 = 0 := by
      by_cases hlt8 : 4 * S < 8 * 2 ^ C
      · have e := c6Val_eq_of_bounds (c := C) (q := 3) hmul_lo hmul_hi
          (by change (4 + 3) * 2 ^ C ≤ 4 * S; omega)
          (by change 4 * S < (5 + 3) * 2 ^ C; omega) (by decide)
        exact Or.inl ⟨by rw [e.1, show aLog (y i) + aLog (y j) + 2 - C = D by omega], e.2.1⟩
      · have e := c6Val_eq_of_bounds (c := C + 1) (q := 0) hmul_lo hmul_hi
          (by change (4 + 0) * 2 ^ (C + 1) ≤ 4 * S; rw [h2C1]; omega)
          (by change 4 * S < (5 + 0) * 2 ^ (C + 1); rw [h2C1]; omega) (by decide)
        exact Or.inr ⟨by rw [e.1, show aLog (y i) + aLog (y j) + 2 - (C + 1) = D - 1 by omega],
          e.2.1⟩
    have heq1 := congrArg (fun p : Fin 3 × Fin 4 × Bool ↦ p.1.1) heq_c6
    have heq2 := congrArg (fun p : Fin 3 × Fin 4 × Bool ↦ p.2.1.1) heq_c6
    rcases hsum_q with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;>
      rcases hmul_q with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;> omega
  · have hc_s1 : 2 ^ cOf j ≤ 2 ^ (aLog (y j) + 1) - (y i + y j) := by
      have h1 := le_trans (Nat.mul_le_mul_right _ (by omega : 5 ≤ 4 + Q)) hpj.2.2.2.2.1
      rw [hsum_diff]; omega
    have hc_s2 : 2 ^ (aLog (y j) + 1) - (y i + y j) < 2 ^ (cOf j + 1) := by
      have h1 := lt_of_lt_of_le hpj.2.2.2.2.2.1 (Nat.mul_le_mul_right _ (by omega : 5 + Q ≤ 8))
      rw [hsum_diff, pow_succ']; omega
    have hsum_fst := (c6Val_fst_eq hsum_in.1 hsum_in.2 hc_s1 hc_s2).1
    have hc_m1 : 2 ^ (C + 1) ≤ S := by
      have h1 := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 19 ≤ 15 + 4 * Q)) hS_lo
      rw [h2C1]; omega
    have hc_m2 : S < 2 ^ (C + 2) := by
      have h1 := lt_of_lt_of_le hS_hi (Nat.mul_le_mul_right _ (by omega : 10 + 2 * Q ≤ 16))
      rw [h2C2]; omega
    have hmul_fst := (c6Val_fst_eq hmul_lo hmul_hi hc_m1 hc_m2).1
    have heq1 := congrArg (fun p : Fin 3 × Fin 4 × Bool ↦ p.1.1) heq_c6
    rw [hsum_fst, hmul_fst, hc_sub, show aLog (y i) + aLog (y j) + 2 - (C + 1) = D - 1 by omega]
      at heq1
    omega

private lemma case2d_high_bin_unbdd {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) (hy_mono : StrictMono y)
    (hb_mono : StrictMono (bVal ∘ y)) {c₀ : PartitionColor}
    (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀)
    {sOf cOf dOf qOf : ℕ → ℕ}
    (hs_def : ∀ k, sOf k = 2 ^ (aLog (y k) + 1) - y k)
    (hd_def : ∀ k, dOf k = aLog (y k) + 1 - cOf k)
    (hparams : ∀ k, 5 ≤ dOf k ∧ qOf k < 4 ∧ 2 ^ cOf k ≤ sOf k ∧ sOf k < 2 ^ (cOf k + 1) ∧
      (4 + qOf k) * 2 ^ cOf k ≤ 4 * sOf k ∧ 4 * sOf k < (5 + qOf k) * 2 ^ cOf k ∧
      (c6Val (y k)).1.1 = dOf k % 3 ∧ (c6Val (y k)).2.1.1 = qOf k ∧
      (c6Val (y k)).2.2 = decide (dOf k < bVal (y k)))
    (h16s : ∀ k, 16 * sOf k ≤ 2 ^ aLog (y k))
    (hc_le : ∀ k, cOf k + dOf k = aLog (y k) + 1)
    (hsplit : ∀ i j : ℕ, i < j → aLog (y i) + 10 < aLog (y j) → y i < sOf j)
    (hunb : ¬ BddAbove (Set.range dOf)) : False := by
  obtain ⟨j, hj0, haj_gt, hbj_gt, hdj_gt⟩ := exists_large_unbounded hy_mono hb_mono hunb
    0 (aLog (y 0) + bVal (y 0) + 10) (aLog (y 0) + dOf 0 + 10) (bVal (y 0) + 10)
  have hd0 := hc_le 0; have hdj := hc_le j
  rw [hd_def 0] at hd0 hbj_gt; rw [hd_def j] at hdj hdj_gt
  have hy0_pos : 0 < y 0 := by have := hy3 0; omega
  have hyj_pos : 0 < y j := by have := hy3 j; omega
  have ha0 := aLog_spec hy0_pos; have haj := aLog_spec hyj_pos
  have hp0 := hparams 0; have hpj := hparams j
  have hs0_eq := hs_def 0; have hsj_eq := hs_def j
  have hy0_lt_sj : y 0 < sOf j := hsplit 0 j hj0 (by omega)
  have hsum_in : 2 ^ aLog (y j) ≤ y 0 + y j ∧ y 0 + y j < 2 ^ (aLog (y j) + 1) :=
    ⟨le_trans haj.1 (Nat.le_add_left _ _), by omega⟩
  have hcsum_spec := aLog_spec (by omega : 0 < 2 ^ (aLog (y j) + 1) - (y 0 + y j))
  have hcsum_le : aLog (2 ^ (aLog (y j) + 1) - (y 0 + y j)) ≤ cOf j := by
    have hlt : 2 ^ aLog (2 ^ (aLog (y j) + 1) - (y 0 + y j)) < 2 ^ (cOf j + 1) :=
      lt_of_le_of_lt hcsum_spec.1 (by omega)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt; omega
  have hsum_false : (c6Val (y 0 + y j)).2.2 = false := by
    rw [(c6Val_fst_eq hsum_in.1 hsum_in.2 hcsum_spec.1 hcsum_spec.2).2,
      bVal_add_of_lt hy0_pos hyj_pos (hb_mono hj0)]
    simp [show ¬ aLog (y j) + 1 - aLog (2 ^ (aLog (y j) + 1) - (y 0 + y j)) <
      bVal (y 0) by omega]
  obtain ⟨hmul_lo, hmul_hi, hmul_diff_nat, _⟩ :=
    prod_deficit_bounds ha0.2 haj.2 (hs0_eq ▸ h16s 0) (hsj_eq ▸ h16s j)
  let S := 2 ^ (aLog (y 0) + aLog (y j) + 2) - y 0 * y j
  have hS_ge : 2 ^ (aLog (y j) + cOf 0) ≤ S := by
    calc 2 ^ (aLog (y j) + cOf 0) = 2 ^ cOf 0 * 2 ^ aLog (y j) := by rw [pow_add, mul_comm]
      _ ≤ sOf 0 * y j := Nat.mul_le_mul hp0.2.2.1 haj.1
      _ ≤ S := by dsimp only [S]; rw [hs0_eq, hmul_diff_nat]; exact Nat.le_add_left _ _
  have hS_pos : 0 < S := lt_of_lt_of_le (pow_pos (by decide) _) hS_ge
  have hcmul_spec := aLog_spec hS_pos
  have hcmul_ge : aLog (y j) + cOf 0 ≤ aLog S := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt hS_ge hcmul_spec.2); omega
  have hmul_true : (c6Val (y 0 * y j)).2.2 = true := by
    rw [(c6Val_fst_eq hmul_lo hmul_hi hcmul_spec.1 hcmul_spec.2).2, bVal_mul hy0_pos hyj_pos]
    change decide (aLog (y 0) + aLog (y j) + 2 - aLog S < bVal (y 0) + bVal (y j)) = true
    simp [show aLog (y 0) + aLog (y j) + 2 - aLog S < bVal (y 0) + bVal (y j) by omega]
  have heq2 := congrArg (fun p : Fin 3 × Fin 4 × Bool ↦ p.2.2)
    (colNat_c6Val ((hcol 0 j hj0.ne).1.trans (hcol 0 j hj0.ne).2.symm))
  rw [hsum_false, hmul_true] at heq2; contradiction

private lemma case2d_high_bin {y : ℕ → ℕ} (hy3 : ∀ k, 3 ≤ y k) (hy_mono : StrictMono y)
    (hb_mono : StrictMono (bVal ∘ y)) (hc4 : ∀ k, 60 ≤ (c4Val (y k)).1) {c₀ : PartitionColor}
    (hcol : ∀ i j, i ≠ j → colNat (y i + y j) = c₀ ∧ colNat (y i * y j) = c₀) : False := by
  let sOf : ℕ → ℕ := fun k ↦ 2 ^ (aLog (y k) + 1) - y k
  let cOf : ℕ → ℕ := fun k ↦ Nat.log 2 (sOf k)
  let dOf : ℕ → ℕ := fun k ↦ aLog (y k) + 1 - cOf k
  let qOf : ℕ → ℕ := fun k ↦ (4 * sOf k) / 2 ^ cOf k - 4
  have hparams : ∀ k, 5 ≤ dOf k ∧ qOf k < 4 ∧ 2 ^ cOf k ≤ sOf k ∧ sOf k < 2 ^ (cOf k + 1) ∧
      (4 + qOf k) * 2 ^ cOf k ≤ 4 * sOf k ∧ 4 * sOf k < (5 + qOf k) * 2 ^ cOf k ∧
      (c6Val (y k)).1.1 = dOf k % 3 ∧ (c6Val (y k)).2.1.1 = qOf k ∧
      (c6Val (y k)).2.2 = decide (dOf k < bVal (y k)) := fun k ↦
    c6_params_of_c4_ge (by have := hy3 k; omega) (hc4 k)
  have h16s : ∀ k, 16 * sOf k ≤ 2 ^ aLog (y k) := fun k ↦ by
    have h60 := (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) (aLog (y k)))).mp (hc4 k)
    have : 2 ^ (aLog (y k) + 1) = 2 * 2 ^ aLog (y k) := by ring
    dsimp only [sOf]; omega
  have hc_le : ∀ k, cOf k + dOf k = aLog (y k) + 1 := fun k ↦ by
    have hk := aLog_spec (by have := hy3 k; omega : 0 < y k); have := h16s k
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt (hparams k).2.2.1 (by rw [pow_succ']; omega : sOf k < 2 ^ (aLog (y k) + 1)))
    dsimp only [dOf]; omega
  by_cases hsplit : ∃ i j : ℕ, i < j ∧ aLog (y i) + 10 < aLog (y j) ∧ sOf j ≤ y i
  · obtain ⟨i, j, hij, hagap, hsle⟩ := hsplit
    exact case2d_high_bin_split hy3 hcol (fun _ ↦ rfl) h16s hij hagap hsle
  · push Not at hsplit
    by_cases hbdd : BddAbove (Set.range dOf)
    · exact case2d_high_bin_bdd hy3 hy_mono hcol (fun _ ↦ rfl) (fun _ ↦ rfl)
        hparams h16s hc_le hsplit hbdd
    · exact case2d_high_bin_unbdd hy3 hy_mono hb_mono hcol (fun _ ↦ rfl) (fun _ ↦ rfl)
        hparams h16s hc_le hsplit hbdd

/-- **Hindman's Pairwise Sum/Product Partition Theorem** (Hindman 1984, Theorem 2.11):
there exists a finite nonempty-cell partition of `ℕ+` such that no cell contains `PS(x) ∪ PP(x)`
for any injective sequence `x : ℕ+ → ℕ+`. -/
theorem hindman_pairwise_sum_prod_partition :
    ∃ (ι : Type) (_ : Finite ι) (R : ι → Set ℕ+),
      (∀ i : ι, (R i).Nonempty) ∧ (⋃ i, R i) = Set.univ ∧
      Pairwise (Function.onFun Disjoint R) ∧
      ∀ (x : ℕ+ → ℕ+), Function.Injective x →
        ∀ i : ι, ¬ (pairwiseSums x ∪ pairwiseProducts x ⊆ R i) := by
  let ι := {c : PartitionColor // ∃ n : ℕ+, colNat (n : ℕ) = c}
  let R : ι → Set ℕ+ := fun c ↦ {n : ℕ+ | colNat (n : ℕ) = c.1}
  refine ⟨ι, inferInstance, R, fun i ↦ i.2, ?_, ?_, ?_⟩
  · ext n
    exact ⟨fun _ ↦ Set.mem_univ n, fun _ ↦ Set.mem_iUnion.mpr ⟨⟨colNat (n : ℕ), ⟨n, rfl⟩⟩, rfl⟩⟩
  · intro c₁ c₂ hne; rw [Function.onFun, Set.disjoint_left]
    intro n h1 h2; exact hne (Subtype.ext (h1.symm.trans h2))
  · intro x hx_inj c₀' hsub
    let c₀ := c₀'.1
    classical
    let S₀ : Set ℕ := {n : ℕ | 3 ≤ n ∧ ∃ k : ℕ+, (x k : ℕ) = n}
    have hrng : (Set.range fun k : ℕ+ ↦ (x k : ℕ)).Infinite :=
      Set.infinite_range_of_injective (PNat.coe_injective.comp hx_inj)
    have hdiff : (Set.range fun k : ℕ+ ↦ (x k : ℕ)) \ {n : ℕ | n < 3} ⊆ S₀ := by
      rintro n ⟨⟨k, rfl⟩, hnot⟩
      exact ⟨Nat.not_lt.mp hnot, k, rfl⟩
    have hS₀_inf : S₀.Infinite := (hrng.sdiff (Set.finite_lt_nat 3)).mono hdiff
    let y₀ : ℕ → ℕ := Nat.nth (· ∈ S₀)
    have hy₀_mono : StrictMono y₀ := Nat.nth_strictMono hS₀_inf
    have hy₀_mem : ∀ k, y₀ k ∈ S₀ := fun k ↦ Nat.nth_mem_of_infinite hS₀_inf k
    have hy₀3 : ∀ k, 3 ≤ y₀ k := fun k ↦ (hy₀_mem k).1
    have hy₀_col : ∀ i j, i ≠ j → colNat (y₀ i + y₀ j) = c₀ ∧ colNat (y₀ i * y₀ j) = c₀ := by
      intro i j hij
      obtain ⟨ki, hki⟩ := (hy₀_mem i).2; obtain ⟨kj, hkj⟩ := (hy₀_mem j).2
      have hk_ne : ki ≠ kj := fun heq ↦ hij (hy₀_mono.injective (by rw [← hki, ← hkj, heq]))
      have h1 : colNat ((x ki + x kj : ℕ+) : ℕ) = c₀ :=
        hsub (Or.inl (mem_pairwiseSums_iff.mpr ⟨ki, kj, hk_ne, rfl⟩))
      have h2 : colNat ((x ki * x kj : ℕ+) : ℕ) = c₀ :=
        hsub (Or.inr (mem_pairwiseProducts_iff.mpr ⟨ki, kj, hk_ne, rfl⟩))
      rw [PNat.add_coe, hki, hkj] at h1; rw [PNat.mul_coe, hki, hkj] at h2; exact ⟨h1, h2⟩
    by_cases hbdd : BddAbove (Set.range (bVal ∘ y₀))
    · exact case1_bounded_bVal hy₀3 hy₀_col hbdd
    · have hstep : ∀ i : ℕ, ∃ j, i < j ∧ bVal (y₀ i) < bVal (y₀ j) := fun i ↦ by
        rw [not_bddAbove_iff] at hbdd
        obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
          hbdd (max ((Finset.range (i + 1)).sup fun t ↦ bVal (y₀ t)) (bVal (y₀ i)))
        dsimp only [Function.comp_apply] at hj
        have hij : i < j := not_le.mp fun h ↦ by
          have := Finset.le_sup (f := fun t ↦ bVal (y₀ t))
            (Finset.mem_range.mpr (Nat.lt_add_one_iff.mpr h))
          omega
        exact ⟨j, hij, by omega⟩
      let φ : ℕ → ℕ := Nat.rec 0 fun _ i ↦ (hstep i).choose
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (hstep (φ n)).choose_spec.1
      let y₁ : ℕ → ℕ := y₀ ∘ φ; have hy₁3 : ∀ k, 3 ≤ y₁ k := fun k ↦ hy₀3 (φ k)
      have hy₁_mono : StrictMono y₁ := hy₀_mono.comp hφ_mono
      have hb₁_mono : StrictMono (bVal ∘ y₁) :=
        strictMono_nat_of_lt_succ fun n ↦ (hstep (φ n)).choose_spec.2
      have hy₁_col : ∀ i j, i ≠ j → colNat (y₁ i + y₁ j) = c₀ ∧ colNat (y₁ i * y₁ j) = c₀ :=
        fun i j hij ↦ hy₀_col (φ i) (φ j) (hφ_mono.injective.ne hij)
      by_cases h2a : ∃ i j : ℕ, i < j ∧ uPart (y₁ i) = 1 ∧ uPart (y₁ j) = 1
      · obtain ⟨i, j, hij, hui, huj⟩ := h2a
        have hsi := bVal_uPart_spec (by have := hy₁3 i; omega : 0 < y₁ i)
        have hsj := bVal_uPart_spec (by have := hy₁3 j; omega : 0 < y₁ j)
        have hb_lt : bVal (y₁ i) < bVal (y₁ j) := hb₁_mono hij
        have hsum_eq : y₁ i + y₁ j = 2 ^ bVal (y₁ i) * (1 + 2 ^ (bVal (y₁ j) - bVal (y₁ i))) := by
          have hpow : 2 ^ bVal (y₁ j) = 2 ^ bVal (y₁ i) * 2 ^ (bVal (y₁ j) - bVal (y₁ i)) := by
            rw [← pow_add, Nat.add_sub_of_le hb_lt.le]
          conv_lhs => rw [hsi.1, hsj.1, hui, huj, mul_one, mul_one, hpow]
          ring
        obtain ⟨c, hc⟩ := dvd_pow_self 2 (show bVal (y₁ j) - bVal (y₁ i) ≠ 0 by omega)
        have hu_sum := (bVal_uPart_eq_of_eq hsum_eq ⟨c, by rw [hc]; ring⟩).2
        have hu_gt : 1 < uPart (y₁ i + y₁ j) := by
          have : 0 < 2 ^ (bVal (y₁ j) - bVal (y₁ i)) := pow_pos (by decide) _; omega
        have hmul_eq : y₁ i * y₁ j = 2 ^ (bVal (y₁ i) + bVal (y₁ j)) * 1 := by
          conv_lhs => rw [hsi.1, hsj.1, hui, huj, mul_one, mul_one]
          rw [pow_add]; ring
        have hu_mul := (bVal_uPart_eq_of_eq hmul_eq odd_one).2
        have heq := colNat_uPart_eq_one
          ((hy₁_col i j hij.ne).1.trans (hy₁_col i j hij.ne).2.symm)
        rw [hu_mul, decide_eq_true rfl, decide_eq_false (by omega)] at heq
        contradiction
      · push Not at h2a
        let K₀ := if h : ∃ k₀, uPart (y₁ k₀) = 1 then h.choose + 1 else 0
        let y₂ : ℕ → ℕ := fun k ↦ y₁ (k + K₀)
        have hy₂3 : ∀ k, 3 ≤ y₂ k := fun k ↦ hy₁3 (k + K₀)
        have hy₂_mono : StrictMono y₂ := fun a b hab ↦ hy₁_mono (by omega)
        have hb₂_mono : StrictMono (bVal ∘ y₂) := fun a b hab ↦ hb₁_mono (by omega)
        have hu₂ : ∀ k, 1 < uPart (y₂ k) := fun k ↦ by
          have := (bVal_uPart_spec (by have := hy₂3 k; omega : 0 < y₂ k)).2.2
          have hne : uPart (y₂ k) ≠ 1 := by
            dsimp only [y₂, K₀]; split_ifs with h
            · exact h2a h.choose (k + (h.choose + 1)) (by omega) h.choose_spec
            · exact fun hk ↦ h ⟨k, hk⟩
          omega
        have hy₂_col : ∀ i j, i ≠ j → colNat (y₂ i + y₂ j) = c₀ ∧ colNat (y₂ i * y₂ j) = c₀ :=
          fun i j hij ↦ hy₁_col (i + K₀) (j + K₀) (by omega)
        by_cases h2b : ∃ i, 4 ≤ (c4Val (y₂ i)).1 ∧ (c4Val (y₂ i)).1 ≤ 59
        · obtain ⟨i, hlo, hhi⟩ := h2b; exact case2b_mid_bin hy₂3 hy₂_mono hy₂_col hlo hhi
        · push Not at h2b
          let J₁ : Set ℕ := {k : ℕ | (c4Val (y₂ k)).1 < 4}
          let J₂ : Set ℕ := {k : ℕ | 60 ≤ (c4Val (y₂ k)).1}
          have hunion : J₁ ∪ J₂ = Set.univ := Set.eq_univ_iff_forall.mpr fun k ↦ by
            by_cases h : (c4Val (y₂ k)).1 < 4 <;> [exact Or.inl h; exact Or.inr (h2b k (by omega))]
          rcases Set.infinite_union.mp (hunion ▸ Set.infinite_univ) with hJ₁ | hJ₂
          · let ψ := Nat.nth (· ∈ J₁)
            exact case2c_low_bin (fun k ↦ hy₂3 (ψ k)) (hy₂_mono.comp (Nat.nth_strictMono hJ₁))
              (hb₂_mono.comp (Nat.nth_strictMono hJ₁)) (fun k ↦ hu₂ (ψ k))
              (fun k ↦ Nat.nth_mem_of_infinite hJ₁ k)
              (fun i j hij ↦ hy₂_col (ψ i) (ψ j) ((Nat.nth_strictMono hJ₁).injective.ne hij))
          · let ψ := Nat.nth (· ∈ J₂)
            exact case2d_high_bin (fun k ↦ hy₂3 (ψ k)) (hy₂_mono.comp (Nat.nth_strictMono hJ₂))
              (hb₂_mono.comp (Nat.nth_strictMono hJ₂)) (fun k ↦ Nat.nth_mem_of_infinite hJ₂ k)
              (fun i j hij ↦ hy₂_col (ψ i) (ψ j) ((Nat.nth_strictMono hJ₂).injective.ne hij))

end Papers.arxiv_2010_10306
