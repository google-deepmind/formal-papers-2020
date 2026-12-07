module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", arXiv:2006.04124 (v1), https://arxiv.org/abs/2006.04124.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_04124.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate Binary-Search Branching Trees for Bounded Integer-Free Sets

This module constructs the balanced coordinate binary-search branching tree `bsFullTreeAux` for
compact integer-free sets contained in an $\ell_1$-ball $R \mathbb{B}_1^n$, together with bounds
on its size, depth, and edge bit-sizes. It is used in `CertifiedRecompilation` to handle the
large-tree regime $2^{n(4L + 16n + 4)} \le |\mathcal{T}|$ when bounding the index-inclusive
sparse Farkas certificate bit-size in Corollary 1.2.
-/

public section

namespace Papers.arxiv_2006_04124

private lemma bs_bt_size_leaf {n : ℕ} : (BranchingTree.leaf : BranchingTree n).size = 1 := rfl

private lemma bs_bt_size_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (BranchingTree.branch a b l r).size = 1 + l.size + r.size := rfl

private lemma bs_bt_bitSize_leaf {n : ℕ} : (BranchingTree.leaf : BranchingTree n).bitSize = 1 := rfl

private lemma bs_bt_bitSize_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (BranchingTree.branch a b l r).bitSize =
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.bitSize + r.bitSize := rfl

private lemma bs_bt_edgeLabels_leaf {n : ℕ} :
    (BranchingTree.leaf : BranchingTree n).edgeLabels = [] := rfl

private lemma bs_bt_edgeLabels_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (BranchingTree.branch a b l r).edgeLabels =
      (a, b) :: (-a, -b - 1) :: (l.edgeLabels ++ r.edgeLabels) := rfl

private lemma bs_bt_isProofFor_leaf {n : ℕ} (K : Set (Fin n → ℝ)) :
    (BranchingTree.leaf : BranchingTree n).IsProofFor K ↔ K = ∅ := Iff.rfl

/-- Depth (longest root-to-leaf path length) of a `BranchingTree`. -/
def btDepth {n : ℕ} : BranchingTree n → ℕ
  | .leaf => 0
  | .branch _ _ l r => 1 + max (btDepth l) (btDepth r)

/-- Leaf case of `btDepth`. -/
lemma btDepth_leaf {n : ℕ} : btDepth (BranchingTree.leaf : BranchingTree n) = 0 := by rfl

/-- Branch case of `btDepth`. -/
lemma btDepth_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    btDepth (.branch a b l r) = 1 + max (btDepth l) (btDepth r) := by rfl

/-- Depth of any `BranchingTree` is bounded by its node count `size`. -/
lemma btDepth_le_size {n : ℕ} (U : BranchingTree n) : btDepth U ≤ U.size := by
  induction U with
  | leaf => simp [btDepth, bs_bt_size_leaf]
  | branch _ _ l r ihl ihr =>
      simp only [btDepth, bs_bt_size_branch]
      omega

private def bsEVec {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 1

private lemma intToReal_bsEVec_dot {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    intToReal (bsEVec i) ⬝ᵥ x = x i := by
  rw [dotProduct]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j _ hj; simp [bsEVec, hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · simp [bsEVec]

private lemma intToReal_neg_bsEVec_dot {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    intToReal (-bsEVec i) ⬝ᵥ x = -(x i) := by
  have h : intToReal (-bsEVec i) = -intToReal (bsEVec i) := by ext j; simp
  rw [h, neg_dotProduct, intToReal_bsEVec_dot]

private lemma vecBitSize_pm_bsEVec_le {n : ℕ} (i : Fin n) (s : ℤ) (hs : s.natAbs ≤ 1) :
    vecBitSize (fun k ↦ ((s • bsEVec i) k : ℚ)) ≤ 4 * n := by
  rw [vecBitSize_def]
  have hterm : ∀ k : Fin n, ratBitSize ((s • bsEVec i) k : ℚ) ≤ 3 := by
    intro k
    by_cases hk : k = i
    · subst hk
      have h1 : s = -1 ∨ s = 0 ∨ s = 1 := by omega
      rcases h1 with rfl | rfl | rfl
      · have heq : ((-1 : ℤ) • bsEVec k) k = -1 := by
          simp only [bsEVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        rw [heq]; decide
      · have heq : ((0 : ℤ) • bsEVec k) k = 0 := by
          simp only [bsEVec, Pi.smul_apply, smul_eq_mul, zero_mul]
        rw [heq]; decide
      · have heq : ((1 : ℤ) • bsEVec k) k = 1 := by
          simp only [bsEVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        rw [heq]; decide
    · have heq : (s • bsEVec i) k = 0 := by
        simp only [bsEVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hk, mul_zero]
      rw [heq]; decide
  calc n + ∑ k : Fin n, ratBitSize ((s • bsEVec i) k : ℚ)
      ≤ n + ∑ _k : Fin n, 3 := Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦ hterm k) n
    _ = 4 * n := by simp; ring

private lemma intIneqBitSize_bsEVec_le {n : ℕ} (i : Fin n) (b : ℤ) (k : ℕ)
    (hb : b.natAbs ≤ 2 ^ k + 1) :
    intIneqBitSize (bsEVec i) b ≤ 4 * n + k + 4 ∧
      intIneqBitSize (-bsEVec i) (-b - 1) ≤ 4 * n + k + 4 := by
  have hrat : ∀ z : ℤ, z.natAbs ≤ 2 ^ k + 2 → ratBitSize (z : ℚ) ≤ k + 4 := by
    intro z hz
    rw [ratBitSize_def]
    have hden : (z : ℚ).den = 1 := Rat.den_intCast z
    have hnum : (z : ℚ).num = z := Rat.num_intCast z
    have hd1 : (1 : ℕ).size = 1 := by decide
    have hz_lt : z.natAbs < 2 ^ (k + 2) := by
      have h2k : 2 ^ k + 2 < 2 ^ (k + 2) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have h4 : (2 ^ 2 : ℕ) = 4 := by decide
        rw [pow_add, h4, mul_comm]
        omega
      omega
    rw [hnum, hden, hd1]
    have hsz := Nat.size_le.mpr hz_lt
    omega
  rw [intIneqBitSize_def, intIneqBitSize_def]
  have h1 : vecBitSize (fun k ↦ (bsEVec i k : ℚ)) ≤ 4 * n := by
    simpa using vecBitSize_pm_bsEVec_le i 1 (by decide)
  have h2 : vecBitSize (fun k ↦ ((-bsEVec i) k : ℚ)) ≤ 4 * n := by
    simpa using vecBitSize_pm_bsEVec_le i (-1) (by decide)
  have hr1 := hrat b (by omega)
  have hr2 := hrat (-b - 1) (by omega)
  omega

private def bsIntervalTree {n : ℕ} (i : Fin n) : ℕ → ℤ → BranchingTree n → BranchingTree n
  | 0, _, cont => cont
  | m + 1, lo, cont =>
      .branch (bsEVec i) (lo + (2 ^ m : ℤ) - 1)
        (bsIntervalTree i m lo cont)
        (bsIntervalTree i m (lo + (2 ^ m : ℤ)) cont)

private lemma bsIntervalTree_size {n : ℕ} (i : Fin n) (m : ℕ) (lo : ℤ)
    (cont : BranchingTree n) :
    (bsIntervalTree i m lo cont).size + 1 = 2 ^ m * (cont.size + 1) := by
  induction m generalizing lo with
  | zero => simp [bsIntervalTree]
  | succ m ih =>
      simp only [bsIntervalTree, bs_bt_size_branch]
      calc 1 + (bsIntervalTree i m lo cont).size + (bsIntervalTree i m (lo + 2 ^ m) cont).size + 1
          = ((bsIntervalTree i m lo cont).size + 1) +
              ((bsIntervalTree i m (lo + 2 ^ m) cont).size + 1) := by ring
        _ = 2 ^ m * (cont.size + 1) + 2 ^ m * (cont.size + 1) := by rw [ih lo, ih (lo + 2 ^ m)]
        _ = 2 ^ (m + 1) * (cont.size + 1) := by rw [pow_succ']; ring

private lemma bsIntervalTree_depth {n : ℕ} (i : Fin n) (m : ℕ) (lo : ℤ)
    (cont : BranchingTree n) :
    btDepth (bsIntervalTree i m lo cont) = m + btDepth cont := by
  induction m generalizing lo with
  | zero => simp [bsIntervalTree]
  | succ m ih =>
      simp only [bsIntervalTree, btDepth, ih lo, ih (lo + (2 ^ m : ℤ)), max_self]
      omega

private lemma bsIntervalTree_isProofFor {n : ℕ} (i : Fin n) (m : ℕ) (lo : ℤ)
    (cont : BranchingTree n) (S : Set (Fin n → ℝ))
    (hS : ∀ x ∈ S, (lo : ℝ) ≤ x i ∧ x i ≤ ((lo + (2 ^ m : ℤ) - 1 : ℤ) : ℝ))
    (hcont : ∀ z : ℤ, lo ≤ z → z < lo + (2 ^ m : ℤ) →
      cont.IsProofFor (S ∩ {x | x i = (z : ℝ)})) :
    (bsIntervalTree i m lo cont).IsProofFor S := by
  induction m generalizing lo S with
  | zero =>
      simp only [bsIntervalTree]
      have hsub : S ⊆ S ∩ {x | x i = (lo : ℝ)} := by
        intro x hx
        obtain ⟨hlo, hhi⟩ := hS x hx
        exact ⟨hx, le_antisymm (by simpa using hhi) hlo⟩
      exact (hcont lo le_rfl (by omega)).mono hsub
  | succ m ih =>
      simp only [bsIntervalTree]
      set mid : ℤ := lo + (2 ^ m : ℤ) - 1
      have hmid1 : mid + 1 = lo + (2 ^ m : ℤ) := by simp [mid]
      have h2mpow : (2 ^ (m + 1) : ℤ) = 2 * 2 ^ m := pow_succ' 2 m
      constructor
      · refine ih lo (S ∩ halfspace (intToReal (bsEVec i)) (mid : ℝ)) ?_ ?_
        · intro x hx
          refine ⟨(hS x hx.1).1, ?_⟩
          have hm : intToReal (bsEVec i) ⬝ᵥ x ≤ (mid : ℝ) := hx.2
          rw [intToReal_bsEVec_dot] at hm
          simpa [mid] using hm
        · intro z hz1 hz2
          exact (hcont z hz1 (by omega)).mono
            (Set.inter_subset_inter_left _ Set.inter_subset_left)
      · refine ih (lo + (2 ^ m : ℤ))
          (S ∩ halfspace (intToReal (-bsEVec i)) ((-mid - 1 : ℤ) : ℝ)) ?_ ?_
        · intro x hx
          have hm : intToReal (-bsEVec i) ⬝ᵥ x ≤ ((-mid - 1 : ℤ) : ℝ) := hx.2
          rw [intToReal_neg_bsEVec_dot] at hm
          push_cast at hm
          have hlo : ((lo + (2 ^ m : ℤ) : ℤ) : ℝ) ≤ x i := by
            rw [← hmid1]; push_cast; linarith
          have hhi : x i ≤ ((lo + (2 ^ m : ℤ) + (2 ^ m : ℤ) - 1 : ℤ) : ℝ) := by
            have heq : lo + (2 ^ m : ℤ) + (2 ^ m : ℤ) - 1 = lo + (2 ^ (m + 1) : ℤ) - 1 := by
              rw [h2mpow]; ring
            rw [heq]
            exact (hS x hx.1).2
          exact ⟨hlo, hhi⟩
        · intro z hz1 hz2
          exact (hcont z (by omega) (by omega)).mono
            (Set.inter_subset_inter_left _ Set.inter_subset_left)

private lemma bsIntervalTree_edge_bounds {n : ℕ} (i : Fin n) (m : ℕ) (lo : ℤ)
    (cont : BranchingTree n) (k_max : ℕ) (hk : m ≤ k_max)
    (hlo : lo.natAbs ≤ 2 ^ k_max) (hhi : (lo + (2 ^ m : ℤ)).natAbs ≤ 2 ^ k_max)
    (hcont : ∀ e ∈ cont.edgeLabels, intIneqBitSize e.1 e.2 ≤ 4 * n + k_max + 4) :
    ∀ e ∈ (bsIntervalTree i m lo cont).edgeLabels,
      intIneqBitSize e.1 e.2 ≤ 4 * n + k_max + 4 := by
  induction m generalizing lo with
  | zero => exact hcont
  | succ m ih =>
      intro e he
      simp only [bsIntervalTree, bs_bt_edgeLabels_branch, List.mem_cons, List.mem_append] at he
      set mid : ℤ := lo + (2 ^ m : ℤ) - 1
      have h2m : (1 : ℤ) ≤ 2 ^ m := by exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
      have h2mpow : (2 ^ (m + 1) : ℤ) = 2 * 2 ^ m := pow_succ' 2 m
      have hmid_abs : mid.natAbs ≤ 2 ^ k_max + 1 := by omega
      have hmid_bnd := intIneqBitSize_bsEVec_le i mid k_max hmid_abs
      have hmid1_abs : (lo + (2 ^ m : ℤ)).natAbs ≤ 2 ^ k_max := by omega
      have hhi' : (lo + (2 ^ m : ℤ) + (2 ^ m : ℤ)).natAbs ≤ 2 ^ k_max := by
        have heq : lo + (2 ^ m : ℤ) + (2 ^ m : ℤ) = lo + (2 ^ (m + 1) : ℤ) := by
          rw [h2mpow]; ring
        rwa [heq]
      rcases he with rfl | rfl | hl | hr
      · exact hmid_bnd.1
      · exact hmid_bnd.2
      · exact ih lo (by omega) hlo hmid1_abs e hl
      · exact ih (lo + (2 ^ m : ℤ)) (by omega) hmid1_abs hhi' e hr

private def bsCoordTree {n : ℕ} (i : Fin n) (k : ℕ) (cont : BranchingTree n) : BranchingTree n :=
  let W : ℤ := (2 ^ k : ℤ)
  .branch (bsEVec i) (-W - 1) .leaf
    (.branch (bsEVec i) (W - 1) (bsIntervalTree i (k + 1) (-W) cont) .leaf)

private lemma bsCoordTree_size {n : ℕ} (i : Fin n) (k : ℕ) (cont : BranchingTree n) :
    (bsCoordTree i k cont).size ≤ 2 ^ (k + 3) * cont.size := by
  simp only [bsCoordTree, bs_bt_size_branch, bs_bt_size_leaf]
  have his := bsIntervalTree_size i (k + 1) (-(2 ^ k : ℤ)) cont
  have h1 : 1 ≤ cont.size := cont.one_le_size
  have h2k : 2 ≤ 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [pow_succ']
    omega
  have hpow : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by rw [pow_add]; ring
  nlinarith

private lemma bsCoordTree_depth {n : ℕ} (i : Fin n) (k : ℕ) (cont : BranchingTree n) :
    btDepth (bsCoordTree i k cont) ≤ k + 3 + btDepth cont := by
  simp only [bsCoordTree, btDepth, bsIntervalTree_depth]
  omega

private lemma bsCoordTree_isProofFor {n : ℕ} (i : Fin n) (k : ℕ) (cont : BranchingTree n)
    (S : Set (Fin n → ℝ)) (R : ℕ) (hWR : R ≤ 2 ^ k - 1)
    (hS : S ⊆ l1Ball n (R : ℝ))
    (hcont : ∀ z : ℤ, -(2 ^ k : ℤ) ≤ z → z < (2 ^ k : ℤ) →
      cont.IsProofFor (S ∩ {x | x i = (z : ℝ)})) :
    (bsCoordTree i k cont).IsProofFor S := by
  simp only [bsCoordTree]
  set W : ℤ := (2 ^ k : ℤ)
  have hbox : ∀ x ∈ S, -(R : ℝ) ≤ x i ∧ x i ≤ (R : ℝ) := by
    intro x hx
    have hx1 : realL1Norm x ≤ (R : ℝ) := mem_l1Ball_iff.mp (hS hx)
    have hxi : |x i| ≤ realL1Norm x := by
      rw [realL1Norm_def]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    exact abs_le.mp (hxi.trans hx1)
  have hR_le_W : (R : ℝ) ≤ (W : ℝ) - 1 := by
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hnat : R + 1 ≤ 2 ^ k := by omega
    have hreal : ((R + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
    have hW : (W : ℝ) = (2 : ℝ) ^ k := by simp [W]
    push_cast at hreal
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [bs_bt_isProofFor_leaf]
    ext x
    simp only [Set.mem_inter_iff, mem_halfspace_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hle
    rw [intToReal_bsEVec_dot] at hle
    have hlo := (hbox x hx).1
    push_cast at hle
    linarith
  · refine bsIntervalTree_isProofFor i (k + 1) (-W) cont _ ?_ ?_
    · intro x hx
      have hlo : ((-W : ℤ) : ℝ) ≤ x i := by
        have hm := hx.1.2
        rw [mem_halfspace_iff, intToReal_neg_bsEVec_dot] at hm
        push_cast at hm ⊢
        linarith
      have hhi : x i ≤ ((W - 1 : ℤ) : ℝ) := by
        simpa [mem_halfspace_iff, intToReal_bsEVec_dot] using hx.2
      have heq : (-W + (2 ^ (k + 1) : ℤ) - 1 : ℤ) = W - 1 := by
        simp only [W]; rw [pow_succ']; ring
      rw [heq]
      exact ⟨hlo, hhi⟩
    · intro z hz1 hz2
      have hz2' : z < (2 ^ k : ℤ) := by
        have : -W + (2 ^ (k + 1) : ℤ) = (2 ^ k : ℤ) := by
          simp only [W]; rw [pow_succ']; ring
        omega
      exact (hcont z hz1 hz2').mono
        (Set.inter_subset_inter_left _ (Set.inter_subset_left.trans Set.inter_subset_left))
  · rw [bs_bt_isProofFor_leaf]
    ext x
    simp only [Set.mem_inter_iff, mem_halfspace_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hle
    rw [intToReal_neg_bsEVec_dot] at hle
    have hhi := (hbox x hx.1).2
    push_cast at hle
    linarith

private lemma bsCoordTree_edge_bounds {n : ℕ} (i : Fin n) (k : ℕ)
    (cont : BranchingTree n)
    (hcont : ∀ e ∈ cont.edgeLabels, intIneqBitSize e.1 e.2 ≤ 4 * n + (k + 1) + 4) :
    ∀ e ∈ (bsCoordTree i k cont).edgeLabels,
      intIneqBitSize e.1 e.2 ≤ 4 * n + (k + 1) + 4 := by
  intro e he
  simp only [bsCoordTree, bs_bt_edgeLabels_branch, List.mem_cons, List.mem_append] at he
  set W : ℤ := (2 ^ k : ℤ)
  have h2k : (1 : ℤ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
  have h2k1 : (2 ^ (k + 1) : ℤ) = 2 * 2 ^ k := pow_succ' 2 k
  have hW_pos : (0 : ℤ) ≤ W := by simp [W]
  have hW_le_B : W ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := by
    push_cast
    rw [h2k1]
    simp only [W]
    linarith
  have hnatabs : ∀ (z : ℤ) (m : ℕ), -(m : ℤ) ≤ z → z ≤ (m : ℤ) → z.natAbs ≤ m := by
    intro z m h1 h2
    omega
  have hb1 : (-W - 1).natAbs ≤ 2 ^ (k + 1) + 1 :=
    hnatabs (-W - 1) (2 ^ (k + 1) + 1) (by push_cast; omega) (by push_cast; omega)
  have hb2 : (W - 1).natAbs ≤ 2 ^ (k + 1) + 1 :=
    hnatabs (W - 1) (2 ^ (k + 1) + 1) (by push_cast; omega) (by push_cast; omega)
  have h1 := intIneqBitSize_bsEVec_le i (-W - 1) (k + 1) hb1
  have h2 := intIneqBitSize_bsEVec_le i (W - 1) (k + 1) hb2
  rcases he with rfl | rfl | h_nil | h_r
  · exact h1.1
  · exact h1.2
  · simp only [bs_bt_edgeLabels_leaf, List.not_mem_nil] at h_nil
  · rcases h_r with rfl | rfl | hmem | h_nil2
    · exact h2.1
    · exact h2.2
    · refine bsIntervalTree_edge_bounds i (k + 1) (-W) cont (k + 1) le_rfl ?_ ?_ hcont e hmem
      · exact hnatabs (-W) (2 ^ (k + 1)) (by omega) (by omega)
      · have heq : -W + (2 ^ (k + 1) : ℤ) = W := by simp only [W]; rw [h2k1]; ring
        rw [heq]
        exact hnatabs W (2 ^ (k + 1)) (by omega) (by omega)
    · simp only [bs_bt_edgeLabels_leaf, List.not_mem_nil] at h_nil2

/-- Balanced coordinate binary-search branching tree over coordinates `0, ..., m - 1` with range
`[-2 ^ k, 2 ^ k - 1]` per coordinate. -/
def bsFullTreeAux {n : ℕ} (k : ℕ) : ℕ → BranchingTree n
  | 0 => .leaf
  | m + 1 =>
      if h : m < n then
        bsCoordTree ⟨m, h⟩ k (bsFullTreeAux k m)
      else
        .leaf

/-- Size bound `(bsFullTreeAux k m).size ≤ (2 ^ (k + 3)) ^ m`. -/
lemma bsFullTreeAux_size {n : ℕ} (k m : ℕ) (hm : m ≤ n) :
    (bsFullTreeAux (n := n) k m).size ≤ (2 ^ (k + 3)) ^ m := by
  induction m with
  | zero => simp [bsFullTreeAux, bs_bt_size_leaf]
  | succ m ih =>
      have hlt : m < n := by omega
      simp only [bsFullTreeAux, hlt, ↓reduceDIte]
      calc (bsCoordTree ⟨m, hlt⟩ k (bsFullTreeAux k m)).size
          ≤ 2 ^ (k + 3) * (bsFullTreeAux (n := n) k m).size := bsCoordTree_size _ _ _
        _ ≤ 2 ^ (k + 3) * (2 ^ (k + 3)) ^ m := Nat.mul_le_mul_left _ (ih (by omega))
        _ = (2 ^ (k + 3)) ^ (m + 1) := (pow_succ' (2 ^ (k + 3)) m).symm

/-- Depth bound `btDepth (bsFullTreeAux k m) ≤ m * (k + 3)`. -/
lemma bsFullTreeAux_depth {n : ℕ} (k m : ℕ) (hm : m ≤ n) :
    btDepth (bsFullTreeAux (n := n) k m) ≤ m * (k + 3) := by
  induction m with
  | zero => simp [bsFullTreeAux, btDepth]
  | succ m ih =>
      have hlt : m < n := by omega
      simp only [bsFullTreeAux, hlt, ↓reduceDIte]
      have hd := bsCoordTree_depth ⟨m, hlt⟩ k (bsFullTreeAux (n := n) k m)
      have ihm := ih (by omega)
      nlinarith

/-- Edge bit-size bound for `bsFullTreeAux k m`. -/
lemma bsFullTreeAux_edge_bounds {n : ℕ} (k m : ℕ) :
    ∀ e ∈ (bsFullTreeAux (n := n) k m).edgeLabels,
      intIneqBitSize e.1 e.2 ≤ 4 * n + (k + 1) + 4 := by
  induction m with
  | zero => simp [bsFullTreeAux, bs_bt_edgeLabels_leaf]
  | succ m ih =>
      by_cases hlt : m < n
      · simp only [bsFullTreeAux, hlt, ↓reduceDIte]
        exact bsCoordTree_edge_bounds ⟨m, hlt⟩ k (bsFullTreeAux k m) ih
      · simp [bsFullTreeAux, hlt, bs_bt_edgeLabels_leaf]

/-- Validity of `bsFullTreeAux k m` as an integer-infeasibility proof for `S ⊆ l1Ball n R`. -/
lemma bsFullTreeAux_isProofFor {n : ℕ} (k m R : ℕ) (hWR : R ≤ 2 ^ k - 1)
    (hm : m ≤ n) (S : Set (Fin n → ℝ))
    (hS_ball : S ⊆ l1Ball n (R : ℝ))
    (hS_disj : Disjoint S (intPoints (Fin n)))
    (hS_int : ∀ j : Fin n, m ≤ j.1 → ∃ z : ℤ, ∀ x ∈ S, x j = (z : ℝ)) :
    (bsFullTreeAux (n := n) k m).IsProofFor S := by
  induction m generalizing S with
  | zero =>
      simp only [bsFullTreeAux, bs_bt_isProofFor_leaf]
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      choose z hz using fun j : Fin n ↦ hS_int j (Nat.zero_le j.1)
      have hx_int : x ∈ intPoints (Fin n) := ⟨z, funext fun j ↦ (hz j x hx).symm⟩
      exact (Set.disjoint_left.mp hS_disj hx) hx_int
  | succ m ih =>
      have hlt : m < n := by omega
      simp only [bsFullTreeAux, hlt, ↓reduceDIte]
      refine bsCoordTree_isProofFor ⟨m, hlt⟩ k (bsFullTreeAux k m) S R hWR hS_ball ?_
      intro z _ _
      refine ih (by omega) (S ∩ {x | x ⟨m, hlt⟩ = (z : ℝ)})
        (Set.inter_subset_left.trans hS_ball)
        (Disjoint.mono_left Set.inter_subset_left hS_disj) ?_
      intro j hj
      by_cases hjm : j.1 = m
      · refine ⟨z, fun x hx ↦ ?_⟩
        have hj_eq : j = ⟨m, hlt⟩ := Fin.ext hjm
        simpa [hj_eq] using hx.2
      · obtain ⟨w, hw⟩ := hS_int j (by omega)
        exact ⟨w, fun x hx ↦ hw x hx.1⟩

/-- Upper bound on `U.bitSize` when every edge inequality has bit-size at most `B`. -/
lemma bt_bitSize_le_of_edgeLabels_bound {n : ℕ} {U : BranchingTree n} {B : ℕ}
    (hB : ∀ e ∈ U.edgeLabels, intIneqBitSize e.1 e.2 ≤ B) :
    U.bitSize ≤ U.size * (3 + 3 * B) := by
  induction U with
  | leaf => rw [bs_bt_bitSize_leaf, bs_bt_size_leaf]; omega
  | branch a b l r ihl ihr =>
      have ha : intIneqBitSize a b ≤ B := hB (a, b) (by rw [bs_bt_edgeLabels_branch]; simp)
      have hna : intIneqBitSize (-a) (-b - 1) ≤ B :=
        hB (-a, -b - 1) (by rw [bs_bt_edgeLabels_branch]; simp)
      have hl := ihl (fun e he ↦ hB e (by rw [bs_bt_edgeLabels_branch]; simp [he]))
      have hr := ihr (fun e he ↦ hB e (by rw [bs_bt_edgeLabels_branch]; simp [he]))
      rw [bs_bt_bitSize_branch, bs_bt_size_branch]
      have hdist : (1 + l.size + r.size) * (3 + 3 * B) =
          (3 + 3 * B) + l.size * (3 + 3 * B) + r.size * (3 + 3 * B) := by ring
      omega

/-- Elementary growth bound `9 * n < 2 ^ (4 * n)` for `1 ≤ n`. -/
lemma nine_mul_lt_two_pow_four_mul (n : ℕ) (hn : 1 ≤ n) : 9 * n < 2 ^ (4 * n) := by
  induction n with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · decide
      · have h1 := ih hm
        have h2 : 2 ^ (4 * (m + 1)) = 16 * 2 ^ (4 * m) := by
          rw [mul_add, mul_one, pow_add]; ring
        omega

end Papers.arxiv_2006_04124
