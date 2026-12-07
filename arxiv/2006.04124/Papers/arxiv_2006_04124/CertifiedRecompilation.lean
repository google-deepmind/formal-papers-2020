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
public import Papers.arxiv_2006_04124.FarkasAndLifting
public import Papers.arxiv_2006_04124.LPBitSize
public import Papers.arxiv_2006_04124.BranchingRecompilation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2006_04124.CertifiedBinarySearch

/-!
# Certified Branching Proof Recompilation for Rational Polytopes

This module formalizes Section 3.4 (Proof of Corollary 1.2, lines 2317–2353) and the
corresponding statement in Section 1.4 (lines 587–594) of Dadush and Tiwari, *"On the Complexity
of Branching Proofs"* (`arXiv:2006.04124v1`) under standard Lean axioms:

- Soundness of certified branching proofs (`CertifiedBranchingTree.isProofFor_toBranchingTree`):
  every valid `CertifiedBranchingTree` for $C x \le d$ yields a valid underlying `BranchingTree`
  for `polyhedronSet (C.map Rat.cast) (fun i ↦ (d i : ℝ))`.
- Bounded rational polytope $\ell_1$-radius bound (`polytope_subset_l1Ball_of_bounded`): every
  bounded rational polyhedron $K = \{x \in \mathbb{R}^n : C x \le d\}$ ($n \ge 1$) satisfies
  $1 \le r$ (`bounded_rational_polyhedron_r_pos`) and
  $K \subseteq 2^{4 L + 16 n} \mathbb{B}_1^n$ where $L = \langle C, d \rangle$, proved via
  `lp_max_ratBitSize_le` over sign vectors $y \in \{-1, 1\}^n$.
- Sparse rational Farkas leaf certification (`exists_sparse_leaf_farkas`) and recursive tree
  certification (`exists_certified_tree_indexed_aux`): every branching proof `U` for $K$ with edge
  bit-sizes bounded by `B_row` extends to a `CertifiedBranchingTree` of identical topology whose
  leaf Farkas certificates each have active bit-size at most
  $6 (n + 1) (\langle C \rangle + (n + 1) B_{\mathrm{row}})$.
- Corollary 1.2 (`certifiedBranchingProof_polytope_bound` and index-inclusive companion
  `certifiedBranchingProof_polytope_indexed_bound`): every branching proof $\mathcal{T}$ for a
  rational polytope $K = \{x \in \mathbb{R}^n : C x \le d\}$ ($n \ge 1$, bit-size
  $L = \langle C, d \rangle$) admits a certified branching proof $\mathcal{T}'$ with
  $|\mathcal{T}'| \le 9 n |\mathcal{T}|$, sparse certificate bit-size
  `T'.sparseBitSize ≤ 230000 * n ^ 6 * L * T.size`, index-inclusive sparse bit-size
  `T'.indexedSparseBitSize ≤ 230000 * n ^ 6 * L * T.size`, and dense bit-size
  `T'.denseBitSize ≤ T'.sparseBitSize + 3 * r * T'.size + 3 * T'.leafDepthSum`.
- Encoding analysis on caterpillar trees (`caterpillarTree`,
  `caterpillar_denseBitSize_lower_bound`, `exists_valid_caterpillar_certifiedBranchingTree`): any
  certified branching tree whose underlying binary tree is a right-skewed caterpillar of $k$
  internal nodes ($|\mathcal{T}| = 2 k + 1$) satisfies `2 * T.denseBitSize ≥ 3 * k * (k + 3)`
  ($\Omega(|\mathcal{T}|^2)$), and valid certified caterpillar proofs exist for every $k \ge 1$
  (`exists_valid_caterpillar_certifiedBranchingTree`), clarifying that the $O(n^6 L |\mathcal{T}|)$
  proof in Section 3.4 measures active Farkas entries (`sparseBitSize` / `indexedSparseBitSize`)
  rather than zero-padded dense leaf vectors (`denseBitSize`).
- Concrete two-dimensional non-vacuity witness on the rational square
  $[1/4, 3/4]^2$ (`unitHalfBoxPolytope_certified_nonvacuity`).

## Main declarations

- `CertifiedBranchingTree.isProofFor_toBranchingTree`.
- `bounded_rational_polyhedron_r_pos`, `polytope_subset_l1Ball_of_bounded`.
- `exists_sparse_leaf_farkas`, `certifiedBranchingProof_polytope_bound`,
  `certifiedBranchingProof_polytope_indexed_bound`.
- `caterpillarTree`, `caterpillar_denseBitSize_lower_bound`,
  `exists_valid_caterpillar_certifiedBranchingTree`.
- `unitHalfBoxPolytope_certified_nonvacuity`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`):
  - Section 2.2, Definition 2.5 (L1080–1094): Certified branching proofs and soundness
    (`CertifiedBranchingTree.isProofFor_toBranchingTree`).
  - Section 1.4, Corollary 1.2 (L587–594) and Section 3.4 (L2317–2353):
    `polytope_subset_l1Ball_of_bounded`, `exists_sparse_leaf_farkas`,
    `certifiedBranchingProof_polytope_bound`.

## Formalization Notes

In Section 3.4 (L2321), the proof writes $\langle y \rangle \le 2 n$ for $y \in \{-1, 1\}^n$,
whereas Definition 2.3 gives $\langle \pm 1 \rangle = 1 + 1 + 1 = 3$ and hence
$\langle y \rangle = 4 n$; this changes only the constant in $R = 2^{O(L + n)}$ and does not affect
Corollary 1.2. Additionally, in Section 3.4 (L2344–2352), bounding the leaf certificates by
$O(n^5 L)$ per leaf counts the nonzero entries of $\lambda_{v'}$ (`sparseBitSize`), whereas dense
vector encoding of $\lambda_{v'} \in \mathbb{Q}^{r + m_{v'}}$ under Definition 2.5 (`denseBitSize`)
incurs an extra $\Omega(\sum_{v'} m_{v'})$ term that grows as $\Omega(|\mathcal{T}'|^2)$ on
unbalanced caterpillar trees (`caterpillar_denseBitSize_lower_bound`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2006_04124

/-! ### Private equation lemmas and soundness of certified branching trees -/

section TreeEquationsAndSoundness

private lemma bt_size_leaf {n : ℕ} : (BranchingTree.leaf : BranchingTree n).size = 1 := rfl

private lemma bt_size_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (BranchingTree.branch a b l r).size = 1 + l.size + r.size := rfl

private lemma bt_bitSize_leaf {n : ℕ} : (BranchingTree.leaf : BranchingTree n).bitSize = 1 := rfl

private lemma bt_bitSize_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (BranchingTree.branch a b l r).bitSize =
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.bitSize + r.bitSize := rfl

private lemma bt_edgeLabels_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (BranchingTree.branch a b l r).edgeLabels =
      (a, b) :: (-a, -b - 1) :: (l.edgeLabels ++ r.edgeLabels) := rfl

private lemma bt_isProofFor_leaf {n : ℕ} (K : Set (Fin n → ℝ)) :
    (BranchingTree.leaf : BranchingTree n).IsProofFor K ↔ K = ∅ := Iff.rfl

private lemma cbt_size_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).size = 1 := rfl

private lemma cbt_size_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).size = 1 + l.size + rt.size := rfl

private lemma cbt_sparseBitSize_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).sparseBitSize =
      1 + CertifiedBranchingTree.activeCertBitSize lam₁ lam₂ := rfl

private lemma cbt_sparseBitSize_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).sparseBitSize =
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.sparseBitSize + rt.sparseBitSize := rfl

private lemma cbt_indexedSparseBitSize_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ)
    (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ :
      CertifiedBranchingTree n r depth).indexedSparseBitSize =
      1 + CertifiedBranchingTree.indexedActiveCertBitSize lam₁ lam₂ := rfl

private lemma cbt_indexedSparseBitSize_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).indexedSparseBitSize =
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.indexedSparseBitSize + rt.indexedSparseBitSize := rfl

private lemma cbt_denseBitSize_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).denseBitSize =
      1 + CertifiedBranchingTree.denseCertBitSize lam₁ lam₂ := rfl

private lemma cbt_denseBitSize_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).denseBitSize =
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.denseBitSize + rt.denseBitSize := rfl

private lemma cbt_toBranchingTree_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).toBranchingTree =
      .leaf := rfl

private lemma cbt_toBranchingTree_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).toBranchingTree =
      .branch a b l.toBranchingTree rt.toBranchingTree := rfl

private lemma cbt_leafDepthSum_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).leafDepthSum =
      depth := rfl

private lemma cbt_leafDepthSum_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).leafDepthSum =
      l.leafDepthSum + rt.leafDepthSum := rfl

private lemma cbt_isProofFor_def {n r : ℕ} (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (T : CertifiedBranchingTree n r 0) :
    T.IsProofFor C d ↔ CertifiedBranchingTree.IsProofForAux C d (Matrix.of ![]) ![] T := Iff.rfl

private def snocRowCert {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (a : Fin n → ℤ) :
    Matrix (Fin (depth + 1)) (Fin n) ℤ :=
  Fin.snoc A a

private lemma snocRowCert_castSucc {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (a : Fin n → ℤ)
    (j : Fin depth) :
    snocRowCert A a j.castSucc = A j := by
  ext k
  change Fin.snoc (α := fun _ ↦ Fin n → ℤ) (fun i ↦ A i) a j.castSucc k = A j k
  rw [Fin.snoc_castSucc]

private lemma snocRowCert_last {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (a : Fin n → ℤ) :
    snocRowCert A a (Fin.last depth) = a := by
  ext k
  change Fin.snoc (α := fun _ ↦ Fin n → ℤ) (fun i ↦ A i) a (Fin.last depth) k = a k
  rw [Fin.snoc_last]

private lemma polyhedronSet_snocRowCert {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ)
    (rhs : Fin depth → ℤ) (a : Fin n → ℤ) (b_new : ℤ) :
    polyhedronSet ((snocRowCert A a).map (Int.cast : ℤ → ℝ))
      (fun i ↦ ((Fin.snoc (α := fun _ ↦ ℤ) rhs b_new i : ℤ) : ℝ)) =
      polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (rhs i : ℝ)) ∩
        halfspace (intToReal a) (b_new : ℝ) := by
  ext x
  simp only [mem_polyhedronSet_iff, Set.mem_inter_iff, mem_halfspace_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := h i.castSucc
      simpa [Matrix.mulVec, dotProduct, snocRowCert_castSucc, Fin.snoc_castSucc] using hi
    · have hl := h (Fin.last depth)
      simpa [Matrix.mulVec, dotProduct, intToReal_apply, snocRowCert_last, Fin.snoc_last] using hl
  · rintro ⟨hA, ha⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Matrix.mulVec, dotProduct, intToReal_apply, snocRowCert_last, Fin.snoc_last] using ha
    · simpa [Matrix.mulVec, dotProduct, snocRowCert_castSucc, Fin.snoc_castSucc] using hA j

private lemma empty_of_farkas_cert {n r depth : ℕ} {C : Matrix (Fin r) (Fin n) ℚ} {d : Fin r → ℚ}
    {A : Matrix (Fin depth) (Fin n) ℤ} {rhs : Fin depth → ℤ}
    {lam₁ : Fin r → ℚ} {lam₂ : Fin depth → ℚ}
    (h1 : ∀ i, 0 ≤ lam₁ i) (h2 : ∀ j, 0 ≤ lam₂ j)
    (hcomb : Cᵀ *ᵥ lam₁ + (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ lam₂ = 0)
    (hneg : d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ < 0) :
    polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
      polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ)) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_polyhedronSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxC hxA
  let l1 : Fin r → ℝ := fun i ↦ (lam₁ i : ℝ)
  let l2 : Fin depth → ℝ := fun j ↦ (lam₂ j : ℝ)
  have hle1 : l1 ⬝ᵥ (C.map (Rat.cast : ℚ → ℝ) *ᵥ x) ≤ l1 ⬝ᵥ (fun i ↦ (d i : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hxC i) ((Rat.cast_nonneg (K := ℝ)).mpr (h1 i))
  have hle2 : l2 ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) ≤ l2 ⬝ᵥ (fun j ↦ (rhs j : ℝ)) :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hxA j) ((Rat.cast_nonneg (K := ℝ)).mpr (h2 j))
  have hsum_lhs : l1 ⬝ᵥ (C.map (Rat.cast : ℚ → ℝ) *ᵥ x) +
      l2 ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← add_dotProduct]
    have hzero : (C.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ l1 +
        (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ l2 = 0 := by
      ext k
      have hk := congrArg (Rat.cast : ℚ → ℝ) (congrFun hcomb k)
      simpa [l1, l2, Matrix.mulVec, dotProduct] using hk
    rw [hzero, zero_dotProduct]
  have hsum_rhs : l1 ⬝ᵥ (fun i ↦ (d i : ℝ)) + l2 ⬝ᵥ (fun j ↦ (rhs j : ℝ)) < 0 := by
    have hcast : l1 ⬝ᵥ (fun i ↦ (d i : ℝ)) + l2 ⬝ᵥ (fun j ↦ (rhs j : ℝ)) =
        ((d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ : ℚ) : ℝ) := by
      simp [l1, l2, dotProduct, mul_comm]
    rw [hcast]
    exact_mod_cast hneg
  linarith

private lemma isProofFor_toBranchingTreeAux {n r : ℕ} {C : Matrix (Fin r) (Fin n) ℚ}
    {d : Fin r → ℚ} {depth : ℕ} {A : Matrix (Fin depth) (Fin n) ℤ} {rhs : Fin depth → ℤ}
    {T : CertifiedBranchingTree n r depth}
    (hT : T.IsProofForAux C d A rhs) :
    T.toBranchingTree.IsProofFor
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
        polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ))) := by
  induction T with
  | leaf lam₁ lam₂ =>
      rcases hT with ⟨h1, h2, hcomb, hneg⟩
      rw [cbt_toBranchingTree_leaf, bt_isProofFor_leaf]
      exact empty_of_farkas_cert h1 h2 hcomb hneg
  | branch a b l rt ihl ihr =>
      rcases hT with ⟨hl, hr⟩
      have hl' := ihl (A := snocRowCert A a) hl
      have hr' := ihr (A := snocRowCert A (-a)) hr
      rw [polyhedronSet_snocRowCert, ← Set.inter_assoc] at hl' hr'
      exact ⟨hl', hr'⟩

/-- Soundness of certified branching proofs: every valid `CertifiedBranchingTree` for $C x \le d$
forgets to a valid `BranchingTree` for `polyhedronSet (C.map Rat.cast) (fun i ↦ (d i : ℝ))`. -/
theorem CertifiedBranchingTree.isProofFor_toBranchingTree {n r : ℕ}
    {C : Matrix (Fin r) (Fin n) ℚ} {d : Fin r → ℚ}
    {T : CertifiedBranchingTree n r 0} (hT : T.IsProofFor C d) :
    T.toBranchingTree.IsProofFor
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))) := by
  have hpoly0 : polyhedronSet ((Matrix.of ![] : Matrix (Fin 0) (Fin n) ℤ).map (Int.cast : ℤ → ℝ))
      (fun i : Fin 0 ↦ ((![] : Fin 0 → ℤ) i : ℝ)) = Set.univ := by
    ext x
    simp [mem_polyhedronSet_iff]
  have hres := isProofFor_toBranchingTreeAux (cbt_isProofFor_def C d T |>.mp hT)
  rwa [hpoly0, Set.inter_univ] at hres

end TreeEquationsAndSoundness

/-! ### Bounded rational polytope $\ell_1$-radius bound -/

section PolytopeRadius

/-- Any bounded rational polyhedron $\{x \in \mathbb{R}^n : C x \le d\}$ in dimension $n \ge 1$
must have at least one defining inequality (`1 ≤ r`). -/
theorem bounded_rational_polyhedron_r_pos {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hK_bdd : Bornology.IsBounded
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)))) :
    1 ≤ r := by
  by_contra hr
  have hr0 : r = 0 := by omega
  subst hr0
  obtain ⟨M, hM⟩ := hK_bdd.subset_closedBall (0 : Fin n → ℝ)
  let x : Fin n → ℝ := fun _ ↦ |M| + 1
  have hx_mem : x ∈ polyhedronSet ((C.map (Rat.cast : ℚ → ℝ))) (fun i : Fin 0 ↦ (d i : ℝ)) := by
    rw [mem_polyhedronSet_iff]
    intro i
    exact Fin.elim0 i
  have hdist : dist x 0 ≤ M := Metric.mem_closedBall.mp (hM hx_mem)
  have hcoord : |x ⟨0, hn⟩| ≤ ‖x‖ := by
    have := norm_le_pi_norm x ⟨0, hn⟩
    simpa only [Real.norm_eq_abs] using this
  rw [dist_zero_right] at hdist
  have habs : |M| + 1 ≤ |x ⟨0, hn⟩| := by
    dsimp only [x]
    exact le_abs_self (|M| + 1)
  have hM_le : M ≤ |M| := le_abs_self M
  linarith

private lemma three_mul_n_le_matBitSize {r n : ℕ} (hr : 1 ≤ r)
    (C : Matrix (Fin r) (Fin n) ℚ) :
    3 * n ≤ matBitSize C := by
  rw [matBitSize_def]
  have hsum : 2 * (r * n) ≤ ∑ i : Fin r, ∑ j : Fin n, ratBitSize (C i j) := by
    calc 2 * (r * n)
        = ∑ _i : Fin r, ∑ _j : Fin n, 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
      _ ≤ ∑ i : Fin r, ∑ j : Fin n, ratBitSize (C i j) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ two_le_ratBitSize _
  nlinarith

/-- Bounded rational polytope $\ell_1$-radius bound: every bounded rational polyhedron
$K = \{x \in \mathbb{R}^n : C x \le d\}$ ($n \ge 1$) with $L = \langle C, d \rangle$ is contained
in $2^{4 L + 16 n} \mathbb{B}_1^n$. -/
theorem polytope_subset_l1Ball_of_bounded {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hK_bdd : Bornology.IsBounded
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)))) :
    polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ⊆
      l1Ball n ((2 ^ (4 * (matBitSize C + vecBitSize d) + 16 * n) : ℕ) : ℝ) := by
  intro x hx
  rw [mem_l1Ball_iff]
  set K : Set (Fin n → ℝ) := polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))
  let y : Fin n → ℚ := fun j ↦ if 0 ≤ x j then 1 else -1
  have hy_bit : vecBitSize y = 4 * n := by
    rw [vecBitSize_def]
    have h1 : ratBitSize (1 : ℚ) = 3 := by decide
    have hm1 : ratBitSize (-1 : ℚ) = 3 := by decide
    have hsum : ∑ j : Fin n, ratBitSize (y j) = 3 * n := by
      calc ∑ j : Fin n, ratBitSize (y j)
          = ∑ _j : Fin n, 3 := Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [y]
              split_ifs <;> assumption
        _ = 3 * n := by simp [mul_comm]
    omega
  have hy_abs : ∀ j : Fin n, |(y j : ℝ)| = 1 := fun j ↦ by
    dsimp only [y]
    split_ifs <;> norm_num
  have hbdd : BddAbove ((fun z : Fin n → ℝ ↦ (fun j ↦ (y j : ℝ)) ⬝ᵥ z) ''
      {z : Fin n → ℝ | (C.map (Rat.cast : ℚ → ℝ)) *ᵥ z ≤ fun i ↦ (d i : ℝ)}) := by
    obtain ⟨M, hM⟩ := hK_bdd.subset_closedBall (0 : Fin n → ℝ)
    refine ⟨(n : ℝ) * max M 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_norm : ‖z‖ ≤ max M 0 := by
      have hdist := Metric.mem_closedBall.mp (hM hz)
      rw [dist_zero_right] at hdist
      exact hdist.trans (le_max_left M 0)
    calc (fun j ↦ (y j : ℝ)) ⬝ᵥ z
        = ∑ j : Fin n, (y j : ℝ) * z j := rfl
      _ ≤ ∑ j : Fin n, |(y j : ℝ) * z j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ _j : Fin n, max M 0 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, hy_abs j, one_mul]
            have hzj : |z j| ≤ ‖z‖ := by
              have := norm_le_pi_norm z j
              simpa only [Real.norm_eq_abs] using this
            exact hzj.trans hz_norm
      _ = (n : ℝ) * max M 0 := by simp
  have hK_ne : {z : Fin n → ℝ | (C.map (Rat.cast : ℚ → ℝ)) *ᵥ z ≤ fun i ↦ (d i : ℝ)}.Nonempty :=
    ⟨x, hx⟩
  obtain ⟨opt, _, hsup_eq, hopt_bit⟩ := lp_max_ratBitSize_le hn C d y hK_ne hbdd
  have hdot_eq : realL1Norm x = (fun j ↦ (y j : ℝ)) ⬝ᵥ x := by
    rw [realL1Norm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [y]
    split_ifs with hxj
    · simp [abs_of_nonneg hxj]
    · simp [abs_of_neg (lt_of_not_ge hxj)]
  have hdot_le : (fun j ↦ (y j : ℝ)) ⬝ᵥ x ≤ (opt : ℝ) := by
    rw [← hsup_eq]
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  have hopt_lt : |(opt : ℝ)| < (2 : ℝ) ^ ratBitSize opt := abs_rat_lt_two_pow_ratBitSize opt
  have hexp_le : ratBitSize opt ≤ 4 * (matBitSize C + vecBitSize d) + 16 * n := by
    rw [hy_bit] at hopt_bit
    omega
  have hpow_le : (2 : ℝ) ^ ratBitSize opt ≤
      ((2 ^ (4 * (matBitSize C + vecBitSize d) + 16 * n) : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hexp_le
  have hopt_le_abs : (opt : ℝ) ≤ |(opt : ℝ)| := le_abs_self (opt : ℝ)
  linarith

end PolytopeRadius

/-! ### Sparse rational Farkas leaf certification and recursive tree certification -/

section SparseLeafCertification

/-- Sparse rational Farkas certificate at an infeasible leaf: if
`polyhedronSet (C.map Rat.cast) d ∩ polyhedronSet (A.map Int.cast) rhs = ∅` and every row of `A`
has vector bit-size at most `B_row`, then there exist nonnegative rational multipliers
`lam₁ : Fin r → ℚ` and `lam₂ : Fin depth → ℚ` certifying infeasibility with active bit-size at
most `6 * (n + 1) * (matBitSize C + (n + 1) * B_row)`. -/
private lemma exists_sparse_leaf_farkas_core {n r depth : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (A : Matrix (Fin depth) (Fin n) ℤ) (rhs : Fin depth → ℤ) (B_row : ℕ)
    (hEmpty : polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
      polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ)) = ∅)
    (hRow : ∀ j : Fin depth, vecBitSize (fun k ↦ (A j k : ℚ)) ≤ B_row) :
    ∃ (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ),
      (∀ i, 0 ≤ lam₁ i) ∧
      (∀ j, 0 ≤ lam₂ j) ∧
      Cᵀ *ᵥ lam₁ + (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ lam₂ = 0 ∧
      d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ < 0 ∧
      CertifiedBranchingTree.activeCertBitSize lam₁ lam₂ ≤
        6 * (n + 1) * (matBitSize C + (n + 1) * B_row) ∧
      CertifiedBranchingTree.indexedActiveCertBitSize lam₁ lam₂ ≤
        CertifiedBranchingTree.activeCertBitSize lam₁ lam₂ +
          (n + 1) * (r.size + depth.size) := by
  classical
  let M : Matrix (Fin (r + depth)) (Fin n) ℚ :=
    Matrix.of fun i k ↦ Fin.addCases (fun i₁ ↦ C i₁ k) (fun i₂ ↦ (A i₂ k : ℚ)) i
  let bAll : Fin (r + depth) → ℚ :=
    Fin.addCases d (fun i₂ ↦ (rhs i₂ : ℚ))
  have hno_rat : ¬ ∃ x : Fin n → ℚ, M *ᵥ x ≤ bAll := by
    rintro ⟨x, hx⟩
    let xR : Fin n → ℝ := fun k ↦ (x k : ℝ)
    have hxC : xR ∈ polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) := by
      rw [mem_polyhedronSet_iff]
      intro i
      have hi := hx (Fin.castAdd depth i)
      simp only [M, bAll, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left] at hi
      simpa [xR, Matrix.mulVec, dotProduct] using (Rat.cast_le (K := ℝ)).mpr hi
    have hxA : xR ∈ polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ)) := by
      rw [mem_polyhedronSet_iff]
      intro j
      have hj := hx (Fin.natAdd r j)
      simp only [M, bAll, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right] at hj
      simpa [xR, Matrix.mulVec, dotProduct] using (Rat.cast_le (K := ℝ)).mpr hj
    have hmem : xR ∈ polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
        polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ)) := ⟨hxC, hxA⟩
    rw [hEmpty] at hmem
    exact hmem
  have hfeas_dual : ∃ lam : Fin (r + depth) → ℚ,
      (∀ i, 0 ≤ lam i) ∧ Mᵀ *ᵥ lam = 0 ∧ bAll ⬝ᵥ lam < 0 := by
    have hdual := (Matrix.exists_mulVec_le_iff_not_exists_dual M bAll).not.mp hno_rat
    push Not at hdual
    obtain ⟨w, hw1, hw2, hw3⟩ := hdual
    exact ⟨w, hw1, hw2, by rwa [dotProduct_comm]⟩
  obtain ⟨lamStar, ⟨hnonneg, htr, hdot_lt⟩, hcard, hactive, _⟩ :=
    exists_small_farkas_ray hn M bAll hfeas_dual
  let lam₁ : Fin r → ℚ := fun i ↦ lamStar (Fin.castAdd depth i)
  let lam₂ : Fin depth → ℚ := fun j ↦ lamStar (Fin.natAdd r j)
  have hcomb : Cᵀ *ᵥ lam₁ + (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ lam₂ = 0 := by
    ext k
    have hk := congrFun htr k
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply,
      Pi.add_apply] at hk ⊢
    rw [Fin.sum_univ_add] at hk
    simpa [M, lam₁, lam₂, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] using hk
  have hneg : d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ < 0 := by
    simp only [dotProduct] at hdot_lt ⊢
    rw [Fin.sum_univ_add] at hdot_lt
    simpa [bAll, lam₁, lam₂, Fin.addCases_left, Fin.addCases_right] using hdot_lt
  have hactive_eq : CertifiedBranchingTree.activeCertBitSize lam₁ lam₂ =
      ∑ i : Fin (r + depth), if lamStar i = 0 then 0 else ratBitSize (lamStar i) := by
    rw [Fin.sum_univ_add]
    rfl
  set supp := Finset.univ.filter (fun i : Fin (r + depth) ↦ lamStar i ≠ 0)
  have hsupp_sum_le :
      (∑ i ∈ supp, (n + ∑ k : Fin n, ratBitSize (M i k))) ≤
        matBitSize C + (n + 1) * B_row := by
    have hsplit : (∑ i ∈ supp, (n + ∑ k : Fin n, ratBitSize (M i k))) =
        (∑ i : Fin r, if lam₁ i ≠ 0 then n + ∑ k : Fin n, ratBitSize (C i k) else 0) +
        (∑ j : Fin depth, if lam₂ j ≠ 0 then
          n + ∑ k : Fin n, ratBitSize ((A j k : ℤ) : ℚ) else 0) := by
      rw [Finset.sum_filter, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [M, lam₁, Fin.addCases_left]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [M, lam₂, Fin.addCases_right]
    rw [hsplit]
    have hleft : (∑ i : Fin r, if lam₁ i ≠ 0 then n + ∑ k : Fin n, ratBitSize (C i k) else 0) ≤
        matBitSize C := by
      calc (∑ i : Fin r, if lam₁ i ≠ 0 then n + ∑ k : Fin n, ratBitSize (C i k) else 0)
          ≤ ∑ i : Fin r, (n + ∑ k : Fin n, ratBitSize (C i k)) :=
              Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ = matBitSize C := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, matBitSize_def]
    have hright : (∑ j : Fin depth, if lam₂ j ≠ 0 then
        n + ∑ k : Fin n, ratBitSize ((A j k : ℤ) : ℚ) else 0) ≤ (n + 1) * B_row := by
      let supp₂ := Finset.univ.filter (fun j : Fin depth ↦ lam₂ j ≠ 0)
      have hcard₂ : supp₂.card ≤ n + 1 := by
        have hsub : supp₂.map ⟨Fin.natAdd r, Fin.natAdd_injective depth r⟩ ⊆ supp := by
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        calc supp₂.card
            = (supp₂.map ⟨Fin.natAdd r, Fin.natAdd_injective depth r⟩).card :=
                (Finset.card_map _).symm
          _ ≤ supp.card := Finset.card_le_card hsub
          _ ≤ n + 1 := hcard
      calc (∑ j : Fin depth, if lam₂ j ≠ 0 then
            n + ∑ k : Fin n, ratBitSize ((A j k : ℤ) : ℚ) else 0)
          = ∑ j ∈ supp₂, (n + ∑ k : Fin n, ratBitSize ((A j k : ℤ) : ℚ)) :=
              (Finset.sum_filter _ _).symm
        _ ≤ ∑ _j ∈ supp₂, B_row := Finset.sum_le_sum fun j _ ↦ by
              simpa [vecBitSize_def] using hRow j
        _ = supp₂.card * B_row := by simp
        _ ≤ (n + 1) * B_row := Nat.mul_le_mul_right B_row hcard₂
    exact Nat.add_le_add hleft hright
  have hidx_sum :
      CertifiedBranchingTree.indexedActiveCertBitSize lam₁ lam₂ ≤
        CertifiedBranchingTree.activeCertBitSize lam₁ lam₂ +
          (n + 1) * (r.size + depth.size) := by
    have h1 : ∀ i : Fin r,
        (if lam₁ i = 0 then 0 else (i.1 + 1).size + ratBitSize (lam₁ i)) ≤
          (if lam₁ i = 0 then 0 else ratBitSize (lam₁ i)) +
            (if lam₁ i = 0 then 0 else r.size + depth.size) := by
      intro i
      split_ifs
      · omega
      · have hs : (i.1 + 1).size ≤ r.size := Nat.size_le_size (Nat.succ_le_of_lt i.2)
        omega
    have h2 : ∀ j : Fin depth,
        (if lam₂ j = 0 then 0 else (j.1 + 1).size + ratBitSize (lam₂ j)) ≤
          (if lam₂ j = 0 then 0 else ratBitSize (lam₂ j)) +
            (if lam₂ j = 0 then 0 else r.size + depth.size) := by
      intro j
      split_ifs
      · omega
      · have hs : (j.1 + 1).size ≤ depth.size := Nat.size_le_size (Nat.succ_le_of_lt j.2)
        omega
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
    have hsum2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h2 j
    rw [Finset.sum_add_distrib] at hsum1 hsum2
    have hsupp_idx :
        (∑ i : Fin r, if lam₁ i = 0 then 0 else r.size + depth.size) +
          (∑ j : Fin depth, if lam₂ j = 0 then 0 else r.size + depth.size) ≤
          (n + 1) * (r.size + depth.size) := by
      have heq : (∑ i : Fin r, if lam₁ i = 0 then 0 else r.size + depth.size) +
            (∑ j : Fin depth, if lam₂ j = 0 then 0 else r.size + depth.size) =
          ∑ k : Fin (r + depth), if lamStar k = 0 then 0 else r.size + depth.size := by
        rw [Fin.sum_univ_add]
      rw [heq]
      calc (∑ k : Fin (r + depth), if lamStar k = 0 then 0 else r.size + depth.size)
          = ∑ _k ∈ supp, (r.size + depth.size) := by
              rw [Finset.sum_filter]
              simp [ite_not]
        _ = supp.card * (r.size + depth.size) := by simp
        _ ≤ (n + 1) * (r.size + depth.size) := Nat.mul_le_mul_right _ hcard
    change ((∑ i : Fin r, if lam₁ i = 0 then 0 else (i.1 + 1).size + ratBitSize (lam₁ i)) +
        (∑ j : Fin depth, if lam₂ j = 0 then 0 else (j.1 + 1).size + ratBitSize (lam₂ j))) ≤
      ((∑ i : Fin r, if lam₁ i = 0 then 0 else ratBitSize (lam₁ i)) +
        (∑ j : Fin depth, if lam₂ j = 0 then 0 else ratBitSize (lam₂ j))) +
        (n + 1) * (r.size + depth.size)
    omega
  refine ⟨lam₁, lam₂, fun i ↦ hnonneg (Fin.castAdd depth i), fun j ↦ hnonneg (Fin.natAdd r j),
    hcomb, hneg, ?_, hidx_sum⟩
  rw [hactive_eq]
  exact hactive.trans (Nat.mul_le_mul_left (6 * (n + 1)) hsupp_sum_le)

/-- Sparse rational Farkas leaf certification (Section 3.4, L2333–2346): given `1 ≤ n`,
a rational matrix `C : Matrix (Fin r) (Fin n) ℚ`, `d : Fin r → ℚ`, integer path matrix
`A : Matrix (Fin depth) (Fin n) ℤ`, `rhs : Fin depth → ℤ` whose rows each have bit-size at most
`B_row`, and infeasibility of $C x \le d \land A x \le \mathrm{rhs}$, there exist multipliers
`lam₁ : Fin r → ℚ` and `lam₂ : Fin depth → ℚ` certifying infeasibility with active bit-size at
most `6 * (n + 1) * (matBitSize C + (n + 1) * B_row)`. -/
theorem exists_sparse_leaf_farkas {n r depth : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (A : Matrix (Fin depth) (Fin n) ℤ) (rhs : Fin depth → ℤ) (B_row : ℕ)
    (hEmpty : polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
      polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ)) = ∅)
    (hRow : ∀ j : Fin depth, vecBitSize (fun k ↦ (A j k : ℚ)) ≤ B_row) :
    ∃ (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ),
      (∀ i, 0 ≤ lam₁ i) ∧
      (∀ j, 0 ≤ lam₂ j) ∧
      Cᵀ *ᵥ lam₁ + (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ lam₂ = 0 ∧
      d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ < 0 ∧
      CertifiedBranchingTree.activeCertBitSize lam₁ lam₂ ≤
        6 * (n + 1) * (matBitSize C + (n + 1) * B_row) := by
  obtain ⟨lam₁, lam₂, h1, h2, h3, h4, h5, _⟩ :=
    exists_sparse_leaf_farkas_core hn C d A rhs B_row hEmpty hRow
  exact ⟨lam₁, lam₂, h1, h2, h3, h4, h5⟩

private lemma exists_certified_tree_indexed_aux {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ) (B_row : ℕ)
    {depth : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (rhs : Fin depth → ℤ)
    (hRowA : ∀ j : Fin depth, vecBitSize (fun k ↦ (A j k : ℚ)) ≤ B_row)
    (U : BranchingTree n)
    (hU : U.IsProofFor
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
        polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ))))
    (hEdges : ∀ e ∈ U.edgeLabels, intIneqBitSize e.1 e.2 ≤ B_row) :
    ∃ T_cert : CertifiedBranchingTree n r depth,
      T_cert.IsProofForAux C d A rhs ∧
      T_cert.toBranchingTree = U ∧
      T_cert.size = U.size ∧
      T_cert.sparseBitSize ≤
        U.bitSize + U.size * (6 * (n + 1) * (matBitSize C + (n + 1) * B_row)) ∧
      T_cert.indexedSparseBitSize ≤
        T_cert.sparseBitSize + U.size * ((n + 1) * (r.size + (depth + btDepth U).size)) := by
  induction U generalizing depth A rhs with
  | leaf =>
      rw [bt_isProofFor_leaf] at hU
      obtain ⟨lam₁, lam₂, h1, h2, hcomb, hneg, hbit, hidx⟩ :=
        exists_sparse_leaf_farkas_core hn C d A rhs B_row hU hRowA
      refine ⟨.leaf lam₁ lam₂, ⟨h1, h2, hcomb, hneg⟩, rfl, rfl, ?_, ?_⟩
      · rw [cbt_sparseBitSize_leaf, bt_bitSize_leaf, bt_size_leaf, one_mul]
        omega
      · rw [cbt_indexedSparseBitSize_leaf, cbt_sparseBitSize_leaf, bt_size_leaf, one_mul]
        rw [btDepth_leaf, add_zero]
        omega
  | branch a b l rt ihl ihr =>
      rcases hU with ⟨hl, hr⟩
      have hl' : l.IsProofFor
          (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
            polyhedronSet ((snocRowCert A a).map (Int.cast : ℤ → ℝ))
              (fun j ↦ ((Fin.snoc (α := fun _ ↦ ℤ) rhs b j : ℤ) : ℝ))) := by
        rwa [polyhedronSet_snocRowCert, ← Set.inter_assoc]
      have hr' : rt.IsProofFor
          (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
            polyhedronSet ((snocRowCert A (-a)).map (Int.cast : ℤ → ℝ))
              (fun j ↦ ((Fin.snoc (α := fun _ ↦ ℤ) rhs (-b - 1) j : ℤ) : ℝ))) := by
        rwa [polyhedronSet_snocRowCert, ← Set.inter_assoc]
      have ha_row : vecBitSize (fun k ↦ (a k : ℚ)) ≤ B_row := by
        have hab := hEdges (a, b) (by rw [bt_edgeLabels_branch]; simp)
        dsimp only at hab
        rw [intIneqBitSize_def] at hab
        omega
      have hnega_row : vecBitSize (fun k ↦ ((-a) k : ℚ)) ≤ B_row := by
        have hab := hEdges (-a, -b - 1) (by rw [bt_edgeLabels_branch]; simp)
        dsimp only at hab
        rw [intIneqBitSize_def] at hab
        omega
      have hRowA_l : ∀ j : Fin (depth + 1),
          vecBitSize (fun k ↦ (snocRowCert A a j k : ℚ)) ≤ B_row :=
        fun j ↦ Fin.lastCases (by simpa [snocRowCert_last] using ha_row)
          (fun i ↦ by simpa [snocRowCert_castSucc] using hRowA i) j
      have hRowA_r : ∀ j : Fin (depth + 1),
          vecBitSize (fun k ↦ (snocRowCert A (-a) j k : ℚ)) ≤ B_row :=
        fun j ↦ Fin.lastCases (by simpa [snocRowCert_last] using hnega_row)
          (fun i ↦ by simpa [snocRowCert_castSucc] using hRowA i) j
      have hl_edges : ∀ e ∈ l.edgeLabels, intIneqBitSize e.1 e.2 ≤ B_row :=
        fun e he ↦ hEdges e (by rw [bt_edgeLabels_branch]; simp [he])
      have hr_edges : ∀ e ∈ rt.edgeLabels, intIneqBitSize e.1 e.2 ≤ B_row :=
        fun e he ↦ hEdges e (by rw [bt_edgeLabels_branch]; simp [he])
      obtain ⟨Tl, hTl_proof, hTl_to, hTl_sz, hTl_bit, hTl_idx⟩ :=
        ihl (snocRowCert A a) (Fin.snoc (α := fun _ ↦ ℤ) rhs b) hRowA_l hl' hl_edges
      obtain ⟨Tr, hTr_proof, hTr_to, hTr_sz, hTr_bit, hTr_idx⟩ :=
        ihr (snocRowCert A (-a)) (Fin.snoc (α := fun _ ↦ ℤ) rhs (-b - 1)) hRowA_r hr' hr_edges
      refine ⟨.branch a b Tl Tr, ⟨hTl_proof, hTr_proof⟩, ?_, ?_, ?_, ?_⟩
      · rw [cbt_toBranchingTree_branch, hTl_to, hTr_to]
      · rw [cbt_size_branch, bt_size_branch, hTl_sz, hTr_sz]
      · rw [cbt_sparseBitSize_branch, bt_bitSize_branch, bt_size_branch]
        set C_leaf : ℕ := 6 * (n + 1) * (matBitSize C + (n + 1) * B_row)
        have hdist : (1 + l.size + rt.size) * C_leaf =
            C_leaf + l.size * C_leaf + rt.size * C_leaf := by ring
        omega
      · rw [cbt_indexedSparseBitSize_branch, cbt_sparseBitSize_branch, bt_size_branch]
        set D : ℕ := btDepth (.branch a b l rt)
        set C_idx : ℕ := (n + 1) * (r.size + (depth + D).size)
        have hDl : depth + 1 + btDepth l ≤ depth + D := by
          simp only [D, btDepth_branch]
          omega
        have hDr : depth + 1 + btDepth rt ≤ depth + D := by
          simp only [D, btDepth_branch]
          omega
        have hl_ds : (depth + 1 + btDepth l).size ≤ (depth + D).size := Nat.size_le_size hDl
        have hr_ds : (depth + 1 + btDepth rt).size ≤ (depth + D).size := Nat.size_le_size hDr
        have hl_idx' : Tl.indexedSparseBitSize ≤ Tl.sparseBitSize + l.size * C_idx := by
          have h1 : (n + 1) * (r.size + (depth + 1 + btDepth l).size) ≤ C_idx :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hl_ds _)
          exact hTl_idx.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _)
        have hr_idx' : Tr.indexedSparseBitSize ≤ Tr.sparseBitSize + rt.size * C_idx := by
          have h1 : (n + 1) * (r.size + (depth + 1 + btDepth rt).size) ≤ C_idx :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hr_ds _)
          exact hTr_idx.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _)
        have hdist : (1 + l.size + rt.size) * C_idx =
            C_idx + l.size * C_idx + rt.size * C_idx := by ring
        omega

private lemma exists_certified_tree_aux {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ) (B_row : ℕ)
    {depth : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (rhs : Fin depth → ℤ)
    (hRowA : ∀ j : Fin depth, vecBitSize (fun k ↦ (A j k : ℚ)) ≤ B_row)
    (U : BranchingTree n)
    (hU : U.IsProofFor
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
        polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ))))
    (hEdges : ∀ e ∈ U.edgeLabels, intIneqBitSize e.1 e.2 ≤ B_row) :
    ∃ T_cert : CertifiedBranchingTree n r depth,
      T_cert.IsProofForAux C d A rhs ∧
      T_cert.toBranchingTree = U ∧
      T_cert.size = U.size ∧
      T_cert.sparseBitSize ≤
        U.bitSize + U.size * (6 * (n + 1) * (matBitSize C + (n + 1) * B_row)) := by
  obtain ⟨T_cert, h1, h2, h3, h4, _⟩ :=
    exists_certified_tree_indexed_aux hn C d B_row A rhs hRowA U hU hEdges
  exact ⟨T_cert, h1, h2, h3, h4⟩

end SparseLeafCertification

/-! ### Corollary 1.2: Certified branching proof recompilation -/

section CertifiedRecompilation

private lemma logb_two_mul_n_mul_R_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ) :
    Real.logb 2 (2 * (n : ℝ) *
      ((2 ^ (4 * (matBitSize C + vecBitSize d) + 16 * n) : ℕ) : ℝ)) ≤
      10 * ((matBitSize C + vecBitSize d : ℕ) : ℝ) := by
  set L : ℕ := matBitSize C + vecBitSize d
  have h3n_le_L : 3 * n ≤ L := (three_mul_n_le_matBitSize hr C).trans (Nat.le_add_right _ _)
  have h2n_le_pow : 2 * n ≤ 2 ^ (2 * n) := by
    have := Nat.lt_two_pow_self (n := 2 * n)
    omega
  have hprod_le : 2 * n * 2 ^ (4 * L + 16 * n) ≤ 2 ^ (10 * L) := by
    calc 2 * n * 2 ^ (4 * L + 16 * n)
        ≤ 2 ^ (2 * n) * 2 ^ (4 * L + 16 * n) := Nat.mul_le_mul_right _ h2n_le_pow
      _ = 2 ^ (4 * L + 18 * n) := by rw [← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (10 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hprod_real : 2 * (n : ℝ) * ((2 ^ (4 * L + 16 * n) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (10 * L) := by
    have hcast : ((2 * n * 2 ^ (4 * L + 16 * n) : ℕ) : ℝ) ≤ ((2 ^ (10 * L) : ℕ) : ℝ) := by
      exact_mod_cast hprod_le
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  have hpos : (0 : ℝ) < 2 * (n : ℝ) * ((2 ^ (4 * L + 16 * n) : ℕ) : ℝ) := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  calc Real.logb 2 (2 * (n : ℝ) * ((2 ^ (4 * L + 16 * n) : ℕ) : ℝ))
      ≤ Real.logb 2 ((2 : ℝ) ^ (10 * L)) := Real.logb_le_logb_of_le (by norm_num) hpos hprod_real
    _ = ((10 * L : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    _ = 10 * (L : ℝ) := by push_cast; ring

private lemma certifiedBranchingProof_recompile_core {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hK_bdd : Bornology.IsBounded
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))))
    {T : BranchingTree n}
    (hT : T.IsProofFor (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)))) :
    let L : ℕ := matBitSize C + vecBitSize d
    ∃ T' : CertifiedBranchingTree n r 0,
      T'.IsProofFor C d ∧
      T'.size ≤ 9 * n * T.size ∧
      T'.sparseBitSize ≤ 220428 * n ^ 6 * L * T.size ∧
      T'.indexedSparseBitSize ≤
        T'.sparseBitSize + (9 * n * T.size) * ((n + 1) * (r.size + (9 * n * T.size).size)) := by
  dsimp only
  set K : Set (Fin n → ℝ) := polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))
  set L : ℕ := matBitSize C + vecBitSize d
  have hr : 1 ≤ r := bounded_rational_polyhedron_r_pos hn C d hK_bdd
  have hK_cpt : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedronSet _ _) hK_bdd
  have hK_conv : Convex ℝ K := convex_polyhedronSet _ _
  set R : ℕ := 2 ^ (4 * L + 16 * n)
  have hR : 1 ≤ R := Nat.one_le_pow _ 2 (by norm_num)
  have hK_ball : K ⊆ l1Ball n (R : ℝ) := polytope_subset_l1Ball_of_bounded hn C d hK_bdd
  set U : BranchingTree n := recompileTree R K T
  have hU_sz : U.size ≤ 9 * n * T.size :=
    (size_recompileTree_le hn hR hK_cpt hK_conv hK_ball hT).trans
      (Nat.mul_le_mul_right T.size (by omega))
  have hlog : Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) ≤ 10 * (L : ℝ) :=
    logb_two_mul_n_mul_R_le hn hr C d
  have hU_edges : ∀ e ∈ U.edgeLabels, intIneqBitSize e.1 e.2 ≤ 950 * n ^ 3 * L := by
    intro e he
    have hreal := intIneqBitSize_edgeLabels_recompileTree_le hn hR K T e he
    have hle : (intIneqBitSize e.1 e.2 : ℝ) ≤ ((950 * n ^ 3 * L : ℕ) : ℝ) := by
      have h1 : 95 * (n : ℝ) ^ 3 * Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) ≤
          95 * (n : ℝ) ^ 3 * (10 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : 95 * (n : ℝ) ^ 3 * (10 * (L : ℝ)) = ((950 * n ^ 3 * L : ℕ) : ℝ) := by
        push_cast; ring
      linarith
    exact_mod_cast hle
  have hU_bit : U.bitSize ≤ 15120 * n ^ 3 * L * T.size := by
    have hreal := bitSize_recompileTree_le hn hR hK_cpt hK_conv hK_ball hT
    have hle : (U.bitSize : ℝ) ≤ ((15120 * n ^ 3 * L * T.size : ℕ) : ℝ) := by
      have h1 : 1512 * (n : ℝ) ^ 3 * Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) * (T.size : ℝ) ≤
          1512 * (n : ℝ) ^ 3 * (10 * (L : ℝ)) * (T.size : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1512 * (n : ℝ) ^ 3)
        exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
      have h2 : 1512 * (n : ℝ) ^ 3 * (10 * (L : ℝ)) * (T.size : ℝ) =
          ((15120 * n ^ 3 * L * T.size : ℕ) : ℝ) := by
        push_cast; ring
      linarith
    exact_mod_cast hle
  have hpoly0 : polyhedronSet ((Matrix.of ![] : Matrix (Fin 0) (Fin n) ℤ).map (Int.cast : ℤ → ℝ))
      (fun i : Fin 0 ↦ ((![] : Fin 0 → ℤ) i : ℝ)) = Set.univ := by
    ext x; simp [mem_polyhedronSet_iff]
  have hU_proof : U.IsProofFor K := isProofFor_recompileTree hn hR hK_cpt hK_conv hK_ball hT
  obtain ⟨T_cert, hT_proof, _, hT_sz, hT_sparse, hT_idx⟩ :=
    exists_certified_tree_indexed_aux hn C d (950 * n ^ 3 * L) (Matrix.of ![]) ![]
      (fun i ↦ Fin.elim0 i) U (by rw [hpoly0, Set.inter_univ]; exact hU_proof) hU_edges
  have hn1 : n + 1 ≤ 2 * n := by omega
  have h1_le_n4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have hleaf_bd : 6 * (n + 1) * (matBitSize C + (n + 1) * (950 * n ^ 3 * L)) ≤
      22812 * n ^ 5 * L := by
    have hC_le : matBitSize C ≤ L := Nat.le_add_right _ _
    have hinner : matBitSize C + (n + 1) * (950 * n ^ 3 * L) ≤ 1901 * n ^ 4 * L := by
      have h2 : (n + 1) * (950 * n ^ 3 * L) ≤ 2 * n * (950 * n ^ 3 * L) :=
        Nat.mul_le_mul_right _ hn1
      have h1 : matBitSize C ≤ n ^ 4 * L := hC_le.trans (Nat.le_mul_of_pos_left L h1_le_n4)
      calc matBitSize C + (n + 1) * (950 * n ^ 3 * L)
          ≤ n ^ 4 * L + 2 * n * (950 * n ^ 3 * L) := Nat.add_le_add h1 h2
        _ = 1901 * n ^ 4 * L := by ring
    calc 6 * (n + 1) * (matBitSize C + (n + 1) * (950 * n ^ 3 * L))
        ≤ 6 * (2 * n) * (1901 * n ^ 4 * L) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hn1) hinner
      _ = 22812 * n ^ 5 * L := by ring
  have hsparse_final : T_cert.sparseBitSize ≤ 220428 * n ^ 6 * L * T.size := by
    have hU_bit_le : U.bitSize ≤ 15120 * n ^ 6 * L * T.size := by
      have hn3_le_n6 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
      calc U.bitSize ≤ 15120 * n ^ 3 * L * T.size := hU_bit
        _ ≤ 15120 * n ^ 6 * L * T.size := by gcongr
    calc T_cert.sparseBitSize
        ≤ U.bitSize + U.size * (6 * (n + 1) * (matBitSize C + (n + 1) * (950 * n ^ 3 * L))) :=
            hT_sparse
      _ ≤ 15120 * n ^ 6 * L * T.size + (9 * n * T.size) * (22812 * n ^ 5 * L) :=
            Nat.add_le_add hU_bit_le (Nat.mul_le_mul hU_sz hleaf_bd)
      _ = 220428 * n ^ 6 * L * T.size := by ring
  have hidx_final : T_cert.indexedSparseBitSize ≤
      T_cert.sparseBitSize + (9 * n * T.size) * ((n + 1) * (r.size + (9 * n * T.size).size)) := by
    have hd : (0 + btDepth U).size ≤ (9 * n * T.size).size :=
      Nat.size_le_size (by simpa using (btDepth_le_size U).trans hU_sz)
    exact hT_idx.trans (Nat.add_le_add_left
      (Nat.mul_le_mul hU_sz (Nat.mul_le_mul_left _ (Nat.add_le_add_left hd _))) _)
  exact ⟨T_cert, hT_proof, hT_sz.symm ▸ hU_sz, hsparse_final, hidx_final⟩

/-- Corollary 1.2: let $K = \{x \in \mathbb{R}^n : C x \le d\}$ be a
rational polytope (bounded rational polyhedron) with $n \ge 1$, $C \in \mathbb{Q}^{r \times n}$,
$d \in \mathbb{Q}^r$, and bit-size $L = \langle C, d \rangle$. Every branching proof `T` for $K$
can be recompiled into a valid certified branching proof `T'` for $C x \le d$ such that:
- `T'.size ≤ 9 * n * T.size`,
- `T'.sparseBitSize ≤ 230000 * n ^ 6 * L * T.size`,
- `T'.denseBitSize ≤ T'.sparseBitSize + 3 * r * T'.size + 3 * T'.leafDepthSum`. -/
theorem certifiedBranchingProof_polytope_bound {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hK_bdd : Bornology.IsBounded
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))))
    {T : BranchingTree n}
    (hT : T.IsProofFor (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)))) :
    let L : ℕ := matBitSize C + vecBitSize d
    ∃ T' : CertifiedBranchingTree n r 0,
      T'.IsProofFor C d ∧
      T'.size ≤ 9 * n * T.size ∧
      T'.sparseBitSize ≤ 230000 * n ^ 6 * L * T.size ∧
      T'.denseBitSize ≤ T'.sparseBitSize + 3 * r * T'.size + 3 * T'.leafDepthSum := by
  obtain ⟨T_cert, h1, h2, h3, _⟩ :=
    certifiedBranchingProof_recompile_core hn C d hK_bdd hT
  refine ⟨T_cert, h1, h2, h3.trans (by gcongr; norm_num),
    CertifiedBranchingTree.denseBitSize_le_sparseBitSize_add T_cert⟩

/-- Index-inclusive Corollary 1.2: every branching proof `T` for a
bounded rational polyhedron $K = \{x \in \mathbb{R}^n : C x \le d\}$ ($n \ge 1$, bit-size
$L = \langle C, d \rangle$) can be recompiled into a valid certified branching proof `T'` for
$C x \le d$ satisfying `T'.size ≤ 9 * n * T.size`, `T'.sparseBitSize ≤ 230000 * n ^ 6 * L * T.size`,
`T'.indexedSparseBitSize ≤ 230000 * n ^ 6 * L * T.size` (counting nonzero coefficient bit-sizes
together with their coordinate index bits), and
`T'.denseBitSize ≤ T'.sparseBitSize + 3 * r * T'.size + 3 * T'.leafDepthSum`. -/
theorem certifiedBranchingProof_polytope_indexed_bound {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hK_bdd : Bornology.IsBounded
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))))
    {T : BranchingTree n}
    (hT : T.IsProofFor (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)))) :
    let L : ℕ := matBitSize C + vecBitSize d
    ∃ T' : CertifiedBranchingTree n r 0,
      T'.IsProofFor C d ∧
      T'.size ≤ 9 * n * T.size ∧
      T'.sparseBitSize ≤ 230000 * n ^ 6 * L * T.size ∧
      T'.indexedSparseBitSize ≤ 230000 * n ^ 6 * L * T.size ∧
      T'.denseBitSize ≤ T'.sparseBitSize + 3 * r * T'.size + 3 * T'.leafDepthSum := by
  dsimp only
  set K : Set (Fin n → ℝ) := polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))
  set L : ℕ := matBitSize C + vecBitSize d
  have hr : 1 ≤ r := bounded_rational_polyhedron_r_pos hn C d hK_bdd
  have h3n_le_L : 3 * n ≤ L := (three_mul_n_le_matBitSize hr C).trans (Nat.le_add_right _ _)
  have hr_le_L : r ≤ L := by
    have h1 : r ≤ matBitSize C := by
      rw [matBitSize_def]
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * n := Nat.mul_le_mul_left r hn
        _ ≤ r * n + ∑ i : Fin r, ∑ j : Fin n, ratBitSize (C i j) := Nat.le_add_right _ _
    exact h1.trans (Nat.le_add_right _ _)
  have hr_sz : r.size ≤ L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hr_le_L
  have hn1 : n + 1 ≤ 2 * n := by omega
  by_cases hsmall : T.size < 2 ^ (n * (4 * L + 16 * n + 4))
  · obtain ⟨T_cert, hT_proof, hT_sz, hsparse_final, hT_idx⟩ :=
      certifiedBranchingProof_recompile_core hn C d hK_bdd hT
    have hU_depth_sz : (9 * n * T.size).size ≤ 28 * n * L := by
      have hU_lt : 9 * n * T.size < 2 ^ (4 * n + n * (4 * L + 16 * n + 4)) := by
        calc 9 * n * T.size
            < 2 ^ (4 * n) * 2 ^ (n * (4 * L + 16 * n + 4)) :=
              Nat.mul_lt_mul_of_lt_of_le' (nine_mul_lt_two_pow_four_mul n hn)
                (le_of_lt hsmall) T.one_le_size
          _ = 2 ^ (4 * n + n * (4 * L + 16 * n + 4)) := (pow_add 2 _ _).symm
      have hbound : 4 * n + n * (4 * L + 16 * n + 4) ≤ 28 * n * L := by
        have h16 : 16 * n * n ≤ 16 * n * L := by nlinarith
        have h4 : 4 * n * 1 ≤ 4 * n * L := by nlinarith
        nlinarith
      exact (Nat.size_le.mpr hU_lt).trans hbound
    have hidx_final : T_cert.indexedSparseBitSize ≤ 230000 * n ^ 6 * L * T.size := by
      have hsum : r.size + (9 * n * T.size).size ≤ 29 * n * L := by nlinarith
      have hinner : (n + 1) * (r.size + (9 * n * T.size).size) ≤ 58 * n ^ 2 * L :=
        calc (n + 1) * (r.size + (9 * n * T.size).size)
            ≤ (2 * n) * (29 * n * L) := Nat.mul_le_mul hn1 hsum
          _ = 58 * n ^ 2 * L := by ring
      have hn3_le_n6 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
      have hadd : (9 * n * T.size) * ((n + 1) * (r.size + (9 * n * T.size).size)) ≤
          9572 * n ^ 6 * L * T.size := by
        calc (9 * n * T.size) * ((n + 1) * (r.size + (9 * n * T.size).size))
            ≤ (9 * n * T.size) * (58 * n ^ 2 * L) := Nat.mul_le_mul_left _ hinner
          _ = 522 * n ^ 3 * L * T.size := by ring
          _ ≤ 522 * n ^ 6 * L * T.size := by gcongr
          _ ≤ 9572 * n ^ 6 * L * T.size := by gcongr; norm_num
      calc T_cert.indexedSparseBitSize
          ≤ T_cert.sparseBitSize +
              (9 * n * T.size) * ((n + 1) * (r.size + (9 * n * T.size).size)) := hT_idx
        _ ≤ 220428 * n ^ 6 * L * T.size + 9572 * n ^ 6 * L * T.size :=
            Nat.add_le_add hsparse_final hadd
        _ = 230000 * n ^ 6 * L * T.size := by ring
    exact ⟨T_cert, hT_proof, hT_sz, hsparse_final.trans (by gcongr; norm_num), hidx_final,
      CertifiedBranchingTree.denseBitSize_le_sparseBitSize_add T_cert⟩
  · have hlarge : 2 ^ (n * (4 * L + 16 * n + 4)) ≤ T.size := Nat.le_of_not_lt hsmall
    set R : ℕ := 2 ^ (4 * L + 16 * n)
    have hK_ball : K ⊆ l1Ball n (R : ℝ) := polytope_subset_l1Ball_of_bounded hn C d hK_bdd
    have hpoly0 : polyhedronSet ((Matrix.of ![] : Matrix (Fin 0) (Fin n) ℤ).map (Int.cast : ℤ → ℝ))
        (fun i : Fin 0 ↦ ((![] : Fin 0 → ℤ) i : ℝ)) = Set.univ := by
      ext x; simp [mem_polyhedronSet_iff]
    set k_bs : ℕ := 4 * L + 16 * n + 1
    set U : BranchingTree n := bsFullTreeAux k_bs n
    have hWR : R ≤ 2 ^ k_bs - 1 := by
      have h2R : 2 ^ k_bs = 2 * R := by simp only [k_bs, R, pow_succ']
      omega
    have hU_proof : U.IsProofFor K :=
      bsFullTreeAux_isProofFor k_bs n R hWR le_rfl K hK_ball
        (BranchingTree.disjoint_intPoints_of_isProofFor hT)
        fun j hj ↦ False.elim (Nat.not_le_of_gt j.2 hj)
    have hU_sz_le_T : U.size ≤ T.size := by
      have h1 := bsFullTreeAux_size (n := n) k_bs n le_rfl
      have hk3 : k_bs + 3 = 4 * L + 16 * n + 4 := by omega
      rw [hk3, ← pow_mul, mul_comm] at h1
      exact h1.trans hlarge
    have hU_sz : U.size ≤ 9 * n * T.size :=
      hU_sz_le_T.trans (Nat.le_mul_of_pos_left T.size (by omega))
    have hU_edges : ∀ e ∈ U.edgeLabels, intIneqBitSize e.1 e.2 ≤ 31 * L := by
      intro e he
      exact (bsFullTreeAux_edge_bounds k_bs n e he).trans (by simp only [k_bs]; omega)
    have hU_bit : U.bitSize ≤ 96 * L * T.size := by
      calc U.bitSize
          ≤ U.size * (3 + 3 * (31 * L)) := bt_bitSize_le_of_edgeLabels_bound hU_edges
        _ ≤ T.size * (96 * L) := Nat.mul_le_mul hU_sz_le_T (by omega)
        _ = 96 * L * T.size := by ring
    obtain ⟨T_cert, hT_proof, _, hT_sz, hT_sparse, hT_idx⟩ :=
      exists_certified_tree_indexed_aux hn C d (31 * L) (Matrix.of ![]) ![]
        (fun i ↦ Fin.elim0 i) U (by rw [hpoly0, Set.inter_univ]; exact hU_proof) hU_edges
    have hleaf_bd : 6 * (n + 1) * (matBitSize C + (n + 1) * (31 * L)) ≤ 756 * n ^ 2 * L := by
      have hC_le : matBitSize C ≤ L := Nat.le_add_right _ _
      have hinner : matBitSize C + (n + 1) * (31 * L) ≤ 63 * n * L := by
        have h1 : matBitSize C ≤ n * L := hC_le.trans (Nat.le_mul_of_pos_left L hn)
        have h2 : (n + 1) * (31 * L) ≤ 2 * n * (31 * L) := Nat.mul_le_mul_right _ hn1
        nlinarith
      calc 6 * (n + 1) * (matBitSize C + (n + 1) * (31 * L))
          ≤ 6 * (2 * n) * (63 * n * L) := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hn1) hinner
        _ = 756 * n ^ 2 * L := by ring
    have hsparse_final : T_cert.sparseBitSize ≤ 852 * n ^ 2 * L * T.size := by
      have h96 : U.bitSize ≤ 96 * n ^ 2 * L * T.size := by
        have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
        calc U.bitSize ≤ 96 * 1 * L * T.size := by simpa using hU_bit
          _ ≤ 96 * n ^ 2 * L * T.size := by gcongr
      calc T_cert.sparseBitSize
          ≤ U.bitSize + U.size * (6 * (n + 1) * (matBitSize C + (n + 1) * (31 * L))) := hT_sparse
        _ ≤ 96 * n ^ 2 * L * T.size + T.size * (756 * n ^ 2 * L) :=
            Nat.add_le_add h96 (Nat.mul_le_mul hU_sz_le_T hleaf_bd)
        _ = 852 * n ^ 2 * L * T.size := by ring
    have hU_depth : (0 + btDepth U).size ≤ 12 * n * L := by
      have hd1 : btDepth U ≤ n * (k_bs + 3) := bsFullTreeAux_depth k_bs n le_rfl
      have hd2 : btDepth U ≤ 12 * n * L := by
        have hk : k_bs + 3 ≤ 12 * L := by simp only [k_bs]; omega
        calc btDepth U ≤ n * (k_bs + 3) := hd1
          _ ≤ n * (12 * L) := Nat.mul_le_mul_left n hk
          _ = 12 * n * L := by ring
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by simpa using hd2)
    have hidx_final : T_cert.indexedSparseBitSize ≤ 904 * n ^ 2 * L * T.size := by
      have hsum : r.size + (0 + btDepth U).size ≤ 13 * n * L := by nlinarith
      have hadd : U.size * ((n + 1) * (r.size + (0 + btDepth U).size)) ≤
          26 * n ^ 2 * L * T.size := by
        calc U.size * ((n + 1) * (r.size + (0 + btDepth U).size))
            ≤ T.size * ((2 * n) * (13 * n * L)) :=
              Nat.mul_le_mul hU_sz_le_T (Nat.mul_le_mul hn1 hsum)
          _ = 26 * n ^ 2 * L * T.size := by ring
      calc T_cert.indexedSparseBitSize
          ≤ T_cert.sparseBitSize + U.size * ((n + 1) * (r.size + (0 + btDepth U).size)) := hT_idx
        _ ≤ 852 * n ^ 2 * L * T.size + 26 * n ^ 2 * L * T.size :=
            Nat.add_le_add hsparse_final hadd
        _ = 878 * n ^ 2 * L * T.size := by ring
        _ ≤ 904 * n ^ 2 * L * T.size := by gcongr; norm_num
    have hn2_le_n6 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
    refine ⟨T_cert, hT_proof, hT_sz.symm ▸ hU_sz, ?_, ?_,
      CertifiedBranchingTree.denseBitSize_le_sparseBitSize_add T_cert⟩
    · calc T_cert.sparseBitSize ≤ 852 * n ^ 2 * L * T.size := hsparse_final
        _ ≤ 852 * n ^ 6 * L * T.size := by gcongr
        _ ≤ 230000 * n ^ 6 * L * T.size := by gcongr; norm_num
    · calc T_cert.indexedSparseBitSize ≤ 904 * n ^ 2 * L * T.size := hidx_final
        _ ≤ 904 * n ^ 6 * L * T.size := by gcongr
        _ ≤ 230000 * n ^ 6 * L * T.size := by gcongr; norm_num

end CertifiedRecompilation

/-! ### Caterpillar tree dense-encoding discrepancy (Section 3.4) -/

section CaterpillarDiscrepancy

/-- Right-skewed caterpillar branching tree of `k` internal nodes (size `2 * k + 1`) in
$\mathbb{R}^2$: every internal node has a `.leaf` left child and recurses on the right child. -/
def caterpillarTree : ℕ → BranchingTree 2
  | 0 => .leaf
  | k + 1 => .branch ![1, 0] 0 .leaf (caterpillarTree k)

/-- Definitional unfolding of `caterpillarTree 0`. -/
lemma caterpillarTree_zero : caterpillarTree 0 = .leaf := by
  rfl

/-- Definitional unfolding of `caterpillarTree (k + 1)`. -/
lemma caterpillarTree_succ (k : ℕ) :
    caterpillarTree (k + 1) = .branch ![1, 0] 0 .leaf (caterpillarTree k) := by
  rfl

/-- The caterpillar tree `caterpillarTree k` has exactly `2 * k + 1` nodes. -/
theorem size_caterpillarTree (k : ℕ) : (caterpillarTree k).size = 2 * k + 1 := by
  induction k with
  | zero => rw [caterpillarTree_zero, bt_size_leaf]
  | succ k ih =>
      rw [caterpillarTree_succ, bt_size_branch, bt_size_leaf, ih]
      omega

private lemma leafDepthSum_caterpillar_aux {r : ℕ} :
    ∀ (k depth : ℕ) (T : CertifiedBranchingTree 2 r depth),
      T.toBranchingTree = caterpillarTree k →
      T.size = 2 * k + 1 ∧ 2 * T.leafDepthSum = 2 * (k + 1) * depth + k * (k + 3) := by
  intro k
  induction k with
  | zero =>
      intro depth T hT
      cases T with
      | leaf lam₁ lam₂ =>
          rw [cbt_size_leaf, cbt_leafDepthSum_leaf]
          omega
      | branch a b l rt =>
          rw [cbt_toBranchingTree_branch, caterpillarTree_zero] at hT
          cases hT
  | succ k ih =>
      intro depth T hT
      cases T with
      | leaf lam₁ lam₂ =>
          rw [cbt_toBranchingTree_leaf, caterpillarTree_succ] at hT
          cases hT
      | branch a b l rt =>
          rw [cbt_toBranchingTree_branch, caterpillarTree_succ] at hT
          injection hT with _ _ hl_eq hrt_eq
          cases l with
          | branch _ _ _ _ =>
              rw [cbt_toBranchingTree_branch] at hl_eq
              cases hl_eq
          | leaf lam₁ lam₂ =>
              obtain ⟨hsz, hdep⟩ := ih (depth + 1) rt hrt_eq
              rw [cbt_size_branch, cbt_size_leaf, cbt_leafDepthSum_branch, cbt_leafDepthSum_leaf]
              constructor
              · omega
              · nlinarith

private lemma three_mul_leafDepthSum_le_denseBitSize {n r depth : ℕ}
    (T : CertifiedBranchingTree n r depth) :
    3 * T.leafDepthSum ≤ T.denseBitSize := by
  induction T with
  | @leaf d lam₁ lam₂ =>
      rw [cbt_leafDepthSum_leaf, cbt_denseBitSize_leaf]
      change 3 * d ≤ 1 + (vecBitSize lam₁ + vecBitSize lam₂)
      have hvec : 3 * d ≤ vecBitSize lam₂ := by
        rw [vecBitSize_def]
        have hsum : 2 * d ≤ ∑ j : Fin d, ratBitSize (lam₂ j) := by
          calc 2 * d
              = ∑ _j : Fin d, 2 := by simp [mul_comm]
            _ ≤ ∑ j : Fin d, ratBitSize (lam₂ j) :=
                Finset.sum_le_sum fun j _ ↦ two_le_ratBitSize _
        omega
      omega
  | branch a b l rt ihl ihr =>
      rw [cbt_leafDepthSum_branch, cbt_denseBitSize_branch]
      omega

/-- Any certified branching tree `T : CertifiedBranchingTree 2 r 0` whose underlying tree is
`caterpillarTree k` has `T.size = 2 * k + 1` yet satisfies
`2 * T.denseBitSize ≥ 3 * k * (k + 3)` ($\Omega(|\mathcal{T}|^2)$), demonstrating that dense
zero-padded leaf Farkas vectors cannot achieve the $O(n^6 L |\mathcal{T}|)$ bit-size bound of
Section 3.4 on unbalanced trees without sparse active-entry encoding. -/
theorem caterpillar_denseBitSize_lower_bound {r : ℕ} (k : ℕ)
    (T : CertifiedBranchingTree 2 r 0) (hT : T.toBranchingTree = caterpillarTree k) :
    T.size = 2 * k + 1 ∧ 3 * k * (k + 3) ≤ 2 * T.denseBitSize := by
  obtain ⟨hsz, hdep⟩ := leafDepthSum_caterpillar_aux k 0 T hT
  have hdense := three_mul_leafDepthSum_le_denseBitSize T
  refine ⟨hsz, ?_⟩
  nlinarith

end CaterpillarDiscrepancy

/-! ### Two-dimensional non-vacuity witness on `unitHalfBoxFinTwo` -/

section NonVacuity

/-- Constraint matrix $C \in \mathbb{Q}^{4 \times 2}$ defining the rational square
$[1/4, 3/4]^2 \subseteq \mathbb{R}^2$. -/
@[expose] def unitHalfBoxMat : Matrix (Fin 4) (Fin 2) ℚ :=
  !![1, 0; -1, 0; 0, 1; 0, -1]

/-- Definitional unfolding of `unitHalfBoxMat`. -/
lemma unitHalfBoxMat_def :
    unitHalfBoxMat = !![1, 0; -1, 0; 0, 1; 0, -1] := by
  rfl

/-- Right-hand side vector $d \in \mathbb{Q}^4$ defining the rational square
$[1/4, 3/4]^2 \subseteq \mathbb{R}^2$. -/
@[expose] def unitHalfBoxRHS : Fin 4 → ℚ :=
  ![3 / 4, -1 / 4, 3 / 4, -1 / 4]

/-- Definitional unfolding of `unitHalfBoxRHS`. -/
lemma unitHalfBoxRHS_def :
    unitHalfBoxRHS = ![3 / 4, -1 / 4, 3 / 4, -1 / 4] := by
  rfl

private lemma exists_valid_caterpillar_aux :
    ∀ (k depth : ℕ) (A : Matrix (Fin depth) (Fin 2) ℤ) (rhs : Fin depth → ℤ),
      (1 ≤ k ∨ ∃ idx : Fin depth, A idx = -![1, 0] ∧ rhs idx = -1) →
      ∃ T : CertifiedBranchingTree 2 4 depth,
        T.IsProofForAux unitHalfBoxMat unitHalfBoxRHS A rhs ∧
        T.toBranchingTree = caterpillarTree k := by
  intro k
  induction k with
  | zero =>
      intro depth A rhs hcond
      rcases hcond with h1 | ⟨idx, hAidx, hrhs_idx⟩
      · exact False.elim (Nat.not_succ_le_zero 0 h1)
      · refine ⟨.leaf ![1, 0, 0, 0] (Pi.single idx (1 : ℚ) : Fin depth → ℚ),
          ⟨?_, ?_, ?_, ?_⟩, rfl⟩
        · intro i; fin_cases i <;> norm_num
        · intro j; by_cases hj : j = idx <;> simp [hj]
        · ext c
          simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.add_apply, Pi.zero_apply,
            Matrix.map_apply]
          have hsum1 : ∑ i : Fin 4, unitHalfBoxMat i c * (![1, 0, 0, 0] : Fin 4 → ℚ) i =
              unitHalfBoxMat 0 c := by
            rw [Fin.sum_univ_four]
            simp
          have hsum2 : ∑ j : Fin depth,
              (A j c : ℚ) * (Pi.single idx (1 : ℚ) : Fin depth → ℚ) j = (A idx c : ℚ) := by
            rw [Finset.sum_eq_single idx]
            · simp
            · intro j _ hj; simp [hj]
            · intro hi; exact False.elim (hi (Finset.mem_univ idx))
          rw [hsum1, hsum2, hAidx]
          fin_cases c <;> norm_num [unitHalfBoxMat]
        · simp only [dotProduct]
          have hsum1 : ∑ i : Fin 4, unitHalfBoxRHS i * (![1, 0, 0, 0] : Fin 4 → ℚ) i =
              3 / 4 := by
            rw [Fin.sum_univ_four]
            norm_num [unitHalfBoxRHS]
          have hsum2 : ∑ j : Fin depth,
              (rhs j : ℚ) * (Pi.single idx (1 : ℚ) : Fin depth → ℚ) j = (rhs idx : ℚ) := by
            rw [Finset.sum_eq_single idx]
            · simp
            · intro j _ hj; simp [hj]
            · intro hi; exact False.elim (hi (Finset.mem_univ idx))
          rw [hsum1, hsum2, hrhs_idx]
          norm_num
  | succ k ih =>
      intro depth A rhs _
      let Al := snocRowCert A ![1, 0]
      let rhsl : Fin (depth + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) rhs 0
      let Tl : CertifiedBranchingTree 2 4 (depth + 1) :=
        .leaf ![0, 1, 0, 0] (Pi.single (Fin.last depth) (1 : ℚ) : Fin (depth + 1) → ℚ)
      have hTl : Tl.IsProofForAux unitHalfBoxMat unitHalfBoxRHS Al rhsl := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> norm_num
        · intro j; by_cases hj : j = Fin.last depth <;> simp [hj]
        · ext c
          simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.add_apply, Pi.zero_apply,
            Matrix.map_apply]
          have hsum1 : ∑ i : Fin 4, unitHalfBoxMat i c * (![0, 1, 0, 0] : Fin 4 → ℚ) i =
              unitHalfBoxMat 1 c := by
            rw [Fin.sum_univ_four]
            simp
          have hsum2 : ∑ j : Fin (depth + 1),
              (Al j c : ℚ) * (Pi.single (Fin.last depth) (1 : ℚ) : Fin (depth + 1) → ℚ) j =
              (Al (Fin.last depth) c : ℚ) := by
            rw [Finset.sum_eq_single (Fin.last depth)]
            · simp
            · intro j _ hj; simp [hj]
            · intro hi; exact False.elim (hi (Finset.mem_univ _))
          rw [hsum1, hsum2]
          have hlast : Al (Fin.last depth) = ![1, 0] := snocRowCert_last A ![1, 0]
          rw [hlast]
          fin_cases c <;> norm_num [unitHalfBoxMat]
        · simp only [dotProduct]
          have hsum1 : ∑ i : Fin 4, unitHalfBoxRHS i * (![0, 1, 0, 0] : Fin 4 → ℚ) i =
              -1 / 4 := by
            rw [Fin.sum_univ_four]
            norm_num [unitHalfBoxRHS]
          have hsum2 : ∑ j : Fin (depth + 1),
              (rhsl j : ℚ) * (Pi.single (Fin.last depth) (1 : ℚ) : Fin (depth + 1) → ℚ) j =
              (rhsl (Fin.last depth) : ℚ) := by
            rw [Finset.sum_eq_single (Fin.last depth)]
            · simp
            · intro j _ hj; simp [hj]
            · intro hi; exact False.elim (hi (Finset.mem_univ _))
          rw [hsum1, hsum2]
          have hlast : rhsl (Fin.last depth) = 0 := Fin.snoc_last _ _
          rw [hlast]
          norm_num
      let Ar := snocRowCert A (-![1, 0])
      let rhsr : Fin (depth + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) rhs (-1)
      have hAr : 1 ≤ k ∨ ∃ idx : Fin (depth + 1), Ar idx = -![1, 0] ∧ rhsr idx = -1 :=
        Or.inr ⟨Fin.last depth, snocRowCert_last A (-![1, 0]), Fin.snoc_last _ _⟩
      obtain ⟨Tr, hTr, hTr_to⟩ := ih (depth + 1) Ar rhsr hAr
      refine ⟨.branch ![1, 0] 0 Tl Tr, ⟨hTl, hTr⟩, ?_⟩
      rw [cbt_toBranchingTree_branch, cbt_toBranchingTree_leaf, hTr_to, caterpillarTree_succ]

/-- For every `k ≥ 1`, there exists a valid certified branching proof
`T : CertifiedBranchingTree 2 4 0` for `unitHalfBoxMat` and `unitHalfBoxRHS` whose underlying
branching tree is `caterpillarTree k`, exhibiting `T.size = 2 * k + 1` and
`3 * k * (k + 3) ≤ 2 * T.denseBitSize`. -/
theorem exists_valid_caterpillar_certifiedBranchingTree (k : ℕ) (hk : 1 ≤ k) :
    ∃ T : CertifiedBranchingTree 2 4 0,
      T.IsProofFor unitHalfBoxMat unitHalfBoxRHS ∧
      T.toBranchingTree = caterpillarTree k ∧
      T.size = 2 * k + 1 ∧
      3 * k * (k + 3) ≤ 2 * T.denseBitSize := by
  obtain ⟨T, hT_aux, hT_to⟩ :=
    exists_valid_caterpillar_aux k 0 (Matrix.of ![]) ![] (Or.inl hk)
  have hT_proof : T.IsProofFor unitHalfBoxMat unitHalfBoxRHS :=
    (cbt_isProofFor_def unitHalfBoxMat unitHalfBoxRHS T).mpr hT_aux
  obtain ⟨hsz, hdense⟩ := caterpillar_denseBitSize_lower_bound k T hT_to
  exact ⟨T, hT_proof, hT_to, hsz, hdense⟩

/-- The rational polyhedron defined by `unitHalfBoxMat` and `unitHalfBoxRHS` equals
`unitHalfBoxFinTwo`. -/
theorem polyhedronSet_unitHalfBoxMat_eq :
    polyhedronSet (unitHalfBoxMat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (unitHalfBoxRHS i : ℝ)) =
      unitHalfBoxFinTwo := by
  ext x
  simp only [mem_polyhedronSet_iff]
  constructor
  · intro h i
    fin_cases i
    · have h0 := h 0
      have h1 := h 1
      simp only [unitHalfBoxMat, unitHalfBoxRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      norm_num at h0 h1
      change (1 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 4
      exact ⟨by linarith, by linarith⟩
    · have h2 := h 2
      have h3 := h 3
      simp only [unitHalfBoxMat, unitHalfBoxRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] at h2 h3
      norm_num at h2 h3
      change (1 / 4 : ℝ) ≤ x 1 ∧ x 1 ≤ 3 / 4
      exact ⟨by linarith, by linarith⟩
  · intro hx i
    have h0 := hx 0
    have h1 := hx 1
    fin_cases i <;>
    · simp only [unitHalfBoxMat, unitHalfBoxRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
      linarith

/-- Concrete two-dimensional instantiation of `certifiedBranchingProof_polytope_bound` on the
nonempty rational polytope `unitHalfBoxFinTwo` $= [1/4, 3/4]^2$. -/
theorem unitHalfBoxPolytope_certified_nonvacuity :
    unitHalfBoxFinTwo.Nonempty ∧
    ∃ T' : CertifiedBranchingTree 2 4 0,
      T'.IsProofFor unitHalfBoxMat unitHalfBoxRHS ∧
      T'.toBranchingTree.IsProofFor unitHalfBoxFinTwo ∧
      T'.size ≤ 54 ∧
      T'.sparseBitSize ≤
        230000 * 2 ^ 6 * (matBitSize unitHalfBoxMat + vecBitSize unitHalfBoxRHS) * 3 := by
  have hpi : unitHalfBoxFinTwo =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    ext x
    exact ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i trivial⟩
  have hK_cpt : IsCompact unitHalfBoxFinTwo := by
    rw [hpi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_bdd : Bornology.IsBounded
      (polyhedronSet (unitHalfBoxMat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (unitHalfBoxRHS i : ℝ))) := by
    rw [polyhedronSet_unitHalfBoxMat_eq]
    exact hK_cpt.isBounded
  let T : BranchingTree 2 := .branch ![1, 0] 0 .leaf .leaf
  have hT : T.IsProofFor
      (polyhedronSet (unitHalfBoxMat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (unitHalfBoxRHS i : ℝ))) := by
    rw [polyhedronSet_unitHalfBoxMat_eq]
    constructor
    · ext x
      simp only [Set.mem_inter_iff, mem_halfspace_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx hle
      have h0 := (hx 0).1
      simp only [intToReal_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hle
      linarith
    · ext x
      simp only [Set.mem_inter_iff, mem_halfspace_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx hle
      have h0 := (hx 0).2
      simp only [intToReal_apply, dotProduct, Fin.sum_univ_two, Pi.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_sub, neg_mul,
        one_mul, zero_mul, neg_zero, add_zero] at hle
      linarith
  obtain ⟨T', hT'_cert, hT'_sz, hT'_sparse, _⟩ :=
    certifiedBranchingProof_polytope_bound (n := 2) (by decide) unitHalfBoxMat unitHalfBoxRHS
      hK_bdd hT
  have hT'_bt : T'.toBranchingTree.IsProofFor unitHalfBoxFinTwo := by
    rw [← polyhedronSet_unitHalfBoxMat_eq]
    exact CertifiedBranchingTree.isProofFor_toBranchingTree hT'_cert
  have hT_sz : T.size = 3 := by
    simp only [T, bt_size_branch, bt_size_leaf]
  rw [hT_sz] at hT'_sz hT'_sparse
  exact ⟨unitHalfBoxFinTwo_nonempty, T', hT'_cert, hT'_bt, by omega, hT'_sparse⟩

end NonVacuity

end Papers.arxiv_2006_04124
