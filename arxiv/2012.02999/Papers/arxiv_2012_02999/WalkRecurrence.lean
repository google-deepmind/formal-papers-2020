module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Arrigo, Desmond J. Higham, Vanni
   Noferini, "A Theory for Backtrack-Downweighted Walks", arXiv:2012.02999v1,
   https://arxiv.org/abs/2012.02999v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.BacktrackWalk
public import PaperLib.Probability.Queueing.HypoexponentialRate

/-!
# Classical Katz Centrality, Bowen–Lanford Recurrence, and Backtrack-Downweighted Walk Counts

This module formalizes Sections 2 and 3 of Francesca Arrigo, Desmond J. Higham, and Vanni Noferini,
*A Theory for Backtrack-Downweighted Walks* (`arXiv:2012.02999v1`,
`btdws_arxiv.tex`), covering:

1. **Classical walk counts, matrix Neumann series, and standard Katz centrality**:
   the walk-counting series `Papers.arxiv_2012_02999.katzCentrality` over `Digraph V`,
   operator-norm Gelfand contraction and matrix Neumann summability under
   `|α| * (D.adjMatrix ℝ).realSpectralRadius < 1`, two-sided inverse identities
   `(1 - α • A) * (∑' k, α ^ k • A ^ k) = 1`, vector representation
   `katzCentrality D α = (∑' k, α ^ k • A ^ k) *ᵥ 1`, the unique linear-system characterization
   `(1 - α • A) *ᵥ y = 1 ↔ y = katzCentrality D α`, and the positive-attenuation regime
   `0 < α < ((D.adjMatrix ℝ).realSpectralRadius)⁻¹`.
2. **Nonbacktracking walk counts and the Bowen–Lanford four-term recurrence**:
   the `2 ≤ k` guarded Bowen–Lanford recurrence
   `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_succ_of_two_le`,
   the adjacency-entry characterization of unreciprocated (oriented) digraphs, and the collapse
   `D = 0`, `S = 0`, and `p_k(A) = A ^ k` on oriented digraphs. (The nonbacktracking Katz
   generating function and linear system of Eqs. (4)–(5) are treated in
   `Papers/arxiv_2012_02999/ResolventKatz.lean` as the `θ = 0` specialization of the general
   backtrack-downweighted resolvent.)
3. **Illustrative 5-node digraph and exact degree-4 polynomial matrix**:
   the 5-vertex loopless 7-arc digraph `Papers.arxiv_2012_02999.fig1Digraph`, explicit enumeration
   of the three length-4 walks from vertex `0` to vertex `4` with `0`, `1`, and `2` backtracks
   respectively, and the exact polynomial matrix identity
   `fig1Digraph.backtrackWalkMatrix θ 4 = fig1Q4Matrix θ` over any commutative ring.
4. **Four-term right and left BTDW recurrences, boundary weights, and non-commutativity**:
   the `2 ≤ k` guarded four-term right recurrence
   `Papers.arxiv_2012_02999.backtrackWalkMatrix_succ_of_two_le` and initial conditions,
   converse/transpose duality `Papers.arxiv_2012_02999.backtrackWalkMatrix_converse_transpose`,
   the `2 ≤ k` guarded four-term left recurrence
   `Papers.arxiv_2012_02999.backtrackWalkMatrix_succ_left_of_two_le`,
   the `θ = 0` and `θ = 1` boundary specializations, and non-commutativity witnesses on
   `Papers.arxiv_2012_02999.fig1Digraph` showing `q_2(A) * A ≠ A * q_2(A)` whenever `θ ≠ 1`
   over `ℚ`.

## Main declarations

- `Papers.arxiv_2012_02999.katzCentrality`,
  `Papers.arxiv_2012_02999.katzCentrality_apply_eq_walkOfLength`,
  `Papers.arxiv_2012_02999.one_le_katzCentrality_apply`,
  `Papers.arxiv_2012_02999.katzCentrality_apply_pos`
- `Papers.arxiv_2012_02999.summable_pow_smul_adjMatrix_pow`,
  `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mul_tsum`,
  `Papers.arxiv_2012_02999.tsum_mul_one_sub_smul_adjMatrix`,
  `Papers.arxiv_2012_02999.isUnit_one_sub_smul_adjMatrix`,
  `Papers.arxiv_2012_02999.katzCentrality_eq_tsum_mulVec_one`,
  `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mulVec_katzCentrality`,
  `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mulVec_eq_one_iff`,
  `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mulVec_katzCentrality_of_lt_inv`,
  `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mulVec_eq_one_iff_of_lt_inv`,
  `Papers.arxiv_2012_02999.katzCentrality_of_pos_of_lt_inv`
- `Papers.arxiv_2012_02999.isOriented_iff_adjMatrix_eq_zero_of_eq_one`,
  `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_succ_of_two_le`,
  `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_of_isOriented`
- `Papers.arxiv_2012_02999.fig1Digraph`, `Papers.arxiv_2012_02999.isLoopless_fig1Digraph`,
  `Papers.arxiv_2012_02999.not_isOriented_fig1Digraph`,
  `Papers.arxiv_2012_02999.not_isSymmetric_fig1Digraph`,
  `Papers.arxiv_2012_02999.arcCount_fig1Digraph`, `Papers.arxiv_2012_02999.fig1Q4Matrix`,
  `Papers.arxiv_2012_02999.exists_fig1Digraph_walks_zero_four`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_fig1Digraph_four`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_fig1Digraph_four_zero_four`
- `Papers.arxiv_2012_02999.backtrackWalkMatrix_succ_of_two_le`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_initial_and_recurrence`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_converse_transpose`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_succ_left_of_two_le`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_zero_weight_recurrence`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_one_weight_recurrence`,
  `Papers.arxiv_2012_02999.fig1Digraph_backtrackWalkMatrix_two_mul_adjMatrix_ne_iff`,
  `Papers.arxiv_2012_02999.fig1Digraph_backtrackWalkMatrix_two_mul_adjMatrix_ne`,
  `Papers.arxiv_2012_02999.fig1Digraph_backtrackWalkMatrix_two_half_not_comm`

## Source correspondence

- `btdws_arxiv.tex`:
  - Section 2 (lines 286–365):
    - Classical walk-counting series (Eq. (1), lines 298–314):
      `Papers.arxiv_2012_02999.katzCentrality`, `Papers.arxiv_2012_02999.katzCentrality_def`,
      `Papers.arxiv_2012_02999.katzCentrality_apply`,
      `Papers.arxiv_2012_02999.katzCentrality_zero`,
      `Papers.arxiv_2012_02999.katzCentrality_apply_eq_walkOfLength`,
      `Papers.arxiv_2012_02999.one_le_katzCentrality_apply`,
      `Papers.arxiv_2012_02999.katzCentrality_apply_pos`.
    - Spectral-radius convergence and Katz linear system (Eq. (2), lines 314–320):
      `Papers.arxiv_2012_02999.summable_pow_smul_adjMatrix_pow`,
      `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mul_tsum`,
      `Papers.arxiv_2012_02999.tsum_mul_one_sub_smul_adjMatrix`,
      `Papers.arxiv_2012_02999.isUnit_one_sub_smul_adjMatrix`,
      `Papers.arxiv_2012_02999.katzCentrality_eq_tsum_mulVec_one`,
      `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mulVec_katzCentrality`,
      `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mulVec_eq_one_iff`,
      `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mulVec_katzCentrality_of_lt_inv`,
      `Papers.arxiv_2012_02999.one_sub_smul_adjMatrix_mulVec_eq_one_iff_of_lt_inv`,
      `Papers.arxiv_2012_02999.katzCentrality_of_pos_of_lt_inv`.
    - Bowen–Lanford nonbacktracking walk recurrence (Eq. (3), lines 331–355):
      `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_succ_of_two_le`.
    - Unreciprocated / oriented digraph collapse (lines 358–364):
      `Papers.arxiv_2012_02999.isOriented_iff_adjMatrix_eq_zero_of_eq_one`,
      `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_of_isOriented`.
    - Nonbacktracking Katz centrality (Eqs. (4)–(5), lines 367–385): formalized in
      `Papers/arxiv_2012_02999/ResolventKatz.lean`.
  - Section 3 (lines 411–664):
    - Illustrative 5-node digraph and length-4 polynomial matrix $q_4(A)$ (Figure 1,
      lines 439–473):
      `Papers.arxiv_2012_02999.fig1Digraph`, `Papers.arxiv_2012_02999.isLoopless_fig1Digraph`,
      `Papers.arxiv_2012_02999.not_isOriented_fig1Digraph`,
      `Papers.arxiv_2012_02999.not_isSymmetric_fig1Digraph`,
      `Papers.arxiv_2012_02999.arcCount_fig1Digraph`, `Papers.arxiv_2012_02999.fig1Q4Matrix`,
      `Papers.arxiv_2012_02999.exists_fig1Digraph_walks_zero_four`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_fig1Digraph_four`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_fig1Digraph_four_zero_four`.
    - Four-term right recurrence Theorem 3.1 (Eq. (6), lines 484–625):
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_succ_of_two_le`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_initial_and_recurrence`.
    - Converse/transpose duality and four-term left recurrence Corollary 3.2 (Eq. (14),
      lines 630–654):
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_converse_transpose`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_succ_left_of_two_le`,
      `Papers.arxiv_2012_02999.fig1Digraph_backtrackWalkMatrix_two_mul_adjMatrix_ne_iff`,
      `Papers.arxiv_2012_02999.fig1Digraph_backtrackWalkMatrix_two_mul_adjMatrix_ne`,
      `Papers.arxiv_2012_02999.fig1Digraph_backtrackWalkMatrix_two_half_not_comm`.
    - Boundary specializations $\theta = 0$ and $\theta = 1$ (Remark 3.3, lines 657–663):
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_zero_weight_recurrence`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_one_weight_recurrence`.
-/

@[expose] public section

open Filter Finset Matrix Topology
open scoped NNReal

namespace Papers.arxiv_2012_02999

/-! ### Classical Walk Counts, Matrix Neumann Series, and Standard Katz Centrality -/

section SpectralHelpers
variable {V : Type*} [Fintype V]

private lemma abs_apply_le_l1OpNorm_aux (M : Matrix V V ℝ) (i j : V) :
    |M i j| ≤ M.l1OpNorm := by
  rw [M.l1OpNorm_eq_sup_sum]
  have h1 : ‖M i j‖₊ ≤ ∑ x : V, ‖M x j‖₊ :=
    Finset.single_le_sum (f := fun x : V ↦ ‖M x j‖₊) (fun _ _ ↦ zero_le) (mem_univ i)
  have h2 : (∑ x : V, ‖M x j‖₊) ≤ univ.sup fun c : V ↦ ∑ x : V, ‖M x c‖₊ :=
    Finset.le_sup (f := fun c : V ↦ ∑ x : V, ‖M x c‖₊) (mem_univ j)
  exact (Real.norm_eq_abs (M i j)).symm.trans_le (NNReal.coe_le_coe.mpr (h1.trans h2))

private lemma abs_mul_realSpectralRadius_lt_one_of_nonneg_of_lt_inv (D : Digraph V) {α : ℝ}
    (hα0 : 0 ≤ α) (hρ : 0 < (D.adjMatrix ℝ).realSpectralRadius)
    (hα : α < ((D.adjMatrix ℝ).realSpectralRadius)⁻¹) :
    |α| * (D.adjMatrix ℝ).realSpectralRadius < 1 := by
  rw [abs_of_nonneg hα0]
  calc α * (D.adjMatrix ℝ).realSpectralRadius
      < ((D.adjMatrix ℝ).realSpectralRadius)⁻¹ * (D.adjMatrix ℝ).realSpectralRadius :=
        mul_lt_mul_of_pos_right hα hρ
    _ = 1 := inv_mul_cancel₀ hρ.ne'

end SpectralHelpers

section KatzCentrality
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Classical Katz centrality on a finite digraph `D` with real attenuation parameter `α`, sending
each vertex `i` to `1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * (D.adjMatrix ℝ ^ (k + 1)) i j`. -/
noncomputable def katzCentrality (D : Digraph V) (α : ℝ) : V → ℝ :=
  fun i ↦ 1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * (D.adjMatrix ℝ ^ (k + 1)) i j

/-- Definitional expansion of `BTDW.katzCentrality`. -/
lemma katzCentrality_def (D : Digraph V) (α : ℝ) :
    katzCentrality D α =
      fun i ↦ 1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * (D.adjMatrix ℝ ^ (k + 1)) i j := rfl

/-- Coordinatewise evaluation of `BTDW.katzCentrality`. -/
@[simp, grind =] theorem katzCentrality_apply (D : Digraph V) (α : ℝ) (i : V) :
    katzCentrality D α i =
      1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * (D.adjMatrix ℝ ^ (k + 1)) i j := rfl

/-- At zero attenuation `α = 0`, `BTDW.katzCentrality D 0` equals the all-ones vector `1`. -/
@[simp] theorem katzCentrality_zero (D : Digraph V) : katzCentrality D 0 = 1 := by
  ext i
  simp [katzCentrality_apply]

/-- Walk-enumeration expansion of `BTDW.katzCentrality D α i` in terms of cardinalities of
`D.WalkOfLength (k + 1) i j`. -/
theorem katzCentrality_apply_eq_walkOfLength (D : Digraph V) (α : ℝ) (i : V) :
    katzCentrality D α i =
      1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * (Fintype.card (D.WalkOfLength (k + 1) i j) : ℝ) := by
  rw [katzCentrality_apply]
  congr 1
  refine tsum_congr fun k ↦ sum_congr rfl fun j _ ↦ ?_
  rw [D.adjMatrix_pow_apply ℝ (k + 1) i j]

private lemma adjMatrix_pow_apply_nonneg (D : Digraph V) (k : ℕ) (i j : V) :
    0 ≤ (D.adjMatrix ℝ ^ k) i j := by
  rw [D.adjMatrix_pow_apply ℝ k i j]
  exact Nat.cast_nonneg _

/-- For nonnegative attenuation `0 ≤ α`, every entry of `BTDW.katzCentrality D α` is at least `1`.
-/
theorem one_le_katzCentrality_apply (D : Digraph V) {α : ℝ} (hα : 0 ≤ α) (i : V) :
    1 ≤ katzCentrality D α i := by
  rw [katzCentrality_apply, le_add_iff_nonneg_right]
  exact tsum_nonneg fun k ↦ sum_nonneg fun j _ ↦
    mul_nonneg (pow_nonneg hα (k + 1)) (adjMatrix_pow_apply_nonneg D (k + 1) i j)

/-- For nonnegative attenuation `0 ≤ α`, every entry of `BTDW.katzCentrality D α` is strictly
positive. -/
theorem katzCentrality_apply_pos (D : Digraph V) {α : ℝ} (hα : 0 ≤ α) (i : V) :
    0 < katzCentrality D α i :=
  zero_lt_one.trans_le (one_le_katzCentrality_apply D hα i)

private lemma exists_geom_bound_of_abs_mul_realSpectralRadius_lt_one (A : Matrix V V ℝ) {α : ℝ}
    (hα : |α| * A.realSpectralRadius < 1) :
    ∃ (q : ℝ) (N₀ : ℕ), 0 ≤ q ∧ q < 1 ∧
      ∀ k ≥ N₀, ∀ i j : V, ‖α ^ k * (A ^ k) i j‖ ≤ q ^ k := by
  let r : ℝ := A.realSpectralRadius
  have hr0 : 0 ≤ r := A.realSpectralRadius_nonneg
  have hden : 0 < |α| + 1 := by positivity
  let δ : ℝ := (1 - |α| * r) / (|α| + 1)
  have hδ : 0 < δ := div_pos (by linarith) hden
  let p : ℝ := r + δ
  have hp_gt : r < p := by dsimp only [p]; linarith
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  obtain ⟨N₀, _, hN₀⟩ := A.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt hp_gt
  let q : ℝ := |α| * p
  have hq0 : 0 ≤ q := mul_nonneg (abs_nonneg α) hp0
  have hmul_δ : (|α| + 1) * δ = 1 - |α| * r := mul_div_cancel₀ (1 - |α| * r) hden.ne'
  have hq1 : q < 1 := by
    have hsub : 1 - q = δ := by dsimp only [q, p]; linarith
    linarith
  refine ⟨q, N₀, hq0, hq1, fun k hk i j ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |α| ^ k * |(A ^ k) i j|
      ≤ |α| ^ k * (A ^ k).l1OpNorm :=
        mul_le_mul_of_nonneg_left (abs_apply_le_l1OpNorm_aux (A ^ k) i j)
          (pow_nonneg (abs_nonneg α) k)
    _ ≤ |α| ^ k * p ^ k :=
        mul_le_mul_of_nonneg_left (hN₀ k hk) (pow_nonneg (abs_nonneg α) k)
    _ = q ^ k := (mul_pow |α| p k).symm

private lemma summable_pow_mul_adjMatrix_pow_apply (D : Digraph V) {α : ℝ}
    (hα : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1) (i j : V) :
    Summable fun k : ℕ ↦ α ^ k * (D.adjMatrix ℝ ^ k) i j := by
  obtain ⟨q, N₀, hq0, hq1, hbound⟩ :=
    exists_geom_bound_of_abs_mul_realSpectralRadius_lt_one (D.adjMatrix ℝ) hα
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hq0 hq1) ?_
  filter_upwards [eventually_ge_atTop N₀] with k hk
  exact hbound k hk i j

/-- When `|α| * (D.adjMatrix ℝ).realSpectralRadius < 1`, the matrix power series
`∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)` is summable in `Matrix V V ℝ`. -/
theorem summable_pow_smul_adjMatrix_pow (D : Digraph V) {α : ℝ}
    (hα : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1) :
    Summable fun k : ℕ ↦ α ^ k • (D.adjMatrix ℝ ^ k) :=
  Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
    summable_pow_mul_adjMatrix_pow_apply D hα i j

private lemma tsum_pow_smul_adjMatrix_pow_apply (D : Digraph V) {α : ℝ}
    (hα : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1) (i j : V) :
    (∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)) i j =
      ∑' k : ℕ, α ^ k * (D.adjMatrix ℝ ^ k) i j := by
  have hmat : HasSum (fun k : ℕ ↦ α ^ k • (D.adjMatrix ℝ ^ k))
      (Matrix.of fun u v ↦ ∑' k : ℕ, α ^ k * (D.adjMatrix ℝ ^ k) u v) :=
    Pi.hasSum.mpr fun u ↦ Pi.hasSum.mpr fun v ↦
      (summable_pow_mul_adjMatrix_pow_apply D hα u v).hasSum
  exact congr_fun (congr_fun hmat.tsum_eq i) j

private lemma one_sub_mul_geom_sum_matrix (B : Matrix V V ℝ) (N : ℕ) :
    (1 - B) * (∑ k ∈ range N, B ^ k) = 1 - B ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

/-- Left Neumann-series inverse identity: for `|α| * (D.adjMatrix ℝ).realSpectralRadius < 1`,
multiplying `∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)` on the left by `1 - α • D.adjMatrix ℝ` yields
the identity matrix `1`. -/
theorem one_sub_smul_adjMatrix_mul_tsum (D : Digraph V) {α : ℝ}
    (hα : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1) :
    (1 - α • D.adjMatrix ℝ) * (∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)) = 1 := by
  let A : Matrix V V ℝ := D.adjMatrix ℝ
  let B : Matrix V V ℝ := α • A
  let S : Matrix V V ℝ := ∑' k : ℕ, α ^ k • (A ^ k)
  change (1 - B) * S = 1
  have hBpow : ∀ k : ℕ, B ^ k = α ^ k • (A ^ k) := fun k ↦ smul_pow α A k
  refine Matrix.ext fun i j ↦ ?_
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ((1 - B) * (∑ k ∈ range N, B ^ k)) i j) atTop
      (𝓝 (((1 - B) * S) i j)) := by
    have hfun : (fun N : ℕ ↦ ((1 - B) * (∑ k ∈ range N, B ^ k)) i j) =
        fun N : ℕ ↦ ∑ m : V, (1 - B) i m * ∑ k ∈ range N, α ^ k * (A ^ k) m j := by
      ext N
      simp only [Matrix.mul_apply, Matrix.sum_apply, hBpow, Matrix.smul_apply, smul_eq_mul]
    rw [hfun, Matrix.mul_apply]
    exact Finset.cons_induction (by simpa only [sum_empty] using tendsto_const_nhds)
      (fun m s hm ih ↦ by
        simp only [sum_cons hm]
        have hm_lim : Tendsto (fun N : ℕ ↦ (1 - B) i m * ∑ k ∈ range N, α ^ k * (A ^ k) m j)
            atTop (𝓝 ((1 - B) i m * S m j)) := by
          rw [show S m j = ∑' k : ℕ, α ^ k * (A ^ k) m j from
            tsum_pow_smul_adjMatrix_pow_apply D hα m j]
          exact ((summable_pow_mul_adjMatrix_pow_apply D hα m j).hasSum.tendsto_sum_nat).const_mul _
        exact hm_lim.add ih) univ
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ((1 - B) * (∑ k ∈ range N, B ^ k)) i j) atTop
      (𝓝 ((1 : Matrix V V ℝ) i j)) := by
    have htel : (fun N : ℕ ↦ ((1 - B) * (∑ k ∈ range N, B ^ k)) i j) =
        fun N : ℕ ↦ (1 : Matrix V V ℝ) i j - α ^ N * (A ^ N) i j := by
      ext N
      rw [one_sub_mul_geom_sum_matrix B N, Matrix.sub_apply, hBpow, Matrix.smul_apply, smul_eq_mul]
    rw [htel]
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (summable_pow_mul_adjMatrix_pow_apply D hα i j).tendsto_atTop_zero
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Right Neumann-series inverse identity: for `|α| * (D.adjMatrix ℝ).realSpectralRadius < 1`,
multiplying `∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)` on the right by `1 - α • D.adjMatrix ℝ` yields
the identity matrix `1`. -/
theorem tsum_mul_one_sub_smul_adjMatrix (D : Digraph V) {α : ℝ}
    (hα : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1) :
    (∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)) * (1 - α • D.adjMatrix ℝ) = 1 :=
  mul_eq_one_comm.mp (one_sub_smul_adjMatrix_mul_tsum D hα)

/-- When `|α| * (D.adjMatrix ℝ).realSpectralRadius < 1`, `1 - α • D.adjMatrix ℝ` is an invertible
unit in `Matrix V V ℝ`. -/
theorem isUnit_one_sub_smul_adjMatrix (D : Digraph V) {α : ℝ}
    (hα : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1) :
    IsUnit (1 - α • D.adjMatrix ℝ) :=
  IsUnit.of_mul_eq_one _ (one_sub_smul_adjMatrix_mul_tsum D hα)

/-- When `|α| * (D.adjMatrix ℝ).realSpectralRadius < 1`, `BTDW.katzCentrality D α` equals the
matrix-vector product `(∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)) *ᵥ 1`. -/
theorem katzCentrality_eq_tsum_mulVec_one (D : Digraph V) {α : ℝ}
    (hα : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1) :
    katzCentrality D α = (∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)) *ᵥ 1 := by
  ext i
  have hrow : ∀ j : V, Summable (fun k : ℕ ↦ α ^ k * (D.adjMatrix ℝ ^ k) i j) :=
    fun j ↦ summable_pow_mul_adjMatrix_pow_apply D hα i j
  have hsum_row : Summable (fun k : ℕ ↦ ∑ j : V, α ^ k * (D.adjMatrix ℝ ^ k) i j) :=
    summable_sum fun j _ ↦ hrow j
  have hzero : (∑ j : V, α ^ 0 * (D.adjMatrix ℝ ^ 0) i j) = 1 := by
    simp [Matrix.one_apply]
  calc katzCentrality D α i
      = (∑ j : V, α ^ 0 * (D.adjMatrix ℝ ^ 0) i j) +
          ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * (D.adjMatrix ℝ ^ (k + 1)) i j := by
        rw [katzCentrality_apply, hzero]
    _ = ∑' k : ℕ, ∑ j : V, α ^ k * (D.adjMatrix ℝ ^ k) i j :=
        hsum_row.tsum_eq_zero_add.symm
    _ = ∑ j : V, ∑' k : ℕ, α ^ k * (D.adjMatrix ℝ ^ k) i j :=
        Summable.tsum_finsetSum fun j _ ↦ hrow j
    _ = ((∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)) *ᵥ 1) i := by
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
        exact sum_congr rfl fun j _ ↦ (tsum_pow_smul_adjMatrix_pow_apply D hα i j).symm

/-- Standard Katz linear system: when `|α| * (D.adjMatrix ℝ).realSpectralRadius < 1`, the Katz
centrality vector solves `(1 - α • D.adjMatrix ℝ) *ᵥ katzCentrality D α = 1`. -/
theorem one_sub_smul_adjMatrix_mulVec_katzCentrality (D : Digraph V) {α : ℝ}
    (hα : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1) :
    (1 - α • D.adjMatrix ℝ) *ᵥ katzCentrality D α = 1 := by
  rw [katzCentrality_eq_tsum_mulVec_one D hα, Matrix.mulVec_mulVec,
    one_sub_smul_adjMatrix_mul_tsum D hα, Matrix.one_mulVec]

/-- Uniqueness of the Katz linear system: when `|α| * (D.adjMatrix ℝ).realSpectralRadius < 1`, a
vector `y : V → ℝ` satisfies `(1 - α • D.adjMatrix ℝ) *ᵥ y = 1` if and only if
`y = katzCentrality D α`. -/
theorem one_sub_smul_adjMatrix_mulVec_eq_one_iff (D : Digraph V) {α : ℝ}
    (hα : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1) {y : V → ℝ} :
    (1 - α • D.adjMatrix ℝ) *ᵥ y = 1 ↔ y = katzCentrality D α := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · calc y
        = (1 : Matrix V V ℝ) *ᵥ y := (Matrix.one_mulVec y).symm
      _ = ((∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)) * (1 - α • D.adjMatrix ℝ)) *ᵥ y := by
          rw [tsum_mul_one_sub_smul_adjMatrix D hα]
      _ = (∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)) *ᵥ ((1 - α • D.adjMatrix ℝ) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec]
      _ = (∑' k : ℕ, α ^ k • (D.adjMatrix ℝ ^ k)) *ᵥ 1 := by rw [hy]
      _ = katzCentrality D α := (katzCentrality_eq_tsum_mulVec_one D hα).symm
  · rintro rfl
    exact one_sub_smul_adjMatrix_mulVec_katzCentrality D hα

/-- Nonnegative-attenuation Katz linear system: when `0 ≤ α`,
`0 < (D.adjMatrix ℝ).realSpectralRadius`, and `α < ((D.adjMatrix ℝ).realSpectralRadius)⁻¹`, the
Katz centrality vector satisfies `(1 - α • D.adjMatrix ℝ) *ᵥ katzCentrality D α = 1`. -/
theorem one_sub_smul_adjMatrix_mulVec_katzCentrality_of_lt_inv (D : Digraph V) {α : ℝ}
    (hα0 : 0 ≤ α) (hρ : 0 < (D.adjMatrix ℝ).realSpectralRadius)
    (hα : α < ((D.adjMatrix ℝ).realSpectralRadius)⁻¹) :
    (1 - α • D.adjMatrix ℝ) *ᵥ katzCentrality D α = 1 :=
  one_sub_smul_adjMatrix_mulVec_katzCentrality D
    (abs_mul_realSpectralRadius_lt_one_of_nonneg_of_lt_inv D hα0 hρ hα)

/-- Uniqueness of the nonnegative-attenuation Katz linear system under `0 ≤ α`,
`0 < (D.adjMatrix ℝ).realSpectralRadius`, and `α < ((D.adjMatrix ℝ).realSpectralRadius)⁻¹`. -/
theorem one_sub_smul_adjMatrix_mulVec_eq_one_iff_of_lt_inv (D : Digraph V) {α : ℝ}
    (hα0 : 0 ≤ α) (hρ : 0 < (D.adjMatrix ℝ).realSpectralRadius)
    (hα : α < ((D.adjMatrix ℝ).realSpectralRadius)⁻¹) {y : V → ℝ} :
    (1 - α • D.adjMatrix ℝ) *ᵥ y = 1 ↔ y = katzCentrality D α :=
  one_sub_smul_adjMatrix_mulVec_eq_one_iff D
    (abs_mul_realSpectralRadius_lt_one_of_nonneg_of_lt_inv D hα0 hρ hα)

private lemma adjMatrix_pow_succ_apply_eq_zero_of_forall_not_adj (D : Digraph V) {i : V}
    (hi : ∀ j : V, ¬ D.Adj i j) (k : ℕ) (j : V) :
    (D.adjMatrix ℝ ^ (k + 1)) i j = 0 := by
  rw [pow_succ', Matrix.mul_apply]
  refine sum_eq_zero fun x _ ↦ ?_
  rw [Digraph.adjMatrix_apply_of_not_adj (hi x), zero_mul]

/-- Positive-attenuation Katz centrality regime: when `0 < α`,
`0 < (D.adjMatrix ℝ).realSpectralRadius`, and `α < ((D.adjMatrix ℝ).realSpectralRadius)⁻¹`, the
Neumann series converges, `katzCentrality D α` is the unique solution of
`(1 - α • D.adjMatrix ℝ) *ᵥ y = 1`, all centrality entries are strictly positive, and
`1 < katzCentrality D α i` holds if and only if vertex `i` has at least one outgoing arc. -/
theorem katzCentrality_of_pos_of_lt_inv (D : Digraph V) {α : ℝ}
    (hα0 : 0 < α) (hρ : 0 < (D.adjMatrix ℝ).realSpectralRadius)
    (hα : α < ((D.adjMatrix ℝ).realSpectralRadius)⁻¹) :
    Summable (fun k : ℕ ↦ α ^ k • (D.adjMatrix ℝ ^ k)) ∧
      (1 - α • D.adjMatrix ℝ) *ᵥ katzCentrality D α = 1 ∧
      (∀ y : V → ℝ, (1 - α • D.adjMatrix ℝ) *ᵥ y = 1 ↔ y = katzCentrality D α) ∧
      (∀ i : V, 0 < katzCentrality D α i) ∧
      (∀ i : V, 1 < katzCentrality D α i ↔ ∃ j : V, D.Adj i j) := by
  have hlt : |α| * (D.adjMatrix ℝ).realSpectralRadius < 1 :=
    abs_mul_realSpectralRadius_lt_one_of_nonneg_of_lt_inv D hα0.le hρ hα
  refine ⟨summable_pow_smul_adjMatrix_pow D hlt,
    one_sub_smul_adjMatrix_mulVec_katzCentrality D hlt,
    fun y ↦ one_sub_smul_adjMatrix_mulVec_eq_one_iff D hlt,
    katzCentrality_apply_pos D hα0.le, fun i ↦ ⟨fun hgt ↦ ?_, fun ⟨j₀, hj₀⟩ ↦ ?_⟩⟩
  · by_contra hno
    push Not at hno
    have hzero : katzCentrality D α i = 1 := by
      rw [katzCentrality_apply]
      simp [adjMatrix_pow_succ_apply_eq_zero_of_forall_not_adj D hno]
    linarith
  · rw [katzCentrality_apply, lt_add_iff_pos_right]
    let g : ℕ → ℝ := fun k ↦ ∑ j : V, α ^ (k + 1) * (D.adjMatrix ℝ ^ (k + 1)) i j
    have hg_sum : Summable g := by
      refine summable_sum fun j _ ↦ ?_
      exact (summable_nat_add_iff 1).mpr (summable_pow_mul_adjMatrix_pow_apply D hlt i j)
    have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ sum_nonneg fun j _ ↦
      mul_nonneg (pow_nonneg hα0.le (k + 1)) (adjMatrix_pow_apply_nonneg D (k + 1) i j)
    have hg0 : 0 < g 0 := by
      have hterm : α ≤ α ^ 1 * (D.adjMatrix ℝ ^ 1) i j₀ := by
        rw [pow_one, pow_one, Digraph.adjMatrix_apply_of_adj hj₀, mul_one]
      have hle : α ^ 1 * (D.adjMatrix ℝ ^ 1) i j₀ ≤ g 0 :=
        Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (pow_nonneg hα0.le 1) (adjMatrix_pow_apply_nonneg D 1 i j))
          (mem_univ j₀)
      exact hα0.trans_le (hterm.trans hle)
    exact hg0.trans_le (hg_sum.le_tsum 0 fun k _ ↦ hg_nn k)

end KatzCentrality

/-! ### Nonbacktracking Walk Counts and Bowen–Lanford Recurrence -/

section BowenLanford

/-- Adjacency-entry characterization of oriented (unreciprocated) digraphs over any nontrivial
`(0, 1)`-carrier: `D.IsOriented` holds if and only if `D.adjMatrix R i j = 1` implies
`D.adjMatrix R j i = 0` for all vertices `i, j`. -/
theorem isOriented_iff_adjMatrix_eq_zero_of_eq_one {V : Type*} (D : Digraph V) (R : Type*)
    [Zero R] [One R] [NeZero (1 : R)] :
    D.IsOriented ↔ ∀ i j : V, D.adjMatrix R i j = 1 → D.adjMatrix R j i = 0 := by
  classical
  refine ⟨fun hD i j hij ↦ ?_, fun h i j hij hji ↦ ?_⟩
  · have hadj : D.Adj i j := by
      by_contra hnot
      rw [Digraph.adjMatrix_apply_of_not_adj hnot] at hij
      exact one_ne_zero hij.symm
    exact Digraph.adjMatrix_apply_of_not_adj (hD hadj)
  · have h1 : D.adjMatrix R i j = 1 := Digraph.adjMatrix_apply_of_adj hij
    have h2 : D.adjMatrix R j i = 1 := Digraph.adjMatrix_apply_of_adj hji
    exact one_ne_zero (h2.symm.trans (h i j h1))

/-- **Bowen–Lanford four-term recurrence** indexed for `2 ≤ k`: on any finite digraph `D` over a
commutative ring `R`,
`P_{k+1} = P_k A + P_{k-1} (1 - Δ) - P_{k-2} (A - S)`. -/
theorem nonbacktrackingWalkMatrix_succ_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    D.nonbacktrackingWalkMatrix R (k + 1) =
      D.nonbacktrackingWalkMatrix R k * D.adjMatrix R +
        D.nonbacktrackingWalkMatrix R (k - 1) * (1 - D.returnDegMatrix R) -
        D.nonbacktrackingWalkMatrix R (k - 2) * (D.adjMatrix R - D.recipAdjMatrix R) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  exact D.nonbacktrackingWalkMatrix_add_three R m

/-- On an oriented (unreciprocated) finite digraph `D`, both `D.returnDegMatrix R` and
`D.recipAdjMatrix R` vanish, and `D.nonbacktrackingWalkMatrix R k` collapses to `D.adjMatrix R ^ k`
for every walk length `k`. -/
theorem nonbacktrackingWalkMatrix_of_isOriented {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) (R : Type*) [Semiring R] :
    D.returnDegMatrix R = 0 ∧ D.recipAdjMatrix R = 0 ∧
      ∀ k : ℕ, D.nonbacktrackingWalkMatrix R k = D.adjMatrix R ^ k :=
  ⟨hD.returnDegMatrix_eq_zero R, hD.recipAdjMatrix_eq_zero R,
    hD.nonbacktrackingWalkMatrix_eq_pow R⟩

end BowenLanford

/-! ### Illustrative 5-Node Digraph and Exact Polynomial Matrix `fig1Q4Matrix` -/

section Fig1Digraph

/-- The illustrative 5-vertex directed graph on `Fin 5` (`0`-indexed for nodes `1, …, 5`) with the
seven directed arcs `0 → 1`, `1 → 2`, `1 → 4`, `2 → 1`, `2 → 3`, `3 → 4`, and `4 → 1`. -/
def fig1Digraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 1)

/-- Definitional unfolding of `BTDW.fig1Digraph`. -/
lemma fig1Digraph_def :
    fig1Digraph =
      ⟨fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨
          (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 1)⟩ := rfl

/-- Adjacency characterization of `BTDW.fig1Digraph`. -/
@[simp, grind =] theorem fig1Digraph_adj (u v : Fin 5) :
    fig1Digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨
        (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := .rfl

/-- Decidable adjacency relation on `BTDW.fig1Digraph`. -/
instance instDecidableRelFig1DigraphAdj : DecidableRel fig1Digraph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig1Digraph_adj u v).symm

/-- The 5-vertex digraph `BTDW.fig1Digraph` has no self-loops. -/
theorem isLoopless_fig1Digraph : fig1Digraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  decide

/-- The 5-vertex digraph `BTDW.fig1Digraph` is not oriented, as `1 ↔ 2` is reciprocated. -/
theorem not_isOriented_fig1Digraph : ¬ fig1Digraph.IsOriented := by
  intro h
  have h12 : fig1Digraph.Adj 1 2 := by decide
  have h21 : fig1Digraph.Adj 2 1 := by decide
  exact h h12 h21

/-- The 5-vertex digraph `BTDW.fig1Digraph` is not symmetric, as `0 → 1` is unreciprocated. -/
theorem not_isSymmetric_fig1Digraph : ¬ fig1Digraph.IsSymmetric := by
  intro h
  have h01 : fig1Digraph.Adj 0 1 := by decide
  have h10 : ¬ fig1Digraph.Adj 1 0 := by decide
  exact h10 (h h01)

/-- The 5-vertex digraph `BTDW.fig1Digraph` has exactly `7` directed arcs. -/
theorem arcCount_fig1Digraph : fig1Digraph.arcCount = 7 := by
  rw [Digraph.arcCount_eq_card_filter]
  decide

/-- The explicit `5 × 5` degree-`3` polynomial matrix recording the length-`4` backtrack-weighted
walk counts of `BTDW.fig1Digraph` in terms of `θ`. -/
def fig1Q4Matrix {R : Type*} [CommRing R] (θ : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => θ + θ ^ 2
    | 0, 4 => 1 + θ + θ ^ 2
    | 1, 1 => 1 + 2 * θ ^ 2 + 2 * θ ^ 3
    | 1, 3 => θ + θ ^ 2
    | 2, 2 => 1 + θ + θ ^ 3
    | 2, 4 => 2 * θ + 2 * θ ^ 2
    | 3, 1 => θ + θ ^ 2
    | 3, 3 => 1
    | 4, 2 => 2 * θ ^ 2
    | 4, 4 => 1 + θ + θ ^ 3
    | _, _ => 0

/-- Definitional unfolding of `BTDW.fig1Q4Matrix`. -/
lemma fig1Q4Matrix_def {R : Type*} [CommRing R] (θ : R) :
    fig1Q4Matrix θ =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 2 => θ + θ ^ 2
        | 0, 4 => 1 + θ + θ ^ 2
        | 1, 1 => 1 + 2 * θ ^ 2 + 2 * θ ^ 3
        | 1, 3 => θ + θ ^ 2
        | 2, 2 => 1 + θ + θ ^ 3
        | 2, 4 => 2 * θ + 2 * θ ^ 2
        | 3, 1 => θ + θ ^ 2
        | 3, 3 => 1
        | 4, 2 => 2 * θ ^ 2
        | 4, 4 => 1 + θ + θ ^ 3
        | _, _ => 0 := rfl

/-- Entrywise evaluation of `BTDW.fig1Q4Matrix`. -/
@[simp, grind =] theorem fig1Q4Matrix_apply {R : Type*} [CommRing R] (θ : R) (i j : Fin 5) :
    fig1Q4Matrix θ i j =
      match i.1, j.1 with
      | 0, 2 => θ + θ ^ 2
      | 0, 4 => 1 + θ + θ ^ 2
      | 1, 1 => 1 + 2 * θ ^ 2 + 2 * θ ^ 3
      | 1, 3 => θ + θ ^ 2
      | 2, 2 => 1 + θ + θ ^ 3
      | 2, 4 => 2 * θ + 2 * θ ^ 2
      | 3, 1 => θ + θ ^ 2
      | 3, 3 => 1
      | 4, 2 => 2 * θ ^ 2
      | 4, 4 => 1 + θ + θ ^ 3
      | _, _ => 0 := rfl

/-- Explicit witnesses for the three distinct walks of length `4` from vertex `0` to vertex `4` in
`BTDW.fig1Digraph`, exhibiting vertex trajectories `[0, 1, 2, 3, 4]`, `[0, 1, 2, 1, 4]`, and
`[0, 1, 4, 1, 4]` with `0`, `1`, and `2` backtracking steps respectively. -/
theorem exists_fig1Digraph_walks_zero_four :
    ∃ w₀ w₁ w₂ : fig1Digraph.WalkOfLength 4 0 4,
      w₀.1.vertices = [0, 1, 2, 3, 4] ∧ w₀.1.backtrackCount = 0 ∧
        w₁.1.vertices = [0, 1, 2, 1, 4] ∧ w₁.1.backtrackCount = 1 ∧
        w₂.1.vertices = [0, 1, 4, 1, 4] ∧ w₂.1.backtrackCount = 2 := by
  let e01 : fig1Digraph.AdjHom 0 1 := ⟨by decide⟩
  let e12 : fig1Digraph.AdjHom 1 2 := ⟨by decide⟩
  let e14 : fig1Digraph.AdjHom 1 4 := ⟨by decide⟩
  let e21 : fig1Digraph.AdjHom 2 1 := ⟨by decide⟩
  let e23 : fig1Digraph.AdjHom 2 3 := ⟨by decide⟩
  let e34 : fig1Digraph.AdjHom 3 4 := ⟨by decide⟩
  let e41 : fig1Digraph.AdjHom 4 1 := ⟨by decide⟩
  let p0 : TauCeti.ArrowWalk fig1Digraph.AdjHom 0 4 :=
    ((((TauCeti.ArrowWalk.nil 0).cons e01).cons e12).cons e23).cons e34
  let p1 : TauCeti.ArrowWalk fig1Digraph.AdjHom 0 4 :=
    ((((TauCeti.ArrowWalk.nil 0).cons e01).cons e12).cons e21).cons e14
  let p2 : TauCeti.ArrowWalk fig1Digraph.AdjHom 0 4 :=
    ((((TauCeti.ArrowWalk.nil 0).cons e01).cons e14).cons e41).cons e14
  refine ⟨⟨p0, rfl⟩, ⟨p1, rfl⟩, ⟨p2, rfl⟩, rfl, ?_, rfl, ?_, rfl, ?_⟩
  · simp [p0, TauCeti.ArrowWalk.backtrackCount_cons_cons]
  · simp [p1, TauCeti.ArrowWalk.backtrackCount_cons_cons]
  · simp [p2, TauCeti.ArrowWalk.backtrackCount_cons_cons]

private def fig1AdjSq {R : Type*} [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1
    | 0, 4 => 1
    | 1, 1 => 2
    | 1, 3 => 1
    | 2, 2 => 1
    | 2, 4 => 2
    | 3, 1 => 1
    | 4, 2 => 1
    | 4, 4 => 1
    | _, _ => 0

private lemma adjMatrix_sq_fig1Digraph {R : Type*} [CommRing R] :
    fig1Digraph.adjMatrix R ^ 2 = fig1AdjSq := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [fig1AdjSq, Digraph.adjMatrix_apply, one_add_one_eq_two]

private def fig1Q2Matrix {R : Type*} [CommRing R] (θ : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1
    | 0, 4 => 1
    | 1, 1 => 2 * θ
    | 1, 3 => 1
    | 2, 2 => θ
    | 2, 4 => 2
    | 3, 1 => 1
    | 4, 2 => 1
    | 4, 4 => θ
    | _, _ => 0

private lemma backtrackWalkMatrix_fig1Digraph_two {R : Type*} [CommRing R] (θ : R) :
    fig1Digraph.backtrackWalkMatrix θ 2 = fig1Q2Matrix θ := by
  rw [fig1Digraph.backtrackWalkMatrix_two θ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Digraph.returnDegMatrix_apply,
    adjMatrix_sq_fig1Digraph]
  fin_cases i <;> fin_cases j <;> simp [fig1AdjSq, fig1Q2Matrix] ; ring

private def fig1Q3Matrix {R : Type*} [CommRing R] (θ : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 2 * θ
    | 0, 3 => 1
    | 1, 2 => θ + θ ^ 2
    | 1, 4 => 1 + θ + θ ^ 2
    | 2, 1 => 1 + θ + θ ^ 2
    | 2, 3 => θ
    | 3, 2 => 1
    | 3, 4 => θ
    | 4, 1 => θ + θ ^ 2
    | 4, 3 => 1
    | _, _ => 0

private lemma backtrackWalkMatrix_fig1Digraph_three {R : Type*} [CommRing R] (θ : R) :
    fig1Digraph.backtrackWalkMatrix θ 3 = fig1Q3Matrix θ := by
  have hrec := fig1Digraph.backtrackWalkMatrix_add_three θ 0
  simp only [zero_add, fig1Digraph.backtrackWalkMatrix_zero θ,
    fig1Digraph.backtrackWalkMatrix_one θ, backtrackWalkMatrix_fig1Digraph_two θ] at hrec
  rw [hrec]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_five, Digraph.returnDegMatrix_apply,
    adjMatrix_sq_fig1Digraph, Digraph.recipAdjMatrix_apply, Digraph.adjMatrix_apply,
    Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [fig1AdjSq, fig1Q2Matrix, fig1Q3Matrix] <;> ring

/-- Exact polynomial matrix evaluation of the length-`4` backtrack-downweighted walk matrix on
`BTDW.fig1Digraph` over any commutative ring `R`:
`fig1Digraph.backtrackWalkMatrix θ 4 = fig1Q4Matrix θ`. -/
theorem backtrackWalkMatrix_fig1Digraph_four {R : Type*} [CommRing R] (θ : R) :
    fig1Digraph.backtrackWalkMatrix θ 4 = fig1Q4Matrix θ := by
  have hrec := fig1Digraph.backtrackWalkMatrix_add_three θ 1
  change fig1Digraph.backtrackWalkMatrix θ 4 = _ at hrec
  simp only [fig1Digraph.backtrackWalkMatrix_one θ, backtrackWalkMatrix_fig1Digraph_two θ,
    backtrackWalkMatrix_fig1Digraph_three θ] at hrec
  rw [hrec]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_five, Digraph.returnDegMatrix_apply,
    adjMatrix_sq_fig1Digraph, Digraph.recipAdjMatrix_apply, Digraph.adjMatrix_apply,
    Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [fig1AdjSq, fig1Q2Matrix, fig1Q3Matrix, fig1Q4Matrix_apply]
    <;> ring

/-- The `(0, 4)`-entry of `fig1Digraph.backtrackWalkMatrix θ 4` (walks of length `4` from node `0`
to node `4`) equals `1 + θ + θ ^ 2`. -/
theorem backtrackWalkMatrix_fig1Digraph_four_zero_four {R : Type*} [CommRing R] (θ : R) :
    fig1Digraph.backtrackWalkMatrix θ 4 0 4 = 1 + θ + θ ^ 2 := by
  rw [backtrackWalkMatrix_fig1Digraph_four θ]
  rfl

end Fig1Digraph

/-! ### Four-Term Right and Left BTDW Recurrences, Boundary Regimes, and Non-Commutativity -/

section BTDWRecurrence

/-- **Four-term right recurrence for backtrack-downweighted walk matrices** indexed for `2 ≤ k`:
for any finite digraph `D` and parameter `θ` in a commutative ring `R`,
`Q_{k+1} = Q_k A + (1 - θ) • (Q_{k-1} ((1 - θ) • 1 - Δ)) - (1 - θ) ^ 2 • (Q_{k-2} (A - S))`. -/
theorem backtrackWalkMatrix_succ_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {R : Type*} [CommRing R] (θ : R) {k : ℕ} (hk : 2 ≤ k) :
    D.backtrackWalkMatrix θ (k + 1) =
      D.backtrackWalkMatrix θ k * D.adjMatrix R +
        (1 - θ) • (D.backtrackWalkMatrix θ (k - 1) *
          ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) -
        (1 - θ) ^ 2 •
          (D.backtrackWalkMatrix θ (k - 2) * (D.adjMatrix R - D.recipAdjMatrix R)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  exact D.backtrackWalkMatrix_add_three θ m

/-- Complete initial-value and `2 ≤ k` four-term right recurrence characterization of
`D.backtrackWalkMatrix θ` over any commutative ring `R`, packaging `Q_0 = 1`, `Q_1 = A`,
`Q_2 = A ^ 2 - (1 - θ) • Δ`, and the order-`3` recurrence for `k ≥ 2`. -/
theorem backtrackWalkMatrix_initial_and_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    D.backtrackWalkMatrix θ 0 = 1 ∧
      D.backtrackWalkMatrix θ 1 = D.adjMatrix R ∧
      D.backtrackWalkMatrix θ 2 = D.adjMatrix R ^ 2 - (1 - θ) • D.returnDegMatrix R ∧
      ∀ ⦃k : ℕ⦄, 2 ≤ k →
        D.backtrackWalkMatrix θ (k + 1) =
          D.backtrackWalkMatrix θ k * D.adjMatrix R +
            (1 - θ) • (D.backtrackWalkMatrix θ (k - 1) *
              ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) -
            (1 - θ) ^ 2 •
              (D.backtrackWalkMatrix θ (k - 2) * (D.adjMatrix R - D.recipAdjMatrix R)) :=
  ⟨D.backtrackWalkMatrix_zero θ, D.backtrackWalkMatrix_one θ, D.backtrackWalkMatrix_two θ,
    fun {_} hk ↦ backtrackWalkMatrix_succ_of_two_le D θ hk⟩

/-- Converse-transpose duality for backtrack-downweighted walk matrices: reversing every arc of `D`
transposes `D.adjMatrix R` and simultaneously transposes `D.backtrackWalkMatrix θ k` for every `k`.
-/
theorem backtrackWalkMatrix_converse_transpose {V : Type*} [Fintype V] (D : Digraph V)
    {R : Type*} [Semiring R] (θ : R) (k : ℕ) :
    D.reverse.adjMatrix R = (D.adjMatrix R)ᵀ ∧
      D.reverse.backtrackWalkMatrix θ k = (D.backtrackWalkMatrix θ k)ᵀ :=
  ⟨(D.adjMatrix_transpose R).symm, D.backtrackWalkMatrix_reverse θ k⟩

/-- **Four-term left recurrence for backtrack-downweighted walk matrices** indexed for `2 ≤ k`:
derived from `BTDW.backtrackWalkMatrix_succ_of_two_le` on `D.reverse` via matrix transposition,
`Q_{k+1} = A Q_k + (1 - θ) • (((1 - θ) • 1 - Δ) Q_{k-1}) - (1 - θ) ^ 2 • ((A - S) Q_{k-2})`. -/
theorem backtrackWalkMatrix_succ_left_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {R : Type*} [CommRing R] (θ : R) {k : ℕ} (hk : 2 ≤ k) :
    D.backtrackWalkMatrix θ (k + 1) =
      D.adjMatrix R * D.backtrackWalkMatrix θ k +
        (1 - θ) • (((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) *
          D.backtrackWalkMatrix θ (k - 1)) -
        (1 - θ) ^ 2 •
          ((D.adjMatrix R - D.recipAdjMatrix R) * D.backtrackWalkMatrix θ (k - 2)) := by
  have h := congrArg Matrix.transpose (backtrackWalkMatrix_succ_of_two_le D.reverse θ hk)
  simpa only [Digraph.backtrackWalkMatrix_reverse, Matrix.transpose_transpose,
    Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_one, Digraph.adjMatrix_transpose, Digraph.reverse_reverse,
    Digraph.returnDegMatrix_reverse, Digraph.returnDegMatrix_transpose,
    Digraph.recipAdjMatrix_reverse, Digraph.recipAdjMatrix_transpose] using h

/-- Specialization at `θ = 0`: `D.backtrackWalkMatrix (0 : R) k` coincides with
`D.nonbacktrackingWalkMatrix R k` for every `k`, and the `2 ≤ k` four-term BTDW recurrence reduces
to the Bowen–Lanford nonbacktracking recurrence. -/
theorem backtrackWalkMatrix_zero_weight_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (R : Type*) [CommRing R] :
    (∀ k : ℕ, D.backtrackWalkMatrix (0 : R) k = D.nonbacktrackingWalkMatrix R k) ∧
      ∀ ⦃k : ℕ⦄, 2 ≤ k →
        D.backtrackWalkMatrix (0 : R) (k + 1) =
          D.nonbacktrackingWalkMatrix R k * D.adjMatrix R +
            D.nonbacktrackingWalkMatrix R (k - 1) * (1 - D.returnDegMatrix R) -
            D.nonbacktrackingWalkMatrix R (k - 2) * (D.adjMatrix R - D.recipAdjMatrix R) := by
  refine ⟨D.backtrackWalkMatrix_zero_weight R, fun {_} hk ↦ ?_⟩
  simpa using backtrackWalkMatrix_succ_of_two_le D (0 : R) hk

/-- Specialization at `θ = 1`: `D.backtrackWalkMatrix (1 : R) k` coincides with the classical walk
matrix `D.adjMatrix R ^ k` for every `k`, and all penalty terms in the `2 ≤ k` recurrence vanish to
recover `A ^ (k + 1) = A ^ k * A`. -/
theorem backtrackWalkMatrix_one_weight_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (R : Type*) [CommRing R] :
    (∀ k : ℕ, D.backtrackWalkMatrix (1 : R) k = D.adjMatrix R ^ k) ∧
      ∀ ⦃k : ℕ⦄, 2 ≤ k →
        D.backtrackWalkMatrix (1 : R) (k + 1) = D.adjMatrix R ^ k * D.adjMatrix R := by
  refine ⟨D.backtrackWalkMatrix_one_weight R, fun {k} hk ↦ ?_⟩
  have hrec := backtrackWalkMatrix_succ_of_two_le D (1 : R) hk
  simpa [sub_self, zero_smul] using hrec

/-- Exact characterization of non-commutativity between `fig1Digraph.backtrackWalkMatrix θ 2` and
`fig1Digraph.adjMatrix ℚ`: the right-recurrence leading summand `Q_2 * A` and the left-recurrence
leading summand `A * Q_2` are distinct if and only if `θ ≠ 1`. -/
theorem fig1Digraph_backtrackWalkMatrix_two_mul_adjMatrix_ne_iff (θ : ℚ) :
    fig1Digraph.backtrackWalkMatrix θ 2 * fig1Digraph.adjMatrix ℚ ≠
      fig1Digraph.adjMatrix ℚ * fig1Digraph.backtrackWalkMatrix θ 2 ↔ θ ≠ 1 := by
  have hleft : (fig1Digraph.backtrackWalkMatrix θ 2 * fig1Digraph.adjMatrix ℚ) 0 1 = 2 := by
    rw [backtrackWalkMatrix_fig1Digraph_two θ, Matrix.mul_apply, Fin.sum_univ_five]
    simp [fig1Q2Matrix, Digraph.adjMatrix_apply, one_add_one_eq_two]
  have hright : (fig1Digraph.adjMatrix ℚ * fig1Digraph.backtrackWalkMatrix θ 2) 0 1 = 2 * θ := by
    rw [backtrackWalkMatrix_fig1Digraph_two θ, Matrix.mul_apply, Fin.sum_univ_five]
    simp [fig1Q2Matrix, Digraph.adjMatrix_apply]
  refine ⟨fun hne hθ ↦ ?_, fun hθ heq ↦ ?_⟩
  · subst hθ
    apply hne
    rw [fig1Digraph.backtrackWalkMatrix_one_weight ℚ 2, ← pow_succ, ← pow_succ']
  · have h01 := congr_fun (congr_fun heq 0) 1
    rw [hleft, hright] at h01
    exact hθ (by linarith)

/-- Whenever `θ ≠ 1` in `ℚ`, `fig1Digraph.backtrackWalkMatrix θ 2` fails to commute with
`fig1Digraph.adjMatrix ℚ`, so the right and left four-term BTDW recurrences have genuinely distinct
individual summands at `k = 2`. -/
theorem fig1Digraph_backtrackWalkMatrix_two_mul_adjMatrix_ne {θ : ℚ} (hθ : θ ≠ 1) :
    fig1Digraph.backtrackWalkMatrix θ 2 * fig1Digraph.adjMatrix ℚ ≠
      fig1Digraph.adjMatrix ℚ * fig1Digraph.backtrackWalkMatrix θ 2 :=
  (fig1Digraph_backtrackWalkMatrix_two_mul_adjMatrix_ne_iff θ).mpr hθ

/-- Concrete non-commuting witness at `θ = 1 / 2` over `ℚ` on `BTDW.fig1Digraph` showing that the
leading summands `Q_2 * A` and `A * Q_2` of the right and left BTDW recurrences do not coincide. -/
theorem fig1Digraph_backtrackWalkMatrix_two_half_not_comm :
    fig1Digraph.backtrackWalkMatrix (1 / 2 : ℚ) 2 * fig1Digraph.adjMatrix ℚ ≠
      fig1Digraph.adjMatrix ℚ * fig1Digraph.backtrackWalkMatrix (1 / 2 : ℚ) 2 :=
  fig1Digraph_backtrackWalkMatrix_two_mul_adjMatrix_ne (by norm_num)

end BTDWRecurrence

end Papers.arxiv_2012_02999
