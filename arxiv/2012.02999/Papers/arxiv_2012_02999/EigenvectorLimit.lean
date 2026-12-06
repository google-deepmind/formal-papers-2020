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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2012_02999.SpectralLimit

import PaperLib.Combinatorics.Analytic.Pringsheim
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Block-Kernel Rank Identity, Boundary Divergence, and Eigenvector Centrality Limit

This module formalizes the second half of Section 6 (lines 1103–1141) of
Francesca Arrigo, Desmond J. Higham, and Vanni Noferini, *A Theory for Backtrack-Downweighted
Walks* (`btdws_arxiv.tex`, `arXiv:2012.02999v1`), covering:

1. **Block-kernel linear equivalence and exact rank identity**:
   `Papers.arxiv_2012_02999.kerBlockEquivKerPoly` establishes the explicit linear equivalence over
   any commutative ring `R` between `ker(1 - r • btdwBlockMatrix D θ)` and
   `ker(btdwPolyMatrix D θ r)` via projection onto the last block `(2, ·)` and companion lifting
   `p ↦ r ^ (2 - p.1.1) * x p.2`. Over any field `K`, rank-nullity yields
   `finrank ker(1 - r • Z) = finrank ker(P(θ, r))` and the exact rank identity
   `rank(1 - r • Z) = 2 * card V + rank(P(θ, r))`, showing that one-dimensionality of the
   eigenspace on a nonempty graph is equivalent to `rank(1 - r • Z) = 3 * card V - 1` (and to
   `rank(P(θ, r)) = card V - 1`).
2. **Refutation of the literal `rank = n - 1` hypothesis and concrete witness**:
   `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix_ne_card_sub_one` proves
   universally on every nonempty finite digraph that `rank(1 - r • Z) ≠ card V - 1` for all `θ, r`.
   On `Digraph.directedCycleTwo` at `θ = 1`, we prove `ρ(Z) = 1`, `btdwRadius = 1`, and
   `rank(1 - ρ(Z)⁻¹ • Z) = 5 = 3 * 2 - 1 ≠ 2 - 1`, refuting the literal condition while witnessing
   all hypotheses of the repaired eigenvector limit theorem on a `[Nontrivial]` vertex type.
3. **Boundary divergence at any finite convergence radius**:
   combining the resolvent identity, Cramer's rule on `btdwPolyMatrix D (C θ) X`, polynomial
   coprime reduction in `ℝ[X]`, and the Vivanti–Pringsheim singularity theorem
   (`PowerSeries.not_exists_analyticAt_radius_of_hasNonnegCoeffs`),
   `Papers.arxiv_2012_02999.tendsto_sum_btdwKatzCentrality_nhdsWithin_lt` proves that
   `∑ i, btdwKatzCentrality D θ α i → +∞` as `α → R⁻` whenever `0 ≤ θ` and
   `btdwRadius D θ = ENNReal.ofReal R`.
4. **Repaired eigenvector centrality limit theorem (Theorem 6.3)**:
   under `0 ≤ θ`, `btdwRadius D θ = ENNReal.ofReal ρ(Z)⁻¹`, and
   `rank(1 - ρ(Z)⁻¹ • Z) = 3 * card V - 1`, compactness of the `ℓ¹` probability simplex yields a
   unique `ρ(Z)`-eigenvector `w` of `Z` whose last block `fun i ↦ w (2, i)` is nonnegative and sums
   to `1`, and proves convergence of `btdwKatzCentrality D θ α` as `α → ρ(Z)⁻¹` from below in `ℓ¹`
   normalization, Euclidean `ℓ²` normalization (`EuclideanSpace ℝ V`), and strict pairwise vertex
   ranking (`w (2, i) < w (2, j) → ∀ᶠ α in 𝓝[<] ρ(Z)⁻¹, x(α)_i < x(α)_j`).

## Main declarations

- `Papers.arxiv_2012_02999.kerBlockEquivKerPoly`,
  `Papers.arxiv_2012_02999.kerBlockEquivKerPoly_apply`,
  `Papers.arxiv_2012_02999.kerBlockEquivKerPoly_symm_apply`,
  `Papers.arxiv_2012_02999.btdwBlockMatrix_mulVec_eq_smul_iff_mem_ker`
- `Papers.arxiv_2012_02999.finrank_ker_one_sub_smul_btdwBlockMatrix`,
  `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix`,
  `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix_eq_three_mul_sub_one_iff`,
  `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix_eq_iff_poly`
- `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix_ne_card_sub_one`,
  `Papers.arxiv_2012_02999.realSpectralRadius_btdwBlockMatrix_directedCycleTwo_one`,
  `Papers.arxiv_2012_02999.btdwRadius_directedCycleTwo_one`,
  `Papers.arxiv_2012_02999.finrank_range_one_sub_btdwBlockMatrix_directedCycleTwo_one`,
  `Papers.arxiv_2012_02999.directedCycleTwo_rank_erratum_witness`
- `Papers.arxiv_2012_02999.tendsto_sum_btdwKatzCentrality_nhdsWithin_lt`
- `Papers.arxiv_2012_02999.existsUnique_simplex_eigenvector_btdwBlockMatrix`,
  `Papers.arxiv_2012_02999.tendsto_l1Normalized_btdwKatzCentrality_of_eigenvector`,
  `Papers.arxiv_2012_02999.existsUnique_eigenvector_and_tendsto_btdwKatzCentrality`,
  `Papers.arxiv_2012_02999.tendsto_l2Normalized_btdwKatzCentrality_of_eigenvector`,
  `Papers.arxiv_2012_02999.eventually_btdwKatzCentrality_lt_of_eigenvector_lt`

## Source correspondence

- `btdws_arxiv.tex`:
  - Section 6 (lines 1103–1141), Theorem 6.3 (lines 1108–1127) and Remark 6.4 (lines 1131–1140):
    `Papers.arxiv_2012_02999.kerBlockEquivKerPoly`,
    `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix`,
    `Papers.arxiv_2012_02999.finrank_range_one_sub_smul_btdwBlockMatrix_ne_card_sub_one`,
    `Papers.arxiv_2012_02999.directedCycleTwo_rank_erratum_witness`,
    `Papers.arxiv_2012_02999.tendsto_sum_btdwKatzCentrality_nhdsWithin_lt`,
    `Papers.arxiv_2012_02999.existsUnique_simplex_eigenvector_btdwBlockMatrix`,
    `Papers.arxiv_2012_02999.tendsto_l1Normalized_btdwKatzCentrality_of_eigenvector`,
    `Papers.arxiv_2012_02999.existsUnique_eigenvector_and_tendsto_btdwKatzCentrality`,
    `Papers.arxiv_2012_02999.tendsto_l2Normalized_btdwKatzCentrality_of_eigenvector`,
    `Papers.arxiv_2012_02999.eventually_btdwKatzCentrality_lt_of_eigenvector_lt`.

## Source clarifications

1. **Ambient dimension typo in the rank hypothesis of Theorem 6.3 (line 1114)**:
   Line 1114 assumes that $I - \rho(Z)^{-1} Z \in \mathbb{R}^{3n \times 3n}$ has rank $n - 1$ in
   order for $Z$ to have a one-dimensional eigenspace at $\rho(Z)$. Because
   $\mathrm{nullity}(I_{3n} - r Z) = \mathrm{nullity}(P(\theta, r))$, the rank satisfies
   $\mathrm{rank}(I_{3n} - r Z) = 2n + \mathrm{rank}(P(\theta, r)) \ge 2n > n - 1$ for every
   nonempty graph ($n \ge 1$), so $\mathrm{rank}(I - \rho(Z)^{-1} Z) = n - 1$ is impossible for
   all $n \ge 1$. One-dimensionality of the eigenspace corresponds instead to
   $\mathrm{rank}(I - \rho(Z)^{-1} Z) = 3n - 1$ (equivalently
   $\mathrm{rank}(P(\theta, \rho(Z)^{-1})) = n - 1$). Theorem 6.3 also implicitly requires
   $\theta \ge 0$ (for walk-weight nonnegativity), $\rho(Z) > 0$ (automatic whenever the radius
   equals `ENNReal.ofReal ρ(Z)⁻¹` since `0 < btdwRadius`), and nonnegative normalization of the
   eigenvector's last $n$ components to fix its scale and orientation.
-/

@[expose] public section

open Filter Finset Function Polynomial
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2012_02999

/-! ### 1. Block-Kernel Linear Equivalence and Exact Rank Identity -/

section BlockKernel
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma ker_block_zero_eq {D : Digraph V} {R : Type*} [CommRing R] {θ r : R}
    {v : Fin 3 × V → R} (hv : (1 - r • btdwBlockMatrix D θ) *ᵥ v = 0) (u : V) :
    v (0, u) = r ^ 2 * v (2, u) := by
  have h0 := congrFun hv (0, u)
  have h1 := congrFun hv (1, u)
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, btdwBlockMatrix_mulVec_zero, btdwBlockMatrix_mulVec_one,
    sub_eq_zero] at h0 h1
  rw [h0, h1, sq, mul_assoc]

private lemma ker_block_one_eq {D : Digraph V} {R : Type*} [CommRing R] {θ r : R}
    {v : Fin 3 × V → R} (hv : (1 - r • btdwBlockMatrix D θ) *ᵥ v = 0) (u : V) :
    v (1, u) = r * v (2, u) := by
  have h1 := congrFun hv (1, u)
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, btdwBlockMatrix_mulVec_one, sub_eq_zero] at h1
  exact h1

private lemma btdwPolyMatrix_mulVec_last_of_ker_block {D : Digraph V} {R : Type*} [CommRing R]
    {θ r : R} {v : Fin 3 × V → R} (hv : (1 - r • btdwBlockMatrix D θ) *ᵥ v = 0) :
    btdwPolyMatrix D θ r *ᵥ (fun u ↦ v (2, u)) = 0 := by
  have hv0 : (fun w ↦ v (0, w)) = r ^ 2 • fun w ↦ v (2, w) := funext (ker_block_zero_eq hv)
  have hv1 : (fun w ↦ v (1, w)) = r • fun w ↦ v (2, w) := funext (ker_block_one_eq hv)
  ext u
  have h2 := congrFun hv (2, u)
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at h2
  rw [btdwBlockMatrix_mulVec_two, hv0, hv1] at h2
  rw [btdwPolyMatrix_def]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at h2 ⊢
  linear_combination h2

private lemma one_sub_smul_btdwBlockMatrix_mulVec_lift {D : Digraph V} {R : Type*} [CommRing R]
    {θ r : R} {x : V → R} (hx : btdwPolyMatrix D θ r *ᵥ x = 0) :
    (1 - r • btdwBlockMatrix D θ) *ᵥ (fun p : Fin 3 × V ↦ r ^ (2 - p.1.1) * x p.2) = 0 := by
  let v : Fin 3 × V → R := fun p ↦ r ^ (2 - p.1.1) * x p.2
  have hv0 : (fun w ↦ v (0, w)) = r ^ 2 • x := by ext w; simp [v]
  have hv1 : (fun w ↦ v (1, w)) = r • x := by ext w; simp [v]
  have hv2 : (fun w ↦ v (2, w)) = x := by ext w; simp [v]
  ext ⟨a, u⟩
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  fin_cases a
  · change v (0, u) - r * (btdwBlockMatrix D θ *ᵥ v) (0, u) = 0
    rw [btdwBlockMatrix_mulVec_zero]; simp [v, sq, mul_assoc]
  · change v (1, u) - r * (btdwBlockMatrix D θ *ᵥ v) (1, u) = 0
    rw [btdwBlockMatrix_mulVec_one]; simp [v]
  · change v (2, u) - r * (btdwBlockMatrix D θ *ᵥ v) (2, u) = 0
    rw [btdwBlockMatrix_mulVec_two, hv0, hv1, hv2]
    have hxu := congrFun hx u
    rw [btdwPolyMatrix_def] at hxu
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, v, Fin.val_two, Nat.sub_self, pow_zero, one_mul] at hxu ⊢
    linear_combination hxu

/-- Linear equivalence over any commutative ring `R` between the kernel of
`1 - r • btdwBlockMatrix D θ` and the kernel of `btdwPolyMatrix D θ r`, given by projecting onto
the last `V`-block `(2, ·)` with inverse `p ↦ r ^ (2 - p.1.1) * x p.2`. -/
noncomputable def kerBlockEquivKerPoly (D : Digraph V) {R : Type*} [CommRing R] (θ r : R) :
    LinearMap.ker (Matrix.toLin' (1 - r • btdwBlockMatrix D θ)) ≃ₗ[R]
      LinearMap.ker (Matrix.toLin' (btdwPolyMatrix D θ r)) where
  toFun v := ⟨fun u ↦ v.1 (2, u), by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact btdwPolyMatrix_mulVec_last_of_ker_block
      (by simpa only [LinearMap.mem_ker, Matrix.toLin'_apply] using v.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨fun p ↦ r ^ (2 - p.1.1) * x.1 p.2, by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact one_sub_smul_btdwBlockMatrix_mulVec_lift
      (by simpa only [LinearMap.mem_ker, Matrix.toLin'_apply] using x.2)⟩
  left_inv v := by
    have hv : (1 - r • btdwBlockMatrix D θ) *ᵥ v.1 = 0 := by
      simpa only [LinearMap.mem_ker, Matrix.toLin'_apply] using v.2
    ext ⟨a, u⟩
    fin_cases a
    · exact (ker_block_zero_eq hv u).symm
    · simpa using (ker_block_one_eq hv u).symm
    · simp
  right_inv x := by
    ext u
    simp

/-- Definitional characterization of `BTDW.kerBlockEquivKerPoly` on coordinates. -/
lemma kerBlockEquivKerPoly_def (D : Digraph V) {R : Type*} [CommRing R] (θ r : R)
    (v : LinearMap.ker (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))) :
    (kerBlockEquivKerPoly D θ r v : V → R) = fun u ↦ v.1 (2, u) := rfl

/-- Coordinatewise evaluation of `BTDW.kerBlockEquivKerPoly`. -/
@[simp, grind =] theorem kerBlockEquivKerPoly_apply (D : Digraph V) {R : Type*} [CommRing R]
    (θ r : R) (v : LinearMap.ker (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))) (u : V) :
    (kerBlockEquivKerPoly D θ r v : V → R) u = v.1 (2, u) := rfl

/-- Coordinatewise evaluation of `(BTDW.kerBlockEquivKerPoly D θ r).symm`. -/
@[simp, grind =] theorem kerBlockEquivKerPoly_symm_apply (D : Digraph V) {R : Type*} [CommRing R]
    (θ r : R) (x : LinearMap.ker (Matrix.toLin' (btdwPolyMatrix D θ r))) (p : Fin 3 × V) :
    ((kerBlockEquivKerPoly D θ r).symm x : Fin 3 × V → R) p = r ^ (2 - p.1.1) * x.1 p.2 := rfl

/-- Over a field `K`, for any nonzero scalar `ρ ≠ 0`, `w` is a `ρ`-eigenvector of
`btdwBlockMatrix D θ` if and only if `w` belongs to `ker(1 - ρ⁻¹ • btdwBlockMatrix D θ)`. -/
theorem btdwBlockMatrix_mulVec_eq_smul_iff_mem_ker (D : Digraph V) {K : Type*} [Field K]
    (θ : K) {ρ : K} (hρ : ρ ≠ 0) (w : Fin 3 × V → K) :
    btdwBlockMatrix D θ *ᵥ w = ρ • w ↔
      w ∈ LinearMap.ker (Matrix.toLin' (1 - ρ⁻¹ • btdwBlockMatrix D θ)) := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, sub_eq_zero]
  constructor
  · intro hw
    rw [hw, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  · intro hw
    have hmul := congrArg (ρ • ·) hw
    rwa [smul_smul, mul_inv_cancel₀ hρ, one_smul, eq_comm] at hmul

/-- Over any field `K`, `1 - r • btdwBlockMatrix D θ` and `btdwPolyMatrix D θ r` have equal
nullity. -/
theorem finrank_ker_one_sub_smul_btdwBlockMatrix (D : Digraph V) {K : Type*} [Field K]
    (θ r : K) :
    Module.finrank K (LinearMap.ker (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))) =
      Module.finrank K (LinearMap.ker (Matrix.toLin' (btdwPolyMatrix D θ r))) :=
  (kerBlockEquivKerPoly D θ r).finrank_eq

/-- **Exact block-companion rank identity**: over any field `K` and for all `θ, r : K`,
`rank(1 - r • btdwBlockMatrix D θ) = 2 * card V + rank(btdwPolyMatrix D θ r)`. -/
theorem finrank_range_one_sub_smul_btdwBlockMatrix (D : Digraph V) {K : Type*} [Field K]
    (θ r : K) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))) =
      2 * Fintype.card V +
        Module.finrank K (LinearMap.range (Matrix.toLin' (btdwPolyMatrix D θ r))) := by
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (btdwPolyMatrix D θ r))
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrn₁
  rw [Module.finrank_pi] at hrn₂
  have hker := finrank_ker_one_sub_smul_btdwBlockMatrix D θ r
  omega

/-- On a nonempty finite vertex set `V` over a field `K`, `1 - r • btdwBlockMatrix D θ` has rank
`3 * card V - 1` if and only if its kernel is one-dimensional. -/
theorem finrank_range_one_sub_smul_btdwBlockMatrix_eq_three_mul_sub_one_iff [Nonempty V]
    (D : Digraph V) {K : Type*} [Field K] (θ r : K) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))) =
        3 * Fintype.card V - 1 ↔
      Module.finrank K (LinearMap.ker (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrn
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- On a nonempty finite vertex set `V` over a field `K`, `1 - r • btdwBlockMatrix D θ` has rank
`3 * card V - 1` if and only if `btdwPolyMatrix D θ r` has rank `card V - 1`. -/
theorem finrank_range_one_sub_smul_btdwBlockMatrix_eq_iff_poly [Nonempty V]
    (D : Digraph V) {K : Type*} [Field K] (θ r : K) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))) =
        3 * Fintype.card V - 1 ↔
      Module.finrank K (LinearMap.range (Matrix.toLin' (btdwPolyMatrix D θ r))) =
        Fintype.card V - 1 := by
  rw [finrank_range_one_sub_smul_btdwBlockMatrix]
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

end BlockKernel

/-! ### 2. Universal and Concrete Refutation of the `rank = n - 1` Hypothesis -/

section RankErratum

/-- **Universal refutation of `rank = n - 1`**: on every nonempty finite digraph `D` over a field
`K`, the rank of `1 - r • btdwBlockMatrix D θ` is at least `2 * card V` and therefore never equals
`card V - 1` for any `θ, r : K`. -/
theorem finrank_range_one_sub_smul_btdwBlockMatrix_ne_card_sub_one {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (D : Digraph V) {K : Type*} [Field K] (θ r : K) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (1 - r • btdwBlockMatrix D θ))) ≠
      Fintype.card V - 1 := by
  rw [finrank_range_one_sub_smul_btdwBlockMatrix]
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- On `Digraph.directedCycleTwo` at `θ = 1`, `btdwBlockMatrix` is row-stochastic and has real
spectral radius `1`. -/
theorem realSpectralRadius_btdwBlockMatrix_directedCycleTwo_one :
    (btdwBlockMatrix Digraph.directedCycleTwo (1 : ℝ)).realSpectralRadius = 1 := by
  let Z := btdwBlockMatrix Digraph.directedCycleTwo (1 : ℝ)
  have hZ_nonneg : ∀ p q : Fin 3 × Fin 2, 0 ≤ Z p q := by
    rintro ⟨a, u⟩ ⟨b, v⟩
    fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;>
      simp [Z, Digraph.adjMatrix_apply, Digraph.directedCycleTwo_adj]
  have hZ_one : Z *ᵥ (fun _ : Fin 3 × Fin 2 ↦ (1 : ℝ)) = (1 : ℝ) • fun _ ↦ 1 := by
    ext ⟨a, u⟩
    fin_cases a
    · simp [Z]
    · simp [Z]
    · change (btdwBlockMatrix Digraph.directedCycleTwo (1 : ℝ) *ᵥ fun _ ↦ 1) (2, u) =
        ((1 : ℝ) • fun _ : Fin 3 × Fin 2 ↦ (1 : ℝ)) (2, u)
      rw [btdwBlockMatrix_mulVec_two]
      fin_cases u <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Digraph.adjMatrix_apply,
          Digraph.directedCycleTwo_adj]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hZ_nonneg (fun _ ↦ zero_lt_one) hZ_one

/-- On `Digraph.directedCycleTwo` at `θ = 1`, the generating-series radius of convergence equals `1`
(matching `ρ(Z)⁻¹`). -/
theorem btdwRadius_directedCycleTwo_one :
    btdwRadius Digraph.directedCycleTwo 1 = 1 := by
  have hge : (1 : ℝ≥0∞) ≤ btdwRadius Digraph.directedCycleTwo 1 := by
    simpa [realSpectralRadius_btdwBlockMatrix_directedCycleTwo_one] using
      inv_ofReal_realSpectralRadius_le_btdwRadius Digraph.directedCycleTwo 1
  refine le_antisymm ?_ hge
  by_contra! hlt
  have hsq : Digraph.directedCycleTwo.adjMatrix ℝ ^ 2 = 1 := by
    ext u v; rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases u <;> fin_cases v <;> simp [Digraph.adjMatrix_apply, Digraph.directedCycleTwo_adj]
  have hsum := (summable_btdw_iff_forall_entry Digraph.directedCycleTwo 1 1).mp
    (summable_btdw_of_lt_btdwRadius (by simpa using hlt)) 0 0
  have hmul2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have ht0 := hsum.tendsto_atTop_zero.comp hmul2
  have hc1 : ((fun k : ℕ ↦
      (1 : ℝ) ^ k * Digraph.directedCycleTwo.backtrackWalkMatrix 1 k 0 0) ∘
      fun m : ℕ ↦ 2 * m) = fun _ ↦ (1 : ℝ) := by
    ext m; dsimp only [Function.comp_apply]
    rw [one_pow, one_mul, Digraph.backtrackWalkMatrix_one_weight, pow_mul, hsq, one_pow,
      Matrix.one_apply_eq]
  rw [hc1] at ht0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht0)

/-- On `Digraph.directedCycleTwo` at `θ = 1`, `1 - ρ(Z)⁻¹ • btdwBlockMatrix` has rank `5`
(`= 3 * 2 - 1`). -/
theorem finrank_range_one_sub_btdwBlockMatrix_directedCycleTwo_one :
    let Z := btdwBlockMatrix Digraph.directedCycleTwo (1 : ℝ)
    Module.finrank ℝ (LinearMap.range (Matrix.toLin' (1 - Z.realSpectralRadius⁻¹ • Z))) = 5 := by
  intro Z
  rw [realSpectralRadius_btdwBlockMatrix_directedCycleTwo_one, inv_one,
    finrank_range_one_sub_smul_btdwBlockMatrix]
  have hker_eq : LinearMap.ker (Matrix.toLin' (btdwPolyMatrix Digraph.directedCycleTwo (1 : ℝ) 1)) =
      Submodule.span ℝ {(1 : Fin 2 → ℝ)} := by
    ext u
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, btdwPolyMatrix_one_left, one_smul,
      Submodule.mem_span_singleton]
    constructor
    · intro hu
      have hu0 := congrFun hu 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Digraph.adjMatrix_apply,
        Digraph.directedCycleTwo_adj] at hu0
      refine ⟨u 0, ?_⟩
      ext i; fin_cases i
      · simp
      · simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; change u 0 = u 1; linarith
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Digraph.adjMatrix_apply,
          Digraph.directedCycleTwo_adj]
  have hone_ne : (1 : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hker_dim : Module.finrank ℝ
      (LinearMap.ker (Matrix.toLin' (btdwPolyMatrix Digraph.directedCycleTwo (1 : ℝ) 1))) = 1 := by
    rw [hker_eq, finrank_span_singleton hone_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' (btdwPolyMatrix Digraph.directedCycleTwo (1 : ℝ) 1))
  rw [Module.finrank_pi, Fintype.card_fin, hker_dim] at hrn
  rw [Fintype.card_fin]; omega

/-- Concrete `[Nontrivial]` witness on `Digraph.directedCycleTwo` (`Fin 2`, `θ = 1`): the spectral
radius bound is sharp (`btdwRadius = ENNReal.ofReal ρ(Z)⁻¹ = 1`), the repaired rank condition
`rank(1 - ρ(Z)⁻¹ • Z) = 3 * card (Fin 2) - 1 = 5` holds, and the literal printed rank condition
`rank(1 - ρ(Z)⁻¹ • Z) = card (Fin 2) - 1 = 1` fails. -/
theorem directedCycleTwo_rank_erratum_witness :
    let D := Digraph.directedCycleTwo
    let Z := btdwBlockMatrix D (1 : ℝ)
    btdwRadius D 1 = ENNReal.ofReal Z.realSpectralRadius⁻¹ ∧
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' (1 - Z.realSpectralRadius⁻¹ • Z))) =
        3 * Fintype.card (Fin 2) - 1 ∧
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' (1 - Z.realSpectralRadius⁻¹ • Z))) ≠
        Fintype.card (Fin 2) - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [btdwRadius_directedCycleTwo_one, realSpectralRadius_btdwBlockMatrix_directedCycleTwo_one]
    simp
  · rw [finrank_range_one_sub_btdwBlockMatrix_directedCycleTwo_one, Fintype.card_fin]
  · rw [finrank_range_one_sub_btdwBlockMatrix_directedCycleTwo_one, Fintype.card_fin]
    decide

end RankErratum

/-! ### 3. Boundary Divergence of Katz Centrality at Any Finite Radius -/

section BoundaryDivergence

private lemma eval_btdwPolyMatrix_X {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (θ x : ℝ) :
    (btdwPolyMatrix D (Polynomial.C θ) Polynomial.X).map (Polynomial.evalRingHom x) =
      btdwPolyMatrix D θ x := by
  rw [map_btdwPolyMatrix]; simp

private lemma det_btdwPolyMatrix_X_ne_zero {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (θ : ℝ) :
    (btdwPolyMatrix D (Polynomial.C θ) Polynomial.X).det ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval 0) h0
  rw [Polynomial.eval_zero] at hev
  have hmap : Polynomial.eval 0 (btdwPolyMatrix D (Polynomial.C θ) Polynomial.X).det =
      (btdwPolyMatrix D θ 0).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      eval_btdwPolyMatrix_X]
  rw [hmap, btdwPolyMatrix_zero_right, Matrix.det_one] at hev
  exact one_ne_zero hev

private lemma eq_zero_of_eval_eq_zero_off_roots {d : ℝ[X]} (hd : d ≠ 0) {R : ℝ}
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ioo 0 R))
    (hoff : ∀ y ∈ Set.Ioo 0 R, d.eval y ≠ 0 → h y = 0) :
    ∀ x ∈ Set.Ioo 0 R, h x = 0 := by
  classical
  intro x hx
  by_contra hx_ne
  have hfin : {y : ℝ | d.eval y = 0}.Finite :=
    d.roots.toFinset.finite_toSet.subset fun y hy ↦ by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hd]; exact hy
  have hcont_at : ContinuousAt h x := hh.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hnhds : {y : ℝ | h y ≠ 0} ∩ Set.Ioo 0 R ∈ 𝓝 x :=
    Filter.inter_mem (hcont_at.eventually_ne hx_ne) (isOpen_Ioo.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let seq : ℕ → ℝ := fun n ↦ x + ε / ((n : ℝ) + 2)
  have hinj : Function.Injective seq := by
    intro m n hmn
    have hdiv : ε / ((m : ℝ) + 2) = ε / ((n : ℝ) + 2) := add_left_cancel hmn
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have heq : (m : ℝ) + 2 = (n : ℝ) + 2 :=
      mul_left_cancel₀ hε.ne' ((div_eq_div_iff hm2.ne' hn2.ne').mp hdiv).symm
    exact Nat.cast_injective (add_right_cancel heq)
  have hpre_fin : (seq ⁻¹' {y : ℝ | d.eval y = 0}).Finite := hfin.preimage hinj.injOn
  obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hpre_fin).nonempty
  have hy_not_root : d.eval (seq n) ≠ 0 := fun hr ↦ hn.2 hr
  have hy_ball : seq n ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
    dsimp only [seq]
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact (div_le_div_of_nonneg_left hε.le zero_lt_two hn2).trans_lt (half_lt_self hε)
  obtain ⟨hy_hne, hy_Ioo⟩ := hball hy_ball
  exact hy_hne (hoff (seq n) hy_Ioo hy_not_root)

private lemma aeval_complex_ofReal (P : ℝ[X]) (y : ℝ) :
    Polynomial.aeval (y : ℂ) P = ((Polynomial.eval y P : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [Polynomial.aeval_monomial]

private lemma nonempty_of_btdwRadius_eq_ofReal {V : Type*} [Fintype V] {D : Digraph V} {θ R : ℝ}
    (hR : btdwRadius D θ = ENNReal.ofReal R) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [btdwRadius_eq_iInf_entry_radius] at hR
    simp only [iInf_of_empty] at hR
    exact (ENNReal.top_ne_ofReal hR).elim
  · exact hNE

/-- **Boundary divergence of backtrack-downweighted Katz centrality**: whenever `0 ≤ θ` and the
generating series has finite radius of convergence `btdwRadius D θ = ENNReal.ofReal R`, the total
Katz centrality `∑ i : V, btdwKatzCentrality D θ α i` diverges to `+∞` as `α → R` from below. -/
theorem tendsto_sum_btdwKatzCentrality_nhdsWithin_lt {V : Type*} [Fintype V] {D : Digraph V}
    {θ R : ℝ} (hθ : 0 ≤ θ) (hR : btdwRadius D θ = ENNReal.ofReal R) :
    Tendsto (fun α : ℝ ↦ ∑ i : V, btdwKatzCentrality D θ α i) (𝓝[<] R) atTop := by
  classical
  have hR_pos : 0 < R := ENNReal.ofReal_pos.mp (hR ▸ btdwRadius_pos D θ)
  have hNE : Nonempty V := nonempty_of_btdwRadius_eq_ofReal hR
  let entrySeries : V → V → PowerSeries ℝ := fun i j ↦
    PowerSeries.mk fun k ↦ D.backtrackWalkMatrix θ k i j
  have hrad_entry : ∀ i j : V, (entrySeries i j).radius =
      (FormalMultilinearSeries.ofScalars ℝ
        (fun k : ℕ ↦ D.backtrackWalkMatrix θ k i j)).radius := fun i j ↦ by
    rw [PowerSeries.radius_eq_radius_ofScalars ℝ (entrySeries i j)]; simp [entrySeries]
  have hiInf : ⨅ p : V × V, (entrySeries p.1 p.2).radius = ENNReal.ofReal R := by
    rw [← hR, btdwRadius_eq_iInf_entry_radius, iInf_prod]
    exact iInf_congr fun i ↦ iInf_congr fun j ↦ hrad_entry i j
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := exists_eq_ciInf_of_finite (f := fun p : V × V ↦
    (entrySeries p.1 p.2).radius)
  let f : PowerSeries ℝ := entrySeries i₀ j₀
  have hf_rad : f.radius = ENNReal.ofReal R := hij₀.trans hiInf
  have hf_nn : PowerSeries.HasNonnegCoeffs f :=
    PowerSeries.hasNonnegCoeffs_mk_iff.mpr fun k ↦ D.backtrackWalkMatrix_apply_nonneg hθ k i₀ j₀
  let pf : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun k ↦ PowerSeries.coeff k f
  have hpf_sum : f.evalAt = pf.sum := funext fun x ↦ PowerSeries.evalAt_eq_ofScalarsSum f x
  have hpf_rad : pf.radius = ENNReal.ofReal R := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℝ f, hf_rad]
  have hf_cont : ContinuousOn f.evalAt (Set.Ioo 0 R) := by
    have han : AnalyticOnNhd ℝ pf.sum (Metric.eball (0 : ℝ) (ENNReal.ofReal R)) :=
      hpf_rad ▸ pf.hasFPowerSeriesOnBall (hpf_rad ▸ ENNReal.ofReal_pos.mpr hR_pos) |>.analyticOnNhd
    rw [hpf_sum]
    refine han.continuousOn.mono fun x hx ↦ ?_
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal hx.1.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hx.2
  have hf_res : ∀ x ∈ Set.Ioo (0 : ℝ) R,
      f.evalAt x = btdwResolvent D θ x i₀ j₀ ∧ 0 ≤ f.evalAt x := by
    intro x hx
    have hx_lt : ENNReal.ofReal |x| < btdwRadius D θ := by
      rw [hR, abs_of_pos hx.1]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hx.2
    have hsum_x := summable_btdw_of_lt_btdwRadius hx_lt
    have heval : f.evalAt x = btdwResolvent D θ x i₀ j₀ := by
      rw [PowerSeries.evalAt_def, btdwResolvent_apply hsum_x]
      exact tsum_congr fun k ↦ by simp [f, entrySeries, mul_comm]
    refine ⟨heval, ?_⟩
    rw [heval, btdwResolvent_apply hsum_x]
    exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hx.1.le k)
      (D.backtrackWalkMatrix_apply_nonneg hθ k i₀ j₀)
  let M_poly : Matrix V V ℝ[X] := btdwPolyMatrix D (Polynomial.C θ) Polynomial.X
  let Q_poly : ℝ[X] := M_poly.det
  let P_poly : ℝ[X] := (1 - Polynomial.C ((1 - θ) ^ 2) * Polynomial.X ^ 2) * M_poly.adjugate i₀ j₀
  have hQ_ne : Q_poly ≠ 0 := det_btdwPolyMatrix_X_ne_zero D θ
  have hcramer : ∀ x ∈ Set.Ioo (0 : ℝ) R, Q_poly.eval x * f.evalAt x = P_poly.eval x := by
    intro x hx
    have hx_lt : ENNReal.ofReal |x| < btdwRadius D θ := by
      rw [hR, abs_of_pos hx.1]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hx.2
    have hres := btdwResolvent_mul_btdwPolyMatrix_of_lt_btdwRadius hx_lt
    have hadj := congrArg (· * (btdwPolyMatrix D θ x).adjugate) hres
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul] at hadj
    have hij := congrArg (fun M ↦ M i₀ j₀) hadj
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    have hQ_ev : Q_poly.eval x = (btdwPolyMatrix D θ x).det := by
      dsimp only [Q_poly, M_poly]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
        eval_btdwPolyMatrix_X]
    have hP_ev : P_poly.eval x =
        (1 - (1 - θ) ^ 2 * x ^ 2) * (btdwPolyMatrix D θ x).adjugate i₀ j₀ := by
      dsimp only [P_poly, M_poly]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      congr 1; rw [← Polynomial.coe_evalRingHom]
      have hm := congrArg (fun M ↦ M i₀ j₀)
        (RingHom.map_adjugate (Polynomial.evalRingHom x)
          (btdwPolyMatrix D (Polynomial.C θ) Polynomial.X))
      simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, eval_btdwPolyMatrix_X] using hm
    rw [hQ_ev, (hf_res x hx).1, hP_ev, hij]
  let d : ℝ[X] := EuclideanDomain.gcd P_poly Q_poly
  have hd_ne : d ≠ 0 := fun hd0 ↦ hQ_ne ((EuclideanDomain.gcd_eq_zero_iff.mp hd0).2)
  obtain ⟨p, hp⟩ := EuclideanDomain.gcd_dvd_left P_poly Q_poly
  obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right P_poly Q_poly
  have hp' : P_poly = d * p := hp
  have hq' : Q_poly = d * q := hq
  let a : ℝ[X] := EuclideanDomain.gcdA P_poly Q_poly
  let b : ℝ[X] := EuclideanDomain.gcdB P_poly Q_poly
  have hcop : p * a + q * b = 1 := by
    have hbz : d = P_poly * a + Q_poly * b := EuclideanDomain.gcd_eq_gcd_ab P_poly Q_poly
    refine mul_left_cancel₀ hd_ne ?_
    calc d * (p * a + q * b)
        = (d * p) * a + (d * q) * b := by ring
      _ = P_poly * a + Q_poly * b := by rw [← hp', ← hq']
      _ = d * 1 := by rw [← hbz, mul_one]
  have hqf_eq : ∀ x ∈ Set.Ioo (0 : ℝ) R, q.eval x * f.evalAt x = p.eval x := by
    have hcont_diff : ContinuousOn (fun y ↦ q.eval y * f.evalAt y - p.eval y) (Set.Ioo 0 R) :=
      (q.continuous.continuousOn.mul hf_cont).sub p.continuous.continuousOn
    have hzero := eq_zero_of_eval_eq_zero_off_roots hd_ne hcont_diff fun y hy hdy ↦ by
      have hc := hcramer y hy
      rw [hp', hq', Polynomial.eval_mul, Polynomial.eval_mul, mul_assoc] at hc
      exact sub_eq_zero.mpr (mul_left_cancel₀ hdy hc)
    exact fun x hx ↦ sub_eq_zero.mp (hzero x hx)
  have hq_nz_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) R, q.eval x ≠ 0 := by
    intro x hx hqx
    have hpx : p.eval x = 0 := by have h1 := hqf_eq x hx; rw [hqx, zero_mul] at h1; exact h1.symm
    have h1 := congrArg (Polynomial.eval x) hcop; simp [hqx, hpx] at h1
  have hdiv_eq : ∀ x ∈ Set.Ioo (0 : ℝ) R, f.evalAt x = p.eval x / q.eval x := fun x hx ↦
    (eq_div_iff (hq_nz_Ioo x hx)).mpr (mul_comm (f.evalAt x) (q.eval x) ▸ hqf_eq x hx)
  have hqR : q.eval R = 0 := by
    by_contra hqR_ne
    have hqR_c : Polynomial.aeval (R : ℂ) q ≠ 0 := by
      rw [aeval_complex_ofReal]; exact Complex.ofReal_ne_zero.mpr hqR_ne
    let g : ℂ → ℂ := fun z ↦ Polynomial.aeval z p / Polynomial.aeval z q
    have hg_an : AnalyticAt ℂ g (R : ℂ) :=
      (analyticAt_id.aeval_polynomial p).div (analyticAt_id.aeval_polynomial q) hqR_c
    have hg_eq : ∀ x ∈ Set.Ioo (0 : ℝ) R, g (x : ℂ) = ((f.evalAt x : ℝ) : ℂ) := fun x hx ↦ by
      dsimp only [g]; rw [aeval_complex_ofReal, aeval_complex_ofReal, hdiv_eq x hx,
        Complex.ofReal_div]
    exact PowerSeries.not_exists_analyticAt_radius_of_hasNonnegCoeffs hR_pos hf_rad
      ⟨g, hg_an, hg_eq⟩
  have hpR_ne : p.eval R ≠ 0 := by
    intro hpR; have h1 := congrArg (Polynomial.eval R) hcop; simp [hpR, hqR] at h1
  have hIoo_mem : Set.Ioo (0 : ℝ) R ∈ 𝓝[<] R := Ioo_mem_nhdsLT hR_pos
  have hq_abs_tend : Tendsto (fun x : ℝ ↦ |q.eval x|) (𝓝[<] R) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [hqR] using (q.continuous.continuousAt (x := R)).tendsto.abs.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [hIoo_mem] with x hx using Set.mem_Ioi.mpr (abs_pos.mpr (hq_nz_Ioo x hx))
  have hinv_tend : Tendsto (fun x : ℝ ↦ |q.eval x|⁻¹) (𝓝[<] R) atTop :=
    tendsto_inv_nhdsGT_zero.comp hq_abs_tend
  have hp_abs_tend : Tendsto (fun x : ℝ ↦ |p.eval x|) (𝓝[<] R) (𝓝 |p.eval R|) :=
    p.continuous.continuousAt.tendsto.abs.mono_left nhdsWithin_le_nhds
  have hrat_tend : Tendsto (fun x : ℝ ↦ |p.eval x| * |q.eval x|⁻¹) (𝓝[<] R) atTop :=
    Filter.Tendsto.pos_mul_atTop (abs_pos.mpr hpR_ne) hp_abs_tend hinv_tend
  refine tendsto_atTop_mono' (𝓝[<] R) ?_ hrat_tend
  filter_upwards [hIoo_mem] with x hx
  have hx_lt : ENNReal.ofReal |x| < btdwRadius D θ := by
    rw [hR, abs_of_pos hx.1]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hx.2
  have hsum_x := summable_btdw_of_lt_btdwRadius hx_lt
  have hfeq : |p.eval x| * |q.eval x|⁻¹ = f.evalAt x := by
    rw [← div_eq_mul_inv, ← abs_div, ← hdiv_eq x hx, abs_of_nonneg (hf_res x hx).2]
  rw [hfeq, (hf_res x hx).1]
  have hkatz_i₀ : btdwResolvent D θ x i₀ j₀ ≤ btdwKatzCentrality D θ x i₀ := by
    rw [btdwKatzCentrality_eq_btdwResolvent_mulVec_one hsum_x, Matrix.mulVec, dotProduct]
    simp only [Pi.one_apply, mul_one]
    refine single_le_sum (fun j _ ↦ ?_) (mem_univ j₀)
    rw [btdwResolvent_apply hsum_x]
    exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hx.1.le k)
      (D.backtrackWalkMatrix_apply_nonneg hθ k i₀ j)
  exact hkatz_i₀.trans (single_le_sum
    (fun i _ ↦ (zero_le_one' ℝ).trans (one_le_btdwKatzCentrality hθ hx.1.le hsum_x i))
    (mem_univ i₀))

end BoundaryDivergence

/-! ### 4. Repaired Eigenvector Centrality Limit Theorem (Theorem 6.3) -/

section EigenvectorLimit

private lemma nhdsLT_real_neBot (r : ℝ) : (𝓝[<] r).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set ℝ) ∈ 𝓝[<] r := by rw [hbot]; exact Filter.mem_bot
  rw [mem_nhdsWithin] at hempty
  obtain ⟨U, hU_open, hrU, hsub⟩ := hempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open r hrU
  have hmem : r - ε / 2 ∈ U ∩ Set.Iio r := by
    refine ⟨hball ?_, Set.mem_Iio.mpr (sub_lt_self r (half_pos hε))⟩
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs,
      show r - ε / 2 - r = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact (hsub hmem).elim

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι] {f : ι → α → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  exact Finset.induction_on univ (by simpa using continuous_const) fun i s his ih ↦ by
    simp_rw [Finset.sum_insert his]; exact (hf i).add ih

private lemma isCompact_simplex_pi (V : Type*) [Fintype V] :
    IsCompact {y : V → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : V, y i = 1} := by
  let box : Set (V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hnn_eq : {y : V → ℝ | ∀ i, 0 ≤ y i} = ⋂ i : V, {y : V → ℝ | 0 ≤ y i} := by ext y; simp
  have hclosed : IsClosed {y : V → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : V, y i = 1} :=
    (hnn_eq ▸ isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_sum_univ fun i ↦ continuous_apply i) continuous_const)
  exact hbox.of_isClosed_subset hclosed fun y hy i _ ↦
    ⟨hy.1 i, (single_le_sum (fun j _ ↦ hy.1 j) (mem_univ i)).trans_eq hy.2⟩

section Decidable
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma continuous_btdwPolyMatrix (D : Digraph V) (θ : ℝ) :
    Continuous fun α : ℝ ↦ btdwPolyMatrix D θ α := by
  change Continuous fun α : ℝ ↦ fun i j : V ↦ btdwPolyMatrix D θ α i j
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun α : ℝ ↦ btdwPolyMatrix D θ α i j) =
      fun α : ℝ ↦ Polynomial.eval α (btdwPolyMatrix D (Polynomial.C θ) Polynomial.X i j) := by
    ext α
    have hm := congrArg (fun M ↦ M i j) (eval_btdwPolyMatrix_X D θ α)
    simpa only [Matrix.map_apply, Polynomial.coe_evalRingHom] using hm.symm
  rw [heq]
  exact (btdwPolyMatrix D (Polynomial.C θ) Polynomial.X i j).continuous

private lemma exists_simplex_ker_and_tendsto {D : Digraph V} {θ : ℝ} (hθ : 0 ≤ θ)
    (hR : btdwRadius D θ = ENNReal.ofReal ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹)
    (hrank : Module.finrank ℝ
        (LinearMap.range
          (Matrix.toLin' (1 - ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹ •
            btdwBlockMatrix D θ))) =
      3 * Fintype.card V - 1) :
    let R := ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹
    ∃ u_star : V → ℝ,
      (btdwPolyMatrix D θ R *ᵥ u_star = 0 ∧
        (∀ i : V, 0 ≤ u_star i) ∧
        (∑ i : V, u_star i = 1) ∧
        Tendsto (fun α : ℝ ↦ (∑ i : V, btdwKatzCentrality D θ α i)⁻¹ • btdwKatzCentrality D θ α)
          (𝓝[<] R) (𝓝 u_star)) ∧
      ∀ y : V → ℝ, btdwPolyMatrix D θ R *ᵥ y = 0 → ∑ i : V, y i = 1 → y = u_star := by
  let Z := btdwBlockMatrix D θ
  let ρ := Z.realSpectralRadius
  let R := ρ⁻¹
  change ∃ u_star : V → ℝ,
    (btdwPolyMatrix D θ R *ᵥ u_star = 0 ∧ (∀ i, 0 ≤ u_star i) ∧ (∑ i, u_star i = 1) ∧
      Tendsto (fun α : ℝ ↦ (∑ i, btdwKatzCentrality D θ α i)⁻¹ • btdwKatzCentrality D θ α)
        (𝓝[<] R) (𝓝 u_star)) ∧
      ∀ y : V → ℝ, btdwPolyMatrix D θ R *ᵥ y = 0 → ∑ i : V, y i = 1 → y = u_star
  have hR_pos : 0 < R := ENNReal.ofReal_pos.mp (hR ▸ btdwRadius_pos D θ)
  have hNE : Nonempty V := nonempty_of_btdwRadius_eq_ofReal hR
  have hker_dim : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (btdwPolyMatrix D θ R))) = 1 := by
    rw [← finrank_ker_one_sub_smul_btdwBlockMatrix D θ R]
    exact (finrank_range_one_sub_smul_btdwBlockMatrix_eq_three_mul_sub_one_iff D θ R).mp hrank
  let Δ : Set (V → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i : V, y i = 1}
  have hΔ_compact : IsCompact Δ := isCompact_simplex_pi V
  let u : ℝ → V → ℝ := fun α ↦ (∑ i : V, btdwKatzCentrality D θ α i)⁻¹ • btdwKatzCentrality D θ α
  have hIoo_mem : Set.Ioo (0 : ℝ) R ∈ 𝓝[<] R := Ioo_mem_nhdsLT hR_pos
  have hu_Ioo : ∀ α ∈ Set.Ioo (0 : ℝ) R, u α ∈ Δ ∧
      btdwPolyMatrix D θ α *ᵥ u α =
        ((∑ i : V, btdwKatzCentrality D θ α i)⁻¹ * (1 - (1 - θ) ^ 2 * α ^ 2)) • 1 := by
    intro α hα
    have hα_lt : ENNReal.ofReal |α| < btdwRadius D θ := by
      rw [hR, abs_of_pos hα.1]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hα.2
    have hsum_α := summable_btdw_of_lt_btdwRadius hα_lt
    have hge1 : ∀ i : V, 1 ≤ btdwKatzCentrality D θ α i :=
      one_le_btdwKatzCentrality hθ hα.1.le hsum_α
    have hsum_pos : 0 < ∑ i : V, btdwKatzCentrality D θ α i :=
      sum_pos (fun i _ ↦ zero_lt_one.trans_le (hge1 i)) univ_nonempty
    refine ⟨⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) ((zero_le_one' ℝ).trans (hge1 i)), ?_⟩,
      ?_⟩
    · simp only [u, Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact inv_mul_cancel₀ hsum_pos.ne'
    · dsimp only [u]; rw [Matrix.mulVec_smul, btdwPolyMatrix_mulVec_btdwKatzCentrality hsum_α,
        smul_smul]
  have hu_mem : ∀ᶠ α in 𝓝[<] R, u α ∈ Δ := by
    filter_upwards [hIoo_mem] with α hα using (hu_Ioo α hα).1
  have hPu_tend : Tendsto (fun α : ℝ ↦ btdwPolyMatrix D θ α *ᵥ u α) (𝓝[<] R) (𝓝 0) := by
    have hinv0 : Tendsto (fun α : ℝ ↦ (∑ i : V, btdwKatzCentrality D θ α i)⁻¹) (𝓝[<] R) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sum_btdwKatzCentrality_nhdsWithin_lt hθ hR)
    have hpoly_c : Tendsto (fun α : ℝ ↦ 1 - (1 - θ) ^ 2 * α ^ 2) (𝓝[<] R)
        (𝓝 (1 - (1 - θ) ^ 2 * R ^ 2)) :=
      ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt
        (x := R)).tendsto.mono_left nhdsWithin_le_nhds
    have hscalar : Tendsto
        (fun α : ℝ ↦ (∑ i : V, btdwKatzCentrality D θ α i)⁻¹ * (1 - (1 - θ) ^ 2 * α ^ 2))
        (𝓝[<] R) (𝓝 0) := by simpa using hinv0.mul hpoly_c
    have hrhs : Tendsto
        (fun α : ℝ ↦
          ((∑ i : V, btdwKatzCentrality D θ α i)⁻¹ * (1 - (1 - θ) ^ 2 * α ^ 2)) • (1 : V → ℝ))
        (𝓝[<] R) (𝓝 0) := by simpa using hscalar.smul_const (1 : V → ℝ)
    exact hrhs.congr' (by filter_upwards [hIoo_mem] with α hα using (hu_Ioo α hα).2.symm)
  have hcl_ker : ∀ y ∈ Δ, MapClusterPt y (𝓝[<] R) u → btdwPolyMatrix D θ R *ᵥ y = 0 := by
    intro y _ hy_cl
    obtain ⟨ψ, hψ_u, hψ_R⟩ := hy_cl.exists_seq_tendsto
    have hP_ψ : Tendsto (fun n ↦ btdwPolyMatrix D θ (ψ n)) atTop (𝓝 (btdwPolyMatrix D θ R)) :=
      (continuous_btdwPolyMatrix D θ).continuousAt.tendsto.comp (hψ_R.mono_right nhdsWithin_le_nhds)
    have hcont_mv : Continuous fun p : Matrix V V ℝ × (V → ℝ) ↦ p.1 *ᵥ p.2 :=
      continuous_pi fun i ↦ continuous_sum_univ fun j ↦
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
          ((continuous_apply j).comp continuous_snd)
    exact tendsto_nhds_unique (hcont_mv.continuousAt.tendsto.comp (hP_ψ.prodMk_nhds hψ_u))
      (hPu_tend.comp hψ_R)
  have hneBot : (Filter.map u (𝓝[<] R)).NeBot := Filter.map_neBot (hf := nhdsLT_real_neBot R)
  obtain ⟨u_star, hu_star_Δ, hu_star_cl⟩ :=
    @hΔ_compact (Filter.map u (𝓝[<] R)) hneBot (le_principal_iff.mpr (mem_map.mpr hu_mem))
  have hu_star_ker : btdwPolyMatrix D θ R *ᵥ u_star = 0 := hcl_ker u_star hu_star_Δ hu_star_cl
  have huniq_ker : ∀ y : V → ℝ, btdwPolyMatrix D θ R *ᵥ y = 0 → ∑ i : V, y i = 1 → y = u_star := by
    intro y hy_ker hy_sum
    obtain ⟨v₀, -, hv₀_span⟩ := (_root_.finrank_eq_one_iff' (K := ℝ)).mp hker_dim
    obtain ⟨c₀, hc₀⟩ := hv₀_span ⟨u_star, by rwa [LinearMap.mem_ker, Matrix.toLin'_apply]⟩
    obtain ⟨c₁, hc₁⟩ := hv₀_span ⟨y, by rwa [LinearMap.mem_ker, Matrix.toLin'_apply]⟩
    have hc₀_val : c₀ • v₀.1 = u_star := congrArg Subtype.val hc₀
    have hc₁_val : c₁ • v₀.1 = y := congrArg Subtype.val hc₁
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hc₀_val
      have hsum := hu_star_Δ.2; rw [← hc₀_val] at hsum; simp at hsum
    have hy_smul : y = (c₁ / c₀) • u_star := by
      rw [← hc₁_val, ← hc₀_val, smul_smul, div_mul_cancel₀ _ hc₀_ne]
    have hsum_y : ∑ i : V, y i = c₁ / c₀ := by
      rw [hy_smul]; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hu_star_Δ.2, mul_one]
    rw [hy_smul, hsum_y.symm.trans hy_sum, one_smul]
  have hu_tend : Tendsto u (𝓝[<] R) (𝓝 u_star) :=
    hΔ_compact.tendsto_nhds_of_unique_mapClusterPt hu_mem fun y hy_Δ hy_cl ↦
      huniq_ker y (hcl_ker y hy_Δ hy_cl) hy_Δ.2
  exact ⟨u_star, ⟨hu_star_ker, hu_star_Δ.1, hu_star_Δ.2, hu_tend⟩, huniq_ker⟩

/-- **Unique simplex-normalized dominant eigenvector**: when `0 ≤ θ`, the convergence radius equals
`ENNReal.ofReal ρ(Z)⁻¹`, and `rank(1 - ρ(Z)⁻¹ • Z) = 3 * card V - 1`, there exists a unique
`ρ(Z)`-eigenvector `w` of `btdwBlockMatrix D θ` whose last block `fun i ↦ w (2, i)` is nonnegative
and has `ℓ¹` sum `1`. -/
theorem existsUnique_simplex_eigenvector_btdwBlockMatrix {D : Digraph V} {θ : ℝ} (hθ : 0 ≤ θ)
    (hR : btdwRadius D θ = ENNReal.ofReal ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹)
    (hrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (1 - ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹ • btdwBlockMatrix D θ))) =
      3 * Fintype.card V - 1) :
    ∃! w : Fin 3 × V → ℝ,
      btdwBlockMatrix D θ *ᵥ w = (btdwBlockMatrix D θ).realSpectralRadius • w ∧
        (∀ i : V, 0 ≤ w (2, i)) ∧ ∑ i : V, w (2, i) = 1 := by
  let Z := btdwBlockMatrix D θ
  let ρ := Z.realSpectralRadius
  let R := ρ⁻¹
  have hρ_ne : ρ ≠ 0 := (inv_pos.mp (ENNReal.ofReal_pos.mp (hR ▸ btdwRadius_pos D θ))).ne'
  obtain ⟨u_star, ⟨hu_ker, hu_nn, hu_sum, -⟩, hu_uniq⟩ := exists_simplex_ker_and_tendsto hθ hR hrank
  let u_sub : LinearMap.ker (Matrix.toLin' (btdwPolyMatrix D θ R)) :=
    ⟨u_star, by rwa [LinearMap.mem_ker, Matrix.toLin'_apply]⟩
  let w_star : Fin 3 × V → ℝ := ((kerBlockEquivKerPoly D θ R).symm u_sub).1
  have hw_eig : Z *ᵥ w_star = ρ • w_star :=
    (btdwBlockMatrix_mulVec_eq_smul_iff_mem_ker D θ hρ_ne w_star).mpr
      ((kerBlockEquivKerPoly D θ R).symm u_sub).2
  have hw_last : ∀ i : V, w_star (2, i) = u_star i := fun i ↦ by simp [w_star, u_sub]
  refine ⟨w_star, ⟨hw_eig, fun i ↦ (hw_last i).symm ▸ hu_nn i, by simp [hw_last, hu_sum]⟩, ?_⟩
  rintro w ⟨hw_e, -, hw_s⟩
  let w_sub : LinearMap.ker (Matrix.toLin' (1 - R • Z)) :=
    ⟨w, (btdwBlockMatrix_mulVec_eq_smul_iff_mem_ker D θ hρ_ne w).mp hw_e⟩
  have hw2_ker : btdwPolyMatrix D θ R *ᵥ (fun i ↦ w (2, i)) = 0 := by
    simpa only [LinearMap.mem_ker, Matrix.toLin'_apply, kerBlockEquivKerPoly_def] using
      (kerBlockEquivKerPoly D θ R w_sub).2
  have hsub_eq : kerBlockEquivKerPoly D θ R w_sub = u_sub :=
    Subtype.ext (hu_uniq (fun i ↦ w (2, i)) hw2_ker hw_s)
  exact congrArg Subtype.val ((kerBlockEquivKerPoly D θ R).eq_symm_apply.mpr hsub_eq)

/-- **Eigenvector centrality limit (`ℓ¹`-normalized)**: under `0 ≤ θ`,
`btdwRadius D θ = ENNReal.ofReal ρ(Z)⁻¹`, and `rank(1 - ρ(Z)⁻¹ • Z) = 3 * card V - 1`, for any
`ρ(Z)`-eigenvector `w` of `btdwBlockMatrix D θ` whose last block sums to `1`, the `ℓ¹`-normalized
Katz centrality `(∑ i, btdwKatzCentrality D θ α i)⁻¹ • btdwKatzCentrality D θ α` converges to
`fun i ↦ w (2, i)` as `α → ρ(Z)⁻¹` from below. -/
theorem tendsto_l1Normalized_btdwKatzCentrality_of_eigenvector {D : Digraph V} {θ : ℝ}
    (hθ : 0 ≤ θ)
    (hR : btdwRadius D θ = ENNReal.ofReal ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹)
    (hrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (1 - ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹ • btdwBlockMatrix D θ))) =
      3 * Fintype.card V - 1) {w : Fin 3 × V → ℝ}
    (hw : btdwBlockMatrix D θ *ᵥ w = (btdwBlockMatrix D θ).realSpectralRadius • w)
    (hw_sum : ∑ i : V, w (2, i) = 1) :
    Tendsto (fun α : ℝ ↦ (∑ i : V, btdwKatzCentrality D θ α i)⁻¹ • btdwKatzCentrality D θ α)
      (𝓝[<] ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹) (𝓝 fun i ↦ w (2, i)) := by
  let Z := btdwBlockMatrix D θ
  let ρ := Z.realSpectralRadius
  let R := ρ⁻¹
  have hρ_ne : ρ ≠ 0 := (inv_pos.mp (ENNReal.ofReal_pos.mp (hR ▸ btdwRadius_pos D θ))).ne'
  obtain ⟨u_star, ⟨-, -, -, hu_tend⟩, hu_uniq⟩ := exists_simplex_ker_and_tendsto hθ hR hrank
  have hw_k : w ∈ LinearMap.ker (Matrix.toLin' (1 - R • Z)) :=
    (btdwBlockMatrix_mulVec_eq_smul_iff_mem_ker D θ hρ_ne w).mp hw
  have hw2_ker : btdwPolyMatrix D θ R *ᵥ (fun i ↦ w (2, i)) = 0 := by
    simpa only [LinearMap.mem_ker, Matrix.toLin'_apply, kerBlockEquivKerPoly_def] using
      (kerBlockEquivKerPoly D θ R ⟨w, hw_k⟩).2
  rwa [hu_uniq (fun i ↦ w (2, i)) hw2_ker hw_sum]

/-- **Combined existence, uniqueness, and `ℓ¹` eigenvector centrality limit**: under `0 ≤ θ`,
`btdwRadius D θ = ENNReal.ofReal ρ(Z)⁻¹`, and `rank(1 - ρ(Z)⁻¹ • Z) = 3 * card V - 1`, there exists
a unique `ρ(Z)`-eigenvector `w` of `btdwBlockMatrix D θ` whose last block lies in the `ℓ¹` unit
simplex, and `(∑ i, btdwKatzCentrality D θ α i)⁻¹ • btdwKatzCentrality D θ α` converges to
`fun i ↦ w (2, i)` as `α → ρ(Z)⁻¹` from below. -/
theorem existsUnique_eigenvector_and_tendsto_btdwKatzCentrality {D : Digraph V} {θ : ℝ}
    (hθ : 0 ≤ θ)
    (hR : btdwRadius D θ = ENNReal.ofReal ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹)
    (hrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (1 - ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹ • btdwBlockMatrix D θ))) =
      3 * Fintype.card V - 1) :
    ∃! w : Fin 3 × V → ℝ,
      btdwBlockMatrix D θ *ᵥ w = (btdwBlockMatrix D θ).realSpectralRadius • w ∧
        (∀ i : V, 0 ≤ w (2, i)) ∧ (∑ i : V, w (2, i) = 1) ∧
        Tendsto (fun α : ℝ ↦ (∑ i : V, btdwKatzCentrality D θ α i)⁻¹ • btdwKatzCentrality D θ α)
          (𝓝[<] ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹) (𝓝 fun i ↦ w (2, i)) := by
  obtain ⟨w_star, ⟨hw_eig, hw_nn, hw_sum⟩, hw_uniq⟩ :=
    existsUnique_simplex_eigenvector_btdwBlockMatrix hθ hR hrank
  refine ⟨w_star, ⟨hw_eig, hw_nn, hw_sum,
    tendsto_l1Normalized_btdwKatzCentrality_of_eigenvector hθ hR hrank hw_eig hw_sum⟩, ?_⟩
  rintro w ⟨hw_e, hw_n, hw_s, -⟩
  exact hw_uniq w ⟨hw_e, hw_n, hw_s⟩

/-- **Euclidean `ℓ²`-normalized eigenvector centrality limit**: under `0 ≤ θ`,
`btdwRadius D θ = ENNReal.ofReal ρ(Z)⁻¹`, and `rank(1 - ρ(Z)⁻¹ • Z) = 3 * card V - 1`, for any
`ρ(Z)`-eigenvector `w` of `btdwBlockMatrix D θ` with `0 < ∑ i, w (2, i)`, the Euclidean
`ℓ²`-normalized Katz centrality vector in `EuclideanSpace ℝ V` converges as `α → ρ(Z)⁻¹` from below
to the Euclidean `ℓ²`-normalized last block of `w`. -/
theorem tendsto_l2Normalized_btdwKatzCentrality_of_eigenvector {D : Digraph V} {θ : ℝ}
    (hθ : 0 ≤ θ)
    (hR : btdwRadius D θ = ENNReal.ofReal ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹)
    (hrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (1 - ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹ • btdwBlockMatrix D θ))) =
      3 * Fintype.card V - 1) {w : Fin 3 × V → ℝ}
    (hw : btdwBlockMatrix D θ *ᵥ w = (btdwBlockMatrix D θ).realSpectralRadius • w)
    (hw_pos : 0 < ∑ i : V, w (2, i)) :
    Tendsto
      (fun α : ℝ ↦
        ‖WithLp.toLp 2 (btdwKatzCentrality D θ α)‖⁻¹ • WithLp.toLp 2 (btdwKatzCentrality D θ α))
      (𝓝[<] ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹)
      (𝓝 (‖WithLp.toLp 2 (fun i ↦ w (2, i))‖⁻¹ • WithLp.toLp 2 (fun i ↦ w (2, i)))) := by
  let Z := btdwBlockMatrix D θ
  let ρ := Z.realSpectralRadius
  let R := ρ⁻¹
  have hR_pos : 0 < R := ENNReal.ofReal_pos.mp (hR ▸ btdwRadius_pos D θ)
  have hNE : Nonempty V := nonempty_of_btdwRadius_eq_ofReal hR
  let c : ℝ := ∑ i : V, w (2, i)
  let w₁ : Fin 3 × V → ℝ := c⁻¹ • w
  have hw₁_eig : Z *ᵥ w₁ = ρ • w₁ := by
    dsimp only [w₁]; rw [Matrix.mulVec_smul, hw, smul_comm]
  have hw₁_sum : ∑ i : V, w₁ (2, i) = 1 := by
    simp only [w₁, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hw_pos.ne'
  have hl1 := tendsto_l1Normalized_btdwKatzCentrality_of_eigenvector hθ hR hrank hw₁_eig hw₁_sum
  let u : ℝ → V → ℝ := fun α ↦ (∑ i : V, btdwKatzCentrality D θ α i)⁻¹ • btdwKatzCentrality D θ α
  let w₁_last : EuclideanSpace ℝ V := WithLp.toLp 2 (fun i ↦ w₁ (2, i))
  have hw₁_ne : w₁_last ≠ 0 := by
    intro h0
    have hfun : (fun i : V ↦ w₁ (2, i)) = 0 := (WithLp.toLp_eq_zero 2).mp h0
    have hzero : ∀ i : V, w₁ (2, i) = 0 := congrFun hfun
    simp [hzero] at hw₁_sum
  have hLp : Tendsto (fun α : ℝ ↦ WithLp.toLp 2 (u α)) (𝓝[<] R) (𝓝 w₁_last) :=
    (PiLp.continuous_toLp 2 fun _ : V ↦ ℝ).continuousAt.tendsto.comp hl1
  have hnorm_tend : Tendsto
      (fun α : ℝ ↦ ‖WithLp.toLp 2 (u α)‖⁻¹ • WithLp.toLp 2 (u α))
      (𝓝[<] R) (𝓝 (‖w₁_last‖⁻¹ • w₁_last)) :=
    (hLp.norm.inv₀ (norm_ne_zero_iff.mpr hw₁_ne)).smul hLp
  have hrhs_eq : ‖w₁_last‖⁻¹ • w₁_last =
      ‖WithLp.toLp 2 (fun i ↦ w (2, i))‖⁻¹ • WithLp.toLp 2 (fun i ↦ w (2, i)) := by
    have hlp_smul : w₁_last = c⁻¹ • WithLp.toLp 2 (fun i ↦ w (2, i)) := rfl
    rw [hlp_smul, norm_smul_of_nonneg (inv_nonneg.mpr hw_pos.le), mul_inv_rev, smul_smul,
      mul_assoc, inv_mul_cancel₀ (inv_ne_zero hw_pos.ne'), mul_one]
  rw [hrhs_eq] at hnorm_tend
  refine hnorm_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hR_pos] with α hα
  have hα_lt : ENNReal.ofReal |α| < btdwRadius D θ := by
    rw [hR, abs_of_pos hα.1]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hα.2
  have hsum_α := summable_btdw_of_lt_btdwRadius hα_lt
  have hs_pos : 0 < ∑ i : V, btdwKatzCentrality D θ α i :=
    sum_pos (fun i _ ↦ zero_lt_one.trans_le (one_le_btdwKatzCentrality hθ hα.1.le hsum_α i))
      univ_nonempty
  have hlp_u : WithLp.toLp 2 (u α) =
      (∑ i : V, btdwKatzCentrality D θ α i)⁻¹ • WithLp.toLp 2 (btdwKatzCentrality D θ α) := rfl
  rw [hlp_u, norm_smul_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ (inv_ne_zero hs_pos.ne'), mul_one]

/-- **Strict pairwise vertex-ranking convergence**: under `0 ≤ θ`,
`btdwRadius D θ = ENNReal.ofReal ρ(Z)⁻¹`, and `rank(1 - ρ(Z)⁻¹ • Z) = 3 * card V - 1`, for any
`ρ(Z)`-eigenvector `w` of `btdwBlockMatrix D θ` whose last block is entrywise nonnegative, if
`w (2, i) < w (2, j)` then `btdwKatzCentrality D θ α i < btdwKatzCentrality D θ α j` eventually as
`α → ρ(Z)⁻¹` from below. -/
theorem eventually_btdwKatzCentrality_lt_of_eigenvector_lt {D : Digraph V} {θ : ℝ}
    (hθ : 0 ≤ θ)
    (hR : btdwRadius D θ = ENNReal.ofReal ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹)
    (hrank : Module.finrank ℝ
        (LinearMap.range
          (Matrix.toLin' (1 - ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹ •
            btdwBlockMatrix D θ))) =
      3 * Fintype.card V - 1)
    {w : Fin 3 × V → ℝ}
    (hw : btdwBlockMatrix D θ *ᵥ w = (btdwBlockMatrix D θ).realSpectralRadius • w)
    (hw_nn : ∀ k : V, 0 ≤ w (2, k)) {i j : V} (hij : w (2, i) < w (2, j)) :
    ∀ᶠ α in 𝓝[<] ((btdwBlockMatrix D θ).realSpectralRadius)⁻¹,
      btdwKatzCentrality D θ α i < btdwKatzCentrality D θ α j := by
  let Z := btdwBlockMatrix D θ
  let ρ := Z.realSpectralRadius
  let R := ρ⁻¹
  have hR_pos : 0 < R := ENNReal.ofReal_pos.mp (hR ▸ btdwRadius_pos D θ)
  have hNE : Nonempty V := nonempty_of_btdwRadius_eq_ofReal hR
  let c : ℝ := ∑ k : V, w (2, k)
  have hc_pos : 0 < c := by
    have hwj_pos : 0 < w (2, j) := (hw_nn i).trans_lt hij
    exact hwj_pos.trans_le (single_le_sum (fun k _ ↦ hw_nn k) (mem_univ j))
  let w₁ : Fin 3 × V → ℝ := c⁻¹ • w
  have hw₁_eig : Z *ᵥ w₁ = ρ • w₁ := by
    dsimp only [w₁]; rw [Matrix.mulVec_smul, hw, smul_comm]
  have hw₁_sum : ∑ k : V, w₁ (2, k) = 1 := by
    simp only [w₁, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hc_pos.ne'
  have hl1 := tendsto_l1Normalized_btdwKatzCentrality_of_eigenvector hθ hR hrank hw₁_eig hw₁_sum
  have hti : Tendsto
      (fun α : ℝ ↦ (∑ k : V, btdwKatzCentrality D θ α k)⁻¹ * btdwKatzCentrality D θ α i)
      (𝓝[<] R) (𝓝 (w₁ (2, i))) :=
    tendsto_pi_nhds.mp hl1 i
  have htj : Tendsto
      (fun α : ℝ ↦ (∑ k : V, btdwKatzCentrality D θ α k)⁻¹ * btdwKatzCentrality D θ α j)
      (𝓝[<] R) (𝓝 (w₁ (2, j))) :=
    tendsto_pi_nhds.mp hl1 j
  have hw₁_lt : w₁ (2, i) < w₁ (2, j) :=
    mul_lt_mul_of_pos_left hij (inv_pos.mpr hc_pos)
  filter_upwards [hti.eventually_lt htj hw₁_lt, Ioo_mem_nhdsLT hR_pos] with α hlt hα
  have hα_lt : ENNReal.ofReal |α| < btdwRadius D θ := by
    rw [hR, abs_of_pos hα.1]; exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hα.2
  have hsum_α := summable_btdw_of_lt_btdwRadius hα_lt
  have hs_pos : 0 < ∑ k : V, btdwKatzCentrality D θ α k :=
    sum_pos (fun k _ ↦ zero_lt_one.trans_le (one_le_btdwKatzCentrality hθ hα.1.le hsum_α k))
      univ_nonempty
  have hmul := mul_lt_mul_of_pos_left hlt hs_pos
  rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul,
    ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul

end Decidable
end EigenvectorLimit

end Papers.arxiv_2012_02999
