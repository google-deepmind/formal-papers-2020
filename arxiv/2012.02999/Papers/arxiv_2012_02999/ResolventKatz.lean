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
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Topology.Instances.Matrix

/-!
# Backtrack-Downweighted Walk Resolvent, Katz Centrality, and Localization

This module formalizes the generating-function resolvent, radius of convergence, Katz centrality
linear system, nonbacktracking specialization and sign-erratum counterexample, and inverse
participation ratio localization theory for backtrack-downweighted walks on finite directed graphs
from Francesca Arrigo, Desmond J. Higham, and Vanni Noferini,
*A Theory for Backtrack-Downweighted Walks* (`btdws_arxiv.tex`,
`arXiv:2012.02999v1`), built on `PaperLib.Combinatorics.Digraph.BacktrackWalk`:

1. **Resolvent polynomial matrix and generating function**:
   `Papers.arxiv_2012_02999.btdwPolyMatrix` defines the cubic matrix polynomial
   $P(\theta, \alpha) = I - \alpha A - (1 - \theta)\alpha^2((1 - \theta)I - D)
   + (1 - \theta)^2\alpha^3(A - S)$ over any commutative ring, with specializations at $\alpha = 0$,
   $\theta = 1$, and $\theta = 0$, converse-transpose duality, ring-homomorphism functoriality, and
   reductions on symmetric, oriented, and simple-graph digraphs.
   `Papers.arxiv_2012_02999.btdwResolvent` defines the real matrix power series
   $\Psi(\theta, \alpha) = \sum_{k=0}^\infty \alpha^k Q_k(D; \theta)$.
2. **Formal power series radius of convergence and $\theta$-antitonicity**:
   `Papers.arxiv_2012_02999.btdwPowerSeries` and `Papers.arxiv_2012_02999.btdwRadius` package the
   generating function as a formal multilinear series under the entrywise supremum norm,
   establishing summability inside the open disk, upper bounds from summability, characterization
   as the infimum of the entrywise scalar power-series radii, universal positivity
   `0 < btdwRadius D θ`, and $\theta$-antitonicity `btdwRadius D θ₂ ≤ btdwRadius D θ₁` for
   $0 \le \theta_1 \le \theta_2$.
3. **Four-term resolvent identity and invertibility**:
   `Papers.arxiv_2012_02999.sum_range_btdw_mul_btdwPolyMatrix` proves the exact finite-horizon
   polynomial telescoping law over any commutative ring, and
   `Papers.arxiv_2012_02999.btdwResolvent_mul_btdwPolyMatrix` and
   `Papers.arxiv_2012_02999.btdwPolyMatrix_mul_btdwResolvent` establish both right and left
   resolvent identities $\Psi(\theta, \alpha) P(\theta, \alpha) = P(\theta, \alpha) \Psi(\theta,
   \alpha)
   = (1 - (1 - \theta)^2\alpha^2) I$ for arbitrary finite digraphs (permitting self-loops) and
   arbitrary real parameters $\theta, \alpha$ whenever the generating series converges, yielding
   nonsingularity and explicit inverse formulas when $1 - (1 - \theta)^2\alpha^2 \ne 0$.
4. **Backtrack-downweighted Katz centrality and nonbacktracking erratum witness**:
   `Papers.arxiv_2012_02999.btdwKatzCentrality` formalizes the node centrality vector, relates it
   to `btdwResolvent D θ α *ᵥ 1`, proves its linear system and uniqueness characterization,
   derives the repaired $\theta = 0$ nonbacktracking Katz equation, and refutes the printed
   $-\alpha^3(A-S)$ sign typo on the loopless two-vertex single-arc digraph
   `Papers.arxiv_2012_02999.singleEdgeFin2`.
5. **Inverse participation ratio and localization**:
   `Papers.arxiv_2012_02999.inverseParticipationRatio` and
   `Papers.arxiv_2012_02999.IsLocalizedSequence` formalize the fourth-moment localization
   functional $S(v) = \sum_i v_i^4$, proving the sharp bounds $1/|V| \le S(v) \le 1$ on
   $\ell^2$-unit vectors with basis and uniform attainment witnesses, together with concrete
   localized and delocalized unit-vector sequences `Papers.arxiv_2012_02999.basisSeq` and
   `Papers.arxiv_2012_02999.unifSeq` on `Fin (k + 2)`.

## Main declarations

- `Papers.arxiv_2012_02999.btdwPolyMatrix`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_zero_right`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_one_left`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_zero_left`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_reverse`,
  `Papers.arxiv_2012_02999.map_btdwPolyMatrix`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_of_isSymmetric`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_of_isOriented`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_toDigraph`
- `Papers.arxiv_2012_02999.btdwResolvent`,
  `Papers.arxiv_2012_02999.summable_btdw_iff_forall_entry`,
  `Papers.arxiv_2012_02999.btdwResolvent_apply`,
  `Papers.arxiv_2012_02999.btdwResolvent_zero`,
  `Papers.arxiv_2012_02999.btdwResolvent_reverse`
- `Papers.arxiv_2012_02999.btdwPowerSeries`, `Papers.arxiv_2012_02999.btdwRadius`,
  `Papers.arxiv_2012_02999.btdwRadius_pos`,
  `Papers.arxiv_2012_02999.summable_btdw_of_lt_btdwRadius`,
  `Papers.arxiv_2012_02999.le_btdwRadius_of_summable`,
  `Papers.arxiv_2012_02999.btdwRadius_eq_iInf_entry_radius`,
  `Papers.arxiv_2012_02999.le_btdwRadius_iff_forall_lt_summable_entry`,
  `Papers.arxiv_2012_02999.btdwRadius_anti`,
  `Papers.arxiv_2012_02999.btdwRadius_bounds_of_mem_Icc`
- `Papers.arxiv_2012_02999.sum_range_btdw_mul_btdwPolyMatrix`,
  `Papers.arxiv_2012_02999.btdwResolvent_mul_btdwPolyMatrix`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_mul_btdwResolvent`,
  `Papers.arxiv_2012_02999.isUnit_btdwPolyMatrix_of_summable`,
  `Papers.arxiv_2012_02999.btdwResolvent_eq_smul_inv`
- `Papers.arxiv_2012_02999.btdwKatzCentrality`,
  `Papers.arxiv_2012_02999.btdwKatzCentrality_eq_btdwResolvent_mulVec_one`,
  `Papers.arxiv_2012_02999.one_add_mul_outDegree_le_btdwKatzCentrality`,
  `Papers.arxiv_2012_02999.one_le_btdwKatzCentrality`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_btdwKatzCentrality`,
  `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_eq_iff`
- `Papers.arxiv_2012_02999.btdwPolyMatrix_zero_left_mulVec_btdwKatzCentrality`,
  `Papers.arxiv_2012_02999.singleEdgeFin2`,
  `Papers.arxiv_2012_02999.isLoopless_singleEdgeFin2`,
  `Papers.arxiv_2012_02999.summable_singleEdgeFin2_zero_half`,
  `Papers.arxiv_2012_02999.singleEdgeFin2_printed_eq_neg_cube_ne`,
  `Papers.arxiv_2012_02999.btdwRadius_directedCycleTwo_one_lt_zero`
- `Papers.arxiv_2012_02999.inverseParticipationRatio`,
  `Papers.arxiv_2012_02999.inverseParticipationRatio_le_one`,
  `Papers.arxiv_2012_02999.card_inv_le_inverseParticipationRatio`,
  `Papers.arxiv_2012_02999.inverseParticipationRatio_single_one`,
  `Papers.arxiv_2012_02999.inverseParticipationRatio_uniformUnitVec`,
  `Papers.arxiv_2012_02999.IsLocalizedSequence`, `Papers.arxiv_2012_02999.basisSeq`,
  `Papers.arxiv_2012_02999.isLocalizedSequence_basisSeq`, `Papers.arxiv_2012_02999.unifSeq`,
  `Papers.arxiv_2012_02999.tendsto_inverseParticipationRatio_unifSeq`,
  `Papers.arxiv_2012_02999.not_isLocalizedSequence_unifSeq`

## Source correspondence

- `btdws_arxiv.tex`:
  - Eqs. (1)–(2): `Papers.arxiv_2012_02999.btdwKatzCentrality_one_left_apply`,
    `Papers.arxiv_2012_02999.one_sub_adjMatrix_mulVec_btdwKatzCentrality_one`.
  - Eqs. (4)–(5): `Papers.arxiv_2012_02999.btdwKatzCentrality_zero_left_apply`,
    `Papers.arxiv_2012_02999.btdwPolyMatrix_zero_left_mulVec_btdwKatzCentrality`,
    `Papers.arxiv_2012_02999.singleEdgeFin2`,
    `Papers.arxiv_2012_02999.isLoopless_singleEdgeFin2`,
    `Papers.arxiv_2012_02999.summable_singleEdgeFin2_zero_half`,
    `Papers.arxiv_2012_02999.singleEdgeFin2_printed_eq_neg_cube_ne`.
  - Section 4, Eq. (15): `Papers.arxiv_2012_02999.btdwPolyMatrix`,
    `Papers.arxiv_2012_02999.btdwResolvent`,
    `Papers.arxiv_2012_02999.btdwPowerSeries`, `Papers.arxiv_2012_02999.btdwRadius`,
    `Papers.arxiv_2012_02999.summable_btdw_of_lt_btdwRadius`,
    `Papers.arxiv_2012_02999.le_btdwRadius_of_summable`,
    `Papers.arxiv_2012_02999.btdwRadius_eq_iInf_entry_radius`,
    `Papers.arxiv_2012_02999.btdwRadius_anti`,
    `Papers.arxiv_2012_02999.btdwRadius_bounds_of_mem_Icc`,
    `Papers.arxiv_2012_02999.btdwRadius_directedCycleTwo_one_lt_zero`.
  - Theorem 4.1: `Papers.arxiv_2012_02999.sum_range_btdw_mul_btdwPolyMatrix`,
    `Papers.arxiv_2012_02999.btdwResolvent_mul_btdwPolyMatrix`,
    `Papers.arxiv_2012_02999.btdwPolyMatrix_mul_btdwResolvent`,
    `Papers.arxiv_2012_02999.isUnit_btdwPolyMatrix_of_summable`,
    `Papers.arxiv_2012_02999.btdwResolvent_eq_smul_inv`,
    `Papers.arxiv_2012_02999.btdwResolvent_mul_btdwPolyMatrix_of_lt_btdwRadius`,
    `Papers.arxiv_2012_02999.btdwPolyMatrix_mul_btdwResolvent_of_lt_btdwRadius`,
    `Papers.arxiv_2012_02999.isUnit_btdwPolyMatrix_of_lt_btdwRadius`,
    `Papers.arxiv_2012_02999.btdwResolvent_eq_smul_inv_of_lt_btdwRadius`.
  - Corollary 4.2, Eqs. (16)–(17): `Papers.arxiv_2012_02999.btdwKatzCentrality`,
    `Papers.arxiv_2012_02999.btdwKatzCentrality_eq_btdwResolvent_mulVec_one`,
    `Papers.arxiv_2012_02999.one_le_btdwKatzCentrality`,
    `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_btdwKatzCentrality`,
    `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_eq_iff`,
    `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_btdwKatzCentrality_of_lt_btdwRadius`,
    `Papers.arxiv_2012_02999.btdwPolyMatrix_mulVec_eq_iff_of_lt_btdwRadius`.
  - Section 8 (lines 1467–1480): `Papers.arxiv_2012_02999.inverseParticipationRatio`,
    `Papers.arxiv_2012_02999.inverseParticipationRatio_nonneg`,
    `Papers.arxiv_2012_02999.inverseParticipationRatio_le_one`,
    `Papers.arxiv_2012_02999.card_inv_le_inverseParticipationRatio`,
    `Papers.arxiv_2012_02999.inverseParticipationRatio_single_one`,
    `Papers.arxiv_2012_02999.inverseParticipationRatio_uniformUnitVec`,
    `Papers.arxiv_2012_02999.IsLocalizedSequence`,
    `Papers.arxiv_2012_02999.not_isLocalizedSequence_of_tendsto_zero`,
    `Papers.arxiv_2012_02999.basisSeq`, `Papers.arxiv_2012_02999.isLocalizedSequence_basisSeq`,
    `Papers.arxiv_2012_02999.unifSeq`,
    `Papers.arxiv_2012_02999.tendsto_inverseParticipationRatio_unifSeq`,
    `Papers.arxiv_2012_02999.not_isLocalizedSequence_unifSeq`.

## Source clarifications

1. **Sign discrepancy in background Eq. (5) (line 381)**:
   Line 381 states $(I - \alpha A + \alpha^2(D - I) - \alpha^3(A - S))\mathbf{x}
   = (1 - \alpha^2)\mathbf{1}$ for $\theta = 0$ nonbacktracking Katz centrality, with a minus sign
   on $\alpha^3(A - S)$ contradicting the general formula of Corollary 4.2 (Eq. (17))
   at $\mu = 1 - 0 = 1$, which has $+\alpha^3(A - S)$. Repaired in
   `Papers.arxiv_2012_02999.btdwPolyMatrix_zero_left_mulVec_btdwKatzCentrality` and refuted on
   the loopless two-vertex single-arc digraph `Papers.arxiv_2012_02999.singleEdgeFin2` at
   $\alpha = 1/2$ in `Papers.arxiv_2012_02999.singleEdgeFin2_printed_eq_neg_cube_ne`.
2. **Unnecessary $\alpha \ge 0$ and looplessness hypotheses in Theorem 4.1 (line 676) and
   non-invertible boundary in Corollary 4.2 (lines 755–756)**:
   The resolvent identities hold for arbitrary finite digraphs (allowing self-loops) and arbitrary
   $\theta, \alpha \in \mathbb{R}$ whenever $\sum_k \alpha^k Q_k(D; \theta)$ is summable. Moreover,
   line 756 cites Theorem 7.1 instead of Theorem 4.1 and writes
   $\Psi(A)^{-1}\mathbf{x} = \mathbf{1}$, which requires $1 - (1 - \theta)^2\alpha^2 \ne 0$; left
   multiplication of $\mathbf{x} = \Psi(A)\mathbf{1}$ by `btdwPolyMatrix D θ α` proves Eq. (17)
   unconditionally even when $1 - (1 - \theta)^2\alpha^2 = 0$.
3. **Reversed bound order in Section 4 (lines 768–770) and localization notation in Section 8
   (lines 1479, 1492)**:
   Lines 768–770 state that the radius of convergence for $0 < \theta < 1$ is "bounded above and
   below by the corresponding radius of convergence when $\theta = 1$ and $\theta = 0$,
   respectively", swapping "above" and "below": entrywise walk-count monotonicity implies
   `btdwRadius D 1 ≤ btdwRadius D θ ≤ btdwRadius D 0`
   (`Papers.arxiv_2012_02999.btdwRadius_bounds_of_mem_Icc`), with strict inequality
   `btdwRadius Digraph.directedCycleTwo 1 < btdwRadius Digraph.directedCycleTwo 0`
   proved in `Papers.arxiv_2012_02999.btdwRadius_directedCycleTwo_one_lt_zero`. Line 1492 writes
   $\theta = 0$ for standard Katz ($\theta = 1$), and line 1479 writes "$S(n) = O(1)$" for
   localization where every unit vector already satisfies $S(v) \le 1$;
   `Papers.arxiv_2012_02999.IsLocalizedSequence` formalizes the intended eventual positive lower
   bound $\exists c > 0,\; \forall^\infty k,\; c \le S(v_k)$.
-/

@[expose] public section

open Filter Finset Function
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2012_02999

/-! ### 1. Resolvent Polynomial Matrix and Generating Series -/

section MapHelpers
variable {V : Type*}

private lemma map_adjMatrix (D : Digraph V) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (D.adjMatrix R).map f = D.adjMatrix S := by
  classical
  ext u v
  simp only [Matrix.map_apply, Digraph.adjMatrix_apply]
  split_ifs <;> simp

private lemma map_recipAdjMatrix (D : Digraph V) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (D.recipAdjMatrix R).map f = D.recipAdjMatrix S := by
  classical
  ext u v
  simp only [Matrix.map_apply, Digraph.recipAdjMatrix_apply]
  split_ifs <;> simp

private lemma map_returnDegMatrix [Fintype V] (D : Digraph V) {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) : (D.returnDegMatrix R).map f = D.returnDegMatrix S := by
  ext u v
  rw [Matrix.map_apply]
  by_cases huv : u = v
  · subst huv
    rw [Digraph.returnDegMatrix_diag_eq_outDegree_inf_reverse,
      Digraph.returnDegMatrix_diag_eq_outDegree_inf_reverse, map_natCast]
  · rw [D.returnDegMatrix_apply_of_ne _ huv, D.returnDegMatrix_apply_of_ne _ huv, map_zero]

end MapHelpers

section PolyMatrix
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cubic resolvent polynomial matrix
`1 - α • A - ((1 - θ) * α ^ 2) • ((1 - θ) • 1 - Δ) + ((1 - θ) ^ 2 * α ^ 3) • (A - S)`
associated with backtrack-downweighted walks of downweighting parameter `θ` and attenuation `α`
on a finite digraph `D` over a commutative ring `R`. -/
noncomputable def btdwPolyMatrix (D : Digraph V) {R : Type*} [CommRing R] (θ α : R) :
    Matrix V V R :=
  1 - α • D.adjMatrix R -
    ((1 - θ) * α ^ 2) • ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) +
    ((1 - θ) ^ 2 * α ^ 3) • (D.adjMatrix R - D.recipAdjMatrix R)

/-- Definitional unfolding of `BTDW.btdwPolyMatrix`. -/
lemma btdwPolyMatrix_def (D : Digraph V) {R : Type*} [CommRing R] (θ α : R) :
    btdwPolyMatrix D θ α =
      1 - α • D.adjMatrix R -
        ((1 - θ) * α ^ 2) • ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) +
        ((1 - θ) ^ 2 * α ^ 3) • (D.adjMatrix R - D.recipAdjMatrix R) := rfl

/-- At attenuation `α = 0`, `btdwPolyMatrix D θ 0` reduces to the identity matrix. -/
@[simp] theorem btdwPolyMatrix_zero_right (D : Digraph V) {R : Type*} [CommRing R] (θ : R) :
    btdwPolyMatrix D θ (0 : R) = 1 := by
  simp [btdwPolyMatrix_def]

/-- At downweighting `θ = 1`, `btdwPolyMatrix D 1 α` reduces to the classical Katz matrix
`1 - α • D.adjMatrix R`. -/
@[simp] theorem btdwPolyMatrix_one_left (D : Digraph V) {R : Type*} [CommRing R] (α : R) :
    btdwPolyMatrix D (1 : R) α = 1 - α • D.adjMatrix R := by
  simp [btdwPolyMatrix_def]

/-- At downweighting `θ = 0`, `btdwPolyMatrix D 0 α` specializes to the nonbacktracking cubic
matrix polynomial `1 - α • A - α ^ 2 • (1 - Δ) + α ^ 3 • (A - S)`. -/
theorem btdwPolyMatrix_zero_left (D : Digraph V) {R : Type*} [CommRing R] (α : R) :
    btdwPolyMatrix D (0 : R) α =
      1 - α • D.adjMatrix R - α ^ 2 • (1 - D.returnDegMatrix R) +
        α ^ 3 • (D.adjMatrix R - D.recipAdjMatrix R) := by
  simp [btdwPolyMatrix_def]

/-- Converse-transpose duality: on `D.reverse`, `btdwPolyMatrix` is the transpose of
`btdwPolyMatrix D θ α`. -/
@[simp] theorem btdwPolyMatrix_reverse (D : Digraph V) {R : Type*} [CommRing R] (θ α : R) :
    btdwPolyMatrix D.reverse θ α = (btdwPolyMatrix D θ α)ᵀ := by
  rw [btdwPolyMatrix_def, btdwPolyMatrix_def]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Digraph.adjMatrix_transpose,
    Digraph.returnDegMatrix_reverse, Digraph.returnDegMatrix_transpose,
    Digraph.recipAdjMatrix_reverse, Digraph.recipAdjMatrix_transpose]

/-- Ring homomorphisms commute entrywise with `BTDW.btdwPolyMatrix`. -/
theorem map_btdwPolyMatrix (D : Digraph V) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (θ α : R) :
    (btdwPolyMatrix D θ α).map f = btdwPolyMatrix D (f θ) (f α) := by
  ext u v
  have h1 : f ((1 : Matrix V V R) u v) = (1 : Matrix V V S) u v := by
    simp only [Matrix.one_apply]; split_ifs <;> simp
  have hA : f (D.adjMatrix R u v) = D.adjMatrix S u v := by
    simpa only [Matrix.map_apply] using congrArg (fun M ↦ M u v) (map_adjMatrix D f)
  have hD : f (D.returnDegMatrix R u v) = D.returnDegMatrix S u v := by
    simpa only [Matrix.map_apply] using congrArg (fun M ↦ M u v) (map_returnDegMatrix D f)
  have hS : f (D.recipAdjMatrix R u v) = D.recipAdjMatrix S u v := by
    simpa only [Matrix.map_apply] using congrArg (fun M ↦ M u v) (map_recipAdjMatrix D f)
  simp only [btdwPolyMatrix_def, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, map_pow, map_one, h1, hA, hD, hS]

/-- On a symmetric digraph `D`, the cubic asymmetry term vanishes and `btdwPolyMatrix` reduces to a
quadratic polynomial in `α`. -/
theorem btdwPolyMatrix_of_isSymmetric {D : Digraph V} (h : D.IsSymmetric) {R : Type*} [CommRing R]
    (θ α : R) :
    btdwPolyMatrix D θ α =
      1 - α • D.adjMatrix R -
        ((1 - θ) * α ^ 2) • ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R) := by
  rw [btdwPolyMatrix_def, h.recipAdjMatrix_eq_adjMatrix]
  simp

/-- On an oriented digraph `D`, `btdwPolyMatrix D θ α` factors as
`(1 - (1 - θ) ^ 2 * α ^ 2) • (1 - α • D.adjMatrix R)`. -/
theorem btdwPolyMatrix_of_isOriented {D : Digraph V} (h : D.IsOriented) {R : Type*} [CommRing R]
    (θ α : R) :
    btdwPolyMatrix D θ α = (1 - (1 - θ) ^ 2 * α ^ 2) • (1 - α • D.adjMatrix R) := by
  ext u v
  simp only [btdwPolyMatrix_def, h.returnDegMatrix_eq_zero, h.recipAdjMatrix_eq_zero, sub_zero,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- On the bidirected digraph `G.toDigraph` of a simple graph `G`, `btdwPolyMatrix` reduces to the
quadratic deformed-Laplacian polynomial
`1 - α • G.adjMatrix R - ((1 - θ) * α ^ 2) • ((1 - θ) • 1 - diagonal degree)`. -/
theorem btdwPolyMatrix_toDigraph (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [CommRing R]
    (θ α : R) :
    btdwPolyMatrix G.toDigraph θ α =
      1 - α • G.adjMatrix R -
        ((1 - θ) * α ^ 2) •
          ((1 - θ) • (1 : Matrix V V R) - Matrix.diagonal fun u ↦ (G.degree u : R)) := by
  rw [btdwPolyMatrix_of_isSymmetric G.isSymmetric_toDigraph, G.adjMatrix_toDigraph R,
    Digraph.returnDegMatrix_toDigraph G R]

end PolyMatrix

section ResolventDef
variable {V : Type*} [Fintype V]

/-- The backtrack-downweighted walk generating-function (resolvent) matrix
`∑' k : ℕ, α ^ k • D.backtrackWalkMatrix θ k` over `ℝ`. -/
noncomputable def btdwResolvent (D : Digraph V) (θ α : ℝ) : Matrix V V ℝ :=
  ∑' k : ℕ, α ^ k • D.backtrackWalkMatrix θ k

/-- Definitional unfolding of `BTDW.btdwResolvent`. -/
lemma btdwResolvent_def (D : Digraph V) (θ α : ℝ) :
    btdwResolvent D θ α = ∑' k : ℕ, α ^ k • D.backtrackWalkMatrix θ k := rfl

/-- The matrix series `fun k ↦ α ^ k • D.backtrackWalkMatrix θ k` is summable in `Matrix V V ℝ`
if and only if every `(i, j)` scalar entry series `fun k ↦ α ^ k * D.backtrackWalkMatrix θ k i j`
is summable in `ℝ`. -/
theorem summable_btdw_iff_forall_entry (D : Digraph V) (θ α : ℝ) :
    Summable (fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) ↔
      ∀ i j : V, Summable fun k : ℕ ↦ α ^ k * D.backtrackWalkMatrix θ k i j := by
  change Summable (fun k : ℕ ↦ (fun i j : V ↦ α ^ k * D.backtrackWalkMatrix θ k i j)) ↔ _
  rw [Pi.summable]
  exact forall_congr' fun _ ↦ Pi.summable

/-- Entrywise evaluation of `BTDW.btdwResolvent` when the matrix power series is summable. -/
theorem btdwResolvent_apply {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) (i j : V) :
    btdwResolvent D θ α i j = ∑' k : ℕ, α ^ k * D.backtrackWalkMatrix θ k i j := by
  have hs : HasSum (fun k : ℕ ↦ (fun u v : V ↦ α ^ k * D.backtrackWalkMatrix θ k u v))
      (btdwResolvent D θ α) := hsum.hasSum
  exact ((Pi.hasSum.mp (Pi.hasSum.mp hs i)) j).tsum_eq.symm

/-- At attenuation `α = 0`, `btdwResolvent D θ 0` evaluates to the identity matrix. -/
@[simp] theorem btdwResolvent_zero [DecidableEq V] (D : Digraph V) (θ : ℝ) :
    btdwResolvent D θ 0 = 1 := by
  rw [btdwResolvent_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Converse-transpose duality: `btdwResolvent D.reverse θ α` equals `(btdwResolvent D θ α)ᵀ`. -/
@[simp] theorem btdwResolvent_reverse (D : Digraph V) (θ α : ℝ) :
    btdwResolvent D.reverse θ α = (btdwResolvent D θ α)ᵀ := by
  rw [btdwResolvent_def, btdwResolvent_def, Matrix.transpose_tsum]
  exact tsum_congr fun k ↦ by simp

end ResolventDef

/-! ### 2. Formal Power Series Radius of Convergence and $\theta$-Antitonicity -/

section Radius
variable {V : Type*} [Fintype V]

/-- The formal multilinear power series `∑ k, α ^ k • Q_k(D; θ)` with coefficients in `V → V → ℝ`
equipped with the entrywise supremum norm. -/
noncomputable def btdwPowerSeries (D : Digraph V) (θ : ℝ) :
    FormalMultilinearSeries ℝ ℝ (V → V → ℝ) :=
  fun k ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
    (fun i j : V ↦ D.backtrackWalkMatrix θ k i j)

/-- Definitional unfolding of `BTDW.btdwPowerSeries`. -/
lemma btdwPowerSeries_def (D : Digraph V) (θ : ℝ) :
    btdwPowerSeries D θ =
      fun k ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
        (fun i j : V ↦ D.backtrackWalkMatrix θ k i j) := rfl

/-- The `k`-th coefficient of `btdwPowerSeries D θ` is the matrix `D.backtrackWalkMatrix θ k`. -/
@[simp] theorem coeff_btdwPowerSeries (D : Digraph V) (θ : ℝ) (k : ℕ) :
    (btdwPowerSeries D θ).coeff k = fun i j : V ↦ D.backtrackWalkMatrix θ k i j := by
  change (∏ _ : Fin k, (1 : ℝ)) • (fun i j : V ↦ D.backtrackWalkMatrix θ k i j) = _
  rw [Finset.prod_const_one, one_smul]

/-- The operator norm of `btdwPowerSeries D θ k` equals the entrywise supremum norm of
`D.backtrackWalkMatrix θ k`. -/
theorem norm_btdwPowerSeries (D : Digraph V) (θ : ℝ) (k : ℕ) :
    ‖btdwPowerSeries D θ k‖ = ‖fun i j : V ↦ D.backtrackWalkMatrix θ k i j‖ := by
  rw [btdwPowerSeries_def, ContinuousMultilinearMap.norm_mkPiRing]

/-- The radius of convergence in `ℝ≥0∞` of the backtrack-downweighted walk generating series
`∑ k, α ^ k • D.backtrackWalkMatrix θ k`. -/
noncomputable def btdwRadius (D : Digraph V) (θ : ℝ) : ℝ≥0∞ :=
  (btdwPowerSeries D θ).radius

/-- Definitional unfolding of `BTDW.btdwRadius`. -/
lemma btdwRadius_def (D : Digraph V) (θ : ℝ) :
    btdwRadius D θ = (btdwPowerSeries D θ).radius := rfl

private lemma radius_le_of_norm_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {p₁ : FormalMultilinearSeries ℝ ℝ E₁}
    {p₂ : FormalMultilinearSeries ℝ ℝ E₂} (h : ∀ k : ℕ, ‖p₁ k‖ ≤ ‖p₂ k‖) :
    p₂.radius ≤ p₁.radius := by
  refine iSup_le fun r ↦ iSup_le fun C ↦ iSup_le fun hC ↦ p₁.le_radius_of_bound C fun k ↦ ?_
  exact (mul_le_mul_of_nonneg_right (h k) (pow_nonneg r.coe_nonneg k)).trans (hC k)

private lemma coe_nnnorm_real (α : ℝ) : (‖α‖₊ : ℝ≥0∞) = ENNReal.ofReal |α| := by
  rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg α)]
  congr 1

private lemma summable_pi_iff_forall_entry (D : Digraph V) (θ α : ℝ) :
    Summable (fun k : ℕ ↦ α ^ k • (fun i j : V ↦ D.backtrackWalkMatrix θ k i j)) ↔
      ∀ i j : V, Summable fun k : ℕ ↦ α ^ k * D.backtrackWalkMatrix θ k i j := by
  rw [Pi.summable]
  exact forall_congr' fun _ ↦ Pi.summable

/-- Whenever `ENNReal.ofReal |α| < btdwRadius D θ`, the backtrack-downweighted walk series
`fun k ↦ α ^ k • D.backtrackWalkMatrix θ k` is summable. -/
theorem summable_btdw_of_lt_btdwRadius {D : Digraph V} {θ α : ℝ}
    (hα : ENNReal.ofReal |α| < btdwRadius D θ) :
    Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k := by
  have hmem : α ∈ Metric.eball (0 : ℝ) (btdwPowerSeries D θ).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, coe_nnnorm_real]
    exact hα
  have hs := (btdwPowerSeries D θ).summable hmem
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, coeff_btdwPowerSeries] at hs
  exact (summable_btdw_iff_forall_entry D θ α).mpr ((summable_pi_iff_forall_entry D θ α).mp hs)

/-- Whenever `fun k ↦ α ^ k • D.backtrackWalkMatrix θ k` is summable, `ENNReal.ofReal |α|` is at
most `btdwRadius D θ`. -/
theorem le_btdwRadius_of_summable {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    ENNReal.ofReal |α| ≤ btdwRadius D θ := by
  rw [← coe_nnnorm_real, btdwRadius_def]
  have hs : Summable fun k : ℕ ↦ α ^ k • (fun i j : V ↦ D.backtrackWalkMatrix θ k i j) :=
    (summable_pi_iff_forall_entry D θ α).mpr ((summable_btdw_iff_forall_entry D θ α).mp hsum)
  have ht0 := hs.tendsto_atTop_zero.norm
  have htn : Tendsto (fun k : ℕ ↦ ‖btdwPowerSeries D θ k‖ * (‖α‖₊ : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [norm_zero, norm_smul, norm_pow, Real.norm_eq_abs, norm_btdwPowerSeries,
      coe_nnNorm, mul_comm (|α| ^ _)] using ht0
  exact (btdwPowerSeries D θ).le_radius_of_tendsto htn

private lemma norm_ofScalars_real (c : ℕ → ℝ) (k : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℝ c k‖ = ‖c k‖ := by
  rw [FormalMultilinearSeries.norm_apply_eq_norm_coef (p := FormalMultilinearSeries.ofScalars ℝ c),
    FormalMultilinearSeries.coeff_ofScalars]

/-- Characterization of `btdwRadius D θ` as the infimum of the convergence radii of the scalar
entry power series `FormalMultilinearSeries.ofScalars ℝ (fun k ↦ D.backtrackWalkMatrix θ k i j)`. -/
theorem btdwRadius_eq_iInf_entry_radius (D : Digraph V) (θ : ℝ) :
    btdwRadius D θ =
      ⨅ i : V, ⨅ j : V,
        (FormalMultilinearSeries.ofScalars ℝ
          (fun k : ℕ ↦ D.backtrackWalkMatrix θ k i j)).radius := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i ↦ le_iInf fun j ↦ radius_le_of_norm_le fun k ↦ ?_
    rw [norm_ofScalars_real, norm_btdwPowerSeries]
    exact (norm_le_pi_norm (fun j' : V ↦ D.backtrackWalkMatrix θ k i j') j).trans
      (norm_le_pi_norm (fun i' j' : V ↦ D.backtrackWalkMatrix θ k i' j') i)
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hij : ∀ i j : V, Summable fun k : ℕ ↦ ‖D.backtrackWalkMatrix θ k i j‖ * (r : ℝ) ^ k := by
      intro i j
      let pij : FormalMultilinearSeries ℝ ℝ ℝ :=
        FormalMultilinearSeries.ofScalars ℝ (fun k : ℕ ↦ D.backtrackWalkMatrix θ k i j)
      have hrij : (r : ℝ≥0∞) < pij.radius := hr.trans_le ((iInf_le _ i).trans (iInf_le _ j))
      simpa only [pij, norm_ofScalars_real] using pij.summable_norm_mul_pow hrij
    have hsum_dom : Summable fun k : ℕ ↦
        ∑ i : V, ∑ j : V, ‖D.backtrackWalkMatrix θ k i j‖ * (r : ℝ) ^ k :=
      summable_sum fun i _ ↦ summable_sum fun j _ ↦ hij i j
    refine (btdwPowerSeries D θ).le_radius_of_summable_norm ?_
    refine .of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum_dom
    simp_rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg r.coe_nonneg k)
    have hsum_nn : 0 ≤ ∑ i : V, ∑ j : V, ‖D.backtrackWalkMatrix θ k i j‖ :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [norm_btdwPowerSeries, pi_norm_le_iff_of_nonneg hsum_nn]
    intro i
    rw [pi_norm_le_iff_of_nonneg hsum_nn]
    intro j
    exact (single_le_sum (fun j' _ ↦ norm_nonneg (D.backtrackWalkMatrix θ k i j'))
      (mem_univ j)).trans
      (single_le_sum (fun i' _ ↦ sum_nonneg fun j' _ ↦
        norm_nonneg (D.backtrackWalkMatrix θ k i' j')) (mem_univ i))

/-- Entrywise summability characterization of `r ≤ btdwRadius D θ`: a radius bound `r : ℝ≥0∞` lies
below `btdwRadius D θ` if and only if every entrywise series converges whenever
`ENNReal.ofReal |α| < r`. -/
theorem le_btdwRadius_iff_forall_lt_summable_entry (D : Digraph V) (θ : ℝ) (r : ℝ≥0∞) :
    r ≤ btdwRadius D θ ↔
      ∀ α : ℝ, ENNReal.ofReal |α| < r →
        ∀ i j : V, Summable fun k : ℕ ↦ α ^ k * D.backtrackWalkMatrix θ k i j := by
  constructor
  · intro hr α hα
    exact (summable_btdw_iff_forall_entry D θ α).mp
      (summable_btdw_of_lt_btdwRadius (hα.trans_le hr))
  · intro h
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    have hs' : ENNReal.ofReal |(s : ℝ)| < r := by
      simpa [abs_of_nonneg s.coe_nonneg, ENNReal.ofReal_coe_nnreal] using hs
    have hsum : Summable fun k : ℕ ↦ (s : ℝ) ^ k • D.backtrackWalkMatrix θ k :=
      (summable_btdw_iff_forall_entry D θ s).mpr (h s hs')
    simpa [abs_of_nonneg s.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      le_btdwRadius_of_summable hsum

private lemma btdwRadius_le_reverse (D : Digraph V) (θ : ℝ) :
    btdwRadius D θ ≤ btdwRadius D.reverse θ := by
  refine radius_le_of_norm_le fun k ↦ ?_
  rw [norm_btdwPowerSeries, norm_btdwPowerSeries, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  have hij : D.reverse.backtrackWalkMatrix θ k i j = D.backtrackWalkMatrix θ k j i := by
    rw [Digraph.backtrackWalkMatrix_reverse, Matrix.transpose_apply]
  rw [hij]
  exact (norm_le_pi_norm (fun v : V ↦ D.backtrackWalkMatrix θ k j v) i).trans
    (norm_le_pi_norm (fun u v : V ↦ D.backtrackWalkMatrix θ k u v) j)

/-- Converse invariance of the convergence radius: `btdwRadius D.reverse θ = btdwRadius D θ`. -/
@[simp] theorem btdwRadius_reverse (D : Digraph V) (θ : ℝ) :
    btdwRadius D.reverse θ = btdwRadius D θ :=
  le_antisymm (btdwRadius_le_reverse D.reverse θ) (btdwRadius_le_reverse D θ)

private lemma card_walkOfLength_le_pow (D : Digraph V) (k : ℕ) (u v : V) :
    (Fintype.card (D.WalkOfLength k u v) : ℝ) ≤ (Fintype.card V : ℝ) ^ k := by
  classical
  rw [← D.adjMatrix_pow_apply ℝ k u v]
  induction k generalizing v with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    calc ∑ x : V, (D.adjMatrix ℝ ^ k) u x * D.adjMatrix ℝ x v
        ≤ ∑ _x : V, (Fintype.card V : ℝ) ^ k := by
          refine sum_le_sum fun x _ ↦ ?_
          have h0 : 0 ≤ (D.adjMatrix ℝ ^ k) u x := by
            rw [D.adjMatrix_pow_apply ℝ k u x]; exact Nat.cast_nonneg _
          have hadj : D.adjMatrix ℝ x v ≤ 1 := by
            rw [Digraph.adjMatrix_apply]; split_ifs <;> norm_num
          exact (mul_le_of_le_one_right h0 hadj).trans (ih x)
      _ = (Fintype.card V : ℝ) ^ k * (Fintype.card V : ℝ) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- For every finite digraph `D` and real weight `θ`, `btdwRadius D θ` is strictly positive. -/
theorem btdwRadius_pos (D : Digraph V) (θ : ℝ) : 0 < btdwRadius D θ := by
  have h1θ : 0 ≤ 1 + |θ| := add_nonneg zero_le_one (abs_nonneg θ)
  have hM_nn : 0 ≤ (Fintype.card V : ℝ) * (1 + |θ|) + 1 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) h1θ) zero_le_one
  let M : ℝ≥0 := ⟨(Fintype.card V : ℝ) * (1 + |θ|) + 1, hM_nn⟩
  have hM_eq : (M : ℝ) = (Fintype.card V : ℝ) * (1 + |θ|) + 1 := rfl
  have hMpos : (0 : ℝ) < M := by
    rw [hM_eq]
    linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card V)) h1θ]
  have hMne : (M⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.mp hMpos.ne')
  have hle : ((M⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ btdwRadius D θ := by
    refine (btdwPowerSeries D θ).le_radius_of_bound 1 fun k ↦ ?_
    have hnorm : ‖btdwPowerSeries D θ k‖ ≤ (M : ℝ) ^ k := by
      rw [norm_btdwPowerSeries, pi_norm_le_iff_of_nonneg (pow_nonneg M.coe_nonneg k)]
      intro u
      rw [pi_norm_le_iff_of_nonneg (pow_nonneg M.coe_nonneg k)]
      intro v
      rw [Digraph.backtrackWalkMatrix_apply]
      calc ‖∑ p : D.WalkOfLength k u v, θ ^ p.1.backtrackCount‖
          ≤ ∑ p : D.WalkOfLength k u v, ‖θ ^ p.1.backtrackCount‖ := norm_sum_le _ _
        _ ≤ ∑ _p : D.WalkOfLength k u v, (1 + |θ|) ^ k := by
            refine sum_le_sum fun p _ ↦ ?_
            rw [norm_pow, Real.norm_eq_abs]
            have h1 : |θ| ≤ 1 + |θ| := by linarith
            have h2 : (1 : ℝ) ≤ 1 + |θ| := by linarith [abs_nonneg θ]
            calc |θ| ^ p.1.backtrackCount
                ≤ (1 + |θ|) ^ p.1.backtrackCount := pow_le_pow_left₀ (abs_nonneg θ) h1 _
              _ ≤ (1 + |θ|) ^ k :=
                  pow_le_pow_right₀ h2 (p.1.backtrackCount_le_length.trans_eq p.2)
        _ = (Fintype.card (D.WalkOfLength k u v) : ℝ) * (1 + |θ|) ^ k := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ (Fintype.card V : ℝ) ^ k * (1 + |θ|) ^ k :=
            mul_le_mul_of_nonneg_right (card_walkOfLength_le_pow D k u v) (pow_nonneg h1θ k)
        _ = ((Fintype.card V : ℝ) * (1 + |θ|)) ^ k := (mul_pow _ _ _).symm
        _ ≤ (M : ℝ) ^ k := by
            refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) h1θ) ?_ k
            rw [hM_eq]; linarith
    calc ‖btdwPowerSeries D θ k‖ * ((M⁻¹ : ℝ≥0) : ℝ) ^ k
        ≤ (M : ℝ) ^ k * ((M : ℝ)⁻¹) ^ k := by
          rw [NNReal.coe_inv]
          exact mul_le_mul_of_nonneg_right hnorm (pow_nonneg (inv_nonneg.mpr M.coe_nonneg) k)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hMpos.ne', one_pow]
  exact (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hMne)).trans_le hle

/-- **$\theta$-antitonicity of the convergence radius**: for `0 ≤ θ₁ ≤ θ₂`, increasing the
backtrack weight increases walk counts entrywise and hence decreases or preserves `btdwRadius`. -/
theorem btdwRadius_anti (D : Digraph V) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂) :
    btdwRadius D θ₂ ≤ btdwRadius D θ₁ := by
  refine radius_le_of_norm_le fun k ↦ ?_
  rw [norm_btdwPowerSeries, norm_btdwPowerSeries, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  have h0₁ : 0 ≤ D.backtrackWalkMatrix θ₁ k i j := D.backtrackWalkMatrix_apply_nonneg hθ₁ k i j
  have hle : D.backtrackWalkMatrix θ₁ k i j ≤ D.backtrackWalkMatrix θ₂ k i j :=
    D.backtrackWalkMatrix_apply_mono hθ₁ hθ k i j
  have h0₂ : 0 ≤ D.backtrackWalkMatrix θ₂ k i j := h0₁.trans hle
  calc ‖D.backtrackWalkMatrix θ₁ k i j‖
      = D.backtrackWalkMatrix θ₁ k i j := Real.norm_of_nonneg h0₁
    _ ≤ D.backtrackWalkMatrix θ₂ k i j := hle
    _ = ‖D.backtrackWalkMatrix θ₂ k i j‖ := (Real.norm_of_nonneg h0₂).symm
    _ ≤ ‖fun u v : V ↦ D.backtrackWalkMatrix θ₂ k u v‖ :=
      (norm_le_pi_norm (fun v : V ↦ D.backtrackWalkMatrix θ₂ k i v) j).trans
        (norm_le_pi_norm (fun u v : V ↦ D.backtrackWalkMatrix θ₂ k u v) i)

/-- For every `θ ∈ [0, 1]`, the backtrack-downweighted convergence radius lies between the classical
walk radius `btdwRadius D 1` and the nonbacktracking walk radius `btdwRadius D 0`. -/
theorem btdwRadius_bounds_of_mem_Icc (D : Digraph V) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    btdwRadius D 1 ≤ btdwRadius D θ ∧ btdwRadius D θ ≤ btdwRadius D 0 :=
  ⟨btdwRadius_anti D hθ.1 hθ.2, btdwRadius_anti D le_rfl hθ.1⟩

end Radius

/-! ### 3. Four-Term Resolvent Identity and Invertibility -/

section ResolventIdentity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact finite-horizon polynomial telescoping identity over any commutative ring `R`: multiplying
the partial sum `∑ k ∈ range (N + 3), α ^ k • Q_k(D; θ)` on the right by `btdwPolyMatrix D θ α`
yields `(1 - (1 - θ) ^ 2 * α ^ 2) • 1` plus explicit boundary terms at indices `N`, `N + 1`, and
`N + 2`. -/
theorem sum_range_btdw_mul_btdwPolyMatrix (D : Digraph V) {R : Type*} [CommRing R] (θ α : R)
    (N : ℕ) :
    (∑ k ∈ Finset.range (N + 3), α ^ k • D.backtrackWalkMatrix θ k) * btdwPolyMatrix D θ α =
      (1 - (1 - θ) ^ 2 * α ^ 2) • (1 : Matrix V V R) -
        α • ((α ^ (N + 2) • D.backtrackWalkMatrix θ (N + 2)) * D.adjMatrix R) -
        ((1 - θ) * α ^ 2) •
          ((α ^ (N + 1) • D.backtrackWalkMatrix θ (N + 1) +
            α ^ (N + 2) • D.backtrackWalkMatrix θ (N + 2)) *
            ((1 - θ) • (1 : Matrix V V R) - D.returnDegMatrix R)) +
        ((1 - θ) ^ 2 * α ^ 3) •
          ((α ^ N • D.backtrackWalkMatrix θ N +
            α ^ (N + 1) • D.backtrackWalkMatrix θ (N + 1) +
            α ^ (N + 2) • D.backtrackWalkMatrix θ (N + 2)) *
            (D.adjMatrix R - D.recipAdjMatrix R)) := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, one_smul, Digraph.backtrackWalkMatrix_zero,
      Digraph.backtrackWalkMatrix_one, Digraph.backtrackWalkMatrix_two, btdwPolyMatrix_def]
    ext u v
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sq (D.adjMatrix R), Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  | succ N ih =>
    rw [show N + 1 + 3 = (N + 3) + 1 by omega, Finset.sum_range_succ, Matrix.add_mul, ih]
    have hrec := D.backtrackWalkMatrix_add_three θ N
    rw [btdwPolyMatrix_def]
    ext u v
    have hrec_uv := congrArg (fun M : Matrix V V R ↦ M u v) hrec
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hrec_uv
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, show N + 1 + 1 = N + 2 by omega, show N + 1 + 2 = N + 3 by omega]
    rw [hrec_uv]
    ring

/-- **Right resolvent identity**: whenever `fun k ↦ α ^ k • D.backtrackWalkMatrix θ k` is summable,
`btdwResolvent D θ α * btdwPolyMatrix D θ α = (1 - (1 - θ) ^ 2 * α ^ 2) • 1`. -/
theorem btdwResolvent_mul_btdwPolyMatrix {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    btdwResolvent D θ α * btdwPolyMatrix D θ α =
      (1 - (1 - θ) ^ 2 * α ^ 2) • (1 : Matrix V V ℝ) := by
  let T : ℕ → Matrix V V ℝ := fun k ↦ α ^ k • D.backtrackWalkMatrix θ k
  have hT0 : Tendsto T atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hT1 : Tendsto (fun N ↦ T (N + 1)) atTop (𝓝 0) := hT0.comp (tendsto_add_atTop_nat 1)
  have hT2 : Tendsto (fun N ↦ T (N + 2)) atTop (𝓝 0) := hT0.comp (tendsto_add_atTop_nat 2)
  have hS : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 3), T k) atTop (𝓝 (btdwResolvent D θ α)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)
  have hlhs : Tendsto (fun N ↦ (∑ k ∈ Finset.range (N + 3), T k) * btdwPolyMatrix D θ α) atTop
      (𝓝 (btdwResolvent D θ α * btdwPolyMatrix D θ α)) :=
    hS.mul tendsto_const_nhds
  have hrhs : Tendsto
      (fun N ↦ (1 - (1 - θ) ^ 2 * α ^ 2) • (1 : Matrix V V ℝ) -
        α • (T (N + 2) * D.adjMatrix ℝ) -
        ((1 - θ) * α ^ 2) •
          ((T (N + 1) + T (N + 2)) * ((1 - θ) • (1 : Matrix V V ℝ) - D.returnDegMatrix ℝ)) +
        ((1 - θ) ^ 2 * α ^ 3) •
          ((T N + T (N + 1) + T (N + 2)) * (D.adjMatrix ℝ - D.recipAdjMatrix ℝ)))
      atTop (𝓝 ((1 - (1 - θ) ^ 2 * α ^ 2) • (1 : Matrix V V ℝ))) := by
    have hrem1 : Tendsto (fun N ↦ α • (T (N + 2) * D.adjMatrix ℝ)) atTop (𝓝 0) := by
      have h1 := (hT2.mul (tendsto_const_nhds (x := D.adjMatrix ℝ))).const_smul α
      rwa [zero_mul, smul_zero] at h1
    have hrem2 : Tendsto (fun N ↦ ((1 - θ) * α ^ 2) •
        ((T (N + 1) + T (N + 2)) * ((1 - θ) • (1 : Matrix V V ℝ) - D.returnDegMatrix ℝ)))
        atTop (𝓝 0) := by
      have h2 := ((hT1.add hT2).mul (tendsto_const_nhds
        (x := (1 - θ) • (1 : Matrix V V ℝ) - D.returnDegMatrix ℝ))).const_smul ((1 - θ) * α ^ 2)
      rwa [add_zero, zero_mul, smul_zero] at h2
    have hrem3 : Tendsto (fun N ↦ ((1 - θ) ^ 2 * α ^ 3) •
        ((T N + T (N + 1) + T (N + 2)) * (D.adjMatrix ℝ - D.recipAdjMatrix ℝ)))
        atTop (𝓝 0) := by
      have h3 := (((hT0.add hT1).add hT2).mul (tendsto_const_nhds
        (x := D.adjMatrix ℝ - D.recipAdjMatrix ℝ))).const_smul ((1 - θ) ^ 2 * α ^ 3)
      rwa [add_zero, add_zero, zero_mul, smul_zero] at h3
    have hr := ((tendsto_const_nhds
      (x := (1 - (1 - θ) ^ 2 * α ^ 2) • (1 : Matrix V V ℝ))).sub hrem1).sub hrem2 |>.add hrem3
    rwa [sub_zero, sub_zero, add_zero] at hr
  have heq : (fun N ↦ (∑ k ∈ Finset.range (N + 3), T k) * btdwPolyMatrix D θ α) =
      fun N ↦ (1 - (1 - θ) ^ 2 * α ^ 2) • (1 : Matrix V V ℝ) -
        α • (T (N + 2) * D.adjMatrix ℝ) -
        ((1 - θ) * α ^ 2) •
          ((T (N + 1) + T (N + 2)) * ((1 - θ) • (1 : Matrix V V ℝ) - D.returnDegMatrix ℝ)) +
        ((1 - θ) ^ 2 * α ^ 3) •
          ((T N + T (N + 1) + T (N + 2)) * (D.adjMatrix ℝ - D.recipAdjMatrix ℝ)) :=
    funext (sum_range_btdw_mul_btdwPolyMatrix D θ α)
  exact tendsto_nhds_unique hlhs (heq ▸ hrhs)

/-- **Left resolvent identity**: whenever `fun k ↦ α ^ k • D.backtrackWalkMatrix θ k` is summable,
`btdwPolyMatrix D θ α * btdwResolvent D θ α = (1 - (1 - θ) ^ 2 * α ^ 2) • 1`. -/
theorem btdwPolyMatrix_mul_btdwResolvent {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    btdwPolyMatrix D θ α * btdwResolvent D θ α =
      (1 - (1 - θ) ^ 2 * α ^ 2) • (1 : Matrix V V ℝ) := by
  have hsum_rev : Summable fun k : ℕ ↦ α ^ k • D.reverse.backtrackWalkMatrix θ k := by
    simpa using hsum.matrix_transpose
  have h := congrArg Matrix.transpose (btdwResolvent_mul_btdwPolyMatrix hsum_rev)
  simpa only [Matrix.transpose_mul, btdwPolyMatrix_reverse, btdwResolvent_reverse,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one] using h

/-- Whenever the backtrack-downweighted walk series is summable and
`1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0`, `btdwPolyMatrix D θ α` is a unit in `Matrix V V ℝ`. -/
theorem isUnit_btdwPolyMatrix_of_summable {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k)
    (hμ : 1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0) :
    IsUnit (btdwPolyMatrix D θ α) := by
  let c : ℝ := 1 - (1 - θ) ^ 2 * α ^ 2
  refine ⟨⟨btdwPolyMatrix D θ α, c⁻¹ • btdwResolvent D θ α, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, btdwPolyMatrix_mul_btdwResolvent hsum, smul_smul, inv_mul_cancel₀ hμ,
      one_smul]
  · rw [Matrix.smul_mul, btdwResolvent_mul_btdwPolyMatrix hsum, smul_smul, inv_mul_cancel₀ hμ,
      one_smul]

/-- Closed-form matrix inverse formula for `btdwResolvent D θ α` whenever the walk series is
summable and `1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0`. -/
theorem btdwResolvent_eq_smul_inv {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k)
    (hμ : 1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0) :
    btdwResolvent D θ α = (1 - (1 - θ) ^ 2 * α ^ 2) • (btdwPolyMatrix D θ α)⁻¹ := by
  let c : ℝ := 1 - (1 - θ) ^ 2 * α ^ 2
  have hinv : (btdwPolyMatrix D θ α)⁻¹ = c⁻¹ • btdwResolvent D θ α := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, btdwResolvent_mul_btdwPolyMatrix hsum, smul_smul, inv_mul_cancel₀ hμ,
      one_smul]
  rw [hinv, smul_smul, mul_inv_cancel₀ hμ, one_smul]

/-- Right resolvent identity inside the open disk `ENNReal.ofReal |α| < btdwRadius D θ`. -/
theorem btdwResolvent_mul_btdwPolyMatrix_of_lt_btdwRadius {D : Digraph V} {θ α : ℝ}
    (hα : ENNReal.ofReal |α| < btdwRadius D θ) :
    btdwResolvent D θ α * btdwPolyMatrix D θ α =
      (1 - (1 - θ) ^ 2 * α ^ 2) • (1 : Matrix V V ℝ) :=
  btdwResolvent_mul_btdwPolyMatrix (summable_btdw_of_lt_btdwRadius hα)

/-- Left resolvent identity inside the open disk `ENNReal.ofReal |α| < btdwRadius D θ`. -/
theorem btdwPolyMatrix_mul_btdwResolvent_of_lt_btdwRadius {D : Digraph V} {θ α : ℝ}
    (hα : ENNReal.ofReal |α| < btdwRadius D θ) :
    btdwPolyMatrix D θ α * btdwResolvent D θ α =
      (1 - (1 - θ) ^ 2 * α ^ 2) • (1 : Matrix V V ℝ) :=
  btdwPolyMatrix_mul_btdwResolvent (summable_btdw_of_lt_btdwRadius hα)

/-- Nonsingularity of `btdwPolyMatrix D θ α` inside `ENNReal.ofReal |α| < btdwRadius D θ` away
from `1 - (1 - θ) ^ 2 * α ^ 2 = 0`. -/
theorem isUnit_btdwPolyMatrix_of_lt_btdwRadius {D : Digraph V} {θ α : ℝ}
    (hα : ENNReal.ofReal |α| < btdwRadius D θ) (hμ : 1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0) :
    IsUnit (btdwPolyMatrix D θ α) :=
  isUnit_btdwPolyMatrix_of_summable (summable_btdw_of_lt_btdwRadius hα) hμ

/-- Closed-form matrix inverse formula for `btdwResolvent D θ α` inside
`ENNReal.ofReal |α| < btdwRadius D θ` when `1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0`. -/
theorem btdwResolvent_eq_smul_inv_of_lt_btdwRadius {D : Digraph V} {θ α : ℝ}
    (hα : ENNReal.ofReal |α| < btdwRadius D θ) (hμ : 1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0) :
    btdwResolvent D θ α = (1 - (1 - θ) ^ 2 * α ^ 2) • (btdwPolyMatrix D θ α)⁻¹ :=
  btdwResolvent_eq_smul_inv (summable_btdw_of_lt_btdwRadius hα) hμ

end ResolventIdentity

/-! ### 4. Backtrack-Downweighted Katz Centrality and Linear System -/

section KatzCentrality
variable {V : Type*} [Fintype V]

/-- The backtrack-downweighted Katz centrality vector on a finite digraph `D`, assigning to each
vertex `i` the value `1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * D.backtrackWalkMatrix θ (k + 1) i j`. -/
noncomputable def btdwKatzCentrality (D : Digraph V) (θ α : ℝ) : V → ℝ :=
  fun i ↦ 1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * D.backtrackWalkMatrix θ (k + 1) i j

/-- Definitional unfolding of `BTDW.btdwKatzCentrality`. -/
lemma btdwKatzCentrality_def (D : Digraph V) (θ α : ℝ) :
    btdwKatzCentrality D θ α =
      fun i ↦ 1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * D.backtrackWalkMatrix θ (k + 1) i j := rfl

/-- Coordinatewise evaluation of `BTDW.btdwKatzCentrality`. -/
theorem btdwKatzCentrality_apply (D : Digraph V) (θ α : ℝ) (i : V) :
    btdwKatzCentrality D θ α i =
      1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * D.backtrackWalkMatrix θ (k + 1) i j := rfl

/-- At attenuation `α = 0`, `btdwKatzCentrality D θ 0` is the all-ones vector `1`. -/
@[simp] theorem btdwKatzCentrality_zero (D : Digraph V) (θ : ℝ) :
    btdwKatzCentrality D θ 0 = 1 := by
  ext i
  simp [btdwKatzCentrality_apply]

/-- At `θ = 0`, `btdwKatzCentrality D 0 α` recovers the nonbacktracking Katz centrality series
driven by `D.nonbacktrackingWalkMatrix ℝ`. -/
theorem btdwKatzCentrality_zero_left_apply (D : Digraph V) (α : ℝ) (i : V) :
    btdwKatzCentrality D 0 α i =
      1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * D.nonbacktrackingWalkMatrix ℝ (k + 1) i j := by
  simp only [btdwKatzCentrality_apply, Digraph.backtrackWalkMatrix_zero_weight]

/-- At `θ = 1`, `btdwKatzCentrality D 1 α` recovers the classical Katz centrality series driven by
powers of `D.adjMatrix ℝ`. -/
theorem btdwKatzCentrality_one_left_apply [DecidableEq V] (D : Digraph V) (α : ℝ) (i : V) :
    btdwKatzCentrality D 1 α i =
      1 + ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * (D.adjMatrix ℝ ^ (k + 1)) i j := by
  simp only [btdwKatzCentrality_apply, Digraph.backtrackWalkMatrix_one_weight]

/-- First-step outdegree lower bound: for `0 ≤ θ`, `0 ≤ α`, and summable walk series,
`1 + α * (D.outDegree i : ℝ) ≤ btdwKatzCentrality D θ α i`. -/
theorem one_add_mul_outDegree_le_btdwKatzCentrality {D : Digraph V} {θ α : ℝ}
    (hθ : 0 ≤ θ) (hα : 0 ≤ α)
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) (i : V) :
    1 + α * (D.outDegree i : ℝ) ≤ btdwKatzCentrality D θ α i := by
  have hentry := (summable_btdw_iff_forall_entry D θ α).mp hsum i
  have hrow : Summable fun k : ℕ ↦
      ∑ j : V, α ^ (k + 1) * D.backtrackWalkMatrix θ (k + 1) i j :=
    summable_sum fun j _ ↦ (summable_nat_add_iff 1).mpr (hentry j)
  have hle : (∑ j : V, α ^ 1 * D.backtrackWalkMatrix θ 1 i j) ≤
      ∑' k : ℕ, ∑ j : V, α ^ (k + 1) * D.backtrackWalkMatrix θ (k + 1) i j := by
    simpa using hrow.sum_le_tsum ({0} : Finset ℕ) fun k _ ↦
      sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hα _)
        (D.backtrackWalkMatrix_apply_nonneg hθ (k + 1) i j)
  rw [btdwKatzCentrality_apply]
  have h0 : ∑ j : V, α ^ 1 * D.backtrackWalkMatrix θ 1 i j = α * (D.outDegree i : ℝ) := by
    simp only [pow_one, Digraph.backtrackWalkMatrix_one, ← mul_sum, Digraph.sum_adjMatrix_row]
  linarith

/-- For `0 ≤ θ`, `0 ≤ α`, and summable walk series, every entry of `btdwKatzCentrality D θ α` is
at least `1`. -/
theorem one_le_btdwKatzCentrality {D : Digraph V} {θ α : ℝ}
    (hθ : 0 ≤ θ) (hα : 0 ≤ α)
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) (i : V) :
    1 ≤ btdwKatzCentrality D θ α i := by
  have hdeg : 0 ≤ α * (D.outDegree i : ℝ) := mul_nonneg hα (Nat.cast_nonneg _)
  linarith [one_add_mul_outDegree_le_btdwKatzCentrality hθ hα hsum i]

/-- When the walk series is summable, `btdwKatzCentrality D θ α` equals the row-sum vector
`btdwResolvent D θ α *ᵥ 1`. -/
theorem btdwKatzCentrality_eq_btdwResolvent_mulVec_one {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    btdwKatzCentrality D θ α = btdwResolvent D θ α *ᵥ 1 := by
  classical
  ext i
  have hentry := (summable_btdw_iff_forall_entry D θ α).mp hsum i
  have hrow : Summable fun k : ℕ ↦ ∑ j : V, α ^ k * D.backtrackWalkMatrix θ k i j :=
    summable_sum fun j _ ↦ hentry j
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, btdwResolvent_apply hsum]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hentry j), hrow.tsum_eq_zero_add,
    btdwKatzCentrality_apply]
  congr 1
  simp only [pow_zero, one_mul, Digraph.backtrackWalkMatrix_zero, Matrix.one_apply]
  simp

section Decidable
variable [DecidableEq V]

/-- **Backtrack-downweighted Katz linear system**: whenever the walk series is summable,
`btdwPolyMatrix D θ α *ᵥ btdwKatzCentrality D θ α = (1 - (1 - θ) ^ 2 * α ^ 2) • 1`. -/
theorem btdwPolyMatrix_mulVec_btdwKatzCentrality {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    btdwPolyMatrix D θ α *ᵥ btdwKatzCentrality D θ α = (1 - (1 - θ) ^ 2 * α ^ 2) • 1 := by
  rw [btdwKatzCentrality_eq_btdwResolvent_mulVec_one hsum, Matrix.mulVec_mulVec,
    btdwPolyMatrix_mul_btdwResolvent hsum, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **Unique solution characterization**: when the walk series is summable and
`1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0`, `btdwKatzCentrality D θ α` is the unique vector `y : V → ℝ` solving
`btdwPolyMatrix D θ α *ᵥ y = (1 - (1 - θ) ^ 2 * α ^ 2) • 1`. -/
theorem btdwPolyMatrix_mulVec_eq_iff {D : Digraph V} {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k)
    (hμ : 1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0) {y : V → ℝ} :
    btdwPolyMatrix D θ α *ᵥ y = (1 - (1 - θ) ^ 2 * α ^ 2) • 1 ↔
      y = btdwKatzCentrality D θ α := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hmul := congrArg (btdwResolvent D θ α *ᵥ ·) hy
    rw [Matrix.mulVec_mulVec, btdwResolvent_mul_btdwPolyMatrix hsum, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul,
      ← btdwKatzCentrality_eq_btdwResolvent_mulVec_one hsum] at hmul
    exact (smul_right_inj hμ).mp hmul
  · rintro rfl
    exact btdwPolyMatrix_mulVec_btdwKatzCentrality hsum

/-- Linear system for `btdwKatzCentrality D θ α` inside the open convergence disk
`ENNReal.ofReal |α| < btdwRadius D θ`. -/
theorem btdwPolyMatrix_mulVec_btdwKatzCentrality_of_lt_btdwRadius {D : Digraph V} {θ α : ℝ}
    (hα : ENNReal.ofReal |α| < btdwRadius D θ) :
    btdwPolyMatrix D θ α *ᵥ btdwKatzCentrality D θ α = (1 - (1 - θ) ^ 2 * α ^ 2) • 1 :=
  btdwPolyMatrix_mulVec_btdwKatzCentrality (summable_btdw_of_lt_btdwRadius hα)

/-- Unique solution characterization for `btdwKatzCentrality D θ α` inside
`ENNReal.ofReal |α| < btdwRadius D θ` away from `1 - (1 - θ) ^ 2 * α ^ 2 = 0`. -/
theorem btdwPolyMatrix_mulVec_eq_iff_of_lt_btdwRadius {D : Digraph V} {θ α : ℝ}
    (hα : ENNReal.ofReal |α| < btdwRadius D θ) (hμ : 1 - (1 - θ) ^ 2 * α ^ 2 ≠ 0) {y : V → ℝ} :
    btdwPolyMatrix D θ α *ᵥ y = (1 - (1 - θ) ^ 2 * α ^ 2) • 1 ↔
      y = btdwKatzCentrality D θ α :=
  btdwPolyMatrix_mulVec_eq_iff (summable_btdw_of_lt_btdwRadius hα) hμ

/-- Classical `θ = 1` Katz linear system: whenever `fun k ↦ α ^ k • D.backtrackWalkMatrix 1 k` is
summable, `(1 - α • D.adjMatrix ℝ) *ᵥ btdwKatzCentrality D 1 α = 1`. -/
theorem one_sub_adjMatrix_mulVec_btdwKatzCentrality_one {D : Digraph V} {α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix (1 : ℝ) k) :
    ((1 : Matrix V V ℝ) - α • D.adjMatrix ℝ) *ᵥ btdwKatzCentrality D 1 α = 1 := by
  have h := btdwPolyMatrix_mulVec_btdwKatzCentrality hsum
  simpa only [btdwPolyMatrix_one_left, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul,
    sub_zero, one_smul] using h

/-- **Repaired nonbacktracking Katz linear system** (`θ = 0` specialization, `+ α ^ 3 • (A - S)`):
whenever `fun k ↦ α ^ k • D.backtrackWalkMatrix 0 k` is summable,
`(1 - α • A - α ^ 2 • (1 - Δ) + α ^ 3 • (A - S)) *ᵥ btdwKatzCentrality D 0 α = (1 - α ^ 2) • 1`. -/
theorem btdwPolyMatrix_zero_left_mulVec_btdwKatzCentrality {D : Digraph V} {α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix (0 : ℝ) k) :
    ((1 : Matrix V V ℝ) - α • D.adjMatrix ℝ - α ^ 2 • (1 - D.returnDegMatrix ℝ) +
        α ^ 3 • (D.adjMatrix ℝ - D.recipAdjMatrix ℝ)) *ᵥ btdwKatzCentrality D 0 α =
      (1 - α ^ 2) • 1 := by
  have h := btdwPolyMatrix_mulVec_btdwKatzCentrality hsum
  rwa [btdwPolyMatrix_zero_left, sub_zero, one_pow, one_mul] at h

end Decidable
end KatzCentrality

/-! ### 5. Sign-Erratum Counterexample and Strict Radius Separation Witnesses -/

section Counterexamples

/-- The directed graph on `Fin 2` with the single arc `0 → 1`. -/
def singleEdgeFin2 : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- Definitional unfolding of `BTDW.singleEdgeFin2`. -/
lemma singleEdgeFin2_def : singleEdgeFin2 = ⟨fun u v ↦ u = 0 ∧ v = 1⟩ := rfl

/-- Adjacency characterization of `BTDW.singleEdgeFin2`. -/
@[simp, grind =] theorem singleEdgeFin2_adj (u v : Fin 2) :
    singleEdgeFin2.Adj u v ↔ u = 0 ∧ v = 1 := .rfl

/-- Decidable adjacency instance for `BTDW.singleEdgeFin2`. -/
instance instDecidableRelSingleEdgeFin2 : DecidableRel singleEdgeFin2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- `singleEdgeFin2` is an oriented digraph (no arc is reciprocated). -/
theorem isOriented_singleEdgeFin2 : singleEdgeFin2.IsOriented := by
  rintro u v ⟨rfl, rfl⟩ ⟨h10, -⟩
  exact absurd h10 (by decide)

/-- `singleEdgeFin2` is loopless. -/
theorem isLoopless_singleEdgeFin2 : singleEdgeFin2.IsLoopless :=
  isOriented_singleEdgeFin2.isLoopless

private lemma adjMatrix_singleEdgeFin2_sq :
    singleEdgeFin2.adjMatrix ℝ ^ 2 = 0 := by
  ext u v
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases u <;> fin_cases v <;> simp [Digraph.adjMatrix_apply]

private lemma backtrackWalkMatrix_singleEdgeFin2_eq_zero_of_two_le (θ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    singleEdgeFin2.backtrackWalkMatrix θ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [isOriented_singleEdgeFin2.backtrackWalkMatrix_eq_pow, pow_add, adjMatrix_singleEdgeFin2_sq,
    zero_mul]

/-- The nonbacktracking walk series on `singleEdgeFin2` at `θ = 0` and `α = 1 / 2` has finite
support (`k ∈ {0, 1}`) and is therefore summable. -/
theorem summable_singleEdgeFin2_zero_half :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k • singleEdgeFin2.backtrackWalkMatrix (0 : ℝ) k := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_
  have hk2 : 2 ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
  rw [backtrackWalkMatrix_singleEdgeFin2_eq_zero_of_two_le (0 : ℝ) hk2, smul_zero]

/-- **Sign-erratum refutation**: on the loopless digraph `singleEdgeFin2` at `θ = 0` and
`α = 1 / 2`, replacing `+ α ^ 3 • (A - S)` by `- α ^ 3 • (A - S)` falsifies the nonbacktracking
Katz linear system (evaluating at vertex `0` gives `1 / 2 ≠ 3 / 4`). -/
theorem singleEdgeFin2_printed_eq_neg_cube_ne :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • singleEdgeFin2.adjMatrix ℝ -
        (1 / 2 : ℝ) ^ 2 • (1 - singleEdgeFin2.returnDegMatrix ℝ) -
        (1 / 2 : ℝ) ^ 3 • (singleEdgeFin2.adjMatrix ℝ - singleEdgeFin2.recipAdjMatrix ℝ)) *ᵥ
      btdwKatzCentrality singleEdgeFin2 0 (1 / 2) ≠
    (1 - (1 / 2 : ℝ) ^ 2) • 1 := by
  have hx0 : btdwKatzCentrality singleEdgeFin2 0 (1 / 2) 0 = 3 / 2 := by
    rw [btdwKatzCentrality_apply, tsum_eq_single 0]
    · rw [Fin.sum_univ_two]
      simp only [zero_add, pow_one, Digraph.backtrackWalkMatrix_one, Digraph.adjMatrix_apply,
        singleEdgeFin2_adj]
      norm_num
    · intro k hk
      have hk2 : 2 ≤ k + 1 := by omega
      rw [backtrackWalkMatrix_singleEdgeFin2_eq_zero_of_two_le (0 : ℝ) hk2]
      simp
  have hx1 : btdwKatzCentrality singleEdgeFin2 0 (1 / 2) 1 = 1 := by
    rw [btdwKatzCentrality_apply, tsum_eq_single 0]
    · rw [Fin.sum_univ_two]
      simp only [zero_add, pow_one, Digraph.backtrackWalkMatrix_one, Digraph.adjMatrix_apply,
        singleEdgeFin2_adj]
      norm_num
    · intro k hk
      have hk2 : 2 ≤ k + 1 := by omega
      rw [backtrackWalkMatrix_singleEdgeFin2_eq_zero_of_two_le (0 : ℝ) hk2]
      simp
  intro h
  have h0 := congrFun h 0
  simp only [isOriented_singleEdgeFin2.returnDegMatrix_eq_zero,
    isOriented_singleEdgeFin2.recipAdjMatrix_eq_zero, sub_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Digraph.adjMatrix_apply, singleEdgeFin2_adj, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    hx0, hx1] at h0
  norm_num at h0

/-- Strict separation witness for `btdwRadius_anti` on `Digraph.directedCycleTwo`: classical walk
counting has `btdwRadius directedCycleTwo 1 ≤ 1`, whereas nonbacktracking walk counting has
`btdwRadius directedCycleTwo 0 = ⊤`, yielding strict inequality. -/
theorem btdwRadius_directedCycleTwo_one_lt_zero :
    btdwRadius Digraph.directedCycleTwo 1 < btdwRadius Digraph.directedCycleTwo 0 := by
  have hsymm : Digraph.directedCycleTwo.IsSymmetric := fun _ _ h ↦ h.symm
  have hsq : Digraph.directedCycleTwo.adjMatrix ℝ ^ 2 = 1 := by
    ext u v
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases u <;> fin_cases v <;> simp [Digraph.adjMatrix_apply, Digraph.directedCycleTwo_adj]
  have hret : Digraph.directedCycleTwo.returnDegMatrix ℝ = 1 := by
    ext u v
    rw [Digraph.returnDegMatrix_apply, hsq]
    fin_cases u <;> fin_cases v <;> rfl
  have hp2 : Digraph.directedCycleTwo.nonbacktrackingWalkMatrix ℝ 2 = 0 := by
    rw [Digraph.nonbacktrackingWalkMatrix_two, hsq, hret, sub_self]
  have hp_zero : ∀ k : ℕ, Digraph.directedCycleTwo.backtrackWalkMatrix (0 : ℝ) (k + 2) = 0 := by
    intro k
    rw [Digraph.backtrackWalkMatrix_zero_weight]
    induction k with
    | zero => exact hp2
    | succ k ih =>
      rw [show k + 1 + 2 = k + 3 by omega, Digraph.nonbacktrackingWalkMatrix_add_three, ih,
        zero_mul, zero_add, hsymm.recipAdjMatrix_eq_adjMatrix, sub_self, mul_zero, sub_zero,
        hret, sub_self, mul_zero]
  have hr0 : btdwRadius Digraph.directedCycleTwo 0 = ⊤ := by
    rw [btdwRadius_def]
    refine (btdwPowerSeries Digraph.directedCycleTwo 0).radius_eq_top_of_forall_image_add_eq_zero 2
      fun m ↦ ?_
    refine (FormalMultilinearSeries.coeff_eq_zero).mp ?_
    rw [coeff_btdwPowerSeries, hp_zero]
    rfl
  have hr1 : btdwRadius Digraph.directedCycleTwo 1 ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hsum := (summable_btdw_iff_forall_entry Digraph.directedCycleTwo 1 1).mp
      (summable_btdw_of_lt_btdwRadius (by simpa using hlt)) 0 0
    have hpow2 : ∀ m : ℕ, (Digraph.directedCycleTwo.adjMatrix ℝ ^ (2 * m)) 0 0 = 1 := by
      intro m; rw [pow_mul, hsq, one_pow, Matrix.one_apply_eq]
    have hmul2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have ht0 := hsum.tendsto_atTop_zero.comp hmul2
    have hc1 : ((fun k : ℕ ↦
        (1 : ℝ) ^ k * Digraph.directedCycleTwo.backtrackWalkMatrix 1 k 0 0) ∘
        fun m : ℕ ↦ 2 * m) = fun _ ↦ (1 : ℝ) := by
      ext m
      dsimp only [Function.comp_apply]
      rw [one_pow, one_mul, Digraph.backtrackWalkMatrix_one_weight, hpow2 m]
    rw [hc1] at ht0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht0)
  exact hr1.trans_lt (hr0.symm ▸ ENNReal.coe_lt_top (r := 1))

end Counterexamples

/-! ### 6. Inverse Participation Ratio and Localization -/

section InverseParticipationRatio
variable {V : Type*} [Fintype V]

/-- The inverse participation ratio `∑ i : V, v i ^ 4` of a vector `v : V → ℝ`. -/
def inverseParticipationRatio (v : V → ℝ) : ℝ :=
  ∑ i : V, v i ^ 4

/-- Definitional unfolding of `BTDW.inverseParticipationRatio`. -/
lemma inverseParticipationRatio_def (v : V → ℝ) :
    inverseParticipationRatio v = ∑ i : V, v i ^ 4 := rfl

/-- The inverse participation ratio of any real vector is nonnegative. -/
theorem inverseParticipationRatio_nonneg (v : V → ℝ) :
    0 ≤ inverseParticipationRatio v := by
  rw [inverseParticipationRatio_def]
  refine sum_nonneg fun i _ ↦ ?_
  have h : v i ^ 4 = (v i ^ 2) ^ 2 := by ring
  rw [h]
  exact sq_nonneg _

/-- Any `ℓ²`-unit vector `v : V → ℝ` (`∑ i, v i ^ 2 = 1`) has `inverseParticipationRatio v ≤ 1`. -/
theorem inverseParticipationRatio_le_one {v : V → ℝ} (hv : ∑ i : V, v i ^ 2 = 1) :
    inverseParticipationRatio v ≤ 1 := by
  rw [inverseParticipationRatio_def, ← hv]
  refine sum_le_sum fun i _ ↦ ?_
  have hi : v i ^ 2 ≤ 1 := by
    rw [← hv]
    exact single_le_sum (fun j _ ↦ sq_nonneg (v j)) (mem_univ i)
  calc v i ^ 4 = v i ^ 2 * v i ^ 2 := by ring
    _ ≤ v i ^ 2 * 1 := mul_le_mul_of_nonneg_left hi (sq_nonneg (v i))
    _ = v i ^ 2 := mul_one _

/-- **Cauchy–Schwarz lower bound**: on a nonempty finite vertex set `V`, every `ℓ²`-unit vector
`v : V → ℝ` satisfies `(Fintype.card V : ℝ)⁻¹ ≤ inverseParticipationRatio v`. -/
theorem card_inv_le_inverseParticipationRatio [Nonempty V] {v : V → ℝ}
    (hv : ∑ i : V, v i ^ 2 = 1) :
    (Fintype.card V : ℝ)⁻¹ ≤ inverseParticipationRatio v := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ ↦ (1 : ℝ)) (fun i ↦ v i ^ 2)
  have h1 : (∑ i : V, 1 * v i ^ 2) ^ 2 = 1 := by simp [hv]
  have h2 : (∑ _i : V, (1 : ℝ) ^ 2) = (Fintype.card V : ℝ) := by simp
  have h3 : (∑ i : V, (v i ^ 2) ^ 2) = inverseParticipationRatio v := by
    rw [inverseParticipationRatio_def]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3] at hcs
  exact (inv_le_iff_one_le_mul₀' hcard).mpr hcs

/-- Every standard basis vector `Pi.single i₀ 1` has unit squared `ℓ²` norm. -/
theorem sum_sq_single_one [DecidableEq V] (i₀ : V) :
    ∑ i : V, (Pi.single (M := fun _ : V ↦ ℝ) i₀ 1 i) ^ 2 = 1 := by
  rw [Fintype.sum_eq_single i₀]
  · simp
  · intro i hi; simp [hi]

/-- Upper-bound attainment: every standard basis vector `Pi.single i₀ 1` achieves
`inverseParticipationRatio = 1`. -/
@[simp] theorem inverseParticipationRatio_single_one [DecidableEq V] (i₀ : V) :
    inverseParticipationRatio (Pi.single (M := fun _ : V ↦ ℝ) i₀ 1) = 1 := by
  rw [inverseParticipationRatio_def, Fintype.sum_eq_single i₀]
  · simp
  · intro i hi; simp [hi]

/-- On a nonempty finite set `V`, the uniform vector `fun _ ↦ ((Fintype.card V : ℝ).sqrt)⁻¹` has
unit squared `ℓ²` norm. -/
theorem sum_sq_uniformUnitVec [Nonempty V] :
    ∑ _i : V, (((Fintype.card V : ℝ).sqrt)⁻¹) ^ 2 = 1 := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_const, card_univ, nsmul_eq_mul, inv_pow, Real.sq_sqrt hcard.le, mul_inv_cancel₀ hcard.ne']

/-- Lower-bound attainment: on a nonempty finite set `V`, the uniform unit vector
`fun _ ↦ ((Fintype.card V : ℝ).sqrt)⁻¹` achieves
`inverseParticipationRatio = (Fintype.card V : ℝ)⁻¹`. -/
theorem inverseParticipationRatio_uniformUnitVec [Nonempty V] :
    inverseParticipationRatio (fun _ : V ↦ ((Fintype.card V : ℝ).sqrt)⁻¹) =
      (Fintype.card V : ℝ)⁻¹ := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [inverseParticipationRatio_def, sum_const, card_univ, nsmul_eq_mul]
  have hpow : (((Fintype.card V : ℝ).sqrt)⁻¹) ^ 4 = ((Fintype.card V : ℝ)⁻¹) ^ 2 := by
    calc (((Fintype.card V : ℝ).sqrt)⁻¹) ^ 4
        = ((((Fintype.card V : ℝ).sqrt) ^ 2)⁻¹) ^ 2 := by ring
      _ = ((Fintype.card V : ℝ)⁻¹) ^ 2 := by rw [Real.sq_sqrt hcard.le]
  rw [hpow, sq, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]

/-- A sequence of vectors `v k : Fin (n k) → ℝ` of dimensions `n k` is **localized** if every
`v k` has unit `ℓ²` norm and `inverseParticipationRatio (v k)` is eventually bounded below by a
strictly positive constant `c > 0`. -/
def IsLocalizedSequence (n : ℕ → ℕ) (v : ∀ k, Fin (n k) → ℝ) : Prop :=
  (∀ k, ∑ i, v k i ^ 2 = 1) ∧
    ∃ c > 0, ∀ᶠ k in Filter.atTop, c ≤ inverseParticipationRatio (v k)

/-- Definitional unfolding of `BTDW.IsLocalizedSequence`. -/
lemma isLocalizedSequence_def (n : ℕ → ℕ) (v : ∀ k, Fin (n k) → ℝ) :
    IsLocalizedSequence n v =
      ((∀ k, ∑ i, v k i ^ 2 = 1) ∧
        ∃ c > 0, ∀ᶠ k in Filter.atTop, c ≤ inverseParticipationRatio (v k)) := rfl

/-- Logical characterization of `BTDW.IsLocalizedSequence`. -/
@[grind =] theorem isLocalizedSequence_iff {n : ℕ → ℕ} {v : ∀ k, Fin (n k) → ℝ} :
    IsLocalizedSequence n v ↔
      (∀ k, ∑ i, v k i ^ 2 = 1) ∧
        ∃ c > 0, ∀ᶠ k in Filter.atTop, c ≤ inverseParticipationRatio (v k) := .rfl

/-- Any sequence whose inverse participation ratio tends to `0` as `k → ∞` is not localized. -/
theorem not_isLocalizedSequence_of_tendsto_zero {n : ℕ → ℕ} {v : ∀ k, Fin (n k) → ℝ}
    (htend : Tendsto (fun k ↦ inverseParticipationRatio (v k)) atTop (𝓝 0)) :
    ¬ IsLocalizedSequence n v := by
  rintro ⟨-, c, hc, hge⟩
  have hlt : ∀ᶠ k in atTop, inverseParticipationRatio (v k) < c :=
    htend.eventually (Iio_mem_nhds hc)
  obtain ⟨k, hge_k, hlt_k⟩ := (hge.and hlt).exists
  exact not_lt_of_ge hge_k hlt_k

/-- The coordinate-concentrated unit vector sequence `Pi.single 0 1` on `Fin (k + 2)`. -/
def basisSeq (k : ℕ) : Fin (k + 2) → ℝ :=
  Pi.single (M := fun _ : Fin (k + 2) ↦ ℝ) 0 1

/-- Definitional unfolding of `BTDW.basisSeq`. -/
lemma basisSeq_def (k : ℕ) :
    basisSeq k = Pi.single (M := fun _ : Fin (k + 2) ↦ ℝ) 0 1 := rfl

/-- Coordinatewise evaluation of `BTDW.basisSeq`. -/
@[simp] theorem basisSeq_apply (k : ℕ) (i : Fin (k + 2)) :
    basisSeq k i = if i = 0 then 1 else 0 := by
  simp [basisSeq_def, Pi.single_apply]

/-- Coordinate-concentrated unit vectors `basisSeq` on `Fin (k + 2)` form a localized sequence with
constant inverse participation ratio `1`. -/
theorem isLocalizedSequence_basisSeq :
    IsLocalizedSequence (fun k ↦ k + 2) basisSeq := by
  refine ⟨fun _ ↦ sum_sq_single_one 0, 1, zero_lt_one, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [basisSeq_def, inverseParticipationRatio_single_one]

/-- The uniform unit vector sequence on `Fin (k + 2)`. -/
noncomputable def unifSeq (k : ℕ) : Fin (k + 2) → ℝ :=
  fun _ ↦ ((Fintype.card (Fin (k + 2)) : ℝ).sqrt)⁻¹

/-- Definitional unfolding of `BTDW.unifSeq`. -/
lemma unifSeq_def (k : ℕ) :
    unifSeq k = fun _ ↦ ((Fintype.card (Fin (k + 2)) : ℝ).sqrt)⁻¹ := rfl

/-- Coordinatewise evaluation of `BTDW.unifSeq`. -/
@[simp] theorem unifSeq_apply (k : ℕ) (i : Fin (k + 2)) :
    unifSeq k i = ((k + 2 : ℝ).sqrt)⁻¹ := by
  simp [unifSeq_def]

/-- Every term of `unifSeq` is an `ℓ²`-unit vector on `Fin (k + 2)`. -/
theorem sum_sq_unifSeq (k : ℕ) : ∑ i : Fin (k + 2), unifSeq k i ^ 2 = 1 :=
  sum_sq_uniformUnitVec

/-- The inverse participation ratio of `unifSeq k` equals `(k + 2 : ℝ)⁻¹` and tends to `0` as
`k → ∞`. -/
theorem tendsto_inverseParticipationRatio_unifSeq :
    Tendsto (fun k : ℕ ↦ inverseParticipationRatio (unifSeq k)) atTop (𝓝 0) := by
  have heq : (fun k : ℕ ↦ inverseParticipationRatio (unifSeq k)) =
      fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ := by
    ext k
    simpa [unifSeq_def] using inverseParticipationRatio_uniformUnitVec (V := Fin (k + 2))
  rw [heq]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Delocalized witness: `unifSeq` is a unit-norm sequence on `Fin (k + 2)` that is not
localized. -/
theorem not_isLocalizedSequence_unifSeq :
    ¬ IsLocalizedSequence (fun k ↦ k + 2) unifSeq :=
  not_isLocalizedSequence_of_tendsto_zero tendsto_inverseParticipationRatio_unifSeq

end InverseParticipationRatio

end Papers.arxiv_2012_02999
