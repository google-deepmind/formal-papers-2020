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
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.LinearCombination

/-!
# Star Graph BTDW Walk Polynomials

This module formalizes the star-graph (`S_{1,m}`) walk-polynomial portion of Section 5 and
Appendix A of Francesca Arrigo, Desmond J. Higham, and Vanni Noferini, *A Theory for
Backtrack-Downweighted Walks* (`btdws_arxiv.tex`,
`arXiv:2012.02999v1`), built on Mathlib's `SimpleGraph.starGraph` and
`PaperLib.Combinatorics.Digraph.BacktrackWalk`:

1. **Star graph $S_{1,m}$ backtrack-downweighted walk polynomials (Theorem 5.2, Appendix A)**:
   `Papers.arxiv_2012_02999.starEta` defines $\eta = \theta(\theta + m - 1)$ and
   `Papers.arxiv_2012_02999.starEvenMatrix` packages the exact entrywise even-step BTDW walk
   matrix. Over any commutative ring `R` and any finite star `(SimpleGraph.starGraph r).toDigraph`
   on `m + 1` vertices (as well as the canonical indexed star `SimpleGraph.starGraph (0 : Fin (m
   + 1))`),
   `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_odd` proves `q_{2k+1}(A) = η^k • A` for
   all `k : ℕ`, while `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_even_sum` proves the
   division-free finite geometric-sum identity for `q_{2k}(A)` for all `k ≥ 1`. Under explicit
   non-degeneracy hypotheses (`θ ≠ 0` and `θ + m - 1 ≠ 0`, satisfied automatically over `ℝ` under
   the standing assumptions `1 ≤ m` and `0 < θ`),
   `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv` and
   `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv_real` recover the inverted
   closed form of Theorem 5.2(ii). At `θ = 0`,
   `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_starGraph_eq_zero_of_three_le` proves
   `P_k = 0` for all `k ≥ 3`.
2. **Star graph BTDW Katz centrality, convergence radius, and ratio (Corollary 5.3)**:
   Formalized in `Papers/arxiv_2012_02999/StarKatz.lean`
   (`Papers.arxiv_2012_02999.summable_btdw_starGraph_fin`,
   `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin`,
   `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_zero_weight`,
   `Papers.arxiv_2012_02999.btdwRadius_starGraph_fin`,
   `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_sub_one_div`,
   `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_div_strictMono_theta`,
   `Papers.arxiv_2012_02999.tendsto_starGraph_excess_ratio_atTop`,
   `Papers.arxiv_2012_02999.tendsto_btdwKatzCentrality_starGraph_zero_weight_ratio_atTop`).

## Main declarations

- `Papers.arxiv_2012_02999.starEta`, `Papers.arxiv_2012_02999.starEta_pos`,
  `Papers.arxiv_2012_02999.starEta_nonneg`, `Papers.arxiv_2012_02999.starEta_boundary_zeros`,
  `Papers.arxiv_2012_02999.starEvenMatrix`
- `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_odd`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_even_eq_starEvenMatrix`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_even_sum`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_odd`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_sum`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv`,
  `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv_real`,
  `Papers.arxiv_2012_02999.starGraph_fin_three_neg_one_printed_inv_ne`,
  `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_starGraph_eq_zero_of_three_le`

## Source correspondence

- `btdws_arxiv.tex`:
  - Section 5 (lines 891–926) and Appendix A (lines 1629–1693):
    - Star graph BTDW walk polynomials (Theorem 5.2):
      `Papers.arxiv_2012_02999.starEta`, `Papers.arxiv_2012_02999.starEta_pos`,
      `Papers.arxiv_2012_02999.starEta_nonneg`, `Papers.arxiv_2012_02999.starEta_boundary_zeros`,
      `Papers.arxiv_2012_02999.starEvenMatrix`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_odd`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_even_eq_starEvenMatrix`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_even_sum`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_odd`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_sum`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv`,
      `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv_real`,
      `Papers.arxiv_2012_02999.starGraph_fin_three_neg_one_printed_inv_ne`,
      `Papers.arxiv_2012_02999.nonbacktrackingWalkMatrix_starGraph_eq_zero_of_three_le`.
  - Star graph BTDW Katz centrality and asymptotics (Corollary 5.3, lines 933–972) are
    formalized in `Papers/arxiv_2012_02999/StarKatz.lean`.
  - Regular undirected graphs (lines 978–998) are formalized in
    `Papers/arxiv_2012_02999/RegularGraphs.lean`.

## Source clarifications

1. **Implicit standing hypotheses in star-graph even-walk closed form (Theorem 5.2(ii),
   line 916, and Appendix A line 1692)**:
   Under the paper's standing assumptions $0 \le \theta \le 1$ (so $0 < \theta \le 1$ when
   $\theta \ne 0$) and $m \ge 1$ (stars with leaves), $\eta = \theta(\theta + m - 1) > 0$ holds
   automatically. To make the Lean 4 statements self-contained without implicit standing
   assumptions, `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_sum` proves the
   division-free sum formula unconditionally for all $k \ge 1$, $m \ge 0$, and $\theta$ in any
   commutative ring, `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv`
   establishes the inverted closed form for all $k \ge 1$ under explicit non-degeneracy
   hypotheses ($\theta \ne 0$, $\theta + m - 1 \ne 0$, $1 \le m$), and
   `Papers.arxiv_2012_02999.backtrackWalkMatrix_starGraph_fin_even_inv_real` establishes the real
   positive-weight case for $m \ge 1$ and $\theta > 0$.
-/

@[expose] public section

open Filter Finset Function
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2012_02999

/-! ### 1. Star Graph `S_{1,m}` Walk Polynomials (Theorem 5.2, Appendix A) -/

section StarGraph

/-- The star-graph two-step effective parameter `η = θ * (θ + m - 1)` in a ring `R`. -/
def starEta {R : Type*} [Ring R] (m : ℕ) (θ : R) : R :=
  θ * (θ + (m : R) - 1)

/-- Definitional unfolding of `BTDW.starEta`. -/
lemma starEta_def {R : Type*} [Ring R] (m : ℕ) (θ : R) :
    starEta m θ = θ * (θ + (m : R) - 1) := rfl

/-- Evaluation of `BTDW.starEta` at `θ = 0`. -/
@[simp] theorem starEta_zero_right {R : Type*} [Ring R] (m : ℕ) : starEta m (0 : R) = 0 := by
  simp [starEta_def]

/-- Evaluation of `BTDW.starEta` at `θ = 1`. -/
@[simp] theorem starEta_one_right {R : Type*} [Ring R] (m : ℕ) :
    starEta m (1 : R) = (m : R) := by
  simp [starEta_def]

/-- Positivity of `BTDW.starEta m θ` for `1 ≤ m` and `0 < θ` over `ℝ`. -/
theorem starEta_pos {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 < θ) : 0 < starEta m θ := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [starEta_def]
  exact mul_pos hθ (by linarith)

/-- Nonnegativity of `BTDW.starEta m θ` for `1 ≤ m` and `0 ≤ θ` over `ℝ`. -/
theorem starEta_nonneg {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ starEta m θ := by
  rcases hθ.eq_or_lt with rfl | hpos
  · simp
  · exact (starEta_pos hm hpos).le

/-- Boundary witness: `starEta 0 (1 : ℝ) = 0` on the degenerate 1-vertex star `S_{1,0}` (`m = 0`),
and `starEta 2 (-1 : ℝ) = 0` for negative weight `θ = -1` on `S_{1,2}`. -/
theorem starEta_boundary_zeros :
    starEta 0 (1 : ℝ) = 0 ∧ starEta 2 (-1 : ℝ) = 0 := by
  norm_num [starEta_def]

/-- Closed-form matrix value for even-length BTDW walks on `(SimpleGraph.starGraph r).toDigraph`:
at index `k` (corresponding to walk length `2 * (k + 1)`), `starEvenMatrix r m θ k` has `(r, r)`
entry `m * θ * η ^ k`, distinct-leaf entries `∑ j ≤ k, η ^ (k - j) * (-(1 - θ) * θ) ^ j`, and
leaf-diagonal entries `∑ j ≤ k, η ^ (k - j) * (-(1 - θ) * θ) ^ j - (1 - θ) * (-(1 - θ) * θ) ^ k`. -/
def starEvenMatrix {V : Type*} [DecidableEq V] {R : Type*} [CommRing R] (r : V) (m : ℕ)
    (θ : R) (k : ℕ) : Matrix V V R :=
  let η : R := starEta m θ
  let ζ : R := -(1 - θ) * θ
  let S : R := ∑ j ∈ Finset.range (k + 1), η ^ (k - j) * ζ ^ j
  Matrix.of fun u v ↦
    if u = r ∧ v = r then (m : R) * θ * η ^ k
    else if u ≠ r ∧ v ≠ r then S - if u = v then (1 - θ) * ζ ^ k else 0
    else 0

/-- Definitional unfolding of `BTDW.starEvenMatrix`. -/
lemma starEvenMatrix_def {V : Type*} [DecidableEq V] {R : Type*} [CommRing R] (r : V) (m : ℕ)
    (θ : R) (k : ℕ) :
    starEvenMatrix r m θ k =
      Matrix.of fun u v ↦
        if u = r ∧ v = r then (m : R) * θ * starEta m θ ^ k
        else if u ≠ r ∧ v ≠ r then
          (∑ j ∈ Finset.range (k + 1), starEta m θ ^ (k - j) * (-(1 - θ) * θ) ^ j) -
            if u = v then (1 - θ) * (-(1 - θ) * θ) ^ k else 0
        else 0 := rfl

/-- Entrywise evaluation of `BTDW.starEvenMatrix`. -/
@[simp, grind =] theorem starEvenMatrix_apply {V : Type*} [DecidableEq V] {R : Type*}
    [CommRing R] (r : V) (m : ℕ) (θ : R) (k : ℕ) (u v : V) :
    starEvenMatrix r m θ k u v =
      if u = r ∧ v = r then (m : R) * θ * starEta m θ ^ k
      else if u ≠ r ∧ v ≠ r then
        (∑ j ∈ Finset.range (k + 1), starEta m θ ^ (k - j) * (-(1 - θ) * θ) ^ j) -
          if u = v then (1 - θ) * (-(1 - θ) * θ) ^ k else 0
      else 0 := rfl

section GeneralStar
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_ne_center_eq (r : V) {m : ℕ} (hcard : Fintype.card V = m + 1) :
    (#(Finset.univ.filter fun w : V ↦ w ≠ r) : ℕ) = m := by
  have hsub : (Finset.univ.filter fun w : V ↦ w ≠ r) = Finset.univ.erase r := by
    ext w; simp
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard]
  omega

private lemma sum_ne_center_const (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) (c : R) :
    (∑ w : V, if w ≠ r then c else 0) = (m : R) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_ne_center_eq r hcard]

private lemma starGraph_adjMatrix_sq (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) :
    ((SimpleGraph.starGraph r).adjMatrix R ^ 2) =
      Matrix.of fun u v ↦
        if u = r ∧ v = r then (m : R)
        else if u ≠ r ∧ v ≠ r then 1
        else 0 := by
  ext u v
  rw [sq, Matrix.mul_apply, Matrix.of_apply]
  by_cases hur : u = r <;> by_cases hvr : v = r
  · rw [hur, hvr]
    simp only [and_self, ↓reduceIte]
    have hsum : (∑ x : V,
        (SimpleGraph.starGraph r).adjMatrix R r x *
          (SimpleGraph.starGraph r).adjMatrix R x r) =
        ∑ x : V, if x ≠ r then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj]
      by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr, Ne.symm hxr]
    rw [hsum, sum_ne_center_const r hcard (1 : R), mul_one]
  · rw [hur]
    simp only [true_and, hvr, ↓reduceIte]
    have h0 : (∑ x : V,
        (SimpleGraph.starGraph r).adjMatrix R r x *
          (SimpleGraph.starGraph r).adjMatrix R x v) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj]
      by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr, Ne.symm hxr, hvr]
    simpa [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj] using h0
  · rw [hvr]
    simp only [hur, false_and, ↓reduceIte]
    have h0 : (∑ x : V,
        (SimpleGraph.starGraph r).adjMatrix R u x *
          (SimpleGraph.starGraph r).adjMatrix R x r) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj]
      by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr, hur]
    simpa [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj] using h0
  · simp only [hur, hvr, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
    rw [Finset.sum_eq_single r]
    · simp [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hur, hvr, Ne.symm hvr]
    · intro x _ hxr
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hxr, hur, hvr]
    · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma starGraph_deg_diag (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) :
    (Matrix.diagonal fun u : V ↦ ((SimpleGraph.starGraph r).degree u : R)) =
      Matrix.diagonal fun u : V ↦ if u = r then (m : R) else 1 := by
  ext u v
  simp only [Matrix.diagonal_apply]
  split_ifs with huv hur
  · subst huv hur
    rw [SimpleGraph.degree_starGraph_center, hcard]
    simp
  · rw [SimpleGraph.degree_starGraph_of_ne_center hur]
    simp
  · rfl

private lemma starGraph_B_eq (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) (θ : R) :
    (1 - θ) • (1 : Matrix V V R) -
        Matrix.diagonal (fun u : V ↦ ((SimpleGraph.starGraph r).degree u : R)) =
      Matrix.diagonal fun u : V ↦ if u = r then -(θ + (m : R) - 1) else -θ := by
  rw [starGraph_deg_diag r hcard]
  ext u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  split_ifs with huv hur
  · subst huv; ring
  · subst huv; ring
  · ring

private lemma starGraph_q2_eq (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) (θ : R) :
    (SimpleGraph.starGraph r).toDigraph.backtrackWalkMatrix θ 2 = starEvenMatrix r m θ 0 := by
  rw [Digraph.backtrackWalkMatrix_two, SimpleGraph.adjMatrix_toDigraph,
    Digraph.returnDegMatrix_toDigraph, starGraph_adjMatrix_sq r hcard,
    starGraph_deg_diag r hcard]
  ext u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply,
    smul_eq_mul, starEvenMatrix_apply]
  have hS0 : (∑ j ∈ Finset.range (0 + 1), starEta m θ ^ (0 - j) * (-(1 - θ) * θ) ^ j) = 1 := by
    rw [show Finset.range (0 + 1) = {0} from rfl, Finset.sum_singleton]
    simp
  rw [hS0, pow_zero, mul_one, pow_zero, mul_one]
  by_cases hur : u = r <;> by_cases hvr : v = r
  · rw [hur, hvr]; simp; ring
  · rw [hur]; simp [hvr, Ne.symm hvr]
  · rw [hvr]; simp [hur]
  · by_cases huv : u = v
    · rw [huv]; simp [hvr]
    · simp [hur, hvr, huv]

private lemma sum_range_succ_pow_sub_mul_pow {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1 + 1), a ^ (n + 1 - j) * b ^ j) =
      a * (∑ j ∈ Finset.range (n + 1), a ^ (n - j) * b ^ j) + b ^ (n + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← mul_assoc, ← pow_succ', show n - j + 1 = n + 1 - j by omega]

/-- Exact polynomial identity linking star-graph geometric walk sums to `starEta m θ ^ (k + 1)`. -/
theorem sum_range_starEta_mul_zeta {R : Type*} [CommRing R] (m : ℕ) (θ : R) (k : ℕ) :
    (m : R) * (∑ j ∈ Finset.range (k + 1), starEta m θ ^ (k - j) * (-(1 - θ) * θ) ^ j) -
        (1 - θ) * (-(1 - θ) * θ) ^ k -
        (1 - θ) * (θ + (m : R) - 1) * starEta m θ ^ k =
      starEta m θ ^ (k + 1) := by
  let η : R := starEta m θ
  let ζ : R := -(1 - θ) * θ
  have hη : η = θ * (θ + (m : R) - 1) := rfl
  have hζ : ζ = -(1 - θ) * θ := rfl
  let F : ℕ → R := fun n ↦
    (m : R) * (∑ j ∈ Finset.range (n + 1), η ^ (n - j) * ζ ^ j) -
      (1 - θ) * ζ ^ n - (1 - θ) * (θ + (m : R) - 1) * η ^ n
  change F k = η ^ (k + 1)
  have hrec : ∀ n : ℕ, F n = η ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      dsimp only [F]
      rw [show Finset.range (0 + 1) = {0} from rfl, Finset.sum_singleton]
      simp only [tsub_zero, pow_zero, mul_one, hη]
      ring
    | succ n ih =>
      have hsplit := sum_range_succ_pow_sub_mul_pow η ζ n
      have hcoef : (m : R) * ζ + η * (1 - θ) - (1 - θ) * ζ = 0 := by
        rw [hη, hζ]; ring
      change (m : R) * (∑ j ∈ Finset.range (n + 1 + 1), η ^ (n + 1 - j) * ζ ^ j) -
          (1 - θ) * ζ ^ (n + 1) - (1 - θ) * (θ + (m : R) - 1) * η ^ (n + 1) =
        η ^ (n + 1 + 1)
      have ih' : (m : R) * (∑ j ∈ Finset.range (n + 1), η ^ (n - j) * ζ ^ j) -
          (1 - θ) * ζ ^ n - (1 - θ) * (θ + (m : R) - 1) * η ^ n = η ^ (n + 1) := ih
      calc (m : R) * (∑ j ∈ Finset.range (n + 1 + 1), η ^ (n + 1 - j) * ζ ^ j) -
            (1 - θ) * ζ ^ (n + 1) - (1 - θ) * (θ + (m : R) - 1) * η ^ (n + 1)
          = η * ((m : R) * (∑ j ∈ Finset.range (n + 1), η ^ (n - j) * ζ ^ j) -
              (1 - θ) * ζ ^ n - (1 - θ) * (θ + (m : R) - 1) * η ^ n) +
              ((m : R) * ζ + η * (1 - θ) - (1 - θ) * ζ) * ζ ^ n := by
            rw [hsplit, pow_succ ζ n, pow_succ η n]; ring
        _ = η * η ^ (n + 1) + 0 * ζ ^ n := by rw [ih', hcoef]
        _ = η ^ (n + 1 + 1) := by rw [zero_mul, add_zero, pow_succ' η (n + 1)]
  exact hrec k

private lemma starGraph_even_step_odd_aux (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) (θ : R) (k : ℕ) :
    let A := (SimpleGraph.starGraph r).adjMatrix R
    let B := (1 - θ) • (1 : Matrix V V R) -
      Matrix.diagonal fun u : V ↦ ((SimpleGraph.starGraph r).degree u : R)
    let η := starEta m θ
    starEvenMatrix r m θ k * A + (1 - θ) • (η ^ k • A * B) = η ^ (k + 1) • A := by
  intro A B η
  have hB := starGraph_B_eq r hcard θ
  have hmain := sum_range_starEta_mul_zeta m θ k
  let ζ : R := -(1 - θ) * θ
  let S : R := ∑ j ∈ Finset.range (k + 1), η ^ (k - j) * ζ ^ j
  have hη : η = θ * (θ + (m : R) - 1) := rfl
  have hB_diag : ∀ x y : V, B x y =
      if x = y then (if x = r then -(θ + (m : R) - 1) else -θ) else 0 := fun x y ↦ by
    change ((1 - θ) • (1 : Matrix V V R) -
      Matrix.diagonal fun w : V ↦ ((SimpleGraph.starGraph r).degree w : R)) x y = _
    rw [hB, Matrix.diagonal_apply]
  have hE_def : ∀ u v : V, starEvenMatrix r m θ k u v =
      if u = r ∧ v = r then (m : R) * θ * η ^ k
      else if u ≠ r ∧ v ≠ r then S - if u = v then (1 - θ) * ζ ^ k else 0 else 0 := fun u v ↦
    starEvenMatrix_apply r m θ k u v
  ext u v
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  change (∑ x : V, starEvenMatrix r m θ k u x * A x v) +
      (1 - θ) * ∑ x : V, (η ^ k * A u x) * B x v = η ^ (k + 1) * A u v
  simp_rw [hE_def]
  by_cases hur : u = r <;> by_cases hvr : v = r
  · rw [hur, hvr]
    have h1 : (∑ x : V,
        (if r = r ∧ x = r then (m : R) * θ * η ^ k
          else if r ≠ r ∧ x ≠ r then S - if r = x then (1 - θ) * ζ ^ k else 0 else 0) *
          A x r) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxr : x = r
      · rw [hxr]; simp [A, SimpleGraph.adjMatrix_apply]
      · simp [hxr]
    have h2 : (∑ x : V, η ^ k * A r x * B x r) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hB_diag]
      by_cases hxr : x = r
      · rw [hxr]; simp [A, SimpleGraph.adjMatrix_apply]
      · simp [hxr]
    have hA_rr : A r r = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
    rw [h1, h2, hA_rr, mul_zero, mul_zero, add_zero]
  · rw [hur]
    have h1 : (∑ x : V,
        (if r = r ∧ x = r then (m : R) * θ * η ^ k
          else if r ≠ r ∧ x ≠ r then S - if r = x then (1 - θ) * ζ ^ k else 0 else 0) *
          A x v) = (m : R) * θ * η ^ k := by
      rw [Finset.sum_eq_single r]
      · simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hvr, Ne.symm hvr]
      · intro x _ hxr; simp [hxr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have h2 : (∑ x : V, η ^ k * A r x * B x v) = -(η ^ k * θ) := by
      rw [Finset.sum_eq_single v]
      · rw [hB_diag v v]
        simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hvr, Ne.symm hvr]
      · intro x _ hxv; rw [hB_diag x v]; simp [hxv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    have hA_rv : A r v = 1 := by
      simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hvr, Ne.symm hvr]
    rw [h1, h2, hA_rv, mul_one, pow_succ, hη]
    ring
  · rw [hvr]
    have h1 : (∑ x : V,
        (if u = r ∧ x = r then (m : R) * θ * η ^ k
          else if u ≠ r ∧ x ≠ r then S - if u = x then (1 - θ) * ζ ^ k else 0 else 0) *
          A x r) = (m : R) * S - (1 - θ) * ζ ^ k := by
      have hterm : ∀ x : V,
          (if u = r ∧ x = r then (m : R) * θ * η ^ k
            else if u ≠ r ∧ x ≠ r then
              S - if u = x then (1 - θ) * ζ ^ k else 0 else 0) * A x r =
            (if x ≠ r then S else 0) - if x = u then (1 - θ) * ζ ^ k else 0 := fun x ↦ by
        by_cases hxr : x = r
        · rw [hxr]
          have hArr : A r r = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
          simp [Ne.symm hur, hArr]
        · by_cases hxu : x = u
          · rw [hxu]
            have hAx : A u r = 1 := by
              simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hur]
            simp [hur, hAx]
          · have hAx : A x r = 1 := by
              simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hxr]
            simp [hxr, hur, hAx, hxu, Ne.symm hxu]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_sub_distrib,
        sum_ne_center_const r hcard S, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ x : V, η ^ k * A u x * B x r) = -(η ^ k * (θ + (m : R) - 1)) := by
      rw [Finset.sum_eq_single r]
      · rw [hB_diag r r]
        simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hur]
        ring
      · intro x _ hxr; rw [hB_diag x r]; simp [hxr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hA_ur : A u r = 1 := by
      simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hur]
    rw [h1, h2, hA_ur, mul_one]
    change (m : R) * S - (1 - θ) * ζ ^ k +
        (1 - θ) * -(η ^ k * (θ + (m : R) - 1)) = η ^ (k + 1)
    linear_combination hmain
  · have h1 : (∑ x : V,
        (if u = r ∧ x = r then (m : R) * θ * η ^ k
          else if u ≠ r ∧ x ≠ r then S - if u = x then (1 - θ) * ζ ^ k else 0 else 0) *
          A x v) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxr : x = r
      · rw [hxr]; simp [hur]
      · simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hxr, hvr]
    have h2 : (∑ x : V, η ^ k * A u x * B x v) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hB_diag x v]
      by_cases hxv : x = v
      · rw [hxv]; simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hur, hvr]
      · simp [hxv]
    have hA_uv : A u v = 0 := by
      simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, hur, hvr]
    rw [h1, h2, hA_uv, mul_zero, mul_zero, add_zero]

private lemma starGraph_even_step_even_aux (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) (θ : R) (k : ℕ) :
    let A := (SimpleGraph.starGraph r).adjMatrix R
    let B := (1 - θ) • (1 : Matrix V V R) -
      Matrix.diagonal fun u : V ↦ ((SimpleGraph.starGraph r).degree u : R)
    let η := starEta m θ
    η ^ (k + 1) • A * A + (1 - θ) • (starEvenMatrix r m θ k * B) =
      starEvenMatrix r m θ (k + 1) := by
  intro A B η
  have hB := starGraph_B_eq r hcard θ
  have hA2 := starGraph_adjMatrix_sq (R := R) r hcard
  let ζ : R := -(1 - θ) * θ
  let S : R := ∑ j ∈ Finset.range (k + 1), η ^ (k - j) * ζ ^ j
  have hS_split : (∑ j ∈ Finset.range (k + 1 + 1), η ^ (k + 1 - j) * ζ ^ j) =
      η * S + ζ ^ (k + 1) := sum_range_succ_pow_sub_mul_pow η ζ k
  have hη : η = θ * (θ + (m : R) - 1) := rfl
  have hζ : ζ = -(1 - θ) * θ := rfl
  have hB_diag : ∀ x y : V, B x y =
      if x = y then (if x = r then -(θ + (m : R) - 1) else -θ) else 0 := fun x y ↦ by
    change ((1 - θ) • (1 : Matrix V V R) -
      Matrix.diagonal fun w : V ↦ ((SimpleGraph.starGraph r).degree w : R)) x y = _
    rw [hB, Matrix.diagonal_apply]
  have hE_def : ∀ u v : V, starEvenMatrix r m θ k u v =
      if u = r ∧ v = r then (m : R) * θ * η ^ k
      else if u ≠ r ∧ v ≠ r then S - if u = v then (1 - θ) * ζ ^ k else 0 else 0 := fun u v ↦
    starEvenMatrix_apply r m θ k u v
  ext u v
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply]
  change (∑ x : V, (η ^ (k + 1) • A) u x * A x v) +
      (1 - θ) * (∑ x : V, starEvenMatrix r m θ k u x * B x v) =
    starEvenMatrix r m θ (k + 1) u v
  have hsmul_mul : (∑ x : V, (η ^ (k + 1) • A) u x * A x v) =
      η ^ (k + 1) * ∑ x : V, A u x * A x v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hsmul_mul]
  have hA2_uv : (∑ x : V, A u x * A x v) =
      if u = r ∧ v = r then (m : R) else if u ≠ r ∧ v ≠ r then 1 else 0 := by
    simpa only [sq, Matrix.mul_apply, Matrix.of_apply] using congrFun (congrFun hA2 u) v
  rw [hA2_uv]
  simp_rw [hE_def, hB_diag]
  by_cases hur : u = r <;> by_cases hvr : v = r
  · rw [hur, hvr]
    have h2 : (∑ x : V,
        (if r = r ∧ x = r then (m : R) * θ * η ^ k
          else if r ≠ r ∧ x ≠ r then S - if r = x then (1 - θ) * ζ ^ k else 0 else 0) *
          if x = r then (if x = r then -(θ + (m : R) - 1) else -θ) else 0) =
        -((m : R) * θ * η ^ k * (θ + (m : R) - 1)) := by
      rw [Finset.sum_eq_single r]
      · simp; ring
      · intro x _ hxr; simp [hxr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [h2, starEvenMatrix_apply]
    simp only [and_self, ↓reduceIte, pow_succ]
    change η ^ k * η * (m : R) + (1 - θ) * -((m : R) * θ * η ^ k * (θ + (m : R) - 1)) =
      (m : R) * θ * (η ^ k * η)
    rw [hη]
    ring
  · rw [hur]
    have h2 : (∑ x : V,
        (if r = r ∧ x = r then (m : R) * θ * η ^ k
          else if r ≠ r ∧ x ≠ r then S - if r = x then (1 - θ) * ζ ^ k else 0 else 0) *
          if x = v then (if x = r then -(θ + (m : R) - 1) else -θ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxr : x = r
      · rw [hxr]; simp [Ne.symm hvr]
      · simp [hxr]
    rw [h2, starEvenMatrix_apply]
    simp [hvr]
  · rw [hvr]
    have h2 : (∑ x : V,
        (if u = r ∧ x = r then (m : R) * θ * η ^ k
          else if u ≠ r ∧ x ≠ r then S - if u = x then (1 - θ) * ζ ^ k else 0 else 0) *
          if x = r then (if x = r then -(θ + (m : R) - 1) else -θ) else 0) = 0 := by
      rw [Finset.sum_eq_single r]
      · simp [hur]
      · intro x _ hxr; simp [hxr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [h2, starEvenMatrix_apply]
    simp [hur]
  · have h2 : (∑ x : V,
        (if u = r ∧ x = r then (m : R) * θ * η ^ k
          else if u ≠ r ∧ x ≠ r then
            S - if u = x then (1 - θ) * ζ ^ k else 0 else 0) *
          if x = v then (if x = r then -(θ + (m : R) - 1) else -θ) else 0) =
        (S - if u = v then (1 - θ) * ζ ^ k else 0) * (-θ) := by
      rw [Finset.sum_eq_single v]
      · simp [hur, hvr]
      · intro x _ hxv; simp [hxv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    rw [h2, starEvenMatrix_apply]
    simp only [hur, hvr, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
    change η ^ (k + 1) * 1 +
        (1 - θ) * ((S - if u = v then (1 - θ) * ζ ^ k else 0) * -θ) =
        (∑ j ∈ Finset.range (k + 1 + 1), η ^ (k + 1 - j) * ζ ^ j) -
          if u = v then (1 - θ) * ζ ^ (k + 1) else 0
    have hS_step : η ^ (k + 1) + (1 - θ) * (S * -θ) = η * S + ζ ^ (k + 1) := by
      have hS_mul : (η - ζ) * S = η ^ (k + 1) - ζ ^ (k + 1) := by
        have hgeom : ∀ n : ℕ, (η - ζ) * (∑ j ∈ Finset.range (n + 1), η ^ (n - j) * ζ ^ j) =
            η ^ (n + 1) - ζ ^ (n + 1) := by
          intro n
          induction n with
          | zero =>
            rw [show Finset.range (0 + 1) = {0} from rfl, Finset.sum_singleton]
            simp only [tsub_zero, pow_zero, mul_one, zero_add, pow_one]
          | succ n ihn =>
            rw [sum_range_succ_pow_sub_mul_pow η ζ n, mul_add, mul_left_comm, ihn,
              pow_succ' η (n + 1), pow_succ' ζ (n + 1)]
            ring
        exact hgeom k
      have hS_lin : (η - ζ) * S = η * S - (1 - θ) * (S * -θ) := by
        rw [hζ]; ring
      linear_combination -hS_mul + hS_lin
    rw [hS_split, mul_one]
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte]
      have hrem : -(1 - θ) * ((1 - θ) * ζ ^ k * -θ) = -((1 - θ) * ζ ^ (k + 1)) := by
        rw [pow_succ ζ k, hζ]; ring
      linear_combination hS_step + hrem
    · simp only [huv, ↓reduceIte, sub_zero]
      exact hS_step

private lemma starGraph_odd_and_even_aux (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) (θ : R) :
    ∀ k : ℕ,
      (SimpleGraph.starGraph r).toDigraph.backtrackWalkMatrix θ (2 * k + 1) =
        starEta m θ ^ k • (SimpleGraph.starGraph r).adjMatrix R ∧
      (SimpleGraph.starGraph r).toDigraph.backtrackWalkMatrix θ (2 * (k + 1)) =
        starEvenMatrix r m θ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, starGraph_q2_eq r hcard θ⟩
    simp only [mul_zero, zero_add, pow_zero, one_smul, Digraph.backtrackWalkMatrix_one,
      SimpleGraph.adjMatrix_toDigraph]
  | succ k ih =>
    have hrec_odd := (SimpleGraph.starGraph r).backtrackWalkMatrix_toDigraph_add_three θ (2 * k)
    have hrec_even :=
      (SimpleGraph.starGraph r).backtrackWalkMatrix_toDigraph_add_three θ (2 * k + 1)
    have hodd : (SimpleGraph.starGraph r).toDigraph.backtrackWalkMatrix θ (2 * (k + 1) + 1) =
        starEta m θ ^ (k + 1) • (SimpleGraph.starGraph r).adjMatrix R := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hrec_odd,
        show 2 * k + 2 = 2 * (k + 1) by omega, ih.2, ih.1]
      exact starGraph_even_step_odd_aux r hcard θ k
    refine ⟨hodd, ?_⟩
    change (SimpleGraph.starGraph r).toDigraph.backtrackWalkMatrix θ (2 * k + 1 + 3) = _
    rw [hrec_even, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hodd, ih.2]
    exact starGraph_even_step_even_aux r hcard θ k

/-- **Star-graph odd-length BTDW walk matrix**:
on any finite star graph `SimpleGraph.starGraph r` with `Fintype.card V = m + 1`, for every
`k : ℕ` and `θ` in a commutative ring `R`,
`(SimpleGraph.starGraph r).toDigraph.backtrackWalkMatrix θ (2 * k + 1) = starEta m θ ^ k • A`. -/
theorem backtrackWalkMatrix_starGraph_odd (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) (θ : R) (k : ℕ) :
    (SimpleGraph.starGraph r).toDigraph.backtrackWalkMatrix θ (2 * k + 1) =
      starEta m θ ^ k • (SimpleGraph.starGraph r).adjMatrix R :=
  (starGraph_odd_and_even_aux r hcard θ k).1

/-- Entrywise explicit formula for even-length BTDW walk matrices on any finite star graph
`SimpleGraph.starGraph r` with `Fintype.card V = m + 1`, for every `θ` in a commutative ring `R`
and `k ≥ 1`. -/
theorem backtrackWalkMatrix_starGraph_even_eq_starEvenMatrix (r : V) {R : Type*} [CommRing R]
    {m : ℕ} (hcard : Fintype.card V = m + 1) (θ : R) {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.starGraph r).toDigraph.backtrackWalkMatrix θ (2 * k) =
      starEvenMatrix r m θ (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  exact (starGraph_odd_and_even_aux r hcard θ n).2

/-- **Division-free star-graph even-length BTDW walk polynomial**:
on any finite star graph `SimpleGraph.starGraph r` with `Fintype.card V = m + 1`, for every
`k ≥ 1` and `θ` in any commutative ring `R`, letting `A` be the adjacency matrix, `D` the degree
diagonal matrix, and `B = (1 - θ) • 1 - D`,
`q_{2k}(A) = A ^ 2 * ∑ j ∈ range k, starEta m θ ^ (k - 1 - j) • ((1 - θ) • B) ^ j -`
`(1 - θ) ^ k • (D * B ^ (k - 1))`. -/
theorem backtrackWalkMatrix_starGraph_even_sum (r : V) {R : Type*} [CommRing R] {m : ℕ}
    (hcard : Fintype.card V = m + 1) (θ : R) {k : ℕ} (hk : 1 ≤ k) :
    let A := (SimpleGraph.starGraph r).adjMatrix R
    let D := Matrix.diagonal fun u : V ↦ ((SimpleGraph.starGraph r).degree u : R)
    let B := (1 - θ) • (1 : Matrix V V R) - D
    (SimpleGraph.starGraph r).toDigraph.backtrackWalkMatrix θ (2 * k) =
      A ^ 2 * (∑ j ∈ Finset.range k, starEta m θ ^ (k - 1 - j) • ((1 - θ) • B) ^ j) -
        (1 - θ) ^ k • (D * B ^ (k - 1)) := by
  intro A D B
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  rw [backtrackWalkMatrix_starGraph_even_eq_starEvenMatrix r hcard θ (by omega),
    Nat.add_sub_cancel]
  have hB_diag : B = Matrix.diagonal fun u : V ↦ if u = r then -(θ + (m : R) - 1) else -θ :=
    starGraph_B_eq r hcard θ
  have hB_pow : ∀ p : ℕ, B ^ p =
      Matrix.diagonal fun u : V ↦ (if u = r then -(θ + (m : R) - 1) else -θ) ^ p := by
    intro p
    rw [hB_diag, Matrix.diagonal_pow]
    rfl
  have hD_diag : D = Matrix.diagonal fun u : V ↦ if u = r then (m : R) else 1 :=
    starGraph_deg_diag r hcard
  have hA2 := starGraph_adjMatrix_sq (R := R) r hcard
  have hpow_B : ∀ j : ℕ, ((1 - θ) • B) ^ j =
      Matrix.diagonal fun u : V ↦
        if u = r then (-(1 - θ) * (θ + (m : R) - 1)) ^ j else (-(1 - θ) * θ) ^ j := by
    intro j
    rw [smul_pow, hB_pow j]
    ext u v
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with huv hur
    · subst huv; rw [← mul_pow]; congr 1; ring
    · subst huv; rw [← mul_pow]; congr 1; ring
    · exact mul_zero _
  have hsum_B : (∑ j ∈ Finset.range (n + 1), starEta m θ ^ (n - j) • ((1 - θ) • B) ^ j) =
      Matrix.diagonal fun u : V ↦
        if u = r then
          ∑ j ∈ Finset.range (n + 1),
            starEta m θ ^ (n - j) * (-(1 - θ) * (θ + (m : R) - 1)) ^ j
        else
          ∑ j ∈ Finset.range (n + 1), starEta m θ ^ (n - j) * (-(1 - θ) * θ) ^ j := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, hpow_B, Matrix.diagonal_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      by_cases hur : u = r
      · simp [hur]
      · simp [hur]
    · simp [huv]
  rw [hsum_B, hA2, hD_diag, hB_pow n]
  ext u v
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [starEvenMatrix_apply, Matrix.of_apply, Matrix.diagonal_apply]
  let η : R := starEta m θ
  let ζ : R := -(1 - θ) * θ
  let σ : R := -(1 - θ) * (θ + (m : R) - 1)
  have h1 : (∑ x : V,
      (if u = r ∧ x = r then (m : R) else if u ≠ r ∧ x ≠ r then 1 else 0) *
        if x = v then
          if x = r then ∑ j ∈ Finset.range (n + 1), η ^ (n - j) * σ ^ j
          else ∑ j ∈ Finset.range (n + 1), η ^ (n - j) * ζ ^ j
        else 0) =
      (if u = r ∧ v = r then (m : R) else if u ≠ r ∧ v ≠ r then 1 else 0) *
        if v = r then ∑ j ∈ Finset.range (n + 1), η ^ (n - j) * σ ^ j
        else ∑ j ∈ Finset.range (n + 1), η ^ (n - j) * ζ ^ j := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hxv; simp [hxv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have h2 : (∑ x : V,
      (if u = x then if u = r then (m : R) else 1 else 0) *
        if x = v then (if x = r then -(θ + (m : R) - 1) else -θ) ^ n else 0) =
      if u = v then
        (if u = r then (m : R) else 1) * (if u = r then -(θ + (m : R) - 1) else -θ) ^ n
      else 0 := by
    rw [Finset.sum_eq_single v]
    · by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    · intro x _ hxv; simp [hxv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  rw [h1, h2]
  by_cases hur : u = r <;> by_cases hvr : v = r
  · rw [hur, hvr]
    simp only [and_self, ↓reduceIte]
    have hdiag_r : (m : R) * (∑ j ∈ Finset.range (n + 1), η ^ (n - j) * σ ^ j) -
        (1 - θ) ^ (n + 1) * ((m : R) * (-(θ + (m : R) - 1)) ^ n) =
        (m : R) * θ * η ^ n := by
      have hsub : ∀ p : ℕ,
          (∑ j ∈ Finset.range (p + 1), η ^ (p - j) * σ ^ j) -
            (1 - θ) ^ (p + 1) * (-(θ + (m : R) - 1)) ^ p = θ * η ^ p := by
        intro p
        induction p with
        | zero =>
          simp only [Finset.sum_singleton, tsub_zero, pow_zero, mul_one,
            show Finset.range 1 = {0} from rfl]
          ring
        | succ p ihp =>
          have hsp := sum_range_succ_pow_sub_mul_pow η σ p
          have hσ_mul : (1 - θ) ^ (p + 1 + 1) * (-(θ + (m : R) - 1)) ^ (p + 1) =
              σ ^ (p + 1) * (1 - θ) := by
            have hσ_eq : σ = (1 - θ) * (-(θ + (m : R) - 1)) := by dsimp [σ]; ring
            rw [hσ_eq, mul_pow, pow_succ' (1 - θ) (p + 1)]
            ring
          have hmul_ih : η * (θ * η ^ p) = θ * η ^ (p + 1) := by rw [pow_succ' η p]; ring
          have hσ_term : σ ^ (p + 1) = (1 - θ) ^ (p + 1) * (-(θ + (m : R) - 1)) ^ (p + 1) := by
            have hσ_eq : σ = (1 - θ) * (-(θ + (m : R) - 1)) := by dsimp [σ]; ring
            rw [hσ_eq, mul_pow]
          calc (∑ j ∈ Finset.range (p + 1 + 1), η ^ (p + 1 - j) * σ ^ j) -
                (1 - θ) ^ (p + 1 + 1) * (-(θ + (m : R) - 1)) ^ (p + 1)
              = η * ((∑ j ∈ Finset.range (p + 1), η ^ (p - j) * σ ^ j) -
                    (1 - θ) ^ (p + 1) * (-(θ + (m : R) - 1)) ^ p) +
                  η * ((1 - θ) ^ (p + 1) * (-(θ + (m : R) - 1)) ^ p) +
                  σ ^ (p + 1) - σ ^ (p + 1) * (1 - θ) := by
                rw [hsp, hσ_mul]; ring
            _ = η * (θ * η ^ p) +
                  (η + θ * (-(θ + (m : R) - 1))) *
                    ((1 - θ) ^ (p + 1) * (-(θ + (m : R) - 1)) ^ p) := by
                rw [ihp, hσ_term, pow_succ (-(θ + (m : R) - 1)) p]
                have hη_eq : η = θ * (θ + (m : R) - 1) := rfl
                rw [hη_eq]
                ring
            _ = θ * η ^ (p + 1) := by
                have hzero : η + θ * (-(θ + (m : R) - 1)) = 0 := by
                  have hη_eq : η = θ * (θ + (m : R) - 1) := rfl
                  rw [hη_eq]; ring
                rw [hzero, zero_mul, add_zero, hmul_ih]
      calc (m : R) * (∑ j ∈ Finset.range (n + 1), η ^ (n - j) * σ ^ j) -
            (1 - θ) ^ (n + 1) * ((m : R) * (-(θ + (m : R) - 1)) ^ n)
          = (m : R) * ((∑ j ∈ Finset.range (n + 1), η ^ (n - j) * σ ^ j) -
              (1 - θ) ^ (n + 1) * (-(θ + (m : R) - 1)) ^ n) := by ring
        _ = (m : R) * (θ * η ^ n) := by rw [hsub n]
        _ = (m : R) * θ * η ^ n := by ring
    exact hdiag_r.symm
  · rw [hur]; simp [hvr, Ne.symm hvr]
  · rw [hvr]; simp [hur]
  · simp only [hur, hvr, and_self, ↓reduceIte, ne_eq, not_false_eq_true, one_mul]
    by_cases huv : u = v
    · rw [huv]
      simp only [↓reduceIte]
      have hζ_eq : (1 - θ) ^ (n + 1) * (-θ) ^ n = (1 - θ) * ζ ^ n := by
        have hζ' : ζ = (1 - θ) * (-θ) := by dsimp [ζ]; ring
        rw [hζ', mul_pow, pow_succ' (1 - θ) n]
        ring
      change (∑ j ∈ Finset.range (n + 1), η ^ (n - j) * ζ ^ j) - (1 - θ) * ζ ^ n =
        (∑ j ∈ Finset.range (n + 1), η ^ (n - j) * ζ ^ j) - (1 - θ) ^ (n + 1) * (-θ) ^ n
      rw [hζ_eq]
    · simp only [huv, ↓reduceIte, mul_zero, sub_zero]
      rfl

end GeneralStar

section IndexedStarFin

/-- Odd-length BTDW walk matrix on `SimpleGraph.starGraph (0 : Fin (m + 1))` over any commutative
ring `R`: for every `m k : ℕ` and `θ : R`, `q_{2k+1}(A) = starEta m θ ^ k • A`. -/
theorem backtrackWalkMatrix_starGraph_fin_odd (m : ℕ) {R : Type*} [CommRing R] (θ : R) (k : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph.backtrackWalkMatrix θ (2 * k + 1) =
      starEta m θ ^ k • (SimpleGraph.starGraph (0 : Fin (m + 1))).adjMatrix R :=
  backtrackWalkMatrix_starGraph_odd (0 : Fin (m + 1)) (Fintype.card_fin (m + 1)) θ k

/-- Division-free even-length BTDW walk matrix formula on
`SimpleGraph.starGraph (0 : Fin (m + 1))` for every `m : ℕ`, `k ≥ 1`, and `θ` in a commutative
ring `R`. -/
theorem backtrackWalkMatrix_starGraph_fin_even_sum (m : ℕ) {R : Type*} [CommRing R] (θ : R)
    {k : ℕ} (hk : 1 ≤ k) :
    let G := SimpleGraph.starGraph (0 : Fin (m + 1))
    let A := G.adjMatrix R
    let D := Matrix.diagonal fun u : Fin (m + 1) ↦ (G.degree u : R)
    let B := (1 - θ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) - D
    G.toDigraph.backtrackWalkMatrix θ (2 * k) =
      A ^ 2 * (∑ j ∈ Finset.range k, starEta m θ ^ (k - 1 - j) • ((1 - θ) • B) ^ j) -
        (1 - θ) ^ k • (D * B ^ (k - 1)) :=
  backtrackWalkMatrix_starGraph_even_sum (0 : Fin (m + 1)) (Fintype.card_fin (m + 1)) θ hk

/-- **Inverted closed form for star-graph even-length BTDW walk matrices**:
on `SimpleGraph.starGraph (0 : Fin (m + 1))` over a characteristic-zero field `R`, assuming
`1 ≤ m`, `θ ≠ 0`, `θ + (m : R) - 1 ≠ 0`, and `1 ≤ k`, the matrix `1 - C` is invertible (where
`B = (1 - θ) • 1 - D`, `η = starEta m θ`, and `C = ((1 - θ) / η) • B`) and
`q_{2k}(A) = η ^ (k - 1) • A ^ 2 * (1 - C ^ k) * (1 - C)⁻¹ - (1 - θ) ^ k • (D * B ^ (k - 1))`. -/
theorem backtrackWalkMatrix_starGraph_fin_even_inv (m : ℕ) {R : Type*} [Field R] [CharZero R]
    (hm : 1 ≤ m) {θ : R} (hθ : θ ≠ 0) (hmθ : θ + (m : R) - 1 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    let G := SimpleGraph.starGraph (0 : Fin (m + 1))
    let A := G.adjMatrix R
    let D := Matrix.diagonal fun u : Fin (m + 1) ↦ (G.degree u : R)
    let B := (1 - θ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) - D
    let η := starEta m θ
    let C := ((1 - θ) / η) • B
    IsUnit (1 - C) ∧
      G.toDigraph.backtrackWalkMatrix θ (2 * k) =
        η ^ (k - 1) • A ^ 2 * (1 - C ^ k) * (1 - C)⁻¹ -
          (1 - θ) ^ k • (D * B ^ (k - 1)) := by
  intro G A D B η C
  have hη_ne : η ≠ 0 := mul_ne_zero hθ hmθ
  have hm_ne : (m : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_diag : B = Matrix.diagonal fun u : Fin (m + 1) ↦
      if u = 0 then -(θ + (m : R) - 1) else -θ :=
    starGraph_B_eq (0 : Fin (m + 1)) (Fintype.card_fin (m + 1)) θ
  let fC : Fin (m + 1) → R := fun u ↦
    if u = 0 then θ⁻¹ else (m : R) / (θ + (m : R) - 1)
  have h1C : 1 - C = Matrix.diagonal fC := by
    rw [show C = ((1 - θ) / η) • B from rfl, hB_diag]
    ext u v
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul, fC]
    by_cases huv : u = v
    · subst huv
      by_cases hu0 : u = 0
      · simp only [hu0, ↓reduceIte]
        have hη_eq : η = θ * (θ + (m : R) - 1) := rfl
        rw [hη_eq]; field_simp; ring
      · simp only [hu0, ↓reduceIte]
        have hη_eq : η = θ * (θ + (m : R) - 1) := rfl
        rw [hη_eq]; field_simp; ring
    · simp [huv]
  have hfC_ne : ∀ u : Fin (m + 1), fC u ≠ 0 := fun u ↦ by
    by_cases hu0 : u = 0
    · simp only [fC, hu0, ↓reduceIte]; exact inv_ne_zero hθ
    · simp only [fC, hu0, ↓reduceIte]; exact div_ne_zero hm_ne hmθ
  have hunit : IsUnit (1 - C) := by
    rw [h1C]
    refine ⟨⟨Matrix.diagonal fC, Matrix.diagonal (fun u ↦ (fC u)⁻¹), ?_, ?_⟩, rfl⟩
    · ext u v
      simp only [Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv; simp [mul_inv_cancel₀ (hfC_ne u)]
      · simp [huv]
    · ext u v
      simp only [Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv; simp [inv_mul_cancel₀ (hfC_ne u)]
      · simp [huv]
  refine ⟨hunit, ?_⟩
  rw [backtrackWalkMatrix_starGraph_fin_even_sum m θ hk]
  have hgeom : (∑ j ∈ Finset.range k, η ^ (k - 1 - j) • ((1 - θ) • B) ^ j) * (1 - C) =
      η ^ (k - 1) • (1 - C ^ k) := by
    have hC_eq : ((1 - θ) • B) = η • C := by
      rw [show C = ((1 - θ) / η) • B from rfl, smul_smul, mul_div_cancel₀ _ hη_ne]
    rw [hC_eq]
    have hterm : ∀ j ∈ Finset.range k,
        η ^ (k - 1 - j) • (η • C) ^ j = η ^ (k - 1) • C ^ j := fun j hj ↦ by
      have hj_le : j ≤ k - 1 := by
        have := Finset.mem_range.mp hj; omega
      rw [smul_pow, smul_smul, ← pow_add, show k - 1 - j + j = k - 1 by omega]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_mul_assoc]
    congr 1
    clear hterm
    have hgeom_raw : ∀ n : ℕ, (∑ j ∈ Finset.range n, C ^ j) * (1 - C) = 1 - C ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, add_mul, ihn, mul_sub, mul_one, ← pow_succ]
        abel
    exact hgeom_raw k
  have hunit_det : IsUnit (1 - C).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsum_eq : (∑ j ∈ Finset.range k, η ^ (k - 1 - j) • ((1 - θ) • B) ^ j) =
      η ^ (k - 1) • (1 - C ^ k) * (1 - C)⁻¹ := by
    calc (∑ j ∈ Finset.range k, η ^ (k - 1 - j) • ((1 - θ) • B) ^ j)
        = (∑ j ∈ Finset.range k, η ^ (k - 1 - j) • ((1 - θ) • B) ^ j) * 1 := (mul_one _).symm
      _ = (∑ j ∈ Finset.range k, η ^ (k - 1 - j) • ((1 - θ) • B) ^ j) *
            ((1 - C) * (1 - C)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hunit_det]
      _ = ((∑ j ∈ Finset.range k, η ^ (k - 1 - j) • ((1 - θ) • B) ^ j) * (1 - C)) *
            (1 - C)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = η ^ (k - 1) • (1 - C ^ k) * (1 - C)⁻¹ := by rw [hgeom]
  rw [hsum_eq]
  change A ^ 2 * (η ^ (k - 1) • (1 - C ^ k) * (1 - C)⁻¹) - (1 - θ) ^ k • (D * B ^ (k - 1)) =
    η ^ (k - 1) • A ^ 2 * (1 - C ^ k) * (1 - C)⁻¹ - (1 - θ) ^ k • (D * B ^ (k - 1))
  congr 1
  rw [smul_mul_assoc, Matrix.mul_smul, Matrix.mul_assoc, ← smul_mul_assoc, smul_mul_assoc]

/-- Real positive-weight closed form for even-length BTDW walk matrices on
`SimpleGraph.starGraph (0 : Fin (m + 1))`: for `1 ≤ m`, `0 < θ` over `ℝ`, and `1 ≤ k`,
`1 - ((1 - θ) / starEta m θ) • B` is invertible and the inverted geometric-sum formula holds. -/
theorem backtrackWalkMatrix_starGraph_fin_even_inv_real (m : ℕ) (hm : 1 ≤ m) {θ : ℝ}
    (hθ : 0 < θ) {k : ℕ} (hk : 1 ≤ k) :
    let G := SimpleGraph.starGraph (0 : Fin (m + 1))
    let A := G.adjMatrix ℝ
    let D := Matrix.diagonal fun u : Fin (m + 1) ↦ (G.degree u : ℝ)
    let B := (1 - θ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - D
    let η := starEta m θ
    let C := ((1 - θ) / η) • B
    IsUnit (1 - C) ∧
      G.toDigraph.backtrackWalkMatrix θ (2 * k) =
        η ^ (k - 1) • A ^ 2 * (1 - C ^ k) * (1 - C)⁻¹ -
          (1 - θ) ^ k • (D * B ^ (k - 1)) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact backtrackWalkMatrix_starGraph_fin_even_inv m hm hθ.ne' (by linarith) hk

/-- **Degenerate-parameter counterexample on `Fin 3` (`m = 2`, `k = 2`, `θ = -1`)**:
although `θ = -1 ≠ 0`, one has `starEta 2 (-1 : ℝ) = 0`, so under totalized division `/ 0 = 0` the
unguarded inverted expression evaluates `((1 - θ) / η) • B = 0` and fails to equal
`backtrackWalkMatrix θ 4` on `SimpleGraph.starGraph (0 : Fin 3)`. -/
theorem starGraph_fin_three_neg_one_printed_inv_ne :
    let G := SimpleGraph.starGraph (0 : Fin 3)
    let A := G.adjMatrix ℝ
    let D := Matrix.diagonal fun u : Fin 3 ↦ (G.degree u : ℝ)
    let θ : ℝ := -1
    let B := (1 - θ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D
    let η := starEta 2 θ
    let C := ((1 - θ) / η) • B
    θ ≠ 0 ∧ η = 0 ∧
      G.toDigraph.backtrackWalkMatrix θ 4 ≠
        η ^ 1 • A ^ 2 * (1 - C ^ 2) * (1 - C)⁻¹ - (1 - θ) ^ 2 • (D * B ^ 1) := by
  intro G A D θ B η C
  have hη0 : η = 0 := starEta_boundary_zeros.2
  refine ⟨by norm_num, hη0, fun heq ↦ ?_⟩
  have h00 : G.toDigraph.backtrackWalkMatrix θ 4 1 2 =
      ((η ^ 1 • A ^ 2 * (1 - C ^ 2) * (1 - C)⁻¹ - (1 - θ) ^ 2 • (D * B ^ 1)) :
        Matrix (Fin 3) (Fin 3) ℝ) 1 2 :=
    congrFun (congrFun heq 1) 2
  have hq4 : G.toDigraph.backtrackWalkMatrix θ 4 1 2 = 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl,
      backtrackWalkMatrix_starGraph_even_eq_starEvenMatrix (0 : Fin 3) (Fintype.card_fin 3)
        θ (by norm_num)]
    rw [starEvenMatrix_apply]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [Nat.add_one_sub_one, h10, h20, h12, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, sub_zero]
    rw [show Finset.range (1 + 1) = {0, 1} from rfl, Finset.sum_pair (by decide)]
    change starEta 2 θ ^ (1 - 0) * (-(1 - θ) * θ) ^ 0 +
      starEta 2 θ ^ (1 - 1) * (-(1 - θ) * θ) ^ 1 = 2
    rw [show starEta 2 θ = η from rfl, hη0]
    norm_num [θ]
  have hDB : (D * B ^ 1) 1 2 = 0 := by
    rw [pow_one, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx1 : x = 1
    · subst hx1
      have hB12 : B 1 2 = 0 := by simp [B, D]
      rw [hB12, mul_zero]
    · simp [D, Ne.symm hx1]
  have hrhs : ((η ^ 1 • A ^ 2 * (1 - C ^ 2) * (1 - C)⁻¹ - (1 - θ) ^ 2 • (D * B ^ 1)) :
      Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := by
    have h0' : η ^ 1 • A ^ 2 * (1 - C ^ 2) * (1 - C)⁻¹ = 0 := by
      rw [hη0, pow_one, zero_smul, zero_mul, zero_mul]
    rw [h0', zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, hDB, mul_zero, neg_zero]
  rw [hq4, hrhs] at h00
  norm_num at h00

/-- On any finite star graph `SimpleGraph.starGraph r` with `Fintype.card V = m + 1`, all
nonbacktracking walks (`θ = 0`) of length `k ≥ 3` vanish over any commutative ring `R`:
`nonbacktrackingWalkMatrix R k = 0`. -/
theorem nonbacktrackingWalkMatrix_starGraph_eq_zero_of_three_le {V : Type*} [Fintype V]
    (r : V) {m : ℕ} (hcard : Fintype.card V = m + 1) (R : Type*) [CommRing R]
    {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.starGraph r).toDigraph.nonbacktrackingWalkMatrix R k = 0 := by
  classical
  rw [← Digraph.backtrackWalkMatrix_zero_weight]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ht : 2 ≤ t := by omega
    rw [show t + t = 2 * t by omega,
      backtrackWalkMatrix_starGraph_even_eq_starEvenMatrix r hcard (0 : R) (by omega)]
    obtain ⟨s, hs⟩ : ∃ s : ℕ, t - 1 = s + 1 := ⟨t - 2, by omega⟩
    ext u v
    rw [starEvenMatrix_apply, hs, starEta_zero_right]
    have hsum : (∑ j ∈ Finset.range (s + 1 + 1), (0 : R) ^ (s + 1 - j) * (-(1 - (0 : R)) * 0) ^ j) =
        0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · simp [zero_pow hj0]
    rw [hsum]
    by_cases hur : u = r <;> by_cases hvr : v = r
    · subst hur hvr; simp
    · subst hur; simp [hvr]
    · subst hvr; simp [hur]
    · simp [hur, hvr]
  · have ht : t ≠ 0 := by omega
    rw [backtrackWalkMatrix_starGraph_odd r hcard (0 : R) t, starEta_zero_right, zero_pow ht,
      zero_smul]

end IndexedStarFin

end StarGraph

end Papers.arxiv_2012_02999
