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

public import Papers.arxiv_2012_02999.ResolventKatz
public import Papers.arxiv_2012_02999.StarGraphs

/-!
# Star Graph BTDW Katz Centrality, Convergence Radius, and Ratio Asymptotics

This module formalizes Corollary 5.3 (lines 933–972) and the accompanying
Appendix A derivation (lines 1698–1710) of Francesca Arrigo, Desmond J. Higham, and Vanni
Noferini, *A Theory for Backtrack-Downweighted Walks*
(`btdws_arxiv.tex`, `arXiv:2012.02999v1`), built on the
closed-form star-graph walk polynomials in `Papers/arxiv_2012_02999/StarGraphs.lean`:

1. **Star graph BTDW series convergence and closed-form Katz centrality**:
   For `θ ∈ [0, 1]` and `α^2 * starEta m θ < 1`,
   `Papers.arxiv_2012_02999.summable_btdw_starGraph_fin` proves series summability on
   `(SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph`, and
   `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin` derives the exact closed forms for
   hub vertex `0` (`1 + α / (1 - α^2 * η) * (m * (1 + α * θ))`) and leaves `i ≠ 0`
   (`1 + α / (1 - α^2 * η) * (1 + α * (θ + m - 1))`), together with the `θ = 0` specialization
   (`Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_zero_weight`).
2. **Exact convergence radius, hub prioritization monotonicity, and asymptotic ratios**:
   For `1 ≤ m` and `θ ∈ (0, 1]`, `Papers.arxiv_2012_02999.btdwRadius_starGraph_fin` proves the
   exact convergence radius `ENNReal.ofReal (Real.sqrt (starEta m θ)⁻¹)`. For `2 ≤ m` and `α > 0`,
   `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_div_strictMono_theta` proves that the
   hub-to-leaf ratio `x 0 / x i` strictly increases with `θ` (penalizing backtracking suppresses
   hub concentration). `Papers.arxiv_2012_02999.tendsto_starGraph_excess_ratio_atTop` proves the
   walk-excess ratio limit `α⁻¹ + θ` as `m → ∞`, and
   `Papers.arxiv_2012_02999.tendsto_btdwKatzCentrality_starGraph_zero_weight_ratio_atTop` proves
   the full ratio limit `α⁻¹` at `θ = 0`.

## Main declarations

- `Papers.arxiv_2012_02999.summable_btdw_starGraph_fin`
- `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin`
- `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_zero_weight`
- `Papers.arxiv_2012_02999.btdwRadius_starGraph_fin`
- `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_sub_one_div`
- `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_div_strictMono_theta`
- `Papers.arxiv_2012_02999.tendsto_starGraph_excess_ratio_atTop`
- `Papers.arxiv_2012_02999.tendsto_btdwKatzCentrality_starGraph_zero_weight_ratio_atTop`

## Source correspondence

- `btdws_arxiv.tex`:
  - Section 5 (Corollary 5.3, lines 933–972) and Appendix A (lines 1698–1710):
    `Papers.arxiv_2012_02999.summable_btdw_starGraph_fin`,
    `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin`,
    `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_zero_weight`,
    `Papers.arxiv_2012_02999.btdwRadius_starGraph_fin`,
    `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_sub_one_div`,
    `Papers.arxiv_2012_02999.btdwKatzCentrality_starGraph_fin_div_strictMono_theta`,
    `Papers.arxiv_2012_02999.tendsto_starGraph_excess_ratio_atTop`,
    `Papers.arxiv_2012_02999.tendsto_btdwKatzCentrality_starGraph_zero_weight_ratio_atTop`.

## Source clarifications

- **Hub-to-leaf asymptotic regime on $S_{1,m}$ (lines 960–965)**:
  Lines 960–965 write $x_1 / x_2 \approx 1/\alpha + \theta$ for large $n = m + 1$ at fixed
  $\alpha$, whereas for fixed $\theta > 0$ and $\alpha > 0$ the convergence condition
  $\alpha^2 \theta(\theta + m - 1) < 1$ eventually fails as $m \to \infty$. What converges to
  $\alpha^{-1} + \theta$ as a rational function of $m \to \infty$ is the walk-excess ratio
  $(x_1 - 1) / (x_2 - 1) = m(1 + \alpha\theta) / (1 + \alpha(\theta + m - 1))$
  (`Papers.arxiv_2012_02999.tendsto_starGraph_excess_ratio_atTop`), while at $\theta = 0$ (where
  convergence holds for all $m$ and $\alpha$) the full ratio $x_1 / x_2$ itself tends to
  $\alpha^{-1}$
  (`Papers.arxiv_2012_02999.tendsto_btdwKatzCentrality_starGraph_zero_weight_ratio_atTop`).
-/

@[expose] public section

open Filter Finset Function
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2012_02999

/-! ### Star Graph BTDW Katz Centrality, Radius, and Asymptotics (Corollary 5.3) -/

section KatzStar

private lemma sum_ne_center_const {V : Type*} [Fintype V] [DecidableEq V] (r : V) {R : Type*}
    [CommRing R] {m : ℕ} (hcard : Fintype.card V = m + 1) (c : R) :
    (∑ w : V, if w ≠ r then c else 0) = (m : R) * c := by
  have hsub : (Finset.univ.filter fun w : V ↦ w ≠ r) = Finset.univ.erase r := by
    ext w; simp
  have hcard' : (#(Finset.univ.filter fun w : V ↦ w ≠ r) : ℕ) = m := by
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard]
    omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard']

private lemma starGraph_fin_two_mul_row_sum (m : ℕ) (θ : ℝ) (k : ℕ) :
    (∑ j : Fin (m + 1),
        (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph.backtrackWalkMatrix θ
          (2 * (k + 1)) 0 j) =
      (m : ℝ) * θ * starEta m θ ^ k ∧
    ∀ i : Fin (m + 1), i ≠ 0 →
      (∑ j : Fin (m + 1),
          (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph.backtrackWalkMatrix θ
            (2 * (k + 1)) i j) =
        (m : ℝ) * (∑ t ∈ Finset.range (k + 1), starEta m θ ^ (k - t) * (-(1 - θ) * θ) ^ t) -
          (1 - θ) * (-(1 - θ) * θ) ^ k := by
  have hev := backtrackWalkMatrix_starGraph_even_eq_starEvenMatrix (0 : Fin (m + 1))
    (Fintype.card_fin (m + 1)) θ (by omega : 1 ≤ k + 1)
  rw [Nat.add_sub_cancel] at hev
  rw [hev]
  constructor
  · rw [Finset.sum_eq_single 0]
    · simp [starEvenMatrix_apply]
    · intro j _ hj0
      simp [starEvenMatrix_apply, hj0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · intro i hi0
    let η : ℝ := starEta m θ
    let ζ : ℝ := -(1 - θ) * θ
    let S : ℝ := ∑ t ∈ Finset.range (k + 1), η ^ (k - t) * ζ ^ t
    have hterm : ∀ j : Fin (m + 1),
        starEvenMatrix (0 : Fin (m + 1)) m θ k i j =
          (if j ≠ 0 then S else 0) - if j = i then (1 - θ) * ζ ^ k else 0 := fun j ↦ by
      rw [starEvenMatrix_apply]
      change (if i = 0 ∧ j = 0 then (m : ℝ) * θ * η ^ k
          else if i ≠ 0 ∧ j ≠ 0 then S - if i = j then (1 - θ) * ζ ^ k else 0 else 0) =
        (if j ≠ 0 then S else 0) - if j = i then (1 - θ) * ζ ^ k else 0
      by_cases hj0 : j = 0
      · subst hj0; simp [hi0, hi0.symm]
      · by_cases hji : j = i
        · subst hji; simp [hi0]
        · simp [hi0, hj0, hji, Ne.symm hji]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib,
      sum_ne_center_const (0 : Fin (m + 1)) (Fintype.card_fin (m + 1)) S, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl

private lemma starGraph_fin_two_mul_row_sum_eq (m : ℕ) (θ : ℝ) (k : ℕ) {i : Fin (m + 1)}
    (hi0 : i ≠ 0) :
    (∑ j : Fin (m + 1),
        (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph.backtrackWalkMatrix θ
          (2 * (k + 1)) i j) =
      starEta m θ ^ k * (θ + (m : ℝ) - 1) := by
  rw [(starGraph_fin_two_mul_row_sum m θ k).2 i hi0]
  have hmain := sum_range_starEta_mul_zeta m θ k
  have hη : starEta m θ ^ (k + 1) = θ * (θ + (m : ℝ) - 1) * starEta m θ ^ k := by
    rw [pow_succ', starEta_def]
  linear_combination hmain + hη

private lemma starGraph_fin_odd_row_sum (m : ℕ) (θ : ℝ) (k : ℕ) :
    (∑ j : Fin (m + 1),
        (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph.backtrackWalkMatrix θ
          (2 * k + 1) 0 j) =
      (m : ℝ) * starEta m θ ^ k ∧
    ∀ i : Fin (m + 1), i ≠ 0 →
      (∑ j : Fin (m + 1),
          (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph.backtrackWalkMatrix θ
            (2 * k + 1) i j) =
        starEta m θ ^ k := by
  rw [backtrackWalkMatrix_starGraph_fin_odd m θ k]
  constructor
  · simp only [Matrix.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply,
      SimpleGraph.starGraph_adj, ne_eq, true_or, and_true, mul_ite, mul_one, mul_zero]
    have hsum : (∑ j : Fin (m + 1), if (0 : Fin (m + 1)) ≠ j then starEta m θ ^ k else 0) =
        ∑ j : Fin (m + 1), if j ≠ 0 then starEta m θ ^ k else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ by simp [ne_comm]
    rw [hsum, sum_ne_center_const (0 : Fin (m + 1)) (Fintype.card_fin (m + 1)), mul_comm]
  · intro i hi0
    simp only [Matrix.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply,
      SimpleGraph.starGraph_adj]
    rw [Finset.sum_eq_single 0]
    · simp [hi0]
    · intro j _ hj0; simp [hi0, hj0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- **Convergence of star-graph BTDW walk series**:
on `(SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph`, for every `m : ℕ`, `θ ∈ [0, 1]`, and
real attenuation `α` satisfying `α ^ 2 * starEta m θ < 1`, the matrix series
`fun k ↦ α ^ k • backtrackWalkMatrix θ k` is summable. -/
theorem summable_btdw_starGraph_fin (m : ℕ) {θ α : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ^ 2 * starEta m θ < 1) :
    Summable fun k : ℕ ↦
      α ^ k • (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph.backtrackWalkMatrix θ k := by
  let D := (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
  rcases eq_or_ne m 0 with rfl | hm0
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by simpa using hk)
    have hemp : D.backtrackWalkMatrix θ k = 0 := by
      ext u v
      have hu0 : u = 0 := Fin.eq_zero u
      have hv0 : v = 0 := Fin.eq_zero v
      subst hu0 hv0
      rw [Digraph.backtrackWalkMatrix_apply, Matrix.zero_apply]
      have hno : IsEmpty (D.WalkOfLength k 0 0) := ⟨fun p ↦ by
        cases hwalk : p.1 with
        | nil =>
          have hlen : p.1.length = 0 := by rw [hwalk]; rfl
          have hp2 := p.2
          omega
        | cons _ e =>
          have hadj : (SimpleGraph.starGraph (0 : Fin 1)).Adj _ 0 := e.down
          exact hadj.ne (Fin.eq_zero _)⟩
      simp
    rw [hemp, smul_zero]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let η : ℝ := starEta m θ
    let r : ℝ := α ^ 2 * η
    have hη0 : 0 ≤ η := starEta_nonneg hm hθ.1
    have hr0 : 0 ≤ r := mul_nonneg (sq_nonneg α) hη0
    have hr1 : r < 1 := hα
    rw [summable_btdw_iff_forall_entry]
    intro u v
    refine Summable.even_add_odd ?_ ?_
    · have h_even_tail : Summable fun k : ℕ ↦
          α ^ (2 * (k + 1)) * D.backtrackWalkMatrix θ (2 * (k + 1)) u v := by
        have hdom : Summable fun k : ℕ ↦ |α| ^ 2 * ((m : ℝ) + 1) * r ^ k :=
          (summable_geometric_of_lt_one hr0 hr1).mul_left (|α| ^ 2 * ((m : ℝ) + 1))
        refine Summable.of_norm_bounded hdom fun k ↦ ?_
        have hrow_sum : (∑ j : Fin (m + 1), D.backtrackWalkMatrix θ (2 * (k + 1)) u j) ≤
            ((m : ℝ) + 1) * η ^ k := by
          by_cases hu0 : u = 0
          · subst hu0
            rw [(starGraph_fin_two_mul_row_sum m θ k).1]
            have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            have hθ1 : θ ≤ 1 := hθ.2
            have hηk : 0 ≤ η ^ k := pow_nonneg hη0 k
            change (m : ℝ) * θ * η ^ k ≤ ((m : ℝ) + 1) * η ^ k
            calc (m : ℝ) * θ * η ^ k
                ≤ (m : ℝ) * 1 * η ^ k :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ1 hm0') hηk
              _ ≤ ((m : ℝ) + 1) * η ^ k := by nlinarith
          · rw [starGraph_fin_two_mul_row_sum_eq m θ k hu0]
            have h1 : θ + (m : ℝ) - 1 ≤ (m : ℝ) + 1 := by linarith [hθ.2]
            have hηk : 0 ≤ η ^ k := pow_nonneg hη0 k
            nlinarith
        have hnn : 0 ≤ D.backtrackWalkMatrix θ (2 * (k + 1)) u v :=
          D.backtrackWalkMatrix_apply_nonneg hθ.1 (2 * (k + 1)) u v
        have hle_row : D.backtrackWalkMatrix θ (2 * (k + 1)) u v ≤
            ∑ j : Fin (m + 1), D.backtrackWalkMatrix θ (2 * (k + 1)) u j :=
          Finset.single_le_sum (fun j _ ↦ D.backtrackWalkMatrix_apply_nonneg hθ.1 (2 * (k + 1)) u j)
            (Finset.mem_univ v)
        have hle : D.backtrackWalkMatrix θ (2 * (k + 1)) u v ≤ ((m : ℝ) + 1) * η ^ k :=
          hle_row.trans hrow_sum
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
        calc |α| ^ (2 * (k + 1)) * D.backtrackWalkMatrix θ (2 * (k + 1)) u v
            ≤ |α| ^ (2 * (k + 1)) * (((m : ℝ) + 1) * η ^ k) :=
              mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg α) _)
          _ = |α| ^ 2 * ((m : ℝ) + 1) * ((|α| ^ 2) ^ k * η ^ k) := by
              rw [mul_add, mul_one, pow_add, pow_mul]; ring
          _ = |α| ^ 2 * ((m : ℝ) + 1) * r ^ k := by
              rw [← mul_pow, sq_abs]
      exact (summable_nat_add_iff 1).mp (by simpa [mul_add] using h_even_tail)
    · have hdom : Summable fun k : ℕ ↦ |α| * r ^ k :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left |α|
      refine Summable.of_norm_bounded hdom fun k ↦ ?_
      rw [backtrackWalkMatrix_starGraph_fin_odd m θ k, Matrix.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
      have hA_le : |(SimpleGraph.starGraph (0 : Fin (m + 1))).adjMatrix ℝ u v| ≤ 1 := by
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      have hη_abs : |η| = η := abs_of_nonneg hη0
      calc |α| ^ (2 * k + 1) *
              (|η| ^ k * |(SimpleGraph.starGraph (0 : Fin (m + 1))).adjMatrix ℝ u v|)
          ≤ |α| ^ (2 * k + 1) * (η ^ k * 1) := by
            rw [hη_abs]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_le (pow_nonneg hη0 k))
              (pow_nonneg (abs_nonneg α) _)
        _ = |α| * r ^ k := by
            rw [pow_succ, pow_mul, mul_one, mul_comm ((|α| ^ 2) ^ k) |α|, mul_assoc,
              ← mul_pow, sq_abs]

/-- **Closed-form BTDW Katz centrality on star graphs**:
on `(SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph`, for every `m : ℕ`, `θ ∈ [0, 1]`, and
`α : ℝ` satisfying `α ^ 2 * starEta m θ < 1`, letting `η = starEta m θ`:
- hub (`i = 0`): `1 + α / (1 - α ^ 2 * η) * (m * (1 + α * θ))`
- leaf (`i ≠ 0`): `1 + α / (1 - α ^ 2 * η) * (1 + α * (θ + m - 1))`. -/
theorem btdwKatzCentrality_starGraph_fin (m : ℕ) {θ α : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ^ 2 * starEta m θ < 1) :
    let D := (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
    let η := starEta m θ
    btdwKatzCentrality D θ α 0 = 1 + α / (1 - α ^ 2 * η) * ((m : ℝ) * (1 + α * θ)) ∧
      ∀ i : Fin (m + 1), i ≠ 0 →
        btdwKatzCentrality D θ α i = 1 + α / (1 - α ^ 2 * η) * (1 + α * (θ + (m : ℝ) - 1)) := by
  intro D η
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨?_, fun i hi0 ↦ absurd (Fin.eq_zero i) hi0⟩
    rw [btdwKatzCentrality_apply, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hzero : ∀ k : ℕ, D.backtrackWalkMatrix θ (k + 1) 0 0 = 0 := fun k ↦ by
      rw [Digraph.backtrackWalkMatrix_apply]
      have hno : IsEmpty (D.WalkOfLength (k + 1) 0 0) := ⟨fun p ↦ by
        cases hwalk : p.1 with
        | nil =>
          have hlen : p.1.length = 0 := by rw [hwalk]; rfl
          have hp2 := p.2
          omega
        | cons _ e =>
          have hadj : (SimpleGraph.starGraph (0 : Fin 1)).Adj _ 0 := e.down
          exact hadj.ne (Fin.eq_zero _)⟩
      simp
    have hsum0 : ∀ k : ℕ, (∑ j : Fin (0 + 1), α ^ (k + 1) * D.backtrackWalkMatrix θ (k + 1) 0 j) =
        0 := fun k ↦ by
      rw [Finset.sum_eq_single 0]
      · rw [hzero k, mul_zero]
      · intro j _ hj; exact absurd (Fin.eq_zero j) hj
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp only [hsum0, tsum_zero, add_zero]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let r : ℝ := α ^ 2 * η
    have hη0 : 0 ≤ η := starEta_nonneg hm hθ.1
    have hr0 : 0 ≤ r := mul_nonneg (sq_nonneg α) hη0
    have hr1 : r < 1 := hα
    have hsum := summable_btdw_starGraph_fin m hθ hα
    have hgeom : (∑' k : ℕ, r ^ k) = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
    have hodd_pow : ∀ k : ℕ, α ^ (2 * k + 1) * η ^ k = α * r ^ k := fun k ↦ by
      rw [pow_succ, pow_mul, mul_comm ((α ^ 2) ^ k) α, mul_assoc, ← mul_pow]
    have hev_pow : ∀ k : ℕ, α ^ (2 * (k + 1)) * η ^ k = α ^ 2 * r ^ k := fun k ↦ by
      rw [mul_add, mul_one, pow_add, pow_mul, mul_comm ((α ^ 2) ^ k) (α ^ 2), mul_assoc, ← mul_pow]
    have hsplit : ∀ u : Fin (m + 1),
        btdwKatzCentrality D θ α u =
          1 + (∑' k : ℕ, α ^ (2 * k + 1) *
                ∑ j : Fin (m + 1), D.backtrackWalkMatrix θ (2 * k + 1) u j) +
            ∑' k : ℕ, α ^ (2 * (k + 1)) *
              ∑ j : Fin (m + 1), D.backtrackWalkMatrix θ (2 * (k + 1)) u j := by
      intro u
      have hentry := (summable_btdw_iff_forall_entry D θ α).mp hsum u
      let f : ℕ → ℝ := fun k ↦ α ^ k * ∑ j : Fin (m + 1), D.backtrackWalkMatrix θ k u j
      have hfull : Summable f := by
        simpa only [f, Finset.mul_sum] using summable_sum fun j _ ↦ hentry j
      have hf_even : Summable fun k : ℕ ↦ f (2 * k) :=
        hfull.comp_injective fun _ _ h ↦ by omega
      have hf_odd : Summable fun k : ℕ ↦ f (2 * k + 1) :=
        hfull.comp_injective fun _ _ h ↦ by omega
      have hf0 : f 0 = 1 := by
        dsimp only [f]
        rw [pow_zero, one_mul]
        have h0mat : ∀ j : Fin (m + 1), D.backtrackWalkMatrix θ 0 u j = if u = j then 1 else 0 :=
          fun j ↦ by
            rw [Digraph.backtrackWalkMatrix_zero, Matrix.one_apply]
        calc (∑ j : Fin (m + 1), D.backtrackWalkMatrix θ 0 u j)
            = ∑ j : Fin (m + 1), if u = j then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun j _ ↦ h0mat j
          _ = 1 := by simp
      have h_odd_even := (hf_even.hasSum.even_add_odd hf_odd.hasSum).tsum_eq
      have hfull_shift := hfull.tsum_eq_zero_add
      have heven_shift := hf_even.tsum_eq_zero_add
      have heven_2 : (∑' k : ℕ, f (2 * (k + 1))) = (∑' k : ℕ, f (2 * k)) - 1 := by
        have h' : (∑' k : ℕ, f (2 * k)) = 1 + ∑' k : ℕ, f (2 * (k + 1)) := by
          rw [heven_shift, hf0]
        linarith
      have hfull_2 : (∑' k : ℕ, f (k + 1)) = (∑' k : ℕ, f k) - 1 := by
        linarith [hfull_shift, hf0]
      have h_eo : (∑' k : ℕ, f (k + 1)) =
          (∑' k : ℕ, f (2 * (k + 1))) + (∑' k : ℕ, f (2 * k + 1)) := by
        linarith [h_odd_even, heven_2, hfull_2]
      rw [btdwKatzCentrality_apply]
      simp_rw [← Finset.mul_sum]
      change 1 + ∑' k : ℕ, f (k + 1) =
        1 + (∑' k : ℕ, f (2 * k + 1)) + ∑' k : ℕ, f (2 * (k + 1))
      linarith [h_eo]
    constructor
    · rw [hsplit 0]
      have h1 : (∑' k : ℕ, α ^ (2 * k + 1) *
            ∑ j : Fin (m + 1), D.backtrackWalkMatrix θ (2 * k + 1) 0 j) =
          ∑' k : ℕ, (α * (m : ℝ)) * r ^ k := by
        refine tsum_congr fun k ↦ ?_
        rw [(starGraph_fin_odd_row_sum m θ k).1]
        calc α ^ (2 * k + 1) * ((m : ℝ) * η ^ k)
            = (m : ℝ) * (α ^ (2 * k + 1) * η ^ k) := by ring
          _ = (α * (m : ℝ)) * r ^ k := by rw [hodd_pow k]; ring
      have h2 : (∑' k : ℕ, α ^ (2 * (k + 1)) *
            ∑ j : Fin (m + 1), D.backtrackWalkMatrix θ (2 * (k + 1)) 0 j) =
          ∑' k : ℕ, (α ^ 2 * (m : ℝ) * θ) * r ^ k := by
        refine tsum_congr fun k ↦ ?_
        rw [(starGraph_fin_two_mul_row_sum m θ k).1]
        calc α ^ (2 * (k + 1)) * ((m : ℝ) * θ * η ^ k)
            = (m : ℝ) * θ * (α ^ (2 * (k + 1)) * η ^ k) := by ring
          _ = (α ^ 2 * (m : ℝ) * θ) * r ^ k := by rw [hev_pow k]; ring
      rw [h1, h2, tsum_mul_left, tsum_mul_left, hgeom, div_eq_mul_inv]
      ring
    · intro i hi0
      rw [hsplit i]
      have h1 : (∑' k : ℕ, α ^ (2 * k + 1) *
            ∑ j : Fin (m + 1), D.backtrackWalkMatrix θ (2 * k + 1) i j) =
          ∑' k : ℕ, α * r ^ k := by
        refine tsum_congr fun k ↦ ?_
        rw [(starGraph_fin_odd_row_sum m θ k).2 i hi0, hodd_pow k]
      have h2 : (∑' k : ℕ, α ^ (2 * (k + 1)) *
            ∑ j : Fin (m + 1), D.backtrackWalkMatrix θ (2 * (k + 1)) i j) =
          ∑' k : ℕ, (α ^ 2 * (θ + (m : ℝ) - 1)) * r ^ k := by
        refine tsum_congr fun k ↦ ?_
        rw [starGraph_fin_two_mul_row_sum_eq m θ k hi0]
        calc α ^ (2 * (k + 1)) * (η ^ k * (θ + (m : ℝ) - 1))
            = (θ + (m : ℝ) - 1) * (α ^ (2 * (k + 1)) * η ^ k) := by ring
          _ = (α ^ 2 * (θ + (m : ℝ) - 1)) * r ^ k := by rw [hev_pow k]; ring
      rw [h1, h2, tsum_mul_left, tsum_mul_left, hgeom, div_eq_mul_inv]
      ring

/-- **Nonbacktracking (`θ = 0`) BTDW Katz centrality on star graphs**:
on `(SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph`, for every `m : ℕ` and `α : ℝ`, the hub
has centrality `1 + α * m` and every leaf `i ≠ 0` has centrality `1 + α + α ^ 2 * (m - 1)`. -/
theorem btdwKatzCentrality_starGraph_fin_zero_weight (m : ℕ) (α : ℝ) :
    let D := (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
    btdwKatzCentrality D 0 α 0 = 1 + α * (m : ℝ) ∧
      ∀ i : Fin (m + 1), i ≠ 0 →
        btdwKatzCentrality D 0 α i = 1 + α + α ^ 2 * ((m : ℝ) - 1) := by
  have h := btdwKatzCentrality_starGraph_fin m (θ := 0) (α := α) ⟨le_rfl, zero_le_one⟩
    (by simp)
  rw [starEta_zero_right] at h
  refine ⟨by simpa using h.1, fun i hi ↦ ?_⟩
  have h2 := h.2 i hi
  simp only [mul_zero, sub_zero, div_one, zero_add] at h2
  linarith

/-- Exact convergence radius of the star-graph BTDW generating series for positive downweighting:
for `1 ≤ m` and `0 < θ ≤ 1`, `btdwRadius` on `(SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph`
equals `ENNReal.ofReal (Real.sqrt (starEta m θ)⁻¹)`. -/
theorem btdwRadius_starGraph_fin (m : ℕ) (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    btdwRadius (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph θ =
      ENNReal.ofReal (Real.sqrt (starEta m θ)⁻¹) := by
  let D := (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
  let η : ℝ := starEta m θ
  let ρ : ℝ := Real.sqrt η⁻¹
  have hη : 0 < η := starEta_pos hm hθ0
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (inv_pos.mpr hη)
  have hρ_sq : ρ ^ 2 = η⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hη.le)
  have h1 : (1 : Fin (m + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change 1 % (m + 1) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    exact Nat.one_ne_zero hv
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    have hgt' : ENNReal.ofReal |ρ| < btdwRadius D θ := by
      rwa [abs_of_pos hρ]
    have hsum := (summable_btdw_iff_forall_entry D θ ρ).mp
      (summable_btdw_of_lt_btdwRadius hgt') 0 1
    have hodd_sum : Summable fun k : ℕ ↦
        ρ ^ (2 * k + 1) * D.backtrackWalkMatrix θ (2 * k + 1) 0 1 :=
      hsum.comp_injective fun _ _ h ↦ by omega
    have hconst : (fun k : ℕ ↦ ρ ^ (2 * k + 1) * D.backtrackWalkMatrix θ (2 * k + 1) 0 1) =
        fun _ ↦ ρ := by
      ext k
      rw [backtrackWalkMatrix_starGraph_fin_odd m θ k, Matrix.smul_apply, smul_eq_mul]
      have hA : (SimpleGraph.starGraph (0 : Fin (m + 1))).adjMatrix ℝ 0 1 = 1 := by
        simp [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj, h1.symm]
      rw [hA, mul_one, pow_succ, pow_mul, hρ_sq, mul_comm ((η⁻¹) ^ k) ρ, mul_assoc,
        ← mul_pow, inv_mul_cancel₀ hη.ne', one_pow, mul_one]
    rw [hconst] at hodd_sum
    exact hρ.ne' (tendsto_nhds_unique hodd_sum.tendsto_atTop_zero tendsto_const_nhds).symm
  · rw [le_btdwRadius_iff_forall_lt_summable_entry]
    intro α hα i j
    have hα_lt : |α| < ρ := (ENNReal.ofReal_lt_ofReal_iff hρ).mp hα
    have hα_sq : α ^ 2 * η < 1 := by
      rw [← sq_abs]
      have hsq : |α| ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg α]) hα_lt
      rw [hρ_sq] at hsq
      calc |α| ^ 2 * η < η⁻¹ * η := mul_lt_mul_of_pos_right hsq hη
        _ = 1 := inv_mul_cancel₀ hη.ne'
    exact (summable_btdw_iff_forall_entry D θ α).mp
      (summable_btdw_starGraph_fin m ⟨hθ0.le, hθ1⟩ hα_sq) i j

/-- Exact hub-to-leaf walk-excess ratio and full centrality ratio formulas on `S_{1,m}`:
for `θ ∈ [0, 1]` and `α ^ 2 * η < 1`, letting `D = (starGraph 0).toDigraph` and `i ≠ 0`,
`(x 0 - 1) / (x i - 1) = m * (1 + α * θ) / (1 + α * (θ + m - 1))` (for `α ≠ 0` and
`1 + α * (θ + m - 1) ≠ 0`), and `x 0 / x i` equals the exact rational function
`(1 + α * m + α ^ 2 * θ * (1 - θ)) / (1 + α + α ^ 2 * (1 - θ) * (θ + m - 1))`. -/
theorem btdwKatzCentrality_starGraph_fin_sub_one_div (m : ℕ) {θ α : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hα : α ^ 2 * starEta m θ < 1)
    {i : Fin (m + 1)} (hi0 : i ≠ 0) :
    let D := (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
    let x := btdwKatzCentrality D θ α
    (α ≠ 0 → 1 + α * (θ + (m : ℝ) - 1) ≠ 0 →
      (x 0 - 1) / (x i - 1) = (m : ℝ) * (1 + α * θ) / (1 + α * (θ + (m : ℝ) - 1))) ∧
    x 0 / x i =
      (1 + α * (m : ℝ) + α ^ 2 * θ * (1 - θ)) /
        (1 + α + α ^ 2 * (1 - θ) * (θ + (m : ℝ) - 1)) := by
  intro D x
  obtain ⟨hx0, hxi⟩ := btdwKatzCentrality_starGraph_fin m hθ hα
  have hx0' : x 0 = 1 + α / (1 - α ^ 2 * starEta m θ) * ((m : ℝ) * (1 + α * θ)) := hx0
  have hxi' : x i = 1 + α / (1 - α ^ 2 * starEta m θ) * (1 + α * (θ + (m : ℝ) - 1)) := hxi i hi0
  have hden : 1 - α ^ 2 * starEta m θ ≠ 0 := sub_ne_zero.mpr hα.ne'
  constructor
  · intro hα0 hfac
    rw [hx0', hxi']
    simp only [add_sub_cancel_left]
    rw [mul_comm (α / _), mul_comm (α / _)]
    rw [mul_div_mul_right _ _ (div_ne_zero hα0 hden)]
  · rw [hx0', hxi']
    have hnum_eq : 1 + α / (1 - α ^ 2 * starEta m θ) * ((m : ℝ) * (1 + α * θ)) =
        (1 + α * (m : ℝ) + α ^ 2 * θ * (1 - θ)) / (1 - α ^ 2 * starEta m θ) := by
      rw [eq_div_iff hden, add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hden, starEta_def]
      ring
    have hden_eq : 1 + α / (1 - α ^ 2 * starEta m θ) * (1 + α * (θ + (m : ℝ) - 1)) =
        (1 + α + α ^ 2 * (1 - θ) * (θ + (m : ℝ) - 1)) / (1 - α ^ 2 * starEta m θ) := by
      rw [eq_div_iff hden, add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hden, starEta_def]
      ring
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden]

/-- **Hub prioritization monotonicity in `θ`**:
on `(SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph` with `2 ≤ m`, for fixed `α > 0`, leaf
`i ≠ 0`, and `0 ≤ θ₁ < θ₂ ≤ 1` satisfying `α ^ 2 * starEta m θ₂ < 1`, the hub-to-leaf centrality
ratio `x 0 / x i` strictly increases from `θ₁` to `θ₂`. -/
theorem btdwKatzCentrality_starGraph_fin_div_strictMono_theta (m : ℕ) (hm : 2 ≤ m) {α : ℝ}
    (hα0 : 0 < α) {θ₁ θ₂ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁₂ : θ₁ < θ₂) (hθ₂1 : θ₂ ≤ 1)
    (hconv : α ^ 2 * starEta m θ₂ < 1) {i : Fin (m + 1)} (hi0 : i ≠ 0) :
    let D := (SimpleGraph.starGraph (0 : Fin (m + 1))).toDigraph
    btdwKatzCentrality D θ₁ α 0 / btdwKatzCentrality D θ₁ α i <
      btdwKatzCentrality D θ₂ α 0 / btdwKatzCentrality D θ₂ α i := by
  intro D
  have hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ₁0, hθ₁₂.le.trans hθ₂1⟩
  have hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ₁0.trans hθ₁₂.le, hθ₂1⟩
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hη_le : starEta m θ₁ ≤ starEta m θ₂ := by
    rw [starEta_def, starEta_def]
    have hpos1 : 0 ≤ θ₁ + (m : ℝ) - 1 := by linarith
    have hle1 : θ₁ + (m : ℝ) - 1 ≤ θ₂ + (m : ℝ) - 1 := by linarith
    nlinarith
  have hconv1 : α ^ 2 * starEta m θ₁ < 1 := by
    nlinarith [sq_nonneg α]
  rw [(btdwKatzCentrality_starGraph_fin_sub_one_div m hθ₁ hconv1 hi0).2,
    (btdwKatzCentrality_starGraph_fin_sub_one_div m hθ₂ hconv hi0).2]
  set N₁ : ℝ := 1 + α * (m : ℝ) + α ^ 2 * θ₁ * (1 - θ₁)
  set D₁ : ℝ := 1 + α + α ^ 2 * (1 - θ₁) * (θ₁ + (m : ℝ) - 1)
  set N₂ : ℝ := 1 + α * (m : ℝ) + α ^ 2 * θ₂ * (1 - θ₂)
  set D₂ : ℝ := 1 + α + α ^ 2 * (1 - θ₂) * (θ₂ + (m : ℝ) - 1)
  have hD₁ : 0 < D₁ := by
    have hp1 : 0 ≤ 1 - θ₁ := by linarith [hθ₁.2]
    have hp2 : 0 ≤ θ₁ + (m : ℝ) - 1 := by linarith
    have hp : 0 ≤ α ^ 2 * (1 - θ₁) * (θ₁ + (m : ℝ) - 1) := by positivity
    linarith
  have hD₂ : 0 < D₂ := by
    have hp1 : 0 ≤ 1 - θ₂ := by linarith [hθ₂.2]
    have hp2 : 0 ≤ θ₂ + (m : ℝ) - 1 := by linarith
    have hp : 0 ≤ α ^ 2 * (1 - θ₂) * (θ₂ + (m : ℝ) - 1) := by positivity
    linarith
  rw [div_lt_div_iff₀ hD₁ hD₂]
  have hdiff : N₂ * D₁ - N₁ * D₂ =
      α ^ 2 * (θ₂ - θ₁) * ((m : ℝ) - 1) *
        (1 + α * ((m : ℝ) - 1 + θ₁ + θ₂) + α ^ 2 * (1 - θ₁) * (1 - θ₂)) := by
    dsimp only [N₁, D₁, N₂, D₂]
    ring
  have hpos_rhs : 0 < α ^ 2 * (θ₂ - θ₁) * ((m : ℝ) - 1) *
      (1 + α * ((m : ℝ) - 1 + θ₁ + θ₂) + α ^ 2 * (1 - θ₁) * (1 - θ₂)) := by
    have hα_sq : 0 < α ^ 2 := sq_pos_of_pos hα0
    have hθ_diff : 0 < θ₂ - θ₁ := sub_pos.mpr hθ₁₂
    have hm1 : 0 < (m : ℝ) - 1 := by linarith
    have hlin : 0 ≤ α * ((m : ℝ) - 1 + θ₁ + θ₂) := by nlinarith
    have hquad : 0 ≤ α ^ 2 * (1 - θ₁) * (1 - θ₂) := by
      have h1 : 0 ≤ 1 - θ₁ := by linarith [hθ₁.2]
      have h2 : 0 ≤ 1 - θ₂ := by linarith [hθ₂.2]
      positivity
    have hfac : 0 < 1 + α * ((m : ℝ) - 1 + θ₁ + θ₂) + α ^ 2 * (1 - θ₁) * (1 - θ₂) := by
      linarith
    positivity
  linarith

/-- **Asymptotic walk-excess hub-to-leaf ratio on star graphs**:
as `m → ∞` for fixed `α ≠ 0` and `θ : ℝ`, the rational walk-excess ratio
`m * (1 + α * θ) / (1 + α * (θ + m - 1))` converges to `α⁻¹ + θ`. -/
theorem tendsto_starGraph_excess_ratio_atTop {α : ℝ} (hα : α ≠ 0) (θ : ℝ) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) * (1 + α * θ)) / (1 + α * (θ + (m : ℝ) - 1)))
      atTop (𝓝 (α⁻¹ + θ)) := by
  have hlim_inv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden_lim : Tendsto (fun m : ℕ ↦ (1 + α * (θ - 1)) * (m : ℝ)⁻¹ + α) atTop
      (𝓝 ((1 + α * (θ - 1)) * 0 + α)) :=
    (hlim_inv.const_mul _).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hden_lim
  have hdiv : Tendsto (fun m : ℕ ↦ (1 + α * θ) / ((1 + α * (θ - 1)) * (m : ℝ)⁻¹ + α)) atTop
      (𝓝 ((1 + α * θ) / α)) :=
    tendsto_const_nhds.div hden_lim hα
  have hlim_val : (1 + α * θ) / α = α⁻¹ + θ := by
    field_simp [hα]
  rw [hlim_val] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]
  ring

/-- **Asymptotic full hub-to-leaf ratio at `θ = 0`**:
for any `α > 0`, the nonbacktracking (`θ = 0`) BTDW Katz centrality ratio `x 0 / x 1` on
`(SimpleGraph.starGraph (0 : Fin (m + 2))).toDigraph` converges to `α⁻¹` as `m → ∞`. -/
theorem tendsto_btdwKatzCentrality_starGraph_zero_weight_ratio_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun m : ℕ ↦
        btdwKatzCentrality (SimpleGraph.starGraph (0 : Fin (m + 2))).toDigraph 0 α 0 /
          btdwKatzCentrality (SimpleGraph.starGraph (0 : Fin (m + 2))).toDigraph 0 α 1)
      atTop (𝓝 α⁻¹) := by
  have hlim_inv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ + α * (1 + (m : ℝ)⁻¹)) atTop
      (𝓝 (0 + α * (1 + 0))) :=
    hlim_inv.add ((tendsto_const_nhds.add hlim_inv).const_mul α)
  have hden : Tendsto (fun m : ℕ ↦ (1 + α) * (m : ℝ)⁻¹ + α ^ 2) atTop
      (𝓝 ((1 + α) * 0 + α ^ 2)) :=
    (hlim_inv.const_mul (1 + α)).add tendsto_const_nhds
  simp only [add_zero, mul_one, zero_add, mul_zero] at hnum hden
  have hdiv : Tendsto (fun m : ℕ ↦ ((m : ℝ)⁻¹ + α * (1 + (m : ℝ)⁻¹)) /
        ((1 + α) * (m : ℝ)⁻¹ + α ^ 2)) atTop (𝓝 (α / α ^ 2)) :=
    hnum.div hden (pow_ne_zero 2 hα.ne')
  have hval : α / α ^ 2 = α⁻¹ := by field_simp [hα.ne']
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h1 : (1 : Fin (m + 2)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change 1 % (m + 2) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    exact Nat.one_ne_zero hv
  have hcz := btdwKatzCentrality_starGraph_fin_zero_weight (m + 1) α
  rw [hcz.1, hcz.2 1 h1]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  calc ((m : ℝ)⁻¹ + α * (1 + (m : ℝ)⁻¹)) / ((1 + α) * (m : ℝ)⁻¹ + α ^ 2)
      = ((m : ℝ) * ((m : ℝ)⁻¹ + α * (1 + (m : ℝ)⁻¹))) /
          ((m : ℝ) * ((1 + α) * (m : ℝ)⁻¹ + α ^ 2)) :=
        (mul_div_mul_left _ _ hm0).symm
    _ = (1 + α * ((m : ℝ) + 1)) / (1 + α + α ^ 2 * ((m : ℝ) + 1 - 1)) := by
        have hnum_eq : (m : ℝ) * ((m : ℝ)⁻¹ + α * (1 + (m : ℝ)⁻¹)) = 1 + α * ((m : ℝ) + 1) := by
          rw [mul_add, mul_inv_cancel₀ hm0, mul_left_comm, mul_add, mul_one, mul_inv_cancel₀ hm0]
        have hden_eq : (m : ℝ) * ((1 + α) * (m : ℝ)⁻¹ + α ^ 2) =
            1 + α + α ^ 2 * ((m : ℝ) + 1 - 1) := by
          rw [mul_add, mul_comm (m : ℝ) ((1 + α) * (m : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hm0]
          ring
        rw [hnum_eq, hden_eq]

end KatzStar

end Papers.arxiv_2012_02999
