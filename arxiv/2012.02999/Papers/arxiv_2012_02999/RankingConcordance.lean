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

public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import Papers.arxiv_2012_02999.ResolventKatz

/-!
# Node Ranking Concordance and Normalized Localization for Backtrack-Downweighted Walks

This module formalizes the empirical Kendall's tau node-ranking concordance theory and the
$\ell^2$-normalized inverse participation ratio localization theory for backtrack-downweighted
walk centralities from Francesca Arrigo, Desmond J. Higham, and Vanni Noferini,
*A Theory for Backtrack-Downweighted Walks* (`btdws_arxiv.tex`,
`arXiv:2012.02999v1`, Sections 5 and 8), built directly on
`PaperLib.Statistics.Dependence.Concordance.Kendall` and
`Papers/arxiv_2012_02999/ResolventKatz.lean`:

1. **Empirical Kendall's tau for node rankings (`Papers.arxiv_2012_02999.nodeKendallTau`,
   `Papers.arxiv_2012_02999.btdwKendallTau`)**:
   wraps `ProbabilityTheory.kendallUStat` on paired vertex scores, establishing double-sum
   evaluation, argument symmetry, permutation and vertex-enumeration invariance, universal bounds
   `|nodeKendallTau usage score| ≤ 1` for all `n : ℕ`, invariance under strictly increasing
   transformations (including $\ell^1$-normalization `x / ∑ i, x i`), vanishing on constant scores,
   and exact `±1` attainment characterizations under strict comonotonic and antitonic vertex
   orderings.
2. **Regular-graph ranking degeneracy (`btdwKendallTau_eq_zero_of_isRegular`)**:
   proves self-contained row-sum constancy of all backtrack-downweighted walk matrices
   `D.backtrackWalkMatrix θ k` on any symmetric `d`-regular digraph (`D.IsRegularOfDegree d`) and
   any `d`-regular simple graph (`G.IsRegularOfDegree d`), deducing that `btdwKatzCentrality` is
   constant across vertices and has zero Kendall rank correlation against every benchmark `usage`
   throughout the convergence regime.
3. **$\ell^2$-normalized inverse participation ratio (`Papers.arxiv_2012_02999.normalizedIPR`)**:
   defines `normalizedIPR x = inverseParticipationRatio (((∑ i, x i ^ 2).sqrt)⁻¹ • x)`, proves the
   fourth-to-second moment ratio formula `(∑ i, x i ^ 4) / (∑ i, x i ^ 2) ^ 2`, scale invariance
   `normalizedIPR (c • x) = normalizedIPR x` for `c ≠ 0` (bridging $\ell^1$- and $\ell^2$-normalized
   centrality vectors), sharp bounds `(|V| : ℝ)⁻¹ ≤ normalizedIPR x ≤ 1` for all `x ≠ 0` with
   concentrated and uniform attainment, and full delocalization `(|V| : ℝ)⁻¹` of
   `btdwKatzCentrality` on nonempty regular graphs.
4. **Concrete separation and monotonicity witnesses**:
   exhibits `+1`, `-1`, and tie-free `0` Kendall's tau witnesses on `Fin 3` and `Fin 4`, strict
   localization separation `((k : ℝ) + 2)⁻¹ < 1` on `Fin (k + 2)` and interior localization `1 / 2`
   on `Fin 4`, and exact BTDW Katz centrality ranking correlation (`±1`) and strict $\alpha$-driven
   localization growth on `Papers.arxiv_2012_02999.singleEdgeFin2`.

## Main declarations

- `Papers.arxiv_2012_02999.nodeKendallTau`, `Papers.arxiv_2012_02999.nodeKendallTau_eq_sum`,
  `Papers.arxiv_2012_02999.nodeKendallTau_eq_sum_univ`,
  `Papers.arxiv_2012_02999.nodeKendallTau_comm`,
  `Papers.arxiv_2012_02999.nodeKendallTau_comp_equiv`,
  `Papers.arxiv_2012_02999.abs_nodeKendallTau_le_one`,
  `Papers.arxiv_2012_02999.nodeKendallTau_mem_Icc`
- `Papers.arxiv_2012_02999.nodeKendallTau_of_strictMono`,
  `Papers.arxiv_2012_02999.nodeKendallTau_of_strictAnti_right`,
  `Papers.arxiv_2012_02999.nodeKendallTau_smul_right_of_pos`,
  `Papers.arxiv_2012_02999.nodeKendallTau_eq_zero_of_const_right`,
  `Papers.arxiv_2012_02999.nodeKendallTau_eq_one_of_strictOrder`,
  `Papers.arxiv_2012_02999.nodeKendallTau_eq_one_iff`,
  `Papers.arxiv_2012_02999.nodeKendallTau_eq_neg_one_of_antiOrder`,
  `Papers.arxiv_2012_02999.nodeKendallTau_eq_neg_one_iff`
- `Papers.arxiv_2012_02999.btdwKendallTau`, `Papers.arxiv_2012_02999.btdwKendallTau_congr_equiv`,
  `Papers.arxiv_2012_02999.abs_btdwKendallTau_le_one`,
  `Papers.arxiv_2012_02999.btdwKendallTau_mem_Icc`,
  `Papers.arxiv_2012_02999.nodeKendallTau_div_sum_btdwKatzCentrality`,
  `Papers.arxiv_2012_02999.btdwKendallTau_eq_zero_of_isSymmetric_of_isRegular`,
  `Papers.arxiv_2012_02999.btdwKendallTau_eq_zero_of_isRegular`
- `Papers.arxiv_2012_02999.normalizedIPR`, `Papers.arxiv_2012_02999.normalizedIPR_nonneg`,
  `Papers.arxiv_2012_02999.normalizedIPR_eq_div`,
  `Papers.arxiv_2012_02999.normalizedIPR_smul`, `Papers.arxiv_2012_02999.normalizedIPR_comp_equiv`,
  `Papers.arxiv_2012_02999.normalizedIPR_le_one`,
  `Papers.arxiv_2012_02999.card_inv_le_normalizedIPR`,
  `Papers.arxiv_2012_02999.normalizedIPR_mem_Icc`, `Papers.arxiv_2012_02999.normalizedIPR_single`,
  `Papers.arxiv_2012_02999.normalizedIPR_const`,
  `Papers.arxiv_2012_02999.normalizedIPR_btdwKatzCentrality_mem_Icc`,
  `Papers.arxiv_2012_02999.normalizedIPR_btdwKatzCentrality_of_isRegular`
- `Papers.arxiv_2012_02999.nodeKendallTau_fin2`,
  `Papers.arxiv_2012_02999.nodeKendallTau_fin3_strictOrder`,
  `Papers.arxiv_2012_02999.nodeKendallTau_fin3_antiOrder`,
  `Papers.arxiv_2012_02999.nodeKendallTau_fin4_injective_eq_zero`,
  `Papers.arxiv_2012_02999.normalizedIPR_const_lt_single`,
  `Papers.arxiv_2012_02999.normalizedIPR_fin4_two_support`,
  `Papers.arxiv_2012_02999.summable_singleEdgeFin2`,
  `Papers.arxiv_2012_02999.btdwKatzCentrality_singleEdgeFin2`,
  `Papers.arxiv_2012_02999.btdwKendallTau_singleEdgeFin2_outDegree`,
  `Papers.arxiv_2012_02999.btdwKendallTau_singleEdgeFin2_anti`,
  `Papers.arxiv_2012_02999.normalizedIPR_btdwKatzCentrality_singleEdgeFin2_mem_Ioo`,
  `Papers.arxiv_2012_02999.strictMonoOn_normalizedIPR_btdwKatzCentrality_singleEdgeFin2`

## Source correspondence

- `btdws_arxiv.tex`:
  - Section 5 (Figure 3, lines 816–840; regular-graph discussion, lines 978–982):
    $\ell^1$-normalization invariance of node rankings
    (`Papers.arxiv_2012_02999.nodeKendallTau_of_strictMono`,
    `Papers.arxiv_2012_02999.nodeKendallTau_smul_right_of_pos`,
    `Papers.arxiv_2012_02999.nodeKendallTau_div_sum_btdwKatzCentrality`) and
    equal node ranking on undirected $d$-regular graphs
    (`Papers.arxiv_2012_02999.btdwKendallTau_eq_zero_of_isSymmetric_of_isRegular`,
    `Papers.arxiv_2012_02999.btdwKendallTau_eq_zero_of_isRegular`,
    `Papers.arxiv_2012_02999.normalizedIPR_btdwKatzCentrality_of_isRegular`).
  - Section 8 (Figures 4–5, lines 1451–1550):
    $\ell^2$-normalized inverse participation ratio of BTDW Katz centrality
    (`Papers.arxiv_2012_02999.normalizedIPR`,
    `Papers.arxiv_2012_02999.normalizedIPR_eq_div`, `Papers.arxiv_2012_02999.normalizedIPR_smul`,
    `Papers.arxiv_2012_02999.normalizedIPR_mem_Icc`,
    `Papers.arxiv_2012_02999.normalizedIPR_btdwKatzCentrality_mem_Icc`,
    `Papers.arxiv_2012_02999.strictMonoOn_normalizedIPR_btdwKatzCentrality_singleEdgeFin2`) and
    Kendall's tau concordance between station usage and centrality
    (`Papers.arxiv_2012_02999.nodeKendallTau`, `Papers.arxiv_2012_02999.btdwKendallTau`,
    `Papers.arxiv_2012_02999.btdwKendallTau_congr_equiv`,
    `Papers.arxiv_2012_02999.nodeKendallTau_eq_one_of_strictOrder`,
    `Papers.arxiv_2012_02999.nodeKendallTau_eq_neg_one_of_antiOrder`,
    `Papers.arxiv_2012_02999.btdwKendallTau_singleEdgeFin2_outDegree`).

## Source clarifications

See `Papers/arxiv_2012_02999/ResolventKatz.lean` (Item 3): in Section 8, line 1492 writes
$\theta = 0$ where standard Katz ($\theta = 1$) is meant, and line 1479 writes "$S(n) = O(1)$" for
asymptotic localization whereas every unit vector satisfies $S(v) \le 1$
(`Papers.arxiv_2012_02999.normalizedIPR_le_one`).
-/

@[expose] public section

open Finset Function
open scoped Matrix

namespace Papers.arxiv_2012_02999

/-! ### 1. Empirical Kendall's Tau for Node Rankings -/

section NodeKendallTau

private lemma card_offDiag_fin_cast (n : ℕ) :
    ((Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
    have heq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) =
        Finset.univ.image (fun i : Fin n ↦ (i, i)) := by ext ⟨i, j⟩; simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  simp only [not_ne_iff, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [hdiag] at htot
  have hcast : ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card : ℝ) + (n : ℝ) =
      (n : ℝ) * (n : ℝ) := by exact_mod_cast htot
  linarith

/-- Empirical Kendall's tau rank correlation between two node-indexed real vectors
`usage score : Fin n → ℝ`, defined via the canonical finite-sample second-order U-statistic
`ProbabilityTheory.kendallUStat (fun i ↦ (usage i, score i))`. -/
noncomputable def nodeKendallTau {n : ℕ} (usage score : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.kendallUStat (fun i ↦ (usage i, score i))

/-- Definitional unfolding of `BTDW.nodeKendallTau`. -/
lemma nodeKendallTau_def {n : ℕ} (usage score : Fin n → ℝ) :
    nodeKendallTau usage score =
      ProbabilityTheory.kendallUStat (fun i ↦ (usage i, score i)) := rfl

/-- Explicit off-diagonal pairwise concordance sum formula for `BTDW.nodeKendallTau`. -/
theorem nodeKendallTau_eq_sum {n : ℕ} (usage score : Fin n → ℝ) :
    nodeKendallTau usage score =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          ProbabilityTheory.concordanceKernel (usage p.1, score p.1) (usage p.2, score p.2) := by
  rw [nodeKendallTau_def, ProbabilityTheory.kendallUStat_def]

/-- Unfiltered double-sum representation of `BTDW.nodeKendallTau` using diagonal vanishing
`concordanceKernel z z = 0`. -/
theorem nodeKendallTau_eq_sum_univ {n : ℕ} (usage score : Fin n → ℝ) :
    nodeKendallTau usage score =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n,
          ProbabilityTheory.concordanceKernel (usage i, score i) (usage j, score j) := by
  rw [nodeKendallTau_eq_sum]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- When `n ≤ 1`, `nodeKendallTau usage score` vanishes because there are no distinct node pairs. -/
theorem nodeKendallTau_of_le_one {n : ℕ} (hn : n ≤ 1) (usage score : Fin n → ℝ) :
    nodeKendallTau usage score = 0 := by
  rw [nodeKendallTau_eq_sum]
  have hemp : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) = ∅ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_not]
    exact Fin.ext (by omega)
  rw [hemp, Finset.sum_empty, mul_zero]

@[simp, grind =] theorem nodeKendallTau_zero (usage score : Fin 0 → ℝ) :
    nodeKendallTau usage score = 0 :=
  nodeKendallTau_of_le_one (Nat.zero_le 1) usage score

@[simp, grind =] theorem nodeKendallTau_one (usage score : Fin 1 → ℝ) :
    nodeKendallTau usage score = 0 :=
  nodeKendallTau_of_le_one le_rfl usage score

/-- Symmetry of `nodeKendallTau` in its two score vectors. -/
theorem nodeKendallTau_comm {n : ℕ} (usage score : Fin n → ℝ) :
    nodeKendallTau score usage = nodeKendallTau usage score := by
  rw [nodeKendallTau_eq_sum_univ, nodeKendallTau_eq_sum_univ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simpa using ProbabilityTheory.concordanceKernel_swap (usage i, score i) (usage j, score j)

/-- Permutation invariance: relabeling nodes simultaneously by any `σ : Equiv.Perm (Fin n)` leaves
`nodeKendallTau` unchanged. -/
@[simp, grind =] theorem nodeKendallTau_comp_equiv {n : ℕ} (usage score : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    nodeKendallTau (usage ∘ σ) (score ∘ σ) = nodeKendallTau usage score := by
  rw [nodeKendallTau_eq_sum_univ, nodeKendallTau_eq_sum_univ]
  congr 1
  exact Fintype.sum_equiv σ _ _ fun i ↦ Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Universal unit-interval bound `|nodeKendallTau usage score| ≤ 1` for every `n : ℕ` and all
`usage score : Fin n → ℝ`. -/
theorem abs_nodeKendallTau_le_one {n : ℕ} (usage score : Fin n → ℝ) :
    |nodeKendallTau usage score| ≤ 1 := by
  rcases le_or_gt n 1 with hn | hn
  · rw [nodeKendallTau_of_le_one hn]; norm_num
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
    rw [nodeKendallTau_eq_sum, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
          |∑ p ∈ D, ProbabilityTheory.concordanceKernel (usage p.1, score p.1)
            (usage p.2, score p.2)|
        ≤ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
            ∑ p ∈ D, |ProbabilityTheory.concordanceKernel (usage p.1, score p.1)
              (usage p.2, score p.2)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ _p ∈ D, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ ↦
              ProbabilityTheory.abs_concordanceKernel_le_one (usage p.1, score p.1)
                (usage p.2, score p.2))
            (inv_nonneg.mpr hpos.le)
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_offDiag_fin_cast,
            inv_mul_cancel₀ hpos.ne']

/-- For every `n : ℕ`, `nodeKendallTau usage score` lies in `Set.Icc (-1) 1`. -/
theorem nodeKendallTau_mem_Icc {n : ℕ} (usage score : Fin n → ℝ) :
    nodeKendallTau usage score ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_nodeKendallTau_le_one usage score)

private lemma sign_sub_of_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) (a b : ℝ) :
    Real.sign (φ a - φ b) = Real.sign (a - b) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [Real.sign_of_neg (sub_neg.mpr (hφ hlt)), Real.sign_of_neg (sub_neg.mpr hlt)]
  · simp
  · rw [Real.sign_of_pos (sub_pos.mpr (hφ hgt)), Real.sign_of_pos (sub_pos.mpr hgt)]

private lemma sign_sub_of_strictAnti {ψ : ℝ → ℝ} (hψ : StrictAnti ψ) (a b : ℝ) :
    Real.sign (ψ a - ψ b) = -Real.sign (a - b) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [Real.sign_of_pos (sub_pos.mpr (hψ hlt)), Real.sign_of_neg (sub_neg.mpr hlt), neg_neg]
  · simp
  · rw [Real.sign_of_neg (sub_neg.mpr (hψ hgt)), Real.sign_of_pos (sub_pos.mpr hgt)]

/-- **Strict monotone invariance**: applying strictly increasing transformations `φ` and `ψ` to
`usage` and `score` leaves `nodeKendallTau` unchanged. -/
theorem nodeKendallTau_of_strictMono {n : ℕ} (usage score : Fin n → ℝ)
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    nodeKendallTau (φ ∘ usage) (ψ ∘ score) = nodeKendallTau usage score := by
  rw [nodeKendallTau_eq_sum_univ, nodeKendallTau_eq_sum_univ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.concordanceKernel_eq_mul_sign,
    ProbabilityTheory.concordanceKernel_eq_mul_sign]
  dsimp only [Function.comp_apply]
  rw [sign_sub_of_strictMono hφ, sign_sub_of_strictMono hψ]

/-- Applying a strictly increasing map `φ` to `usage` and a strictly decreasing map `ψ` to `score`
negates `nodeKendallTau`. -/
theorem nodeKendallTau_of_strictAnti_right {n : ℕ} (usage score : Fin n → ℝ)
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    nodeKendallTau (φ ∘ usage) (ψ ∘ score) = -nodeKendallTau usage score := by
  rw [nodeKendallTau_eq_sum_univ, nodeKendallTau_eq_sum_univ, ← mul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.concordanceKernel_eq_mul_sign,
    ProbabilityTheory.concordanceKernel_eq_mul_sign]
  dsimp only [Function.comp_apply]
  rw [sign_sub_of_strictMono hφ, sign_sub_of_strictAnti hψ, mul_neg]

/-- Positive scalar rescaling of `score` leaves `nodeKendallTau` invariant. -/
theorem nodeKendallTau_smul_right_of_pos {n : ℕ} (usage score : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    nodeKendallTau usage (c • score) = nodeKendallTau usage score :=
  nodeKendallTau_of_strictMono usage score strictMono_id (strictMono_mul_left_of_pos hc)

/-- **Constant-score vanishing**: when `score` assigns the same value to all nodes, every pair is
tied in the second coordinate and `nodeKendallTau usage score = 0`. -/
theorem nodeKendallTau_eq_zero_of_const_right {n : ℕ} {usage score : Fin n → ℝ}
    (hscore : ∀ i j : Fin n, score i = score j) :
    nodeKendallTau usage score = 0 := by
  rw [nodeKendallTau_eq_sum_univ]
  suffices ∑ i : Fin n, ∑ j : Fin n,
      ProbabilityTheory.concordanceKernel (usage i, score i) (usage j, score j) = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ProbabilityTheory.concordanceKernel_def, hscore i j, sub_self, mul_zero, Real.sign_zero]

/-- When `usage` assigns the same value to all nodes, `nodeKendallTau usage score = 0`. -/
theorem nodeKendallTau_eq_zero_of_const_left {n : ℕ} {usage score : Fin n → ℝ}
    (husage : ∀ i j : Fin n, usage i = usage j) :
    nodeKendallTau usage score = 0 := by
  rw [nodeKendallTau_comm]
  exact nodeKendallTau_eq_zero_of_const_right husage

@[simp, grind =] theorem nodeKendallTau_const_right {n : ℕ} (usage : Fin n → ℝ) (c : ℝ) :
    nodeKendallTau usage (Function.const (Fin n) c) = 0 :=
  nodeKendallTau_eq_zero_of_const_right fun _ _ ↦ rfl

@[simp, grind =] theorem nodeKendallTau_const_left {n : ℕ} (c : ℝ) (score : Fin n → ℝ) :
    nodeKendallTau (Function.const (Fin n) c) score = 0 :=
  nodeKendallTau_eq_zero_of_const_left fun _ _ ↦ rfl

/-- **Exact `+1` attainment under strict comonotonicity**: when `2 ≤ n`, `usage` has no ties
(`Injective usage`), and `usage` and `score` induce the same strict ordering, `nodeKendallTau`
attains `+1`. -/
theorem nodeKendallTau_eq_one_of_strictOrder {n : ℕ} {usage score : Fin n → ℝ}
    (hn : 2 ≤ n) (hinj : Injective usage)
    (hord : ∀ i j : Fin n, usage i < usage j ↔ score i < score j) :
    nodeKendallTau usage score = 1 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  have hterm : ∀ p ∈ D,
      ProbabilityTheory.concordanceKernel (usage p.1, score p.1) (usage p.2, score p.2) = 1 := by
    intro p hp
    have hne : usage p.1 ≠ usage p.2 := hinj.ne (Finset.mem_filter.mp hp).2
    rw [ProbabilityTheory.concordanceKernel_def]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Real.sign_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
        (sub_neg.mpr ((hord p.1 p.2).mp hlt)))
    · exact Real.sign_of_pos (mul_pos (sub_pos.mpr hgt)
        (sub_pos.mpr ((hord p.2 p.1).mp hgt)))
  rw [nodeKendallTau_eq_sum, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_offDiag_fin_cast, inv_mul_cancel₀ hpos]

/-- Complete characterization of `nodeKendallTau usage score = 1` across all sample sizes
`n : ℕ`. -/
theorem nodeKendallTau_eq_one_iff {n : ℕ} {usage score : Fin n → ℝ} :
    nodeKendallTau usage score = 1 ↔
      2 ≤ n ∧ Injective usage ∧ ∀ i j : Fin n, usage i < usage j ↔ score i < score j := by
  refine ⟨fun h1 ↦ ?_, fun ⟨hn, hinj, hord⟩ ↦ nodeKendallTau_eq_one_of_strictOrder hn hinj hord⟩
  have hn : 2 ≤ n := by
    by_contra hlt
    have h0 := nodeKendallTau_of_le_one (by omega) usage score
    linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  have hsum_eq : (∑ p ∈ D,
      ProbabilityTheory.concordanceKernel (usage p.1, score p.1) (usage p.2, score p.2)) =
      ∑ _p ∈ D, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_offDiag_fin_cast]
    rw [nodeKendallTau_eq_sum] at h1
    exact ((inv_mul_eq_one₀ hpos.ne').mp h1).symm
  have hall : ∀ p ∈ D,
      ProbabilityTheory.concordanceKernel (usage p.1, score p.1) (usage p.2, score p.2) = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨p₀, hp₀, hne1⟩ := hnot
    have hle1 := (abs_le.mp (ProbabilityTheory.abs_concordanceKernel_le_one
      (usage p₀.1, score p₀.1) (usage p₀.2, score p₀.2))).2
    have hlt_sum : (∑ p ∈ D,
        ProbabilityTheory.concordanceKernel (usage p.1, score p.1) (usage p.2, score p.2)) <
        ∑ _p ∈ D, (1 : ℝ) :=
      Finset.sum_lt_sum (fun p _ ↦ (abs_le.mp (ProbabilityTheory.abs_concordanceKernel_le_one
        (usage p.1, score p.1) (usage p.2, score p.2))).2) ⟨p₀, hp₀, lt_of_le_of_ne hle1 hne1⟩
    exact hlt_sum.ne hsum_eq
  have hprod_pos : ∀ {i j : Fin n}, i ≠ j → 0 < (usage i - usage j) * (score i - score j) := by
    intro i j hij
    have hk := hall (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    rw [ProbabilityTheory.concordanceKernel_def] at hk
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hneg | hz
    · rw [Real.sign_of_neg hneg] at hk; norm_num at hk
    · rw [hz, Real.sign_zero] at hk; norm_num at hk
  refine ⟨hn, fun i j heq ↦ ?_, fun i j ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩⟩
  · by_contra hne
    have hp := hprod_pos hne
    rw [heq, sub_self, zero_mul] at hp
    exact lt_irrefl 0 hp
  · have hne : i ≠ j := fun e ↦ hij.ne (congrArg usage e)
    have hp := hprod_pos hne
    nlinarith
  · have hne : i ≠ j := fun e ↦ hij.ne (congrArg score e)
    have hp := hprod_pos hne
    nlinarith

/-- **Exact `-1` attainment under strict antitonicity**: when `2 ≤ n`, `usage` has no ties
(`Injective usage`), and `score` reverses the strict ordering of `usage`, `nodeKendallTau` attains
`-1`. -/
theorem nodeKendallTau_eq_neg_one_of_antiOrder {n : ℕ} {usage score : Fin n → ℝ}
    (hn : 2 ≤ n) (hinj : Injective usage)
    (hord : ∀ i j : Fin n, usage i < usage j ↔ score j < score i) :
    nodeKendallTau usage score = -1 := by
  have hneg : nodeKendallTau usage ((fun x : ℝ ↦ -x) ∘ score) = 1 :=
    nodeKendallTau_eq_one_of_strictOrder hn hinj fun i j ↦ by
      dsimp only [Function.comp_apply]
      rw [neg_lt_neg_iff]
      exact hord i j
  have hanti := nodeKendallTau_of_strictAnti_right usage score strictMono_id
    (fun _ _ h ↦ neg_lt_neg h)
  dsimp only [id_comp] at hanti
  linarith

/-- Complete characterization of `nodeKendallTau usage score = -1` across all sample sizes
`n : ℕ`. -/
theorem nodeKendallTau_eq_neg_one_iff {n : ℕ} {usage score : Fin n → ℝ} :
    nodeKendallTau usage score = -1 ↔
      2 ≤ n ∧ Injective usage ∧ ∀ i j : Fin n, usage i < usage j ↔ score j < score i := by
  have hanti := nodeKendallTau_of_strictAnti_right usage score strictMono_id
    (fun _ _ h ↦ neg_lt_neg h)
  dsimp only [id_comp] at hanti
  have heq : nodeKendallTau usage score = -1 ↔
      nodeKendallTau usage ((fun x : ℝ ↦ -x) ∘ score) = 1 := by
    constructor <;> intro h <;> linarith
  rw [heq, nodeKendallTau_eq_one_iff]
  simp only [Function.comp_apply, neg_lt_neg_iff]

end NodeKendallTau

/-! ### 2. BTDW Centrality Kendall's Tau and Regular-Graph Vanishing -/

section BTDWKendallTau
variable {V : Type*} [Fintype V]

/-- Empirical Kendall's tau rank correlation between a benchmark node function `usage : V → ℝ` and
the backtrack-downweighted Katz centrality `btdwKatzCentrality D θ α` on a finite digraph `D`,
indexed via a bijection `e : Fin (Fintype.card V) ≃ V`. -/
noncomputable def btdwKendallTau (e : Fin (Fintype.card V) ≃ V) (usage : V → ℝ) (D : Digraph V)
    (θ α : ℝ) : ℝ :=
  nodeKendallTau (usage ∘ e) (btdwKatzCentrality D θ α ∘ e)

/-- Definitional unfolding of `BTDW.btdwKendallTau`. -/
lemma btdwKendallTau_def (e : Fin (Fintype.card V) ≃ V) (usage : V → ℝ) (D : Digraph V)
    (θ α : ℝ) :
    btdwKendallTau e usage D θ α =
      nodeKendallTau (usage ∘ e) (btdwKatzCentrality D θ α ∘ e) := rfl

/-- Vertex-enumeration independence: `btdwKendallTau` does not depend on the choice of bijection
`e : Fin (Fintype.card V) ≃ V`. -/
theorem btdwKendallTau_congr_equiv (e₁ e₂ : Fin (Fintype.card V) ≃ V) (usage : V → ℝ)
    (D : Digraph V) (θ α : ℝ) :
    btdwKendallTau e₁ usage D θ α = btdwKendallTau e₂ usage D θ α := by
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e₁.trans e₂.symm
  have hu : usage ∘ e₁ = (usage ∘ e₂) ∘ σ := by ext i; simp [σ]
  have hs : btdwKatzCentrality D θ α ∘ e₁ = (btdwKatzCentrality D θ α ∘ e₂) ∘ σ := by
    ext i; simp [σ]
  rw [btdwKendallTau_def, btdwKendallTau_def, hu, hs, nodeKendallTau_comp_equiv]

/-- At zero attenuation `α = 0`, `btdwKatzCentrality D θ 0 = 1` is constant and `btdwKendallTau`
vanishes. -/
@[simp, grind =] theorem btdwKendallTau_zero_right (e : Fin (Fintype.card V) ≃ V) (usage : V → ℝ)
    (D : Digraph V) (θ : ℝ) :
    btdwKendallTau e usage D θ 0 = 0 := by
  rw [btdwKendallTau_def, btdwKatzCentrality_zero]
  exact nodeKendallTau_eq_zero_of_const_right fun _ _ ↦ rfl

/-- Universal bound `|btdwKendallTau e usage D θ α| ≤ 1`. -/
theorem abs_btdwKendallTau_le_one (e : Fin (Fintype.card V) ≃ V) (usage : V → ℝ) (D : Digraph V)
    (θ α : ℝ) :
    |btdwKendallTau e usage D θ α| ≤ 1 :=
  abs_nodeKendallTau_le_one _ _

/-- `btdwKendallTau e usage D θ α` always lies in `Set.Icc (-1) 1`. -/
theorem btdwKendallTau_mem_Icc (e : Fin (Fintype.card V) ≃ V) (usage : V → ℝ) (D : Digraph V)
    (θ α : ℝ) :
    btdwKendallTau e usage D θ α ∈ Set.Icc (-1) 1 :=
  nodeKendallTau_mem_Icc _ _

/-- **$\ell^1$-normalization invariance of BTDW Katz rank correlation**: on a nonempty digraph in
the nonnegative summable regime (`0 ≤ θ`, `0 ≤ α`), normalizing `btdwKatzCentrality D θ α` by its
$\ell^1$ sum `∑ u : V, btdwKatzCentrality D θ α u` leaves its Kendall rank correlation with `usage`
unchanged. -/
theorem nodeKendallTau_div_sum_btdwKatzCentrality [Nonempty V]
    (e : Fin (Fintype.card V) ≃ V) (usage : V → ℝ) {D : Digraph V} {θ α : ℝ}
    (hθ : 0 ≤ θ) (hα : 0 ≤ α)
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    nodeKendallTau (usage ∘ e)
        ((fun i : V ↦ btdwKatzCentrality D θ α i / ∑ u : V, btdwKatzCentrality D θ α u) ∘ e) =
      btdwKendallTau e usage D θ α := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < ∑ u : V, btdwKatzCentrality D θ α u :=
    Finset.sum_pos' (fun u _ ↦ (zero_le_one.trans (one_le_btdwKatzCentrality hθ hα hsum u)))
      ⟨v₀, Finset.mem_univ v₀, zero_lt_one.trans_le (one_le_btdwKatzCentrality hθ hα hsum v₀)⟩
  have hsmul : ((fun i : V ↦ btdwKatzCentrality D θ α i / ∑ u : V, btdwKatzCentrality D θ α u) ∘ e)
      = (∑ u : V, btdwKatzCentrality D θ α u)⁻¹ • (btdwKatzCentrality D θ α ∘ e) := by
    ext i
    simp [div_eq_inv_mul]
  rw [hsmul, btdwKendallTau_def, nodeKendallTau_smul_right_of_pos _ _ (inv_pos.mpr hpos)]

private def regWalkRowSum (d : ℕ) (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => d
  | 2 => (d : ℝ) ^ 2 - (1 - θ) * d
  | k + 3 =>
    (d : ℝ) * regWalkRowSum d θ (k + 2) + (1 - θ) * ((1 - θ) - d) * regWalkRowSum d θ (k + 1)

private lemma backtrackWalkMatrix_mulVec_one_of_isSymmetric_of_isRegular {D : Digraph V} {d : ℕ}
    (hsymm : D.IsSymmetric) (hreg : D.IsRegularOfDegree d) (θ : ℝ) :
    ∀ k : ℕ, D.backtrackWalkMatrix θ k *ᵥ (1 : V → ℝ) = regWalkRowSum d θ k • (1 : V → ℝ) := by
  classical
  have hadj : D.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext u
    simpa [Matrix.mulVec, dotProduct] using hreg.sum_adjMatrix_row ℝ u
  have hret : D.returnDegMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext u
    rw [Digraph.returnDegMatrix_def, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.one_apply, mul_one,
      smul_eq_mul, mul_one, ← D.returnDegMatrix_apply_self ℝ u,
      Digraph.returnDegMatrix_diag_eq_outDegree_inf_reverse,
      Digraph.isSymmetric_iff_reverse_eq.mp hsymm, inf_idem, hreg.outDegree_eq u]
  have hstep (k : ℕ)
      (ih1 : D.backtrackWalkMatrix θ (k + 1) *ᵥ (1 : V → ℝ) =
        regWalkRowSum d θ (k + 1) • (1 : V → ℝ))
      (ih2 : D.backtrackWalkMatrix θ (k + 2) *ᵥ (1 : V → ℝ) =
        regWalkRowSum d θ (k + 2) • (1 : V → ℝ)) :
      D.backtrackWalkMatrix θ (k + 3) *ᵥ (1 : V → ℝ) =
        regWalkRowSum d θ (k + 3) • (1 : V → ℝ) := by
    rw [hsymm.backtrackWalkMatrix_add_three θ k, Matrix.add_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hadj, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hret, ← sub_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, ih1, ih2,
      smul_smul, smul_smul, smul_smul, ← add_smul, regWalkRowSum]
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [Digraph.backtrackWalkMatrix_zero, regWalkRowSum]
    | 1 => simpa [Digraph.backtrackWalkMatrix_one, regWalkRowSum] using hadj
    | 2 =>
      rw [Digraph.backtrackWalkMatrix_two, Matrix.sub_mulVec, sq, ← Matrix.mulVec_mulVec, hadj,
        Matrix.mulVec_smul, hadj, Matrix.smul_mulVec, hret, smul_smul, smul_smul, ← sub_smul,
        regWalkRowSum, sq]
    | k + 3 => exact hstep k (ih (k + 1) (by omega)) (ih (k + 2) (by omega))

private lemma btdwKatzCentrality_eq_const_of_isSymmetric_of_isRegular {D : Digraph V} {d : ℕ}
    (hsymm : D.IsSymmetric) (hreg : D.IsRegularOfDegree d) {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    btdwKatzCentrality D θ α =
      Function.const V (∑' k : ℕ, α ^ k * regWalkRowSum d θ k) := by
  rw [btdwKatzCentrality_eq_btdwResolvent_mulVec_one hsum]
  ext u
  have hentry := (summable_btdw_iff_forall_entry D θ α).mp hsum u
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, btdwResolvent_apply hsum,
    Function.const_apply]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hentry j)]
  refine tsum_congr fun k ↦ ?_
  rw [← Finset.mul_sum]
  have hrow :=
    congrFun (backtrackWalkMatrix_mulVec_one_of_isSymmetric_of_isRegular hsymm hreg θ k) u
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul] at hrow
  rw [hrow]

private lemma isRegularOfDegree_toDigraph {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) : G.toDigraph.IsRegularOfDegree d := by
  classical
  intro v
  have hout : G.toDigraph.outDegree v = d := by
    rw [G.toDigraph.outDegree_eq_card_filter, ← hreg.degree_eq v, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp
  refine ⟨hout, ?_⟩
  rw [← G.toDigraph.outDegree_reverse,
    Digraph.isSymmetric_iff_reverse_eq.mp G.isSymmetric_toDigraph]
  exact hout

/-- On any symmetric `d`-regular finite digraph `D` inside the summable regime, all vertices have
identical BTDW Katz centrality and `btdwKendallTau e usage D θ α = 0`. -/
theorem btdwKendallTau_eq_zero_of_isSymmetric_of_isRegular
    (e : Fin (Fintype.card V) ≃ V) (usage : V → ℝ) {D : Digraph V} {d : ℕ}
    (hsymm : D.IsSymmetric) (hreg : D.IsRegularOfDegree d) {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    btdwKendallTau e usage D θ α = 0 := by
  rw [btdwKendallTau_def, btdwKatzCentrality_eq_const_of_isSymmetric_of_isRegular hsymm hreg hsum]
  exact nodeKendallTau_eq_zero_of_const_right fun _ _ ↦ rfl

/-- **Regular-graph ranking degeneracy**: on any `d`-regular undirected simple graph `G`, inside the
convergence regime of `btdwResolvent G.toDigraph θ α`, `btdwKatzCentrality G.toDigraph θ α` ranks
all vertices equally and has zero Kendall rank correlation with every benchmark `usage`. -/
theorem btdwKendallTau_eq_zero_of_isRegular
    (e : Fin (Fintype.card V) ≃ V) (usage : V → ℝ) {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {θ α : ℝ}
    (hsum : Summable fun k : ℕ ↦ α ^ k • G.toDigraph.backtrackWalkMatrix θ k) :
    btdwKendallTau e usage G.toDigraph θ α = 0 :=
  btdwKendallTau_eq_zero_of_isSymmetric_of_isRegular e usage G.isSymmetric_toDigraph
    (isRegularOfDegree_toDigraph hreg) hsum

end BTDWKendallTau

/-! ### 3. $\ell^2$-Normalized Inverse Participation Ratio and Localization Bounds -/

section NormalizedIPR
variable {V : Type*} [Fintype V]

/-- The $\ell^2$-normalized inverse participation ratio of a vector `x : V → ℝ`, defined as
`inverseParticipationRatio (((∑ i : V, x i ^ 2).sqrt)⁻¹ • x)`, measuring node-centrality
localization independently of scalar normalization. -/
noncomputable def normalizedIPR (x : V → ℝ) : ℝ :=
  inverseParticipationRatio (((∑ i : V, x i ^ 2).sqrt)⁻¹ • x)

/-- Definitional unfolding of `BTDW.normalizedIPR`. -/
lemma normalizedIPR_def (x : V → ℝ) :
    normalizedIPR x = inverseParticipationRatio (((∑ i : V, x i ^ 2).sqrt)⁻¹ • x) := rfl

@[simp, grind =] theorem normalizedIPR_zero : normalizedIPR (0 : V → ℝ) = 0 := by
  rw [normalizedIPR_def, smul_zero, inverseParticipationRatio_def]
  simp

/-- On $\ell^2$-unit vectors (`∑ i, x i ^ 2 = 1`), `normalizedIPR x` agrees with
`inverseParticipationRatio x`. -/
theorem normalizedIPR_of_sum_sq_eq_one {x : V → ℝ} (hx : ∑ i : V, x i ^ 2 = 1) :
    normalizedIPR x = inverseParticipationRatio x := by
  rw [normalizedIPR_def, hx, Real.sqrt_one, inv_one, one_smul]

/-- Nonnegativity of `BTDW.normalizedIPR` for all `x : V → ℝ`. -/
theorem normalizedIPR_nonneg (x : V → ℝ) : 0 ≤ normalizedIPR x :=
  inverseParticipationRatio_nonneg _

private lemma sum_sq_pos_of_ne_zero {x : V → ℝ} (hx : x ≠ 0) : 0 < ∑ i : V, x i ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

private lemma sum_sq_normVec_eq_one {x : V → ℝ} (hx : x ≠ 0) :
    ∑ i : V, ((((∑ j : V, x j ^ 2).sqrt)⁻¹ • x) i) ^ 2 = 1 := by
  have hs : 0 < ∑ j : V, x j ^ 2 := sum_sq_pos_of_ne_zero hx
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hs.le]
  exact inv_mul_cancel₀ hs.ne'

/-- **Moment-ratio formula**: `normalizedIPR x = (∑ i : V, x i ^ 4) / (∑ i : V, x i ^ 2) ^ 2` for
every `x : V → ℝ`. -/
theorem normalizedIPR_eq_div (x : V → ℝ) :
    normalizedIPR x = (∑ i : V, x i ^ 4) / (∑ i : V, x i ^ 2) ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hs : 0 ≤ ∑ j : V, x j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)
    rw [normalizedIPR_def, inverseParticipationRatio_def]
    have hpow : (((∑ j : V, x j ^ 2).sqrt)⁻¹) ^ 4 = ((∑ j : V, x j ^ 2) ^ 2)⁻¹ := by
      calc (((∑ j : V, x j ^ 2).sqrt)⁻¹) ^ 4
          = ((((∑ j : V, x j ^ 2).sqrt) ^ 2) ^ 2)⁻¹ := by ring
        _ = ((∑ j : V, x j ^ 2) ^ 2)⁻¹ := by rw [Real.sq_sqrt hs]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hpow, div_eq_inv_mul]

/-- **Scale invariance**: `normalizedIPR (c • x) = normalizedIPR x` for every nonzero scalar
`c ≠ 0` (in particular, $\ell^1$-normalization leaves `normalizedIPR` unchanged). -/
theorem normalizedIPR_smul {c : ℝ} (hc : c ≠ 0) (x : V → ℝ) :
    normalizedIPR (c • x) = normalizedIPR x := by
  rw [normalizedIPR_eq_div, normalizedIPR_eq_div]
  have h4 : ∑ i : V, (c * x i) ^ 4 = c ^ 4 * ∑ i : V, x i ^ 4 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  have h2 : (∑ i : V, (c * x i) ^ 2) ^ 2 = c ^ 4 * (∑ i : V, x i ^ 2) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  simp only [Pi.smul_apply, smul_eq_mul, h4, h2]
  exact mul_div_mul_left _ _ (pow_ne_zero 4 hc)

/-- Relabeling vertices along an equivalence `e : W ≃ V` preserves `normalizedIPR`. -/
theorem normalizedIPR_comp_equiv {W : Type*} [Fintype W] (e : W ≃ V) (x : V → ℝ) :
    normalizedIPR (x ∘ e) = normalizedIPR x := by
  rw [normalizedIPR_eq_div, normalizedIPR_eq_div]
  have h4 : ∑ w : W, x (e w) ^ 4 = ∑ v : V, x v ^ 4 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have h2 : ∑ w : W, x (e w) ^ 2 = ∑ v : V, x v ^ 2 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
  dsimp only [Function.comp_apply]
  rw [h4, h2]

/-- Universal upper bound `normalizedIPR x ≤ 1` for every vector `x : V → ℝ`. -/
theorem normalizedIPR_le_one (x : V → ℝ) : normalizedIPR x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact inverseParticipationRatio_le_one (sum_sq_normVec_eq_one hx)

/-- **Cauchy–Schwarz delocalization lower bound**: every nonzero vector `x : V → ℝ` satisfies
`(Fintype.card V : ℝ)⁻¹ ≤ normalizedIPR x`. -/
theorem card_inv_le_normalizedIPR {x : V → ℝ} (hx : x ≠ 0) :
    (Fintype.card V : ℝ)⁻¹ ≤ normalizedIPR x := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx
  have : Nonempty V := ⟨i₀⟩
  exact card_inv_le_inverseParticipationRatio (sum_sq_normVec_eq_one hx)

/-- Sharp interval enclosure `normalizedIPR x ∈ Set.Icc (Fintype.card V : ℝ)⁻¹ 1` for every nonzero
vector `x : V → ℝ`. -/
theorem normalizedIPR_mem_Icc {x : V → ℝ} (hx : x ≠ 0) :
    normalizedIPR x ∈ Set.Icc (Fintype.card V : ℝ)⁻¹ 1 :=
  ⟨card_inv_le_normalizedIPR hx, normalizedIPR_le_one x⟩

/-- Upper-bound attainment: every nonzero coordinate-concentrated vector `Pi.single i₀ c` (`c ≠ 0`)
achieves `normalizedIPR = 1`. -/
@[simp] theorem normalizedIPR_single [DecidableEq V] (i₀ : V) {c : ℝ} (hc : c ≠ 0) :
    normalizedIPR (Pi.single (M := fun _ : V ↦ ℝ) i₀ c) = 1 := by
  have hsmul : Pi.single (M := fun _ : V ↦ ℝ) i₀ c =
      c • Pi.single (M := fun _ : V ↦ ℝ) i₀ (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  rw [hsmul, normalizedIPR_smul hc, normalizedIPR_of_sum_sq_eq_one (sum_sq_single_one i₀),
    inverseParticipationRatio_single_one]

/-- Lower-bound attainment: on a nonempty finite set `V`, every nonzero constant vector
`Function.const V c` (`c ≠ 0`) achieves `normalizedIPR = (Fintype.card V : ℝ)⁻¹`. -/
@[simp] theorem normalizedIPR_const [Nonempty V] {c : ℝ} (hc : c ≠ 0) :
    normalizedIPR (Function.const V c) = (Fintype.card V : ℝ)⁻¹ := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hs : c * (Fintype.card V : ℝ).sqrt ≠ 0 :=
    mul_ne_zero hc (Real.sqrt_pos.mpr hcard).ne'
  have hsmul : Function.const V c =
      (c * (Fintype.card V : ℝ).sqrt) • (fun _ : V ↦ ((Fintype.card V : ℝ).sqrt)⁻¹) := by
    ext i
    rw [Function.const_apply, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hcard).ne']
  rw [hsmul, normalizedIPR_smul hs, normalizedIPR_of_sum_sq_eq_one sum_sq_uniformUnitVec,
    inverseParticipationRatio_uniformUnitVec]

/-- On any nonempty finite digraph `D` in the nonnegative summable regime (`0 ≤ θ`, `0 ≤ α`),
`normalizedIPR (btdwKatzCentrality D θ α)` lies in `Set.Icc (Fintype.card V : ℝ)⁻¹ 1`. -/
theorem normalizedIPR_btdwKatzCentrality_mem_Icc [Nonempty V] {D : Digraph V} {θ α : ℝ}
    (hθ : 0 ≤ θ) (hα : 0 ≤ α)
    (hsum : Summable fun k : ℕ ↦ α ^ k • D.backtrackWalkMatrix θ k) :
    normalizedIPR (btdwKatzCentrality D θ α) ∈ Set.Icc (Fintype.card V : ℝ)⁻¹ 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine normalizedIPR_mem_Icc fun h0 ↦ ?_
  have h1 := one_le_btdwKatzCentrality hθ hα hsum v₀
  rw [h0, Pi.zero_apply] at h1
  linarith

/-- **Complete delocalization on regular graphs**: on any nonempty `d`-regular simple graph `G` in
the nonnegative summable regime (`0 ≤ θ`, `0 ≤ α`), `btdwKatzCentrality G.toDigraph θ α` attains the
global minimum `normalizedIPR = (Fintype.card V : ℝ)⁻¹`. -/
theorem normalizedIPR_btdwKatzCentrality_of_isRegular [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) {θ α : ℝ}
    (hθ : 0 ≤ θ) (hα : 0 ≤ α)
    (hsum : Summable fun k : ℕ ↦ α ^ k • G.toDigraph.backtrackWalkMatrix θ k) :
    normalizedIPR (btdwKatzCentrality G.toDigraph θ α) = (Fintype.card V : ℝ)⁻¹ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hconst := btdwKatzCentrality_eq_const_of_isSymmetric_of_isRegular G.isSymmetric_toDigraph
    (isRegularOfDegree_toDigraph hreg) hsum
  have hc_ge : 1 ≤ ∑' k : ℕ, α ^ k * regWalkRowSum d θ k := by
    have h1 := one_le_btdwKatzCentrality hθ hα hsum v₀
    rwa [hconst, Function.const_apply] at h1
  rw [hconst, normalizedIPR_const (by linarith)]

end NormalizedIPR

/-! ### 4. Concrete Separation, Non-Vacuity, and Single-Arc Centrality Witnesses -/

section Witnesses

/-- Nonlinear comonotone witness on `Fin 3`: `i ↦ (i : ℝ)` and `i ↦ (i : ℝ) ^ 2 + 1` achieve
`nodeKendallTau = 1`. -/
theorem nodeKendallTau_fin3_strictOrder :
    nodeKendallTau (fun i : Fin 3 ↦ (i : ℝ)) (fun i : Fin 3 ↦ (i : ℝ) ^ 2 + 1) = 1 := by
  refine nodeKendallTau_eq_one_of_strictOrder (by decide)
    (fun i j h ↦ Fin.ext (Nat.cast_injective (R := ℝ) h)) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> norm_num

/-- Strict antitone witness on `Fin 3`: `i ↦ (i : ℝ)` and `i ↦ -(i : ℝ)` achieve
`nodeKendallTau = -1`. -/
theorem nodeKendallTau_fin3_antiOrder :
    nodeKendallTau (fun i : Fin 3 ↦ (i : ℝ)) (fun i : Fin 3 ↦ -(i : ℝ)) = -1 := by
  refine nodeKendallTau_eq_neg_one_of_antiOrder (by decide)
    (fun i j h ↦ Fin.ext (Nat.cast_injective (R := ℝ) h)) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> norm_num

/-- Tie-free zero-concordance witness on `Fin 4`: both `![0, 1, 2, 3]` and `![1, 3, 0, 2]` are
injective, yet have balanced concordant and discordant pairs (`nodeKendallTau = 0`). -/
theorem nodeKendallTau_fin4_injective_eq_zero :
    Injective (![0, 1, 2, 3] : Fin 4 → ℝ) ∧
      Injective (![1, 3, 0, 2] : Fin 4 → ℝ) ∧
      nodeKendallTau (![0, 1, 2, 3] : Fin 4 → ℝ) (![1, 3, 0, 2] : Fin 4 → ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · rw [nodeKendallTau_eq_sum_univ]
    simp only [Fin.sum_univ_four, ProbabilityTheory.concordanceKernel_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Real.sign_of_pos, Real.sign_of_neg]

/-- Strict localization separation on `Fin (k + 2)` (`Nontrivial`): any nonzero uniform vector has
`normalizedIPR = ((k : ℝ) + 2)⁻¹`, strictly smaller than `1 = normalizedIPR (Pi.single 0 c)`. -/
theorem normalizedIPR_const_lt_single (k : ℕ) {c : ℝ} (hc : c ≠ 0) :
    normalizedIPR (Function.const (Fin (k + 2)) c) <
      normalizedIPR (Pi.single (M := fun _ : Fin (k + 2) ↦ ℝ) 0 c) := by
  rw [normalizedIPR_const hc, normalizedIPR_single 0 hc, Fintype.card_fin, Nat.cast_add,
    Nat.cast_ofNat]
  have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact inv_lt_one_of_one_lt₀ hk

/-- Interior localization witness on `Fin 4`: the two-node supported vector `![1, 1, 0, 0]` has
`normalizedIPR = 1 / 2`, lying strictly between the uniform minimum `1 / 4` and the basis maximum
`1`. -/
theorem normalizedIPR_fin4_two_support :
    normalizedIPR (![1, 1, 0, 0] : Fin 4 → ℝ) = 1 / 2 ∧
      (Fintype.card (Fin 4) : ℝ)⁻¹ < normalizedIPR (![1, 1, 0, 0] : Fin 4 → ℝ) ∧
      normalizedIPR (![1, 1, 0, 0] : Fin 4 → ℝ) < 1 := by
  have heval : normalizedIPR (![1, 1, 0, 0] : Fin 4 → ℝ) = 1 / 2 := by
    rw [normalizedIPR_eq_div]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨heval, ?_, ?_⟩ <;> rw [heval] <;> norm_num

private lemma backtrackWalkMatrix_singleEdgeFin2_eq_zero_of_two_le (θ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    singleEdgeFin2.backtrackWalkMatrix θ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsq : singleEdgeFin2.adjMatrix ℝ ^ 2 = 0 := by
    ext u v
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases u <;> fin_cases v <;> simp [Digraph.adjMatrix_apply]
  rw [isOriented_singleEdgeFin2.backtrackWalkMatrix_eq_pow, pow_add, hsq, zero_mul]

/-- For all real parameters `θ, α : ℝ`, the backtrack-downweighted walk series on `singleEdgeFin2`
has support in `{0, 1}` and is summable. -/
theorem summable_singleEdgeFin2 (θ α : ℝ) :
    Summable fun k : ℕ ↦ α ^ k • singleEdgeFin2.backtrackWalkMatrix θ k := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_
  have hk2 : 2 ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
  rw [backtrackWalkMatrix_singleEdgeFin2_eq_zero_of_two_le θ hk2, smul_zero]

/-- Exact closed-form evaluation of `btdwKatzCentrality singleEdgeFin2 θ α`: vertex `0` has score
`1 + α` and vertex `1` has score `1`. -/
theorem btdwKatzCentrality_singleEdgeFin2 (θ α : ℝ) :
    btdwKatzCentrality singleEdgeFin2 θ α 0 = 1 + α ∧
      btdwKatzCentrality singleEdgeFin2 θ α 1 = 1 := by
  constructor
  · rw [btdwKatzCentrality_apply, tsum_eq_single 0]
    · rw [Fin.sum_univ_two]
      simp only [zero_add, pow_one, Digraph.backtrackWalkMatrix_one, Digraph.adjMatrix_apply,
        singleEdgeFin2_adj]
      norm_num
    · intro k hk
      rw [backtrackWalkMatrix_singleEdgeFin2_eq_zero_of_two_le θ (by omega)]
      simp
  · rw [btdwKatzCentrality_apply, tsum_eq_single 0]
    · rw [Fin.sum_univ_two]
      simp only [zero_add, pow_one, Digraph.backtrackWalkMatrix_one, Digraph.adjMatrix_apply,
        singleEdgeFin2_adj]
      norm_num
    · intro k hk
      rw [backtrackWalkMatrix_singleEdgeFin2_eq_zero_of_two_le θ (by omega)]
      simp

private lemma nodeKendallTau_comp_finCongr {m n : ℕ} (h : m = n) (usage score : Fin n → ℝ) :
    nodeKendallTau (usage ∘ finCongr h) (score ∘ finCongr h) = nodeKendallTau usage score := by
  subst h
  rfl

/-- Closed-form evaluation of `nodeKendallTau` on two-node vectors (`Fin 2`). -/
theorem nodeKendallTau_fin2 (usage score : Fin 2 → ℝ) :
    nodeKendallTau usage score =
      Real.sign ((usage 0 - usage 1) * (score 0 - score 1)) := by
  rw [nodeKendallTau_eq_sum_univ, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    ProbabilityTheory.concordanceKernel_self, ProbabilityTheory.concordanceKernel_self,
    ProbabilityTheory.concordanceKernel_comm (usage 1, score 1) (usage 0, score 0),
    ProbabilityTheory.concordanceKernel_def]
  have h2 : (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1))⁻¹ = 1 / 2 := by norm_num
  rw [h2]
  ring

/-- On `singleEdgeFin2` (`0 → 1`), for every `θ : ℝ` and `0 < α`, `btdwKatzCentrality` achieves
perfect positive Kendall concordance `+1` with vertex outdegree. -/
theorem btdwKendallTau_singleEdgeFin2_outDegree
    (e : Fin (Fintype.card (Fin 2)) ≃ Fin 2) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    btdwKendallTau e (fun u : Fin 2 ↦ (singleEdgeFin2.outDegree u : ℝ)) singleEdgeFin2 θ α = 1 := by
  rw [btdwKendallTau_congr_equiv e (finCongr (Fintype.card_fin 2)), btdwKendallTau_def,
    nodeKendallTau_comp_finCongr (Fintype.card_fin 2), nodeKendallTau_fin2]
  have hout0 : singleEdgeFin2.outDegree 0 = 1 := by
    rw [singleEdgeFin2.outDegree_eq_card_filter]; decide
  have hout1 : singleEdgeFin2.outDegree 1 = 0 := by
    rw [singleEdgeFin2.outDegree_eq_card_filter]; decide
  obtain ⟨hc0, hc1⟩ := btdwKatzCentrality_singleEdgeFin2 θ α
  rw [hout0, hout1, hc0, hc1]
  exact Real.sign_of_pos (by push_cast; linarith)

/-- On `singleEdgeFin2` (`0 → 1`), for every `θ : ℝ` and `0 < α`, `btdwKatzCentrality` achieves
perfect negative Kendall concordance `-1` with vertex indegree. -/
theorem btdwKendallTau_singleEdgeFin2_anti
    (e : Fin (Fintype.card (Fin 2)) ≃ Fin 2) (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    btdwKendallTau e (fun u : Fin 2 ↦ (singleEdgeFin2.inDegree u : ℝ)) singleEdgeFin2 θ α = -1 := by
  rw [btdwKendallTau_congr_equiv e (finCongr (Fintype.card_fin 2)), btdwKendallTau_def,
    nodeKendallTau_comp_finCongr (Fintype.card_fin 2), nodeKendallTau_fin2]
  have hin0 : singleEdgeFin2.inDegree 0 = 0 := by
    rw [singleEdgeFin2.inDegree_eq_card_filter]; decide
  have hin1 : singleEdgeFin2.inDegree 1 = 1 := by
    rw [singleEdgeFin2.inDegree_eq_card_filter]; decide
  obtain ⟨hc0, hc1⟩ := btdwKatzCentrality_singleEdgeFin2 θ α
  rw [hin0, hin1, hc0, hc1]
  exact Real.sign_of_neg (by push_cast; linarith)

/-- On `singleEdgeFin2`, for every `θ : ℝ` and `0 < α`,
`normalizedIPR (btdwKatzCentrality singleEdgeFin2 θ α)` lies strictly inside `(1 / 2, 1)`. -/
theorem normalizedIPR_btdwKatzCentrality_singleEdgeFin2_mem_Ioo (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    normalizedIPR (btdwKatzCentrality singleEdgeFin2 θ α) ∈ Set.Ioo (1 / 2) 1 := by
  obtain ⟨hc0, hc1⟩ := btdwKatzCentrality_singleEdgeFin2 θ α
  rw [normalizedIPR_eq_div, Fin.sum_univ_two, Fin.sum_univ_two, hc0, hc1, one_pow, one_pow]
  have hden : 0 < ((1 + α) ^ 2 + 1) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
    have hsq : 0 < ((1 + α) ^ 2 - 1) ^ 2 := sq_pos_of_pos (by nlinarith)
    nlinarith
  · rw [div_lt_one hden]
    nlinarith [sq_pos_of_pos (by linarith : 0 < 1 + α)]

/-- **Strict $\alpha$-monotonicity of localization on `singleEdgeFin2`**: as attenuation `α ≥ 0`
increases, `normalizedIPR (btdwKatzCentrality singleEdgeFin2 θ α)` strictly increases from `1 / 2`
toward `1`. -/
theorem strictMonoOn_normalizedIPR_btdwKatzCentrality_singleEdgeFin2 (θ : ℝ) :
    StrictMonoOn (fun α : ℝ ↦ normalizedIPR (btdwKatzCentrality singleEdgeFin2 θ α))
      (Set.Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [Set.mem_Ici] at hα₁ hα₂
  obtain ⟨hc10, hc11⟩ := btdwKatzCentrality_singleEdgeFin2 θ α₁
  obtain ⟨hc20, hc21⟩ := btdwKatzCentrality_singleEdgeFin2 θ α₂
  dsimp only
  rw [normalizedIPR_eq_div, normalizedIPR_eq_div, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, hc10, hc11, hc20, hc21, one_pow, one_pow]
  set t₁ : ℝ := (1 + α₁) ^ 2
  set t₂ : ℝ := (1 + α₂) ^ 2
  have ht₁ : 1 ≤ t₁ := by dsimp [t₁]; nlinarith
  have ht_lt : t₁ < t₂ := by dsimp [t₁, t₂]; nlinarith
  have hd₁ : 0 < (t₁ + 1) ^ 2 := by positivity
  have hd₂ : 0 < (t₂ + 1) ^ 2 := by positivity
  have hpow1 : (1 + α₁) ^ 4 = t₁ ^ 2 := by dsimp [t₁]; ring
  have hpow2 : (1 + α₂) ^ 4 = t₂ ^ 2 := by dsimp [t₂]; ring
  rw [hpow1, hpow2, div_lt_div_iff₀ hd₁ hd₂]
  have hdiff : (t₂ ^ 2 + 1) * (t₁ + 1) ^ 2 - (t₁ ^ 2 + 1) * (t₂ + 1) ^ 2 =
      2 * (t₂ - t₁) * (t₁ * t₂ - 1) := by ring
  have hmul : 1 < t₁ * t₂ := by nlinarith
  nlinarith

end Witnesses

end Papers.arxiv_2012_02999
