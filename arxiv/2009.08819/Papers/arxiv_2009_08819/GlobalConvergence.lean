module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehecatl Antonio del Rio-Chanona, Panagiotis
   Petsagkourakis, Eric Bradford, Jose Eduardo Alves Graciano, Benoit Chachuat, "Real-Time
   Optimization Meets Bayesian Optimization and Derivative-Free Optimization: A Tale of Modifier
   Adaptation", arXiv:2009.08819 (v2), https://arxiv.org/abs/2009.08819. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_08819.Algorithm
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Global Convergence of Unconstrained Noiseless MA-GP-TR

This module proves first-order global convergence
(`lim_{k → ∞} ‖∇ G₀ᵖ(u^k)‖ = 0`) for unconstrained noiseless trust-region modifier adaptation
(Section 3.1, Algorithm 1) under plant smoothness and lower boundedness (Appendix A,
Assumption A.1) and uniform full linearity of the modified cost models (Appendix A,
Assumption A.2), formalizing the unconstrained noiseless convergence statement in Appendix A of
`arXiv:2009.08819v2` (citing Conn et al., 2009, Theorem 10.13) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_08819.global_convergence_unconstrained_rto`: Appendix A global convergence
  result (`CACE_revision1.tex:809`) establishing `‖∇ G₀ᵖ(u^k)‖ → 0` as `k → ∞`.
- `Papers.arxiv_2009_08819.isKKTPoint_of_tendsto_unconstrained_rto`: any cluster point `uStar`
  of an unconstrained noiseless MA-GP-TR run is a first-order stationary / KKT point of the
  unconstrained plant program `rtoNonlinearProgram G₀p isEmptyElim`.
- `Papers.arxiv_2009_08819.global_convergence_gp_unconstrained_rto`: specialization to GP-modified
  cost functions `fun k ↦ gpModifiedCost G₀ (μG₀ k)` and SE GP predictors.

## Source correspondence

- `CACE_revision1.tex` (`arXiv:2009.08819v2`), Appendix A (Assumptions A.1–A.2, lines 794–805;
  unnumbered global convergence statement citing Conn et al., 2009, Theorem 10.13, line 809).
-/

public section

namespace Papers.arxiv_2009_08819

open Filter Topology
open scoped BigOperators InnerProductSpace

/-! ### Global Convergence of Unconstrained Noiseless MA-GP-TR -/

private lemma radius_bounds {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hΔmax : Δ₀ ≤ Δmax) (hγr0 : 0 < γred) (hγr1 : γred < 1) (hγi1 : 1 < γinc)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde) :
    ∀ k : ℕ, 0 ≤ Δ k ∧ Δ k ≤ Δmax := by
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun
  rcases hrun with ⟨h0, hstep⟩
  intro k
  induction k with
  | zero =>
    rw [h0]
    exact ⟨hΔ₀.le, hΔmax⟩
  | succ k ih =>
    rcases hstep k with ⟨hΔt0, hΔtle, _, _, _, _, _, hupd⟩
    dsimp only at hupd
    split_ifs at hupd with h1 h2
    · rw [hupd.1]
      exact ⟨le_min (mul_nonneg (by linarith) hΔt0) (le_trans hΔ₀.le hΔmax), min_le_right _ _⟩
    · rw [hupd.1]
      exact ⟨mul_nonneg hγr0.le hΔt0, by nlinarith [ih.2]⟩
    · rw [hupd.1]
      exact ⟨hΔt0, le_trans hΔtle ih.2⟩

private lemma plant_antitone_step {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ}
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ < η₂)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde)
    (k : ℕ) :
    0 ≤ G₀p (u k) - G₀p (u (k + 1)) := by
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun
  rcases hrun with ⟨_, hstep⟩
  rcases hstep k with ⟨_, _, _, _, _, _, _, hupd⟩
  dsimp only at hupd
  set ρ := meritRatio G₀p (m k) (u k) (d k)
  split_ifs at hupd with h1 h2
  · rw [hupd.2]
    have hρpos : 0 < ρ := lt_trans (lt_trans hη₁ hη₁₂) h1.1
    have hpred : 0 < m k (u k) - m k (u k + d k) := by
      by_contra hnp
      have h0 : ρ = 0 := meritRatio_of_nonpos (not_lt.mp hnp)
      linarith
    have hρeq : ρ = (G₀p (u k) - G₀p (u k + d k)) / (m k (u k) - m k (u k + d k)) :=
      meritRatio_of_pos hpred
    have hmul : ρ * (m k (u k) - m k (u k + d k)) = G₀p (u k) - G₀p (u k + d k) := by
      rw [hρeq, div_mul_cancel₀ _ hpred.ne']
    nlinarith
  · rw [hupd.2, sub_self]
  · rw [hupd.2]
    have hρge : η₁ ≤ ρ := not_lt.mp h2
    have hρpos : 0 < ρ := lt_of_lt_of_le hη₁ hρge
    have hpred : 0 < m k (u k) - m k (u k + d k) := by
      by_contra hnp
      have h0 : ρ = 0 := meritRatio_of_nonpos (not_lt.mp hnp)
      linarith
    have hρeq : ρ = (G₀p (u k) - G₀p (u k + d k)) / (m k (u k) - m k (u k + d k)) :=
      meritRatio_of_pos hpred
    have hmul : ρ * (m k (u k) - m k (u k + d k)) = G₀p (u k) - G₀p (u k + d k) := by
      rw [hρeq, div_mul_cancel₀ _ hpred.ne']
    nlinarith

private lemma plant_step_decrease_of_accepted {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ} (hη₁ : 0 < η₁)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde)
    {k : ℕ} (hacc : η₁ ≤ meritRatio G₀p (m k) (u k) (d k)) :
    η₁ * (m k (u k) - m k (u k + d k)) ≤ G₀p (u k) - G₀p (u (k + 1)) := by
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun
  rcases hrun with ⟨_, hstep⟩
  rcases hstep k with ⟨_, _, _, _, _, _, _, hupd⟩
  dsimp only at hupd
  set ρ := meritRatio G₀p (m k) (u k) (d k)
  have hρpos : 0 < ρ := lt_of_lt_of_le hη₁ hacc
  have hpred : 0 < m k (u k) - m k (u k + d k) := by
    by_contra hnp
    have h0 : ρ = 0 := meritRatio_of_nonpos (not_lt.mp hnp)
    linarith
  have hρeq : ρ = (G₀p (u k) - G₀p (u k + d k)) / (m k (u k) - m k (u k + d k)) :=
    meritRatio_of_pos hpred
  have hmul : ρ * (m k (u k) - m k (u k + d k)) = G₀p (u k) - G₀p (u k + d k) := by
    rw [hρeq, div_mul_cancel₀ _ hpred.ne']
  split_ifs at hupd with h1 h2
  · rw [hupd.2]; nlinarith
  · exact absurd h2 (not_lt.mpr hacc)
  · rw [hupd.2]; nlinarith

private lemma meritRatio_ge_eta2_of_small_radius {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ} {Lm : NNReal} (hη₂1 : η₂ < 1) (hLm : 0 < Lm)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ} {κef : ℝ}
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde)
    (hm_smooth : ∀ k, ContDiff ℝ 1 (m k) ∧ LipschitzWith Lm (gradient (m k)))
    (hfun_err : ∀ k, ∀ δ : E, ‖δ‖ ≤ ΔTilde k →
      |G₀p (u k + δ) - m k (u k + δ)| ≤ κef * (ΔTilde k) ^ 2)
    {k : ℕ} (hΔt_pos : 0 < ΔTilde k)
    (hΔt_le_grad : ΔTilde k ≤ ‖gradient (m k) (u k)‖ / (Lm : ℝ))
    (hΔt_small : 4 * κef * (ΔTilde k) ^ 2 ≤
      (1 - η₂) * ‖gradient (m k) (u k)‖ * ΔTilde k) :
    η₂ ≤ meritRatio G₀p (m k) (u k) (d k) := by
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun
  rcases hrun with ⟨_, hstep⟩
  rcases hstep k with ⟨hΔt0, _, _, _, _, hd_mem, hmin, _⟩
  have hLm_pos : (0 : ℝ) < (Lm : ℝ) := by exact_mod_cast hLm
  have hmin_eq : min (ΔTilde k) (‖gradient (m k) (u k)‖ / (Lm : ℝ)) = ΔTilde k :=
    min_eq_left hΔt_le_grad
  have hcauchy : (1 / 2 : ℝ) * ‖gradient (m k) (u k)‖ * ΔTilde k ≤
      m k (u k) - m k (u k + d k) := by
    have hc := cauchy_decrease_of_isMinOn_closedBall hLm (hm_smooth k).1 (hm_smooth k).2
      hΔt0 hmin
    rwa [hmin_eq] at hc
  have hg_pos : 0 < ‖gradient (m k) (u k)‖ := by
    have : 0 < ‖gradient (m k) (u k)‖ / (Lm : ℝ) := lt_of_lt_of_le hΔt_pos hΔt_le_grad
    exact (div_pos_iff_of_pos_right hLm_pos).mp this
  have hpred_pos : 0 < m k (u k) - m k (u k + d k) := by
    have hpos : 0 < (1 / 2 : ℝ) * ‖gradient (m k) (u k)‖ * ΔTilde k := by positivity
    linarith
  have h0err : |G₀p (u k) - m k (u k)| ≤ κef * (ΔTilde k) ^ 2 := by
    have h0 : ‖(0 : E)‖ ≤ ΔTilde k := by rw [norm_zero]; exact hΔt0
    simpa using hfun_err k 0 h0
  have hd_norm : ‖d k‖ ≤ ΔTilde k := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hd_mem
  have hderr : |G₀p (u k + d k) - m k (u k + d k)| ≤ κef * (ΔTilde k) ^ 2 :=
    hfun_err k (d k) hd_norm
  have hdiff_err :
      |(G₀p (u k) - G₀p (u k + d k)) - (m k (u k) - m k (u k + d k))| ≤
        2 * κef * (ΔTilde k) ^ 2 := by
    have heq : (G₀p (u k) - G₀p (u k + d k)) - (m k (u k) - m k (u k + d k)) =
        (G₀p (u k) - m k (u k)) - (G₀p (u k + d k) - m k (u k + d k)) := by ring
    rw [heq]
    calc |(G₀p (u k) - m k (u k)) - (G₀p (u k + d k) - m k (u k + d k))|
        ≤ |G₀p (u k) - m k (u k)| + |G₀p (u k + d k) - m k (u k + d k)| := abs_sub _ _
      _ ≤ κef * (ΔTilde k) ^ 2 + κef * (ΔTilde k) ^ 2 := add_le_add h0err hderr
      _ = 2 * κef * (ΔTilde k) ^ 2 := by ring
  have hlow : (m k (u k) - m k (u k + d k)) - 2 * κef * (ΔTilde k) ^ 2 ≤
      G₀p (u k) - G₀p (u k + d k) := by
    linarith [(abs_le.mp hdiff_err).1]
  have hgap : (1 - η₂) * ((1 / 2 : ℝ) * ‖gradient (m k) (u k)‖ * ΔTilde k) ≤
      (1 - η₂) * (m k (u k) - m k (u k + d k)) :=
    mul_le_mul_of_nonneg_left hcauchy (sub_pos.mpr hη₂1).le
  have herr_le : 2 * κef * (ΔTilde k) ^ 2 ≤ (1 - η₂) * (m k (u k) - m k (u k + d k)) := by
    linarith
  rw [meritRatio_of_pos hpred_pos, le_div_iff₀ hpred_pos]
  linarith

private lemma summable_plant_decrease {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ < η₂)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hbdd : BddBelow (Set.range G₀p))
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde) :
    Summable (fun k : ℕ ↦ G₀p (u k) - G₀p (u (k + 1))) := by
  rcases hbdd with ⟨B, hB⟩
  apply summable_of_sum_le (fun k ↦ plant_antitone_step hη₁ hη₁₂ hrun k) (c := G₀p (u 0) - B)
  intro s
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ s, k < N := by
    by_cases hs : s.Nonempty
    · refine ⟨s.max' hs + 1, fun k hk ↦ Nat.lt_succ_of_le (s.le_max' k hk)⟩
    · exact ⟨0, fun k hk ↦ (hs ⟨k, hk⟩).elim⟩
  have hsub : s ⊆ Finset.range N := fun k hk ↦ Finset.mem_range.mpr (hN k hk)
  have hle1 : ∑ k ∈ s, (G₀p (u k) - G₀p (u (k + 1))) ≤
      ∑ k ∈ Finset.range N, (G₀p (u k) - G₀p (u (k + 1))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ plant_antitone_step hη₁ hη₁₂ hrun k
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, (G₀p (u k) - G₀p (u (k + 1))) =
      G₀p (u 0) - G₀p (u n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hBN : B ≤ G₀p (u N) := hB ⟨u N, rfl⟩
  linarith [htele N]

private lemma radius_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hΔmax : Δ₀ ≤ Δmax) (hη₁ : 0 < η₁) (hη₁₂ : η₁ < η₂)
    (hγr0 : 0 < γred) (hγr1 : γred < 1) (hγi1 : 1 < γinc) (hμ0 : 0 < μ)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ} {Lm : NNReal}
    (hbdd : BddBelow (Set.range G₀p))
    (hLm : 0 < Lm)
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde)
    (hm_smooth : ∀ k, ContDiff ℝ 1 (m k) ∧ LipschitzWith Lm (gradient (m k))) :
    Tendsto Δ atTop (𝓝 0) := by
  have hrun_open := hrun
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun_open
  have hLm_pos : (0 : ℝ) < (Lm : ℝ) := by exact_mod_cast hLm
  have hsum : Summable (fun k : ℕ ↦ G₀p (u k) - G₀p (u (k + 1))) :=
    summable_plant_decrease hη₁ hη₁₂ hbdd hrun
  set cdec : ℝ := (η₁ / 2) * (1 / μ) * min 1 (1 / (μ * (Lm : ℝ)))
  have hcdec_pos : 0 < cdec := by
    have h1 : 0 < min (1 : ℝ) (1 / (μ * (Lm : ℝ))) :=
      lt_min zero_lt_one (one_div_pos.mpr (mul_pos hμ0 hLm_pos))
    positivity
  have hacc_bound : ∀ k : ℕ, η₁ ≤ meritRatio G₀p (m k) (u k) (d k) →
      cdec * (ΔTilde k) ^ 2 ≤ G₀p (u k) - G₀p (u (k + 1)) := by
    intro k hacc
    rcases hrun_open.2 k with ⟨hΔt0, _, hΔtμ, _, _, _, hmin, _⟩
    have hcauchy := cauchy_decrease_of_isMinOn_closedBall hLm (hm_smooth k).1 (hm_smooth k).2
      hΔt0 hmin
    have hstep := plant_step_decrease_of_accepted hη₁ hrun hacc
    have hg_ge : ΔTilde k / μ ≤ ‖gradient (m k) (u k)‖ :=
      (div_le_iff₀' hμ0).mpr hΔtμ
    have hmin_ge : min 1 (1 / (μ * (Lm : ℝ))) * ΔTilde k ≤
        min (ΔTilde k) (‖gradient (m k) (u k)‖ / (Lm : ℝ)) := by
      refine le_min ?_ ?_
      · have : min (1 : ℝ) (1 / (μ * (Lm : ℝ))) ≤ 1 := min_le_left _ _
        nlinarith
      · have h1 : min (1 : ℝ) (1 / (μ * (Lm : ℝ))) ≤ 1 / (μ * (Lm : ℝ)) := min_le_right _ _
        have h2 : (1 / (μ * (Lm : ℝ))) * ΔTilde k = (ΔTilde k / μ) / (Lm : ℝ) := by
          field_simp [hμ0.ne', hLm_pos.ne']
        have h3 : (ΔTilde k / μ) / (Lm : ℝ) ≤ ‖gradient (m k) (u k)‖ / (Lm : ℝ) := by gcongr
        nlinarith
    have hc2 : (1 / 2 : ℝ) * (ΔTilde k / μ) *
        (min 1 (1 / (μ * (Lm : ℝ))) * ΔTilde k) ≤ m k (u k) - m k (u k + d k) := by
      have hnonneg : 0 ≤ min 1 (1 / (μ * (Lm : ℝ))) * ΔTilde k :=
        mul_nonneg (le_min zero_le_one (one_div_nonneg.mpr (mul_pos hμ0 hLm_pos).le)) hΔt0
      calc (1 / 2 : ℝ) * (ΔTilde k / μ) * (min 1 (1 / (μ * (Lm : ℝ))) * ΔTilde k)
          ≤ (1 / 2 : ℝ) * ‖gradient (m k) (u k)‖ *
              (min 1 (1 / (μ * (Lm : ℝ))) * ΔTilde k) := by gcongr
        _ ≤ (1 / 2 : ℝ) * ‖gradient (m k) (u k)‖ *
              min (ΔTilde k) (‖gradient (m k) (u k)‖ / (Lm : ℝ)) := by gcongr
        _ ≤ m k (u k) - m k (u k + d k) := hcauchy
    have hcalc : cdec * (ΔTilde k) ^ 2 =
        η₁ * ((1 / 2 : ℝ) * (ΔTilde k / μ) *
          (min 1 (1 / (μ * (Lm : ℝ))) * ΔTilde k)) := by
      simp only [cdec]
      ring
    rw [hcalc]
    exact le_trans (mul_le_mul_of_nonneg_left hc2 hη₁.le) hstep
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdec_tendsto : Tendsto (fun k ↦ G₀p (u k) - G₀p (u (k + 1))) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hdec_tendsto
  have hε' : 0 < ε / γinc := div_pos hε (by linarith)
  obtain ⟨N₁, hN₁⟩ := hdec_tendsto (cdec * (ε / γinc) ^ 2) (by positivity)
  have hacc_small : ∀ k ≥ N₁, η₁ ≤ meritRatio G₀p (m k) (u k) (d k) → Δ (k + 1) < ε := by
    intro k hk hacc
    have hbound := hacc_bound k hacc
    have hlt := hN₁ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (plant_antitone_step hη₁ hη₁₂ hrun k)] at hlt
    have hsq : (ΔTilde k) ^ 2 < (ε / γinc) ^ 2 := by nlinarith
    have hΔt0 : 0 ≤ ΔTilde k := (hrun_open.2 k).1
    have hΔt_lt : ΔTilde k < ε / γinc := by nlinarith
    rcases hrun_open.2 k with ⟨_, _, _, _, _, _, _, hupd⟩
    dsimp only at hupd
    split_ifs at hupd with h1 h2
    · rw [hupd.1]
      have hmul : γinc * ΔTilde k < ε := by
        have := mul_lt_mul_of_pos_left hΔt_lt (show 0 < γinc by linarith)
        rwa [mul_div_cancel₀ _ (show γinc ≠ 0 by linarith)] at this
      exact lt_of_le_of_lt (min_le_left _ _) hmul
    · exact absurd h2 (not_lt.mpr hacc)
    · rw [hupd.1]
      have : ε / γinc < ε := (div_lt_iff₀ (show 0 < γinc by linarith)).mpr (by nlinarith)
      linarith
  have hrej_shrink : ∀ k, meritRatio G₀p (m k) (u k) (d k) < η₁ → Δ (k + 1) ≤ γred * Δ k := by
    intro k hrej
    rcases hrun_open.2 k with ⟨_, hΔtle, _, _, _, _, _, hupd⟩
    dsimp only at hupd
    split_ifs at hupd with h1
    · linarith
    · rw [hupd.1]
      exact mul_le_mul_of_nonneg_left hΔtle hγr0.le
  have hpow : Tendsto (fun n : ℕ ↦ γred ^ n * Δmax) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγr0.le hγr1).mul_const Δmax
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨M, hM⟩ := hpow ε hε
  have hMlt : γred ^ M * Δmax < ε := by
    have h := hM M le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg hγr0.le M) (le_trans hΔ₀.le hΔmax))] at h
    exact h
  have hstay : ∀ k ≥ N₁, Δ k < ε → Δ (k + 1) < ε := by
    intro k hk hlt
    by_cases hacc : η₁ ≤ meritRatio G₀p (m k) (u k) (d k)
    · exact hacc_small k hk hacc
    · have hrej : meritRatio G₀p (m k) (u k) (d k) < η₁ := not_le.mp hacc
      have hsh := hrej_shrink k hrej
      have hΔ0 := (radius_bounds hΔ₀ hΔmax hγr0 hγr1 hγi1 hrun k).1
      nlinarith
  have hstay_all : ∀ k ≥ N₁, Δ k < ε → ∀ j ≥ k, Δ j < ε := by
    intro k hk hlt j hj
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction t with
    | zero => simpa using hlt
    | succ t ih =>
      rw [← Nat.add_assoc]
      exact hstay (k + t) (by omega) (ih (by omega))
  have hreach : Δ (N₁ + M) < ε := by
    by_cases hex : ∃ j < M, η₁ ≤ meritRatio G₀p (m (N₁ + j)) (u (N₁ + j)) (d (N₁ + j))
    · rcases hex with ⟨j, hj, hacc⟩
      have hlt1 : Δ (N₁ + j + 1) < ε := hacc_small (N₁ + j) (by omega) hacc
      exact hstay_all (N₁ + j + 1) (by omega) hlt1 (N₁ + M) (by omega)
    · push Not at hex
      have hle : ∀ t ≤ M, Δ (N₁ + t) ≤ γred ^ t * Δ N₁ := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          have hrej : meritRatio G₀p (m (N₁ + t)) (u (N₁ + t)) (d (N₁ + t)) < η₁ :=
            hex t (by omega)
          have hsh := hrej_shrink (N₁ + t) hrej
          have hprev := ih (by omega)
          calc Δ (N₁ + (t + 1)) = Δ (N₁ + t + 1) := by ring_nf
            _ ≤ γred * Δ (N₁ + t) := hsh
            _ ≤ γred * (γred ^ t * Δ N₁) := mul_le_mul_of_nonneg_left hprev hγr0.le
            _ = γred ^ (t + 1) * Δ N₁ := by ring
      have hΔN₁_le : Δ N₁ ≤ Δmax := (radius_bounds hΔ₀ hΔmax hγr0 hγr1 hγi1 hrun N₁).2
      calc Δ (N₁ + M) ≤ γred ^ M * Δ N₁ := hle M le_rfl
        _ ≤ γred ^ M * Δmax := mul_le_mul_of_nonneg_left hΔN₁_le (pow_nonneg hγr0.le M)
        _ < ε := hMlt
  refine ⟨N₁ + M, fun k hk ↦ ?_⟩
  have hlt := hstay_all (N₁ + M) (by omega) hreach k hk
  have h0 := (radius_bounds hΔ₀ hΔmax hγr0 hγr1 hγi1 hrun k).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact hlt

private lemma radius_pos_of_grad_pos_before {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hΔmax : Δ₀ ≤ Δmax) (hγr0 : 0 < γred) (hγi1 : 1 < γinc) (hμ0 : 0 < μ)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde)
    {k : ℕ} (hpos : ∀ j < k, 0 < ‖gradient (m j) (u j)‖) :
    0 < Δ k := by
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun
  induction k with
  | zero =>
    rw [hrun.1]
    exact hΔ₀
  | succ k ih =>
    have hΔk : 0 < Δ k := ih (fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj))
    have hgk : 0 < ‖gradient (m k) (u k)‖ := hpos k (Nat.lt_succ_self k)
    rcases hrun.2 k with ⟨_, _, _, hcrit_eq, hcrit_ge, _, _, hupd⟩
    dsimp only at hupd
    have hΔtk : 0 < ΔTilde k := by
      by_cases hle : Δ k ≤ μ * ‖gradient (m k) (u k)‖
      · rw [hcrit_eq hle]; exact hΔk
      · push Not at hle
        exact lt_of_lt_of_le (by positivity) (hcrit_ge hle)
    split_ifs at hupd with h1 h2
    · rw [hupd.1]
      exact lt_min (mul_pos (by linarith) hΔtk) (lt_of_lt_of_le hΔ₀ hΔmax)
    · rw [hupd.1]
      exact mul_pos hγr0 hΔtk
    · rw [hupd.1]
      exact hΔtk

private lemma radius_zero_of_zero_step {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔmax : Δ₀ ≤ Δmax)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde)
    {k : ℕ} (h0 : ΔTilde k = 0) :
    ∀ j ≥ k + 1, Δ j = 0 ∧ u j = u k := by
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun
  have hΔmax0 : 0 ≤ Δmax := le_trans hΔ₀.le hΔmax
  have hstep0 : ∀ t, ΔTilde t = 0 → Δ (t + 1) = 0 ∧ u (t + 1) = u t := by
    intro t ht
    rcases hrun.2 t with ⟨_, _, _, _, _, hd_mem, _, hupd⟩
    dsimp only at hupd
    have hdt : d t = 0 := by
      have : ‖d t‖ ≤ 0 := by simpa [Metric.mem_closedBall, dist_zero_right, ht] using hd_mem
      exact norm_le_zero_iff.mp this
    have hρ0 : meritRatio G₀p (m t) (u t) (d t) = 0 := by
      apply meritRatio_of_nonpos
      simp [hdt]
    rw [hρ0] at hupd
    rw [ht, hdt, add_zero] at hupd
    split_ifs at hupd with h1 h2
    · exact ⟨by simpa [min_eq_left hΔmax0] using hupd.1, hupd.2⟩
    · exact ⟨by simpa using hupd.1, hupd.2⟩
    · exact ⟨hupd.1, hupd.2⟩
  intro j hj
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction r with
  | zero =>
    simpa using hstep0 k h0
  | succ r ih =>
    have hprev := ih (by omega)
    have hΔt : ΔTilde (k + 1 + r) = 0 := by
      rcases hrun.2 (k + 1 + r) with ⟨h0', hle', _⟩
      linarith [hprev.1]
    have hnext := hstep0 (k + 1 + r) hΔt
    have hidx : k + 1 + (r + 1) = k + 1 + r + 1 := by omega
    rw [hidx]
    exact ⟨hnext.1, hnext.2.trans hprev.2⟩

private lemma step_norm_bound_of_grad_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ} {Lm : NNReal}
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ < η₂) (hLm : 0 < Lm)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde)
    (hm_smooth : ∀ k, ContDiff ℝ 1 (m k) ∧ LipschitzWith Lm (gradient (m k)))
    {k : ℕ} {ε : ℝ} (hgrad : ε ≤ ‖gradient (m k) (u k)‖)
    (hΔ_le : Δ k ≤ ε / (Lm : ℝ)) :
    (η₁ * ε / 2) * ‖u (k + 1) - u k‖ ≤ G₀p (u k) - G₀p (u (k + 1)) := by
  have hrun_open := hrun
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun_open
  rcases hrun_open.2 k with ⟨hΔt0, hΔtle, _, _, _, hd_mem, hmin, hupd⟩
  dsimp only at hupd
  have hLm_pos : (0 : ℝ) < (Lm : ℝ) := by exact_mod_cast hLm
  have hd_le_Δt : ‖d k‖ ≤ ΔTilde k := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hd_mem
  have hΔt_le_ratio : ΔTilde k ≤ ‖gradient (m k) (u k)‖ / (Lm : ℝ) :=
    le_trans hΔtle (le_trans hΔ_le (div_le_div_of_nonneg_right hgrad hLm_pos.le))
  have hcauchy : (1 / 2 : ℝ) * ‖gradient (m k) (u k)‖ * ΔTilde k ≤
      m k (u k) - m k (u k + d k) := by
    have hc := cauchy_decrease_of_isMinOn_closedBall hLm (hm_smooth k).1 (hm_smooth k).2
      hΔt0 hmin
    rwa [min_eq_left hΔt_le_ratio] at hc
  by_cases hacc : η₁ ≤ meritRatio G₀p (m k) (u k) (d k)
  · have hstep := plant_step_decrease_of_accepted hη₁ hrun hacc
    have hu_eq : u (k + 1) = u k + d k := by
      split_ifs at hupd with h1 h2
      · exact hupd.2
      · exact absurd h2 (not_lt.mpr hacc)
      · exact hupd.2
    have hnorm_eq : ‖u (k + 1) - u k‖ = ‖d k‖ := by rw [hu_eq, add_sub_cancel_left]
    rw [hnorm_eq]
    have h1 : (1 / 2 : ℝ) * ε * ‖d k‖ ≤ (1 / 2 : ℝ) * ‖gradient (m k) (u k)‖ * ΔTilde k := by
      calc (1 / 2 : ℝ) * ε * ‖d k‖
          ≤ (1 / 2 : ℝ) * ‖gradient (m k) (u k)‖ * ‖d k‖ := by gcongr
        _ ≤ (1 / 2 : ℝ) * ‖gradient (m k) (u k)‖ * ΔTilde k := by gcongr
    have h2 : (η₁ * ε / 2) * ‖d k‖ = η₁ * ((1 / 2 : ℝ) * ε * ‖d k‖) := by ring
    rw [h2]
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans h1 hcauchy) hη₁.le) hstep
  · have hrej : meritRatio G₀p (m k) (u k) (d k) < η₁ := not_le.mp hacc
    have hu_eq : u (k + 1) = u k := by
      split_ifs at hupd with h1
      · linarith
      · exact hupd.2
    rw [hu_eq, sub_self, norm_zero, mul_zero, sub_self]

/-- **Global Convergence in Unconstrained RTO (Appendix A, line 809)**: Under plant regularity
(Assumption A.1) and uniform full linearity of the modified cost models on the post-criticality
trust-region balls `B(u k; ΔTilde k)` (Assumption A.2), every unconstrained noiseless MA-GP-TR
run satisfies `‖∇ G₀p(u^k)‖ → 0` as `k → ∞`. -/
theorem global_convergence_unconstrained_rto {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hΔmax : Δ₀ ≤ Δmax) (hη₁ : 0 < η₁) (hη₁₂ : η₁ < η₂) (hη₂1 : η₂ < 1)
    (hγr0 : 0 < γred) (hγr1 : γred < 1) (hγi1 : 1 < γinc) (hμ0 : 0 < μ)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hplant : PlantRegularity G₀p)
    (hmodel : IsUniformlyFullyLinear G₀p m u ΔTilde)
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde) :
    Tendsto (fun k ↦ ‖gradient G₀p (u k)‖) atTop (𝓝 0) := by
  have hrun_open := hrun
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun_open
  rw [plantRegularity_iff] at hplant
  rw [isUniformlyFullyLinear_iff] at hmodel
  rcases hplant with ⟨Lp, hLp_pos, _, hLp_lip, hbdd⟩
  rcases hmodel with ⟨Lm, κef, κeg, hLm_pos, hκef, hκeg, hm_all⟩
  have hLm_rpos : (0 : ℝ) < (Lm : ℝ) := by exact_mod_cast hLm_pos
  have hLp_rpos : (0 : ℝ) < (Lp : ℝ) := by exact_mod_cast hLp_pos
  have hm_smooth : ∀ k, ContDiff ℝ 1 (m k) ∧ LipschitzWith Lm (gradient (m k)) :=
    fun k ↦ ⟨(hm_all k).1, (hm_all k).2.1⟩
  have hfun_err : ∀ k, ∀ δ : E, ‖δ‖ ≤ ΔTilde k →
      |G₀p (u k + δ) - m k (u k + δ)| ≤ κef * (ΔTilde k) ^ 2 :=
    fun k δ hδ ↦ ((hm_all k).2.2 δ hδ).2
  have hgrad_err : ∀ k, ‖gradient G₀p (u k) - gradient (m k) (u k)‖ ≤ κeg * ΔTilde k := by
    intro k
    have h0 : ‖(0 : E)‖ ≤ ΔTilde k := by rw [norm_zero]; exact (hrun_open.2 k).1
    simpa using ((hm_all k).2.2 0 h0).1
  by_cases hzero : ∃ k₀ : ℕ, gradient (m k₀) (u k₀) = 0
  · rcases hzero with ⟨k₀, hk₀⟩
    have hΔtk₀ : ΔTilde k₀ = 0 := by
      rcases hrun_open.2 k₀ with ⟨h0, _, hμ, _⟩
      rw [hk₀, norm_zero, mul_zero] at hμ
      linarith
    have hgk₀_plant : gradient G₀p (u k₀) = 0 := by
      have herr := hgrad_err k₀
      rw [hk₀, sub_zero, hΔtk₀, mul_zero] at herr
      exact norm_le_zero_iff.mp herr
    have hconst := radius_zero_of_zero_step hΔ₀ hΔmax hrun hΔtk₀
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨k₀ + 1, fun k hk ↦ ?_⟩
    rw [(hconst k hk).2, hgk₀_plant, norm_zero, dist_self]
    exact hε
  · push Not at hzero
    have hgrad_pos : ∀ k : ℕ, 0 < ‖gradient (m k) (u k)‖ :=
      fun k ↦ norm_pos_iff.mpr (hzero k)
    have hΔ_pos : ∀ k : ℕ, 0 < Δ k :=
      fun k ↦ radius_pos_of_grad_pos_before hΔ₀ hΔmax hγr0 hγi1 hμ0 hrun (fun j _ ↦ hgrad_pos j)
    have hΔ_zero : Tendsto Δ atTop (𝓝 0) :=
      radius_tendsto_zero hΔ₀ hΔmax hη₁ hη₁₂ hγr0 hγr1 hγi1 hμ0 hbdd hLm_pos hrun hm_smooth
    have hΔt_zero : Tendsto ΔTilde atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hrun_open.2 k).1) (fun k ↦ (hrun_open.2 k).2.1) hΔ_zero
    have hfreq_m : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, ‖gradient (m k) (u k)‖ < ε := by
      intro ε hε N
      by_contra hall
      push Not at hall
      set c₁ : ℝ := min (μ * ε) (ε / (Lm : ℝ))
      set c₂ : ℝ := ((1 - η₂) * ε) / (4 * κef + 1)
      set c : ℝ := min c₁ c₂
      have hc₁ : 0 < c₁ := lt_min (mul_pos hμ0 hε) (div_pos hε hLm_rpos)
      have hc₂ : 0 < c₂ := div_pos (mul_pos (sub_pos.mpr hη₂1) hε) (by linarith)
      have hc : 0 < c := lt_min hc₁ hc₂
      set δ : ℝ := min (Δ N) (γred ^ 2 * c)
      have hδ_pos : 0 < δ := lt_min (hΔ_pos N) (mul_pos (sq_pos_of_pos hγr0) hc)
      have hδ_le_Δmax : δ ≤ Δmax :=
        le_trans (min_le_left _ _) (radius_bounds hΔ₀ hΔmax hγr0 hγr1 hγi1 hrun N).2
      have hlower : ∀ t : ℕ, δ ≤ Δ (N + t) := by
        intro t
        induction t with
        | zero =>
          rw [Nat.add_zero]
          exact min_le_left (Δ N) (γred ^ 2 * c)
        | succ t ih =>
          have hk : N + t ≥ N := Nat.le_add_right N t
          have hgk : ε ≤ ‖gradient (m (N + t)) (u (N + t))‖ := hall (N + t) hk
          rcases hrun_open.2 (N + t) with ⟨hΔt0, hΔtle, _, hcrit_eq, hcrit_ge, _, _, hupd⟩
          dsimp only at hupd
          have hidx : N + (t + 1) = N + t + 1 := by omega
          rw [hidx]
          by_cases hsmall : Δ (N + t) ≤ c
          · have hΔ_le_μg : Δ (N + t) ≤ μ * ‖gradient (m (N + t)) (u (N + t))‖ := by
              calc Δ (N + t) ≤ c := hsmall
                _ ≤ c₁ := min_le_left _ _
                _ ≤ μ * ε := min_le_left _ _
                _ ≤ μ * ‖gradient (m (N + t)) (u (N + t))‖ := by gcongr
            have hΔt_eq : ΔTilde (N + t) = Δ (N + t) := hcrit_eq hΔ_le_μg
            have hΔt_pos : 0 < ΔTilde (N + t) := by rw [hΔt_eq]; exact hΔ_pos (N + t)
            have hΔt_le_grad : ΔTilde (N + t) ≤ ‖gradient (m (N + t)) (u (N + t))‖ / (Lm : ℝ) := by
              rw [hΔt_eq]
              calc Δ (N + t) ≤ c := hsmall
                _ ≤ c₁ := min_le_left _ _
                _ ≤ ε / (Lm : ℝ) := min_le_right _ _
                _ ≤ ‖gradient (m (N + t)) (u (N + t))‖ / (Lm : ℝ) := by gcongr
            have hΔt_le_c₂ : ΔTilde (N + t) ≤ c₂ := by
              rw [hΔt_eq]; exact le_trans hsmall (min_le_right _ _)
            have hΔt_small : 4 * κef * (ΔTilde (N + t)) ^ 2 ≤
                (1 - η₂) * ‖gradient (m (N + t)) (u (N + t))‖ * ΔTilde (N + t) := by
              have h1 : (4 * κef + 1) * ΔTilde (N + t) ≤ (1 - η₂) * ε := by
                have := (le_div_iff₀ (show (0 : ℝ) < 4 * κef + 1 by linarith)).mp hΔt_le_c₂
                linarith
              have h2 : 4 * κef * ΔTilde (N + t) ≤
                  (1 - η₂) * ‖gradient (m (N + t)) (u (N + t))‖ := by
                have h3 : (1 - η₂) * ε ≤
                    (1 - η₂) * ‖gradient (m (N + t)) (u (N + t))‖ := by
                  have : 0 < 1 - η₂ := sub_pos.mpr hη₂1
                  gcongr
                nlinarith
              nlinarith [sq (ΔTilde (N + t))]
            have hρ_ge : η₂ ≤ meritRatio G₀p (m (N + t)) (u (N + t)) (d (N + t)) :=
              meritRatio_ge_eta2_of_small_radius hη₂1 hLm_pos hrun hm_smooth hfun_err
                hΔt_pos hΔt_le_grad hΔt_small
            split_ifs at hupd with h1 h2
            · rw [hupd.1, hΔt_eq]
              exact le_min (by nlinarith) hδ_le_Δmax
            · linarith
            · rw [hupd.1, hΔt_eq]
              exact ih
          · push Not at hsmall
            have hΔt_ge : γred * c ≤ ΔTilde (N + t) := by
              by_cases hle : Δ (N + t) ≤ μ * ‖gradient (m (N + t)) (u (N + t))‖
              · rw [hcrit_eq hle]
                have : γred * c ≤ c := by nlinarith
                exact le_trans this hsmall.le
              · push Not at hle
                have h1 := hcrit_ge hle
                have hc_le_με : c ≤ μ * ε :=
                  le_trans (min_le_left _ _) (min_le_left _ _)
                calc γred * c
                    ≤ γred * (μ * ε) := by gcongr
                  _ ≤ γred * (μ * ‖gradient (m (N + t)) (u (N + t))‖) := by gcongr
                  _ = γred * μ * ‖gradient (m (N + t)) (u (N + t))‖ := by ring
                  _ ≤ ΔTilde (N + t) := h1
            have hδ_le_γ2c : δ ≤ γred ^ 2 * c := min_le_right _ _
            split_ifs at hupd with h1 h2
            · rw [hupd.1]
              have hle1 : δ ≤ γinc * ΔTilde (N + t) := by nlinarith [sq γred]
              exact le_min hle1 hδ_le_Δmax
            · rw [hupd.1]
              have : γred ^ 2 * c ≤ γred * ΔTilde (N + t) := by nlinarith [sq γred]
              exact le_trans hδ_le_γ2c this
            · rw [hupd.1]
              have : γred ^ 2 * c ≤ γred * c := by nlinarith [sq γred]
              exact le_trans hδ_le_γ2c (le_trans this hΔt_ge)
      rw [Metric.tendsto_atTop] at hΔ_zero
      obtain ⟨M, hM⟩ := hΔ_zero δ hδ_pos
      have hlt := hM (N + M) (Nat.le_add_left M N)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ_pos (N + M)).le] at hlt
      linarith [hlower M]
    have hsum : Summable (fun k : ℕ ↦ G₀p (u k) - G₀p (u (k + 1))) :=
      summable_plant_decrease hη₁ hη₁₂ hbdd hrun
    have hG_antitone : ∀ i j, i ≤ j → G₀p (u j) ≤ G₀p (u i) := by
      intro i j hij
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep := plant_antitone_step hη₁ hη₁₂ hrun (i + r)
        have hprev := ih (by omega)
        have : i + (r + 1) = i + r + 1 := by omega
        rw [this]
        linarith
    have hG_tendsto_inf : ∃ L : ℝ, Tendsto (fun k ↦ G₀p (u k)) atTop (𝓝 L) := by
      have hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (G₀p (u k) - G₀p (u (k + 1))))
          atTop (𝓝 (∑' k, (G₀p (u k) - G₀p (u (k + 1))))) :=
        hsum.hasSum.tendsto_sum_nat
      have htele : ∀ n, ∑ k ∈ Finset.range n, (G₀p (u k) - G₀p (u (k + 1))) =
          G₀p (u 0) - G₀p (u n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      refine ⟨G₀p (u 0) - ∑' k, (G₀p (u k) - G₀p (u (k + 1))), ?_⟩
      have h1 : Tendsto (fun n ↦ G₀p (u 0) - (G₀p (u 0) - G₀p (u n))) atTop
          (𝓝 (G₀p (u 0) - ∑' k, (G₀p (u k) - G₀p (u (k + 1))))) := by
        refine tendsto_const_nhds.sub ?_
        simpa only [htele] using hlim
      simpa using h1
    rcases hG_tendsto_inf with ⟨L, hGL⟩
    have hGL_le : ∀ k, L ≤ G₀p (u k) := fun k ↦
      le_of_tendsto hGL (eventually_atTop.mpr ⟨k, fun j hj ↦ hG_antitone k j hj⟩)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hΔ_ev : ∀ᶠ k in atTop, Δ k ≤ (ε / 4) / (Lm : ℝ) := by
      have h1 := (Metric.tendsto_atTop.mp hΔ_zero) ((ε / 4) / (Lm : ℝ)) (by positivity)
      obtain ⟨N, hN⟩ := h1
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ_pos k).le] at this
      exact this.le
    have herr_ev : ∀ᶠ k in atTop, κeg * ΔTilde k < ε / 4 := by
      have h1 : Tendsto (fun k ↦ κeg * ΔTilde k) atTop (𝓝 0) := by
        simpa using hΔt_zero.const_mul κeg
      have h2 := (Metric.tendsto_atTop.mp h1) (ε / 4) (by positivity)
      obtain ⟨N, hN⟩ := h2
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hκeg (hrun_open.2 k).1)] at this
      exact this
    set ηstep : ℝ := (η₁ * (ε / 4) / 2) * ((ε / 2) / (Lp : ℝ))
    have hηstep_pos : 0 < ηstep := by positivity
    have hG_ev : ∀ᶠ k in atTop, G₀p (u k) - L < ηstep := by
      have h1 := (Metric.tendsto_atTop.mp hGL) ηstep hηstep_pos
      obtain ⟨N, hN⟩ := h1
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have := hN k hk
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hGL_le k))] at this
      exact this
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hΔ_ev.and (herr_ev.and hG_ev))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_contra hge
    push Not at hge
    obtain ⟨r, hr_ge, hr_small⟩ := hfreq_m (ε / 4) (by positivity) k
    have hex : ∃ n : ℕ, k ≤ n ∧ ‖gradient (m n) (u n)‖ < ε / 4 := ⟨r, hr_ge, hr_small⟩
    classical
    let l := Nat.find hex
    have hl_spec : k ≤ l ∧ ‖gradient (m l) (u l)‖ < ε / 4 := Nat.find_spec hex
    have hl_min : ∀ j, k ≤ j → j < l → ε / 4 ≤ ‖gradient (m j) (u j)‖ := by
      intro j hkj hjl
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hex hjl ⟨hkj, hlt⟩
    have hl_plant : ‖gradient G₀p (u l)‖ < ε / 2 := by
      have herr_l : ‖gradient G₀p (u l) - gradient (m l) (u l)‖ ≤ κeg * ΔTilde l := hgrad_err l
      have hκl : κeg * ΔTilde l < ε / 4 := (hN l (le_trans hk hl_spec.1)).2.1
      have htri : ‖gradient G₀p (u l)‖ ≤
          ‖gradient G₀p (u l) - gradient (m l) (u l)‖ + ‖gradient (m l) (u l)‖ := by
        simpa using norm_add_le (gradient G₀p (u l) - gradient (m l) (u l)) (gradient (m l) (u l))
      linarith
    have hdiff_grad : ε / 2 < (Lp : ℝ) * ‖u l - u k‖ := by
      have htri : ‖gradient G₀p (u k)‖ - ‖gradient G₀p (u l)‖ ≤
          ‖gradient G₀p (u l) - gradient G₀p (u k)‖ := by
        have := norm_sub_norm_le (gradient G₀p (u k)) (gradient G₀p (u l))
        rwa [norm_sub_rev] at this
      have hlip : ‖gradient G₀p (u l) - gradient G₀p (u k)‖ ≤ (Lp : ℝ) * ‖u l - u k‖ := by
        simpa [dist_eq_norm] using hLp_lip.dist_le_mul (u l) (u k)
      linarith
    have hsum_norm : ∀ s : ℕ, k + s ≤ l →
        (η₁ * (ε / 4) / 2) * ‖u (k + s) - u k‖ ≤ G₀p (u k) - G₀p (u (k + s)) := by
      intro s hs
      induction s with
      | zero => simp
      | succ s ih =>
        have hprev := ih (by omega)
        have hkj : k ≤ k + s := Nat.le_add_right k s
        have hjl : k + s < l := by omega
        have hgrad_j : ε / 4 ≤ ‖gradient (m (k + s)) (u (k + s))‖ := hl_min (k + s) hkj hjl
        have hΔ_j : Δ (k + s) ≤ (ε / 4) / (Lm : ℝ) := (hN (k + s) (le_trans hk hkj)).1
        have hstep_j := step_norm_bound_of_grad_ge hη₁ hη₁₂ hLm_pos hrun hm_smooth hgrad_j hΔ_j
        have hidx : k + (s + 1) = k + s + 1 := by omega
        rw [hidx]
        have htri : ‖u (k + s + 1) - u k‖ ≤ ‖u (k + s + 1) - u (k + s)‖ + ‖u (k + s) - u k‖ := by
          have : u (k + s + 1) - u k = (u (k + s + 1) - u (k + s)) + (u (k + s) - u k) := by abel
          rw [this]
          exact norm_add_le _ _
        have hcoef : 0 ≤ η₁ * (ε / 4) / 2 := by positivity
        calc (η₁ * (ε / 4) / 2) * ‖u (k + s + 1) - u k‖
            ≤ (η₁ * (ε / 4) / 2) *
                (‖u (k + s + 1) - u (k + s)‖ + ‖u (k + s) - u k‖) :=
              mul_le_mul_of_nonneg_left htri hcoef
          _ = (η₁ * (ε / 4) / 2) * ‖u (k + s + 1) - u (k + s)‖ +
              (η₁ * (ε / 4) / 2) * ‖u (k + s) - u k‖ := by ring
          _ ≤ (G₀p (u (k + s)) - G₀p (u (k + s + 1))) + (G₀p (u k) - G₀p (u (k + s))) :=
              add_le_add hstep_j hprev
          _ = G₀p (u k) - G₀p (u (k + s + 1)) := by ring
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hl_spec.1
    have hbound_l : (η₁ * (ε / 4) / 2) * ‖u l - u k‖ ≤ G₀p (u k) - G₀p (u l) := by
      simpa [hs] using hsum_norm s (by omega)
    have hG_small : G₀p (u k) - G₀p (u l) < ηstep := by
      have h1 : G₀p (u k) - L < ηstep := (hN k hk).2.2
      have h2 : L ≤ G₀p (u l) := hGL_le l
      linarith
    have hnorm_gt : (ε / 2) / (Lp : ℝ) < ‖u l - u k‖ := (div_lt_iff₀' hLp_rpos).mpr hdiff_grad
    have hη_lt : ηstep < (η₁ * (ε / 4) / 2) * ‖u l - u k‖ :=
      mul_lt_mul_of_pos_left hnorm_gt (by positivity)
    linarith

/-- Any cluster point (limit of a subsequence `u ∘ φ`) of an unconstrained noiseless MA-GP-TR run
under `PlantRegularity` and `IsUniformlyFullyLinear` is a first-order stationary point of `G₀p`
and a KKT point of the unconstrained plant program `rtoNonlinearProgram G₀p isEmptyElim`. -/
theorem isKKTPoint_of_tendsto_unconstrained_rto {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hΔmax : Δ₀ ≤ Δmax) (hη₁ : 0 < η₁) (hη₁₂ : η₁ < η₂) (hη₂1 : η₂ < 1)
    (hγr0 : 0 < γred) (hγr1 : γred < 1) (hγi1 : 1 < γinc) (hμ0 : 0 < μ)
    {G₀p : E → ℝ} {m : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hplant : PlantRegularity G₀p)
    (hmodel : IsUniformlyFullyLinear G₀p m u ΔTilde)
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {uStar : E}
    (huStar : Tendsto (u ∘ φ) atTop (𝓝 uStar)) :
    gradient G₀p uStar = 0 ∧
      (rtoNonlinearProgram G₀p (isEmptyElim : Empty → E → ℝ)).IsKKTPoint uStar isEmptyElim
        isEmptyElim := by
  have hconv := global_convergence_unconstrained_rto hΔ₀ hΔmax hη₁ hη₁₂ hη₂1 hγr0 hγr1 hγi1 hμ0
    hplant hmodel hrun
  rw [plantRegularity_iff] at hplant
  rcases hplant with ⟨Lp, _, hG₀p_diff, hLp_lip, _⟩
  have hgrad_lim : Tendsto (fun j ↦ ‖gradient G₀p (u (φ j))‖) atTop (𝓝 0) :=
    hconv.comp hφ
  have hgrad_cont : Tendsto (fun j ↦ ‖gradient G₀p (u (φ j))‖) atTop
      (𝓝 ‖gradient G₀p uStar‖) :=
    (hLp_lip.continuous.norm.tendsto uStar).comp huStar
  have hnorm0 : ‖gradient G₀p uStar‖ = 0 := tendsto_nhds_unique hgrad_cont hgrad_lim
  have hgrad0 : gradient G₀p uStar = 0 := norm_eq_zero.mp hnorm0
  refine ⟨hgrad0, ?_⟩
  rw [Optimization.NonlinearProgram.isKKTPoint_iff]
  refine ⟨⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, isEmptyElim, ?_⟩
  simp only [rtoNonlinearProgram_obj, Fintype.sum_empty, sub_zero]
  rw [← toDual_gradient, hgrad0, map_zero]

/-- Specialization of Appendix A global convergence (`global_convergence_unconstrained_rto`) to
GP-modified cost models `fun k u ↦ gpModifiedCost G₀ (μG₀ k) u` (`[G₀ + μ_{δG₀}^k]`). -/
theorem global_convergence_gp_unconstrained_rto {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hΔmax : Δ₀ ≤ Δmax) (hη₁ : 0 < η₁) (hη₁₂ : η₁ < η₂) (hη₂1 : η₂ < 1)
    (hγr0 : 0 < γred) (hγr1 : γred < 1) (hγi1 : 1 < γinc) (hμ0 : 0 < μ)
    {G₀p G₀ : E → ℝ} {μG₀ : ℕ → E → ℝ} {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hplant : PlantRegularity G₀p)
    (hmodel : IsUniformlyFullyLinear G₀p (fun k ↦ gpModifiedCost G₀ (μG₀ k)) u ΔTilde)
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p
      (fun k ↦ gpModifiedCost G₀ (μG₀ k)) u d Δ ΔTilde) :
    Tendsto (fun k ↦ ‖gradient G₀p (u k)‖) atTop (𝓝 0) :=
  global_convergence_unconstrained_rto hΔ₀ hΔmax hη₁ hη₁₂ hη₂1 hγr0 hγr1 hγi1 hμ0 hplant hmodel
    hrun

/-- Any GP-modified cost `gpModifiedCost G₀ (gpPosteriorMeanCentered σnSq σνSq c lam U y)` on
`EuclideanSpace ℝ ι` is `ContDiff ℝ 1` whenever the nominal mechanistic model `G₀` is
`ContDiff ℝ 1`. -/
theorem contDiff_gpModifiedCost_se {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {G₀ : EuclideanSpace ℝ ι → ℝ} (hG₀ : ContDiff ℝ 1 G₀)
    (σnSq σνSq c : ℝ) (lam : ι → ℝ) (U : n → (ι → ℝ)) (y : n → ℝ) :
    ContDiff ℝ 1 (gpModifiedCost G₀ fun x : EuclideanSpace ℝ ι ↦
      gpPosteriorMeanCentered σnSq σνSq c lam U y x) := by
  rw [gpModifiedCost_def]
  exact hG₀.add (contDiff_gpPosteriorMeanCentered_euclidean σnSq σνSq c lam U y)

end Papers.arxiv_2009_08819
