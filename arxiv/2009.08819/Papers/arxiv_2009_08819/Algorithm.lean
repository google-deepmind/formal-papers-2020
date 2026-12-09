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

public import Papers.arxiv_2009_08819.GaussianProcessAcquisition
public import Papers.arxiv_2009_08819.ModifierAdaptation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# MA-GP-TR Trust-Region Algorithm, Regularity Assumptions, and Cauchy Decrease

This module formalizes the trust-region modifier-adaptation algorithm with Gaussian process
modifiers and acquisition functions (Section 3.1, Algorithm 1), the modified trust-region
optimization subproblem (Eq. (8)), the merit ratio (Eq. (9)), the nullspace reduced gradient
(Eq. (10)), the regularity and uniform full-linearity assumptions (Appendix A, Assumptions A.1
and A.2), and the Hilbert-space descent and Cauchy-decrease lemmas used in the global convergence
analysis (`arXiv:2009.08819v2`).

## Main declarations

- `Papers.arxiv_2009_08819.meritRatio` and `Papers.arxiv_2009_08819.reducedGradient`:
  trust-region accuracy ratio $\rho^{k+1}$ and nullspace reduced gradient $\nabla_{\mathrm{red}} f$,
  with directional-derivative identity `reducedGradient_eq_fderiv_col`.
- `Papers.arxiv_2009_08819.magptrFeasibleSet` and
  `Papers.arxiv_2009_08819.magptrSubproblem`: feasible trust-region step set and canonical
  `Optimization.NonlinearProgram` encoding of the GP-modified trust-region subproblem.
- `Papers.arxiv_2009_08819.IsMAGPTRStep`: single-iteration transition relation of Algorithm 1.
- `Papers.arxiv_2009_08819.IsUnconstrainedNoiselessMAGPTRRun`: unconstrained noiseless
  specialization with criticality loop invariant and capped expansion, bridged to `IsMAGPTRStep`
  via `IsUnconstrainedNoiselessMAGPTRRun.isMAGPTRStep`.
- `Papers.arxiv_2009_08819.PlantRegularity` and
  `Papers.arxiv_2009_08819.IsUniformlyFullyLinear`: smoothness, lower boundedness, and uniform
  full-linearity assumptions.
- `Papers.arxiv_2009_08819.hasLipschitzGrad_of_contDiff_lipschitzWith_grad`,
  `Papers.arxiv_2009_08819.le_add_inner_grad_add_half_mul_sq`, and
  `Papers.arxiv_2009_08819.cauchy_decrease_of_isMinOn_closedBall`: bridge to
  `TauCeti.HasLipschitzGrad`, descent lemma, and Cauchy decrease bound over closed balls.

## Source correspondence

- `CACE_revision1.tex` (`arXiv:2009.08819v2`), Section 3.1 (Eq. (8), lines 330–334; Algorithm 1,
  lines 339–374; Eq. (9), lines 385–387; Eq. (10), lines 393–396).
- `CACE_revision1.tex` (`arXiv:2009.08819v2`), Appendix A (Assumption A.1, lines 794–796;
  Assumption A.2, lines 798–805).

## Formalization notes

In `CACE_revision1.tex` (`arXiv:2009.08819v2`), Step 1 of Algorithm 1 (line 347, using criticality
parameter $\alpha > 0$, also referred to as $\mu$ on lines 380 and 397 and named `μ` below) is
written as a single `If` contraction rather than a `while` criticality loop enforcing
$\tilde{\Delta}^k \le \alpha \|\nabla m_k(u^k)\|$, and Step 6 (line 364) omits the cap
$\min(\gamma_{\mathrm{inc}} \tilde{\Delta}^k, \Delta_{\max})$. Both `IsMAGPTRStep` and
`IsUnconstrainedNoiselessMAGPTRRun` incorporate both standard trust-region invariants.
-/

public section

namespace Papers.arxiv_2009_08819

open Filter Optimization Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Merit Ratio and Reduced Gradient -/

/-- The trust-region merit ratio $\rho^{k+1}$ of actual plant cost reduction to predicted model
cost reduction, totalized to `0` when the predicted reduction is nonpositive. -/
noncomputable def meritRatio {E : Type*} [Add E] (G₀p mₖ : E → ℝ) (u d : E) : ℝ :=
  if mₖ u - mₖ (u + d) > 0 then (G₀p u - G₀p (u + d)) / (mₖ u - mₖ (u + d)) else 0

/-- Definitional unfolding of `meritRatio`. -/
theorem meritRatio_def {E : Type*} [Add E] (G₀p mₖ : E → ℝ) (u d : E) :
    meritRatio G₀p mₖ u d =
      if mₖ u - mₖ (u + d) > 0 then (G₀p u - G₀p (u + d)) / (mₖ u - mₖ (u + d)) else 0 := by
  rfl

@[simp]
theorem meritRatio_of_pos {E : Type*} [Add E] {G₀p mₖ : E → ℝ} {u d : E}
    (h : 0 < mₖ u - mₖ (u + d)) :
    meritRatio G₀p mₖ u d = (G₀p u - G₀p (u + d)) / (mₖ u - mₖ (u + d)) := by
  rw [meritRatio_def, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]

@[simp]
theorem meritRatio_of_nonpos {E : Type*} [Add E] {G₀p mₖ : E → ℝ} {u d : E}
    (h : mₖ u - mₖ (u + d) ≤ 0) :
    meritRatio G₀p mₖ u d = 0 := by
  rw [meritRatio_def, ite_eq_right_iff.mpr (fun hp ↦ (not_lt.mpr h hp).elim)]

/-- The reduced gradient $\nabla_{\mathrm{red}} f(u) = \nabla f(u)\,N$ along the columns of a
nullspace basis matrix $N \in \mathbb{R}^{n_u \times n_{\mathrm{null}}}$. -/
noncomputable def reducedGradient {nᵤ nNull : Type*} [Fintype nᵤ] [DecidableEq nᵤ]
    (f : (nᵤ → ℝ) → ℝ) (u : nᵤ → ℝ) (N : Matrix nᵤ nNull ℝ) (j : nNull) : ℝ :=
  ∑ i : nᵤ, fderiv ℝ f u (Pi.single i 1) * N i j

/-- Definitional unfolding of `reducedGradient`. -/
theorem reducedGradient_def {nᵤ nNull : Type*} [Fintype nᵤ] [DecidableEq nᵤ]
    (f : (nᵤ → ℝ) → ℝ) (u : nᵤ → ℝ) (N : Matrix nᵤ nNull ℝ) :
    reducedGradient f u N = fun j ↦ ∑ i : nᵤ, fderiv ℝ f u (Pi.single i 1) * N i j := by
  rfl

@[simp]
theorem reducedGradient_apply {nᵤ nNull : Type*} [Fintype nᵤ] [DecidableEq nᵤ]
    (f : (nᵤ → ℝ) → ℝ) (u : nᵤ → ℝ) (N : Matrix nᵤ nNull ℝ) (j : nNull) :
    reducedGradient f u N j = ∑ i : nᵤ, fderiv ℝ f u (Pi.single i 1) * N i j := by
  rfl

/-- At a differentiable point `u`, `reducedGradient f u N j` equals the directional derivative of
`f` along column `j` of `N`. -/
theorem reducedGradient_eq_fderiv_col {nᵤ nNull : Type*} [Fintype nᵤ] [DecidableEq nᵤ]
    (f : (nᵤ → ℝ) → ℝ) (u : nᵤ → ℝ)
    (N : Matrix nᵤ nNull ℝ) (j : nNull) :
    reducedGradient f u N j = fderiv ℝ f u (fun i ↦ N i j) := by
  have hcol : (fun i : nᵤ ↦ N i j) = ∑ i : nᵤ, N i j • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [reducedGradient_apply, hcol, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- For an unconstrained problem ($N = I$), `reducedGradient f u 1 j` equals the `j`-th partial
derivative of `f` at `u`. -/
theorem reducedGradient_one_apply {nᵤ : Type*} [Fintype nᵤ] [DecidableEq nᵤ]
    (f : (nᵤ → ℝ) → ℝ) (u : nᵤ → ℝ) (j : nᵤ) :
    reducedGradient f u (1 : Matrix nᵤ nᵤ ℝ) j = fderiv ℝ f u (Pi.single j 1) := by
  rw [reducedGradient_eq_fderiv_col f u 1 j]
  congr 1
  ext i
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-! ### 2. Trust-Region Subproblem and Constrained MA-GP-TR Transition Step -/

/-- Feasible step set for the trust-region modified optimization subproblem at iterate `u`
with trust-region radius `Δ`, input domain `𝒰`, and modified inequality constraints `Gmod`. -/
def magptrFeasibleSet {E ιIneq : Type*} [NormedAddCommGroup E]
    (𝒰 : Set E) (Gmod : ιIneq → E → ℝ) (u : E) (Δ : ℝ) : Set E :=
  {d : E | ‖d‖ ≤ Δ ∧ u + d ∈ 𝒰 ∧ ∀ i : ιIneq, Gmod i (u + d) ≤ 0}

/-- Definitional unfolding of `magptrFeasibleSet`. -/
theorem magptrFeasibleSet_def {E ιIneq : Type*} [NormedAddCommGroup E]
    (𝒰 : Set E) (Gmod : ιIneq → E → ℝ) (u : E) (Δ : ℝ) :
    magptrFeasibleSet 𝒰 Gmod u Δ =
      {d : E | ‖d‖ ≤ Δ ∧ u + d ∈ 𝒰 ∧ ∀ i : ιIneq, Gmod i (u + d) ≤ 0} := by
  rfl

@[simp]
theorem mem_magptrFeasibleSet_iff {E ιIneq : Type*} [NormedAddCommGroup E]
    {𝒰 : Set E} {Gmod : ιIneq → E → ℝ} {u d : E} {Δ : ℝ} :
    d ∈ magptrFeasibleSet 𝒰 Gmod u Δ ↔
      ‖d‖ ≤ Δ ∧ u + d ∈ 𝒰 ∧ ∀ i : ιIneq, Gmod i (u + d) ≤ 0 := by
  rw [magptrFeasibleSet_def, Set.mem_ofPred_eq]

/-- Canonical `Optimization.NonlinearProgram` representation of the trust-region modified RTO
subproblem (Section 3.1, Eq. (8)) around iterate `u` with acquisition objective `𝒜`,
control-domain constraints `GDom`, GP-modified process constraints `[G_i + \mu_{\delta G_i}]`,
and trust-region radius `Δ`. -/
def magptrSubproblem {E ιDom ιIneq : Type*} [NormedAddCommGroup E]
    (GDom : ιDom → E → ℝ) (G μG : ιIneq → E → ℝ) (𝒜 : E → ℝ) (u : E) (Δ : ℝ) :
    NonlinearProgram E Empty (ιDom ⊕ ιIneq ⊕ Fin 1) where
  obj d := 𝒜 (u + d)
  eqCon := isEmptyElim
  ineqCon := Sum.elim (fun j d ↦ -GDom j (u + d))
    (Sum.elim (fun i d ↦ -(G i (u + d) + μG i (u + d))) (fun _ d ↦ -(‖d‖ - Δ)))

/-- Definitional unfolding of `magptrSubproblem`. -/
theorem magptrSubproblem_def {E ιDom ιIneq : Type*} [NormedAddCommGroup E]
    (GDom : ιDom → E → ℝ) (G μG : ιIneq → E → ℝ) (𝒜 : E → ℝ) (u : E) (Δ : ℝ) :
    magptrSubproblem GDom G μG 𝒜 u Δ =
      ⟨fun d ↦ 𝒜 (u + d), isEmptyElim,
        Sum.elim (fun j d ↦ -GDom j (u + d))
          (Sum.elim (fun i d ↦ -(G i (u + d) + μG i (u + d))) (fun _ d ↦ -(‖d‖ - Δ)))⟩ := by
  rfl

@[simp, grind =]
theorem magptrSubproblem_obj {E ιDom ιIneq : Type*} [NormedAddCommGroup E]
    (GDom : ιDom → E → ℝ) (G μG : ιIneq → E → ℝ) (𝒜 : E → ℝ) (u : E) (Δ : ℝ) (d : E) :
    (magptrSubproblem GDom G μG 𝒜 u Δ).obj d = 𝒜 (u + d) := by
  rfl

/-- Feasibility for `magptrSubproblem` coincides with membership in `magptrFeasibleSet` for the
domain `{x | ∀ j, GDom j x ≤ 0}` and GP-corrected constraints `gpModifiedCost (G i) (μG i)`. -/
theorem isFeasible_magptrSubproblem_iff {E ιDom ιIneq : Type*} [NormedAddCommGroup E]
    (GDom : ιDom → E → ℝ) (G μG : ιIneq → E → ℝ) (𝒜 : E → ℝ) (u : E) (Δ : ℝ) (d : E) :
    (magptrSubproblem GDom G μG 𝒜 u Δ).IsFeasible d ↔
      d ∈ magptrFeasibleSet {x : E | ∀ j, GDom j x ≤ 0}
        (fun i ↦ gpModifiedCost (G i) (μG i)) u Δ := by
  rw [NonlinearProgram.isFeasible_iff, magptrSubproblem_def, mem_magptrFeasibleSet_iff]
  dsimp only
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, gpModifiedCost_apply, Left.nonneg_neg_iff,
    sub_nonpos, Set.mem_ofPred_eq, forall_const]
  exact ⟨fun ⟨_, hdom, hcon, hball⟩ ↦ ⟨hball, hdom, hcon⟩,
    fun ⟨hball, hdom, hcon⟩ ↦ ⟨fun i ↦ i.elim, hdom, hcon, hball⟩⟩

/-- One iteration of the constrained MA-GP-TR algorithm with trust-region parameters
`Δmax, η₁, η₂, γred, γinc, μ`, input domain `𝒰`, plant cost `G₀p`, modified cost `mₖ`,
acquisition objective `𝒜`, plant constraints `Gp`, modified constraints `Gmod`, unrelaxable
constraint subset `UC`, criticality norm `critNorm`, current iterate `(u, Δ)`, post-criticality
radius `ΔTilde`, trial step `d`, and next iterate `(uNext, ΔNext)`, enforcing the Step 1
criticality-loop invariant, trial-step feasibility `d ∈ feas`, and capped Step 6 expansion. -/
def IsMAGPTRStep {E ιIneq : Type*} [NormedAddCommGroup E]
    (Δmax η₁ η₂ γred γinc μ : ℝ) (𝒰 : Set E) (G₀p mₖ 𝒜 : E → ℝ)
    (Gp Gmod : ιIneq → E → ℝ) (UC : Set ιIneq)
    (critNorm : ℝ) (u : E) (Δ ΔTilde : ℝ) (d uNext : E) (ΔNext : ℝ) : Prop :=
  let feas := magptrFeasibleSet 𝒰 Gmod u ΔTilde
  (0 ≤ ΔTilde ∧ ΔTilde ≤ Δ ∧ ΔTilde ≤ μ * critNorm ∧
    (Δ ≤ μ * critNorm → ΔTilde = Δ) ∧
    (Δ > μ * critNorm → γred * μ * critNorm ≤ ΔTilde)) ∧
  ((feas = ∅ ∧ uNext = u ∧ γred * ΔTilde ≤ ΔNext ∧ ΔNext ≤ ΔTilde) ∨
   (feas.Nonempty ∧
    d ∈ feas ∧
    IsMinOn (fun δ ↦ 𝒜 (u + δ)) feas d ∧
    ((∃ i ∈ UC, 0 < Gp i (u + d)) ∧
      uNext = u ∧ γred * ΔTilde ≤ ΔNext ∧ ΔNext ≤ ΔTilde ∨
     (∀ i ∈ UC, Gp i (u + d) ≤ 0) ∧
      let ρ := meritRatio G₀p mₖ u d
      if ρ > η₂ ∧ ‖d‖ = ΔTilde then
        ΔNext = min (γinc * ΔTilde) Δmax ∧ uNext = u + d
      else if ρ < η₁ then
        ΔNext = γred * ΔTilde ∧ uNext = u
      else
        ΔNext = ΔTilde ∧ uNext = u + d)))

/-- Definitional unfolding of `IsMAGPTRStep`. -/
theorem isMAGPTRStep_def {E ιIneq : Type*} [NormedAddCommGroup E]
    (Δmax η₁ η₂ γred γinc μ : ℝ) (𝒰 : Set E) (G₀p mₖ 𝒜 : E → ℝ)
    (Gp Gmod : ιIneq → E → ℝ) (UC : Set ιIneq)
    (critNorm : ℝ) (u : E) (Δ ΔTilde : ℝ) (d uNext : E) (ΔNext : ℝ) :
    IsMAGPTRStep Δmax η₁ η₂ γred γinc μ 𝒰 G₀p mₖ 𝒜 Gp Gmod UC critNorm u Δ ΔTilde d uNext
        ΔNext =
      let feas := magptrFeasibleSet 𝒰 Gmod u ΔTilde
      ((0 ≤ ΔTilde ∧ ΔTilde ≤ Δ ∧ ΔTilde ≤ μ * critNorm ∧
        (Δ ≤ μ * critNorm → ΔTilde = Δ) ∧
        (Δ > μ * critNorm → γred * μ * critNorm ≤ ΔTilde)) ∧
      ((feas = ∅ ∧ uNext = u ∧ γred * ΔTilde ≤ ΔNext ∧ ΔNext ≤ ΔTilde) ∨
       (feas.Nonempty ∧
        d ∈ feas ∧
        IsMinOn (fun δ ↦ 𝒜 (u + δ)) feas d ∧
        ((∃ i ∈ UC, 0 < Gp i (u + d)) ∧
          uNext = u ∧ γred * ΔTilde ≤ ΔNext ∧ ΔNext ≤ ΔTilde ∨
         (∀ i ∈ UC, Gp i (u + d) ≤ 0) ∧
          let ρ := meritRatio G₀p mₖ u d
          if ρ > η₂ ∧ ‖d‖ = ΔTilde then
            ΔNext = min (γinc * ΔTilde) Δmax ∧ uNext = u + d
          else if ρ < η₁ then
            ΔNext = γred * ΔTilde ∧ uNext = u
          else
            ΔNext = ΔTilde ∧ uNext = u + d)))) := by
  rfl

/-! ### 3. Unconstrained Noiseless MA-GP-TR Run and Regularity Assumptions -/

/-- An unconstrained noiseless MA-GP-TR run ($n_g = 0$, $\mathcal{U} = \mathbb{R}^n$,
$\mathcal{A} = m_k$) satisfying the trust-region criticality loop invariant on $\tilde{\Delta}^k$
and capped trust-region expansion. -/
def IsUnconstrainedNoiselessMAGPTRRun {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ) (G₀p : E → ℝ) (m : ℕ → E → ℝ)
    (u d : ℕ → E) (Δ ΔTilde : ℕ → ℝ) : Prop :=
  Δ 0 = Δ₀ ∧
  ∀ k : ℕ,
    0 ≤ ΔTilde k ∧
    ΔTilde k ≤ Δ k ∧
    ΔTilde k ≤ μ * ‖gradient (m k) (u k)‖ ∧
    (Δ k ≤ μ * ‖gradient (m k) (u k)‖ → ΔTilde k = Δ k) ∧
    (Δ k > μ * ‖gradient (m k) (u k)‖ →
      γred * μ * ‖gradient (m k) (u k)‖ ≤ ΔTilde k) ∧
    d k ∈ Metric.closedBall (0 : E) (ΔTilde k) ∧
    IsMinOn (fun δ ↦ m k (u k + δ)) (Metric.closedBall (0 : E) (ΔTilde k)) (d k) ∧
    (let ρ := meritRatio G₀p (m k) (u k) (d k)
     if ρ > η₂ ∧ ‖d k‖ = ΔTilde k then
       Δ (k + 1) = min (γinc * ΔTilde k) Δmax ∧ u (k + 1) = u k + d k
     else if ρ < η₁ then
       Δ (k + 1) = γred * ΔTilde k ∧ u (k + 1) = u k
     else
       Δ (k + 1) = ΔTilde k ∧ u (k + 1) = u k + d k)

/-- Definitional unfolding of `IsUnconstrainedNoiselessMAGPTRRun`. -/
theorem isUnconstrainedNoiselessMAGPTRRun_def {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ) (G₀p : E → ℝ) (m : ℕ → E → ℝ)
    (u d : ℕ → E) (Δ ΔTilde : ℕ → ℝ) :
    IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde =
      (Δ 0 = Δ₀ ∧
      ∀ k : ℕ,
        0 ≤ ΔTilde k ∧
        ΔTilde k ≤ Δ k ∧
        ΔTilde k ≤ μ * ‖gradient (m k) (u k)‖ ∧
        (Δ k ≤ μ * ‖gradient (m k) (u k)‖ → ΔTilde k = Δ k) ∧
        (Δ k > μ * ‖gradient (m k) (u k)‖ →
          γred * μ * ‖gradient (m k) (u k)‖ ≤ ΔTilde k) ∧
        d k ∈ Metric.closedBall (0 : E) (ΔTilde k) ∧
        IsMinOn (fun δ ↦ m k (u k + δ)) (Metric.closedBall (0 : E) (ΔTilde k)) (d k) ∧
        (let ρ := meritRatio G₀p (m k) (u k) (d k)
         if ρ > η₂ ∧ ‖d k‖ = ΔTilde k then
           Δ (k + 1) = min (γinc * ΔTilde k) Δmax ∧ u (k + 1) = u k + d k
         else if ρ < η₁ then
           Δ (k + 1) = γred * ΔTilde k ∧ u (k + 1) = u k
         else
           Δ (k + 1) = ΔTilde k ∧ u (k + 1) = u k + d k)) := by
  rfl

/-- Every iteration `k` of an unconstrained noiseless MA-GP-TR run is a valid instance of
`IsMAGPTRStep` with $\mathcal{U} = \mathrm{univ}$, empty constraint set, and $\mathcal{A} = m_k$.
-/
theorem IsUnconstrainedNoiselessMAGPTRRun.isMAGPTRStep {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Δ₀ Δmax η₁ η₂ γred γinc μ : ℝ} {G₀p : E → ℝ} {m : ℕ → E → ℝ}
    {u d : ℕ → E} {Δ ΔTilde : ℕ → ℝ}
    (hrun : IsUnconstrainedNoiselessMAGPTRRun Δ₀ Δmax η₁ η₂ γred γinc μ G₀p m u d Δ ΔTilde)
    (k : ℕ) :
    IsMAGPTRStep Δmax η₁ η₂ γred γinc μ Set.univ G₀p (m k) (m k) (isEmptyElim : Empty → E → ℝ)
      (isEmptyElim : Empty → E → ℝ) ∅ ‖gradient (m k) (u k)‖ (u k) (Δ k) (ΔTilde k) (d k)
      (u (k + 1)) (Δ (k + 1)) := by
  rw [isUnconstrainedNoiselessMAGPTRRun_def] at hrun
  rcases hrun.2 k with ⟨hΔt0, hΔtle, hΔtμ, hcrit_eq, hcrit_ge, hd_mem, hmin, hupd⟩
  have hfeas_eq : magptrFeasibleSet Set.univ (isEmptyElim : Empty → E → ℝ) (u k) (ΔTilde k) =
      Metric.closedBall (0 : E) (ΔTilde k) := by
    ext δ
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [isMAGPTRStep_def, hfeas_eq]
  refine ⟨⟨hΔt0, hΔtle, hΔtμ, hcrit_eq, hcrit_ge⟩,
    Or.inr ⟨⟨d k, hd_mem⟩, hd_mem, hmin, Or.inr ⟨fun i hi ↦ hi.elim, hupd⟩⟩⟩

/-- Smoothness, Lipschitz gradient, and lower boundedness of the plant cost $G^{\mathrm{p}}_0$
(Assumption A.1). -/
def PlantRegularity {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G₀p : E → ℝ) : Prop :=
  ∃ Lp : NNReal, 0 < Lp ∧ ContDiff ℝ 1 G₀p ∧ LipschitzWith Lp (gradient G₀p) ∧
    BddBelow (Set.range G₀p)

/-- Definitional unfolding of `PlantRegularity`. -/
theorem plantRegularity_def {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G₀p : E → ℝ) :
    PlantRegularity G₀p =
      (∃ Lp : NNReal, 0 < Lp ∧ ContDiff ℝ 1 G₀p ∧ LipschitzWith Lp (gradient G₀p) ∧
        BddBelow (Set.range G₀p)) := by
  rfl

@[simp]
theorem plantRegularity_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G₀p : E → ℝ) :
    PlantRegularity G₀p ↔
      ∃ Lp : NNReal, 0 < Lp ∧ ContDiff ℝ 1 G₀p ∧ LipschitzWith Lp (gradient G₀p) ∧
        BddBelow (Set.range G₀p) := by
  rw [plantRegularity_def]

/-- Uniform full linearity of the modified cost models $m_k$ on the trust-region balls
$\mathcal{B}(u^k; \Delta^k)$ with uniform Lipschitz gradient constant $L_m$ and error constants
$\kappa_{\mathrm{ef}}, \kappa_{\mathrm{eg}}$ (Assumption A.2). -/
def IsUniformlyFullyLinear {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G₀p : E → ℝ) (m : ℕ → E → ℝ) (u : ℕ → E) (Δ : ℕ → ℝ) : Prop :=
  ∃ (Lm : NNReal) (κef κeg : ℝ),
    0 < Lm ∧ 0 ≤ κef ∧ 0 ≤ κeg ∧
    ∀ k : ℕ,
      ContDiff ℝ 1 (m k) ∧
      LipschitzWith Lm (gradient (m k)) ∧
      ∀ d : E, ‖d‖ ≤ Δ k →
        ‖gradient G₀p (u k + d) - gradient (m k) (u k + d)‖ ≤ κeg * Δ k ∧
        |G₀p (u k + d) - m k (u k + d)| ≤ κef * (Δ k) ^ 2

/-- Definitional unfolding of `IsUniformlyFullyLinear`. -/
theorem isUniformlyFullyLinear_def {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G₀p : E → ℝ) (m : ℕ → E → ℝ) (u : ℕ → E) (Δ : ℕ → ℝ) :
    IsUniformlyFullyLinear G₀p m u Δ =
      (∃ (Lm : NNReal) (κef κeg : ℝ),
        0 < Lm ∧ 0 ≤ κef ∧ 0 ≤ κeg ∧
        ∀ k : ℕ,
          ContDiff ℝ 1 (m k) ∧
          LipschitzWith Lm (gradient (m k)) ∧
          ∀ d : E, ‖d‖ ≤ Δ k →
            ‖gradient G₀p (u k + d) - gradient (m k) (u k + d)‖ ≤ κeg * Δ k ∧
            |G₀p (u k + d) - m k (u k + d)| ≤ κef * (Δ k) ^ 2) := by
  rfl

@[simp]
theorem isUniformlyFullyLinear_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G₀p : E → ℝ) (m : ℕ → E → ℝ) (u : ℕ → E) (Δ : ℕ → ℝ) :
    IsUniformlyFullyLinear G₀p m u Δ ↔
      ∃ (Lm : NNReal) (κef κeg : ℝ),
        0 < Lm ∧ 0 ≤ κef ∧ 0 ≤ κeg ∧
        ∀ k : ℕ,
          ContDiff ℝ 1 (m k) ∧
          LipschitzWith Lm (gradient (m k)) ∧
          ∀ d : E, ‖d‖ ≤ Δ k →
            ‖gradient G₀p (u k + d) - gradient (m k) (u k + d)‖ ≤ κeg * Δ k ∧
            |G₀p (u k + d) - m k (u k + d)| ≤ κef * (Δ k) ^ 2 := by
  rw [isUniformlyFullyLinear_def]

/-! ### 4. Bridge to `TauCeti.HasLipschitzGrad`, Descent Lemma, and Cauchy Decrease -/

/-- A $C^1$ function on a real Hilbert space with `L`-Lipschitz gradient satisfies
`TauCeti.HasLipschitzGrad (L : ℝ) f (gradient f)`. -/
theorem hasLipschitzGrad_of_contDiff_lipschitzWith_grad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal} (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L (gradient f)) :
    TauCeti.HasLipschitzGrad (L : ℝ) f (gradient f) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨L.coe_nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (hf.differentiable one_ne_zero x).hasFDerivAt.congr_fderiv ?_
    ext v
    simp
  · simpa [dist_eq_norm] using hL.dist_le_mul x y

/-- Descent lemma for $C^1$ functions on a real Hilbert space with $L$-Lipschitz gradient:
$f(x + d) \le f(x) + \langle \nabla f(x), d \rangle + \frac{L}{2}\|d\|^2$. -/
theorem le_add_inner_grad_add_half_mul_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal} (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L (gradient f))
    (x d : E) :
    f (x + d) ≤ f x + ⟪gradient f x, d⟫_ℝ + ((L : ℝ) / 2) * ‖d‖ ^ 2 := by
  have h := (hasLipschitzGrad_of_contDiff_lipschitzWith_grad hf
    hL).apply_le_add_inner_add_div_norm_sq x (x + d)
  simpa only [add_sub_cancel_left] using h

/-- Cauchy decrease for a global minimizer of a smooth model with $L_m$-Lipschitz gradient over a
closed trust-region ball of radius $\Delta \ge 0$. -/
theorem cauchy_decrease_of_isMinOn_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : E → ℝ} {Lm : NNReal} (hLm : 0 < Lm) (hm : ContDiff ℝ 1 m)
    (hLip : LipschitzWith Lm (gradient m)) {u d : E} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hmin : IsMinOn (fun δ ↦ m (u + δ)) (Metric.closedBall (0 : E) Δ) d) :
    (1 / 2 : ℝ) * ‖gradient m u‖ * min Δ (‖gradient m u‖ / (Lm : ℝ)) ≤ m u - m (u + d) := by
  set g := gradient m u
  have hLm_pos : (0 : ℝ) < (Lm : ℝ) := by exact_mod_cast hLm
  by_cases hg : g = 0
  · have h0mem : (0 : E) ∈ Metric.closedBall (0 : E) Δ := by
      simpa [Metric.mem_closedBall] using hΔ
    have hle : m (u + d) ≤ m (u + 0) := hmin h0mem
    simp only [hg, norm_zero, mul_zero, zero_mul, add_zero] at hle ⊢
    linarith
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    set α : ℝ := min Δ (‖g‖ / (Lm : ℝ))
    have hα_nonneg : 0 ≤ α := le_min hΔ (div_nonneg hg_pos.le hLm_pos.le)
    have hα_le_Δ : α ≤ Δ := min_le_left _ _
    have hα_le_ratio : α ≤ ‖g‖ / (Lm : ℝ) := min_le_right _ _
    set δc : E := (-(α / ‖g‖)) • g
    have hδc_norm : ‖δc‖ = α := by
      rw [show δc = (-(α / ‖g‖)) • g from rfl, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hα_nonneg hg_pos.le), div_mul_cancel₀ _ hg_pos.ne']
    have hδc_mem : δc ∈ Metric.closedBall (0 : E) Δ := by
      rw [Metric.mem_closedBall, dist_zero_right, hδc_norm]
      exact hα_le_Δ
    have hmin_le : m (u + d) ≤ m (u + δc) := hmin hδc_mem
    have hdesc := le_add_inner_grad_add_half_mul_sq hm hLip u δc
    have hinner : ⟪g, δc⟫_ℝ = -(α * ‖g‖) := by
      rw [show δc = (-(α / ‖g‖)) • g from rfl, inner_smul_right, real_inner_self_eq_norm_sq,
        neg_mul]
      field_simp [hg_pos.ne']
    have hquad : ((Lm : ℝ) / 2) * α ^ 2 ≤ (1 / 2 : ℝ) * ‖g‖ * α := by
      have hmul : (Lm : ℝ) * α ≤ ‖g‖ := (le_div_iff₀' hLm_pos).mp hα_le_ratio
      nlinarith
    have hdesc' : m (u + δc) ≤ m u - (1 / 2 : ℝ) * ‖g‖ * α := by
      have h1 : m (u + δc) ≤ m u + (-(α * ‖g‖)) + ((Lm : ℝ) / 2) * α ^ 2 := by
        simpa only [g, hinner, hδc_norm] using hdesc
      nlinarith
    linarith

end Papers.arxiv_2009_08819
