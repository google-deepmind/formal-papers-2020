module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Piersanti, Marie E. Rognes,
   Kent-Andre Mardal, "Parameter robust preconditioning for multi-compartmental Darcy
   equations", arXiv:2003.09633v1, https://arxiv.org/abs/2003.09633. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09633.Congruence
public import TauCeti.Analysis.PDE.ClassicalSolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Standard Variational Formulation and Preconditioning Lack of Robustness

This module formalizes the multi-compartmental Darcy (multiple-network porosity, MPT) variational
formulation, its standard block-diagonal preconditioner, coercivity and continuity bounds in the
preconditioner norm, Lax--Milgram well-posedness, parameter-degeneration of the coercivity
constant, and the Green's identity strong-to-weak link (including the sign discrepancy in the
printed matrix diffusion block).

## Main declarations

* `Papers.arxiv_2003_09633.H10Vec`: the `J`-compartment zero-boundary Sobolev product space
  `(H^1_0(\Omega))^J`.
* `Papers.arxiv_2003_09633.mptDiffusionForm` / `mptDiffusionFormL`: the compartment diffusion
  bilinear form `k(p, q) = \sum_j K_j \langle \nabla p_j, \nabla q_j \rangle_{L^2(\Omega)}`.
* `Papers.arxiv_2003_09633.mptExchangeForm` / `mptExchangeFormL`: the inter-compartment exchange
  bilinear form `e(p, q) = \sum_{j, i} \xi_{j \leftarrow i} \langle p_j - p_i, q_j \rangle`.
* `Papers.arxiv_2003_09633.mptForm` / `mptFormL`: the coupled MPT bilinear form `a = k + e`.
* `Papers.arxiv_2003_09633.mptForcing` and `IsMPTWeakSolution`: the `L^2` forcing functional
  and weak solution predicate, with `isMPTWeakSolution_iff_componentwise`.
* `Papers.arxiv_2003_09633.mptExchangeForm_eq_sum_matrix`: matrix pairing identity equating
  `mptExchangeForm` with `mptExchangeMat` (imported from `Congruence`) when `\xi_{j \leftarrow j}
  = 0`.
* `Papers.arxiv_2003_09633.mptPrecondForm`, `mptPrecondNormSq`, `mptPrecondNorm`: the standard
  block-diagonal preconditioner form `\mathcal{B}` and induced norm `\|\cdot\|_{\mathcal{B}}`.
* Coercivity, degeneration as `\xi_{0 \leftarrow 1} \to \infty`, continuity, Lax--Milgram
  existence and uniqueness, and the diffusion-block sign counterexample and repair.

## Source correspondence

* `MPT-preconditioning.tex`, Section 1 (Eq. (1)) and Section 2 (Eqs. (2)--(10) and the unnumbered
  operator display following Eq. (3)).

## Formalization notes

* In the unnumbered operator display following Eq. (3) (line 176 of `MPT-preconditioning.tex`),
  the diagonal blocks of `\mathcal{K}` are printed as `K_j \Delta` without a minus sign, whereas
  Eq. (1), Eq. (4), Eq. (8), and Eq. (14) use `-K_j \Delta`. Below, we prove on every nonempty
  open domain `\Omega \subseteq \mathbb{R}^{n+1}` that a nonzero smooth compactly supported test
  field gives `\sum_j K_j \int_\Omega (\Delta p_j) p_j < 0 < k(p, p)`, and establish the repaired
  `-K_j \Delta` identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2003_09633

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient InnerProductSpace Laplacian Matrix Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

/-! ### Product Sobolev Space and Auxiliary Projections -/

/-- The `J`-compartment zero-boundary Sobolev space `(H^1_0(\Omega))^J`, equipped with the Hilbert
`\ell^2` product norm. -/
abbrev H10Vec {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (Omega : Opens E) (J : ℕ) :=
  WithLp 2 (Fin J → TauCeti.W1p0 mu Omega 2)

section BilinearForms

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {J : ℕ}

private def compGradL (j : Fin J) : H10Vec mu Omega J →L[ℝ] Lp E 2 (mu.restrict Omega) :=
  W1p.gradientL.comp ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL.comp
    (PiLp.proj (p := 2) (β := fun _ : Fin J ↦ W1p0 mu Omega 2) j))

@[simp]
private theorem compGradL_apply (j : Fin J) (p : H10Vec mu Omega J) :
    compGradL j p = W1p.gradient (p j : W1p mu Omega 2) := by
  simp [compGradL]

private def compValL (j : Fin J) : H10Vec mu Omega J →L[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
  W1p0.valueL.comp (PiLp.proj (p := 2) (β := fun _ : Fin J ↦ W1p0 mu Omega 2) j)

@[simp]
private theorem compValL_apply (j : Fin J) (p : H10Vec mu Omega J) :
    compValL j p = W1p.value (p j : W1p mu Omega 2) := by
  simp [compValL]

/-! ### Diffusion, Exchange, and Coupled MPT Forms -/

/-- The multi-compartment diffusion bilinear form
`k(p, q) = \sum_j K_j \langle \nabla p_j, \nabla q_j \rangle_{L^2(\Omega)}`. -/
def mptDiffusionForm (K : Fin J → ℝ) (p q : H10Vec mu Omega J) : ℝ :=
  ∑ j : Fin J, K j * ⟪W1p.gradient (p j : W1p mu Omega 2),
    W1p.gradient (q j : W1p mu Omega 2)⟫_ℝ

/-- Unfolding identity for `mptDiffusionForm`. -/
theorem mptDiffusionForm_def (K : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiffusionForm K p q =
      ∑ j : Fin J, K j * ⟪W1p.gradient (p j : W1p mu Omega 2),
        W1p.gradient (q j : W1p mu Omega 2)⟫_ℝ := by
  unfold mptDiffusionForm; rfl

/-- Evaluation rule for `mptDiffusionForm`. -/
@[simp, grind =]
theorem mptDiffusionForm_apply (K : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiffusionForm K p q =
      ∑ j : Fin J, K j * ⟪W1p.gradient (p j : W1p mu Omega 2),
        W1p.gradient (q j : W1p mu Omega 2)⟫_ℝ := by
  unfold mptDiffusionForm; rfl

/-- Bundled continuous bilinear form for `mptDiffusionForm` on `H10Vec`. -/
def mptDiffusionFormL (K : Fin J → ℝ) :
    H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ :=
  ∑ j : Fin J, K j • (innerSL ℝ (E := Lp E 2 (mu.restrict Omega))).bilinearComp
    (compGradL j) (compGradL j)

/-- Evaluation of the bundled diffusion form `mptDiffusionFormL` yields `mptDiffusionForm`. -/
@[simp, grind =]
theorem mptDiffusionFormL_apply (K : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiffusionFormL K p q = mptDiffusionForm K p q := by
  simp [mptDiffusionFormL, mptDiffusionForm]

/-- Symmetry of the multi-compartment diffusion bilinear form. -/
theorem mptDiffusionForm_comm (K : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiffusionForm K p q = mptDiffusionForm K q p :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]

/-- Diagonal evaluation of the diffusion form in terms of squared `L^2` gradient norms. -/
theorem mptDiffusionForm_self (K : Fin J → ℝ) (p : H10Vec mu Omega J) :
    mptDiffusionForm K p p =
      ∑ j : Fin J, K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 := by
  simp only [mptDiffusionForm_apply, real_inner_self_eq_norm_sq]

/-- Nonnegativity of the diffusion form when permeabilities are nonnegative. -/
theorem mptDiffusionForm_self_nonneg {K : Fin J → ℝ} (hK : ∀ j, 0 ≤ K j)
    (p : H10Vec mu Omega J) : 0 ≤ mptDiffusionForm K p p := by
  rw [mptDiffusionForm_self]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK j) (sq_nonneg _)

/-- The inter-compartment exchange bilinear form
`e(p, q) = \sum_{j, i} \xi_{j \leftarrow i} \langle p_j - p_i, q_j \rangle_{L^2(\Omega)}`. -/
def mptExchangeForm (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) : ℝ :=
  ∑ j : Fin J, ∑ i : Fin J,
    xi j i * ⟪W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2),
      W1p.value (q j : W1p mu Omega 2)⟫_ℝ

/-- Unfolding identity for `mptExchangeForm`. -/
theorem mptExchangeForm_def (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptExchangeForm xi p q =
      ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ⟪W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2),
          W1p.value (q j : W1p mu Omega 2)⟫_ℝ := by
  unfold mptExchangeForm; rfl

/-- Evaluation rule for `mptExchangeForm`. -/
@[simp, grind =]
theorem mptExchangeForm_apply (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptExchangeForm xi p q =
      ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ⟪W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2),
          W1p.value (q j : W1p mu Omega 2)⟫_ℝ := by
  unfold mptExchangeForm; rfl

/-- Bundled continuous bilinear form for `mptExchangeForm` on `H10Vec`. -/
def mptExchangeFormL (xi : Fin J → Fin J → ℝ) :
    H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ :=
  ∑ j : Fin J, ∑ i : Fin J,
    xi j i • (innerSL ℝ (E := Lp ℝ 2 (mu.restrict Omega))).bilinearComp
      (compValL j - compValL i) (compValL j)

/-- Evaluation of the bundled exchange form `mptExchangeFormL` yields `mptExchangeForm`. -/
@[simp, grind =]
theorem mptExchangeFormL_apply (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptExchangeFormL xi p q = mptExchangeForm xi p q := by
  simp [mptExchangeFormL, mptExchangeForm_apply, inner_sub_left]

/-- The coupled multi-compartment Darcy bilinear form `a(p, q) = k(p, q) + e(p, q)`. -/
def mptForm (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) :
    H10Vec mu Omega J → H10Vec mu Omega J → ℝ :=
  mptDiffusionForm K + mptExchangeForm xi

/-- Unfolding identity for `mptForm` as `mptDiffusionForm K + mptExchangeForm xi`. -/
theorem mptForm_def (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) :
    mptForm (mu := mu) (Omega := Omega) K xi = mptDiffusionForm K + mptExchangeForm xi := by
  unfold mptForm; rfl

/-- Evaluation rule for `mptForm`. -/
@[simp, grind =]
theorem mptForm_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptForm K xi p q = mptDiffusionForm K p q + mptExchangeForm xi p q := by
  unfold mptForm; rfl

/-- Bundled continuous bilinear form for `mptForm` on `H10Vec`. -/
def mptFormL (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) :
    H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ :=
  mptDiffusionFormL K + mptExchangeFormL xi

/-- Unfolding identity for `mptFormL`. -/
theorem mptFormL_def (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) :
    mptFormL (mu := mu) (Omega := Omega) K xi = mptDiffusionFormL K + mptExchangeFormL xi := by
  unfold mptFormL; rfl

/-- Evaluation of the bundled coupled form `mptFormL` yields `mptForm`. -/
@[simp, grind =]
theorem mptFormL_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptFormL K xi p q = mptForm K xi p q := by
  simp [mptFormL, mptForm_apply]

/-! ### Forcing Functional and Weak Solution Equivalence -/

/-- The `J`-compartment `L^2(\Omega)` forcing functional `q \mapsto \sum_j \langle g_j, q_j \rangle`
as an element of `StrongDual ℝ (H10Vec mu Omega J)`. -/
def mptForcing (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) : StrongDual ℝ (H10Vec mu Omega J) :=
  ∑ j : Fin J, (innerSL ℝ (g j)).comp (compValL j)

/-- Unfolding identity for `mptForcing`. -/
theorem mptForcing_def (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) :
    mptForcing (mu := mu) (Omega := Omega) g =
      ∑ j : Fin J, (innerSL ℝ (g j)).comp
        (W1p0.valueL.comp (PiLp.proj (p := 2) (β := fun _ : Fin J ↦ W1p0 mu Omega 2) j)) := by
  unfold mptForcing compValL; rfl

/-- Evaluation rule for `mptForcing` in terms of `L^2(\Omega)` inner products. -/
@[simp, grind =]
theorem mptForcing_apply (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) (q : H10Vec mu Omega J) :
    mptForcing g q = ∑ j : Fin J, ⟪g j, W1p.value (q j : W1p mu Omega 2)⟫_ℝ := by
  simp [mptForcing]

/-- Weak solution predicate for the static multi-compartmental Darcy system with homogeneous
Dirichlet boundary conditions: `a(p, q) = \langle g, q \rangle` for all `q \in H10Vec`. -/
def IsMPTWeakSolution (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) (p : H10Vec mu Omega J) : Prop :=
  ∀ q : H10Vec mu Omega J, mptForm K xi p q = mptForcing g q

/-- Unfolding identity for `IsMPTWeakSolution`. -/
theorem isMPTWeakSolution_def (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) (p : H10Vec mu Omega J) :
    IsMPTWeakSolution K xi g p ↔
      ∀ q : H10Vec mu Omega J, mptForm K xi p q = mptForcing g q := by
  unfold IsMPTWeakSolution; rfl

/-- Evaluation equivalence for `IsMPTWeakSolution`. -/
@[simp, grind =]
theorem isMPTWeakSolution_iff (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) (p : H10Vec mu Omega J) :
    IsMPTWeakSolution K xi g p ↔
      ∀ q : H10Vec mu Omega J, mptForm K xi p q = mptForcing g q := by
  unfold IsMPTWeakSolution; rfl

/-- Equivalence between the product-space variational equation `a(p, q) = \langle g, q \rangle`
and the componentwise variational system for each compartment `j`. -/
theorem isMPTWeakSolution_iff_componentwise (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (g : Fin J → Lp ℝ 2 (mu.restrict Omega)) (p : H10Vec mu Omega J) :
    IsMPTWeakSolution K xi g p ↔
      ∀ (j : Fin J) (qj : W1p0 mu Omega 2),
        K j * ⟪W1p.gradient (p j : W1p mu Omega 2), W1p.gradient (qj : W1p mu Omega 2)⟫_ℝ +
          ∑ i : Fin J,
            xi j i * ⟪W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2),
              W1p.value (qj : W1p mu Omega 2)⟫_ℝ =
          ⟪g j, W1p.value (qj : W1p mu Omega 2)⟫_ℝ := by
  refine ⟨fun hp j qj ↦ ?_, fun hcomp q ↦ ?_⟩
  · let q : H10Vec mu Omega J := WithLp.toLp 2 (fun k : Fin J ↦ if k = j then qj else 0)
    have hq_same : q j = qj := by simp [q]
    have hq_ne : ∀ k : Fin J, k ≠ j → q k = 0 := fun k hk ↦ by simp [q, hk]
    have hgrad_zero : W1p.gradient (0 : W1p mu Omega 2) = 0 := by
      rw [← W1p.gradientL_apply, map_zero]
    have hval_zero : W1p.value (0 : W1p mu Omega 2) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    have hdiff : mptDiffusionForm K p q =
        K j * ⟪W1p.gradient (p j : W1p mu Omega 2), W1p.gradient (qj : W1p mu Omega 2)⟫_ℝ := by
      rw [mptDiffusionForm_apply, Finset.sum_eq_single j]
      · rw [hq_same]
      · intro k _ hk; rw [hq_ne k hk, ZeroMemClass.coe_zero, hgrad_zero, inner_zero_right, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hexch : mptExchangeForm xi p q =
        ∑ i : Fin J,
          xi j i * ⟪W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2),
            W1p.value (qj : W1p mu Omega 2)⟫_ℝ := by
      rw [mptExchangeForm_apply, Finset.sum_eq_single j]
      · simp only [hq_same]
      · intro k _ hk
        rw [hq_ne k hk, ZeroMemClass.coe_zero, hval_zero]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_zero_right, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hforce : mptForcing g q = ⟪g j, W1p.value (qj : W1p mu Omega 2)⟫_ℝ := by
      rw [mptForcing_apply, Finset.sum_eq_single j]
      · rw [hq_same]
      · intro k _ hk; rw [hq_ne k hk, ZeroMemClass.coe_zero, hval_zero, inner_zero_right]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h := hp q
    rw [mptForm_apply, hdiff, hexch, hforce] at h
    exact h
  · rw [mptForm_apply, mptDiffusionForm_apply, mptExchangeForm_apply, mptForcing_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hcomp j (q j)

/-! ### Exchange Matrix Form Representation -/

/-- When self-exchange vanishes (`\xi_{j \leftarrow j} = 0`), the exchange bilinear form equals the
coupled matrix pairing `\sum_{j, i} E_{j, i} \langle p_i, q_j \rangle_{L^2(\Omega)}`. -/
theorem mptExchangeForm_eq_sum_matrix {xi : Fin J → Fin J → ℝ} (hdiag : ∀ j, xi j j = 0)
    (p q : H10Vec mu Omega J) :
    mptExchangeForm xi p q =
      ∑ j : Fin J, ∑ i : Fin J,
        mptExchangeMat xi j i *
          ⟪W1p.value (p i : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ := by
  rw [mptExchangeForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [inner_sub_left, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← Finset.add_sum_erase _
      (fun i ↦ xi j i * ⟪W1p.value (p i : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ)
      (Finset.mem_univ j),
    ← Finset.add_sum_erase _
      (fun i ↦ mptExchangeMat xi j i *
        ⟪W1p.value (p i : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ)
      (Finset.mem_univ j)]
  simp only [mptExchangeMat_apply, ↓reduceIte, hdiag j, zero_mul, zero_add]
  have hneg : ∀ i ∈ Finset.univ.erase j,
      (if j = i then ∑ k : Fin J, xi j k else -xi j i) *
          ⟪W1p.value (p i : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ =
        -(xi j i * ⟪W1p.value (p i : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ) :=
    fun i hi ↦ by simp [Ne.symm (Finset.ne_of_mem_erase hi)]
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-! ### Block-Diagonal Preconditioner Form and Induced Norm -/

/-- Bilinear form of the standard block-diagonal preconditioner `\mathcal{B}`:
`(\mathcal{B} p, q) = \sum_j (K_j \langle \nabla p_j, \nabla q_j \rangle +
\xi_j \langle p_j, q_j \rangle)` with `\xi_j = \sum_i \xi_{j \leftarrow i}`. -/
def mptPrecondForm (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) : ℝ :=
  ∑ j : Fin J,
    (K j * ⟪W1p.gradient (p j : W1p mu Omega 2), W1p.gradient (q j : W1p mu Omega 2)⟫_ℝ +
      (∑ i : Fin J, xi j i) *
        ⟪W1p.value (p j : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ)

/-- Unfolding identity for `mptPrecondForm`. -/
theorem mptPrecondForm_def (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptPrecondForm K xi p q =
      ∑ j : Fin J,
        (K j * ⟪W1p.gradient (p j : W1p mu Omega 2), W1p.gradient (q j : W1p mu Omega 2)⟫_ℝ +
          (∑ i : Fin J, xi j i) *
            ⟪W1p.value (p j : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ) := by
  unfold mptPrecondForm; rfl

/-- Evaluation rule for `mptPrecondForm`. -/
@[simp, grind =]
theorem mptPrecondForm_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptPrecondForm K xi p q =
      ∑ j : Fin J,
        (K j * ⟪W1p.gradient (p j : W1p mu Omega 2), W1p.gradient (q j : W1p mu Omega 2)⟫_ℝ +
          (∑ i : Fin J, xi j i) *
            ⟪W1p.value (p j : W1p mu Omega 2), W1p.value (q j : W1p mu Omega 2)⟫_ℝ) := by
  unfold mptPrecondForm; rfl

/-- Bundled continuous bilinear form for the block-diagonal preconditioner `mptPrecondForm`. -/
def mptPrecondFormL (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) :
    H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ :=
  mptDiffusionFormL (mu := mu) (Omega := Omega) K +
    (∑ j : Fin J, (∑ i : Fin J, xi j i) •
      (innerSL ℝ (E := Lp ℝ 2 (mu.restrict Omega))).bilinearComp (compValL j) (compValL j) :
      H10Vec mu Omega J →L[ℝ] H10Vec mu Omega J →L[ℝ] ℝ)

/-- Evaluation of the bundled preconditioner form `mptPrecondFormL` yields `mptPrecondForm`. -/
@[simp, grind =]
theorem mptPrecondFormL_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (p q : H10Vec mu Omega J) :
    mptPrecondFormL K xi p q = mptPrecondForm K xi p q := by
  simp [mptPrecondFormL, mptPrecondForm_apply, Finset.sum_add_distrib]

/-- Symmetry of the block-diagonal preconditioner bilinear form. -/
theorem mptPrecondForm_comm (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (p q : H10Vec mu Omega J) :
    mptPrecondForm K xi p q = mptPrecondForm K xi q p := by
  simp only [mptPrecondForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (W1p.gradient (p j : W1p mu Omega 2)),
    real_inner_comm (W1p.value (p j : W1p mu Omega 2))]

/-- Squared preconditioner norm `\|p\|_{\mathcal{B}}^2 = (\mathcal{B} p, p)`. -/
def mptPrecondNormSq (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p : H10Vec mu Omega J) : ℝ :=
  mptPrecondForm K xi p p

/-- Unfolding identity for `mptPrecondNormSq`. -/
theorem mptPrecondNormSq_def (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p : H10Vec mu Omega J) :
    mptPrecondNormSq K xi p = mptPrecondForm K xi p p := by
  unfold mptPrecondNormSq; rfl

/-- Evaluation rule for `mptPrecondNormSq` in terms of squared `L^2` gradient and value norms. -/
@[simp, grind =]
theorem mptPrecondNormSq_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p : H10Vec mu Omega J) :
    mptPrecondNormSq K xi p =
      ∑ j : Fin J,
        (K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 +
          (∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2) := by
  simp only [mptPrecondNormSq_def, mptPrecondForm_apply, real_inner_self_eq_norm_sq]

/-- Induced preconditioner energy norm `\|p\|_{\mathcal{B}} = \sqrt{(\mathcal{B} p, p)}`. -/
def mptPrecondNorm (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p : H10Vec mu Omega J) : ℝ :=
  Real.sqrt (mptPrecondNormSq K xi p)

/-- Unfolding identity for `mptPrecondNorm`. -/
theorem mptPrecondNorm_def (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p : H10Vec mu Omega J) :
    mptPrecondNorm K xi p = Real.sqrt (mptPrecondNormSq K xi p) := by
  unfold mptPrecondNorm; rfl

/-- Evaluation rule for `mptPrecondNorm`. -/
@[simp, grind =]
theorem mptPrecondNorm_apply (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p : H10Vec mu Omega J) :
    mptPrecondNorm K xi p = Real.sqrt (mptPrecondNormSq K xi p) := by
  unfold mptPrecondNorm; rfl

/-- Nonnegativity of `mptPrecondNorm`. -/
theorem mptPrecondNorm_nonneg (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ) (p : H10Vec mu Omega J) :
    0 ≤ mptPrecondNorm K xi p :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `mptPrecondNormSq` under nonnegative permeabilities and exchange rates. -/
theorem mptPrecondNormSq_nonneg {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 ≤ K j) (hxi : ∀ j i, 0 ≤ xi j i) (p : H10Vec mu Omega J) :
    0 ≤ mptPrecondNormSq K xi p := by
  rw [mptPrecondNormSq_apply]
  exact Finset.sum_nonneg fun j _ ↦ add_nonneg (mul_nonneg (hK j) (sq_nonneg _))
    (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hxi j i) (sq_nonneg _))

/-- Squaring `mptPrecondNorm` recovers `mptPrecondNormSq` when parameters are nonnegative. -/
theorem sq_mptPrecondNorm {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 ≤ K j) (hxi : ∀ j i, 0 ≤ xi j i) (p : H10Vec mu Omega J) :
    mptPrecondNorm K xi p ^ 2 = mptPrecondNormSq K xi p :=
  Real.sq_sqrt (mptPrecondNormSq_nonneg hK hxi p)

/-- Cauchy--Schwarz inequality for the block-diagonal preconditioner form:
`|(\mathcal{B} p, q)| \le \|p\|_{\mathcal{B}} \|q\|_{\mathcal{B}}`. -/
theorem abs_mptPrecondForm_le {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 ≤ K j) (hxi : ∀ j i, 0 ≤ xi j i) (p q : H10Vec mu Omega J) :
    |mptPrecondForm K xi p q| ≤ mptPrecondNorm K xi p * mptPrecondNorm K xi q := by
  have hpoly_nonneg : ∀ t : ℝ,
      0 ≤ mptPrecondNormSq K xi q * (t * t) + (2 * mptPrecondForm K xi p q) * t +
        mptPrecondNormSq K xi p := fun t ↦ by
    have h0 : 0 ≤ mptPrecondFormL K xi (p + t • q) (p + t • q) := by
      rw [mptPrecondFormL_apply, ← mptPrecondNormSq_def]
      exact mptPrecondNormSq_nonneg hK hxi (p + t • q)
    have hexp : mptPrecondFormL K xi (p + t • q) (p + t • q) =
        mptPrecondNormSq K xi q * (t * t) + (2 * mptPrecondForm K xi p q) * t +
          mptPrecondNormSq K xi p := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        mptPrecondFormL_apply, ← mptPrecondNormSq_def]
      rw [mptPrecondForm_comm K xi q p]; ring
    rwa [hexp] at h0
  have hd := discrim_le_zero hpoly_nonneg
  unfold discrim at hd
  have hsq : mptPrecondForm K xi p q ^ 2 ≤
      (mptPrecondNorm K xi p * mptPrecondNorm K xi q) ^ 2 := by
    rw [mul_pow, sq_mptPrecondNorm hK hxi p, sq_mptPrecondNorm hK hxi q]; linarith
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (mptPrecondNorm_nonneg K xi p)
    (mptPrecondNorm_nonneg K xi q))

/-- Triangle inequality for the preconditioner norm `mptPrecondNorm`. -/
theorem mptPrecondNorm_add_le {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 ≤ K j) (hxi : ∀ j i, 0 ≤ xi j i) (p q : H10Vec mu Omega J) :
    mptPrecondNorm K xi (p + q) ≤ mptPrecondNorm K xi p + mptPrecondNorm K xi q := by
  rw [← sq_le_sq₀ (mptPrecondNorm_nonneg K xi (p + q))
      (add_nonneg (mptPrecondNorm_nonneg K xi p) (mptPrecondNorm_nonneg K xi q)),
    sq_mptPrecondNorm hK hxi (p + q)]
  have hexp : mptPrecondNormSq K xi (p + q) =
      mptPrecondNormSq K xi p + 2 * mptPrecondForm K xi p q + mptPrecondNormSq K xi q := by
    simp only [mptPrecondNormSq_def, ← mptPrecondFormL_apply, map_add, add_apply]
    simp only [mptPrecondFormL_apply]; rw [mptPrecondForm_comm K xi q p]; ring
  rw [hexp, add_sq, sq_mptPrecondNorm hK hxi p, sq_mptPrecondNorm hK hxi q]
  linarith [(le_abs_self _).trans (abs_mptPrecondForm_le hK hxi p q)]

/-- Upper bound for `mptPrecondNormSq` in terms of the product Sobolev norm `\|p\|_{H^1}^2`. -/
theorem mptPrecondNormSq_le_mul_norm_sq (K : Fin J → ℝ) (xi : Fin J → Fin J → ℝ)
    (p : H10Vec mu Omega J) :
    mptPrecondNormSq K xi p ≤
      (∑ j : Fin J, (|K j| + |∑ i : Fin J, xi j i|)) * ‖p‖ ^ 2 := by
  rw [mptPrecondNormSq_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpj : ‖p j‖ ^ 2 = ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 +
      ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 :=
    (Submodule.norm_coe (p j)).symm ▸
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (p j : W1p mu Omega 2)
  have hpj_le : ‖p j‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖p k‖) (Finset.mem_univ j)
  have h1 : K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 ≤ |K j| * ‖p j‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖W1p.value (p j : W1p mu Omega 2)‖])
        (abs_nonneg _))
  have h2 : (∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 ≤
      |∑ i : Fin J, xi j i| * ‖p j‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖W1p.gradient (p j : W1p mu Omega 2)‖])
        (abs_nonneg _))
  have hsum : (|K j| + |∑ i : Fin J, xi j i|) * ‖p j‖ ^ 2 ≤
      (|K j| + |∑ i : Fin J, xi j i|) * ‖p‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hpj_le (by positivity)
  linarith

/-- Lower bound for `mptPrecondNormSq` in terms of `\|p\|_{H^1}^2` given a Poincaré inequality
`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}` on `H^1_0(\Omega)` and positive permeabilities. -/
theorem mul_norm_sq_le_mptPrecondNormSq_of_poincare {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    {P : ℝ} (hK : ∀ j, 0 < K j) (hxi : ∀ j i, 0 ≤ xi j i)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖) :
    ∃ c > 0, ∀ p : H10Vec mu Omega J, c * ‖p‖ ^ 2 ≤ mptPrecondNormSq K xi p := by
  by_cases hJ : J = 0
  · subst hJ
    refine ⟨1, one_pos, fun p ↦ ?_⟩
    have hp0 : ‖p‖ ^ 2 = 0 := by simp [PiLp.norm_sq_eq_of_L2]
    rw [hp0, mul_zero]
    exact mptPrecondNormSq_nonneg (fun j ↦ (hK j).le) hxi p
  · have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hJ⟩⟩
    let Kmin := Finset.univ.inf' hne K
    have hKmin_pos : 0 < Kmin := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hK j
    have hdenom : 0 < P ^ 2 + 1 := by positivity
    refine ⟨Kmin / (P ^ 2 + 1), div_pos hKmin_pos hdenom, fun p ↦ ?_⟩
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, mptPrecondNormSq_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hKle : Kmin ≤ K j := Finset.inf'_le K (Finset.mem_univ j)
    have hval_sq : ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 ≤
        P ^ 2 * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg _) (hP (p j)); nlinarith
    have hnorm_j : ‖p j‖ ^ 2 ≤ (P ^ 2 + 1) * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 := by
      have h1 : ‖p j‖ ^ 2 = ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 +
          ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 :=
        (Submodule.norm_coe (p j)).symm ▸
          W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (p j : W1p mu Omega 2)
      linarith
    calc Kmin / (P ^ 2 + 1) * ‖p j‖ ^ 2
        ≤ Kmin / (P ^ 2 + 1) * ((P ^ 2 + 1) * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_j (div_nonneg hKmin_pos.le hdenom.le)
      _ = Kmin * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 := by field_simp
      _ ≤ K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hKle (sq_nonneg _)
      _ ≤ K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 +
            (∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hxi j i) (sq_nonneg _))

/-- Norm equivalence between `mptPrecondNorm K xi` and the product Sobolev graph norm `\|\cdot\|`
on `H10Vec` whenever `K_j > 0`, `\xi_{j \leftarrow i} \ge 0`, and a Poincaré bound holds. -/
theorem norm_equiv_mptPrecondNorm_of_poincare {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    {P : ℝ} (hK : ∀ j, 0 < K j) (hxi : ∀ j i, 0 ≤ xi j i)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ p : H10Vec mu Omega J,
      c₁ * ‖p‖ ≤ mptPrecondNorm K xi p ∧ mptPrecondNorm K xi p ≤ c₂ * ‖p‖ := by
  obtain ⟨c, hc_pos, hlower⟩ := mul_norm_sq_le_mptPrecondNormSq_of_poincare hK hxi hP
  let M : ℝ := (∑ j : Fin J, (|K j| + |∑ i : Fin J, xi j i|)) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ j : Fin J, (|K j| + |∑ i : Fin J, xi j i|) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc_pos, Real.sqrt M, Real.sqrt_pos.mpr hM_pos, fun p ↦
    ⟨?_, ?_⟩⟩
  · rw [mptPrecondNorm_apply, ← Real.sqrt_sq (norm_nonneg p), ← Real.sqrt_mul hc_pos.le]
    exact Real.sqrt_le_sqrt (hlower p)
  · rw [mptPrecondNorm_apply, ← Real.sqrt_sq (norm_nonneg p), ← Real.sqrt_mul hM_pos.le]
    exact Real.sqrt_le_sqrt ((mptPrecondNormSq_le_mul_norm_sq K xi p).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))

/-! ### Coercivity and Parameter Degeneration -/

/-- Symmetrization identity for the exchange quadratic form:
`e(p, p) = \frac{1}{2} \sum_{j, i} \xi_{j \leftarrow i} \|p_j - p_i\|_{L^2(\Omega)}^2`. -/
theorem mptExchangeForm_self_eq {xi : Fin J → Fin J → ℝ}
    (hxi_symm : ∀ j i, xi j i = xi i j) (p : H10Vec mu Omega J) :
    mptExchangeForm xi p p =
      (1 / 2 : ℝ) * ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ‖W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2)‖ ^ 2 := by
  have hswap : mptExchangeForm xi p p =
      ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ⟪W1p.value (p i : W1p mu Omega 2) - W1p.value (p j : W1p mu Omega 2),
          W1p.value (p i : W1p mu Omega 2)⟫_ℝ := by
    rw [mptExchangeForm_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hxi_symm i j]
  have h2 : 2 * mptExchangeForm xi p p =
      ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ‖W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2)‖ ^ 2 := by
    calc 2 * mptExchangeForm xi p p
        = mptExchangeForm xi p p + mptExchangeForm xi p p := two_mul _
      _ = (∑ j : Fin J, ∑ i : Fin J,
            xi j i * ⟪W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2),
              W1p.value (p j : W1p mu Omega 2)⟫_ℝ) +
          (∑ j : Fin J, ∑ i : Fin J,
            xi j i * ⟪W1p.value (p i : W1p mu Omega 2) - W1p.value (p j : W1p mu Omega 2),
              W1p.value (p i : W1p mu Omega 2)⟫_ℝ) := by
          nth_rw 1 [mptExchangeForm_apply]; rw [hswap]
      _ = ∑ j : Fin J, ∑ i : Fin J,
            xi j i * ‖W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2)‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_add, ← real_inner_self_eq_norm_sq]
          congr 1
          have hneg : W1p.value (p i : W1p mu Omega 2) - W1p.value (p j : W1p mu Omega 2) =
              -(W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2)) := by abel
          rw [hneg, inner_neg_left, inner_sub_right]; ring
  linarith

/-- Nonnegativity of the exchange quadratic form `e(p, p) \ge 0` for symmetric `\xi \ge 0`. -/
theorem mptExchangeForm_self_nonneg {xi : Fin J → Fin J → ℝ}
    (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (p : H10Vec mu Omega J) : 0 ≤ mptExchangeForm xi p p := by
  rw [mptExchangeForm_self_eq hxi_symm p]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hxi_nonneg j i) (sq_nonneg _))

/-- First coercivity inequality `a(p, p) \ge k(p, p)` for symmetric nonnegative exchange rates. -/
theorem mptDiffusionForm_self_le_mptForm_self (K : Fin J → ℝ) {xi : Fin J → Fin J → ℝ}
    (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (p : H10Vec mu Omega J) :
    mptDiffusionForm K p p ≤ mptForm K xi p p := by
  rw [mptForm_apply]
  linarith [mptExchangeForm_self_nonneg hxi_symm hxi_nonneg p]

/-- Division-free Poincaré lower bound for the diffusion form: given
`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}` (`P > 0`, `C_\Omega = P^{-2}`), any `\alpha \le 1` with
`\alpha \xi_j \le C_\Omega K_j` for all `j` obeys `(\alpha / 2) (\mathcal{B} p, p) \le k(p, p)`.
Valid unconditionally even when some row sums `\xi_j` vanish. -/
theorem half_mul_mptPrecondNormSq_le_mptDiffusionForm_of_poincare
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {P alpha : ℝ}
    (hK : ∀ j, 0 ≤ K j) (hP_pos : 0 < P)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖)
    (halpha_le_one : alpha ≤ 1)
    (halpha_xi : ∀ j : Fin J, alpha * (∑ i : Fin J, xi j i) ≤ P⁻¹ ^ 2 * K j)
    (p : H10Vec mu Omega J) :
    (1 / 2 : ℝ) * alpha * mptPrecondNormSq K xi p ≤ mptDiffusionForm K p p := by
  rw [mptPrecondNormSq_apply, mptDiffusionForm_self, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpj : ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 ≤
      P ^ 2 * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) (hP (p j)); nlinarith
  have hpoinc : P⁻¹ ^ 2 * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 ≤
      ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 := by
    calc P⁻¹ ^ 2 * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2
        ≤ P⁻¹ ^ 2 * (P ^ 2 * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpj (by positivity)
      _ = ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 := by field_simp [hP_pos.ne']
  have h1 : alpha * (K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2) ≤
      K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 := by
    nlinarith [mul_nonneg (hK j) (sq_nonneg ‖W1p.gradient (p j : W1p mu Omega 2)‖)]
  have h2 : alpha * ((∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2) ≤
      K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 := by
    calc alpha * ((∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2)
        = (alpha * ∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 := by ring
      _ ≤ (P⁻¹ ^ 2 * K j) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (halpha_xi j) (sq_nonneg _)
      _ = K j * (P⁻¹ ^ 2 * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2) := by ring
      _ ≤ K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hpoinc (hK j)
  linarith

/-- General coercivity of `mptForm` with respect to `mptPrecondNormSq` on `H10Vec` for arbitrary
symmetric `\xi \ge 0` (allowing zero row sums `\xi_j = 0`), given `K_j > 0` and a Poincaré bound. -/
theorem exists_pos_mptPrecondNormSq_le_mptForm_of_poincare
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {P : ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hP_pos : 0 < P)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖) :
    ∃ alpha > 0, ∀ p : H10Vec mu Omega J,
      alpha * mptPrecondNormSq K xi p ≤ mptForm K xi p p := by
  by_cases hJ : J = 0
  · subst hJ
    refine ⟨1, one_pos, fun p ↦ ?_⟩
    simp [mptPrecondNormSq_apply, mptForm_apply, mptDiffusionForm_apply, mptExchangeForm_apply]
  · have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hJ⟩⟩
    let c : Fin J → ℝ := fun j ↦ (P⁻¹ ^ 2 * K j) / ((∑ i : Fin J, xi j i) + 1)
    have hc_pos : ∀ j, 0 < c j := fun j ↦
      div_pos (mul_pos (pow_pos (inv_pos.mpr hP_pos) 2) (hK j))
        (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hxi_nonneg j i) one_pos)
    let a := min 1 (Finset.univ.inf' hne c)
    have ha_pos : 0 < a := lt_min one_pos ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ hc_pos j)
    refine ⟨(1 / 2 : ℝ) * a, by positivity, fun p ↦ ?_⟩
    refine (half_mul_mptPrecondNormSq_le_mptDiffusionForm_of_poincare
      (fun j ↦ (hK j).le) hP_pos hP (min_le_left _ _) (fun j ↦ ?_) p).trans
      (mptDiffusionForm_self_le_mptForm_self K hxi_symm hxi_nonneg p)
    have haj : a ≤ c j := (min_le_right _ _).trans (Finset.inf'_le c (Finset.mem_univ j))
    have hxi_sum_nonneg : 0 ≤ ∑ i : Fin J, xi j i := Finset.sum_nonneg fun i _ ↦ hxi_nonneg j i
    have hden : 0 < (∑ i : Fin J, xi j i) + 1 := by linarith
    calc a * ∑ i : Fin J, xi j i
        ≤ c j * ∑ i : Fin J, xi j i := mul_le_mul_of_nonneg_right haj hxi_sum_nonneg
      _ ≤ c j * ((∑ i : Fin J, xi j i) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (hc_pos j).le
      _ = P⁻¹ ^ 2 * K j := div_mul_cancel₀ _ hden.ne'

/-- Explicit coercivity formula with respect to `mptPrecondNormSq`: when `[NeZero J]` and every
network has positive total exchange `\xi_j = \sum_i \xi_{j \leftarrow i} > 0`,
`k(p, p) \ge \frac{1}{2} \min(1, \min_j \frac{C_\Omega K_j}{\xi_j}) (\mathcal{B} p, p)` and
likewise for `a(p, p)`, where `C_\Omega = P^{-2}`. -/
theorem mptPrecondNormSq_coercivity_explicit [NeZero J]
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {P : ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hxi_pos : ∀ j : Fin J, 0 < ∑ i : Fin J, xi j i) (hP_pos : 0 < P)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖)
    (p : H10Vec mu Omega J) :
    let COmega := P⁻¹ ^ 2
    let alpha := (1 / 2 : ℝ) * min 1
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ COmega * K j / ∑ i : Fin J, xi j i)
    0 < alpha ∧
      alpha * mptPrecondNormSq K xi p ≤ mptDiffusionForm K p p ∧
      alpha * mptPrecondNormSq K xi p ≤ mptForm K xi p p := by
  intro COmega alpha
  have hratio_pos : ∀ j : Fin J, 0 < COmega * K j / ∑ i : Fin J, xi j i := fun j ↦
    div_pos (mul_pos (pow_pos (inv_pos.mpr hP_pos) 2) (hK j)) (hxi_pos j)
  have halpha_pos : 0 < alpha := mul_pos (by norm_num)
    (lt_min one_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hratio_pos j))
  have hdiff : alpha * mptPrecondNormSq K xi p ≤ mptDiffusionForm K p p := by
    refine half_mul_mptPrecondNormSq_le_mptDiffusionForm_of_poincare
      (fun j ↦ (hK j).le) hP_pos hP (min_le_left _ _) (fun j ↦ ?_) p
    have hle : min 1 (Finset.univ.inf' Finset.univ_nonempty
        fun k ↦ COmega * K k / ∑ i : Fin J, xi k i) ≤
        COmega * K j / ∑ i : Fin J, xi j i :=
      (min_le_right _ _).trans
        (Finset.inf'_le (fun k ↦ COmega * K k / ∑ i : Fin J, xi k i) (Finset.mem_univ j))
    calc min 1 (Finset.univ.inf' Finset.univ_nonempty
          fun k ↦ COmega * K k / ∑ i : Fin J, xi k i) * ∑ i : Fin J, xi j i
        ≤ (COmega * K j / ∑ i : Fin J, xi j i) * ∑ i : Fin J, xi j i :=
          mul_le_mul_of_nonneg_right hle (hxi_pos j).le
      _ = COmega * K j := div_mul_cancel₀ _ (hxi_pos j).ne'
  exact ⟨halpha_pos, hdiff,
    hdiff.trans (mptDiffusionForm_self_le_mptForm_self K hxi_symm hxi_nonneg p)⟩

/-- Degeneration of the preconditioned Rayleigh quotient as `\xi_{0 \leftarrow 1} \to \infty`:
for any nonempty open domain `\Omega` and `J \ge 2`, choosing equal nonzero compartment pressures
`p_j = w` (`w \in H^1_0(\Omega)`, `w \ne 0` in `L^2(\Omega)`) makes `e(p, p) = 0`, so
`a(p, p) / \|p\|_{\mathcal{B}}^2 \to 0` as the exchange rate grows to `+\infty`. -/
theorem exists_rayleigh_quotient_tendsto_zero (hOmega : (Omega : Set E).Nonempty)
    (hJ : 2 ≤ J) (K : Fin J → ℝ)
    {xi₀ : Fin J → Fin J → ℝ} (hxi₀_nonneg : ∀ j i, 0 ≤ xi₀ j i) :
    ∃ p : H10Vec mu Omega J, p ≠ 0 ∧
      (∀ t : ℝ, mptExchangeForm
        (fun j i ↦ xi₀ j i + if (j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0) then t else 0)
        p p = 0) ∧
      Tendsto
        (fun t : ℝ ↦
          let xi := fun j i : Fin J ↦
            xi₀ j i + if (j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0) then t else 0
          mptForm K xi p p / mptPrecondNormSq K xi p)
        atTop (𝓝 0) := by
  obtain ⟨w, hw_ne⟩ := W1p0.exists_value_ne_zero (mu := mu) (Omega := Omega) (p := 2) hOmega
  let j0 : Fin J := ⟨0, by omega⟩
  let j1 : Fin J := ⟨1, by omega⟩
  let p : H10Vec mu Omega J := WithLp.toLp 2 (fun _ : Fin J ↦ w)
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hw0 : w = 0 := congrArg (fun q : H10Vec mu Omega J ↦ q.ofLp j0) hp0
    apply hw_ne
    rw [hw0, ZeroMemClass.coe_zero, ← W1p.valueL_apply, map_zero]
  have hexch_zero : ∀ xi : Fin J → Fin J → ℝ, mptExchangeForm xi p p = 0 := fun xi ↦ by
    simp [mptExchangeForm_apply, p]
  refine ⟨p, hp_ne, fun t ↦ hexch_zero _, ?_⟩
  set C := mptDiffusionForm K p p
  let W2 : ℝ := ‖W1p.value (w : W1p mu Omega 2)‖ ^ 2
  have hw_pos : 0 < W2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  let xiOf (t : ℝ) (j i : Fin J) : ℝ :=
    xi₀ j i + if (j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0) then t else 0
  let D₀ : ℝ := ∑ j : Fin J, K j * ‖W1p.gradient (w : W1p mu Omega 2)‖ ^ 2
  have hden_ge : ∀ t : ℝ, 0 ≤ t → D₀ + 2 * t * W2 ≤ mptPrecondNormSq K (xiOf t) p := by
    intro t ht
    rw [mptPrecondNormSq_apply]
    simp only [p, Finset.sum_add_distrib]
    have hmass_ge : 2 * t * W2 ≤ ∑ j : Fin J, (∑ i : Fin J, xiOf t j i) * W2 := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hw_pos.le
      have hj01 : j0 ≠ j1 := fun h ↦ zero_ne_one (congrArg Fin.val h)
      calc 2 * t = t + t := two_mul t
        _ ≤ (∑ i : Fin J, xiOf t j0 i) + (∑ i : Fin J, xiOf t j1 i) := by
          refine add_le_add ?_ ?_
          · refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ xiOf t j0 i)
              (fun i _ ↦ add_nonneg (hxi₀_nonneg j0 i) (by split_ifs <;> linarith))
              (Finset.mem_univ j1))
            have : xiOf t j0 j1 = xi₀ j0 j1 + t := by simp [xiOf, j0, j1]
            linarith [hxi₀_nonneg j0 j1]
          · refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ xiOf t j1 i)
              (fun i _ ↦ add_nonneg (hxi₀_nonneg j1 i) (by split_ifs <;> linarith))
              (Finset.mem_univ j0))
            have : xiOf t j1 j0 = xi₀ j1 j0 + t := by simp [xiOf, j0, j1]
            linarith [hxi₀_nonneg j1 j0]
        _ = ∑ j ∈ ({j0, j1} : Finset (Fin J)), ∑ i : Fin J, xiOf t j i := by
          rw [Finset.sum_pair hj01]
        _ ≤ ∑ j : Fin J, ∑ i : Fin J, xiOf t j i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
            Finset.sum_nonneg fun i _ ↦ add_nonneg (hxi₀_nonneg j i) (by split_ifs <;> linarith)
    linarith
  have htend_inv : Tendsto (fun t : ℝ ↦ |C| / (D₀ + 2 * t * W2)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ D₀ + 2 * t * W2) atTop atTop :=
      tendsto_atTop_add_const_left atTop D₀
        ((tendsto_id.atTop_mul_const (by positivity : 0 < 2 * W2)).congr fun t ↦ by
          simp only [id_eq]; ring)
    simpa using tendsto_const_nhds.div_atTop hlin
  refine squeeze_zero_norm' ?_ htend_inv
  filter_upwards [eventually_ge_atTop (max 0 ((1 - D₀) / (2 * W2)))] with t ht
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have hpos_den : 1 ≤ D₀ + 2 * t * W2 := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * W2)).mp (le_trans (le_max_right _ _) ht)
    linarith
  have hden_pos' : 0 < mptPrecondNormSq K (xiOf t) p :=
    lt_of_lt_of_le zero_lt_one (hpos_den.trans (hden_ge t ht0))
  change ‖mptForm K (xiOf t) p p / mptPrecondNormSq K (xiOf t) p‖ ≤ _
  rw [mptForm_apply, hexch_zero, add_zero, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos']
  exact div_le_div_of_nonneg_left (abs_nonneg C) (lt_of_lt_of_le zero_lt_one hpos_den)
    (hden_ge t ht0)

/-! ### Continuity Bounds in the Preconditioner Norm -/

private theorem weighted_sum_mul_le_sqrt_mul_sqrt {w a b : Fin J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∑ j : Fin J, w j * a j * b j ≤
      Real.sqrt (∑ j : Fin J, w j * a j ^ 2) * Real.sqrt (∑ j : Fin J, w j * b j ^ 2) := by
  have heq : ∀ j : Fin J, w j * a j * b j =
      (Real.sqrt (w j) * a j) * (Real.sqrt (w j) * b j) := fun j ↦ by
    calc w j * a j * b j = (Real.sqrt (w j) * Real.sqrt (w j)) * a j * b j := by
          rw [Real.mul_self_sqrt (hw j)]
      _ = (Real.sqrt (w j) * a j) * (Real.sqrt (w j) * b j) := by ring
  have hsq : ∀ (x : Fin J → ℝ) (j : Fin J), (Real.sqrt (w j) * x j) ^ 2 = w j * x j ^ 2 :=
    fun x j ↦ by rw [mul_pow, Real.sq_sqrt (hw j)]
  simp_rw [heq, ← hsq a, ← hsq b]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun j ↦ Real.sqrt (w j) * a j) (fun j ↦ Real.sqrt (w j) * b j)

/-- Diffusion Cauchy--Schwarz bound controlling `\sum_j K_j \|\nabla p_j\| \|\nabla q_j\|` by the
product of weighted `L^2` gradient norms. -/
theorem sum_diffusion_norm_le_sqrt {K : Fin J → ℝ} (hK : ∀ j, 0 ≤ K j)
    (p q : H10Vec mu Omega J) :
    ∑ j : Fin J, K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ *
        ‖W1p.gradient (q j : W1p mu Omega 2)‖ ≤
      Real.sqrt (∑ j : Fin J, K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2) *
        Real.sqrt (∑ j : Fin J, K j * ‖W1p.gradient (q j : W1p mu Omega 2)‖ ^ 2) :=
  weighted_sum_mul_le_sqrt_mul_sqrt hK

/-- Sharp cross-exchange Cauchy--Schwarz bound (constant `1`) for symmetric `\xi \ge 0`:
`\sum_{j, i} \xi_{j \leftarrow i} \|p_i\| \|q_j\|` is at most the product of
`(\sum_j \xi_j \|p_j\|^2)^{1/2}` and `(\sum_j \xi_j \|q_j\|^2)^{1/2}`. -/
theorem sum_exchange_cross_norm_le_sqrt {xi : Fin J → Fin J → ℝ}
    (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (p q : H10Vec mu Omega J) :
    ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ‖W1p.value (p i : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖ ≤
      Real.sqrt (∑ j : Fin J, (∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2) *
        Real.sqrt (∑ j : Fin J, (∑ i : Fin J, xi j i) *
          ‖W1p.value (q j : W1p mu Omega 2)‖ ^ 2) := by
  have hSp_swap : (∑ j : Fin J, ∑ i : Fin J, xi j i * ‖W1p.value (p i : W1p mu Omega 2)‖ ^ 2) =
      ∑ j : Fin J, (∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hxi_symm j i
  have hSq_eq : (∑ j : Fin J, ∑ i : Fin J, xi j i * ‖W1p.value (q j : W1p mu Omega 2)‖ ^ 2) =
      ∑ j : Fin J, (∑ i : Fin J, xi j i) * ‖W1p.value (q j : W1p mu Omega 2)‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin J × Fin J))
    (fun ji ↦ Real.sqrt (xi ji.1 ji.2) * ‖W1p.value (p ji.2 : W1p mu Omega 2)‖)
    (fun ji ↦ Real.sqrt (xi ji.1 ji.2) * ‖W1p.value (q ji.1 : W1p mu Omega 2)‖)
  have hlhs : (∑ ji : Fin J × Fin J,
      (Real.sqrt (xi ji.1 ji.2) * ‖W1p.value (p ji.2 : W1p mu Omega 2)‖) *
        (Real.sqrt (xi ji.1 ji.2) * ‖W1p.value (q ji.1 : W1p mu Omega 2)‖)) =
      ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ‖W1p.value (p i : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    calc (Real.sqrt (xi j i) * ‖W1p.value (p i : W1p mu Omega 2)‖) *
          (Real.sqrt (xi j i) * ‖W1p.value (q j : W1p mu Omega 2)‖)
        = (Real.sqrt (xi j i) * Real.sqrt (xi j i)) *
            ‖W1p.value (p i : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖ := by ring
      _ = xi j i * ‖W1p.value (p i : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖ := by
          rw [Real.mul_self_sqrt (hxi_nonneg j i)]
  have hrhs1 : (∑ ji : Fin J × Fin J,
      (Real.sqrt (xi ji.1 ji.2) * ‖W1p.value (p ji.2 : W1p mu Omega 2)‖) ^ 2) =
      ∑ j : Fin J, (∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, Real.sq_sqrt (hxi_nonneg _ _)]
    exact hSp_swap
  have hrhs2 : (∑ ji : Fin J × Fin J,
      (Real.sqrt (xi ji.1 ji.2) * ‖W1p.value (q ji.1 : W1p mu Omega 2)‖) ^ 2) =
      ∑ j : Fin J, (∑ i : Fin J, xi j i) * ‖W1p.value (q j : W1p mu Omega 2)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, Real.sq_sqrt (hxi_nonneg _ _)]
    exact hSq_eq
  rwa [hlhs, hrhs1, hrhs2] at hcs

/-- Cross-exchange bound with the factor `J` for `[NeZero J]`, controlling
`\sum_{j, i} \xi_{j \leftarrow i} \|p_i\| \|q_j\|` by `J` times the weighted `L^2` norm product. -/
theorem sum_exchange_cross_norm_le_card_mul_sqrt [NeZero J] {xi : Fin J → Fin J → ℝ}
    (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (p q : H10Vec mu Omega J) :
    ∑ j : Fin J, ∑ i : Fin J,
        xi j i * ‖W1p.value (p i : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖ ≤
      (J : ℝ) *
        (Real.sqrt (∑ j : Fin J, (∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2) *
          Real.sqrt (∑ j : Fin J, (∑ i : Fin J, xi j i) *
            ‖W1p.value (q j : W1p mu Omega 2)‖ ^ 2)) := by
  have h1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne J)
  have hprod_nonneg : 0 ≤
      Real.sqrt (∑ j : Fin J, (∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2) *
        Real.sqrt (∑ j : Fin J, (∑ i : Fin J, xi j i) *
          ‖W1p.value (q j : W1p mu Omega 2)‖ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (sum_exchange_cross_norm_le_sqrt hxi_symm hxi_nonneg p q).trans (by nlinarith)

/-- Sharp continuity of `mptForm` in the preconditioner norm with constant `\beta = 2`:
`|a(p, q)| \le 2 \|p\|_{\mathcal{B}} \|q\|_{\mathcal{B}}`. -/
theorem abs_mptForm_le_two_mul_mptPrecondNorm {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 ≤ K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (p q : H10Vec mu Omega J) :
    |mptForm K xi p q| ≤ 2 * mptPrecondNorm K xi p * mptPrecondNorm K xi q := by
  let D_p := ∑ j : Fin J, K j * ‖W1p.gradient (p j : W1p mu Omega 2)‖ ^ 2
  let D_q := ∑ j : Fin J, K j * ‖W1p.gradient (q j : W1p mu Omega 2)‖ ^ 2
  let S_p := ∑ j : Fin J, (∑ i : Fin J, xi j i) * ‖W1p.value (p j : W1p mu Omega 2)‖ ^ 2
  let S_q := ∑ j : Fin J, (∑ i : Fin J, xi j i) * ‖W1p.value (q j : W1p mu Omega 2)‖ ^ 2
  have hSp_le : Real.sqrt S_p ≤ mptPrecondNorm K xi p := by
    rw [mptPrecondNorm_apply, mptPrecondNormSq_apply, Finset.sum_add_distrib]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hK j) (sq_nonneg _)))
  have hSq_le : Real.sqrt S_q ≤ mptPrecondNorm K xi q := by
    rw [mptPrecondNorm_apply, mptPrecondNormSq_apply, Finset.sum_add_distrib]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hK j) (sq_nonneg _)))
  have hdiff_abs : |mptDiffusionForm K p q| ≤ Real.sqrt D_p * Real.sqrt D_q := by
    rw [mptDiffusionForm_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
      (sum_diffusion_norm_le_sqrt hK p q))
    rw [abs_mul, abs_of_nonneg (hK j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hK j)
  have hexch_diag : ∑ j : Fin J, ∑ i : Fin J,
      xi j i * ‖W1p.value (p j : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖ ≤
      Real.sqrt S_p * Real.sqrt S_q := by
    have heq : (∑ j : Fin J, ∑ i : Fin J,
        xi j i * ‖W1p.value (p j : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖) =
        ∑ j : Fin J, (∑ i : Fin J, xi j i) *
          ‖W1p.value (p j : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖ :=
      Finset.sum_congr rfl fun j _ ↦ by simp_rw [mul_assoc, ← Finset.sum_mul]
    rw [heq]
    exact weighted_sum_mul_le_sqrt_mul_sqrt (fun j ↦ Finset.sum_nonneg fun i _ ↦ hxi_nonneg j i)
  have hexch_abs : |mptExchangeForm xi p q| ≤ 2 * (Real.sqrt S_p * Real.sqrt S_q) := by
    rw [mptExchangeForm_apply]
    calc |∑ j : Fin J, ∑ i : Fin J,
            xi j i * ⟪W1p.value (p j : W1p mu Omega 2) - W1p.value (p i : W1p mu Omega 2),
              W1p.value (q j : W1p mu Omega 2)⟫_ℝ|
        ≤ ∑ j : Fin J, ∑ i : Fin J,
            xi j i * (‖W1p.value (p j : W1p mu Omega 2)‖ + ‖W1p.value (p i : W1p mu Omega 2)‖) *
              ‖W1p.value (q j : W1p mu Omega 2)‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
          rw [abs_mul, abs_of_nonneg (hxi_nonneg j i), mul_assoc]
          exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))) (hxi_nonneg j i)
      _ = (∑ j : Fin J, ∑ i : Fin J,
            xi j i * ‖W1p.value (p j : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖) +
          (∑ j : Fin J, ∑ i : Fin J,
            xi j i * ‖W1p.value (p i : W1p mu Omega 2)‖ * ‖W1p.value (q j : W1p mu Omega 2)‖) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ Real.sqrt S_p * Real.sqrt S_q + Real.sqrt S_p * Real.sqrt S_q :=
          add_le_add hexch_diag (sum_exchange_cross_norm_le_sqrt hxi_symm hxi_nonneg p q)
      _ = 2 * (Real.sqrt S_p * Real.sqrt S_q) := by ring
  have h2d_cs : Real.sqrt D_p * Real.sqrt D_q + Real.sqrt S_p * Real.sqrt S_q ≤
      mptPrecondNorm K xi p * mptPrecondNorm K xi q := by
    have hDp0 : 0 ≤ D_p := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK j) (sq_nonneg _)
    have hDq0 : 0 ≤ D_q := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK j) (sq_nonneg _)
    have hSp0 : 0 ≤ S_p := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ hxi_nonneg j i) (sq_nonneg _)
    have hSq0 : 0 ≤ S_q := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ hxi_nonneg j i) (sq_nonneg _)
    have hNp : mptPrecondNorm K xi p ^ 2 = D_p + S_p := by
      rw [sq_mptPrecondNorm hK hxi_nonneg p, mptPrecondNormSq_apply, Finset.sum_add_distrib]
    have hNq : mptPrecondNorm K xi q ^ 2 = D_q + S_q := by
      rw [sq_mptPrecondNorm hK hxi_nonneg q, mptPrecondNormSq_apply, Finset.sum_add_distrib]
    have hsq_le : (Real.sqrt D_p * Real.sqrt D_q + Real.sqrt S_p * Real.sqrt S_q) ^ 2 ≤
        (mptPrecondNorm K xi p * mptPrecondNorm K xi q) ^ 2 := by
      rw [mul_pow, hNp, hNq]
      nlinarith [sq_nonneg (Real.sqrt D_p * Real.sqrt S_q - Real.sqrt S_p * Real.sqrt D_q),
        Real.sq_sqrt hDp0, Real.sq_sqrt hDq0, Real.sq_sqrt hSp0, Real.sq_sqrt hSq0]
    exact (abs_le_of_sq_le_sq' hsq_le
      (mul_nonneg (mptPrecondNorm_nonneg K xi p) (mptPrecondNorm_nonneg K xi q))).2
  have hprod_S : Real.sqrt S_p * Real.sqrt S_q ≤ mptPrecondNorm K xi p * mptPrecondNorm K xi q :=
    mul_le_mul hSp_le hSq_le (Real.sqrt_nonneg _) (mptPrecondNorm_nonneg K xi p)
  calc |mptForm K xi p q|
      = |mptDiffusionForm K p q + mptExchangeForm xi p q| := by rw [mptForm_apply]
    _ ≤ |mptDiffusionForm K p q| + |mptExchangeForm xi p q| := abs_add_le _ _
    _ ≤ Real.sqrt D_p * Real.sqrt D_q + 2 * (Real.sqrt S_p * Real.sqrt S_q) :=
        add_le_add hdiff_abs hexch_abs
    _ = (Real.sqrt D_p * Real.sqrt D_q + Real.sqrt S_p * Real.sqrt S_q) +
          Real.sqrt S_p * Real.sqrt S_q := by ring
    _ ≤ 2 * mptPrecondNorm K xi p * mptPrecondNorm K xi q := by linarith

/-- Continuity of `mptForm` in the preconditioner norm with constant `\beta = J + 1` for
`[NeZero J]`: `|a(p, q)| \le (J + 1) \|p\|_{\mathcal{B}} \|q\|_{\mathcal{B}}`. -/
theorem abs_mptForm_le_card_add_one_mul_mptPrecondNorm [NeZero J]
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 ≤ K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (p q : H10Vec mu Omega J) :
    |mptForm K xi p q| ≤ ((J : ℝ) + 1) * mptPrecondNorm K xi p * mptPrecondNorm K xi q := by
  have h1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne J)
  have hprod : 0 ≤ mptPrecondNorm K xi p * mptPrecondNorm K xi q :=
    mul_nonneg (mptPrecondNorm_nonneg K xi p) (mptPrecondNorm_nonneg K xi q)
  exact (abs_mptForm_le_two_mul_mptPrecondNorm hK hxi_symm hxi_nonneg p q).trans (by nlinarith)

/-- One-sided continuity bound `a(p, q) \le (J + 1) \|p\|_{\mathcal{B}} \|q\|_{\mathcal{B}}`. -/
theorem mptForm_le_card_add_one_mul_mptPrecondNorm [NeZero J]
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 ≤ K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (p q : H10Vec mu Omega J) :
    mptForm K xi p q ≤ ((J : ℝ) + 1) * mptPrecondNorm K xi p * mptPrecondNorm K xi q :=
  (le_abs_self _).trans (abs_mptForm_le_card_add_one_mul_mptPrecondNorm hK hxi_symm hxi_nonneg p q)

/-! ### Lax--Milgram Coercivity and Well-Posedness (General Poincaré) -/

/-- Coercivity (`IsCoercive`) of `mptFormL` on `H10Vec` from any Poincaré bound on `H^1_0(\Omega)`
whenever `K_j > 0` and `\xi` is symmetric nonnegative. -/
theorem isCoercive_mptFormL_of_poincare {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {P : ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖) :
    IsCoercive (mptFormL (mu := mu) (Omega := Omega) K xi) := by
  have hxi0 : ∀ j i : Fin J, (0 : ℝ) ≤ (0 : Fin J → Fin J → ℝ) j i := fun _ _ ↦ le_rfl
  obtain ⟨c, hc_pos, hlower⟩ := mul_norm_sq_le_mptPrecondNormSq_of_poincare hK hxi0 hP
  refine ⟨c, hc_pos, fun p ↦ ?_⟩
  rw [mptFormL_apply]
  have hdiff_eq : mptPrecondNormSq K 0 p = mptDiffusionForm K p p := by
    rw [mptDiffusionForm_self]
    simp [mptPrecondNormSq_apply]
  calc c * ‖p‖ * ‖p‖ = c * ‖p‖ ^ 2 := by ring
    _ ≤ mptDiffusionForm K p p := hdiff_eq ▸ hlower p
    _ ≤ mptForm K xi p p := mptDiffusionForm_self_le_mptForm_self K hxi_symm hxi_nonneg p

/-- Coercivity (`IsCoercive`) of the preconditioner form `mptPrecondFormL` on `H10Vec` from any
Poincaré bound whenever `K_j > 0` and `\xi \ge 0`. -/
theorem isCoercive_mptPrecondFormL_of_poincare {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ} {P : ℝ}
    (hK : ∀ j, 0 < K j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hP : ∀ u : W1p0 mu Omega 2,
      ‖W1p.value (u : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (u : W1p mu Omega 2)‖) :
    IsCoercive (mptPrecondFormL (mu := mu) (Omega := Omega) K xi) := by
  obtain ⟨c, hc_pos, hlower⟩ := mul_norm_sq_le_mptPrecondNormSq_of_poincare hK hxi_nonneg hP
  refine ⟨c, hc_pos, fun p ↦ ?_⟩
  rw [mptPrecondFormL_apply, ← mptPrecondNormSq_def]
  calc c * ‖p‖ * ‖p‖ = c * ‖p‖ ^ 2 := by ring
    _ ≤ mptPrecondNormSq K xi p := hlower p

end BilinearForms

/-! ### Euclidean Space Link to `energyFormH1`, Strong-to-Weak Link, and Specializations -/

section EuclideanGeneral

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {J : ℕ}

/-- Identification of `mptDiffusionForm` on `EuclideanSpace ℝ ι` with the weighted sum of single-
compartment Laplacian energy forms `TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0`. -/
theorem mptDiffusionForm_eq_sum_energyFormH1 [DecidableEq ι]
    (K : Fin J → ℝ) (p q : H10Vec mu Omega J) :
    mptDiffusionForm K p q =
      ∑ j : Fin J, K j * PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (p j : W1p mu Omega 2) (q j : W1p mu Omega 2) := by
  simp only [mptDiffusionForm_apply, PDE.energyFormH1_one_zero_zero_eq_inner]

/-- Strong-to-weak Green's identity link for `C^2` compartment pressures: if each `p_j` agrees a.e.
on `\Omega` with a `C^2` function `w_j` whose Laplacian lies in `L^2(\Omega)`, then
`k(p, q) = \sum_j \int_\Omega (-K_j \Delta w_j) q_j`. -/
theorem mptDiffusionForm_eq_sum_setIntegral_neg_laplacian (K : Fin J → ℝ)
    (p q : H10Vec mu Omega J) {w : Fin J → EuclideanSpace ℝ ι → ℝ}
    (hw : ∀ j, ContDiffOn ℝ 2 (w j) Omega)
    (hpw : ∀ j, W1p.value (p j : W1p mu Omega 2) =ᵐ[mu.restrict Omega] w j)
    (hΔ : ∀ j, MemLp (Δ (w j)) 2 (mu.restrict Omega)) :
    mptDiffusionForm K p q =
      ∑ j : Fin J, ∫ x in Omega,
        (-K j * Δ (w j) x) * W1p.value (q j : W1p mu Omega 2) x ∂mu := by
  classical
  rw [mptDiffusionForm_eq_sum_energyFormH1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul (hw j) (hpw j) (hΔ j) (q j),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Repaired operator identity for the coupled MPT form `a(p, q)` on `C^2` pressures:
`a(p, q)` equals `\sum_j \int_\Omega (-K_j \Delta w_j) q_j + e(p, q)`. -/
theorem mptForm_eq_sum_setIntegral_neg_laplacian_add_exchange (K : Fin J → ℝ)
    (xi : Fin J → Fin J → ℝ) (p q : H10Vec mu Omega J)
    {w : Fin J → EuclideanSpace ℝ ι → ℝ}
    (hw : ∀ j, ContDiffOn ℝ 2 (w j) Omega)
    (hpw : ∀ j, W1p.value (p j : W1p mu Omega 2) =ᵐ[mu.restrict Omega] w j)
    (hΔ : ∀ j, MemLp (Δ (w j)) 2 (mu.restrict Omega)) :
    mptForm K xi p q =
      (∑ j : Fin J, ∫ x in Omega,
        (-K j * Δ (w j) x) * W1p.value (q j : W1p mu Omega 2) x ∂mu) +
      mptExchangeForm xi p q := by
  rw [mptForm_apply, mptDiffusionForm_eq_sum_setIntegral_neg_laplacian K p q hw hpw hΔ]

end EuclideanGeneral

section BallAndSlab

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {J : ℕ}

/-- Explicit ball-domain coercivity of `mptForm` with respect to `mptPrecondNormSq` (`P = 2 R`):
for `\Omega \subseteq B(z, R)` with `R > 0`, `[NeZero J]`, `K_j > 0`, symmetric `\xi \ge 0` with
`\xi_j > 0`, coercivity holds with `C_\Omega = (2 R)^{-2}`. -/
theorem mptPrecondNormSq_coercivity_of_subset_ball [NeZero J]
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hxi_pos : ∀ j : Fin J, 0 < ∑ i : Fin J, xi j i)
    (p : H10Vec volume Omega J) :
    let COmega := (2 * R)⁻¹ ^ 2
    let alpha := (1 / 2 : ℝ) * min 1
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ COmega * K j / ∑ i : Fin J, xi j i)
    0 < alpha ∧
      alpha * mptPrecondNormSq K xi p ≤ mptDiffusionForm K p p ∧
      alpha * mptPrecondNormSq K xi p ≤ mptForm K xi p p :=
  mptPrecondNormSq_coercivity_explicit hK hxi_symm hxi_nonneg hxi_pos (by positivity)
    (fun u ↦ W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)) p

/-- Explicit slab-domain coercivity of `mptForm` with respect to `mptPrecondNormSq` (`P = b - a`):
for `\Omega \subseteq \{x \mid x_i \in [a, b]\}` with `a < b`, `[NeZero J]`, `K_j > 0`, symmetric
`\xi \ge 0` with `\xi_j > 0`, coercivity holds with `C_\Omega = (b - a)^{-2}`. -/
theorem mptPrecondNormSq_coercivity_of_subset_slab [NeZero J]
    {i : Fin (n + 1)} {a b : ℝ} (hab : a < b)
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (hxi_pos : ∀ j : Fin J, 0 < ∑ i : Fin J, xi j i)
    (p : H10Vec volume Omega J) :
    let COmega := (b - a)⁻¹ ^ 2
    let alpha := (1 / 2 : ℝ) * min 1
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ COmega * K j / ∑ i : Fin J, xi j i)
    0 < alpha ∧
      alpha * mptPrecondNormSq K xi p ≤ mptDiffusionForm K p p ∧
      alpha * mptPrecondNormSq K xi p ≤ mptForm K xi p p :=
  mptPrecondNormSq_coercivity_explicit hK hxi_symm hxi_nonneg hxi_pos (sub_pos.mpr hab)
    (fun u ↦ W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)) p

/-- Coercivity (`IsCoercive`) of `mptFormL` on `H10Vec` when `\Omega \subseteq B(z, R)`. -/
theorem isCoercive_mptFormL_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i) :
    IsCoercive (mptFormL (mu := volume) (Omega := Omega) K xi) :=
  isCoercive_mptFormL_of_poincare hK hxi_symm hxi_nonneg fun u ↦
    W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (hball.trans (Metric.ball_subset_ball (le_max_left R 0)))
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)

/-- Coercivity (`IsCoercive`) of `mptFormL` on `H10Vec` when `\Omega` lies in a slab `[a, b]`. -/
theorem isCoercive_mptFormL_of_subset_slab
    {i : Fin (n + 1)} {a b : ℝ}
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i) :
    IsCoercive (mptFormL (mu := volume) (Omega := Omega) K xi) :=
  isCoercive_mptFormL_of_poincare hK hxi_symm hxi_nonneg fun u ↦
    W1p.norm_value_le_mul_norm_gradient_of_subset_slab
      (fun x hx ↦ Icc_subset_Icc_right (le_max_right a b) (hslab x hx))
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)

/-- Lax--Milgram existence and uniqueness of the MPT weak solution on a ball-contained domain. -/
theorem existsUnique_isMPTWeakSolution_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (g : Fin J → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! p : H10Vec volume Omega J, IsMPTWeakSolution K xi g p := by
  have hcoer := isCoercive_mptFormL_of_subset_ball hball hK hxi_symm hxi_nonneg
  simpa only [isMPTWeakSolution_iff, ← mptFormL_apply] using
    hcoer.existsUnique_forall_eq (mptForcing g)

/-- Lax--Milgram existence and uniqueness of the MPT weak solution on a slab-contained domain. -/
theorem existsUnique_isMPTWeakSolution_of_subset_slab
    {i : Fin (n + 1)} {a b : ℝ}
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 < K j) (hxi_symm : ∀ j i, xi j i = xi i j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (g : Fin J → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! p : H10Vec volume Omega J, IsMPTWeakSolution K xi g p := by
  have hcoer := isCoercive_mptFormL_of_subset_slab hslab hK hxi_symm hxi_nonneg
  simpa only [isMPTWeakSolution_iff, ← mptFormL_apply] using
    hcoer.existsUnique_forall_eq (mptForcing g)

/-- Lax--Milgram invertibility (unique solvability) of the block-diagonal preconditioner equation
`(\mathcal{B} p, q) = \ell(q)` on a ball-contained domain for any `K_j > 0` and `\xi \ge 0`. -/
theorem existsUnique_isMPTPrecond_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 < K j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (ℓ : StrongDual ℝ (H10Vec volume Omega J)) :
    ∃! p : H10Vec volume Omega J, ∀ q : H10Vec volume Omega J, mptPrecondForm K xi p q = ℓ q := by
  have hcoer : IsCoercive (mptPrecondFormL (mu := volume) (Omega := Omega) K xi) :=
    isCoercive_mptPrecondFormL_of_poincare hK hxi_nonneg fun u ↦
      W1p.norm_value_le_mul_norm_gradient_of_subset_ball
        (hball.trans (Metric.ball_subset_ball (le_max_left R 0)))
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)
  simpa only [← mptPrecondFormL_apply] using hcoer.existsUnique_forall_eq ℓ

/-- Lax--Milgram invertibility of the block-diagonal preconditioner equation on a slab-contained
domain for any `K_j > 0` and `\xi \ge 0`. -/
theorem existsUnique_isMPTPrecond_of_subset_slab
    {i : Fin (n + 1)} {a b : ℝ}
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {K : Fin J → ℝ} {xi : Fin J → Fin J → ℝ}
    (hK : ∀ j, 0 < K j) (hxi_nonneg : ∀ j i, 0 ≤ xi j i)
    (ℓ : StrongDual ℝ (H10Vec volume Omega J)) :
    ∃! p : H10Vec volume Omega J, ∀ q : H10Vec volume Omega J, mptPrecondForm K xi p q = ℓ q := by
  have hcoer : IsCoercive (mptPrecondFormL (mu := volume) (Omega := Omega) K xi) :=
    isCoercive_mptPrecondFormL_of_poincare hK hxi_nonneg fun u ↦
      W1p.norm_value_le_mul_norm_gradient_of_subset_slab
        (fun x hx ↦ Icc_subset_Icc_right (le_max_right a b) (hslab x hx))
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)
  simpa only [← mptPrecondFormL_apply] using hcoer.existsUnique_forall_eq ℓ

/-! ### Diffusion-Block Sign Discrepancy Counterexample (Unnumbered Display After Eq. (3)) -/

/-- Counterexample to an un-negated diagonal diffusion block
`\mathrm{diag}(K_1 \Delta, K_2 \Delta)`: on any nonempty open domain
`\Omega \subseteq \mathbb{R}^{n+1}`, with `J = 2` networks and `K = ![1, 1]`, there exists a smooth
compactly supported test field `\varphi` whose `H^1_0(\Omega)` embedding `p` satisfies
`\sum_j K_j \int_\Omega \Delta(\varphi_j) \varphi_j < 0 < k(p, p)`, whereas `-K_j \Delta`
reproduces `mptDiffusionForm K p p` exactly. -/
theorem erratum_mptDiffusionBlock_missing_neg_sign
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    let K : Fin 2 → ℝ := ![1, 1]
    ∃ (φ : Fin 2 → 𝓓(Omega, ℝ)),
      let p : H10Vec volume Omega 2 := WithLp.toLp 2 fun j ↦
        ⟨W1p.ofTestFunctionₗ volume Omega 2 (φ j),
          W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ j)⟩
      (∑ j : Fin 2, K j * ∫ x in Omega, Δ (φ j : _ → ℝ) x * (φ j x) ∂volume) < 0 ∧
      0 < mptDiffusionForm K p p ∧
      (∑ j : Fin 2, K j * ∫ x in Omega, (-Δ (φ j : _ → ℝ) x) * (φ j x) ∂volume) =
        mptDiffusionForm K p p := by
  intro K
  obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀
  have hmem_ball : Metric.ball x₀ r ∈ 𝓝 x₀ :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)
  obtain ⟨g, hgs, hgc, hg, -, hgx₀⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hmem_ball
  let ψ : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs.trans hball⟩
  let φ : Fin 2 → 𝓓(Omega, ℝ) := fun _ ↦ ψ
  refine ⟨φ, ?_⟩
  intro p
  have hψ_val_ne : W1p.value (W1p.ofTestFunctionₗ volume Omega 2 ψ) ≠ 0 := by
    rw [W1p.value_ofTestFunctionₗ]
    intro hzero
    have hzeroTest : testFunctionLp (mu := volume) (Omega := Omega) 2 (0 : 𝓓(Omega, ℝ)) = 0 := by
      apply Lp.ext
      exact EventuallyEq.trans
        (testFunctionLp_apply_ae (mu := volume) 2 (0 : 𝓓(Omega, ℝ)))
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))).symm
    have hψ0 : ψ = 0 := testFunctionLp_injective 2 (hzero.trans hzeroTest.symm)
    have hg0 : g x₀ = 0 := by
      have := congrArg (fun q : 𝓓(Omega, ℝ) ↦ q x₀) hψ0
      simpa [ψ] using this
    linarith
  have hgrad_pos : 0 < ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ)‖ := by
    by_contra hle
    push Not at hle
    have hgrad0 : ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ)‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    let ψB : 𝓓(B, ℝ) := ⟨g, hg, hgc, hgs⟩
    have hpoincB := W1p.norm_value_le_mul_norm_gradient_of_subset_ball (Omega := B) (p := 2)
      (Subset.rfl : (B : Set _) ⊆ Metric.ball x₀ r) (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψB)
    have hval_eq : ‖W1p.value (W1p.ofTestFunctionₗ volume Omega 2 ψ)‖ =
        ‖W1p.value (W1p.ofTestFunctionₗ volume B 2 ψB)‖ := by
      rw [W1p.value_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ, Lp.norm_def, Lp.norm_def,
        ← Lp.eNorm_def, ← Lp.eNorm_def, enorm_testFunctionLp_eq_eLpNorm,
        enorm_testFunctionLp_eq_eLpNorm]
      rfl
    have hgrad_eq : ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ)‖ =
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume B 2 ψB)‖ := by
      rw [W1p.gradient_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ, Lp.norm_def, Lp.norm_def,
        ← Lp.eNorm_def, ← Lp.eNorm_def, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv,
        enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
      rfl
    rw [← hval_eq, ← hgrad_eq, hgrad0, mul_zero] at hpoincB
    exact hψ_val_ne (norm_le_zero_iff.mp hpoincB)
  have hp_grad : ∀ j : Fin 2,
      W1p.gradient (p j : W1p volume Omega 2) =
        W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ) := fun _ ↦
    congrArg W1p.gradient (Subtype.coe_mk _ _)
  have hK_pos : ∀ j : Fin 2, 0 < K j := fun j ↦ by
    fin_cases j <;> simp [K]
  have hdiff_pos : 0 < mptDiffusionForm K p p := by
    rw [mptDiffusionForm_self]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    rw [hp_grad j]
    exact mul_pos (hK_pos j) (sq_pos_of_pos hgrad_pos)
  have hψ2 : ContDiff ℝ 2 (ψ : _ → ℝ) := ψ.contDiff.of_le (by simp)
  have hΔ_memLp : MemLp (Δ (ψ : _ → ℝ)) 2 (volume.restrict Omega) :=
    (hψ2.continuous_laplacian.memLp_of_hasCompactSupport
      ψ.hasCompactSupport.laplacian).mono_measure Measure.restrict_le_self
  have hp_val_ae : ∀ j : Fin 2,
      W1p.value (p j : W1p volume Omega 2) =ᵐ[volume.restrict Omega] (φ j : _ → ℝ) := fun j ↦ by
    have hpj : (p j : W1p volume Omega 2) = W1p.ofTestFunctionₗ volume Omega 2 (φ j) :=
      Subtype.coe_mk _ _
    rw [hpj]
    exact W1p.value_ofTestFunctionₗ_ae (p := 2) (φ j)
  have hrepair : (∑ j : Fin 2, K j * ∫ x in Omega, (-Δ (φ j : _ → ℝ) x) * (φ j x) ∂volume) =
      mptDiffusionForm K p p := by
    rw [mptDiffusionForm_eq_sum_setIntegral_neg_laplacian K p p
      (w := fun j ↦ (φ j : _ → ℝ)) (fun _ ↦ hψ2.contDiffOn) hp_val_ae (fun _ ↦ hΔ_memLp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint_eq : (∫ x in Omega, (-K j * Δ (φ j : _ → ℝ) x) *
          W1p.value (p j : W1p volume Omega 2) x ∂volume) =
        ∫ x in Omega, K j * ((-Δ (φ j : _ → ℝ) x) * (φ j x)) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hp_val_ae j] with x hx
      rw [hx]; ring
    rw [hint_eq, integral_const_mul]
  have hunneg : (∑ j : Fin 2, K j * ∫ x in Omega, Δ (φ j : _ → ℝ) x * (φ j x) ∂volume) =
      -mptDiffusionForm K p p := by
    rw [← hrepair, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : (fun x ↦ (-Δ (φ j : _ → ℝ) x) * (φ j x)) =
        fun x ↦ -(Δ (φ j : _ → ℝ) x * (φ j x)) := funext fun x ↦ by ring
    rw [hcongr, integral_neg]; ring
  exact ⟨by linarith, hdiff_pos, hrepair⟩

end BallAndSlab

end Papers.arxiv_2003_09633
