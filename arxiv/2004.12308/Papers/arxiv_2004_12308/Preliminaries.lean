module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenzhen Lu, Yongguang Yu, YangQuan Chen,
   Guojian Ren, Conghui Xu, Shuhui Wang, Zhe Yin, "A fractional-order SEIHDR model for COVID-19
   with inter-city networked coupling effects", arXiv:2004.12308 (v1),
   https://arxiv.org/abs/2004.12308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.FractionalCalculus.CaputoVolterra
public import PaperLib.Analysis.FractionalCalculus.MatignonStability
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2004_12308.Model

import PaperLib.Analysis.FractionalCalculus.CaputoODE
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fractional Calculus Preliminaries and Nonautonomous Volterra–Caputo Well-Posedness

Formalizes the fractional calculus preliminaries, solution concepts, existence and uniqueness
theorems for nonautonomous Volterra–Caputo equations, and stability criteria corresponding to
Section 2.1 of Lu et al. (`arXiv:2004.12308v1`).

## Main declarations

- `Papers.arxiv_2004_12308.gamma_eq_integral`: Euler Gamma integral representation.
- `Papers.arxiv_2004_12308.caputoDerivOrder_succ_eq`,
  `Papers.arxiv_2004_12308.caputoDeriv_eq_integral`,
  `Papers.arxiv_2004_12308.not_def_2_2_literal_eq_caputoDeriv`: canonical Caputo fractional
  derivative representation and counterexample refuting the misprinted literal integral formula.
- `Papers.arxiv_2004_12308.tendsto_caputoDerivOrder_nhdsLT`,
  `Papers.arxiv_2004_12308.tendsto_caputoDeriv_nhdsLT_one`,
  `Papers.arxiv_2004_12308.not_integrableOn_caputoKernel_at_eq`,
  `Papers.arxiv_2004_12308.not_integrableOn_caputoKernel_pow_at_eq`: left-sided integer-order
  limit recovery and boundary kernel non-integrability obstruction.
- `Papers.arxiv_2004_12308.IsEquilibriumPoint`,
  `Papers.arxiv_2004_12308.caputoDeriv_const_eq_zero_of_isEquilibriumPoint`,
  `Papers.arxiv_2004_12308.isEquilibriumPoint_diseaseFreeEquilibrium`: equilibrium point predicate
  and verification for the disease-free manifold.
- `Papers.arxiv_2004_12308.IsNonautonomousVolterraSolOn`,
  `Papers.arxiv_2004_12308.IsNonautonomousCaputoSolOn`,
  `Papers.arxiv_2004_12308.isNonautonomousCaputoSolOn_Icc_iff_isNonautonomousVolterraSolOn`,
  `Papers.arxiv_2004_12308.isNonautonomousCaputoSolOn_Ici_iff_isNonautonomousVolterraSolOn`,
  `Papers.arxiv_2004_12308.existsUnique_globalNonautonomousVolterra_Icc`,
  `Papers.arxiv_2004_12308.existsUnique_globalNonautonomousCaputo_Icc`,
  `Papers.arxiv_2004_12308.existsUnique_localNonautonomousVolterra_Icc`,
  `Papers.arxiv_2004_12308.existsUnique_localNonautonomousCaputo_Icc`,
  `Papers.arxiv_2004_12308.not_exists_global_of_local_lipschitz_blowup`: nonautonomous
  Volterra and pointwise Caputo existence and uniqueness under global and local Lipschitz
  assumptions, their exact equivalence for $0 < \alpha < 1$, and a finite-time blowup
  counterexample showing local Lipschitz continuity alone does not yield global existence.
- `Papers.arxiv_2004_12308.linear_caputo_asymptotic_stability`,
  `Papers.arxiv_2004_12308.linear_ode_asymptotic_stability`,
  `Papers.arxiv_2004_12308.exists_nondecaying_sol_of_nonneg_eigenvector`,
  `Papers.arxiv_2004_12308.not_lemma_2_2_nonlinear_iff_at_zero_eigenvalue`: Matignon and
  Hurwitz linear stability theorems and complete nonlinear non-hyperbolic counterexample.

## Source correspondence

* `ND_luzhenzhen-submitted_version.tex` (`arXiv:2004.12308v1`):
  - Section 2.1, Definition 2.1 (lines 148–149): `gamma_eq_integral`.
  - Section 2.1, Definition 2.2 (lines 151–155): `caputoDerivOrder_succ_eq`,
    `caputoDeriv_eq_integral`, `not_def_2_2_literal_eq_caputoDeriv`.
  - Section 2.1, Remark 2.1 (line 157): `tendsto_caputoDerivOrder_nhdsLT`,
    `tendsto_caputoDeriv_nhdsLT_one`, `not_integrableOn_caputoKernel_at_eq`,
    `not_integrableOn_caputoKernel_pow_at_eq`.
  - Section 2.1, Definition 2.3 (lines 159–161): `IsEquilibriumPoint`,
    `caputoDeriv_const_eq_zero_of_isEquilibriumPoint`, `isEquilibriumPoint_diseaseFreeEquilibrium`.
  - Section 2.1, Lemma 2.1 (lines 163–165): `IsNonautonomousVolterraSolOn`,
    `IsNonautonomousCaputoSolOn`, `existsUnique_globalNonautonomousVolterra_Icc`,
    `existsUnique_globalNonautonomousCaputo_Icc`, `existsUnique_localNonautonomousVolterra_Icc`,
    `existsUnique_localNonautonomousCaputo_Icc`, `not_exists_global_of_local_lipschitz_blowup`.
  - Section 2.1, Lemma 2.2 (lines 167–172): `linear_caputo_asymptotic_stability`,
    `linear_ode_asymptotic_stability`, `exists_nondecaying_sol_of_nonneg_eigenvector`,
    `not_lemma_2_2_nonlinear_iff_at_zero_eigenvalue`.
-/

public section

namespace Papers.arxiv_2004_12308

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Matrix NNReal Topology

noncomputable section

/-! ### Gamma Function and Caputo Fractional Derivative -/

/-- Euler Gamma integral representation $\Gamma(\alpha) = \int_0^\infty x^{\alpha - 1} e^{-x}\,
\mathrm{d}x$ for $\alpha > 0$. -/
theorem gamma_eq_integral {α : ℝ} (hα : 0 < α) :
    Real.Gamma α = ∫ x in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-x) := by
  rw [Real.Gamma_eq_integral hα]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _

/-- Integral representation of the higher-order Caputo fractional derivative of ceiling order
$n + 1$:
$({}^C D_{t_0^+}^{n + 1, \alpha} f)(t) =
\frac{1}{\Gamma(n + 1 - \alpha)} \int_{t_0}^t (t - s)^{n - \alpha} f^{(n + 1)}(s)\,\mathrm{d}s$.
-/
theorem caputoDerivOrder_succ_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (α t₀ t : ℝ) (f : ℝ → E) :
    caputoDerivOrder (n + 1) α t₀ f t =
      (1 / Real.Gamma ((n : ℝ) + 1 - α)) •
        ∫ s in Ioo t₀ t, (t - s) ^ ((n : ℝ) - α) • iteratedDeriv (n + 1) f s := by
  rw [caputoDerivOrder_def, riemannLiouvilleIntegral_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hcast : ((n + 1 : ℕ) : ℝ) - α = (n : ℝ) + 1 - α := by push_cast; ring
  have hexp : (n : ℝ) + 1 - α - 1 = (n : ℝ) - α := by ring
  rw [hcast, hexp, smul_smul, div_eq_inv_mul, one_div]

/-- Integral representation of the order-one Caputo fractional derivative:
$({}^C D_{t_0^+}^\alpha f)(t) =
\frac{1}{\Gamma(1 - \alpha)} \int_{t_0}^t (t - s)^{-\alpha} f'(s)\,\mathrm{d}s$. -/
theorem caputoDeriv_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α t₀ t : ℝ) (f : ℝ → E) :
    caputoDeriv α t₀ f t =
      (1 / Real.Gamma (1 - α)) • ∫ s in Ioo t₀ t, (t - s) ^ (-α) • deriv f s := by
  simpa [caputoDerivOrder_one, iteratedDeriv_one] using caputoDerivOrder_succ_eq 0 α t₀ t f

/-- Counterexample refuting the literal Caputo derivative formula printed in the source:
for $n = 1$, $\alpha = 3 / 2$, $t_0 = 0$, $t = 1$, and $f(s) = (1 - s)^2$, the literal integrand
$f'(s) / (1 - s)^{\alpha + n - 1}$ is integrable on $(0, 1)$, yet
$\frac{1}{\Gamma(1 - \alpha)} \int_0^1 f'(s) (1 - s)^{-(\alpha + n - 1)}\,\mathrm{d}s
= 2 / \Gamma(1/2) \neq 4 / \Gamma(1/2) = ({}^C D_{0^+}^{2, 3/2} f)(1)$. -/
theorem not_def_2_2_literal_eq_caputoDeriv :
    ¬ ∀ (n : ℕ) (α t₀ t : ℝ) (f : ℝ → ℝ),
      1 ≤ n → (n : ℝ) < α → α < (n : ℝ) + 1 → 0 ≤ t₀ → t₀ < t → ContDiff ℝ ∞ f →
        caputoDerivOrder (n + 1) α t₀ f t =
          (1 / Real.Gamma (1 - α)) *
            ∫ s in Ioo t₀ t, iteratedDeriv n f s / (t - s) ^ (α + (n : ℝ) - 1) := by
  intro h
  let f : ℝ → ℝ := fun s ↦ (1 - s) ^ 2
  have hf_cd : ContDiff ℝ ∞ f := (contDiff_const.sub contDiff_id).pow 2
  have hspec := h 1 (3 / 2) 0 1 f le_rfl (by norm_num) (by norm_num) le_rfl zero_lt_one hf_cd
  have hf_deriv : ∀ s : ℝ, deriv f s = -2 * (1 - s) := fun s ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) ((2 : ℝ) * (1 - s) ^ 1 * (-1)) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
      simpa using h1.fun_pow 2
    rw [hd.deriv]
    ring
  have hf_deriv2 : ∀ s : ℝ, iteratedDeriv 2 f s = 2 := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv f = fun x : ℝ ↦ -2 * (1 - x) := funext hf_deriv
    rw [heq]
    have hd : HasDerivAt (fun x : ℝ ↦ -2 * (1 - x)) 2 s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
      simpa using (h1.const_mul (-2 : ℝ))
    exact hd.deriv
  have hG_half_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG_neg_half : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.Gamma (1 / 2) := by
    have hadd := Real.Gamma_add_one (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num] at hadd
    linarith
  have hlhs : caputoDerivOrder (1 + 1) (3 / 2) 0 f 1 = 4 / Real.Gamma (1 / 2) := by
    rw [show (1 + 1 : ℕ) = 2 by rfl, caputoDerivOrder_def]
    have hcongr : riemannLiouvilleIntegral ((2 : ℕ) - (3 / 2 : ℝ)) 0 (iteratedDeriv 2 f) 1 =
        riemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ (2 : ℝ)) 1 := by
      rw [show ((2 : ℕ) : ℝ) - (3 / 2 : ℝ) = 1 / 2 by norm_num]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ hf_deriv2 s
    rw [hcongr, riemannLiouvilleIntegral_const (by norm_num) zero_le_one (2 : ℝ),
      sub_zero, Real.one_rpow, smul_eq_mul,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    field_simp [hG_half_pos.ne']
    norm_num
  have hint_val : (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (-(1 / 2 : ℝ))) = 2 := by
    have hrpow : riemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) 1 =
        1 ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1) * 1 := by
      simpa using riemannLiouvilleIntegral_const (by norm_num) zero_le_one (1 : ℝ)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-(1 / 2 : ℝ))) 1, sub_zero, sub_self,
      integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hrhs : (1 / Real.Gamma (1 - 3 / 2)) *
      ∫ s in Ioo (0 : ℝ) 1, iteratedDeriv 1 f s / (1 - s) ^ (3 / 2 + ((1 : ℕ) : ℝ) - 1) =
      2 / Real.Gamma (1 / 2) := by
    have hcongr : (∫ s in Ioo (0 : ℝ) 1,
        iteratedDeriv 1 f s / (1 - s) ^ (3 / 2 + ((1 : ℕ) : ℝ) - 1)) =
        ∫ s in Ioo (0 : ℝ) 1, (-2 : ℝ) * (1 - s) ^ (-(1 / 2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      rw [iteratedDeriv_one, hf_deriv s, Nat.cast_one,
        show (3 / 2 : ℝ) + 1 - 1 = 1 + 1 / 2 by norm_num,
        Real.rpow_add h1s, Real.rpow_one, Real.rpow_neg h1s.le]
      field_simp [h1s.ne']
    rw [hcongr, integral_const_mul, hint_val, show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num,
      hG_neg_half]
    field_simp [hG_half_pos.ne']
  rw [hlhs, hrhs] at hspec
  have hlt : 2 / Real.Gamma (1 / 2) < 4 / Real.Gamma (1 / 2) :=
    div_lt_div_of_pos_right (by norm_num) hG_half_pos
  linarith

/-! ### Left-Sided Order Limit and Boundary Evaluation Obstruction -/

/-- Left-sided limit recovery $\lim_{\gamma \to m^-} ({}^C D_{a^+}^{m, \gamma} f)(x) =
f^{(m)}(x)$ for $a < x$ and $f^{(m)}$ continuous on $[a, x]$. -/
theorem tendsto_caputoDerivOrder_nhdsLT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} {a x : ℝ} {f : ℝ → E} (hax : a < x)
    (hf : ContinuousOn (iteratedDeriv m f) (Icc a x)) :
    Tendsto (fun γ ↦ caputoDerivOrder m γ a f x) (𝓝[<] (m : ℝ)) (𝓝 (iteratedDeriv m f x)) :=
  MeasureTheory.tendsto_caputoDerivOrder_nhdsLT hax hf

/-- Order-one left-sided limit recovery $\lim_{\gamma \to 1^-} ({}^C D_{a^+}^\gamma f)(x) =
f'(x)$ for $a < x$ and $f'$ continuous on $[a, x]$. -/
theorem tendsto_caputoDeriv_nhdsLT_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a x : ℝ} {f : ℝ → E} (hax : a < x)
    (hf : ContinuousOn (deriv f) (Icc a x)) :
    Tendsto (fun γ ↦ caputoDeriv γ a f x) (𝓝[<] (1 : ℝ)) (𝓝 (deriv f x)) :=
  MeasureTheory.tendsto_caputoDeriv_nhdsLT_one hax hf

/-- Non-integrability of the boundary Caputo kernel $s \mapsto g(s) / (x - s)$ on $(a, x)$
whenever $a < x$, $g$ is continuous on $[a, x]$, and $g(x) \neq 0$, showing why integer-order
recovery holds via the left-sided limit $\gamma \to m^-$ rather than direct kernel integration. -/
theorem not_integrableOn_caputoKernel_at_eq {a x : ℝ} {g : ℝ → ℝ} (hax : a < x)
    (hg : ContinuousOn g (Icc a x)) (hgx : g x ≠ 0) :
    ¬ IntegrableOn (fun s ↦ g s / (x - s)) (Ioo a x) :=
  MeasureTheory.not_integrableOn_caputoKernel_at_eq hax hg hgx

/-- At the integer boundary $\gamma = m$, the monomial $s \mapsto s^m$ has non-integrable
boundary Caputo kernel $s \mapsto (s^m)^{(m)} / (x - s)$ on $(a, x)$ for every $a < x$. -/
theorem not_integrableOn_caputoKernel_pow_at_eq (m : ℕ) {a x : ℝ} (hax : a < x) :
    ¬ IntegrableOn (fun s ↦ iteratedDeriv m (fun t : ℝ ↦ t ^ m) s / (x - s)) (Ioo a x) :=
  MeasureTheory.not_integrableOn_caputoKernel_pow_at_eq hax

/-! ### Equilibrium Points and Disease-Free Manifold -/

/-- Constant $x^*$ is an equilibrium point of $f(t, x)$ from initial time $t_0$ if
$f(t, x^*) = 0$ for all $t \ge t_0$. -/
def IsEquilibriumPoint {E : Type*} [Zero E] (f : ℝ → E → E) (t₀ : ℝ) (xStar : E) : Prop :=
  ∀ t ≥ t₀, f t xStar = 0

/-- Definitional unfolding of `IsEquilibriumPoint`. -/
lemma isEquilibriumPoint_def {E : Type*} [Zero E] (f : ℝ → E → E) (t₀ : ℝ) (xStar : E) :
    IsEquilibriumPoint f t₀ xStar ↔ ∀ t ≥ t₀, f t xStar = 0 := by
  exact Iff.rfl

/-- Characterization of `IsEquilibriumPoint`. -/
@[simp, grind =]
theorem isEquilibriumPoint_iff {E : Type*} [Zero E] {f : ℝ → E → E} {t₀ : ℝ} {xStar : E} :
    IsEquilibriumPoint f t₀ xStar ↔ ∀ t ≥ t₀, f t xStar = 0 := by
  exact Iff.rfl

/-- Every constant trajectory at an equilibrium point satisfies both
$({}^C D_{t_0^+}^\alpha x^*)(t) = 0$ and $({}^C D_{t_0^+}^\alpha x^*)(t) = f(t, x^*)$ for all
$t \ge t_0$. -/
theorem caputoDeriv_const_eq_zero_of_isEquilibriumPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {t₀ : ℝ} {xStar : E} (hx : IsEquilibriumPoint f t₀ xStar)
    (α : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    caputoDeriv α t₀ (fun _ ↦ xStar) t = 0 ∧ caputoDeriv α t₀ (fun _ ↦ xStar) t = f t xStar := by
  have hc : caputoDeriv α t₀ (fun _ ↦ xStar) t = 0 := MeasureTheory.caputoDeriv_const α t₀ xStar t
  exact ⟨hc, hc.trans (hx t ht).symm⟩

/-- Every disease-free state `diseaseFreeEquilibrium S₀` is an equilibrium point of `seihdrRhs p`
for every $t_0 \in \mathbb{R}$. -/
theorem isEquilibriumPoint_diseaseFreeEquilibrium {n : ℕ} (p : SEIHDRParams n) (t₀ : ℝ)
    (S₀ : Fin n → ℝ) :
    IsEquilibriumPoint (seihdrRhs p) t₀ (diseaseFreeEquilibrium S₀) :=
  fun t _ ↦ seihdrRhs_diseaseFreeEquilibrium p t S₀

/-! ### Nonautonomous Volterra–Caputo Solution Predicate and Well-Posedness -/

section VolterraSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve $x : \mathbb{R} \to E$ is a Volterra fractional integral solution of the nonautonomous
initial value problem $({}^C D_{a^+}^\alpha x)(t) = f(t, x(t))$, $x(a) = x_0$, on $I \subseteq
\mathbb{R}$ inside $\Omega \subseteq E$ if $x$ is continuous on $I$, $x(a) = x_0$, $x$ maps $I$
into $\Omega$, and $x(t) = x_0 + (I_{a^+}^\alpha (s \mapsto f(s, x(s))))(t)$ for all $t \in I$ with
$a \le t$. -/
structure IsNonautonomousVolterraSolOn (α a : ℝ) (I : Set ℝ) (Ω : Set E) (f : ℝ → E → E)
    (x₀ : E) (x : ℝ → E) : Prop where
  /-- Continuity of the trajectory on `I`. -/
  continuousOn : ContinuousOn x I
  /-- Initial value at the basepoint `a`. -/
  init : x a = x₀
  /-- State-domain invariance on `I`. -/
  mapsTo : MapsTo x I Ω
  /-- Volterra integral identity at all `t ∈ I` with `a ≤ t`. -/
  volterra_eq : ∀ t ∈ I, a ≤ t → x t = x₀ + riemannLiouvilleIntegral α a (fun s ↦ f s (x s)) t

/-- Definitional unfolding of `IsNonautonomousVolterraSolOn`. -/
theorem isNonautonomousVolterraSolOn_def (α a : ℝ) (I : Set ℝ) (Ω : Set E) (f : ℝ → E → E)
    (x₀ : E) (x : ℝ → E) :
    IsNonautonomousVolterraSolOn α a I Ω f x₀ x ↔
      ContinuousOn x I ∧ x a = x₀ ∧ MapsTo x I Ω ∧
        ∀ t ∈ I, a ≤ t → x t = x₀ + riemannLiouvilleIntegral α a (fun s ↦ f s (x s)) t :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Unfolding characterization of `IsNonautonomousVolterraSolOn`. -/
@[simp, grind =]
theorem isNonautonomousVolterraSolOn_iff {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : ℝ → E → E}
    {x₀ : E} {x : ℝ → E} :
    IsNonautonomousVolterraSolOn α a I Ω f x₀ x ↔
      ContinuousOn x I ∧ x a = x₀ ∧ MapsTo x I Ω ∧
        ∀ t ∈ I, a ≤ t → x t = x₀ + riemannLiouvilleIntegral α a (fun s ↦ f s (x s)) t :=
  isNonautonomousVolterraSolOn_def α a I Ω f x₀ x

/-- Restriction of `IsNonautonomousVolterraSolOn` to a subset $J \subseteq I$. -/
theorem IsNonautonomousVolterraSolOn.mono {α a : ℝ} {I J : Set ℝ} {Ω : Set E} {f : ℝ → E → E}
    {x₀ : E} {x : ℝ → E} (hx : IsNonautonomousVolterraSolOn α a I Ω f x₀ x) (hJI : J ⊆ I) :
    IsNonautonomousVolterraSolOn α a J Ω f x₀ x where
  continuousOn := hx.continuousOn.mono hJI
  init := hx.init
  mapsTo := hx.mapsTo.mono_left hJI
  volterra_eq t htJ hat := hx.volterra_eq t (hJI htJ) hat

/-- Enlarging the state domain $\Omega \subseteq \Omega'$ of `IsNonautonomousVolterraSolOn`. -/
theorem IsNonautonomousVolterraSolOn.mono_domain {α a : ℝ} {I : Set ℝ} {Ω Ω' : Set E}
    {f : ℝ → E → E} {x₀ : E} {x : ℝ → E} (hx : IsNonautonomousVolterraSolOn α a I Ω f x₀ x)
    (hΩ : Ω ⊆ Ω') :
    IsNonautonomousVolterraSolOn α a I Ω' f x₀ x :=
  { hx with mapsTo := hx.mapsTo.mono_right hΩ }

/-- Pointwise congruence of `IsNonautonomousVolterraSolOn` on an order-connected interval $I$
containing $a$. -/
theorem IsNonautonomousVolterraSolOn.congr {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : ℝ → E → E}
    {x₀ : E} {x y : ℝ → E} (hx : IsNonautonomousVolterraSolOn α a I Ω f x₀ x) (haI : a ∈ I)
    [hord : OrdConnected I] (hxy : EqOn x y I) :
    IsNonautonomousVolterraSolOn α a I Ω f x₀ y where
  continuousOn := hx.continuousOn.congr hxy.symm
  init := (hxy haI).symm.trans hx.init
  mapsTo := hx.mapsTo.congr hxy
  volterra_eq t htI hat := by
    rw [← hxy htI, hx.volterra_eq t htI hat]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      rw [hxy (hord.out haI htI (Ioo_subset_Icc_self hs))]

/-- At $\alpha = 1$, a Volterra solution on $[a, T]$ with continuous integrand
$s \mapsto f(s, x(s))$ satisfies `HasDerivWithinAt x (f t (x t)) (Icc a T) t` at every
$t \in [a, T]$. -/
theorem hasDerivWithinAt_of_isNonautonomousVolterraSolOn_one [CompleteSpace E] {a T : ℝ}
    {Ω : Set E} {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hx : IsNonautonomousVolterraSolOn 1 a (Icc a T) Ω f x₀ x)
    (hfx : ContinuousOn (fun s ↦ f s (x s)) (Icc a T)) {t : ℝ} (ht : t ∈ Icc a T) :
    HasDerivWithinAt x (f t (x t)) (Icc a T) t := by
  let g : ℝ → E := fun s ↦ x₀ + ∫ u in a..s, f u (x u)
  have hsub : EqOn g x (Icc a T) := fun s hs ↦ by
    dsimp only [g]
    rw [hx.volterra_eq s hs hs.1, riemannLiouvilleIntegral_one,
      intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
  have hint : IntervalIntegrable (fun u ↦ f u (x u)) volume a t :=
    (hfx.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hmeas : StronglyMeasurableAtFilter (fun u ↦ f u (x u)) (𝓝[Icc a T] t) volume :=
    hfx.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hfact : Fact (t ∈ Icc a T) := ⟨ht⟩
  have hdg : HasDerivWithinAt g (f t (x t)) (Icc a T) t := by
    simpa [g] using
      (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hfx t ht)).const_add x₀
  exact hdg.congr (fun s hs ↦ (hsub hs).symm) (hsub ht).symm

omit [NormedSpace ℝ E] in
private lemma continuousOn_comp_curve {a T : ℝ} {Ω : Set E} {L : ℝ≥0} {f : ℝ → E → E} {u : ℝ → E}
    (hf_cont : ∀ y ∈ Ω, ContinuousOn (fun t ↦ f t y) (Icc a T))
    (hf_lip : ∀ t ∈ Icc a T, LipschitzOnWith L (f t) Ω)
    (hu_cont : ContinuousOn u (Icc a T)) (hu_map : MapsTo u (Icc a T) Ω) :
    ContinuousOn (fun s ↦ f s (u s)) (Icc a T) := by
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C : ℝ := (L : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hf_cont (u s₀) (hu_map hs₀) s₀ hs₀) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hu_cont s₀ hs₀) (ε / (2 * C)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs hdist ↦ ?_⟩
  have hd1 := hδ₁ hs (hdist.trans_le (min_le_left _ _))
  have hd2 := hδ₂ hs (hdist.trans_le (min_le_right _ _))
  have hlip : dist (f s (u s)) (f s (u s₀)) ≤ (L : ℝ) * dist (u s) (u s₀) :=
    (hf_lip s hs).dist_le_mul (u s) (hu_map hs) (u s₀) (hu_map hs₀)
  have hLC : (L : ℝ) ≤ C := by dsimp [C]; linarith
  have hterm : (L : ℝ) * dist (u s) (u s₀) ≤ ε / 2 := by
    calc (L : ℝ) * dist (u s) (u s₀)
        ≤ (L : ℝ) * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hd2.le L.2
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_right hLC (by positivity)
      _ = ε / 2 := by field_simp [hC_pos.ne']
  have htri : dist (f s (u s)) (f s₀ (u s₀)) ≤
      dist (f s (u s)) (f s (u s₀)) + dist (f s (u s₀)) (f s₀ (u s₀)) := dist_triangle _ _ _
  linarith

/-- **Global existence and uniqueness on $[a, T]$** for nonautonomous Volterra–Caputo equations
of arbitrary order $\alpha > 0$ in any Banach space $E$, assuming $t \mapsto f(t, y)$ is continuous
on $[a, T]$ and $y \mapsto f(t, y)$ is uniformly globally $L$-Lipschitz on $[a, T]$. -/
theorem existsUnique_globalNonautonomousVolterra_Icc [CompleteSpace E] {α a T : ℝ} {L : ℝ≥0}
    {f : ℝ → E → E} {x₀ : E} (hα : 0 < α) (haT : a ≤ T)
    (hf_cont : ∀ y : E, ContinuousOn (fun t ↦ f t y) (Icc a T))
    (hf_lip : ∀ t ∈ Icc a T, LipschitzWith L (f t)) :
    ∃ x : ℝ → E, IsNonautonomousVolterraSolOn α a (Icc a T) Set.univ f x₀ x ∧
      ∀ y : ℝ → E, IsNonautonomousVolterraSolOn α a (Icc a T) Set.univ f x₀ y →
        EqOn y x (Icc a T) := by
  have huniq : ∀ x y : ℝ → E,
      IsNonautonomousVolterraSolOn α a (Icc a T) Set.univ f x₀ x →
      IsNonautonomousVolterraSolOn α a (Icc a T) Set.univ f x₀ y →
      EqOn y x (Icc a T) := by
    intro x y hx hy
    rcases eq_or_lt_of_le haT with rfl | hat
    · intro t ht
      have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      exact hy.init.trans hx.init.symm
    · let b : ℝ := T - a
      have hb : 0 < b := sub_pos.mpr hat
      let u : ℝ → ℝ := fun r ↦ ‖y (a + r) - x (a + r)‖
      have hu_cont : ContinuousOn u (Icc 0 b) := by
        have hmap : MapsTo (fun r : ℝ ↦ a + r) (Icc 0 b) (Icc a T) := fun r hr ↦
          ⟨by linarith [hr.1], by dsimp [b] at hr; linarith [hr.2]⟩
        exact ((hy.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmap).sub
          (hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmap)).norm
      have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hfy_cont : ContinuousOn (fun s ↦ f s (y s)) (Icc a T) :=
        continuousOn_comp_curve (fun z _ ↦ hf_cont z)
          (fun t ht ↦ (hf_lip t ht).lipschitzOnWith) hy.continuousOn (mapsTo_univ _ _)
      have hfx_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc a T) :=
        continuousOn_comp_curve (fun z _ ↦ hf_cont z)
          (fun t ht ↦ (hf_lip t ht).lipschitzOnWith) hx.continuousOn (mapsTo_univ _ _)
      have hstep : ∀ r ∈ Ioc 0 b,
          u r ≤ (0 : ℝ) * r ^ (α - 1) +
            ((L : ℝ) / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s := by
        intro r hr
        have har : a + r ∈ Icc a T := ⟨by linarith [hr.1], by dsimp [b] at hr; linarith [hr.2]⟩
        have hint_y := (hfy_cont.mono (Icc_subset_Icc_right har.2)).riemannLiouvilleIntegrable hα
        have hint_x := (hfx_cont.mono (Icc_subset_Icc_right har.2)).riemannLiouvilleIntegrable hα
        have hdiff : y (a + r) - x (a + r) =
            riemannLiouvilleIntegral α a (fun s ↦ f s (y s) - f s (x s)) (a + r) := by
          rw [hy.volterra_eq (a + r) har har.1, hx.volterra_eq (a + r) har har.1,
            add_sub_add_left_eq_sub]
          exact (riemannLiouvilleIntegral_sub hint_y hint_x).symm
        have hu_r : ContinuousOn u (Icc 0 r) := hu_cont.mono (Icc_subset_Icc_right hr.2)
        have hdom_u : IntegrableOn
            (fun s : ℝ ↦ ((L : ℝ) / Real.Gamma α) * ((r - s) ^ (α - 1) * u s)) (Ioo 0 r) := by
          have h := hu_r.riemannLiouvilleIntegrable hα
          rw [riemannLiouvilleIntegrable_iff] at h
          exact IntegrableOn.congr_fun (h.smul (L : ℝ))
            (fun s _ ↦ by dsimp only [Pi.smul_apply]; rw [smul_eq_mul, smul_eq_mul]; ring)
            measurableSet_Ioo
        have hdom_τ : IntegrableOn
            (fun τ : ℝ ↦ ((L : ℝ) / Real.Gamma α) * ((a + r - τ) ^ (α - 1) * u (τ - a)))
            (Ioo a (a + r)) := by
          have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr hdom_u
          have h2 : IntervalIntegrable
              (fun τ : ℝ ↦ ((L : ℝ) / Real.Gamma α) * ((r - (τ - a)) ^ (α - 1) * u (τ - a)))
              volume a (a + r) := by
            simpa only [zero_add, add_comm r a] using h1.comp_sub_right a
          exact IntegrableOn.congr_fun
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le har.1).mp h2)
            (fun τ _ ↦ by rw [show r - (τ - a) = a + r - τ by ring]) measurableSet_Ioo
        have hnorm_le : u r ≤
            ∫ τ in Ioo a (a + r),
              ((L : ℝ) / Real.Gamma α) * ((a + r - τ) ^ (α - 1) * u (τ - a)) := by
          dsimp only [u]
          rw [hdiff, riemannLiouvilleIntegral_def]
          refine norm_integral_le_of_norm_le hdom_τ ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hpos : 0 < a + r - τ := sub_pos.mpr hτ.2
          have hτ_mem : τ ∈ Icc a T := ⟨hτ.1.le, hτ.2.le.trans har.2⟩
          have hlip_τ : ‖f τ (y τ) - f τ (x τ)‖ ≤ (L : ℝ) * ‖y τ - x τ‖ := by
            simpa only [dist_eq_norm] using (hf_lip τ hτ_mem).dist_le_mul (y τ) (x τ)
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos _),
            abs_of_pos hGα, show a + (τ - a) = τ by ring]
          calc (a + r - τ) ^ (α - 1) / Real.Gamma α * ‖f τ (y τ) - f τ (x τ)‖
              ≤ (a + r - τ) ^ (α - 1) / Real.Gamma α * ((L : ℝ) * ‖y τ - x τ‖) :=
                mul_le_mul_of_nonneg_left hlip_τ (by positivity)
            _ = (L : ℝ) / Real.Gamma α * ((a + r - τ) ^ (α - 1) * ‖y τ - x τ‖) := by ring
        have hcov : (∫ τ in Ioo a (a + r),
            ((L : ℝ) / Real.Gamma α) * ((a + r - τ) ^ (α - 1) * u (τ - a))) =
            ((L : ℝ) / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s := by
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le har.1]
          congr 1
          have hcomp := intervalIntegral.integral_comp_sub_right
            (fun s ↦ (r - s) ^ (α - 1) * u s) a (a := a) (b := a + r)
          simp only [sub_self, add_sub_cancel_left] at hcomp
          rw [← hcomp]
          exact intervalIntegral.integral_congr fun τ _ ↦ by
            rw [show r - (τ - a) = a + r - τ by ring]
        rw [zero_mul, zero_add, ← hcov]
        exact hnorm_le
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact hy.init.trans hx.init.symm
      · have hgron := fractional_gronwall_rpow_mittagLeffler (β := α) (γ := α) (b := b) (c := 0)
          (w := (L : ℝ) / Real.Gamma α) (u := u) (g := fun _ ↦ (L : ℝ) / Real.Gamma α)
          hα hα le_rfl (fun s _ ↦ norm_nonneg _) (hu_cont.intervalIntegrable_of_Icc hb.le)
          (fun _ _ ↦ div_nonneg L.2 hGα.le) monotoneOn_const hstep
          ⟨sub_pos.mpr hlt, sub_le_sub_right ht.2 a⟩ le_rfl
        simp only [zero_mul] at hgron
        have hu0 : u (t - a) = 0 := le_antisymm hgron (norm_nonneg _)
        rw [show u (t - a) = ‖y t - x t‖ by simp [u]] at hu0
        exact sub_eq_zero.mp (norm_eq_zero.mp hu0)
  rcases eq_or_lt_of_le haT with rfl | hat
  · refine ⟨fun _ ↦ x₀, ⟨continuousOn_const, rfl, mapsTo_univ _ _, fun t ht _ ↦ ?_⟩,
      fun y hy ↦ huniq (fun _ ↦ x₀) y ⟨continuousOn_const, rfl, mapsTo_univ _ _, fun s hs _ ↦ by
        have hsa : s = a := le_antisymm hs.2 hs.1; subst hsa; simp⟩ hy⟩
    have hta : t = a := le_antisymm ht.2 ht.1
    subst hta
    simp
  · let I := Icc a T
    have : Nonempty I := ⟨⟨a, le_rfl, haT⟩⟩
    have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    let clamp : ℝ → I := fun t ↦
      ⟨min (max t a) T, ⟨le_min (le_max_right t a) haT, min_le_right _ _⟩⟩
    have hclamp_cont : Continuous clamp := by fun_prop
    have hclamp_eq : ∀ t ∈ Icc a T, (clamp t : ℝ) = t := fun t ht ↦ by
      dsimp [clamp]; rw [max_eq_left ht.1, min_eq_left ht.2]
    let uExt : C(I, E) → ℝ → E := fun u s ↦ u (clamp s)
    have huExt_cont : ∀ u : C(I, E), ContinuousOn (fun s ↦ f s (uExt u s)) (Icc a T) := fun u ↦
      continuousOn_comp_curve (fun y _ ↦ hf_cont y)
        (fun t ht ↦ (hf_lip t ht).lipschitzOnWith)
        (u.continuous.comp hclamp_cont).continuousOn (mapsTo_univ _ _)
    let K : C(I, E) → C(I, E) := fun u ↦
      ⟨fun t ↦ x₀ + riemannLiouvilleIntegral α a (fun s ↦ f s (uExt u s)) t.1,
        (continuousOn_const.add
          (continuousOn_riemannLiouvilleIntegral hα haT (huExt_cont u))).comp_continuous
          continuous_subtype_val fun t ↦ t.2⟩
    have hiter : ∀ (m : ℕ) (u v : C(I, E)) (t : ℝ) (ht : t ∈ Icc a T),
        ‖(K^[m] u) ⟨t, ht⟩ - (K^[m] v) ⟨t, ht⟩‖ ≤
          dist u v * (L : ℝ) ^ m / Real.Gamma ((m : ℝ) * α + 1) * (t - a) ^ ((m : ℝ) * α) := by
      intro m
      induction m with
      | zero =>
        intro u v t ht
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, pow_zero, zero_mul, zero_add,
          Real.Gamma_one, div_one, Real.rpow_zero, mul_one]
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : I)
      | succ m ih =>
        intro u v t ht
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        let um := K^[m] u
        let vm := K^[m] v
        have hdiff : (K um) ⟨t, ht⟩ - (K vm) ⟨t, ht⟩ =
            riemannLiouvilleIntegral α a (fun s ↦ f s (uExt um s) - f s (uExt vm s)) t := by
          have h1 := ((huExt_cont um).mono
            (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα
          have h2 := ((huExt_cont vm).mono
            (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα
          dsimp [K]
          rw [add_sub_add_left_eq_sub, ← riemannLiouvilleIntegral_sub h1 h2]
          rfl
        rw [hdiff]
        rcases eq_or_lt_of_le ht.1 with hta | hlt_t
        · subst hta
          rw [riemannLiouvilleIntegral_same, norm_zero]
          have hG : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) * α + 1) :=
            Real.Gamma_pos_of_pos (by positivity)
          exact mul_nonneg (div_nonneg (mul_nonneg dist_nonneg (pow_nonneg L.2 _)) hG.le)
            (Real.rpow_nonneg (sub_nonneg.mpr le_rfl) _)
        · have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
          have hGm : 0 < Real.Gamma ((m : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
          let C : ℝ := dist u v * (L : ℝ) ^ (m + 1) / Real.Gamma ((m : ℝ) * α + 1)
          have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg dist_nonneg (pow_nonneg L.2 _)) hGm.le
          have hint_lhs : IntegrableOn
              (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • (f s (uExt um s) - f s (uExt vm s)))
              (Ioo a t) := by
            have hc : ContinuousOn (fun s ↦ f s (uExt um s) - f s (uExt vm s)) (Icc a t) :=
              ((huExt_cont um).sub (huExt_cont vm)).mono (Icc_subset_Icc_right ht.2)
            exact (riemannLiouvilleIntegrable_iff).mp (hc.riemannLiouvilleIntegrable hα)
          have hint_rhs : IntegrableOn
              (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * (C * (s - a) ^ ((m : ℝ) * α)))
              (Ioo a t) := by
            have hc : ContinuousOn (fun s ↦ C * (s - a) ^ ((m : ℝ) * α)) (Icc a t) :=
              continuous_const.mul
                ((Real.continuous_rpow_const (by positivity : 0 ≤ (m : ℝ) * α)).comp
                  (continuous_id.sub continuous_const)) |>.continuousOn
            simpa [smul_eq_mul] using
              (riemannLiouvilleIntegrable_iff).mp (hc.riemannLiouvilleIntegrable hα)
          have hle_int : ‖riemannLiouvilleIntegral α a
              (fun s ↦ f s (uExt um s) - f s (uExt vm s)) t‖ ≤
              C * riemannLiouvilleIntegral α a (fun s ↦ (s - a) ^ ((m : ℝ) * α)) t := by
            calc ‖riemannLiouvilleIntegral α a (fun s ↦ f s (uExt um s) - f s (uExt vm s)) t‖
                ≤ ∫ s in Ioo a t, ‖((t - s) ^ (α - 1) / Real.Gamma α) •
                    (f s (uExt um s) - f s (uExt vm s))‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ s in Ioo a t,
                    ((t - s) ^ (α - 1) / Real.Gamma α) * (C * (s - a) ^ ((m : ℝ) * α)) := by
                  refine setIntegral_mono_on hint_lhs.norm hint_rhs measurableSet_Ioo fun s hs ↦ ?_
                  have hts : 0 < t - s := sub_pos.mpr hs.2
                  have hs_mem : s ∈ Icc a T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
                  have hclamp_s : clamp s = ⟨s, hs_mem⟩ := Subtype.ext (hclamp_eq s hs_mem)
                  have hlip_s : ‖f s (uExt um s) - f s (uExt vm s)‖ ≤
                      (L : ℝ) * ‖um ⟨s, hs_mem⟩ - vm ⟨s, hs_mem⟩‖ := by
                    have hl := (hf_lip s hs_mem).dist_le_mul (uExt um s) (uExt vm s)
                    simpa only [dist_eq_norm, uExt, hclamp_s] using hl
                  have hih_s := ih u v s hs_mem
                  rw [norm_smul, Real.norm_eq_abs, abs_div,
                    abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGα]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc ‖f s (uExt um s) - f s (uExt vm s)‖
                      ≤ (L : ℝ) * ‖um ⟨s, hs_mem⟩ - vm ⟨s, hs_mem⟩‖ := hlip_s
                    _ ≤ (L : ℝ) * (dist u v * (L : ℝ) ^ m / Real.Gamma ((m : ℝ) * α + 1) *
                          (s - a) ^ ((m : ℝ) * α)) :=
                        mul_le_mul_of_nonneg_left hih_s L.2
                    _ = C * (s - a) ^ ((m : ℝ) * α) := by
                        dsimp [C]; rw [pow_succ]; ring
              _ = C * riemannLiouvilleIntegral α a (fun s ↦ (s - a) ^ ((m : ℝ) * α)) t := by
                  rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
                  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
                  rw [smul_eq_mul]; ring
          rw [riemannLiouvilleIntegral_sub_rpow hα
            (by linarith [mul_nonneg (Nat.cast_nonneg m) hα.le]) hlt_t] at hle_int
          refine hle_int.trans_eq ?_
          have hpow1 : α + (m : ℝ) * α + 1 = ((m + 1 : ℕ) : ℝ) * α + 1 := by push_cast; ring
          have hpow2 : α + (m : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α := by push_cast; ring
          rw [hpow1, hpow2]
          dsimp [C]
          field_simp [hGm.ne']
    have htend : Tendsto (fun m : ℕ ↦ ((L : ℝ) * (T - a) ^ α) ^ m / Real.Gamma (α * m + 1))
        atTop (𝓝 0) :=
      (Real.hasSum_mittagLeffler hα 1 ((L : ℝ) * (T - a) ^ α)).summable.tendsto_atTop_zero
    obtain ⟨m, hm1, hm_lt⟩ := (eventually_ge_atTop 1 |>.and
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    let κ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    have hκ : κ < 1 := NNReal.coe_lt_coe.mp (by change (1 / 2 : ℝ) < 1; norm_num)
    have hcontr : ContractingWith κ (K^[m]) := by
      refine ⟨hκ, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
      refine (ContinuousMap.dist_le (mul_nonneg κ.2 dist_nonneg)).mpr fun t ↦ ?_
      have hbd := hiter m u v t.1 t.2
      have hpow_le : (t.1 - a) ^ ((m : ℝ) * α) ≤ (T - a) ^ ((m : ℝ) * α) :=
        Real.rpow_le_rpow (sub_nonneg.mpr t.2.1) (sub_le_sub_right t.2.2 a) (by positivity)
      have hcoeff_nn : 0 ≤ dist u v * (L : ℝ) ^ m / Real.Gamma ((m : ℝ) * α + 1) := by
        have hG : 0 < Real.Gamma ((m : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
        positivity
      have hterm_eq : ((L : ℝ) * (T - a) ^ α) ^ m / Real.Gamma (α * m + 1) =
          (L : ℝ) ^ m / Real.Gamma ((m : ℝ) * α + 1) * (T - a) ^ ((m : ℝ) * α) := by
        rw [mul_pow, ← Real.rpow_natCast ((T - a) ^ α) m,
          ← Real.rpow_mul (sub_nonneg.mpr haT), mul_comm α (m : ℝ)]
        ring
      rw [dist_eq_norm]
      calc ‖(K^[m] u) t - (K^[m] v) t‖
          ≤ dist u v * (L : ℝ) ^ m / Real.Gamma ((m : ℝ) * α + 1) * (t.1 - a) ^ ((m : ℝ) * α) :=
            hbd
        _ ≤ dist u v * (L : ℝ) ^ m / Real.Gamma ((m : ℝ) * α + 1) * (T - a) ^ ((m : ℝ) * α) :=
            mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
        _ = (((L : ℝ) * (T - a) ^ α) ^ m / Real.Gamma (α * m + 1)) * dist u v := by
            rw [hterm_eq]; ring
        _ ≤ (κ : ℝ) * dist u v :=
            mul_le_mul_of_nonneg_right hm_lt.le dist_nonneg
    obtain ⟨u, hu_fix, _⟩ := hcontr.exists_fixedPoint (ContinuousMap.const I x₀)
      (edist_ne_top _ _)
    have huK_fix : IsFixedPt (K^[m]) (K u) := by
      change K^[m] (K u) = K u
      rw [← Function.iterate_succ_apply K m u, Function.iterate_succ_apply' K m u, hu_fix.eq]
    have hKu : K u = u := by
      have hd : dist (K u) u ≤ (κ : ℝ) * dist (K u) u := by
        simpa only [huK_fix.eq, hu_fix.eq] using hcontr.dist_le_mul (K u) u
      have hκ_lt : (κ : ℝ) < 1 := hκ
      exact dist_eq_zero.mp (le_antisymm (by nlinarith [dist_nonneg (x := K u) (y := u)])
        dist_nonneg)
    let x : ℝ → E := uExt u
    have hx_sol : IsNonautonomousVolterraSolOn α a (Icc a T) Set.univ f x₀ x := by
      refine ⟨(u.continuous.comp hclamp_cont).continuousOn, ?_, mapsTo_univ _ _, fun t ht _ ↦ ?_⟩
      · have hc : clamp a = ⟨a, le_rfl, haT⟩ := Subtype.ext (hclamp_eq a ⟨le_rfl, haT⟩)
        have hval := congrArg (fun v : C(I, E) ↦ v ⟨a, le_rfl, haT⟩) hKu.symm
        dsimp [x, uExt, K] at hval ⊢
        rw [hc, hval, riemannLiouvilleIntegral_same, add_zero]
      · have hc : clamp t = ⟨t, ht⟩ := Subtype.ext (hclamp_eq t ht)
        have hval := congrArg (fun v : C(I, E) ↦ v ⟨t, ht⟩) hKu.symm
        dsimp [x, uExt, K] at hval ⊢
        rw [hc, hval]
    exact ⟨x, hx_sol, fun y hy ↦ huniq x y hx_sol hy⟩

/-- Radial clamping map onto the closed ball $\overline{B}(x_0, r)$ in any real normed space. -/
@[expose]
def clampBall (x₀ : E) (r : ℝ) (y : E) : E :=
  if ‖y - x₀‖ ≤ r then y else x₀ + (r / ‖y - x₀‖) • (y - x₀)

/-- Definitional unfolding of `clampBall`. -/
lemma clampBall_def (x₀ : E) (r : ℝ) :
    clampBall x₀ r = fun y ↦ if ‖y - x₀‖ ≤ r then y else x₀ + (r / ‖y - x₀‖) • (y - x₀) := rfl

/-- Pointwise evaluation of `clampBall`. -/
@[simp]
lemma clampBall_apply (x₀ : E) (r : ℝ) (y : E) :
    clampBall x₀ r y = if ‖y - x₀‖ ≤ r then y else x₀ + (r / ‖y - x₀‖) • (y - x₀) := rfl

/-- `clampBall x₀ r y` lies in `Metric.closedBall x₀ r` whenever $r \ge 0$. -/
lemma mem_closedBall_clampBall (x₀ : E) {r : ℝ} (hr : 0 ≤ r) (y : E) :
    clampBall x₀ r y ∈ Metric.closedBall x₀ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, clampBall_apply]
  split_ifs with h
  · exact h
  · have hy : 0 < ‖y - x₀‖ := hr.trans_lt (lt_of_not_ge h)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hy.le),
      div_mul_cancel₀ _ hy.ne']

/-- `clampBall x₀ r` fixes every point of `Metric.closedBall x₀ r`. -/
lemma clampBall_eq_self {x₀ : E} {r : ℝ} {y : E} (hy : y ∈ Metric.closedBall x₀ r) :
    clampBall x₀ r y = y := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [clampBall_apply]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hy hnot

/-- In any real normed space, radial clamping onto `Metric.closedBall x₀ r` ($r \ge 0$) is
$2$-Lipschitz. -/
theorem lipschitzWith_clampBall (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    LipschitzWith 2 (clampBall x₀ r) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  let u : E := y₁ - x₀
  let v : E := y₂ - x₀
  have huv : u - v = y₁ - y₂ := by dsimp [u, v]; abel
  have hhalf : ∀ a b : E, ‖a‖ ≤ r → r < ‖b‖ →
      ‖a - (r / ‖b‖) • b‖ ≤ 2 * ‖a - b‖ := fun a b ha hb ↦ by
    have hb_pos : 0 < ‖b‖ := hr.trans_lt hb
    have hcoeff : 0 ≤ 1 - r / ‖b‖ := sub_nonneg.mpr ((div_le_one hb_pos).mpr hb.le)
    have hsplit : a - (r / ‖b‖) • b = (a - b) + (1 - r / ‖b‖) • b := by
      rw [sub_smul, one_smul]; abel
    have hnorm_tail : ‖(1 - r / ‖b‖) • b‖ = ‖b‖ - r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff, sub_mul, one_mul,
        div_mul_cancel₀ _ hb_pos.ne']
    have hbd : ‖b‖ - r ≤ ‖a - b‖ := by
      have htri : ‖b‖ - ‖a‖ ≤ ‖a - b‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le b a
      linarith
    calc ‖a - (r / ‖b‖) • b‖
        ≤ ‖a - b‖ + ‖(1 - r / ‖b‖) • b‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖a - b‖ + ‖a - b‖ := by rw [hnorm_tail]; exact add_le_add_right hbd _
      _ = 2 * ‖a - b‖ := by ring
  rw [clampBall_apply, clampBall_apply]
  split_ifs with h1 h2 h2
  · calc ‖y₁ - y₂‖ ≤ 2 * ‖y₁ - y₂‖ := by linarith [norm_nonneg (y₁ - y₂)]
      _ = ((2 : ℝ≥0) : ℝ) * ‖y₁ - y₂‖ := by norm_num
  · have hrew : y₁ - (x₀ + (r / ‖y₂ - x₀‖) • (y₂ - x₀)) = u - (r / ‖v‖) • v := by
      dsimp [u, v]; abel
    rw [hrew, ← huv]
    simpa using hhalf u v h1 (lt_of_not_ge h2)
  · have hrew : x₀ + (r / ‖y₁ - x₀‖) • (y₁ - x₀) - y₂ = -(v - (r / ‖u‖) • u) := by
      dsimp [u, v]; abel
    rw [hrew, norm_neg]
    have hle := hhalf v u h2 (lt_of_not_ge h1)
    rwa [norm_sub_rev v u, huv] at hle
  · have hu_pos : 0 < ‖u‖ := hr.trans_lt (lt_of_not_ge h1)
    have hv_pos : 0 < ‖v‖ := hr.trans_lt (lt_of_not_ge h2)
    have hsub_eq :
        (x₀ + (r / ‖y₁ - x₀‖) • (y₁ - x₀)) - (x₀ + (r / ‖y₂ - x₀‖) • (y₂ - x₀)) =
          (r / ‖u‖) • u - (r / ‖v‖) • v := by
      dsimp [u, v]; abel
    have hrew : (x₀ + (r / ‖y₁ - x₀‖) • (y₁ - x₀)) - (x₀ + (r / ‖y₂ - x₀‖) • (y₂ - x₀)) =
        (r / ‖u‖) • (u - v) + (r / ‖u‖ - r / ‖v‖) • v := by
      have halg : ∀ (u' v' : E) (a b : ℝ),
          a • u' - b • v' = a • (u' - v') + (a - b) • v' := fun u' v' a b ↦ by
        rw [smul_sub, sub_smul]; abel
      exact hsub_eq.trans (halg u v _ _)
    have hcoeff_abs : |r / ‖u‖ - r / ‖v‖| * ‖v‖ ≤ (r / ‖u‖) * ‖u - v‖ := by
      have hdiff : r / ‖u‖ - r / ‖v‖ = r * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
        field_simp [hu_pos.ne', hv_pos.ne']
      rw [hdiff, abs_div, abs_mul, abs_of_nonneg hr, abs_of_pos (mul_pos hu_pos hv_pos),
        div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne']
      calc r * |‖v‖ - ‖u‖| / ‖u‖ = (r / ‖u‖) * |‖v‖ - ‖u‖| := by ring
        _ ≤ (r / ‖u‖) * ‖u - v‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hr hu_pos.le)
            simpa [norm_sub_rev, Real.norm_eq_abs] using abs_norm_sub_norm_le v u
    have hru : r / ‖u‖ ≤ 1 := (div_le_one hu_pos).mpr (lt_of_not_ge h1).le
    rw [hrew]
    calc ‖(r / ‖u‖) • (u - v) + (r / ‖u‖ - r / ‖v‖) • v‖
        ≤ ‖(r / ‖u‖) • (u - v)‖ + ‖(r / ‖u‖ - r / ‖v‖) • v‖ := norm_add_le _ _
      _ = (r / ‖u‖) * ‖u - v‖ + |r / ‖u‖ - r / ‖v‖| * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg hr hu_pos.le)]
      _ ≤ (r / ‖u‖) * ‖u - v‖ + (r / ‖u‖) * ‖u - v‖ := by gcongr
      _ = 2 * ((r / ‖u‖) * ‖u - v‖) := by ring
      _ ≤ 2 * (1 * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hru (norm_nonneg _)) zero_le_two
      _ = ((2 : ℝ≥0) : ℝ) * ‖y₁ - y₂‖ := by rw [one_mul, huv]; norm_num

/-- **Local existence and uniqueness on $[t_0, T_1]$** for nonautonomous Volterra–Caputo
equations of order $0 < \alpha \le 1$ in a Banach space $E$, proved via radial clamping and global
contraction on $C([t_0, T_1], E)$, together with the exact $\alpha = 1$ ODE derivative identity. -/
theorem existsUnique_localNonautonomousVolterra_Icc [CompleteSpace E] {α t₀ T T₁ r M : ℝ}
    {L : ℝ≥0} {Ω : Set E} {f : ℝ → E → E} {x₀ : E} (hα0 : 0 < α)
    (ht₀T₁ : t₀ < T₁) (hT₁T : T₁ ≤ T) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hball : Metric.closedBall x₀ r ⊆ Ω)
    (hf_cont : ∀ y ∈ Metric.closedBall x₀ r, ContinuousOn (fun t ↦ f t y) (Icc t₀ T))
    (hf_lip : ∀ t ∈ Icc t₀ T, LipschitzOnWith L (f t) (Metric.closedBall x₀ r))
    (hf_bound : ∀ t ∈ Icc t₀ T, ∀ y ∈ Metric.closedBall x₀ r, ‖f t y‖ ≤ M)
    (h_rad : M * (T₁ - t₀) ^ α / Real.Gamma (α + 1) ≤ r) :
    ∃ x : ℝ → E,
      IsNonautonomousVolterraSolOn α t₀ (Icc t₀ T₁) (Metric.closedBall x₀ r) f x₀ x ∧
      IsNonautonomousVolterraSolOn α t₀ (Icc t₀ T₁) Ω f x₀ x ∧
      (∀ y : ℝ → E,
        IsNonautonomousVolterraSolOn α t₀ (Icc t₀ T₁) (Metric.closedBall x₀ r) f x₀ y →
        EqOn y x (Icc t₀ T₁)) ∧
      (α = 1 → ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt x (f t (x t)) (Icc t₀ T₁) t) := by
  let fExt : ℝ → E → E := fun t y ↦ f t (clampBall x₀ r y)
  have hfExt_cont : ∀ y : E, ContinuousOn (fun t ↦ fExt t y) (Icc t₀ T₁) := fun y ↦
    (hf_cont (clampBall x₀ r y) (mem_closedBall_clampBall x₀ hr y)).mono (Icc_subset_Icc_right hT₁T)
  have hfExt_lip : ∀ t ∈ Icc t₀ T₁, LipschitzWith (L * 2) (fExt t) := fun t ht ↦ by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    have h1 := (hf_lip t ⟨ht.1, ht.2.trans hT₁T⟩).dist_le_mul
      (clampBall x₀ r y₁) (mem_closedBall_clampBall x₀ hr y₁)
      (clampBall x₀ r y₂) (mem_closedBall_clampBall x₀ hr y₂)
    have h2 := (lipschitzWith_clampBall x₀ hr).dist_le_mul y₁ y₂
    calc dist (fExt t y₁) (fExt t y₂)
        ≤ (L : ℝ) * dist (clampBall x₀ r y₁) (clampBall x₀ r y₂) := h1
      _ ≤ (L : ℝ) * (((2 : ℝ≥0) : ℝ) * dist y₁ y₂) :=
          mul_le_mul_of_nonneg_left h2 L.2
      _ = ((L * 2 : ℝ≥0) : ℝ) * dist y₁ y₂ := by push_cast; ring
  obtain ⟨x, hx_ext, hx_uniq⟩ := existsUnique_globalNonautonomousVolterra_Icc hα0 ht₀T₁.le
    hfExt_cont hfExt_lip
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hx_ball : MapsTo x (Icc t₀ T₁) (Metric.closedBall x₀ r) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, hx_ext.volterra_eq t ht ht.1, add_sub_cancel_left]
    have hnorm := norm_riemannLiouvilleIntegral_le hα0 ht.1 fun s hs ↦
      hf_bound s ⟨hs.1.le, hs.2.le.trans (ht.2.trans hT₁T)⟩
        (clampBall x₀ r (x s)) (mem_closedBall_clampBall x₀ hr _)
    have hrp : (t - t₀) ^ α ≤ (T₁ - t₀) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 t₀) hα0.le
    calc ‖riemannLiouvilleIntegral α t₀ (fun s ↦ fExt s (x s)) t‖
        ≤ M * (t - t₀) ^ α / Real.Gamma (α + 1) := hnorm
      _ ≤ M * (T₁ - t₀) ^ α / Real.Gamma (α + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hM) hGα1.le
      _ ≤ r := h_rad
  have hx_sol : IsNonautonomousVolterraSolOn α t₀ (Icc t₀ T₁) (Metric.closedBall x₀ r) f x₀ x := by
    refine ⟨hx_ext.continuousOn, hx_ext.init, hx_ball, fun t ht hat ↦ ?_⟩
    rw [hx_ext.volterra_eq t ht hat]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      dsimp only [fExt]
      rw [clampBall_eq_self (hx_ball ⟨hs.1.le, hs.2.le.trans ht.2⟩)]
  refine ⟨x, hx_sol, hx_sol.mono_domain hball, fun y hy ↦ ?_, fun hα_eq t ht ↦ ?_⟩
  · have hy_ext : IsNonautonomousVolterraSolOn α t₀ (Icc t₀ T₁) Set.univ fExt x₀ y := by
      refine ⟨hy.continuousOn, hy.init, mapsTo_univ _ _, fun t ht hat ↦ ?_⟩
      rw [hy.volterra_eq t ht hat]
      congr 1
      exact riemannLiouvilleIntegral_congr fun s hs ↦ by
        dsimp only [fExt]
        rw [clampBall_eq_self (hy.mapsTo ⟨hs.1.le, hs.2.le.trans ht.2⟩)]
    exact hx_uniq y hy_ext
  · subst hα_eq
    have hfx_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc t₀ T₁) :=
      continuousOn_comp_curve (fun y hy ↦ (hf_cont y hy).mono (Icc_subset_Icc_right hT₁T))
        (fun s hs ↦ hf_lip s ⟨hs.1, hs.2.trans hT₁T⟩) hx_sol.continuousOn hx_sol.mapsTo
    exact hasDerivWithinAt_of_isNonautonomousVolterraSolOn_one hx_sol hfx_cont ht

/-- Finite-time blowup counterexample showing that local Lipschitz continuity on `[1, ∞) × ℝ`
alone does not imply global existence on `[1, ∞)`: at $\alpha = 1$, $t_0 = 1$, $x_0 = 1$, the
everywhere locally Lipschitz vector field $f(t, y) = y^2$ admits no Volterra–ODE solution on
$[1, 2]$ (nor on $[1, \infty)$). -/
theorem not_exists_global_of_local_lipschitz_blowup :
    let f : ℝ → ℝ → ℝ := fun _ y ↦ y ^ 2
    (∀ t : ℝ, LocallyLipschitzOn Set.univ (f t)) ∧
      (¬ ∃ x : ℝ → ℝ, IsNonautonomousVolterraSolOn 1 1 (Icc 1 2) Set.univ f 1 x) ∧
      (¬ ∃ x : ℝ → ℝ, IsNonautonomousVolterraSolOn 1 1 (Ici 1) Set.univ f 1 x) := by
  have hIcc : ¬ ∃ x : ℝ → ℝ,
      IsNonautonomousVolterraSolOn 1 1 (Icc 1 2) Set.univ (fun _ y ↦ y ^ 2) 1 x := by
    rintro ⟨x, hx⟩
    have hge : ∀ t ∈ Icc (1 : ℝ) 2, 1 ≤ x t := fun t ht ↦ by
      rw [hx.volterra_eq t ht ht.1, riemannLiouvilleIntegral_one]
      have hnn : 0 ≤ ∫ s in Ioo (1 : ℝ) t, (x s) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun s _ ↦ sq_nonneg (x s)
      linarith
    have hfx_cont : ContinuousOn (fun s ↦ (x s) ^ 2) (Icc (1 : ℝ) 2) :=
      hx.continuousOn.pow 2
    let g : ℝ → ℝ := fun t ↦ 1 / x t + t
    have hg_deriv : ∀ t ∈ Ioo (1 : ℝ) 2, HasDerivAt g 0 t := fun t ht ↦ by
      have ht_mem : t ∈ Icc (1 : ℝ) 2 := Ioo_subset_Icc_self ht
      have hxt_pos : 0 < x t := zero_lt_one.trans_le (hge t ht_mem)
      have hdw : HasDerivWithinAt x ((x t) ^ 2) (Icc 1 2) t :=
        hasDerivWithinAt_of_isNonautonomousVolterraSolOn_one hx hfx_cont ht_mem
      have hdx : HasDerivAt x ((x t) ^ 2) t :=
        hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hinv : HasDerivAt (fun s ↦ 1 / x s) (-(x t) ^ 2 / (x t) ^ 2) t := by
        simpa only [one_div] using hdx.fun_inv hxt_pos.ne'
      have hinv' : HasDerivAt (fun s ↦ 1 / x s) (-1) t := by
        refine hinv.congr_deriv ?_
        field_simp [hxt_pos.ne']
      simpa only [g, neg_add_cancel] using hinv'.fun_add (hasDerivAt_id' t)
    have hg_cont : ContinuousOn g (Icc (1 : ℝ) 2) :=
      (continuousOn_const.div hx.continuousOn fun t ht ↦
        (zero_lt_one.trans_le (hge t ht)).ne').add continuousOn_id
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ))
      (by norm_num : (1 : ℝ) < 2) hg_cont fun t ht ↦ hg_deriv t ht
    have hconst : g 2 = g 1 := by linarith
    have hx1 : x 1 = 1 := hx.init
    have hx2_pos : 0 < x 2 := zero_lt_one.trans_le (hge 2 ⟨by norm_num, le_rfl⟩)
    dsimp [g] at hconst
    rw [hx1, div_one] at hconst
    have hinv_zero : 1 / x 2 = 0 := by linarith
    exact (one_div_pos.mpr hx2_pos).ne' hinv_zero
  have hloc : LocallyLipschitzOn Set.univ (fun y : ℝ ↦ y ^ 2) :=
    (contDiff_id.pow 2 : ContDiff ℝ 1 (fun y : ℝ ↦ y ^ 2)).contDiffOn.locallyLipschitzOn
      convex_univ
  refine ⟨fun _ ↦ hloc, hIcc, ?_⟩
  rintro ⟨x, hx⟩
  exact hIcc ⟨x, hx.mono Icc_subset_Ici_self⟩

/-- A curve `x : ℝ → E` is a pointwise **Caputo solution** of the nonautonomous fractional
differential equation $({}^C D_{a^+}^\alpha x)(t) = f(t, x(t))$, $x(a) = x_0$, on $I \subseteq
\mathbb{R}$ inside $\Omega \subseteq E$ ($0 < \alpha < 1$) if $x(a) = x_0$, $x$ maps $I$ into
$\Omega$, $x$ is absolutely continuous on $[a, T]$ for every $T \in I$ with $a \le T$, and for
every $t \in I$ with $a < t$, $\mathrm{deriv}\,x$ is Riemann–Liouville integrable of order
$1 - \alpha$ at $t$ and $({}^C D_{a^+}^\alpha x)(t) = f(t, x(t))$. -/
structure IsNonautonomousCaputoSolOn (α a : ℝ) (I : Set ℝ) (Ω : Set E) (f : ℝ → E → E)
    (x₀ : E) (x : ℝ → E) : Prop where
  /-- Initial value at the basepoint `a`. -/
  init : x a = x₀
  /-- State-domain invariance on `I`. -/
  mapsTo : MapsTo x I Ω
  /-- Absolute continuity on every compact subinterval `[a, T]` with `T ∈ I` and `a ≤ T`. -/
  ac_on : ∀ T ∈ I, a ≤ T → AbsolutelyContinuousOnInterval x a T
  /-- Pointwise Riemann–Liouville integrability of `deriv x` at order `1 - α` for `t ∈ I`,
  `a < t`. -/
  rlIntegrable_deriv : ∀ t ∈ I, a < t → RiemannLiouvilleIntegrable (1 - α) a (deriv x) t
  /-- Pointwise Caputo fractional differential equation on `I ∩ (a, ∞)`. -/
  caputoDeriv_eq : ∀ t ∈ I, a < t → caputoDeriv α a x t = f t (x t)

/-- Definitional unfolding of `IsNonautonomousCaputoSolOn`. -/
theorem isNonautonomousCaputoSolOn_def (α a : ℝ) (I : Set ℝ) (Ω : Set E) (f : ℝ → E → E)
    (x₀ : E) (x : ℝ → E) :
    IsNonautonomousCaputoSolOn α a I Ω f x₀ x ↔
      x a = x₀ ∧ MapsTo x I Ω ∧ (∀ T ∈ I, a ≤ T → AbsolutelyContinuousOnInterval x a T) ∧
        (∀ t ∈ I, a < t → RiemannLiouvilleIntegrable (1 - α) a (deriv x) t) ∧
        (∀ t ∈ I, a < t → caputoDeriv α a x t = f t (x t)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Unfolding characterization of `IsNonautonomousCaputoSolOn`. -/
@[simp, grind =]
theorem isNonautonomousCaputoSolOn_iff {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : ℝ → E → E}
    {x₀ : E} {x : ℝ → E} :
    IsNonautonomousCaputoSolOn α a I Ω f x₀ x ↔
      x a = x₀ ∧ MapsTo x I Ω ∧ (∀ T ∈ I, a ≤ T → AbsolutelyContinuousOnInterval x a T) ∧
        (∀ t ∈ I, a < t → RiemannLiouvilleIntegrable (1 - α) a (deriv x) t) ∧
        (∀ t ∈ I, a < t → caputoDeriv α a x t = f t (x t)) :=
  isNonautonomousCaputoSolOn_def α a I Ω f x₀ x

/-- Every nonautonomous Caputo solution on $I \subseteq [a, \infty)$ is continuous on $I$. -/
theorem IsNonautonomousCaputoSolOn.continuousOn {α a : ℝ} {I : Set ℝ} {Ω : Set E}
    {f : ℝ → E → E} {x₀ : E} {x : ℝ → E} (hx : IsNonautonomousCaputoSolOn α a I Ω f x₀ x)
    (hI : I ⊆ Ici a) : ContinuousOn x I := by
  intro t ht
  by_cases hmax : ∀ s ∈ I, s ≤ t
  · have hsub : I ⊆ Icc a t := fun s hs ↦ ⟨hI hs, hmax s hs⟩
    have hac : ContinuousOn x (Icc a t) := by
      simpa only [uIcc_of_le (hI ht)] using (hx.ac_on t ht (hI ht)).continuousOn
    exact (hac t ⟨hI ht, le_rfl⟩).mono hsub
  · push Not at hmax
    obtain ⟨T, hTI, htT⟩ := hmax
    have hac : ContinuousOn x (Icc a T) := by
      simpa only [uIcc_of_le (hI hTI)] using (hx.ac_on T hTI (hI hTI)).continuousOn
    have hnhds : Icc a T ∈ 𝓝[I] t :=
      mem_of_superset (inter_mem_nhdsWithin I (Iio_mem_nhds htT)) fun s hs ↦ ⟨hI hs.1, hs.2.le⟩
    exact (hac t ⟨hI ht, htT.le⟩).mono_of_mem_nhdsWithin hnhds

/-- Restriction of `IsNonautonomousCaputoSolOn` to a subset $J \subseteq I$. -/
theorem IsNonautonomousCaputoSolOn.mono {α a : ℝ} {I J : Set ℝ} {Ω : Set E} {f : ℝ → E → E}
    {x₀ : E} {x : ℝ → E} (hx : IsNonautonomousCaputoSolOn α a I Ω f x₀ x) (hJI : J ⊆ I) :
    IsNonautonomousCaputoSolOn α a J Ω f x₀ x where
  init := hx.init
  mapsTo := hx.mapsTo.mono_left hJI
  ac_on T hTJ haT := hx.ac_on T (hJI hTJ) haT
  rlIntegrable_deriv t htJ hat := hx.rlIntegrable_deriv t (hJI htJ) hat
  caputoDeriv_eq t htJ hat := hx.caputoDeriv_eq t (hJI htJ) hat

/-- Enlarging the state domain $\Omega \subseteq \Omega'$ of `IsNonautonomousCaputoSolOn`. -/
theorem IsNonautonomousCaputoSolOn.mono_domain {α a : ℝ} {I : Set ℝ} {Ω Ω' : Set E}
    {f : ℝ → E → E} {x₀ : E} {x : ℝ → E} (hx : IsNonautonomousCaputoSolOn α a I Ω f x₀ x)
    (hΩ : Ω ⊆ Ω') : IsNonautonomousCaputoSolOn α a I Ω' f x₀ x :=
  { hx with mapsTo := hx.mapsTo.mono_right hΩ }

/-- Pointwise congruence of `IsNonautonomousCaputoSolOn` on an order-connected interval $I$
containing $a$. -/
theorem IsNonautonomousCaputoSolOn.congr {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : ℝ → E → E}
    {x₀ : E} {x y : ℝ → E} (hx : IsNonautonomousCaputoSolOn α a I Ω f x₀ x) (haI : a ∈ I)
    [hord : OrdConnected I] (hxy : EqOn x y I) :
    IsNonautonomousCaputoSolOn α a I Ω f x₀ y where
  init := (hxy haI).symm.trans hx.init
  mapsTo := hx.mapsTo.congr hxy
  ac_on T hTI haT := (hx.ac_on T hTI haT).congr
    (by rw [uIcc_of_le haT]; exact hxy.mono (hord.out haI hTI))
  rlIntegrable_deriv t htI hat := by
    have hderiv : EqOn (deriv x) (deriv y) (Ioo a t) :=
      (hxy.mono (Ioo_subset_Icc_self.trans (hord.out haI htI))).deriv isOpen_Ioo
    rw [riemannLiouvilleIntegrable_iff]
    exact (hx.rlIntegrable_deriv t htI hat).congr_fun
      (fun s hs ↦ by dsimp only; rw [hderiv hs]) measurableSet_Ioo
  caputoDeriv_eq t htI hat := by
    have hderiv : EqOn (deriv y) (deriv x) (Ioo a t) :=
      (hxy.symm.mono (Ioo_subset_Icc_self.trans (hord.out haI htI))).deriv isOpen_Ioo
    rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv, ← caputoDeriv_def,
      hx.caputoDeriv_eq t htI hat, hxy htI]

/-- Every nonautonomous Caputo solution on $I$ ($a \in I \subseteq [a, \infty)$) in finite
dimension is a nonautonomous Volterra integral solution on $I$ (requiring zero regularity on $f$
beyond the Caputo solution predicate itself). -/
theorem IsNonautonomousCaputoSolOn.isNonautonomousVolterraSolOn [FiniteDimensional ℝ E]
    {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : IsNonautonomousCaputoSolOn α a I Ω f x₀ x)
    (haI : a ∈ I) [hord : OrdConnected I] (hI : I ⊆ Ici a) :
    IsNonautonomousVolterraSolOn α a I Ω f x₀ x where
  continuousOn := hx.continuousOn hI
  init := hx.init
  mapsTo := hx.mapsTo
  volterra_eq t htI hat := by
    have hinv := ODE.riemannLiouvilleIntegral_caputoDeriv_of_ac hα0 hα1 (hx.ac_on t htI hat)
      ⟨hat, le_rfl⟩
    have hcongr : riemannLiouvilleIntegral α a (caputoDeriv α a x) t =
        riemannLiouvilleIntegral α a (fun s ↦ f s (x s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦
        hx.caputoDeriv_eq s (hord.out haI htI (Ioo_subset_Icc_self hs)) hs.1
    rw [hcongr, hx.init] at hinv
    exact eq_add_of_sub_eq' hinv.symm

private def timeLiftMap (α a T w : ℝ) : ℝ :=
  min T (a + (Real.Gamma (α + 1) * max w 0) ^ (1 / α))

private lemma timeLiftMap_mem_Icc {α a T : ℝ} (hα : 0 < α) (haT : a ≤ T) (w : ℝ) :
    timeLiftMap α a T w ∈ Icc a T :=
  have hG : 0 ≤ Real.Gamma (α + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  ⟨le_min haT (le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg hG (le_max_right w 0)) _)),
    min_le_left _ _⟩

private lemma timeLiftMap_rpow_eq {α a T t : ℝ} (hα0 : 0 < α) (ht : t ∈ Icc a T) :
    timeLiftMap α a T ((t - a) ^ α / Real.Gamma (α + 1)) = t := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  dsimp only [timeLiftMap]
  rw [max_eq_left (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _) hG.le),
    mul_div_cancel₀ _ hG.ne', ← Real.rpow_mul (sub_nonneg.mpr ht.1),
    mul_one_div_cancel hα0.ne', Real.rpow_one, add_sub_cancel, min_eq_right ht.2]

private lemma locallyLipschitz_timeLiftMap {α a T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    LocallyLipschitz (timeLiftMap α a T) := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hp : 1 < 1 / α := one_lt_one_div hα0 hα1
  intro w₀
  let M : ℝ := |w₀| + 1
  let K : ℝ := Real.Gamma (α + 1) * (1 / α) * (Real.Gamma (α + 1) * M) ^ (1 / α - 1)
  have hK_nn : 0 ≤ K := by positivity
  let Knn : ℝ≥0 := ⟨K, hK_nn⟩
  refine ⟨Knn, Metric.closedBall w₀ 1, Metric.closedBall_mem_nhds w₀ zero_lt_one, ?_⟩
  have hbd : ∀ {u}, u ∈ Metric.closedBall w₀ 1 → max u 0 ≤ M := fun {u} hu ↦
    max_le (by linarith [le_abs_self w₀, (abs_sub_le_iff.mp (mem_closedBall_iff_norm.mp hu)).1])
      (by positivity)
  have hpow : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ M →
      (Real.Gamma (α + 1) * s₂) ^ (1 / α) - (Real.Gamma (α + 1) * s₁) ^ (1 / α) ≤
        K * (s₂ - s₁) := fun {s₁ s₂} hs₁ hs12 hs₂ ↦ by
    rcases eq_or_lt_of_le hs12 with rfl | hlt
    · simp
    · let h : ℝ → ℝ := fun s ↦ (Real.Gamma (α + 1) * s) ^ (1 / α)
      let h' : ℝ → ℝ := fun s ↦
        (1 / α) * (Real.Gamma (α + 1) * s) ^ (1 / α - 1) * Real.Gamma (α + 1)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h h' hlt
        ((continuous_const.mul continuous_id).rpow_const
          fun _ ↦ Or.inr (by positivity)).continuousOn
        (fun s hs ↦ (((hasDerivAt_id' s).const_mul (Real.Gamma (α + 1))).rpow_const
          (Or.inl (mul_pos hG (hs₁.trans_lt hs.1)).ne')).congr_deriv (by dsimp [h']; ring))
      have hξ_le : (Real.Gamma (α + 1) * ξ) ^ (1 / α - 1) ≤
          (Real.Gamma (α + 1) * M) ^ (1 / α - 1) :=
        Real.rpow_le_rpow (mul_nonneg hG.le (hs₁.trans hξ.1.le))
          (mul_le_mul_of_nonneg_left (hξ.2.le.trans hs₂) hG.le) (by linarith)
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      calc h s₂ - h s₁ = h' ξ * (s₂ - s₁) := hslope.symm
        _ ≤ K * (s₂ - s₁) := mul_le_mul_of_nonneg_right (by
            dsimp only [h', K]
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hξ_le (by positivity)) hG.le).trans_eq (by ring))
            (sub_nonneg.mpr hlt.le)
  intro u hu v hv
  have hmax : |max u 0 - max v 0| ≤ |u - v| := by
    simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  have hg : |(Real.Gamma (α + 1) * max u 0) ^ (1 / α) -
      (Real.Gamma (α + 1) * max v 0) ^ (1 / α)| ≤ K * |u - v| := by
    rcases le_total (max u 0) (max v 0) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow
        (mul_nonneg hG.le (le_max_right u 0)) (mul_le_mul_of_nonneg_left h hG.le) (by positivity)))]
      exact (hpow (le_max_right u 0) h (hbd hv)).trans (by
        rw [← abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hmax hK_nn)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow
        (mul_nonneg hG.le (le_max_right v 0)) (mul_le_mul_of_nonneg_left h hG.le) (by positivity)))]
      exact (hpow (le_max_right v 0) h (hbd hu)).trans (by
        rw [← abs_of_nonneg (sub_nonneg.mpr h)]
        exact mul_le_mul_of_nonneg_left hmax hK_nn)
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ← ENNReal.ofReal_coe_nnreal (p := Knn),
    show (Knn : ℝ) = K from rfl, ← ENNReal.ofReal_mul hK_nn]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hg)
  dsimp only [timeLiftMap]; simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self ((Real.Gamma (α + 1) * max u 0) ^ (1 / α) -
      (Real.Gamma (α + 1) * max v 0) ^ (1 / α)), neg_le_abs
      ((Real.Gamma (α + 1) * max u 0) ^ (1 / α) - (Real.Gamma (α + 1) * max v 0) ^ (1 / α))]

/-- **Volterra-to-Caputo regularity and equivalence on $[a, T]$**: for $0 < \alpha < 1$,
$a \le T$, and locally Lipschitz $f$ on $[a, T] \times \Omega$ in finite dimension, every Volterra
solution on $[a, T]$ is a pointwise Caputo solution on $[a, T]$ and $C^1$ on $(a, T]$ if $a < T$.
-/
theorem IsNonautonomousVolterraSolOn.exists_contDiffOn_and_isNonautonomousCaputoSolOn_Icc
    [FiniteDimensional ℝ E] {α a T : ℝ} {Ω : Set E} {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a ≤ T)
    (hf : LocallyLipschitzOn (Icc a T ×ˢ Ω) (Function.uncurry f))
    (hx : IsNonautonomousVolterraSolOn α a (Icc a T) Ω f x₀ x) :
    IsNonautonomousCaputoSolOn α a (Icc a T) Ω f x₀ x ∧ (a < T → ContDiffOn ℝ 1 x (Ioc a T)) := by
  let F : ℝ × E → ℝ × E := fun z ↦ (1, f (timeLiftMap α a T z.1) z.2)
  have hF_lip : LocallyLipschitzOn (Set.univ ×ˢ Ω) F := by
    let ψ : ℝ × E → ℝ × E := fun z ↦ (timeLiftMap α a T z.1, z.2)
    have hψ : LocallyLipschitz ψ :=
      ((locallyLipschitz_timeLiftMap hα0 hα1).comp
        (ContinuousLinearMap.fst ℝ ℝ E).lipschitzWith.locallyLipschitz).prodMk
        (ContinuousLinearMap.snd ℝ ℝ E).lipschitzWith.locallyLipschitz
    intro z₀ hz₀
    obtain ⟨K₁, t₁, ht₁, hK₁⟩ := @hf (ψ z₀) ⟨timeLiftMap_mem_Icc hα0 haT z₀.1, hz₀.2⟩
    obtain ⟨K₂, t₂, ht₂, hK₂⟩ := hψ z₀
    obtain ⟨u, hu_open, hzu, hu_sub⟩ := mem_nhdsWithin.mp ht₁
    refine ⟨K₁ * K₂, (t₂ ∩ ψ ⁻¹' u) ∩ (Set.univ ×ˢ Ω), inter_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds ht₂) (mem_nhdsWithin_of_mem_nhds
        ((hu_open.preimage hψ.continuous).mem_nhds hzu))) self_mem_nhdsWithin,
      fun u' hu' v' hv' ↦ ?_⟩
    have hmem : ∀ {w}, w ∈ (t₂ ∩ ψ ⁻¹' u) ∩ (Set.univ ×ˢ Ω) → ψ w ∈ t₁ := fun {w} hw ↦
      hu_sub ⟨hw.1.2, timeLiftMap_mem_Icc hα0 haT w.1, hw.2.2⟩
    have hstep : edist (f (timeLiftMap α a T u'.1) u'.2) (f (timeLiftMap α a T v'.1) v'.2) ≤
        ↑(K₁ * K₂) * edist u' v' := by
      rw [ENNReal.coe_mul, mul_assoc]
      exact (hK₁ (hmem hu') (hmem hv')).trans
        (mul_le_mul_of_nonneg_left (hK₂ hu'.1.1 hv'.1.1) zero_le)
    simpa only [F, Prod.edist_eq, edist_self, max_eq_right zero_le] using hstep
  let z : ℝ → ℝ := fun t ↦ (t - a) ^ α / Real.Gamma (α + 1)
  let Y : ℝ → ℝ × E := fun t ↦ (z t, x t)
  have hz_cont : ContinuousOn z (Icc a T) :=
    ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα0.le).div_const _
  have hY_vol : ODE.IsVolterraCaputoSolutionOn α a (Icc a T) (Set.univ ×ˢ Ω) F (0, x₀) Y := by
    refine ⟨hz_cont.prodMk hx.continuousOn, ?_,
      fun t ht ↦ ⟨trivial, hx.mapsTo ht⟩, fun t ht hat ↦ ?_⟩
    · simp [Y, z, hx.init, Real.zero_rpow hα0.ne']
    · have hFY_int : RiemannLiouvilleIntegrable α a (F ∘ Y) t :=
        ((hF_lip.continuousOn.comp (hz_cont.prodMk hx.continuousOn) fun s hs ↦
          ⟨trivial, hx.mapsTo hs⟩).mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
      have h1 : (riemannLiouvilleIntegral α a (F ∘ Y) t).1 = z t := by
        change ContinuousLinearMap.fst ℝ ℝ E (riemannLiouvilleIntegral α a (F ∘ Y) t) = z t
        rw [← ODE.riemannLiouvilleIntegral_comp_continuousLinearMap _ hFY_int]
        change riemannLiouvilleIntegral α a (fun _ ↦ (1 : ℝ)) t = z t
        rw [riemannLiouvilleIntegral_const hα0 hat (1 : ℝ), smul_eq_mul, mul_one]
      have h2 : (riemannLiouvilleIntegral α a (F ∘ Y) t).2 =
          riemannLiouvilleIntegral α a (fun s ↦ f s (x s)) t := by
        change ContinuousLinearMap.snd ℝ ℝ E (riemannLiouvilleIntegral α a (F ∘ Y) t) = _
        rw [← ODE.riemannLiouvilleIntegral_comp_continuousLinearMap _ hFY_int]
        exact riemannLiouvilleIntegral_congr fun s hs ↦ by
          dsimp [Function.comp_apply, F, Y, z]
          rw [timeLiftMap_rpow_eq hα0 ⟨hs.1.le, hs.2.le.trans ht.2⟩]
      ext <;> simp [Y, h1, h2, hx.volterra_eq t ht hat]
  have hY_cap := hY_vol.isCaputoSolutionOn_Icc hα0 hα1 haT hF_lip
  let sndL := ContinuousLinearMap.snd ℝ ℝ E
  refine ⟨⟨hx.init, hx.mapsTo, fun T' hT' haT' ↦
      sndL.lipschitzWith.comp_absolutelyContinuousOnInterval (hY_cap.ac_on T' hT' haT'),
    fun t ht hat ↦ (ODE.caputoDeriv_comp_continuousLinearMap sndL (hY_cap.ac_on t ht hat.le)
      ⟨hat, le_rfl⟩ (hY_cap.rlIntegrable_deriv t ht hat)).1, fun t ht hat ↦ ?_⟩,
    fun hlt ↦ sndL.contDiff.comp_contDiffOn
      (hY_vol.contDiffOn_Ioc_and_norm_deriv_le hα0 hα1 hlt hF_lip).1⟩
  have hcomp := (ODE.caputoDeriv_comp_continuousLinearMap sndL (hY_cap.ac_on t ht hat.le)
    ⟨hat, le_rfl⟩ (hY_cap.rlIntegrable_deriv t ht hat)).2
  change caputoDeriv α a x t = f t (x t)
  rw [show x = sndL ∘ Y from rfl, hcomp, hY_cap.caputoDeriv_eq t ht hat]
  exact congrArg (fun s ↦ f s (x t)) (timeLiftMap_rpow_eq hα0 ht)

/-- Volterra-to-Caputo implication on $[a, T]$ for $0 < \alpha < 1$. -/
theorem IsNonautonomousVolterraSolOn.isNonautonomousCaputoSolOn_Icc [FiniteDimensional ℝ E]
    {α a T : ℝ} {Ω : Set E} {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a ≤ T)
    (hf : LocallyLipschitzOn (Icc a T ×ˢ Ω) (Function.uncurry f))
    (hx : IsNonautonomousVolterraSolOn α a (Icc a T) Ω f x₀ x) :
    IsNonautonomousCaputoSolOn α a (Icc a T) Ω f x₀ x :=
  (hx.exists_contDiffOn_and_isNonautonomousCaputoSolOn_Icc hα0 hα1 haT hf).1

/-- Volterra-to-Caputo implication on $[a, \infty)$ for $0 < \alpha < 1$. -/
theorem IsNonautonomousVolterraSolOn.isNonautonomousCaputoSolOn_Ici [FiniteDimensional ℝ E]
    {α a : ℝ} {Ω : Set E} {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hf : LocallyLipschitzOn (Ici a ×ˢ Ω) (Function.uncurry f))
    (hx : IsNonautonomousVolterraSolOn α a (Ici a) Ω f x₀ x) :
    IsNonautonomousCaputoSolOn α a (Ici a) Ω f x₀ x where
  init := hx.init
  mapsTo := hx.mapsTo
  ac_on _ _hT haT := ((hx.mono Icc_subset_Ici_self).isNonautonomousCaputoSolOn_Icc hα0 hα1 haT
    (hf.mono (prod_mono Icc_subset_Ici_self Subset.rfl))).ac_on _ ⟨haT, le_rfl⟩ haT
  rlIntegrable_deriv _ _ht hat := ((hx.mono Icc_subset_Ici_self).isNonautonomousCaputoSolOn_Icc
    hα0 hα1 hat.le (hf.mono (prod_mono Icc_subset_Ici_self Subset.rfl))).rlIntegrable_deriv
    _ ⟨hat.le, le_rfl⟩ hat
  caputoDeriv_eq _ _ht hat := ((hx.mono Icc_subset_Ici_self).isNonautonomousCaputoSolOn_Icc
    hα0 hα1 hat.le (hf.mono (prod_mono Icc_subset_Ici_self Subset.rfl))).caputoDeriv_eq
    _ ⟨hat.le, le_rfl⟩ hat

/-- **Exact equivalence between pointwise Caputo and mild Volterra solutions on $[a, T]$**
($a \le T$, $0 < \alpha < 1$, locally Lipschitz $f$ on $[a, T] \times \Omega$). -/
theorem isNonautonomousCaputoSolOn_Icc_iff_isNonautonomousVolterraSolOn [FiniteDimensional ℝ E]
    {α a T : ℝ} {Ω : Set E} {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a ≤ T)
    (hf : LocallyLipschitzOn (Icc a T ×ˢ Ω) (Function.uncurry f)) :
    IsNonautonomousCaputoSolOn α a (Icc a T) Ω f x₀ x ↔
      IsNonautonomousVolterraSolOn α a (Icc a T) Ω f x₀ x :=
  ⟨fun hx ↦ hx.isNonautonomousVolterraSolOn hα0 hα1 ⟨le_rfl, haT⟩ Icc_subset_Ici_self,
   fun hx ↦ hx.isNonautonomousCaputoSolOn_Icc hα0 hα1 haT hf⟩

/-- **Exact equivalence between pointwise Caputo and mild Volterra solutions on $[a, \infty)$**
($0 < \alpha < 1$, locally Lipschitz $f$ on $[a, \infty) \times \Omega$). -/
theorem isNonautonomousCaputoSolOn_Ici_iff_isNonautonomousVolterraSolOn [FiniteDimensional ℝ E]
    {α a : ℝ} {Ω : Set E} {f : ℝ → E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hf : LocallyLipschitzOn (Ici a ×ˢ Ω) (Function.uncurry f)) :
    IsNonautonomousCaputoSolOn α a (Ici a) Ω f x₀ x ↔
      IsNonautonomousVolterraSolOn α a (Ici a) Ω f x₀ x :=
  ⟨fun hx ↦ hx.isNonautonomousVolterraSolOn hα0 hα1 self_mem_Ici Subset.rfl,
   fun hx ↦ hx.isNonautonomousCaputoSolOn_Ici hα0 hα1 hf⟩

/-- **Lemma 2.1 (Global Caputo existence and uniqueness on `[a, T]` for `0 < α < 1`)**. -/
theorem existsUnique_globalNonautonomousCaputo_Icc [FiniteDimensional ℝ E] {α a T : ℝ} {L : ℝ≥0}
    {f : ℝ → E → E} {x₀ : E} (hα0 : 0 < α) (hα1 : α < 1) (haT : a ≤ T)
    (hf_loc : LocallyLipschitzOn (Icc a T ×ˢ Set.univ) (Function.uncurry f))
    (hf_lip : ∀ t ∈ Icc a T, LipschitzWith L (f t)) :
    ∃ x : ℝ → E, IsNonautonomousCaputoSolOn α a (Icc a T) Set.univ f x₀ x ∧
      ∀ y : ℝ → E, IsNonautonomousCaputoSolOn α a (Icc a T) Set.univ f x₀ y →
        EqOn y x (Icc a T) := by
  have hf_cont : ∀ y : E, ContinuousOn (fun t ↦ f t y) (Icc a T) := fun y ↦
    hf_loc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
  obtain ⟨x, hx_vol, hx_uniq⟩ :=
    existsUnique_globalNonautonomousVolterra_Icc hα0 haT hf_cont hf_lip
  exact ⟨x, hx_vol.isNonautonomousCaputoSolOn_Icc hα0 hα1 haT hf_loc, fun y hy ↦
    hx_uniq y (hy.isNonautonomousVolterraSolOn hα0 hα1 ⟨le_rfl, haT⟩ Icc_subset_Ici_self)⟩

/-- **Lemma 2.1 (Local Caputo existence and uniqueness on `[t₀, T₁]` for `0 < α < 1`)**. -/
theorem existsUnique_localNonautonomousCaputo_Icc [FiniteDimensional ℝ E] {α t₀ T T₁ r M : ℝ}
    {L : ℝ≥0} {Ω : Set E} {f : ℝ → E → E} {x₀ : E} (hα0 : 0 < α) (hα1 : α < 1)
    (ht₀T₁ : t₀ < T₁) (hT₁T : T₁ ≤ T) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hball : Metric.closedBall x₀ r ⊆ Ω)
    (hf_loc : LocallyLipschitzOn (Icc t₀ T ×ˢ Metric.closedBall x₀ r) (Function.uncurry f))
    (hf_lip : ∀ t ∈ Icc t₀ T, LipschitzOnWith L (f t) (Metric.closedBall x₀ r))
    (hf_bound : ∀ t ∈ Icc t₀ T, ∀ y ∈ Metric.closedBall x₀ r, ‖f t y‖ ≤ M)
    (h_rad : M * (T₁ - t₀) ^ α / Real.Gamma (α + 1) ≤ r) :
    ∃ x : ℝ → E,
      IsNonautonomousCaputoSolOn α t₀ (Icc t₀ T₁) (Metric.closedBall x₀ r) f x₀ x ∧
      IsNonautonomousCaputoSolOn α t₀ (Icc t₀ T₁) Ω f x₀ x ∧
      (∀ y : ℝ → E,
        IsNonautonomousCaputoSolOn α t₀ (Icc t₀ T₁) (Metric.closedBall x₀ r) f x₀ y →
        EqOn y x (Icc t₀ T₁)) := by
  have hf_cont : ∀ y ∈ Metric.closedBall x₀ r, ContinuousOn (fun t ↦ f t y) (Icc t₀ T) :=
    fun y hy ↦ hf_loc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, hy⟩
  obtain ⟨x, hx_ball, _, hx_uniq, _⟩ := existsUnique_localNonautonomousVolterra_Icc hα0 ht₀T₁ hT₁T
    hr hM hball hf_cont hf_lip hf_bound h_rad
  have hx_cap := hx_ball.isNonautonomousCaputoSolOn_Icc hα0 hα1 ht₀T₁.le
    (hf_loc.mono (prod_mono (Icc_subset_Icc_right hT₁T) Subset.rfl))
  exact ⟨x, hx_cap, hx_cap.mono_domain hball, fun y hy ↦
    hx_uniq y (hy.isNonautonomousVolterraSolOn hα0 hα1 ⟨le_rfl, ht₀T₁.le⟩ Icc_subset_Ici_self)⟩

end VolterraSolutions

/-! ### Linear Caputo–Matignon Stability and Nonlinear Non-Hyperbolic Counterexample -/

/-- Asymptotic stability of linear fractional-order systems ${}^C D_{t_0^+}^\alpha y = M y$ for
$0 < \alpha < 1$ under Matignon's sectorial eigenvalue condition $|\arg(\lambda)| > \alpha \pi / 2$.
-/
theorem linear_caputo_asymptotic_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α a : ℝ} {M : Matrix ι ι ℝ} {y : ℝ → ι → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM : M.IsMatignonStable α) (hy : M.IsCaputoLinearSol α a y) :
    Tendsto y atTop (𝓝 0) :=
  hM.tendsto_atTop_zero hα0 hα1 hy

/-- Asymptotic stability of linear integer-order systems ($\alpha = 1$) $y' = M y$ under
Matignon's condition at $\alpha = 1$ (equivalently, Hurwitz stability). -/
theorem linear_ode_asymptotic_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {y : ℝ → ι → ℝ} (hM : M.IsMatignonStable 1)
    (hy : ∀ t, HasDerivAt y (M *ᵥ y t) t) :
    Tendsto y atTop (𝓝 0) :=
  ((Matrix.isMatignonStable_one_iff_isHurwitzStable M).mp hM).tendsto_atTop_zero hy

/-- Instability witness for linear Caputo systems ($0 < \alpha < 1$) possessing a real
nonnegative eigenvalue $\mu \ge 0$ with nonzero eigenvector $v$. -/
theorem exists_nondecaying_sol_of_nonneg_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α μ a : ℝ} {M : Matrix ι ι ℝ} {v : ι → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ)
    (hv : v ≠ 0) (hmv : M *ᵥ v = μ • v) :
    ¬ M.IsMatignonStable α ∧
      ∃ y : ℝ → ι → ℝ, y a = v ∧ M.IsCaputoLinearSol α a y ∧ ¬ Tendsto y atTop (𝓝 0) :=
  ⟨Matrix.not_isMatignonStable_of_nonneg_eigenvalue hα0 hμ hv hmv,
    Matrix.exists_isCaputoLinearSol_not_tendsto_zero_of_nonneg_eigenvector hα0 hα1 hμ hv hmv⟩

/-- Counterexample showing that the spectral equivalence in linear stability fails as a literal
necessary-and-sufficient condition for nonlinear scalar equations at a zero Jacobian eigenvalue:
for $\alpha = 1$ and $f(y) = -y^3$, $0$ is an equilibrium with $f'(0) = 0$ (failing both Matignon
and Hurwitz stability), yet for every initial value $x_0 \in \mathbb{R}$ there is a unique global
solution on $[0, \infty)$ (explicitly $x(t) = (1 + 2t)^{-1/2}$ at $x_0 = 1$), and every solution
satisfies the Lyapunov bound $|x(t)| \le |x_0|$ for $t \ge 0$ and $\lim_{t \to \infty} x(t) = 0$.
-/
theorem not_lemma_2_2_nonlinear_iff_at_zero_eigenvalue :
    let f : ℝ → ℝ := fun y ↦ -y ^ 3
    let J : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![deriv f 0]]
    IsEquilibriumPoint (fun _ y ↦ f y) 0 0 ∧
      deriv f 0 = 0 ∧
      ¬ J.IsMatignonStable 1 ∧
      ¬ J.IsHurwitzStable ∧
      (let x1 : ℝ → ℝ := fun t ↦ (1 + 2 * t) ^ (-(1 / 2 : ℝ))
       x1 0 = 1 ∧ (∀ t ≥ 0, HasDerivAt x1 (f (x1 t)) t) ∧ Tendsto x1 atTop (𝓝 0)) ∧
      (∀ x₀ : ℝ, ∃ x : ℝ → ℝ,
        IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x ∧
          ∀ y : ℝ → ℝ,
            IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ y →
              EqOn y x (Ici 0)) ∧
      (∀ (x₀ : ℝ) (x : ℝ → ℝ),
        IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x →
          (∀ t ≥ 0, |x t| ≤ |x₀|) ∧ Tendsto x atTop (𝓝 0)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ (x₀ : ℝ) (x : ℝ → ℝ), |x₀| < δ →
        IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x →
          (∀ t ≥ 0, |x t| < ε) ∧ Tendsto x atTop (𝓝 0)) := by
  let f : ℝ → ℝ := fun y ↦ -y ^ 3
  let J : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![deriv f 0]]
  have hderiv0 : deriv f 0 = 0 := by
    have hd : HasDerivAt f (-(3 * (0 : ℝ) ^ 2)) 0 := by
      simpa [f] using ((hasDerivAt_id' (0 : ℝ)).fun_pow 3).fun_neg
    simpa using hd.deriv
  have hJ_not : ¬ J.IsMatignonStable 1 := by
    have hmv : J *ᵥ (![1] : Fin 1 → ℝ) = (0 : ℝ) • (![1] : Fin 1 → ℝ) := by
      ext i; fin_cases i; simp [J, hderiv0]
    exact Matrix.not_isMatignonStable_of_nonneg_eigenvalue zero_lt_one le_rfl
      (by intro h; have := congrFun h 0; simp at this) hmv
  have hJ_not_hurwitz : ¬ J.IsHurwitzStable := by
    rwa [← Matrix.isMatignonStable_one_iff_isHurwitzStable]
  have hcurve_pos : ∀ x₀ : ℝ, 0 < x₀ →
      let x : ℝ → ℝ := fun t ↦ (x₀⁻¹ ^ 2 + 2 * t) ^ (-(1 / 2 : ℝ))
      x 0 = x₀ ∧ (∀ t ≥ 0, 0 < x t ∧ HasDerivAt x (f (x t)) t) ∧
        IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x ∧
        Tendsto x atTop (𝓝 0) := by
    intro x₀ hx₀
    let x : ℝ → ℝ := fun t ↦ (x₀⁻¹ ^ 2 + 2 * t) ^ (-(1 / 2 : ℝ))
    have hbase_pos : ∀ t ≥ 0, 0 < x₀⁻¹ ^ 2 + 2 * t := fun t ht ↦ by positivity
    have hx0 : x 0 = x₀ := by
      dsimp [x]
      rw [mul_zero, add_zero, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (inv_pos.mpr hx₀).le, inv_inv]
    have hx_pos_deriv : ∀ t ≥ 0, 0 < x t ∧ HasDerivAt x (f (x t)) t := fun t ht ↦ by
      have hb : 0 < x₀⁻¹ ^ 2 + 2 * t := hbase_pos t ht
      refine ⟨Real.rpow_pos_of_pos hb _, ?_⟩
      have hd_inner : HasDerivAt (fun s : ℝ ↦ x₀⁻¹ ^ 2 + 2 * s) 2 t := by
        simpa using (hasDerivAt_const t (x₀⁻¹ ^ 2)).fun_add ((hasDerivAt_id' t).const_mul 2)
      have hd_pow := hd_inner.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hb.ne')
      refine hd_pow.congr_deriv ?_
      have hexp : -(1 / 2 : ℝ) - 1 = (-(1 / 2 : ℝ)) * ((3 : ℕ) : ℝ) := by norm_num
      dsimp only [f, x]
      rw [hexp, Real.rpow_mul hb.le, Real.rpow_natCast]
      ring
    have hx_cont : ContinuousOn x (Ici 0) := by
      refine ContinuousOn.rpow_const ?_ fun t ht ↦ Or.inl (hbase_pos t ht).ne'
      exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    have hvol : IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x := by
      refine ⟨hx_cont, hx0, mapsTo_univ _ _, fun t _ ht ↦ ?_⟩
      rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht]
      have hderiv_Icc : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt x (f (x s)) s := fun s hs ↦
        (hx_pos_deriv s hs.1).2
      have hf_cont : ContinuousOn (fun s ↦ f (x s)) (Icc 0 t) :=
        (hx_cont.mono Icc_subset_Ici_self).pow 3 |>.neg
      have hint : IntervalIntegrable (fun s ↦ f (x s)) volume 0 t :=
        hf_cont.intervalIntegrable_of_Icc ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦
        hderiv_Icc s (by rwa [uIcc_of_le ht] at hs)) hint
      rw [hftc, hx0]
      ring
    have htend : Tendsto x atTop (𝓝 0) := by
      have htop : Tendsto (fun t : ℝ ↦ x₀⁻¹ ^ 2 + 2 * t) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop zero_lt_two)
      exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp htop
    exact ⟨hx0, hx_pos_deriv, hvol, htend⟩
  have hcurve_all : ∀ x₀ : ℝ, ∃ x : ℝ → ℝ,
      IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x ∧
        Tendsto x atTop (𝓝 0) := fun x₀ ↦ by
    rcases lt_trichotomy x₀ 0 with hx₀_neg | rfl | hx₀_pos
    · obtain ⟨_, _, hvol_p, htend_p⟩ := hcurve_pos (-x₀) (neg_pos.mpr hx₀_neg)
      let xp : ℝ → ℝ := fun t ↦ ((-x₀)⁻¹ ^ 2 + 2 * t) ^ (-(1 / 2 : ℝ))
      let x : ℝ → ℝ := fun t ↦ -xp t
      have hvol : IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x := by
        rw [isNonautonomousVolterraSolOn_iff] at hvol_p ⊢
        refine ⟨hvol_p.1.neg, by simpa [x, xp] using congrArg Neg.neg hvol_p.2.1,
          mapsTo_univ _ _, fun t ht ht0 ↦ ?_⟩
        have hvol_eq := hvol_p.2.2.2 t ht ht0
        have hcongr : riemannLiouvilleIntegral 1 0 (fun s ↦ f (x s)) t =
            -(riemannLiouvilleIntegral 1 0 (fun s ↦ f (xp s)) t) := by
          rw [← riemannLiouvilleIntegral_neg]
          refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
          dsimp only [Pi.neg_apply, x, xp, f]; ring
        dsimp only [x, xp] at hcongr ⊢
        rw [hcongr, hvol_eq]
        ring
      exact ⟨x, hvol, by simpa [x, xp, neg_zero] using htend_p.neg⟩
    · refine ⟨fun _ ↦ 0, ⟨continuousOn_const, rfl, mapsTo_univ _ _, fun t _ _ ↦ ?_⟩,
        tendsto_const_nhds⟩
      have hcongr : riemannLiouvilleIntegral 1 0 (fun _ ↦ f (0 : ℝ)) t =
          riemannLiouvilleIntegral 1 0 (0 : ℝ → ℝ) t :=
        riemannLiouvilleIntegral_congr fun _ _ ↦ by simp [f]
      rw [hcongr, riemannLiouvilleIntegral_zero, add_zero]
    · obtain ⟨_, _, hvol, htend⟩ := hcurve_pos x₀ hx₀_pos
      exact ⟨_, hvol, htend⟩
  have huniq : ∀ {x₀ : ℝ} {x y : ℝ → ℝ},
      IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x →
      IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ y →
      EqOn y x (Ici 0) := fun {x₀ x y} hx hy t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · exact hy.init.trans hx.init.symm
    · let T : ℝ := t
      have hx_Icc := hx.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)
      have hy_Icc := hy.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)
      have hfx_cont : ContinuousOn (fun s ↦ f (x s)) (Icc 0 T) :=
        (hx_Icc.continuousOn.pow 3).neg
      have hfy_cont : ContinuousOn (fun s ↦ f (y s)) (Icc 0 T) :=
        (hy_Icc.continuousOn.pow 3).neg
      let g : ℝ → ℝ := fun s ↦ (y s - x s) ^ 2
      have hg_cont : ContinuousOn g (Icc 0 T) := (hy_Icc.continuousOn.sub hx_Icc.continuousOn).pow 2
      have hg_deriv : ∀ s ∈ interior (Icc 0 T),
          HasDerivWithinAt g (2 * (y s - x s) * (f (y s) - f (x s))) (interior (Icc 0 T)) s := by
        intro s hs
        rw [interior_Icc] at hs ⊢
        have hs_mem : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have hdx := (hasDerivWithinAt_of_isNonautonomousVolterraSolOn_one hx_Icc hfx_cont
          hs_mem).mono Ioo_subset_Icc_self
        have hdy := (hasDerivWithinAt_of_isNonautonomousVolterraSolOn_one hy_Icc hfy_cont
          hs_mem).mono Ioo_subset_Icc_self
        exact ((hdy.sub hdx).fun_pow 2).congr_deriv (by simp only [Pi.sub_apply]; ring)
      have hg_nonpos : ∀ s ∈ interior (Icc 0 T),
          2 * (y s - x s) * (f (y s) - f (x s)) ≤ 0 := fun s _ ↦ by
        have hfac : 2 * (y s - x s) * (f (y s) - f (x s)) =
            -(y s - x s) ^ 2 * ((y s + x s) ^ 2 + (y s) ^ 2 + (x s) ^ 2) := by
          dsimp [f]; ring
        rw [hfac]
        nlinarith [sq_nonneg (y s - x s), sq_nonneg (y s + x s), sq_nonneg (y s), sq_nonneg (x s)]
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont hg_deriv
        hg_nonpos
      have hgle : g t ≤ g 0 := hanti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
      have hg0 : g 0 = 0 := by simp [g, hy.init, hx.init]
      have hgt0 : g t = 0 := le_antisymm (hg0 ▸ hgle) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hgt0)
  have hlyap : ∀ {x₀ : ℝ} {x : ℝ → ℝ},
      IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x →
      ∀ t ≥ 0, |x t| ≤ |x₀| := fun {x₀ x} hx t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hx.init]
    · let T : ℝ := t
      have hx_Icc := hx.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)
      have hfx_cont : ContinuousOn (fun s ↦ f (x s)) (Icc 0 T) :=
        (hx_Icc.continuousOn.pow 3).neg
      let g : ℝ → ℝ := fun s ↦ (x s) ^ 2
      have hg_cont : ContinuousOn g (Icc 0 T) := hx_Icc.continuousOn.pow 2
      have hg_deriv : ∀ s ∈ interior (Icc 0 T),
          HasDerivWithinAt g (2 * x s * f (x s)) (interior (Icc 0 T)) s := fun s hs ↦ by
        rw [interior_Icc] at hs ⊢
        have hdx := (hasDerivWithinAt_of_isNonautonomousVolterraSolOn_one hx_Icc hfx_cont
          (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self
        exact (hdx.fun_pow 2).congr_deriv (by ring)
      have hg_nonpos : ∀ s ∈ interior (Icc 0 T), 2 * x s * f (x s) ≤ 0 := fun s _ ↦ by
        have hfac : 2 * x s * f (x s) = -2 * ((x s) ^ 2) ^ 2 := by dsimp [f]; ring
        rw [hfac]; nlinarith [sq_nonneg ((x s) ^ 2)]
      have hgle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont hg_deriv
        hg_nonpos ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
      dsimp only [g] at hgle; rw [hx.init] at hgle; exact sq_le_sq.mp hgle
  have h1 : let x1 : ℝ → ℝ := fun t ↦ (1 + 2 * t) ^ (-(1 / 2 : ℝ))
      x1 0 = 1 ∧ (∀ t ≥ 0, HasDerivAt x1 (f (x1 t)) t) ∧ Tendsto x1 atTop (𝓝 0) := by
    obtain ⟨_, hxd, _, htend⟩ := hcurve_pos 1 zero_lt_one
    have heq : (fun s : ℝ ↦ ((1 : ℝ)⁻¹ ^ 2 + 2 * s) ^ (-(1 / 2 : ℝ))) =
        fun s ↦ (1 + 2 * s) ^ (-(1 / 2 : ℝ)) := by ext s; norm_num
    exact ⟨by norm_num, fun t ht ↦ by simpa [heq] using (hxd t ht).2, by simpa [heq] using htend⟩
  have hall_tend : ∀ {x₀ : ℝ} {x : ℝ → ℝ},
      IsNonautonomousVolterraSolOn 1 0 (Ici 0) Set.univ (fun _ y ↦ f y) x₀ x →
      Tendsto x atTop (𝓝 0) := fun {x₀ x} hx ↦ by
    obtain ⟨x_ex, hx_ex, htend_ex⟩ := hcurve_all x₀
    exact htend_ex.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (huniq hx_ex hx ht).symm)
  refine ⟨fun _ _ ↦ by dsimp only [f]; norm_num, hderiv0, hJ_not, hJ_not_hurwitz, h1, fun x₀ ↦ by
      obtain ⟨x_ex, hx_ex, _⟩ := hcurve_all x₀; exact ⟨x_ex, hx_ex, fun y hy ↦ huniq hx_ex hy⟩,
    fun x₀ x hx ↦ ⟨hlyap hx, hall_tend hx⟩,
    fun ε hε ↦ ⟨ε, hε, fun x₀ x hx₀ hx ↦ ⟨fun t ht ↦ (hlyap hx t ht).trans_lt hx₀, hall_tend hx⟩⟩⟩

end

end Papers.arxiv_2004_12308

end
