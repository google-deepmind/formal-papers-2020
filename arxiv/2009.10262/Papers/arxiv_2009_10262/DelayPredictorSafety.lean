module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Andrew W. Singletary,
   Gabor Orosz, Aaron D. Ames, "Safety-Critical Control of Compartmental Epidemiological Models
   with Measurement Delays", arXiv:2009.10262 (v2), https://arxiv.org/abs/2009.10262, DOI:
   https://doi.org/10.1109/LCSYS.2020.3040948. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_10262.CompartmentalModel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Input-to-State Safety Under Measurement Delays and Predictor Feedback

Formalizes Section IV of Molnár, Singletary, Orosz, and Ames (`arXiv:2009.10262v2`):
the state prediction error (Eq. (29)), the induced input disturbance (Eq. (30)), Lipschitz
disturbance bounds, the inflated barrier function and safe set (Eqs. (32)–(33)), input-to-state
safety under bounded prediction error (**Theorem 4**, Eqs. (32)–(35)), and exact state recovery
for model-based predictor feedback over the delay horizon `[t - τ, t]` (**Example 4**, Eq. (36)).

## Main declarations

* `Papers.arxiv_2009_10262.predictionError`,
  `Papers.arxiv_2009_10262.inputDisturbance`: state prediction error `x_p - x` and
  controller input disturbance `A x_p - A x`.
* `Papers.arxiv_2009_10262.inputDisturbance_abs_le_of_lipschitz`: Lipschitz bound
  `|A x_p - A x| ≤ c * ε` from `‖x_p - x‖ ≤ ε`.
* `Papers.arxiv_2009_10262.inflatedBarrier`,
  `Papers.arxiv_2009_10262.inflatedSafeSet`: disturbance-inflated barrier `h_d` and
  superlevel set `S_d`.
* `Papers.arxiv_2009_10262.predictor_feedback_issf`,
  `Papers.arxiv_2009_10262.predictor_feedback_issf_supNorm`,
  `Papers.arxiv_2009_10262.predictor_feedback_issf_of_lipschitz`: **Theorem 4**, forward
  invariance of `S_d` under bounded input disturbance, trajectory $L^\infty$ supremum norm, and
  Lipschitz predictor feedback.
* `Papers.arxiv_2009_10262.IsPredictorTrajectory`,
  `Papers.arxiv_2009_10262.model_predictor_exact_of_locallyLipschitz`,
  `Papers.arxiv_2009_10262.coupled_predictor_exact_by_step_induction`: **Example 4**,
  exactness of model-based delay prediction on `[t - τ, t]` and by step induction on `[0, ∞)`.

## Source correspondence

- `arXiv:2009.10262v2` (`lcss_acc.tex`), Section IV: Eqs. (29)–(31), Theorem 4 (Eqs. (32)–(35)),
  and Example 4 (Eq. (36)).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2009_10262

/-! ## 1. Prediction Error and Input Disturbance -/

/-- State prediction error `e = x_p - x` between predicted state `x_p` and true state `x`
(Eq. (29)). -/
@[expose] def predictionError {E : Type*} [Sub E] (xp x : E) : E :=
  xp - x

theorem predictionError_def {E : Type*} [Sub E] (xp x : E) :
    predictionError xp x = xp - x := rfl

@[simp]
theorem predictionError_apply {E : Type*} [Sub E] (xp x : E) :
    predictionError xp x = xp - x := rfl

theorem predictionError_self {E : Type*} [AddGroup E] (x : E) :
    predictionError x x = 0 :=
  sub_self x

/-- Input disturbance `d = A(x_p) - A(x)` induced by evaluating feedback controller `A` at the
predicted state `x_p` instead of the true state `x` (Eq. (30)). -/
@[expose] def inputDisturbance {E : Type*} (A : E → ℝ) (xp x : E) : ℝ :=
  A xp - A x

theorem inputDisturbance_def {E : Type*} (A : E → ℝ) (xp x : E) :
    inputDisturbance A xp x = A xp - A x := rfl

@[simp]
theorem inputDisturbance_apply {E : Type*} (A : E → ℝ) (xp x : E) :
    inputDisturbance A xp x = A xp - A x := rfl

theorem inputDisturbance_self {E : Type*} (A : E → ℝ) (x : E) :
    inputDisturbance A x x = 0 :=
  sub_self (A x)

/-- If `A : E → ℝ` is globally `c`-Lipschitz and the prediction error satisfies
`‖predictionError xp x‖ ≤ ε`, then `|inputDisturbance A xp x| ≤ c * ε`. -/
theorem inputDisturbance_abs_le_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    {c : NNReal} {A : E → ℝ} (hA : LipschitzWith c A) {xp x : E} {ε : ℝ}
    (herr : ‖predictionError xp x‖ ≤ ε) :
    |inputDisturbance A xp x| ≤ (c : ℝ) * ε := by
  have hdist : dist (A xp) (A x) ≤ (c : ℝ) * dist xp x := hA.dist_le_mul xp x
  rw [Real.dist_eq, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left herr c.coe_nonneg)

/-! ## 2. Disturbance-Inflated Barrier Function and Safe Set -/

/-- Disturbance-inflated barrier function `h_d(x) = h(x) + (δ / α) * M_g` (Eq. (33)),
where `δ ≥ 0` bounds the input disturbance, `α > 0` is the class-`𝒦` gain, and `M_g ≥ 0`
bounds `|g_i(w)|` on the domain of interest. -/
@[expose] noncomputable def inflatedBarrier {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) (x : E) : ℝ :=
  h x + (δ / α) * Mg

theorem inflatedBarrier_def {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) (x : E) :
    inflatedBarrier h δ α Mg x = h x + (δ / α) * Mg := rfl

@[simp]
theorem inflatedBarrier_apply {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) (x : E) :
    inflatedBarrier h δ α Mg x = h x + (δ / α) * Mg := rfl

/-- Inflated safe set `𝒮_d = {x | h_d(x) ≥ 0}` associated to `inflatedBarrier h δ α Mg`
(Eqs. (32)–(33)). -/
@[expose] noncomputable def inflatedSafeSet {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) : Set E :=
  safeSet (inflatedBarrier h δ α Mg)

theorem inflatedSafeSet_def {E : Type*} (h : E → ℝ) (δ α Mg : ℝ) :
    inflatedSafeSet h δ α Mg = safeSet (inflatedBarrier h δ α Mg) := rfl

@[simp]
theorem mem_inflatedSafeSet_iff {E : Type*} {h : E → ℝ} {δ α Mg : ℝ} {x : E} :
    x ∈ inflatedSafeSet h δ α Mg ↔ 0 ≤ h x + (δ / α) * Mg := Iff.rfl

/-- For `δ ≥ 0`, `α > 0`, and `M_g ≥ 0`, the nominal safe set `𝒮` is contained in the
disturbance-inflated safe set `𝒮_d` (Theorem 4). -/
theorem safeSet_subset_inflatedSafeSet {E : Type*} (h : E → ℝ) {δ α Mg : ℝ}
    (hδ : 0 ≤ δ) (hα : 0 < α) (hMg : 0 ≤ Mg) :
    safeSet h ⊆ inflatedSafeSet h δ α Mg := by
  intro x hx
  have hnonneg : 0 ≤ (δ / α) * Mg := mul_nonneg (div_nonneg hδ hα.le) hMg
  rw [mem_inflatedSafeSet_iff]
  rw [mem_safeSet_iff] at hx
  linarith

/-- When the disturbance bound vanishes (`δ = 0`), the inflated safe set `𝒮_d` recovers the
nominal safe set `𝒮`. -/
@[simp]
theorem inflatedSafeSet_zero {E : Type*} (h : E → ℝ) (α Mg : ℝ) :
    inflatedSafeSet h 0 α Mg = safeSet h := by
  ext x
  simp

/-- Monotonicity of the inflated safe set with respect to the disturbance bound `δ`. -/
theorem inflatedSafeSet_mono_disturbance {E : Type*} (h : E → ℝ) {δ₁ δ₂ α Mg : ℝ}
    (hδ : δ₁ ≤ δ₂) (hα : 0 < α) (hMg : 0 ≤ Mg) :
    inflatedSafeSet h δ₁ α Mg ⊆ inflatedSafeSet h δ₂ α Mg := by
  intro x hx
  rw [mem_inflatedSafeSet_iff] at hx ⊢
  have hle : (δ₁ / α) * Mg ≤ (δ₂ / α) * Mg :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ hα.le) hMg
  linarith

/-! ## 3. Theorem 4: Input-to-State Safety Under Measurement Delays -/

/-- **Theorem 4**: For the disturbed closed-loop compartmental system
`\dot{w} = f(w) + g(w)(u + d)`, `\dot{z} = q(w) + r(z)` (Eq. (31)),
suppose on a domain `Ω` the control gain satisfies `|g_i(w)| ≤ M_g`, the nominal control input
`u(t)` satisfies the safety inequality `-φ_i(w(t)) - g_i(w(t)) u(t) ≥ 0` (Eq. (11)), and the
disturbance satisfies `|d(t)| ≤ δ` for all `t ≥ 0`. Then the inflated safe set `𝒮_d`
(Eqs. (32)–(33)) for `h(x) = C - w_i` is forward invariant: if `x(0) ∈ 𝒮_d`, then `x(t) ∈ 𝒮_d`
for all `t ≥ 0`. -/
theorem predictor_feedback_issf {n m : ℕ} (sys : CompartmentalSystem n m) (i : Fin n)
    {C α δ Mg : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) (hMg : 0 ≤ Mg)
    {u d : ℝ → ℝ} {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    {x₀ : (Fin n → ℝ) × (Fin m → ℝ)} {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (sys.disturbedField u d) x₀ x)
    (hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω)
    (hg_bound : ∀ y ∈ Ω, |sys.g y.1 i| ≤ Mg)
    (hsafe : ∀ t, 0 ≤ t →
      0 ≤ -(sys.f (x t).1 i - α * (C - (x t).1 i)) - sys.g (x t).1 i * u t)
    (hd_bound : ∀ t, 0 ≤ t → |d t| ≤ δ)
    (hx₀ : x₀ ∈ inflatedSafeSet (multiplicativeBarrier i C) δ α Mg) :
    ∀ t, 0 ≤ t → x t ∈ inflatedSafeSet (multiplicativeBarrier i C) δ α Mg := by
  let gBar : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun y ↦ y.1 i - C
  let dEff : ℝ → ℝ := fun s ↦ sys.g (x s).1 i * d s
  let g' : ℝ → ℝ := fun s ↦ (sys.disturbedField u d s (x s)).1 i
  have hg_cont : ContinuousOn (gBar ∘ x) (Ici 0) :=
    (((continuous_apply i).comp continuous_fst).sub continuous_const).comp_continuousOn
      hx.continuousOn
  have hg_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (gBar ∘ x) (g' s) (Ici s) s := by
    intro s hs
    have hxs : HasDerivWithinAt x (sys.disturbedField u d s (x s)) (Ici s) s :=
      (hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)
    let L : ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
    simpa [gBar, g', L, Function.comp_def] using
      (L.hasFDerivAt.comp_hasDerivWithinAt s hxs).sub_const C
  have hg_le : ∀ s, 0 ≤ s → g' s ≤ -α * gBar (x s) + dEff s := by
    intro s hs
    have hs_safe := hsafe s hs
    dsimp only [g', gBar, dEff]
    rw [CompartmentalSystem.disturbedField_fst]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf at hs_safe ⊢
    linarith
  have hd_le : ∀ s, 0 ≤ s → |dEff s| ≤ Mg * δ := by
    intro s hs
    dsimp only [dEff]
    rw [abs_mul]
    exact mul_le_mul (hg_bound (x s) (hxΩ s hs)) (hd_bound s hs) (abs_nonneg _) hMg
  have hx0_le : max (gBar (x 0)) 0 ≤ (δ / α) * Mg := by
    rw [hx.apply_zero]
    rw [mem_inflatedSafeSet_iff, multiplicativeBarrier_apply] at hx₀
    refine max_le ?_ (mul_nonneg (div_nonneg hδ hα.le) hMg)
    dsimp only [gBar]
    linarith
  intro t ht
  have hbound := ODE.issf_barrier_bound hα hg_cont hg_deriv hg_le hd_le ht
  have hmul : max (gBar (x 0)) 0 * Real.exp (-α * t) ≤ ((δ / α) * Mg) * Real.exp (-α * t) :=
    mul_le_mul_of_nonneg_right hx0_le (Real.exp_pos _).le
  rw [mem_inflatedSafeSet_iff, multiplicativeBarrier_apply]
  dsimp only [gBar] at hbound hmul
  have hexp_cancel :
      ((δ / α) * Mg) * Real.exp (-α * t) + (Mg * δ) / α * (1 - Real.exp (-α * t)) =
        (δ / α) * Mg := by
    ring
  linarith

/-- Corollary of Theorem 4 for predictor feedback `u(t) + d(t) = A(x_p(t))`
when `A` is globally `c`-Lipschitz and the prediction error satisfies `‖x_p(t) - x(t)‖ ≤ ε`
for all `t ≥ 0`: taking `δ = c * ε`, the inflated safe set `𝒮_d` is forward invariant. -/
theorem predictor_feedback_issf_of_lipschitz {n m : ℕ} (sys : CompartmentalSystem n m) (i : Fin n)
    {C α Mg ε : ℝ} {c : NNReal} (hα : 0 < α) (hMg : 0 ≤ Mg) (hε : 0 ≤ ε)
    (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (hA : LipschitzWith c A)
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    {x₀ : (Fin n → ℝ) × (Fin m → ℝ)} {x xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci
      (sys.disturbedField (fun t ↦ A (x t)) (fun t ↦ inputDisturbance A (xp t) (x t))) x₀ x)
    (hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω)
    (hg_bound : ∀ y ∈ Ω, |sys.g y.1 i| ≤ Mg)
    (hsafe : ∀ t, 0 ≤ t →
      0 ≤ -(sys.f (x t).1 i - α * (C - (x t).1 i)) - sys.g (x t).1 i * A (x t))
    (herr : ∀ t, 0 ≤ t → ‖predictionError (xp t) (x t)‖ ≤ ε)
    (hx₀ : x₀ ∈ inflatedSafeSet (multiplicativeBarrier i C) ((c : ℝ) * ε) α Mg) :
    ∀ t, 0 ≤ t → x t ∈ inflatedSafeSet (multiplicativeBarrier i C) ((c : ℝ) * ε) α Mg :=
  predictor_feedback_issf sys i hα (mul_nonneg c.coe_nonneg hε) hMg hx hxΩ hg_bound hsafe
    (fun t ht ↦ inputDisturbance_abs_le_of_lipschitz hA (herr t ht)) hx₀

/-- **Theorem 4 ($L^\infty$ trajectory supremum form, Eq. (33))**: when `|g_i(w(t))|` is bounded
above along the trajectory on `[0, ∞)`, setting `M_g = sup_{t ≥ 0} |g_i(w(t))|` (the signal
$L^\infty$ norm `‖g_i ∘ w‖_∞`) gives `𝒮 ⊆ 𝒮_d` and forward invariance of `𝒮_d` under Eq. (31). -/
theorem predictor_feedback_issf_supNorm {n m : ℕ} (sys : CompartmentalSystem n m) (i : Fin n)
    {C α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) {u d : ℝ → ℝ}
    {x₀ : (Fin n → ℝ) × (Fin m → ℝ)} {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalODESolutionIci (sys.disturbedField u d) x₀ x)
    (hgbdd : BddAbove ((fun t ↦ |sys.g (x t).1 i|) '' Ici 0))
    (hsafe : ∀ t, 0 ≤ t →
      0 ≤ -(sys.f (x t).1 i - α * (C - (x t).1 i)) - sys.g (x t).1 i * u t)
    (hd_bound : ∀ t, 0 ≤ t → |d t| ≤ δ) :
    safeSet (multiplicativeBarrier (m := m) i C) ⊆
        inflatedSafeSet (multiplicativeBarrier (m := m) i C) δ α
          (sSup ((fun t ↦ |sys.g (x t).1 i|) '' Ici 0)) ∧
      (x₀ ∈ inflatedSafeSet (multiplicativeBarrier (m := m) i C) δ α
          (sSup ((fun t ↦ |sys.g (x t).1 i|) '' Ici 0)) →
        ∀ t, 0 ≤ t → x t ∈ inflatedSafeSet (multiplicativeBarrier (m := m) i C) δ α
          (sSup ((fun t ↦ |sys.g (x t).1 i|) '' Ici 0))) := by
  set Mg := sSup ((fun t ↦ |sys.g (x t).1 i|) '' Ici 0)
  have hMg_nonneg : 0 ≤ Mg :=
    (abs_nonneg (sys.g (x 0).1 i)).trans (le_csSup hgbdd ⟨0, mem_Ici.mpr le_rfl, rfl⟩)
  refine ⟨safeSet_subset_inflatedSafeSet (multiplicativeBarrier i C) hδ hα hMg_nonneg, fun hx₀ ↦ ?_⟩
  exact predictor_feedback_issf sys i hα hδ hMg_nonneg hx
    (Ω := x '' Ici 0) (fun t ht ↦ ⟨t, ht, rfl⟩)
    (fun y hy ↦ by
      rcases hy with ⟨t, ht, rfl⟩
      exact le_csSup hgbdd ⟨t, ht, rfl⟩)
    hsafe hd_bound hx₀

/-! ## 4. Example 4: Model-Based Predictor Feedback -/

/-- Model-based delay predictor trajectory `x_p : ℝ → ℝ^{n+m}` (Example 4, Eq. (36)):
starting from the delayed measurement `x_p(t - τ) = x_delayed` with `τ ≥ 0`, `x_p` integrates
the delay-free closed-loop dynamics `\dot{w}_p(θ) = f(w_p(θ)) + g(w_p(θ)) A(x_p(θ))`,
`\dot{z}_p(θ) = q(w_p(θ)) + r(z_p(θ))` over `θ ∈ [t - τ, t]`. -/
@[expose] def IsPredictorTrajectory {n m : ℕ} (sys : CompartmentalSystem n m)
    (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (t τ : ℝ)
    (x_delayed : (Fin n → ℝ) × (Fin m → ℝ))
    (xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  0 ≤ τ ∧ xp (t - τ) = x_delayed ∧
    ∀ θ ∈ Icc (t - τ) t, HasDerivWithinAt xp (sys.closedLoopField A (xp θ)) (Icc (t - τ) t) θ

theorem isPredictorTrajectory_def {n m : ℕ} (sys : CompartmentalSystem n m)
    (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (t τ : ℝ)
    (x_delayed : (Fin n → ℝ) × (Fin m → ℝ))
    (xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)) :
    IsPredictorTrajectory sys A t τ x_delayed xp =
      (0 ≤ τ ∧ xp (t - τ) = x_delayed ∧
        ∀ θ ∈ Icc (t - τ) t,
          HasDerivWithinAt xp (sys.closedLoopField A (xp θ)) (Icc (t - τ) t) θ) := rfl

theorem isPredictorTrajectory_iff {n m : ℕ} {sys : CompartmentalSystem n m}
    {A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {t τ : ℝ}
    {x_delayed : (Fin n → ℝ) × (Fin m → ℝ)}
    {xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)} :
    IsPredictorTrajectory sys A t τ x_delayed xp ↔
      0 ≤ τ ∧ xp (t - τ) = x_delayed ∧
        ∀ θ ∈ Icc (t - τ) t,
          HasDerivWithinAt xp (sys.closedLoopField A (xp θ)) (Icc (t - τ) t) θ := Iff.rfl

private lemma isLocalForwardODESol_shift_of_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {t τ : ℝ} {x_delayed : E} {x : ℝ → E}
    (hτ : 0 ≤ τ) (hx0 : x (t - τ) = x_delayed) (hxΩ : ∀ θ ∈ Icc (t - τ) t, x θ ∈ Ω)
    (hxd : ∀ θ ∈ Icc (t - τ) t, HasDerivWithinAt x (v (x θ)) (Icc (t - τ) t) θ) :
    ODE.IsLocalForwardODESol v Ω x_delayed τ (fun s ↦ x ((t - τ) + s)) := by
  rw [ODE.isLocalForwardODESol_iff]
  refine ⟨hτ, by simp [hx0], ?_, ?_⟩
  · intro s hs
    apply hxΩ
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    have hθ : (t - τ) + s ∈ Icc (t - τ) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hφ : HasDerivWithinAt (fun r : ℝ ↦ (t - τ) + r) 1 (Icc 0 τ) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 τ)).const_add (t - τ)
    have hmaps : MapsTo (fun r : ℝ ↦ (t - τ) + r) (Icc 0 τ) (Icc (t - τ) t) := by
      intro r hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simpa [Function.comp_def] using (hxd ((t - τ) + s) hθ).scomp s hφ hmaps

/-- **Example 4** (Eq. (36)): When the delay-free closed-loop vector field
`sys.closedLoopField A` is locally Lipschitz on `Ω` and both the true trajectory `x` and the
model-based predictor trajectory `x_p` solve the closed-loop ODE inside `Ω` on `[t - τ, t]`
from the same delayed measurement `x(t - τ) = x_delayed`, the predicted state matches the true
state exactly (`x_p(t) = x(t)`), so both the prediction error and input disturbance vanish. -/
theorem model_predictor_exact_of_locallyLipschitz {n m : ℕ} (sys : CompartmentalSystem n m)
    (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    (hLip : LocallyLipschitzOn Ω (sys.closedLoopField A))
    {t τ : ℝ} {x_delayed : (Fin n → ℝ) × (Fin m → ℝ)}
    {x xp : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hτ : 0 ≤ τ) (hx_init : x (t - τ) = x_delayed)
    (hxΩ : ∀ θ ∈ Icc (t - τ) t, x θ ∈ Ω)
    (hxd : ∀ θ ∈ Icc (t - τ) t,
      HasDerivWithinAt x (sys.closedLoopField A (x θ)) (Icc (t - τ) t) θ)
    (hxp : IsPredictorTrajectory sys A t τ x_delayed xp)
    (hxpΩ : ∀ θ ∈ Icc (t - τ) t, xp θ ∈ Ω) :
    xp t = x t ∧ predictionError (xp t) (x t) = 0 ∧ inputDisturbance A (xp t) (x t) = 0 := by
  have hx_sol : ODE.IsLocalForwardODESol (sys.closedLoopField A) Ω x_delayed τ
      (fun s ↦ x ((t - τ) + s)) :=
    isLocalForwardODESol_shift_of_Icc hτ hx_init hxΩ hxd
  have hxp_sol : ODE.IsLocalForwardODESol (sys.closedLoopField A) Ω x_delayed τ
      (fun s ↦ xp ((t - τ) + s)) :=
    isLocalForwardODESol_shift_of_Icc hxp.1 hxp.2.1 hxpΩ hxp.2.2
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hLip hxp_sol hx_sol (right_mem_Icc.mpr hτ)
  have hxpt : xp t = x t := by simpa [sub_add_cancel] using heq
  exact ⟨hxpt, by simp [hxpt], by simp [hxpt]⟩

private lemma eq_of_Icc_subinterval {n m : ℕ} {sys : CompartmentalSystem n m}
    {A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    (hLip : LocallyLipschitzOn Ω (sys.closedLoopField A))
    {a b : ℝ} (hab : a ≤ b) {x y : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hxy : x a = y a)
    (hxΩ : ∀ θ ∈ Icc a b, x θ ∈ Ω)
    (hxd : ∀ θ ∈ Icc a b, HasDerivWithinAt x (sys.closedLoopField A (x θ)) (Icc a b) θ)
    (hyΩ : ∀ θ ∈ Icc a b, y θ ∈ Ω)
    (hyd : ∀ θ ∈ Icc a b, HasDerivWithinAt y (sys.closedLoopField A (y θ)) (Icc a b) θ) :
    x b = y b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 : ODE.IsLocalForwardODESol (sys.closedLoopField A) Ω (x a) (b - a)
      (fun s ↦ x ((b - (b - a)) + s)) :=
    isLocalForwardODESol_shift_of_Icc hba (by simp [sub_sub_cancel])
      (fun θ hθ ↦ hxΩ θ ⟨by linarith [hθ.1], hθ.2⟩)
      (fun θ hθ ↦ (hxd θ ⟨by linarith [hθ.1], hθ.2⟩).mono
        (fun _ hs ↦ ⟨by linarith [hs.1], hs.2⟩))
  have h2 : ODE.IsLocalForwardODESol (sys.closedLoopField A) Ω (x a) (b - a)
      (fun s ↦ y ((b - (b - a)) + s)) :=
    isLocalForwardODESol_shift_of_Icc hba (by simp [sub_sub_cancel, hxy])
      (fun θ hθ ↦ hyΩ θ ⟨by linarith [hθ.1], hθ.2⟩)
      (fun θ hθ ↦ (hyd θ ⟨by linarith [hθ.1], hθ.2⟩).mono
        (fun _ hs ↦ ⟨by linarith [hs.1], hs.2⟩))
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hLip h1 h2 (right_mem_Icc.mpr hba)
  simpa [sub_add_cancel] using heq

/-- **Example 4 (Coupled DDE-predictor step-induction exactness)**: Suppose `0 < τ`, `x` solves
the delay-free closed-loop ODE on the initial history `[-τ, 0]`, and for `t ≥ 0`, `x` is driven
by the predictor feedback `u(t) = A(x_p(t)(t))` where each `x_p(t)` integrates Eq. (36) from
`x(t - τ)` over `[t - τ, t]`. Under local Lipschitz regularity of `sys.closedLoopField A` and
`(f, g, q, r)` and continuity of `A` on `Ω`, step induction over `[k τ, (k + 1) τ]` proves
`x_p(t)(t) = x(t)` for all `t ≥ 0`. -/
theorem coupled_predictor_exact_by_step_induction {n m : ℕ} (sys : CompartmentalSystem n m)
    (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    (hLip_cl : LocallyLipschitzOn Ω (sys.closedLoopField A))
    (hLip_f : LocallyLipschitzOn (Prod.fst '' Ω) sys.f)
    (hLip_g : LocallyLipschitzOn (Prod.fst '' Ω) sys.g)
    (hLip_q : LocallyLipschitzOn (Prod.fst '' Ω) sys.q)
    (hLip_r : LocallyLipschitzOn (Prod.snd '' Ω) sys.r)
    (hA_cont : ContinuousOn A Ω)
    {τ : ℝ} (hτ : 0 < τ)
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    {xp : ℝ → ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx_hist_dom : ∀ θ ∈ Icc (-τ) 0, x θ ∈ Ω)
    (hx_hist_ode : ∀ θ ∈ Icc (-τ) 0,
      HasDerivWithinAt x (sys.closedLoopField A (x θ)) (Icc (-τ) 0) θ)
    (hx_fwd_dom : ∀ s ∈ Ici 0, x s ∈ Ω)
    (hx_fwd_ode : ∀ s ∈ Ici 0,
      HasDerivWithinAt x (sys.openLoopField (A (xp s s)) (x s)) (Ici 0) s)
    (hxp : ∀ t ∈ Ici 0, IsPredictorTrajectory sys A t τ (x (t - τ)) (xp t))
    (hxp_dom : ∀ t ∈ Ici 0, ∀ θ ∈ Icc (t - τ) t, xp t θ ∈ Ω) :
    ∀ t, 0 ≤ t →
      xp t t = x t ∧ predictionError (xp t t) (x t) = 0 ∧
        inputDisturbance A (xp t t) (x t) = 0 := by
  have hstep : ∀ k : ℕ,
      (∀ θ ∈ Icc (-τ) ((k : ℝ) * τ),
        x θ ∈ Ω ∧ HasDerivWithinAt x (sys.closedLoopField A (x θ)) (Icc (-τ) ((k : ℝ) * τ)) θ) ∧
      (∀ t ∈ Icc 0 ((k : ℝ) * τ), xp t t = x t) := by
    intro k
    induction k with
    | zero =>
        have hIcc0 : Icc (-τ) ((0 : ℕ) * τ) = Icc (-τ) 0 := by simp
        refine ⟨fun θ hθ ↦ ?_, fun t ht ↦ ?_⟩
        · rw [hIcc0] at hθ ⊢
          exact ⟨hx_hist_dom θ hθ, hx_hist_ode θ hθ⟩
        · have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
          subst ht0
          have h0 := model_predictor_exact_of_locallyLipschitz sys A hLip_cl hτ.le rfl
            (fun θ hθ ↦ hx_hist_dom θ (by simpa using hθ))
            (fun θ hθ ↦ by
              have hθ' : θ ∈ Icc (-τ) 0 := by simpa using hθ
              convert hx_hist_ode θ hθ' using 2
              simp)
            (hxp 0 (mem_Ici.mpr le_rfl))
            (fun θ hθ ↦ hxp_dom 0 (mem_Ici.mpr le_rfl) θ hθ)
          exact h0.1
    | succ k ih =>
        obtain ⟨ih_ode, ih_xp⟩ := ih
        set a : ℝ := (k : ℝ) * τ
        set b : ℝ := ((k + 1 : ℕ) : ℝ) * τ
        have ha_nonneg : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hτ.le
        have hb_eq : b = a + τ := by
          dsimp [a, b]
          push_cast
          ring
        have hab : a ≤ b := by linarith
        have hb_nonneg : 0 ≤ b := le_trans ha_nonneg hab
        let y : ℝ → (Fin n → ℝ) × (Fin m → ℝ) := xp b
        have hy_prop := hxp b hb_nonneg
        have hy_dom : ∀ θ ∈ Icc a b, y θ ∈ Ω := fun θ hθ ↦
          hxp_dom b hb_nonneg θ ⟨by linarith [hθ.1, hb_eq], hθ.2⟩
        have hy_ode : ∀ θ ∈ Icc a b,
            HasDerivWithinAt y (sys.closedLoopField A (y θ)) (Icc a b) θ := fun θ hθ ↦
          (hy_prop.2.2 θ ⟨by linarith [hθ.1, hb_eq], hθ.2⟩).mono
            (fun _ hs ↦ ⟨by linarith [hs.1, hb_eq], hs.2⟩)
        have hy_a : y a = x a := by
          have : b - τ = a := by linarith [hb_eq]
          simpa [y, this] using hy_prop.2.1
        have hxp_eq_y : ∀ s ∈ Icc a b, xp s s = y s := by
          intro s hs
          have hs_nonneg : 0 ≤ s := le_trans ha_nonneg hs.1
          have hxs := hxp s hs_nonneg
          have hxs_dom := hxp_dom s hs_nonneg
          have hxa_eq : xp s a = x a := by
            have ha_mem : a ∈ Icc (s - τ) s := ⟨by linarith [hs.2, hb_eq], hs.1⟩
            have hs_sub_a : s - τ ≤ a := ha_mem.1
            have hneg_le : -τ ≤ s - τ := by linarith [hs.1, ha_nonneg]
            exact eq_of_Icc_subinterval hLip_cl hs_sub_a hxs.2.1
              (fun θ hθ ↦ hxs_dom θ ⟨hθ.1, hθ.2.trans hs.1⟩)
              (fun θ hθ ↦ (hxs.2.2 θ ⟨hθ.1, hθ.2.trans hs.1⟩).mono
                (fun _ hw ↦ ⟨hw.1, hw.2.trans hs.1⟩))
              (fun θ hθ ↦ (ih_ode θ ⟨hneg_le.trans hθ.1, hθ.2⟩).1)
              (fun θ hθ ↦ (ih_ode θ ⟨hneg_le.trans hθ.1, hθ.2⟩).2.mono
                (fun _ hw ↦ ⟨hneg_le.trans hw.1, hw.2⟩))
          exact eq_of_Icc_subinterval hLip_cl hs.1 (hxa_eq.trans hy_a.symm)
            (fun θ hθ ↦ hxs_dom θ ⟨by linarith [hs.2, hb_eq, hθ.1], hθ.2⟩)
            (fun θ hθ ↦ (hxs.2.2 θ ⟨by linarith [hs.2, hb_eq, hθ.1], hθ.2⟩).mono
              (fun _ hw ↦ ⟨by linarith [hs.2, hb_eq, hw.1], hw.2⟩))
            (fun θ hθ ↦ hy_dom θ ⟨hθ.1, hθ.2.trans hs.2⟩)
            (fun θ hθ ↦ (hy_ode θ ⟨hθ.1, hθ.2.trans hs.2⟩).mono
              (fun _ hw ↦ ⟨hw.1, hw.2.trans hs.2⟩))
        have hx_cont : ContinuousOn x (Icc a b) := fun s hs ↦
          ((hx_fwd_ode s (le_trans ha_nonneg hs.1)).continuousWithinAt).mono
            (fun _ hw ↦ le_trans ha_nonneg hw.1)
        have hy_cont : ContinuousOn y (Icc a b) := fun s hs ↦
          (hy_ode s hs).continuousWithinAt
        let K : Set ((Fin n → ℝ) × (Fin m → ℝ)) := (x '' Icc a b) ∪ (y '' Icc a b)
        have hK_comp : IsCompact K :=
          (isCompact_Icc.image_of_continuousOn hx_cont).union
            (isCompact_Icc.image_of_continuousOn hy_cont)
        have hK_sub : K ⊆ Ω := union_subset
          (by rintro _ ⟨s, hs, rfl⟩; exact hx_fwd_dom s (le_trans ha_nonneg hs.1))
          (by rintro _ ⟨s, hs, rfl⟩; exact hy_dom s hs)
        let K₁ : Set (Fin n → ℝ) := Prod.fst '' K
        let K₂ : Set (Fin m → ℝ) := Prod.snd '' K
        have hK₁_comp : IsCompact K₁ := hK_comp.image continuous_fst
        have hK₂_comp : IsCompact K₂ := hK_comp.image continuous_snd
        have hK₁_sub : K₁ ⊆ Prod.fst '' Ω := image_mono hK_sub
        have hK₂_sub : K₂ ⊆ Prod.snd '' Ω := image_mono hK_sub
        obtain ⟨Lf, hLf⟩ := (hLip_f.mono hK₁_sub).exists_lipschitzOnWith_of_compact hK₁_comp
        obtain ⟨Lg, hLg⟩ := (hLip_g.mono hK₁_sub).exists_lipschitzOnWith_of_compact hK₁_comp
        obtain ⟨Lq, hLq⟩ := (hLip_q.mono hK₁_sub).exists_lipschitzOnWith_of_compact hK₁_comp
        obtain ⟨Lr, hLr⟩ := (hLip_r.mono hK₂_sub).exists_lipschitzOnWith_of_compact hK₂_comp
        have hu_cont : ContinuousOn (fun s ↦ |A (y s)|) (Icc a b) :=
          (hA_cont.comp hy_cont hy_dom).abs
        have hu_bdd : BddAbove ((fun s ↦ |A (y s)|) '' Icc a b) :=
          (isCompact_Icc.image_of_continuousOn hu_cont).bddAbove
        obtain ⟨M_raw, hM_raw⟩ := hu_bdd
        let M : ℝ := max M_raw 0
        have hM_nonneg : 0 ≤ M := le_max_right _ _
        have hu_le : ∀ s ∈ Icc a b, |A (y s)| ≤ M := fun s hs ↦
          (hM_raw ⟨s, hs, rfl⟩).trans (le_max_left _ _)
        let Mnn : NNReal := ⟨M, hM_nonneg⟩
        let L : NNReal := max (Lf + Mnn * Lg) (Lq + Lr)
        have hL_lip : ∀ s ∈ Ico a b,
            LipschitzOnWith L (fun z ↦ sys.openLoopField (A (y s)) z) K := by
          intro s hs
          rw [lipschitzOnWith_iff_norm_sub_le]
          intro z₁ hz₁ z₂ hz₂
          have hz₁_1 : z₁.1 ∈ K₁ := ⟨z₁, hz₁, rfl⟩
          have hz₂_1 : z₂.1 ∈ K₁ := ⟨z₂, hz₂, rfl⟩
          have hz₁_2 : z₁.2 ∈ K₂ := ⟨z₁, hz₁, rfl⟩
          have hz₂_2 : z₂.2 ∈ K₂ := ⟨z₂, hz₂, rfl⟩
          have hf_b : ‖sys.f z₁.1 - sys.f z₂.1‖ ≤ (Lf : ℝ) * ‖z₁.1 - z₂.1‖ :=
            (lipschitzOnWith_iff_norm_sub_le.mp hLf) hz₁_1 hz₂_1
          have hg_b : ‖sys.g z₁.1 - sys.g z₂.1‖ ≤ (Lg : ℝ) * ‖z₁.1 - z₂.1‖ :=
            (lipschitzOnWith_iff_norm_sub_le.mp hLg) hz₁_1 hz₂_1
          have hq_b : ‖sys.q z₁.1 - sys.q z₂.1‖ ≤ (Lq : ℝ) * ‖z₁.1 - z₂.1‖ :=
            (lipschitzOnWith_iff_norm_sub_le.mp hLq) hz₁_1 hz₂_1
          have hr_b : ‖sys.r z₁.2 - sys.r z₂.2‖ ≤ (Lr : ℝ) * ‖z₁.2 - z₂.2‖ :=
            (lipschitzOnWith_iff_norm_sub_le.mp hLr) hz₁_2 hz₂_2
          have h1 : ‖(sys.openLoopField (A (y s)) z₁ -
              sys.openLoopField (A (y s)) z₂).1‖ ≤ (L : ℝ) * ‖z₁ - z₂‖ := by
            have heq : (sys.openLoopField (A (y s)) z₁ - sys.openLoopField (A (y s)) z₂).1 =
                (sys.f z₁.1 - sys.f z₂.1) + A (y s) • (sys.g z₁.1 - sys.g z₂.1) := by
              simp only [Prod.fst_sub, CompartmentalSystem.openLoopField_fst, smul_sub]
              abel
            rw [heq]
            have hnorm1 : ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ := norm_fst_le (z₁ - z₂)
            have hus : |A (y s)| ≤ M := hu_le s (Ico_subset_Icc_self hs)
            calc
              ‖(sys.f z₁.1 - sys.f z₂.1) + A (y s) • (sys.g z₁.1 - sys.g z₂.1)‖
                  ≤ ‖sys.f z₁.1 - sys.f z₂.1‖ + ‖A (y s) • (sys.g z₁.1 - sys.g z₂.1)‖ :=
                norm_add_le _ _
              _ = ‖sys.f z₁.1 - sys.f z₂.1‖ + |A (y s)| * ‖sys.g z₁.1 - sys.g z₂.1‖ := by
                rw [norm_smul, Real.norm_eq_abs]
              _ ≤ (Lf : ℝ) * ‖z₁.1 - z₂.1‖ + M * ((Lg : ℝ) * ‖z₁.1 - z₂.1‖) := by
                gcongr
              _ = ((Lf : ℝ) + M * (Lg : ℝ)) * ‖z₁.1 - z₂.1‖ := by ring
              _ ≤ (L : ℝ) * ‖z₁ - z₂‖ := by
                have hcoeff : (Lf : ℝ) + M * (Lg : ℝ) ≤ (L : ℝ) := by
                  exact_mod_cast le_max_left (Lf + Mnn * Lg) (Lq + Lr)
                exact mul_le_mul hcoeff hnorm1 (norm_nonneg _) L.coe_nonneg
          have h2 : ‖(sys.openLoopField (A (y s)) z₁ -
              sys.openLoopField (A (y s)) z₂).2‖ ≤ (L : ℝ) * ‖z₁ - z₂‖ := by
            have heq : (sys.openLoopField (A (y s)) z₁ - sys.openLoopField (A (y s)) z₂).2 =
                (sys.q z₁.1 - sys.q z₂.1) + (sys.r z₁.2 - sys.r z₂.2) := by
              simp only [Prod.snd_sub, CompartmentalSystem.openLoopField_snd]
              abel
            rw [heq]
            have hnorm1 : ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ := norm_fst_le (z₁ - z₂)
            have hnorm2 : ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ := norm_snd_le (z₁ - z₂)
            calc
              ‖(sys.q z₁.1 - sys.q z₂.1) + (sys.r z₁.2 - sys.r z₂.2)‖
                  ≤ ‖sys.q z₁.1 - sys.q z₂.1‖ + ‖sys.r z₁.2 - sys.r z₂.2‖ := norm_add_le _ _
              _ ≤ (Lq : ℝ) * ‖z₁.1 - z₂.1‖ + (Lr : ℝ) * ‖z₁.2 - z₂.2‖ := add_le_add hq_b hr_b
              _ ≤ (Lq : ℝ) * ‖z₁ - z₂‖ + (Lr : ℝ) * ‖z₁ - z₂‖ := by gcongr
              _ = ((Lq : ℝ) + (Lr : ℝ)) * ‖z₁ - z₂‖ := by ring
              _ ≤ (L : ℝ) * ‖z₁ - z₂‖ := by
                have hcoeff : (Lq : ℝ) + (Lr : ℝ) ≤ (L : ℝ) := by
                  exact_mod_cast le_max_right (Lf + Mnn * Lg) (Lq + Lr)
                exact mul_le_mul hcoeff le_rfl (norm_nonneg _) L.coe_nonneg
          rw [Prod.norm_def]
          exact max_le h1 h2
        have heq_xy : EqOn x y (Icc a b) := by
          refine ODE_solution_unique_of_mem_Icc_right (v := fun s z ↦ sys.openLoopField (A (y s)) z)
            (s := fun _ ↦ K) hL_lip hx_cont ?_ (fun s hs ↦ Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩)
            hy_cont ?_ (fun s hs ↦ Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩) hy_a.symm
          · intro s hs
            have hs_icc := Ico_subset_Icc_self hs
            have hderiv := (hx_fwd_ode s (le_trans ha_nonneg hs.1)).mono
              (Ici_subset_Ici.mpr (le_trans ha_nonneg hs.1))
            rwa [hxp_eq_y s hs_icc] at hderiv
          · intro s hs
            have hmem : Icc a b ∈ 𝓝[Ici s] s :=
              mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
                fun _ (hw : _ ∈ Ici s ∩ Iio b) ↦ ⟨le_trans hs.1 hw.1, hw.2.le⟩
            have hderiv := (hy_ode s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem
            simpa only [CompartmentalSystem.closedLoopField_def,
              CompartmentalSystem.openLoopField_def] using hderiv
        have hneg_le_a : -τ ≤ a := by linarith
        refine ⟨fun θ hθ ↦ ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
        · by_cases hle : θ ≤ a
          · exact (ih_ode θ ⟨hθ.1, hle⟩).1
          · exact hx_fwd_dom θ (le_trans ha_nonneg (not_le.mp hle).le)
        · have hd_left : ∀ θ' ∈ Icc (-τ) a,
              HasDerivWithinAt x (sys.closedLoopField A (x θ')) (Icc (-τ) a) θ' :=
            fun θ' hθ' ↦ (ih_ode θ' hθ').2
          have hd_right : ∀ θ' ∈ Icc a b,
              HasDerivWithinAt x (sys.closedLoopField A (x θ')) (Icc a b) θ' := by
            intro θ' hθ'
            rw [heq_xy hθ']
            exact (hy_ode θ' hθ').congr (fun _ hw ↦ heq_xy hw) (heq_xy hθ')
          rcases lt_trichotomy θ a with hlt | rfl | hgt
          · have hmem : Icc (-τ) a ∈ 𝓝[Icc (-τ) b] θ :=
              mem_of_superset (inter_mem_nhdsWithin (Icc (-τ) b) (Iio_mem_nhds hlt))
                fun _ (hw : _ ∈ Icc (-τ) b ∩ Iio a) ↦ ⟨hw.1.1, hw.2.le⟩
            exact (hd_left θ ⟨hθ.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem
          · have hU : Icc (-τ) a ∪ Icc a b = Icc (-τ) b := Icc_union_Icc_eq_Icc hneg_le_a hab
            rw [← hU]
            exact (hd_left a ⟨hneg_le_a, le_rfl⟩).union (hd_right a ⟨le_rfl, hab⟩)
          · have hmem : Icc a b ∈ 𝓝[Icc (-τ) b] θ :=
              mem_of_superset (inter_mem_nhdsWithin (Icc (-τ) b) (Ioi_mem_nhds hgt))
                fun _ (hw : _ ∈ Icc (-τ) b ∩ Ioi a) ↦ ⟨hw.2.le, hw.1.2⟩
            exact (hd_right θ ⟨hgt.le, hθ.2⟩).mono_of_mem_nhdsWithin hmem
        · by_cases hle : t ≤ a
          · exact ih_xp t ⟨ht.1, hle⟩
          · have hmem : t ∈ Icc a b := ⟨(not_le.mp hle).le, ht.2⟩
            exact (hxp_eq_y t hmem).trans (heq_xy hmem).symm
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (t / τ)
  have htk : t ≤ (k : ℝ) * τ := ((div_lt_iff₀ hτ).mp hk).le
  have hxpt : xp t t = x t := (hstep k).2 t ⟨ht, htk⟩
  exact ⟨hxpt, by simp [hxpt], by simp [hxpt]⟩

/-! ## 5. Concrete Witnesses, Sharpness, and Counterexamples -/

/-- Non-degenerate US COVID-19 SIR state witness belonging to both the nominal safe set
`I ≤ 200000` and the disturbance-inflated safe set for any `δ ≥ 0`, `α > 0`, and `M_g ≥ 0`. -/
theorem usCovidSIR_mem_inflatedSafeSet {δ α Mg : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α) (hMg : 0 ≤ Mg) :
    ((![30 * 10 ^ 6, 100000] : Fin 2 → ℝ), (![2900000] : Fin 1 → ℝ)) ∈
      inflatedSafeSet (multiplicativeBarrier 1 200000) δ α Mg := by
  refine safeSet_subset_inflatedSafeSet (multiplicativeBarrier 1 200000) hδ hα hMg ?_
  rw [mem_safeSet_iff, multiplicativeBarrier_apply]
  norm_num

/-- **Counterexample to pointwise Eq. (33)**: interpreting `‖g_i(w(t))‖_∞` pointwise as
`|g_i(w)|` violates forward invariance. For `f(w) = 1 - w`, `g(w) = 2w - 3`, `C = 1`, `α = 1`,
`u = 0`, `d = -1`, `δ = 1`, the trajectory `w(t) = (4 + 2e^{-3t})/3` satisfies Eq. (31),
nominal safety Eq. (11), and `h_pt(x(0)) = 0`, yet `h_pt(x(1)) < 0`. -/
theorem pointwise_inflatedBarrier_not_invariant :
    ∃ (sys : CompartmentalSystem 1 0) (u d : ℝ → ℝ)
      (x₀ : (Fin 1 → ℝ) × (Fin 0 → ℝ)) (x : ℝ → (Fin 1 → ℝ) × (Fin 0 → ℝ)),
      ODE.IsGlobalODESolutionIci (sys.disturbedField u d) x₀ x ∧
      (∀ t, 0 ≤ t → 0 ≤ -(sys.f (x t).1 0 - 1 * (1 - (x t).1 0)) - sys.g (x t).1 0 * u t) ∧
      (∀ t, 0 ≤ t → |d t| ≤ 1) ∧
      0 ≤ multiplicativeBarrier 0 1 x₀ + (1 / 1) * |sys.g x₀.1 0| ∧
      multiplicativeBarrier 0 1 (x 1) + (1 / 1) * |sys.g (x 1).1 0| < 0 := by
  let sys : CompartmentalSystem 1 0 :=
    { f := fun w ↦ ![1 - w 0]
      g := fun w ↦ ![2 * w 0 - 3]
      q := fun _ ↦ ![]
      r := fun z ↦ z }
  let u : ℝ → ℝ := fun _ ↦ 0
  let d : ℝ → ℝ := fun _ ↦ -1
  let w : ℝ → ℝ := fun t ↦ (4 + 2 * Real.exp (-3 * t)) / 3
  let x : ℝ → (Fin 1 → ℝ) × (Fin 0 → ℝ) := fun t ↦ (![w t], ![])
  let x₀ : (Fin 1 → ℝ) × (Fin 0 → ℝ) := (![2], ![])
  refine ⟨sys, u, d, x₀, x, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ContinuousOn.prodMk ?_ continuousOn_const
      refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      dsimp [w]
      fun_prop
    · ext i
      · fin_cases i; simp [x, x₀, w]; norm_num
      · fin_cases i
    · intro t _
      have hw_deriv : HasDerivAt w (-2 * Real.exp (-3 * t)) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (Real.exp (-3 * t) * (-3 * 1)) t :=
          HasDerivAt.exp ((hasDerivAt_id' t).const_mul (-3))
        have hnum := (hasDerivAt_const t (4 : ℝ)).add (hexp.const_mul 2)
        exact (hnum.div_const 3).congr_deriv (by ring)
      have hfst : HasDerivAt (fun s ↦ (x s).1) ![-2 * Real.exp (-3 * t)] t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        simpa [x] using hw_deriv
      have hsnd : HasDerivAt (fun s ↦ (x s).2) ![] t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
      have hprod : HasDerivAt x (![-2 * Real.exp (-3 * t)], ![]) t := hfst.prodMk hsnd
      convert hprod.hasDerivWithinAt using 2
      ext i
      · fin_cases i
        simp [sys, u, d, w, x]
        ring
  · intro t _
    simp [sys, u]
  · intro t _
    simp [d]
  · simp [sys, x₀]
    norm_num
  · have hexp_pos : 0 < Real.exp (-3) := Real.exp_pos _
    have hexp_lt : Real.exp (-3) < 1 / 8 := by
      have he1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have he3 : (8 : ℝ) < Real.exp 3 := by
        have hmul : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          norm_num
        nlinarith
      rw [Real.exp_neg, one_div]
      simpa only [one_div] using
        div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1) (by norm_num) he3
    have hw_val : w 1 = (4 + 2 * Real.exp (-3)) / 3 := by
      dsimp [w]
      ring_nf
    have hw_bound : 2 * w 1 - 3 < 0 := by
      rw [hw_val]
      linarith
    simp only [sys, x, multiplicativeBarrier_apply, Matrix.cons_val_zero, div_one, one_mul]
    rw [abs_of_neg hw_bound, hw_val]
    linarith

/-- **Sharpness of `0 < α` in Theorem 4 (`α < 0`)**: when `α < 0`, `δ > 0`, and `M_g > 0`,
`𝒮` is not contained in `𝒮_d`. -/
theorem inflatedSafeSet_not_superset_of_neg_alpha {δ α Mg : ℝ}
    (hδ : 0 < δ) (hα : α < 0) (hMg : 0 < Mg) :
    ¬ (safeSet (multiplicativeBarrier (n := 1) (m := 0) 0 1) ⊆
      inflatedSafeSet (multiplicativeBarrier 0 1) δ α Mg) := by
  intro hsub
  have hx0 : ((![1] : Fin 1 → ℝ), (![] : Fin 0 → ℝ)) ∈
      safeSet (multiplicativeBarrier (n := 1) (m := 0) 0 1) := by
    simp
  have hmem := hsub hx0
  rw [mem_inflatedSafeSet_iff, multiplicativeBarrier_apply] at hmem
  have hneg : (δ / α) * Mg < 0 := mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hδ hα) hMg
  simp only [Matrix.cons_val_zero, sub_self, zero_add] at hmem
  linarith

/-- **Sharpness of `0 < α` in Theorem 4 (`α = 0`)**: at `α = 0`, `(δ / 0) * M_g = 0` so
`𝒮_d = 𝒮` fails forward invariance under a bounded disturbance `|d(t)| ≤ δ`. -/
theorem inflatedSafeSet_zero_alpha_not_invariant :
    ∃ (sys : CompartmentalSystem 1 0) (u d : ℝ → ℝ)
      (x₀ : (Fin 1 → ℝ) × (Fin 0 → ℝ)) (x : ℝ → (Fin 1 → ℝ) × (Fin 0 → ℝ)),
      ODE.IsGlobalODESolutionIci (sys.disturbedField u d) x₀ x ∧
      (∀ y : (Fin 1 → ℝ) × (Fin 0 → ℝ), |sys.g y.1 0| ≤ 1) ∧
      (∀ t, 0 ≤ t → 0 ≤ -(sys.f (x t).1 0 - 0 * (0 - (x t).1 0)) - sys.g (x t).1 0 * u t) ∧
      (∀ t, 0 ≤ t → |d t| ≤ 1) ∧
      x₀ ∈ inflatedSafeSet (multiplicativeBarrier 0 0) 1 0 1 ∧
      x 1 ∉ inflatedSafeSet (multiplicativeBarrier 0 0) 1 0 1 := by
  let sys : CompartmentalSystem 1 0 :=
    { f := fun _ ↦ ![0]
      g := fun _ ↦ ![1]
      q := fun _ ↦ ![]
      r := fun z ↦ z }
  let u : ℝ → ℝ := fun _ ↦ 0
  let d : ℝ → ℝ := fun _ ↦ 1
  let x : ℝ → (Fin 1 → ℝ) × (Fin 0 → ℝ) := fun t ↦ (![t], ![])
  let x₀ : (Fin 1 → ℝ) × (Fin 0 → ℝ) := (![0], ![])
  refine ⟨sys, u, d, x₀, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ContinuousOn.prodMk ?_ continuousOn_const
      refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      fun_prop
    · ext i
      · fin_cases i; simp [x, x₀]
      · fin_cases i
    · intro t _
      have hfst : HasDerivAt (fun s ↦ (x s).1) ![1] t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        simpa [x] using hasDerivAt_id' t
      have hsnd : HasDerivAt (fun s ↦ (x s).2) ![] t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
      convert (hfst.prodMk hsnd).hasDerivWithinAt using 2
      ext i
      · fin_cases i; simp [sys, u, d]
  · intro _; simp [sys]
  · intro _ _; simp [sys, u]
  · intro _ _; simp [d]
  · simp [x₀]
  · simp [x]

/-- **Joint-hypothesis non-vacuity witness for Theorem 4 (`predictor_feedback_issf`)**:
exhibits a non-degenerate `(2 + 1)`-compartment system, `α = 1`, `δ = 1`, `M_g = 1`,
nonzero control `u = 1/2`, nonzero disturbance `d = -1`, and an initial state
`x₀ ∈ 𝒮_d \ 𝒮` with a global disturbed trajectory remaining in `𝒮_d` for all `t ≥ 0`. -/
theorem exists_predictor_feedback_issf_witness :
    ∃ (sys : CompartmentalSystem 2 1) (u d : ℝ → ℝ)
      (x₀ : (Fin 2 → ℝ) × (Fin 1 → ℝ)) (x : ℝ → (Fin 2 → ℝ) × (Fin 1 → ℝ)),
      ODE.IsGlobalODESolutionIci (sys.disturbedField u d) x₀ x ∧
      (∀ y : (Fin 2 → ℝ) × (Fin 1 → ℝ), |sys.g y.1 1| ≤ 1) ∧
      (∀ t, 0 ≤ t → 0 ≤ -(sys.f (x t).1 1 - 1 * (0 - (x t).1 1)) - sys.g (x t).1 1 * u t) ∧
      (∀ t, 0 ≤ t → |d t| ≤ 1) ∧
      x₀ ∉ safeSet (multiplicativeBarrier 1 0) ∧
      x₀ ∈ inflatedSafeSet (multiplicativeBarrier 1 0) 1 1 1 ∧
      ∀ t, 0 ≤ t → x t ∈ inflatedSafeSet (multiplicativeBarrier 1 0) 1 1 1 := by
  let sys : CompartmentalSystem 2 1 :=
    { f := fun w ↦ ![-w 0, -w 1]
      g := fun _ ↦ ![-1, -1]
      q := fun w ↦ ![w 1]
      r := fun _ ↦ ![0] }
  let u : ℝ → ℝ := fun _ ↦ 1 / 2
  let d : ℝ → ℝ := fun _ ↦ -1
  let w₀ : ℝ → ℝ := fun t ↦ 1 / 2 + (1 / 2 : ℝ) * Real.exp (-t)
  let w₁ : ℝ → ℝ := fun t ↦ 1 / 2 - (1 / 4 : ℝ) * Real.exp (-t)
  let z₀ : ℝ → ℝ := fun t ↦ t / 2 + (1 / 4 : ℝ) * Real.exp (-t)
  let x : ℝ → (Fin 2 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (![w₀ t, w₁ t], ![z₀ t])
  let x₀ : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (![1, 1 / 4], ![1 / 4])
  have hsol : ODE.IsGlobalODESolutionIci (sys.disturbedField u d) x₀ x := by
    refine ⟨?_, ?_, ?_⟩
    · refine ContinuousOn.prodMk ?_ ?_
      · refine continuousOn_pi.mpr fun i ↦ ?_
        fin_cases i
        · dsimp [w₀]; fun_prop
        · dsimp [w₁]; fun_prop
      · refine continuousOn_pi.mpr fun j ↦ ?_
        fin_cases j
        dsimp [z₀]; fun_prop
    · ext i
      · fin_cases i
        · simp [x, x₀, w₀]; norm_num
        · simp [x, x₀, w₁]; norm_num
      · fin_cases i
        simp [x, x₀, z₀]
    · intro t _
      have hw₀_d : HasDerivAt w₀ (-(1 / 2 : ℝ) * Real.exp (-t)) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
          HasDerivAt.exp (hasDerivAt_id' t).neg
        exact ((hasDerivAt_const t (1 / 2 : ℝ)).add (hexp.const_mul (1 / 2 : ℝ))).congr_deriv
          (by ring)
      have hw₁_d : HasDerivAt w₁ ((1 / 4 : ℝ) * Real.exp (-t)) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
          HasDerivAt.exp (hasDerivAt_id' t).neg
        exact ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hexp.const_mul (1 / 4 : ℝ))).congr_deriv
          (by ring)
      have hz₀_d : HasDerivAt z₀ (1 / 2 - (1 / 4 : ℝ) * Real.exp (-t)) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
          HasDerivAt.exp (hasDerivAt_id' t).neg
        exact (((hasDerivAt_id' t).div_const 2).add (hexp.const_mul (1 / 4 : ℝ))).congr_deriv
          (by ring)
      have hfst : HasDerivAt (fun s ↦ (x s).1)
          ![-(1 / 2 : ℝ) * Real.exp (-t), (1 / 4 : ℝ) * Real.exp (-t)] t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · simpa [x] using hw₀_d
        · simpa [x] using hw₁_d
      have hsnd : HasDerivAt (fun s ↦ (x s).2)
          ![1 / 2 - (1 / 4 : ℝ) * Real.exp (-t)] t := by
        rw [hasDerivAt_pi]
        intro j
        fin_cases j
        simpa [x] using hz₀_d
      convert (hfst.prodMk hsnd).hasDerivWithinAt using 2
      · ext i
        fin_cases i
        · simp [sys, u, d, w₀, x]; ring
        · simp [sys, u, d, w₁, x]; ring
      · ext j
        fin_cases j
        simp [sys, w₁, x]
  have hg_b : ∀ y : (Fin 2 → ℝ) × (Fin 1 → ℝ), |sys.g y.1 1| ≤ 1 := by
    intro _; simp [sys]
  have hsafe : ∀ t, 0 ≤ t →
      0 ≤ -(sys.f (x t).1 1 - 1 * (0 - (x t).1 1)) - sys.g (x t).1 1 * u t := by
    intro _ _; simp [sys, u]
  have hd_b : ∀ t, 0 ≤ t → |d t| ≤ 1 := by intro _ _; simp [d]
  have hx₀_out : x₀ ∉ safeSet (multiplicativeBarrier 1 0) := by
    simp [x₀]
  have hx₀_in : x₀ ∈ inflatedSafeSet (multiplicativeBarrier 1 0) 1 1 1 := by
    simp [x₀]; norm_num
  exact ⟨sys, u, d, x₀, x, hsol, hg_b, hsafe, hd_b, hx₀_out, hx₀_in,
    predictor_feedback_issf sys 1 zero_lt_one zero_le_one zero_le_one hsol
      (Ω := Set.univ) (fun _ _ ↦ trivial) (fun y _ ↦ hg_b y) hsafe hd_b hx₀_in⟩

/-- **Joint-hypothesis non-vacuity witness for Example 4**
(`coupled_predictor_exact_by_step_induction`): exhibits a non-degenerate `(2 + 1)`-compartment
system, nonzero feedback `A`, delay `τ = 1`, and a coupled closed-loop / predictor trajectory
`(x, x_p)` satisfying all hypotheses of `coupled_predictor_exact_by_step_induction` on
`Ω = Set.univ`. -/
theorem exists_coupled_predictor_witness :
    ∃ (sys : CompartmentalSystem 2 1) (A : (Fin 2 → ℝ) × (Fin 1 → ℝ) → ℝ)
      (x : ℝ → (Fin 2 → ℝ) × (Fin 1 → ℝ)) (xp : ℝ → ℝ → (Fin 2 → ℝ) × (Fin 1 → ℝ)),
      LocallyLipschitzOn Set.univ (sys.closedLoopField A) ∧
      LocallyLipschitzOn (Prod.fst '' (Set.univ : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)))) sys.f ∧
      LocallyLipschitzOn (Prod.fst '' (Set.univ : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)))) sys.g ∧
      LocallyLipschitzOn (Prod.fst '' (Set.univ : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)))) sys.q ∧
      LocallyLipschitzOn (Prod.snd '' (Set.univ : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)))) sys.r ∧
      ContinuousOn A Set.univ ∧
      (∀ θ ∈ Icc (-1 : ℝ) 0,
        HasDerivWithinAt x (sys.closedLoopField A (x θ)) (Icc (-1 : ℝ) 0) θ) ∧
      (∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt x (sys.openLoopField (A (xp s s)) (x s)) (Ici (0 : ℝ)) s) ∧
      (∀ t ∈ Ici (0 : ℝ), IsPredictorTrajectory sys A t 1 (x (t - 1)) (xp t)) ∧
      ∀ t, 0 ≤ t → xp t t = x t := by
  let sys : CompartmentalSystem 2 1 :=
    { f := fun w ↦ ![-w 0, -w 1]
      g := fun _ ↦ ![-1, -1]
      q := fun w ↦ ![w 1]
      r := fun _ ↦ ![0] }
  let A : (Fin 2 → ℝ) × (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
  let w₀ : ℝ → ℝ := fun t ↦ -1 + Real.exp (-t)
  let z₀ : ℝ → ℝ := fun t ↦ -t - Real.exp (-t)
  let x : ℝ → (Fin 2 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (![w₀ t, w₀ t], ![z₀ t])
  let xp : ℝ → ℝ → (Fin 2 → ℝ) × (Fin 1 → ℝ) := fun _ ↦ x
  have hLip_f : LocallyLipschitzOn (Prod.fst '' (Set.univ : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))))
      sys.f := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun w₁ w₂ ↦
      ?_).locallyLipschitz.locallyLipschitzOn
    simp only [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    fin_cases i <;>
      simpa [sys, Real.dist_eq, abs_neg, neg_sub_neg] using
        (norm_le_pi_norm (w₁ - w₂) _).trans_eq (dist_eq_norm w₁ w₂).symm
  have hLip_g : LocallyLipschitzOn (Prod.fst '' (Set.univ : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))))
      sys.g :=
    (LipschitzWith.const (![-1, -1] : Fin 2 → ℝ)).locallyLipschitz.locallyLipschitzOn
  have hLip_q : LocallyLipschitzOn (Prod.fst '' (Set.univ : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))))
      sys.q := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun w₁ w₂ ↦
      ?_).locallyLipschitz.locallyLipschitzOn
    simp only [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro j
    fin_cases j
    simpa [sys, Real.dist_eq] using
      (norm_le_pi_norm (w₁ - w₂) 1).trans_eq (dist_eq_norm w₁ w₂).symm
  have hLip_r : LocallyLipschitzOn (Prod.snd '' (Set.univ : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))))
      sys.r :=
    (LipschitzWith.const (![0] : Fin 1 → ℝ)).locallyLipschitz.locallyLipschitzOn
  have hLip_cl : LocallyLipschitzOn Set.univ (sys.closedLoopField A) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ ↦
      ?_).locallyLipschitz.locallyLipschitzOn
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
    refine ⟨le_max_of_le_left ?_, le_max_of_le_left ?_⟩
    · rw [dist_pi_le_iff dist_nonneg]
      intro i
      fin_cases i
      · simp only [CompartmentalSystem.closedLoopField_fst, sys, A, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, one_mul, Fin.zero_eta, Matrix.cons_val_zero, Real.dist_eq]
        rw [show -x₁.1 0 + -1 - (-x₂.1 0 + -1) = -(x₁.1 0 - x₂.1 0) by ring, abs_neg]
        exact (norm_le_pi_norm (x₁.1 - x₂.1) 0).trans_eq (dist_eq_norm x₁.1 x₂.1).symm
      · simp only [CompartmentalSystem.closedLoopField_fst, sys, A, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, one_mul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.dist_eq]
        rw [show -x₁.1 1 + -1 - (-x₂.1 1 + -1) = -(x₁.1 1 - x₂.1 1) by ring, abs_neg]
        exact (norm_le_pi_norm (x₁.1 - x₂.1) 1).trans_eq (dist_eq_norm x₁.1 x₂.1).symm
    · rw [dist_pi_le_iff dist_nonneg]
      intro j
      fin_cases j
      simp only [CompartmentalSystem.closedLoopField_snd, sys, Pi.add_apply, Fin.zero_eta,
        Matrix.cons_val_zero, add_zero, Real.dist_eq]
      exact (norm_le_pi_norm (x₁.1 - x₂.1) 1).trans_eq (dist_eq_norm x₁.1 x₂.1).symm
  have hx_ode : ∀ t : ℝ, HasDerivAt x (sys.closedLoopField A (x t)) t := by
    intro t
    have hw₀_d : HasDerivAt w₀ (-Real.exp (-t)) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
        HasDerivAt.exp (hasDerivAt_id' t).neg
      exact ((hasDerivAt_const t (-1 : ℝ)).add hexp).congr_deriv (by ring)
    have hz₀_d : HasDerivAt z₀ (-1 + Real.exp (-t)) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
        HasDerivAt.exp (hasDerivAt_id' t).neg
      exact ((hasDerivAt_id' t).neg.sub hexp).congr_deriv (by ring)
    have hfst : HasDerivAt (fun s ↦ (x s).1) ![-Real.exp (-t), -Real.exp (-t)] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i <;> simpa [x] using hw₀_d
    have hsnd : HasDerivAt (fun s ↦ (x s).2) ![-1 + Real.exp (-t)] t := by
      rw [hasDerivAt_pi]
      intro j
      fin_cases j
      simpa [x] using hz₀_d
    convert hfst.prodMk hsnd using 2
    · ext i
      fin_cases i <;> simp [sys, A, w₀, x]
    · ext j
      fin_cases j
      simp [sys, w₀, x]
  have hx_hist : ∀ θ ∈ Icc (-1 : ℝ) 0,
      HasDerivWithinAt x (sys.closedLoopField A (x θ)) (Icc (-1 : ℝ) 0) θ :=
    fun θ _ ↦ (hx_ode θ).hasDerivWithinAt
  have hx_fwd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (sys.openLoopField (A (xp s s)) (x s)) (Ici (0 : ℝ)) s :=
    fun s _ ↦ (hx_ode s).hasDerivWithinAt
  have hxp : ∀ t ∈ Ici (0 : ℝ), IsPredictorTrajectory sys A t 1 (x (t - 1)) (xp t) :=
    fun _ _ ↦ ⟨zero_le_one, rfl, fun θ _ ↦ (hx_ode θ).hasDerivWithinAt⟩
  refine ⟨sys, A, x, xp, hLip_cl, hLip_f, hLip_g, hLip_q, hLip_r, continuousOn_const,
    hx_hist, hx_fwd, hxp, fun t ht ↦ ?_⟩
  exact (coupled_predictor_exact_by_step_induction sys A hLip_cl hLip_f hLip_g hLip_q hLip_r
    continuousOn_const zero_lt_one (fun _ _ ↦ trivial) hx_hist (fun _ _ ↦ trivial) hx_fwd hxp
    (fun _ _ _ _ ↦ trivial) t ht).1

end Papers.arxiv_2009_10262
