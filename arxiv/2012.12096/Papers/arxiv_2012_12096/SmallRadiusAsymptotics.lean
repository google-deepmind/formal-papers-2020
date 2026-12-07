module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel Sasorov, "Persistent
   fluctuations of the swarm size of Brownian bees", arXiv:2012.12096 (v3),
   https://arxiv.org/abs/2012.12096v3, DOI: https://doi.org/10.1103/PhysRevE.103.032140. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12096.Defs
import Papers.arxiv_2012_12096.SteadyState
import Papers.arxiv_2012_12096.NearSteadyAsymptotics
import Papers.arxiv_2012_12096.NumericalBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-Radius Scaling Duality and Rate Asymptotics in $d$ Dimensions

Formalization of Section III.B (Eqs. (10),
(59)--(68)) of Baruch Meerson and Pavel Sasorov, *Persistent
fluctuations of the swarm size of Brownian bees* (`arXiv:2012.12096v3`, Phys. Rev. E 103, 032140,
2021).

## Main declarations

* `radialLaplacian_rescaled_momentum`, `radialLaplacian_rescaled_density`: Exact radial scaling
  identities for $P(r) = \sqrt{\lambda}\,\hat{P}(r\sqrt{\lambda})$ and
  $Q(r) = \hat{Q}(r\sqrt{\lambda})$ establishing the duality
  $\sqrt{\lambda} \leftrightarrow 1/\sqrt{\lambda}$ between Eqs. (61)--
  (64) and Eqs. (43)--(46).
* `radialLaplacian_smallRadius_expansion_P`, `radialLaplacian_smallRadius_expansion_Q`,
  `smallRadius_momentum_hierarchy_of_expansion`, `smallRadius_density_hierarchy_of_expansion`:
  Perturbative $1/\sqrt{\lambda}$-expansion of Eqs. (27)--(28) via
  (59)--(60) deriving Eqs. (61)--(64).
* `smallRadiusRateExact`, `smallRadiusRateExact_solves_dual_eq`: Exact positive root
  $\lambda = R_d(\ell)$ of the dual zero-coincidence equation
  $1/\lambda = \alpha_d(\ell\sqrt{\lambda} - \ell_0)^2$ on $\ell\sqrt{\lambda} < \ell_0$.
* `tendsto_smallRadiusRateExact_sub_asymptotic`: Two-term small-$\ell$ asymptotic expansion
  $R_d(\ell) - \bigl(\ell_0^2/\ell^2 - 2/(\sqrt{\alpha_d}\,\ell)\bigr) \to
  -(\alpha_d \ell_0^2)^{-1}$ as $\ell \to 0^+$ (Eq. (10)).
* `smallRadiusAsymptotic_one`, `smallRadiusAsymptotic_three`, `besselSteadyRadius_two_sq_bounds`,
  `smallRadiusAsymptotic_two_subleading_bounds`, `smallRadiusAsymptotic_two_bounds`,
  `smallRadiusAsymptotic_three_subleading_bounds`, `smallRadiusAsymptotic_three_bounds`:
  Explicit $d = 1, 3$ small-$\ell$ asymptotic formulas and rigorous $d = 2, 3$ decimal bounds
  (Eqs. (65)--(67)).
* `smallRadius_bulk_density_normalization`: Unit total mass normalization of the bulk density
  profile $q_{\mathrm{bulk}}(r) = C_d(\ell_0/\ell)^d [F(\ell_0 r/\ell)]^2$ on $[0, \ell]$
  (Eq. (68)).

## Source correspondence

* `BrownianBees_revision_3.tex`, Sec. I, Eq. (10).
* `BrownianBees_revision_3.tex`, Sec. III.B,
  Eqs. (59)--(68).
-/

public section

namespace Papers.arxiv_2012_12096

open Real MeasureTheory Filter Set Topology

private lemma continuousOn_besselProfile_Ici_small (d : ℕ) :
    ContinuousOn (besselProfile d) (Ici 0) := by
  have heq : EqOn (besselProfile d)
      (fun r : ℝ ↦ (2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) *
        besselJOrderReduced ((d : ℝ) / 2 - 1) (r ^ 2)) (Ici 0) := by
    intro r hr
    rw [besselProfile_def]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        besselJOrderReduced_zero, rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_inv_rev, mul_comm]
      rw [show ((d : ℝ) / 2 - 1) + 1 = (d : ℝ) / 2 by ring]
    · simp only [hr0, ↓reduceIte]
      rw [besselJ_eq_rpow_mul_besselJOrderReduced]
      have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      rw [div_rpow hr (by norm_num : (0 : ℝ) ≤ 2), rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hrν : r ^ ((d : ℝ) / 2 - 1) ≠ 0 := (rpow_pos_of_pos hr_pos _).ne'
      field_simp [hrν]
  exact ((continuous_const.mul ((contDiff_besselJOrderReduced _).continuous.comp
    (continuous_pow 2))).continuousOn).congr heq

private lemma deriv_comp_mul_const {g : ℝ → ℝ} {r s : ℝ}
    (hg : DifferentiableAt ℝ g (r * s)) :
    deriv (fun x : ℝ ↦ g (x * s)) r = deriv g (r * s) * s :=
  (hg.hasDerivAt.comp r ((hasDerivAt_id r).mul_const s |>.congr_deriv (one_mul s))).deriv

private lemma deriv_deriv_comp_mul_const {g : ℝ → ℝ} {r s : ℝ}
    (hg1 : ∀ᶠ y in 𝓝 (r * s), DifferentiableAt ℝ g y)
    (hg2 : DifferentiableAt ℝ (deriv g) (r * s)) :
    deriv (deriv (fun x : ℝ ↦ g (x * s))) r = deriv (deriv g) (r * s) * s ^ 2 := by
  have hev : deriv (fun x : ℝ ↦ g (x * s)) =ᶠ[𝓝 r] fun x : ℝ ↦ deriv g (x * s) * s := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x * s) r := continuousAt_id.mul continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds hg1] with x hx using deriv_comp_mul_const hx
  have hmul : HasDerivAt (fun x : ℝ ↦ x * s) s r :=
    ((hasDerivAt_id r).mul_const s).congr_deriv (one_mul s)
  have hd : HasDerivAt (fun x : ℝ ↦ deriv g (x * s) * s)
      ((deriv (deriv g) (r * s) * s) * s) r :=
    (hg2.hasDerivAt.comp (h := fun x : ℝ ↦ x * s) r hmul).mul_const s
  rw [(hd.congr_of_eventuallyEq hev).deriv]; ring

/-- Exact scaling identity for $P(r) = \sqrt{\lambda}\,\hat{P}(r\sqrt{\lambda})$, exhibiting the
duality $\sqrt{\lambda} \leftrightarrow 1/\sqrt{\lambda}$ between Eqs. (61),
(63) and Eqs. (43), (45). -/
theorem radialLaplacian_rescaled_momentum (d : ℕ) {P_hat : ℝ → ℝ} {lam r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r)
    (hP1 : ∀ᶠ y in 𝓝 (r * Real.sqrt lam), DifferentiableAt ℝ P_hat y)
    (hP2 : DifferentiableAt ℝ (deriv P_hat) (r * Real.sqrt lam)) :
    let P : ℝ → ℝ := fun x ↦ Real.sqrt lam * P_hat (x * Real.sqrt lam)
    radialLaplacian d P r + (P r + 1) * (P r + lam) =
      lam ^ ((3 : ℝ) / 2) *
        (radialLaplacian d P_hat (r * Real.sqrt lam) + P_hat (r * Real.sqrt lam) +
          (1 / Real.sqrt lam) * (1 + (P_hat (r * Real.sqrt lam)) ^ 2) +
          (1 / lam) * P_hat (r * Real.sqrt lam)) := by
  intro P
  set s := Real.sqrt lam
  have hs_ne : s ≠ 0 := (sqrt_pos.mpr hlam).ne'
  have hs_sq : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have hlam_32 : lam ^ ((3 : ℝ) / 2) = lam * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, rpow_add hlam, rpow_one, ← sqrt_eq_rpow]
  have hd1 : deriv P r = lam * deriv P_hat (r * s) := by
    have hdiff : DifferentiableAt ℝ (fun z : ℝ ↦ P_hat (z * s)) r :=
      (hP1.self_of_nhds).comp r (differentiableAt_id.mul_const s)
    calc
      deriv P r = deriv (fun x : ℝ ↦ s * P_hat (x * s)) r := rfl
      _ = s * deriv (fun z : ℝ ↦ P_hat (z * s)) r := deriv_const_mul s hdiff
      _ = s ^ 2 * deriv P_hat (r * s) := by rw [deriv_comp_mul_const hP1.self_of_nhds]; ring
      _ = lam * deriv P_hat (r * s) := by rw [hs_sq]
  have hd2 : deriv (deriv P) r = (lam * s) * deriv (deriv P_hat) (r * s) := by
    have hev : deriv P = fun x : ℝ ↦ s * deriv (fun z : ℝ ↦ P_hat (z * s)) x := by
      funext x; exact deriv_const_mul_field s
    rw [hev, deriv_const_mul_field s, deriv_deriv_comp_mul_const hP1 hP2]
    calc
      s * (deriv (deriv P_hat) (r * s) * s ^ 2) = s ^ 2 * s * deriv (deriv P_hat) (r * s) := by ring
      _ = (lam * s) * deriv (deriv P_hat) (r * s) := by rw [hs_sq]
  have h1 : ((d : ℝ) - 1) / r * (lam * deriv P_hat (r * s)) =
      (lam * s) * (((d : ℝ) - 1) / (r * s) * deriv P_hat (r * s)) := by
    rw [← hs_sq]; field_simp [hr.ne', hs_ne]
  have h2 : (s * P_hat (r * s) + 1) * (s * P_hat (r * s) + lam) =
      (lam * s) * (P_hat (r * s) + 1 / s * (1 + P_hat (r * s) ^ 2) +
        1 / lam * P_hat (r * s)) := by
    rw [← hs_sq]; field_simp [hs_ne]; ring
  rw [radialLaplacian_def, radialLaplacian_def, hd2, hd1, hlam_32]
  dsimp only [P]
  linarith [h1, h2]

/-- Exact scaling identity for $Q(r) = \hat{Q}(r\sqrt{\lambda})$ paired with
$P(r) = \sqrt{\lambda}\,\hat{P}(r\sqrt{\lambda})$ (Eqs. (60), (62),
(64)). -/
theorem radialLaplacian_rescaled_density (d : ℕ) {P_hat Q_hat : ℝ → ℝ} {lam r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r)
    (hQ1 : ∀ᶠ y in 𝓝 (r * Real.sqrt lam), DifferentiableAt ℝ Q_hat y)
    (hQ2 : DifferentiableAt ℝ (deriv Q_hat) (r * Real.sqrt lam)) :
    let P : ℝ → ℝ := fun x ↦ Real.sqrt lam * P_hat (x * Real.sqrt lam)
    let Q : ℝ → ℝ := fun x ↦ Q_hat (x * Real.sqrt lam)
    radialLaplacian d Q r + (2 * P r + 1 + lam) * Q r =
      lam * (radialLaplacian d Q_hat (r * Real.sqrt lam) + Q_hat (r * Real.sqrt lam) +
        (2 / Real.sqrt lam) * P_hat (r * Real.sqrt lam) * Q_hat (r * Real.sqrt lam) +
        (1 / lam) * Q_hat (r * Real.sqrt lam)) := by
  intro P Q
  set s := Real.sqrt lam
  have hs_ne : s ≠ 0 := (sqrt_pos.mpr hlam).ne'
  have hs_sq : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have hd1 : deriv Q r = deriv Q_hat (r * s) * s := deriv_comp_mul_const hQ1.self_of_nhds
  have hd2 : deriv (deriv Q) r = deriv (deriv Q_hat) (r * s) * lam := by
    rw [deriv_deriv_comp_mul_const hQ1 hQ2, hs_sq]
  have h1 : ((d : ℝ) - 1) / r * (deriv Q_hat (r * s) * s) =
      lam * (((d : ℝ) - 1) / (r * s) * deriv Q_hat (r * s)) := by
    rw [← hs_sq]; field_simp [hr.ne', hs_ne]
  have h2 : (2 * (s * P_hat (r * s)) + 1 + lam) * Q_hat (r * s) =
      lam * (Q_hat (r * s) + (2 / s) * P_hat (r * s) * Q_hat (r * s) +
        (1 / lam) * Q_hat (r * s)) := by
    rw [← hs_sq]; field_simp [hs_ne]; ring
  rw [radialLaplacian_def, radialLaplacian_def, hd2, hd1]
  dsimp only [P, Q]
  linarith [h1, h2]

private lemma radialLaplacian_eq_of_eventuallyEq_small {d : ℕ} {f g : ℝ → ℝ} {r : ℝ}
    (h : f =ᶠ[𝓝 r] g) : radialLaplacian d f r = radialLaplacian d g r := by
  rw [radialLaplacian_def, radialLaplacian_def, h.deriv_eq, h.deriv.deriv_eq]

private lemma radialLaplacian_const_mul_small {d : ℕ} (c : ℝ) {g : ℝ → ℝ} {r : ℝ} :
    radialLaplacian d (fun x ↦ c * g x) r = c * radialLaplacian d g r := by
  have hd1 : deriv (fun x ↦ c * g x) r = c * deriv g r := deriv_const_mul_field c
  have hd2 : deriv (deriv (fun x ↦ c * g x)) r = c * deriv (deriv g) r := by
    have hev : deriv (fun x ↦ c * g x) = fun x ↦ c * deriv g x := by
      funext x; exact deriv_const_mul_field c
    rw [hev, deriv_const_mul_field c]
  simp only [radialLaplacian_def, hd1, hd2]; ring

private lemma radialLaplacian_linearComb3_small {d : ℕ} (a b c : ℝ) {f g h : ℝ → ℝ} {r : ℝ}
    (hf1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ f y) (hf2 : DifferentiableAt ℝ (deriv f) r)
    (hg1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ g y) (hg2 : DifferentiableAt ℝ (deriv g) r)
    (hh1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ h y) (hh2 : DifferentiableAt ℝ (deriv h) r) :
    radialLaplacian d (fun y ↦ a * f y + b * g y + c * h y) r =
      a * radialLaplacian d f r + b * radialLaplacian d g r + c * radialLaplacian d h r := by
  have hev : deriv (fun y ↦ a * f y + b * g y + c * h y) =ᶠ[𝓝 r]
      fun y ↦ a * deriv f y + b * deriv g y + c * deriv h y := by
    filter_upwards [hf1, hg1, hh1] with y hfy hgy hhy
    exact (((hfy.hasDerivAt.const_mul a).add (hgy.hasDerivAt.const_mul b)).add
      (hhy.hasDerivAt.const_mul c)).deriv
  have hd2 : deriv (deriv (fun y ↦ a * f y + b * g y + c * h y)) r =
      a * deriv (deriv f) r + b * deriv (deriv g) r + c * deriv (deriv h) r := by
    rw [hev.deriv_eq]
    exact (((hf2.hasDerivAt.const_mul a).add (hg2.hasDerivAt.const_mul b)).add
      (hh2.hasDerivAt.const_mul c)).deriv
  simp only [radialLaplacian_def, hev.self_of_nhds, hd2]; ring

/-- Exact $(1/\sqrt{\lambda})$-polynomial decomposition of the rescaled Cole--Hopf $P$-operator
under the large-$\lambda$ ansatz $\hat{P}(y) = P_0(y) + \lambda^{-1/2} P_1(y) +
\lambda^{-1} R_P(y)$ (Eq. (59)). -/
theorem radialLaplacian_smallRadius_expansion_P {d : ℕ}
    {P₀ P₁ R_P : ℝ → ℝ} {lam y : ℝ} (hlam : 0 < lam)
    (hP₀1 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ P₀ x) (hP₀2 : DifferentiableAt ℝ (deriv P₀) y)
    (hP₁1 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ P₁ x) (hP₁2 : DifferentiableAt ℝ (deriv P₁) y)
    (hR1 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ R_P x) (hR2 : DifferentiableAt ℝ (deriv R_P) y) :
    let s := 1 / Real.sqrt lam
    let P_hat : ℝ → ℝ := fun x ↦ P₀ x + s * P₁ x + (1 / lam) * R_P x
    radialLaplacian d P_hat y + P_hat y + s * (1 + P_hat y ^ 2) + (1 / lam) * P_hat y =
      (radialLaplacian d P₀ y + P₀ y) +
      s * (radialLaplacian d P₁ y + P₁ y + (1 + P₀ y ^ 2)) +
      (1 / lam) * (radialLaplacian d R_P y + R_P y + P₀ y + 2 * P₀ y * P₁ y +
        s * (P₁ y ^ 2 + 2 * P₀ y * R_P y + P₁ y) +
        (1 / lam) * (2 * P₁ y * R_P y + R_P y) + (s / lam) * R_P y ^ 2) := by
  intro s P_hat
  have hs_sq : s ^ 2 = 1 / lam := by
    dsimp only [s]; rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
  rw [show P_hat = fun x ↦ 1 * P₀ x + s * P₁ x + (1 / lam) * R_P x by
      funext x; dsimp only [P_hat]; ring,
    radialLaplacian_linearComb3_small 1 s (1 / lam) hP₀1 hP₀2 hP₁1 hP₁2 hR1 hR2]
  dsimp only [P_hat]; rw [← hs_sq, show s / lam = s * s ^ 2 by rw [hs_sq]; ring]; ring

/-- Exact $(1/\sqrt{\lambda})$-polynomial decomposition of the rescaled Cole--Hopf $Q$-operator
under the large-$\lambda$ ansatz (Eqs. (59), (60)). -/
theorem radialLaplacian_smallRadius_expansion_Q {d : ℕ}
    {P₀ P₁ R_P Q₀ Q₁ R_Q : ℝ → ℝ} {lam y : ℝ} (hlam : 0 < lam)
    (hQ₀1 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ Q₀ x) (hQ₀2 : DifferentiableAt ℝ (deriv Q₀) y)
    (hQ₁1 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ Q₁ x) (hQ₁2 : DifferentiableAt ℝ (deriv Q₁) y)
    (hR1 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ R_Q x) (hR2 : DifferentiableAt ℝ (deriv R_Q) y) :
    let s := 1 / Real.sqrt lam
    let P_hat : ℝ → ℝ := fun x ↦ P₀ x + s * P₁ x + (1 / lam) * R_P x
    let Q_hat : ℝ → ℝ := fun x ↦ Q₀ x + s * Q₁ x + (1 / lam) * R_Q x
    radialLaplacian d Q_hat y + Q_hat y + (2 / Real.sqrt lam) * P_hat y * Q_hat y +
        (1 / lam) * Q_hat y =
      (radialLaplacian d Q₀ y + Q₀ y) +
      s * (radialLaplacian d Q₁ y + Q₁ y + 2 * P₀ y * Q₀ y) +
      (1 / lam) * (radialLaplacian d R_Q y + R_Q y + Q₀ y + 2 * P₀ y * Q₁ y +
        2 * P₁ y * Q₀ y +
        s * (2 * P₀ y * R_Q y + 2 * P₁ y * Q₁ y + 2 * R_P y * Q₀ y + Q₁ y) +
        (1 / lam) * (2 * P₁ y * R_Q y + 2 * R_P y * Q₁ y + R_Q y) +
        (s / lam) * (2 * R_P y * R_Q y)) := by
  intro s P_hat Q_hat
  have hs_sq : s ^ 2 = 1 / lam := by
    dsimp only [s]; rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
  rw [show Q_hat = fun x ↦ 1 * Q₀ x + s * Q₁ x + (1 / lam) * R_Q x by
      funext x; dsimp only [Q_hat]; ring,
    radialLaplacian_linearComb3_small 1 s (1 / lam) hQ₀1 hQ₀2 hQ₁1 hQ₁2 hR1 hR2]
  dsimp only [P_hat, Q_hat]
  rw [show (2 : ℝ) / Real.sqrt lam = 2 * s by dsimp only [s]; ring, ← hs_sq,
    show s / lam = s * s ^ 2 by rw [hs_sq]; ring]
  ring

private abbrev BddTop (f : ℝ → ℝ) : Prop := ∃ C, ∀ᶠ x in atTop, |f x| ≤ C
private lemma bddTop_c (c : ℝ) : BddTop (fun _ ↦ c) := ⟨|c|, Eventually.of_forall fun _ ↦ le_rfl⟩
private lemma bddTop_add {f g : ℝ → ℝ} (hf : BddTop f) (hg : BddTop g) :
    BddTop (fun x ↦ f x + g x) :=
  ⟨hf.choose + hg.choose, (hf.choose_spec.and hg.choose_spec).mono fun _ ⟨h1, h2⟩ ↦
    (abs_add_le _ _).trans (add_le_add h1 h2)⟩
private lemma bddTop_mul {f g : ℝ → ℝ} (hf : BddTop f) (hg : BddTop g) :
    BddTop (fun x ↦ f x * g x) :=
  ⟨|hf.choose| * |hg.choose|, (hf.choose_spec.and hg.choose_spec).mono fun _ ⟨h1, h2⟩ ↦ by
    rw [abs_mul]; exact mul_le_mul (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)⟩
private lemma bddTop_inv : BddTop (fun lam : ℝ ↦ 1 / lam) :=
  ⟨1, eventually_atTop.mpr ⟨1, fun x hx ↦ by
    rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ hx (by linarith)⟩⟩
private lemma bddTop_inv_sqrt : BddTop (fun lam : ℝ ↦ 1 / Real.sqrt lam) :=
  ⟨1, eventually_atTop.mpr ⟨1, fun x hx ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Real.one_le_sqrt.mpr hx) (by positivity)⟩⟩

private lemma atTop_extract_two_coeffs {A B : ℝ} {rem : ℝ → ℝ} (hrem : BddTop rem)
    (heq : ∀ᶠ lam in atTop, A + (1 / Real.sqrt lam) * B + (1 / lam) * rem lam = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨K, hK⟩ := hrem
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨max b 0 ^ 2, fun x hx ↦
      le_trans (by rw [Real.sqrt_sq (le_max_right _ _)]; exact le_max_left _ _)
        (Real.sqrt_le_sqrt hx)⟩
  have hs : Tendsto (fun lam : ℝ ↦ 1 / Real.sqrt lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hl : Tendsto (fun lam : ℝ ↦ 1 / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hmul : ∀ {g : ℝ → ℝ}, Tendsto g atTop (𝓝 0) →
      Tendsto (fun x ↦ g x * rem x) atTop (𝓝 0) := fun hg ↦
    squeeze_zero_norm' (hK.mono fun _ h ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (abs_nonneg _))
      ((hg.norm.mul_const |K|).trans (by rw [norm_zero, zero_mul]))
  have h01 := ((tendsto_const_nhds (x := A)).add ((hs.mul_const B).trans (by rw [zero_mul]))).add
    (hmul hl)
  rw [add_zero, add_zero] at h01
  have hA : A = 0 := (tendsto_const_nhds_iff (c := (0 : ℝ)).mp (h01.congr' heq)).symm
  have hdiv : ∀ᶠ x in atTop, B + (1 / Real.sqrt x) * rem x = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), heq] with x hx he
    have hx_pos : 0 < x := by linarith
    have hs_pos : 0 < Real.sqrt x := sqrt_pos.mpr hx_pos
    rw [hA, zero_add] at he
    have hfac : (1 / Real.sqrt x) * (B + (1 / Real.sqrt x) * rem x) = 0 := by
      calc (1 / Real.sqrt x) * (B + (1 / Real.sqrt x) * rem x)
          = (1 / Real.sqrt x) * B + (1 / Real.sqrt x) ^ 2 * rem x := by ring
        _ = (1 / Real.sqrt x) * B + (1 / x) * rem x := by
            rw [div_pow, one_pow, Real.sq_sqrt hx_pos.le]
        _ = 0 := he
    exact (mul_eq_zero.mp hfac).resolve_left (one_div_ne_zero hs_pos.ne')
  have h02 := (tendsto_const_nhds (x := B)).add (hmul hs)
  rw [add_zero] at h02
  exact ⟨hA, (tendsto_const_nhds_iff (c := (0 : ℝ)).mp (h02.congr' hdiv)).symm⟩

section
local infixl:65 " +ᵀ " => bddTop_add
local infixl:70 " *ᵀ " => bddTop_mul

/-- Asymptotic coefficient extraction as $\lambda \to +\infty$: any family of solutions
$P_\lambda$ to Eq. (28) admitting the large-$\lambda$ expansion (59)
near $\bar{r} = r\sqrt{\lambda}$ with $O(1)$ remainder satisfies the leading and subleading
Eqs. (61) and (63). -/
theorem smallRadius_momentum_hierarchy_of_expansion {d : ℕ}
    {P_lam R_P : ℝ → ℝ → ℝ} {P₀ P₁ : ℝ → ℝ} {rbar : ℝ} (hrbar : 0 < rbar)
    (hP₀1 : ∀ᶠ y in 𝓝 rbar, DifferentiableAt ℝ P₀ y) (hP₀2 : DifferentiableAt ℝ (deriv P₀) rbar)
    (hP₁1 : ∀ᶠ y in 𝓝 rbar, DifferentiableAt ℝ P₁ y) (hP₁2 : DifferentiableAt ℝ (deriv P₁) rbar)
    (hloc : ∀ᶠ lam in atTop,
      P_lam lam =ᶠ[𝓝 (rbar / Real.sqrt lam)] fun x ↦
        Real.sqrt lam * (P₀ (x * Real.sqrt lam) +
          (1 / Real.sqrt lam) * P₁ (x * Real.sqrt lam) +
          (1 / lam) * R_P lam (x * Real.sqrt lam)))
    (hR1 : ∀ᶠ lam in atTop, ∀ᶠ y in 𝓝 rbar, DifferentiableAt ℝ (R_P lam) y)
    (hR2 : ∀ᶠ lam in atTop, DifferentiableAt ℝ (deriv (R_P lam)) rbar)
    (hsol : ∀ᶠ lam in atTop,
      radialLaplacian d (P_lam lam) (rbar / Real.sqrt lam) +
        (P_lam lam (rbar / Real.sqrt lam) + 1) *
          (P_lam lam (rbar / Real.sqrt lam) + lam) = 0)
    (hbdd : ∃ C : ℝ, ∀ᶠ lam in atTop,
      |R_P lam rbar| ≤ C ∧ |radialLaplacian d (R_P lam) rbar| ≤ C) :
    radialLaplacian d P₀ rbar + P₀ rbar = 0 ∧
      radialLaplacian d P₁ rbar + P₁ rbar = -(1 + P₀ rbar ^ 2) := by
  obtain ⟨C, hC⟩ := hbdd
  have hR : BddTop (fun lam ↦ R_P lam rbar) := ⟨C, hC.mono fun _ h ↦ h.1⟩
  have hL : BddTop (fun lam ↦ radialLaplacian d (R_P lam) rbar) := ⟨C, hC.mono fun _ h ↦ h.2⟩
  let rem : ℝ → ℝ := fun lam ↦
    radialLaplacian d (R_P lam) rbar + R_P lam rbar + P₀ rbar + 2 * P₀ rbar * P₁ rbar +
      (1 / Real.sqrt lam) * (P₁ rbar ^ 2 + 2 * P₀ rbar * R_P lam rbar + P₁ rbar) +
      (1 / lam) * (2 * P₁ rbar * R_P lam rbar + R_P lam rbar) +
      ((1 / Real.sqrt lam) * (1 / lam)) * (R_P lam rbar * R_P lam rbar)
  have hrem : BddTop rem := hL +ᵀ hR +ᵀ bddTop_c _ +ᵀ bddTop_c _ +ᵀ
    bddTop_inv_sqrt *ᵀ (bddTop_c _ +ᵀ bddTop_c _ *ᵀ hR +ᵀ bddTop_c _) +ᵀ
    bddTop_inv *ᵀ (bddTop_c _ *ᵀ hR +ᵀ hR) +ᵀ
    ((bddTop_inv_sqrt *ᵀ bddTop_inv) *ᵀ (hR *ᵀ hR))
  have hexp : ∀ᶠ lam in atTop, (radialLaplacian d P₀ rbar + P₀ rbar) +
      (1 / Real.sqrt lam) * (radialLaplacian d P₁ rbar + P₁ rbar + (1 + P₀ rbar ^ 2)) +
      (1 / lam) * rem lam = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hloc, hR1, hR2, hsol]
      with lam hlam1 hPloc hR1l hR2l hsoll
    have hlam_pos : 0 < lam := by linarith
    have hs_pos : 0 < Real.sqrt lam := sqrt_pos.mpr hlam_pos
    have hr_pos : 0 < rbar / Real.sqrt lam := div_pos hrbar hs_pos
    have hrs : (rbar / Real.sqrt lam) * Real.sqrt lam = rbar := div_mul_cancel₀ _ hs_pos.ne'
    let P_hat : ℝ → ℝ := fun x ↦ P₀ x + (1 / Real.sqrt lam) * P₁ x + (1 / lam) * R_P lam x
    have hPhat1 :
        ∀ᶠ y in 𝓝 ((rbar / Real.sqrt lam) * Real.sqrt lam), DifferentiableAt ℝ P_hat y := by
      rw [hrs]; filter_upwards [hP₀1, hP₁1, hR1l] with y hy0 hy1 hyR
      exact (hy0.add (hy1.const_mul _)).add (hyR.const_mul _)
    have hPhat2 : DifferentiableAt ℝ (deriv P_hat) ((rbar / Real.sqrt lam) * Real.sqrt lam) := by
      rw [hrs]
      have hev : deriv P_hat =ᶠ[𝓝 rbar] fun y ↦
          deriv P₀ y + (1 / Real.sqrt lam) * deriv P₁ y + (1 / lam) * deriv (R_P lam) y := by
        filter_upwards [hP₀1, hP₁1, hR1l] with y hy0 hy1 hyR
        exact ((hy0.hasDerivAt.add (hy1.hasDerivAt.const_mul _)).add
          (hyR.hasDerivAt.const_mul _)).deriv
      exact hev.differentiableAt_iff.mpr ((hP₀2.add (hP₁2.const_mul _)).add (hR2l.const_mul _))
    rw [radialLaplacian_eq_of_eventuallyEq_small hPloc, hPloc.self_of_nhds] at hsoll
    dsimp only at hsoll; rw [hrs] at hsoll
    change radialLaplacian d (fun x ↦ Real.sqrt lam * P_hat (x * Real.sqrt lam))
        (rbar / Real.sqrt lam) +
        (Real.sqrt lam * P_hat rbar + 1) * (Real.sqrt lam * P_hat rbar + lam) = 0 at hsoll
    have hres := radialLaplacian_rescaled_momentum d hlam_pos hr_pos hPhat1 hPhat2
    dsimp only at hres; rw [hrs] at hres
    rw [hres] at hsoll
    have hpow_ne : lam ^ ((3 : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hlam_pos _).ne'
    have hred := (mul_eq_zero.mp hsoll).resolve_left hpow_ne
    have hdec := radialLaplacian_smallRadius_expansion_P (d := d) hlam_pos
      hP₀1 hP₀2 hP₁1 hP₁2 hR1l hR2l
    dsimp only [P_hat] at hred hdec
    rw [hdec] at hred
    dsimp only [rem]
    rw [← sq (R_P lam rbar),
      show (1 / Real.sqrt lam) * (1 / lam) = (1 / Real.sqrt lam) / lam by ring]
    exact hred
  rcases atTop_extract_two_coeffs hrem hexp with ⟨h0, h1⟩; exact ⟨h0, by linarith⟩

/-- Asymptotic coefficient extraction as $\lambda \to +\infty$: any family of solutions
$(P_\lambda, Q_\lambda)$ to Eq. (27) admitting the large-$\lambda$ expansion
(59)--(60) with $O(1)$ remainders satisfies the leading and subleading
Eqs. (62) and (64). -/
theorem smallRadius_density_hierarchy_of_expansion {d : ℕ}
    {P_lam R_P Q_lam R_Q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {P₀ P₁ Q₀ Q₁ : ℝ → ℝ} {rbar : ℝ}
    (hrbar : 0 < rbar)
    (hQ₀1 : ∀ᶠ y in 𝓝 rbar, DifferentiableAt ℝ Q₀ y) (hQ₀2 : DifferentiableAt ℝ (deriv Q₀) rbar)
    (hQ₁1 : ∀ᶠ y in 𝓝 rbar, DifferentiableAt ℝ Q₁ y) (hQ₁2 : DifferentiableAt ℝ (deriv Q₁) rbar)
    (hq₀ : ∀ᶠ lam in atTop, q₀ lam ≠ 0)
    (hPloc : ∀ᶠ lam in atTop,
      P_lam lam =ᶠ[𝓝 (rbar / Real.sqrt lam)] fun x ↦
        Real.sqrt lam * (P₀ (x * Real.sqrt lam) +
          (1 / Real.sqrt lam) * P₁ (x * Real.sqrt lam) +
          (1 / lam) * R_P lam (x * Real.sqrt lam)))
    (hQloc : ∀ᶠ lam in atTop,
      Q_lam lam =ᶠ[𝓝 (rbar / Real.sqrt lam)] fun x ↦
        q₀ lam * (Q₀ (x * Real.sqrt lam) +
          (1 / Real.sqrt lam) * Q₁ (x * Real.sqrt lam) +
          (1 / lam) * R_Q lam (x * Real.sqrt lam)))
    (hRQ1 : ∀ᶠ lam in atTop, ∀ᶠ y in 𝓝 rbar, DifferentiableAt ℝ (R_Q lam) y)
    (hRQ2 : ∀ᶠ lam in atTop, DifferentiableAt ℝ (deriv (R_Q lam)) rbar)
    (hsol : ∀ᶠ lam in atTop,
      radialLaplacian d (Q_lam lam) (rbar / Real.sqrt lam) +
        (2 * P_lam lam (rbar / Real.sqrt lam) + 1 + lam) *
          Q_lam lam (rbar / Real.sqrt lam) = 0)
    (hbdd : ∃ C : ℝ, ∀ᶠ lam in atTop,
      |R_P lam rbar| ≤ C ∧ |R_Q lam rbar| ≤ C ∧ |radialLaplacian d (R_Q lam) rbar| ≤ C) :
    radialLaplacian d Q₀ rbar + Q₀ rbar = 0 ∧
      radialLaplacian d Q₁ rbar + Q₁ rbar = -2 * P₀ rbar * Q₀ rbar := by
  obtain ⟨C, hC⟩ := hbdd
  have hRP : BddTop (fun lam ↦ R_P lam rbar) := ⟨C, hC.mono fun _ h ↦ h.1⟩
  have hRQ : BddTop (fun lam ↦ R_Q lam rbar) := ⟨C, hC.mono fun _ h ↦ h.2.1⟩
  have hL : BddTop (fun lam ↦ radialLaplacian d (R_Q lam) rbar) := ⟨C, hC.mono fun _ h ↦ h.2.2⟩
  let rem : ℝ → ℝ := fun lam ↦
    radialLaplacian d (R_Q lam) rbar + R_Q lam rbar + Q₀ rbar +
      2 * P₀ rbar * Q₁ rbar + 2 * P₁ rbar * Q₀ rbar +
      (1 / Real.sqrt lam) * (2 * P₀ rbar * R_Q lam rbar + 2 * P₁ rbar * Q₁ rbar +
        2 * R_P lam rbar * Q₀ rbar + Q₁ rbar) +
      (1 / lam) * (2 * P₁ rbar * R_Q lam rbar + 2 * R_P lam rbar * Q₁ rbar + R_Q lam rbar) +
      ((1 / Real.sqrt lam) * (1 / lam)) * (2 * R_P lam rbar * R_Q lam rbar)
  have hrem : BddTop rem := hL +ᵀ hRQ +ᵀ bddTop_c _ +ᵀ bddTop_c _ +ᵀ bddTop_c _ +ᵀ
    bddTop_inv_sqrt *ᵀ (bddTop_c _ *ᵀ hRQ +ᵀ bddTop_c _ +ᵀ bddTop_c _ *ᵀ hRP *ᵀ bddTop_c _ +ᵀ
      bddTop_c _) +ᵀ
    bddTop_inv *ᵀ (bddTop_c _ *ᵀ hRQ +ᵀ bddTop_c _ *ᵀ hRP *ᵀ bddTop_c _ +ᵀ hRQ) +ᵀ
    ((bddTop_inv_sqrt *ᵀ bddTop_inv) *ᵀ (bddTop_c _ *ᵀ hRP *ᵀ hRQ))
  have hexp : ∀ᶠ lam in atTop, (radialLaplacian d Q₀ rbar + Q₀ rbar) +
      (1 / Real.sqrt lam) * (radialLaplacian d Q₁ rbar + Q₁ rbar + 2 * P₀ rbar * Q₀ rbar) +
      (1 / lam) * rem lam = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hq₀, hPloc, hQloc, hRQ1, hRQ2, hsol]
      with lam hlam1 hq0l hPl hQl hRQ1l hRQ2l hsoll
    have hlam_pos : 0 < lam := by linarith
    have hs_pos : 0 < Real.sqrt lam := sqrt_pos.mpr hlam_pos
    have hr_pos : 0 < rbar / Real.sqrt lam := div_pos hrbar hs_pos
    have hrs : (rbar / Real.sqrt lam) * Real.sqrt lam = rbar := div_mul_cancel₀ _ hs_pos.ne'
    let P_hat : ℝ → ℝ := fun x ↦ P₀ x + (1 / Real.sqrt lam) * P₁ x + (1 / lam) * R_P lam x
    let Q_hat : ℝ → ℝ := fun x ↦ Q₀ x + (1 / Real.sqrt lam) * Q₁ x + (1 / lam) * R_Q lam x
    have hQhat1 :
        ∀ᶠ y in 𝓝 ((rbar / Real.sqrt lam) * Real.sqrt lam), DifferentiableAt ℝ Q_hat y := by
      rw [hrs]; filter_upwards [hQ₀1, hQ₁1, hRQ1l] with y hy0 hy1 hyR
      exact (hy0.add (hy1.const_mul _)).add (hyR.const_mul _)
    have hQhat2 : DifferentiableAt ℝ (deriv Q_hat) ((rbar / Real.sqrt lam) * Real.sqrt lam) := by
      rw [hrs]
      have hev : deriv Q_hat =ᶠ[𝓝 rbar] fun y ↦
          deriv Q₀ y + (1 / Real.sqrt lam) * deriv Q₁ y + (1 / lam) * deriv (R_Q lam) y := by
        filter_upwards [hQ₀1, hQ₁1, hRQ1l] with y hy0 hy1 hyR
        exact ((hy0.hasDerivAt.add (hy1.hasDerivAt.const_mul _)).add
          (hyR.hasDerivAt.const_mul _)).deriv
      exact hev.differentiableAt_iff.mpr ((hQ₀2.add (hQ₁2.const_mul _)).add (hRQ2l.const_mul _))
    rw [radialLaplacian_eq_of_eventuallyEq_small hQl, hQl.self_of_nhds, hPl.self_of_nhds] at hsoll
    change radialLaplacian d (fun x ↦ q₀ lam * Q_hat (x * Real.sqrt lam)) (rbar / Real.sqrt lam) +
        (2 * (Real.sqrt lam * P_hat ((rbar / Real.sqrt lam) * Real.sqrt lam)) + 1 + lam) *
          (q₀ lam * Q_hat ((rbar / Real.sqrt lam) * Real.sqrt lam)) = 0 at hsoll
    rw [radialLaplacian_const_mul_small (q₀ lam)] at hsoll
    have hfac : q₀ lam *
        (radialLaplacian d (fun x ↦ Q_hat (x * Real.sqrt lam)) (rbar / Real.sqrt lam) +
          (2 * (Real.sqrt lam * P_hat ((rbar / Real.sqrt lam) * Real.sqrt lam)) + 1 + lam) *
            Q_hat ((rbar / Real.sqrt lam) * Real.sqrt lam)) = 0 := by
      linear_combination hsoll
    have hq_red := (mul_eq_zero.mp hfac).resolve_left hq0l
    have hres := radialLaplacian_rescaled_density d hlam_pos hr_pos hQhat1 hQhat2 (P_hat := P_hat)
    dsimp only at hres; rw [hres, hrs] at hq_red
    have hlam_red := (mul_eq_zero.mp hq_red).resolve_left hlam_pos.ne'
    have hdec := radialLaplacian_smallRadius_expansion_Q (d := d) (P₀ := P₀) (P₁ := P₁)
      (R_P := R_P lam) hlam_pos hQ₀1 hQ₀2 hQ₁1 hQ₁2 hRQ1l hRQ2l
    dsimp only [P_hat, Q_hat] at hlam_red hdec
    rw [hdec] at hlam_red
    dsimp only [rem]
    rw [show (1 / Real.sqrt lam) * (1 / lam) = (1 / Real.sqrt lam) / lam by ring]
    exact hlam_red
  rcases atTop_extract_two_coeffs hrem hexp with ⟨h0, h1⟩; exact ⟨h0, by linarith⟩
end

/-- Exact positive root $\lambda = R_d(\ell)$ of the dual zero-coincidence equation
$1/\lambda = \alpha_d (\ell\sqrt{\lambda} - \ell_0)^2$ on the small-radius branch
$\ell\sqrt{\lambda} < \ell_0$ (Sec. III.B, Eq. (10)). -/
@[expose] noncomputable def smallRadiusRateExact (d : ℕ) (ell : ℝ) : ℝ :=
  ((besselSteadyRadius d +
      Real.sqrt ((besselSteadyRadius d) ^ 2 - 4 * ell / Real.sqrt (nearSteadyCurvature d))) /
    (2 * ell)) ^ 2

lemma smallRadiusRateExact_def (d : ℕ) (ell : ℝ) :
    smallRadiusRateExact d ell =
      ((besselSteadyRadius d +
          Real.sqrt ((besselSteadyRadius d) ^ 2 - 4 * ell / Real.sqrt (nearSteadyCurvature d))) /
        (2 * ell)) ^ 2 := rfl

private lemma smallRadiusRateExact_branch_props {d : ℕ} (hd : 1 ≤ d) {ell : ℝ} (hell : 0 < ell)
    (hell_ub : ell < Real.sqrt (nearSteadyCurvature d) * (besselSteadyRadius d) ^ 2 / 4) :
    0 < smallRadiusRateExact d ell ∧
      ell * Real.sqrt (smallRadiusRateExact d ell) < besselSteadyRadius d ∧
      1 / smallRadiusRateExact d ell =
        nearSteadyCurvature d *
          (ell * Real.sqrt (smallRadiusRateExact d ell) - besselSteadyRadius d) ^ 2 := by
  set ℓ₀ := besselSteadyRadius d
  set α := nearSteadyCurvature d
  set sα := Real.sqrt α
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hα : 0 < α := nearSteadyCurvature_pos hd
  have hsα : 0 < sα := sqrt_pos.mpr hα
  have hdisc_pos : 0 < ℓ₀ ^ 2 - 4 * ell / sα := by
    rw [sub_pos, div_lt_iff₀ hsα]; linarith
  set Δ := Real.sqrt (ℓ₀ ^ 2 - 4 * ell / sα)
  have hΔ_pos : 0 < Δ := sqrt_pos.mpr hdisc_pos
  have hΔ_sq : Δ ^ 2 = ℓ₀ ^ 2 - 4 * ell / sα := Real.sq_sqrt hdisc_pos.le
  have hΔ_lt : Δ < ℓ₀ := by
    nlinarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hell) hsα]
  set s := (ℓ₀ + Δ) / (2 * ell)
  have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
  have hlam_eq : smallRadiusRateExact d ell = s ^ 2 := rfl
  have hsqrt_eq : Real.sqrt (smallRadiusRateExact d ell) = s := Real.sqrt_sq hs_pos.le
  have hell_s : ell * s = (ℓ₀ + Δ) / 2 := by dsimp only [s]; field_simp [hell.ne']
  refine ⟨sq_pos_of_pos hs_pos, ?_, ?_⟩
  · rw [hsqrt_eq, hell_s]; linarith
  · rw [hlam_eq, Real.sqrt_sq hs_pos.le, hell_s, div_eq_iff (sq_pos_of_pos hs_pos).ne']
    have hsα_sq : sα ^ 2 = α := Real.sq_sqrt hα.le
    calc
      (1 : ℝ)
        = (sα ^ 2 * (4 * ell / sα) ^ 2) / (16 * ell ^ 2) := by
          field_simp [hell.ne', hsα.ne']; norm_num
      _ = (sα ^ 2 * (ℓ₀ ^ 2 - Δ ^ 2) ^ 2) / (16 * ell ^ 2) := by rw [hΔ_sq]; ring
      _ = α * ((ℓ₀ + Δ) / 2 - ℓ₀) ^ 2 * ((ℓ₀ + Δ) / (2 * ell)) ^ 2 := by
          rw [hsα_sq]; field_simp [hell.ne']; ring

/-- For $0 < \ell < \sqrt{\alpha_d}\,\ell_0^2 / 4$, `smallRadiusRateExact d ell` solves the dual
zero-coincidence equation $1/\lambda = \alpha_d(\ell\sqrt{\lambda} - \ell_0)^2$ on the small-$\ell$
branch $\ell\sqrt{\lambda} < \ell_0$. -/
theorem smallRadiusRateExact_solves_dual_eq {d : ℕ} (hd : 1 ≤ d) {ell : ℝ} (hell : 0 < ell)
    (hell_ub : ell < Real.sqrt (nearSteadyCurvature d) * (besselSteadyRadius d) ^ 2 / 4) :
    1 / smallRadiusRateExact d ell =
      nearSteadyCurvature d *
        (ell * Real.sqrt (smallRadiusRateExact d ell) - besselSteadyRadius d) ^ 2 :=
  (smallRadiusRateExact_branch_props hd hell hell_ub).2.2

/-- Small-$\ell$ asymptotic expansion $R_d(\ell) - \bigl(\ell_0^2/\ell^2 - 2/(\sqrt{\alpha_d}\,\ell)
\bigr) \to -(\alpha_d \ell_0^2)^{-1} = O(1)$ as $\ell \to 0^+$ (Eq. (10)). -/
theorem tendsto_smallRadiusRateExact_sub_asymptotic {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun ell : ℝ ↦ smallRadiusRateExact d ell - smallRadiusAsymptotic d ell)
      (𝓝[>] 0) (𝓝 (-(1 / nearSteadyCurvature d / (besselSteadyRadius d) ^ 2))) := by
  set ℓ₀ := besselSteadyRadius d
  set α := nearSteadyCurvature d
  set sα := Real.sqrt α
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hα : 0 < α := nearSteadyCurvature_pos hd
  have hsα : 0 < sα := sqrt_pos.mpr hα
  have hsα_sq : sα ^ 2 = α := Real.sq_sqrt hα.le
  let g : ℝ → ℝ := fun ell ↦ -4 / (α * (ℓ₀ + Real.sqrt (ℓ₀ ^ 2 - 4 * ell / sα)) ^ 2)
  have hg_cont : ContinuousAt g 0 := by
    have hrad : ContinuousAt (fun ell : ℝ ↦ Real.sqrt (ℓ₀ ^ 2 - 4 * ell / sα)) 0 :=
      (continuous_sqrt.continuousAt).comp (by fun_prop)
    have hden_ne : α * (ℓ₀ + Real.sqrt (ℓ₀ ^ 2 - 4 * (0 : ℝ) / sα)) ^ 2 ≠ 0 := by
      simp only [mul_zero, zero_div, sub_zero, Real.sqrt_sq hℓ₀.le]; positivity [hα, hℓ₀]
    exact continuousAt_const.div (continuousAt_const.mul ((continuousAt_const.add hrad).pow 2))
      hden_ne
  have hg_val : g 0 = -(1 / α / ℓ₀ ^ 2) := by
    dsimp only [g]
    simp only [mul_zero, zero_div, sub_zero, Real.sqrt_sq hℓ₀.le]
    field_simp [hα.ne', hℓ₀.ne']; ring
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (-(1 / α / ℓ₀ ^ 2))) := by
    rw [← hg_val]; exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hub : 0 < sα * ℓ₀ ^ 2 / 4 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hub] with ell hell
  have hdisc_pos : 0 < ℓ₀ ^ 2 - 4 * ell / sα := by
    rw [sub_pos, div_lt_iff₀ hsα]; linarith [hell.2]
  set Δ := Real.sqrt (ℓ₀ ^ 2 - 4 * ell / sα)
  have hΔ_nonneg : 0 ≤ Δ := sqrt_nonneg _
  have hΔ_sq : Δ ^ 2 = ℓ₀ ^ 2 - 4 * ell / sα := Real.sq_sqrt hdisc_pos.le
  have hsum_ne : ℓ₀ + Δ ≠ 0 := by linarith
  have hell_ne : ell ≠ 0 := hell.1.ne'
  have hsα_ne : sα ≠ 0 := hsα.ne'
  symm
  calc
    smallRadiusRateExact d ell - smallRadiusAsymptotic d ell
      = ((ℓ₀ + Δ) / (2 * ell)) ^ 2 - (ℓ₀ ^ 2 / ell ^ 2 - 2 / (sα * ell)) := by
        rw [smallRadiusRateExact_def, smallRadiusAsymptotic_def]
    _ = (sα * (ℓ₀ ^ 2 + 2 * ℓ₀ * Δ + Δ ^ 2 - 4 * ℓ₀ ^ 2) + 8 * ell) / (4 * sα * ell ^ 2) := by
        field_simp [hell_ne, hsα_ne]; ring
    _ = (2 * sα * ℓ₀ * (Δ - ℓ₀) + 4 * ell) / (4 * sα * ell ^ 2) := by
        rw [hΔ_sq]; field_simp [hell_ne, hsα_ne]; ring
    _ = (4 * ell * (Δ ^ 2 - ℓ₀ ^ 2)) / (4 * sα * ell ^ 2 * (ℓ₀ + Δ) ^ 2) := by
        have hrel : (2 * sα * ℓ₀ * (Δ - ℓ₀) + 4 * ell) * (ℓ₀ + Δ) ^ 2 =
            4 * ell * (Δ ^ 2 - ℓ₀ ^ 2) := by
          have h1 : (2 * sα * ℓ₀ * (Δ - ℓ₀) + 4 * ell) * (ℓ₀ + Δ) ^ 2 =
              2 * sα * ℓ₀ * (Δ ^ 2 - ℓ₀ ^ 2) * (ℓ₀ + Δ) + 4 * ell * (ℓ₀ + Δ) ^ 2 := by ring
          have h2 : Δ ^ 2 - ℓ₀ ^ 2 = -(4 * ell / sα) := by rw [hΔ_sq]; ring
          have hsα_cancel : sα * (4 * ell / sα) = 4 * ell := mul_div_cancel₀ _ hsα_ne
          rw [h1, h2]
          linear_combination -(2 * ℓ₀ * (ℓ₀ + Δ)) * hsα_cancel + 4 * ell * h2
        rw [← hrel]; field_simp [hell_ne, hsα_ne, hsum_ne]
    _ = -4 / (α * (ℓ₀ + Δ) ^ 2) := by
        rw [hΔ_sq, ← hsα_sq]; field_simp [hell_ne, hsα_ne, hsum_ne]; ring

/-- Explicit small-$\ell$ rate asymptotic in $d = 1$:
$R_1(\ell) \simeq \frac{\pi^2}{4\ell^2} - \sqrt{\frac{32}{3}}\,\frac{1}{\ell}$
(Eq. (65)). -/
theorem smallRadiusAsymptotic_one (ell : ℝ) :
    smallRadiusAsymptotic 1 ell =
      Real.pi ^ 2 / (4 * ell ^ 2) - Real.sqrt (32 / 3) / ell := by
  rw [smallRadiusAsymptotic_def, besselSteadyRadius_one, nearSteadyCurvature_one]
  have hsqrt : Real.sqrt (32 / 3) * Real.sqrt (3 / 8) = 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (32 / 3 : ℝ) * (3 / 8) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_ne : Real.sqrt (3 / 8) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have h2 : 2 / (Real.sqrt (3 / 8) * ell) = Real.sqrt (32 / 3) / ell := by
    rw [← hsqrt]; field_simp [hs_ne]
  rw [div_pow, h2]; ring

/-- Explicit small-$\ell$ rate asymptotic in $d = 3$:
$R_3(\ell) \simeq \frac{\pi^2}{\ell^2} - \frac{2}{\sqrt{\alpha_3}\,\ell}$ (Eq. (67)). -/
theorem smallRadiusAsymptotic_three (ell : ℝ) :
    smallRadiusAsymptotic 3 ell =
      Real.pi ^ 2 / ell ^ 2 - 2 / (Real.sqrt (nearSteadyCurvature 3) * ell) := by
  rw [smallRadiusAsymptotic_def, besselSteadyRadius_three]

/-- Rigorous decimal enclosure $5.7831 < \ell_0(2)^2 < 5.7832$ for the leading coefficient
in Eq. (66). -/
theorem besselSteadyRadius_two_sq_bounds :
    (57831 / 10000 : ℝ) < (besselSteadyRadius 2) ^ 2 ∧
      (besselSteadyRadius 2) ^ 2 < (57832 / 10000 : ℝ) := by
  have h := besselSteadyRadius_two_bounds
  exact ⟨by nlinarith, by nlinarith⟩

private lemma nearSteadyCurvature_two_tight_bounds :
    (149241 / 1000000 : ℝ) < nearSteadyCurvature 2 ∧
      nearSteadyCurvature 2 < (149246 / 1000000 : ℝ) := by
  rw [nearSteadyCurvature_def, deriv_besselProfile (besselSteadyRadius_pos (by decide)),
    besselSecondProfile_two_eq_besselY0]
  norm_num only [Nat.cast_ofNat, rpow_zero, div_one, neg_sq]
  have hJ := besselJ_one_besselSteadyRadius_two_bounds
  have hY := besselY_zero_besselSteadyRadius_two_bounds
  have h1 := integral_rpow_mul_besselProfile_two_bounds
  have h3 := integral_rpow_mul_besselProfile_cube_two_bounds
  have hnum : (2695136 / 10000000 : ℝ) < (Real.besselJ 1 (besselSteadyRadius 2)) ^ 2 ∧
      (Real.besselJ 1 (besselSteadyRadius 2)) ^ 2 < (2695147 / 10000000 : ℝ) := by
    constructor <;> nlinarith
  have hpiY : (1601967 / 1000000 : ℝ) < Real.pi * Real.besselY 0 (besselSteadyRadius 2) ∧
      Real.pi * Real.besselY 0 (besselSteadyRadius 2) < (1601983 / 1000000 : ℝ) :=
    ⟨by nlinarith [Real.pi_gt_d20], by nlinarith [Real.pi_lt_d20]⟩
  have hpiY2 : (2566298 / 1000000 : ℝ) < (Real.pi * Real.besselY 0 (besselSteadyRadius 2)) ^ 2 ∧
      (Real.pi * Real.besselY 0 (besselSteadyRadius 2)) ^ 2 < (2566350 / 1000000 : ℝ) := by
    constructor <;> nlinarith
  set I1 := ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * besselProfile 2 r
  set I3 := ∫ r in (0 : ℝ)..(besselSteadyRadius 2), r ^ (2 - 1) * (besselProfile 2 r) ^ 3
  set D := (Real.pi * Real.besselY 0 (besselSteadyRadius 2)) ^ 2 * I1 * I3
  have hI13 : (703677 / 1000000 : ℝ) < I1 * I3 ∧ I1 * I3 < (703679 / 1000000 : ℝ) := by
    constructor <;> nlinarith
  have hD : (1805845 / 1000000 : ℝ) < D ∧ D < (1805887 / 1000000 : ℝ) :=
    ⟨by dsimp [D]; rw [mul_assoc]; nlinarith, by dsimp [D]; rw [mul_assoc]; nlinarith⟩
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith),
    (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩

/-- Rigorous decimal enclosure $5.1770 < 2/\sqrt{\alpha_2} < 5.1771$ for the subleading $1/\ell$
coefficient in Eq. (66). -/
theorem smallRadiusAsymptotic_two_subleading_bounds :
    (51770 / 10000 : ℝ) < 2 / Real.sqrt (nearSteadyCurvature 2) ∧
      2 / Real.sqrt (nearSteadyCurvature 2) < (51771 / 10000 : ℝ) := by
  have hα_pos : 0 < nearSteadyCurvature 2 := nearSteadyCurvature_pos (by decide)
  have hs_pos : 0 < Real.sqrt (nearSteadyCurvature 2) := sqrt_pos.mpr hα_pos
  have hα := nearSteadyCurvature_two_tight_bounds
  have hsq : Real.sqrt (nearSteadyCurvature 2) ^ 2 = nearSteadyCurvature 2 :=
    Real.sq_sqrt hα_pos.le
  constructor
  · rw [lt_div_iff₀ hs_pos]
    nlinarith [sq_nonneg ((51770 / 10000 : ℝ) * Real.sqrt (nearSteadyCurvature 2) - 2)]
  · rw [div_lt_iff₀ hs_pos]
    nlinarith [sq_nonneg ((51771 / 10000 : ℝ) * Real.sqrt (nearSteadyCurvature 2) - 2)]

/-- Pointwise rigorous decimal enclosure for `smallRadiusAsymptotic 2 ell`
(Eq. (66)). -/
theorem smallRadiusAsymptotic_two_bounds {ell : ℝ} (hell : 0 < ell) :
    (57831 : ℝ) / (10000 * ell ^ 2) - 51771 / (10000 * ell) < smallRadiusAsymptotic 2 ell ∧
      smallRadiusAsymptotic 2 ell < 57832 / (10000 * ell ^ 2) - 51770 / (10000 * ell) := by
  rw [smallRadiusAsymptotic_def]
  have h1 := besselSteadyRadius_two_sq_bounds
  have h2 := smallRadiusAsymptotic_two_subleading_bounds
  have hlead_lo : (57831 : ℝ) / (10000 * ell ^ 2) < (besselSteadyRadius 2) ^ 2 / ell ^ 2 := by
    rw [← div_div]; exact div_lt_div_of_pos_right h1.1 (sq_pos_of_pos hell)
  have hlead_hi : (besselSteadyRadius 2) ^ 2 / ell ^ 2 < 57832 / (10000 * ell ^ 2) := by
    rw [← div_div]; exact div_lt_div_of_pos_right h1.2 (sq_pos_of_pos hell)
  have hsub_lo : (51770 : ℝ) / (10000 * ell) < 2 / (Real.sqrt (nearSteadyCurvature 2) * ell) := by
    rw [← div_div, ← div_div]; exact div_lt_div_of_pos_right h2.1 hell
  have hsub_hi : 2 / (Real.sqrt (nearSteadyCurvature 2) * ell) < 51771 / (10000 * ell) := by
    rw [← div_div, ← div_div]; exact div_lt_div_of_pos_right h2.2 hell
  exact ⟨by linarith, by linarith⟩

/-- Rigorous decimal enclosure $6.9836 < 2/\sqrt{\alpha_3} < 6.9837$ for the subleading $1/\ell$
coefficient in Eq. (67). -/
theorem smallRadiusAsymptotic_three_subleading_bounds :
    (69836 / 10000 : ℝ) < 2 / Real.sqrt (nearSteadyCurvature 3) ∧
      2 / Real.sqrt (nearSteadyCurvature 3) < (69837 / 10000 : ℝ) := by
  have hα_pos : 0 < nearSteadyCurvature 3 := nearSteadyCurvature_pos (by decide)
  have hs_pos : 0 < Real.sqrt (nearSteadyCurvature 3) := sqrt_pos.mpr hα_pos
  have hden : (12192675 / 1000000 : ℝ) <
      Real.pi * (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) ∧
      Real.pi * (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) <
      (12192677 / 1000000 : ℝ) :=
    ⟨by nlinarith [three_mul_sineIntegral_pi_sub_bounds, Real.pi_gt_d20],
     by nlinarith [three_mul_sineIntegral_pi_sub_bounds, Real.pi_lt_d20]⟩
  have hD_pos : 0 < Real.pi * (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi)) :=
    mul_pos pi_pos three_mul_sineIntegral_pi_sub_pos
  have hα_val : nearSteadyCurvature 3 *
      (Real.pi * (3 * Real.sineIntegral Real.pi - Real.sineIntegral (3 * Real.pi))) = 1 := by
    rw [nearSteadyCurvature_three, one_div_mul_cancel hD_pos.ne']
  have hsq : Real.sqrt (nearSteadyCurvature 3) ^ 2 = nearSteadyCurvature 3 :=
    Real.sq_sqrt hα_pos.le
  have hα_lo : (1000000 / 12192677 : ℝ) < nearSteadyCurvature 3 := by
    rw [nearSteadyCurvature_three, lt_div_iff₀ hD_pos]
    have : (1000000 / 12192677 : ℝ) * (12192677 / 1000000) = 1 := by norm_num
    nlinarith
  have hα_hi : nearSteadyCurvature 3 < (1000000 / 12192675 : ℝ) := by
    rw [nearSteadyCurvature_three, div_lt_iff₀ hD_pos]
    have : (1000000 / 12192675 : ℝ) * (12192675 / 1000000) = 1 := by norm_num
    nlinarith
  constructor
  · rw [lt_div_iff₀ hs_pos]
    nlinarith [sq_nonneg ((69836 / 10000 : ℝ) * Real.sqrt (nearSteadyCurvature 3) - 2)]
  · rw [div_lt_iff₀ hs_pos]
    nlinarith [sq_nonneg ((69837 / 10000 : ℝ) * Real.sqrt (nearSteadyCurvature 3) - 2)]

/-- Pointwise rigorous decimal enclosure for `smallRadiusAsymptotic 3 ell`
(Eq. (67)). -/
theorem smallRadiusAsymptotic_three_bounds {ell : ℝ} (hell : 0 < ell) :
    Real.pi ^ 2 / ell ^ 2 - 69837 / (10000 * ell) < smallRadiusAsymptotic 3 ell ∧
      smallRadiusAsymptotic 3 ell < Real.pi ^ 2 / ell ^ 2 - 69836 / (10000 * ell) := by
  rw [smallRadiusAsymptotic_three]
  have h := smallRadiusAsymptotic_three_subleading_bounds
  have hsub_lo : (69836 : ℝ) / (10000 * ell) < 2 / (Real.sqrt (nearSteadyCurvature 3) * ell) := by
    rw [← div_div, ← div_div]; exact div_lt_div_of_pos_right h.1 hell
  have hsub_hi : 2 / (Real.sqrt (nearSteadyCurvature 3) * ell) < 69837 / (10000 * ell) := by
    rw [← div_div, ← div_div]; exact div_lt_div_of_pos_right h.2 hell
  exact ⟨by linarith, by linarith⟩

/-- Small-$\ell$ bulk density normalization: the rescaled squared Bessel profile
$q_{\mathrm{bulk}}(r) = C_d (\ell_0/\ell)^d [F(\ell_0 r / \ell)]^2$ has unit total mass over the
$d$-dimensional ball of radius $\ell$ for every $d \ge 1$ and $\ell > 0$
(Eq. (68)). -/
theorem smallRadius_bulk_density_normalization {d : ℕ} (hd : 1 ≤ d) {ell : ℝ} (hell : 0 < ell) :
    let ℓ₀ := besselSteadyRadius d
    let C_d := (sphereSurfaceArea d *
      ∫ u in (0 : ℝ)..ℓ₀, u ^ (d - 1) * (besselProfile d u) ^ 2)⁻¹
    sphereSurfaceArea d * ∫ r in (0 : ℝ)..ell,
      r ^ (d - 1) * (C_d * (ℓ₀ ^ d / ell ^ d) * (besselProfile d (ℓ₀ * r / ell)) ^ 2) = 1 := by
  intro ℓ₀ C_d
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hc_pos : 0 < ℓ₀ / ell := div_pos hℓ₀ hell
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := ell)
    (fun u : ℝ ↦ u ^ (d - 1) * (besselProfile d u) ^ 2) hc_pos.ne'
  simp only [mul_zero, smul_eq_mul, div_mul_cancel₀ _ hell.ne'] at hcomp
  have hscale : ∫ r in (0 : ℝ)..ell,
      r ^ (d - 1) * (C_d * (ℓ₀ ^ d / ell ^ d) * (besselProfile d (ℓ₀ * r / ell)) ^ 2) =
      C_d * ∫ u in (0 : ℝ)..ℓ₀, u ^ (d - 1) * (besselProfile d u) ^ 2 := by
    have hfun : (fun r : ℝ ↦
        r ^ (d - 1) * (C_d * (ℓ₀ ^ d / ell ^ d) * (besselProfile d (ℓ₀ * r / ell)) ^ 2)) =
        fun r : ℝ ↦ C_d * ((ℓ₀ / ell) *
          (((ℓ₀ / ell) * r) ^ (d - 1) * (besselProfile d ((ℓ₀ / ell) * r)) ^ 2)) := by
      funext r
      rw [mul_pow, div_pow, mul_div_right_comm ℓ₀ r ell]
      have hd_eq : (ℓ₀ / ell) * (ℓ₀ ^ (d - 1) / ell ^ (d - 1)) = ℓ₀ ^ d / ell ^ d := by
        rw [div_mul_div_comm, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hd]
      rw [← hd_eq]; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcomp,
      ← mul_assoc (ℓ₀ / ell), mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hL2_pos : 0 < ∫ u in (0 : ℝ)..ℓ₀, u ^ (d - 1) * (besselProfile d u) ^ 2 := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (d - 1) * (besselProfile d u) ^ 2) (Icc 0 ℓ₀) :=
      (continuous_pow (d - 1)).continuousOn.mul
        (((continuousOn_besselProfile_Ici_small d).mono
          (fun _ hu ↦ (mem_Icc.mp hu).1)).pow 2)
    refine intervalIntegral.integral_pos hℓ₀ hcont
      (fun u hu ↦ mul_nonneg (pow_nonneg (mem_Ioc.mp hu).1.le _) (sq_nonneg _))
      ⟨ℓ₀ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact mul_pos (pow_pos (half_pos hℓ₀) _)
      (sq_pos_of_pos (besselProfile_pos_of_lt hd (half_pos hℓ₀).le (half_lt_self hℓ₀)))
  rw [hscale, ← mul_assoc, mul_comm (sphereSurfaceArea d) C_d, mul_assoc C_d]
  exact inv_mul_cancel₀ (mul_pos (sphereSurfaceArea_pos hd) hL2_pos).ne'

end Papers.arxiv_2012_12096

end
