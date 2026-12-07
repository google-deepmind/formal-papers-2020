/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.ConformalRadius
public import Papers.arxiv_2010_16381.HarmonicConjugate
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Conformal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Renormalized Ginzburg–Landau Energy on General Simply-Connected Domains

This module generalizes the Bethuel–Brezis–Hélein renormalized Ginzburg–Landau energy asymptotics
of `arXiv:2010.16381` (Section 2.6.1) from the unit disk (`HarmonicConjugate.lean`) to arbitrary
open simply-connected proper domains `Ω ⊂ ℂ`:

- `Papers.arxiv_2010_16381.domainRenormalizedEnergy`,
  `Papers.arxiv_2010_16381.exists_conformalMap_to_ball`,
  `Papers.arxiv_2010_16381.domainRenormalizedEnergy_conformalRadius_diag`,
  `Papers.arxiv_2010_16381.domainRenormalizedEnergy_disk_scaling`: Riemann-mapping wrapper,
  diagonal factor identity for the Bethuel–Brezis–Hélein conformal pullback energy
  `W_Ω(p, d; g_D ∘ φ) = W_D(φ ∘ p, d) - π ∑ i, d_i² log ‖φ'(p_i)‖` with diagonal factor
  `(1 - ‖φ (p i)‖²) * ‖φ'(p i)‖`, and positive disk-scaling check on `B(0, R)`.
- `Papers.arxiv_2010_16381.tendsto_domainRenormalizedEnergy_coalesce_same_sign`,
  `Papers.arxiv_2010_16381.tendsto_domainRenormalizedEnergy_coalesce_opp_sign`,
  `Papers.arxiv_2010_16381.tendsto_domainRenormalizedEnergy_boundary`,
  `Papers.arxiv_2010_16381.tendsto_domainRenormalizedEnergy_boundary_of_bdd_deriv`: same-sign
  repulsion (`→ +∞`), opposite-sign attraction (`→ -∞`), and boundary repulsion (`→ +∞` under
  distinctness of fixed poles and derivative-controlled boundary approach
  `(1 - ‖φ (z n)‖²) * ‖φ'(z n)‖ → 0` or bounded `‖φ'(z n)‖`).
- `Papers.arxiv_2010_16381.upperHalfPlaneSet`, `Papers.arxiv_2010_16381.cayleyToBall`,
  `Papers.arxiv_2010_16381.ballToUpperHalfPlane`,
  `Papers.arxiv_2010_16381.upperHalfPlane_cayley_witness`: concrete non-circular witness on the
  upper half-plane with explicit conformal radius `2 * z.im`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2010_16381

/-! ### Part 3: General simply-connected renormalized Ginzburg–Landau energy (Section 2.6.1) -/

/-- Pullback Bethuel–Brezis–Hélein (BBH) renormalized Ginzburg–Landau energy on a general
simply-connected proper domain `Ω ⊂ ℂ` via a conformal bijection `φ : Ω → B(0, 1)` under the
boundary-data pullback convention `g_Ω = g_D ∘ φ` (where `diskRenormalizedEnergy` corresponds to
the unit-disk boundary data `g_D` on `∂B(0, 1)` matching `diskNeumannPotential`):
`W_Ω(p, d; g_D ∘ φ) = W_{B(0, 1)}(φ ∘ p, d) - π ∑ i, d_i² log ‖φ'(p_i)‖`. -/
def domainRenormalizedEnergy (φ : ℂ → ℂ) {N : ℕ} (p : Fin N → ℂ) (d : Fin N → ℝ) : ℝ :=
  diskRenormalizedEnergy (φ ∘ p) d - Real.pi * ∑ i : Fin N, d i ^ 2 * Real.log ‖deriv φ (p i)‖

/-- Definitional unfolding of `domainRenormalizedEnergy`. -/
theorem domainRenormalizedEnergy_def (φ : ℂ → ℂ) {N : ℕ} :
    (domainRenormalizedEnergy φ (N := N)) = fun p d ↦
      diskRenormalizedEnergy (φ ∘ p) d -
        Real.pi * ∑ i : Fin N, d i ^ 2 * Real.log ‖deriv φ (p i)‖ := by
  rfl

/-- Evaluation of `domainRenormalizedEnergy` at `(φ, p, d)`. -/
@[simp, grind =]
theorem domainRenormalizedEnergy_apply (φ : ℂ → ℂ) {N : ℕ} (p : Fin N → ℂ) (d : Fin N → ℝ) :
    domainRenormalizedEnergy φ p d =
      diskRenormalizedEnergy (φ ∘ p) d -
        Real.pi * ∑ i : Fin N, d i ^ 2 * Real.log ‖deriv φ (p i)‖ := by
  rfl

/-- **Riemann mapping theorem wrapper** for any open simply-connected proper domain `Ω ⊂ ℂ`:
provides inverse biholomorphisms `φ : Ω → B(0, 1)` and `ψ : B(0, 1) → Ω` with nowhere-vanishing
complex derivatives. -/
theorem exists_conformalMap_to_ball {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ) :
    ∃ φ ψ : ℂ → ℂ,
      DifferentiableOn ℂ φ Ω ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
      Set.BijOn φ Ω (Metric.ball 0 1) ∧
      Set.BijOn ψ (Metric.ball 0 1) Ω ∧
      (∀ z ∈ Ω, ψ (φ z) = z) ∧
      (∀ w ∈ Metric.ball 0 1, φ (ψ w) = w) ∧
      (∀ z ∈ Ω, deriv φ z ≠ 0) ∧
      (∀ w ∈ Metric.ball 0 1, deriv ψ w ≠ 0) := by
  obtain ⟨e, he_src, he_tgt, he_diff, hes_diff, _, _⟩ :=
    TauCeti.riemannMapping_openPartialHomeomorph hΩo hΩc hΩ
  refine ⟨e, e.symm, he_diff, hes_diff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [he_src, he_tgt] using e.bijOn
  · simpa [he_src, he_tgt] using e.symm.bijOn
  · intro z hz; exact e.left_inv (he_src ▸ hz)
  · intro w hw; exact e.right_inv (he_tgt ▸ hw)
  · intro z hz
    have h_ev : e.symm ∘ e =ᶠ[𝓝 z] id := by
      filter_upwards [hΩo.mem_nhds hz] with y hy
      exact e.left_inv (he_src ▸ hy)
    have h1 : HasDerivAt e (deriv e z) z :=
      (he_diff.differentiableAt (hΩo.mem_nhds hz)).hasDerivAt
    have hez : e z ∈ Metric.ball (0 : ℂ) 1 := he_tgt ▸ e.map_source (he_src ▸ hz)
    have h2 : HasDerivAt e.symm (deriv e.symm (e z)) (e z) :=
      (hes_diff.differentiableAt (isOpen_ball.mem_nhds hez)).hasDerivAt
    have hcomp := (h2.comp z h1).congr_of_eventuallyEq h_ev.symm
    have hmul : deriv e.symm (e z) * deriv e z = 1 := by
      simpa using hcomp.unique (hasDerivAt_id z)
    intro h0
    rw [h0, mul_zero] at hmul
    norm_num at hmul
  · intro w hw
    have h_ev : e ∘ e.symm =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact e.right_inv (he_tgt ▸ hu)
    have h1 : HasDerivAt e.symm (deriv e.symm w) w :=
      (hes_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hesw : e.symm w ∈ Ω := he_src ▸ e.map_target (he_tgt ▸ hw)
    have h2 : HasDerivAt e (deriv e (e.symm w)) (e.symm w) :=
      (he_diff.differentiableAt (hΩo.mem_nhds hesw)).hasDerivAt
    have hcomp := (h2.comp w h1).congr_of_eventuallyEq h_ev.symm
    have hmul : deriv e (e.symm w) * deriv e.symm w = 1 := by
      simpa using hcomp.unique (hasDerivAt_id w)
    intro h0
    rw [h0, mul_zero] at hmul
    norm_num at hmul

private lemma conformalRadius_eq_one_sub_norm_sq_div_norm_deriv {Ω : Set ℂ} {φ ψ : ℂ → ℂ}
    (hΩo : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1)) (hψ_bij : Set.BijOn ψ (Metric.ball 0 1) Ω)
    (hφ_maps : Set.MapsTo φ Ω (Metric.ball 0 1))
    (hinv : ∀ z ∈ Ω, ψ (φ z) = z) {z : ℂ} (hz : z ∈ Ω) :
    Complex.conformalRadius z Ω = (1 - ‖φ z‖ ^ 2) / ‖deriv φ z‖ := by
  have ha : φ z ∈ Metric.ball (0 : ℂ) 1 := hφ_maps hz
  have ha_norm : ‖φ z‖ < 1 := mem_ball_zero_iff.mp ha
  have hcr_ball : Complex.conformalRadius (φ z) (Metric.ball 0 1) = 1 - ‖φ z‖ ^ 2 :=
    Complex.conformalRadius_ball_zero_of_mem ha
  have hcr_pos : 0 < Complex.conformalRadius (φ z) (Metric.ball 0 1) := by
    rw [hcr_ball]; nlinarith [norm_nonneg (φ z)]
  obtain ⟨f, hf⟩ := Complex.conformalRadius_pos_iff.mp hcr_pos
  have himg := Complex.conformalRadius_image hf hψ hψ_bij
  have h_ev : ψ ∘ φ =ᶠ[𝓝 z] id := by
    filter_upwards [hΩo.mem_nhds hz] with y hy
    exact hinv y hy
  have h1 : HasDerivAt φ (deriv φ z) z :=
    (hφ.differentiableAt (hΩo.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt ψ (deriv ψ (φ z)) (φ z) :=
    (hψ.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
  have hmul : deriv ψ (φ z) * deriv φ z = 1 := by
    simpa using ((h2.comp z h1).congr_of_eventuallyEq h_ev.symm).unique (hasDerivAt_id z)
  have hderiv_ψ : ‖deriv ψ (φ z)‖ = ‖deriv φ z‖⁻¹ := by
    have hnorm := congrArg norm hmul
    rw [norm_mul, norm_one] at hnorm
    exact eq_inv_of_mul_eq_one_left hnorm
  rw [← hinv z hz, himg.2, hinv z hz, hcr_ball, hderiv_ψ]
  ring

/-- **Diagonal factor identity (Section 2.6.1):** combining the unit-disk diagonal image terms
`-π d_i² log (1 - ‖φ (p i)‖²)` with the pullback derivative terms `-π d_i² log ‖φ'(p_i)‖` yields
the diagonal factor `(1 - ‖φ (p i)‖²) * ‖φ'(p_i)‖ = Complex.conformalRadius (p i) Ω * ‖φ'(p_i)‖²`.
-/
theorem domainRenormalizedEnergy_conformalRadius_diag {Ω : Set ℂ} {φ ψ : ℂ → ℂ} {N : ℕ}
    {p : Fin N → ℂ} {d : Fin N → ℝ}
    (hΩo : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1)) (hψ_bij : Set.BijOn ψ (Metric.ball 0 1) Ω)
    (hφ_maps : Set.MapsTo φ Ω (Metric.ball 0 1))
    (hinv : ∀ z ∈ Ω, ψ (φ z) = z) (hp : ∀ i : Fin N, p i ∈ Ω) :
    domainRenormalizedEnergy φ p d =
      -Real.pi * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        d i * d j * Real.log ‖φ (p i) - φ (p j)‖) -
      Real.pi * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        d i * d j * Real.log ‖1 - conj (φ (p j)) * φ (p i)‖) -
      Real.pi * ∑ i : Fin N, d i ^ 2 * Real.log ((1 - ‖φ (p i)‖ ^ 2) * ‖deriv φ (p i)‖) := by
  have _ := hψ_bij
  have hdiag : ∀ i : Fin N,
      -Real.pi * (d i * d i * Real.log ‖1 - conj (φ (p i)) * φ (p i)‖) -
        Real.pi * (d i ^ 2 * Real.log ‖deriv φ (p i)‖) =
      -Real.pi * (d i ^ 2 * Real.log ((1 - ‖φ (p i)‖ ^ 2) * ‖deriv φ (p i)‖)) := fun i ↦ by
    have ha : ‖φ (p i)‖ < 1 := mem_ball_zero_iff.mp (hφ_maps (hp i))
    have hnorm_diag : ‖1 - conj (φ (p i)) * φ (p i)‖ = 1 - ‖φ (p i)‖ ^ 2 := by
      have hconj : conj (φ (p i)) * φ (p i) = ((‖φ (p i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; ring
      rw [hconj]
      have hsub : (1 : ℂ) - ((‖φ (p i)‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖φ (p i)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg (φ (p i))])]
    have h_ev : ψ ∘ φ =ᶠ[𝓝 (p i)] id := by
      filter_upwards [hΩo.mem_nhds (hp i)] with y hy
      exact hinv y hy
    have hderiv_ne : deriv φ (p i) ≠ 0 := by
      have h1 : HasDerivAt φ (deriv φ (p i)) (p i) :=
        (hφ.differentiableAt (hΩo.mem_nhds (hp i))).hasDerivAt
      have h2 : HasDerivAt ψ (deriv ψ (φ (p i))) (φ (p i)) :=
        (hψ.differentiableAt (isOpen_ball.mem_nhds (hφ_maps (hp i)))).hasDerivAt
      have hmul : deriv ψ (φ (p i)) * deriv φ (p i) = 1 := by
        simpa using ((h2.comp (p i) h1).congr_of_eventuallyEq h_ev.symm).unique
          (hasDerivAt_id (p i))
      intro h0; rw [h0, mul_zero] at hmul; norm_num at hmul
    have hpos1 : 1 - ‖φ (p i)‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (φ (p i))]
    have hpos2 : ‖deriv φ (p i)‖ ≠ 0 := norm_ne_zero_iff.mpr hderiv_ne
    rw [hnorm_diag, Real.log_mul hpos1 hpos2]
    ring
  simp only [domainRenormalizedEnergy_apply, diskRenormalizedEnergy_apply, Function.comp_def]
  have hsplit : (∑ i : Fin N, ∑ j : Fin N, d i * d j * Real.log ‖1 - conj (φ (p j)) * φ (p i)‖) =
      (∑ i : Fin N, d i * d i * Real.log ‖1 - conj (φ (p i)) * φ (p i)‖) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        d i * d j * Real.log ‖1 - conj (φ (p j)) * φ (p i)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Finset.add_sum_erase Finset.univ
      (fun j ↦ d i * d j * Real.log ‖1 - conj (φ (p j)) * φ (p i)‖) (Finset.mem_univ i)).symm
  rw [hsplit]
  have hB1 : Real.pi * ∑ i : Fin N, d i * d i * Real.log ‖1 - conj (φ (p i)) * φ (p i)‖ =
      ∑ i : Fin N, Real.pi * (d i * d i * Real.log ‖1 - conj (φ (p i)) * φ (p i)‖) :=
    Finset.mul_sum _ _ _
  have hC : Real.pi * ∑ i : Fin N, d i ^ 2 * Real.log ‖deriv φ (p i)‖ =
      ∑ i : Fin N, Real.pi * (d i ^ 2 * Real.log ‖deriv φ (p i)‖) :=
    Finset.mul_sum _ _ _
  have hD : Real.pi * ∑ i : Fin N, d i ^ 2 * Real.log ((1 - ‖φ (p i)‖ ^ 2) * ‖deriv φ (p i)‖) =
      ∑ i : Fin N, Real.pi * (d i ^ 2 * Real.log ((1 - ‖φ (p i)‖ ^ 2) * ‖deriv φ (p i)‖)) :=
    Finset.mul_sum _ _ _
  have hdiag_sum :
      -(Real.pi * ∑ i : Fin N, d i * d i * Real.log ‖1 - conj (φ (p i)) * φ (p i)‖) -
        Real.pi * ∑ i : Fin N, d i ^ 2 * Real.log ‖deriv φ (p i)‖ =
      -(Real.pi * ∑ i : Fin N, d i ^ 2 * Real.log ((1 - ‖φ (p i)‖ ^ 2) * ‖deriv φ (p i)‖)) := by
    rw [hB1, hC, hD, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linarith [hdiag i]
  rw [mul_add]
  linarith [hdiag_sum]

/-- **Disk-scaling identity (Section 2.6.1):** on `B(0, R)` (`R > 0`) with Riemann map
`φ(z) = z / R`, a single degree-`1` singularity at the origin has BBH pullback energy
`W_{B(0, R)}(0, 1; g_D ∘ φ) = π log R` (positive for `R > 1` and diverging to `+∞` as
`R → +∞`), matching the Dirichlet energy expansion `π |log ρ| + π log R`. -/
theorem domainRenormalizedEnergy_disk_scaling {R : ℝ} (hR : 0 < R) :
    domainRenormalizedEnergy (fun z : ℂ ↦ z / (R : ℂ)) ![0] ![1] = Real.pi * Real.log R := by
  have hderiv : deriv (fun z : ℂ ↦ z / (R : ℂ)) 0 = (R : ℂ)⁻¹ := by
    have hd : HasDerivAt (fun z : ℂ ↦ z / (R : ℂ)) ((1 : ℂ) / (R : ℂ)) 0 :=
      (hasDerivAt_id (0 : ℂ)).div_const (R : ℂ)
    rw [hd.deriv, one_div]
  rw [domainRenormalizedEnergy_apply, diskRenormalizedEnergy_apply]
  simp only [Function.comp_def, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
    zero_div, map_zero, zero_mul, sub_zero, norm_one, Real.log_one, mul_zero,
    one_pow, one_mul, hderiv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le,
    Real.log_inv]
  have hempty : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
  rw [hempty, Finset.sum_empty]
  ring

private lemma tendsto_conformal_nhdsWithin {Ω : Set ℂ} {φ : ℂ → ℂ} {a : ℂ}
    (hΩo : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) (hφ_inj : Set.InjOn φ Ω) (ha : a ∈ Ω) :
    Filter.Tendsto φ (nhdsWithin a {a}ᶜ) (nhdsWithin (φ a) {φ a}ᶜ) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · exact ((hφ.differentiableAt (hΩo.mem_nhds ha)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds (hΩo.mem_nhds ha), self_mem_nhdsWithin] with z hzΩ hzne
    intro hmem
    exact hzne (hφ_inj hzΩ ha (Set.mem_singleton_iff.mp hmem))

private lemma continuousAt_finset_sum_re {N : ℕ} (s : Finset (Fin N))
    {f : Fin N → ℂ → ℝ} {x : ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s has ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; rw [Finset.sum_insert has]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_conformal_factor_sum {Ω : Set ℂ} {φ : ℂ → ℂ} {N : ℕ}
    {p : Fin N → ℂ} {d : Fin N → ℝ} (j₀ : Fin N) {a : ℂ}
    (hΩo : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) (hderiv_ne : deriv φ a ≠ 0) (ha : a ∈ Ω) :
    ContinuousAt (fun z : ℂ ↦
      Real.pi * ∑ i : Fin N, d i ^ 2 * Real.log ‖deriv φ (Function.update p j₀ z i)‖) a := by
  have hana : AnalyticOnNhd ℂ φ Ω := hφ.analyticOnNhd hΩo
  have hd_cont : ContinuousAt (deriv φ) a := (hana a ha).deriv.continuousAt
  refine continuousAt_const.mul (continuousAt_finset_sum_re Finset.univ fun i _ ↦ ?_)
  by_cases hi : i = j₀
  · subst hi
    simp only [Function.update_self]
    exact continuousAt_const.mul (hd_cont.norm.log (norm_ne_zero_iff.mpr hderiv_ne))
  · simp only [Function.update_of_ne hi]
    exact continuousAt_const

/-- **General same-sign vortex repulsion (Section 2.6.1):** when two singularities of the same
degree sign coalesce inside any open domain `Ω` mapped conformally into the unit disk,
`domainRenormalizedEnergy φ (update p j₀ z) d → +∞`. -/
theorem tendsto_domainRenormalizedEnergy_coalesce_same_sign {Ω : Set ℂ} {φ : ℂ → ℂ} {N : ℕ}
    {p : Fin N → ℂ} {d : Fin N → ℝ} {i₀ j₀ : Fin N}
    (hΩo : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) (hφ_inj : Set.InjOn φ Ω)
    (hφ_maps : Set.MapsTo φ Ω (Metric.ball 0 1)) (hderiv_ne : deriv φ (p i₀) ≠ 0)
    (hij : i₀ ≠ j₀) (hd : 0 < d i₀ * d j₀)
    (hp : ∀ k : Fin N, p k ∈ Ω) (hp_inj : Function.Injective p) :
    Filter.Tendsto (fun z : ℂ ↦ domainRenormalizedEnergy φ (Function.update p j₀ z) d)
      (nhdsWithin (p i₀) {p i₀}ᶜ) Filter.atTop := by
  have h_ball : ∀ k : Fin N, ‖(φ ∘ p) k‖ < 1 := fun k ↦ mem_ball_zero_iff.mp (hφ_maps (hp k))
  have h_inj : Function.Injective (φ ∘ p) := fun k l h ↦ hp_inj (hφ_inj (hp k) (hp l) h)
  have hdisk := (tendsto_diskRenormalizedEnergy_coalesce_same_sign hij hd h_ball h_inj).comp
    (tendsto_conformal_nhdsWithin hΩo hφ hφ_inj (hp i₀))
  have hdisk' : Filter.Tendsto
      (fun z : ℂ ↦ diskRenormalizedEnergy (φ ∘ Function.update p j₀ z) d)
      (nhdsWithin (p i₀) {p i₀}ᶜ) Filter.atTop := by
    refine hdisk.congr fun z ↦ ?_
    change diskRenormalizedEnergy (Function.update (φ ∘ p) j₀ (φ z)) d =
      diskRenormalizedEnergy (φ ∘ Function.update p j₀ z) d
    rw [← Function.comp_update]
  have hcont := continuousAt_conformal_factor_sum (φ := φ) (p := p) (d := d) j₀ hΩo hφ
    hderiv_ne (hp i₀)
  simpa only [domainRenormalizedEnergy_apply, sub_eq_add_neg, Pi.neg_apply] using
    hdisk'.atTop_add (hcont.neg.tendsto.mono_left nhdsWithin_le_nhds)

/-- **General opposite-sign vortex attraction (Section 2.6.1):** when two singularities of
opposite degree signs coalesce inside any open domain `Ω` mapped conformally into the unit disk,
`domainRenormalizedEnergy φ (update p j₀ z) d → -∞`. -/
theorem tendsto_domainRenormalizedEnergy_coalesce_opp_sign {Ω : Set ℂ} {φ : ℂ → ℂ} {N : ℕ}
    {p : Fin N → ℂ} {d : Fin N → ℝ} {i₀ j₀ : Fin N}
    (hΩo : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) (hφ_inj : Set.InjOn φ Ω)
    (hφ_maps : Set.MapsTo φ Ω (Metric.ball 0 1)) (hderiv_ne : deriv φ (p i₀) ≠ 0)
    (hij : i₀ ≠ j₀) (hd : d i₀ * d j₀ < 0)
    (hp : ∀ k : Fin N, p k ∈ Ω) (hp_inj : Function.Injective p) :
    Filter.Tendsto (fun z : ℂ ↦ domainRenormalizedEnergy φ (Function.update p j₀ z) d)
      (nhdsWithin (p i₀) {p i₀}ᶜ) Filter.atBot := by
  have h_ball : ∀ k : Fin N, ‖(φ ∘ p) k‖ < 1 := fun k ↦ mem_ball_zero_iff.mp (hφ_maps (hp k))
  have h_inj : Function.Injective (φ ∘ p) := fun k l h ↦ hp_inj (hφ_inj (hp k) (hp l) h)
  have hdisk := (tendsto_diskRenormalizedEnergy_coalesce_opp_sign hij hd h_ball h_inj).comp
    (tendsto_conformal_nhdsWithin hΩo hφ hφ_inj (hp i₀))
  have hdisk' : Filter.Tendsto
      (fun z : ℂ ↦ diskRenormalizedEnergy (φ ∘ Function.update p j₀ z) d)
      (nhdsWithin (p i₀) {p i₀}ᶜ) Filter.atBot := by
    refine hdisk.congr fun z ↦ ?_
    change diskRenormalizedEnergy (Function.update (φ ∘ p) j₀ (φ z)) d =
      diskRenormalizedEnergy (φ ∘ Function.update p j₀ z) d
    rw [← Function.comp_update]
  have hcont := continuousAt_conformal_factor_sum (φ := φ) (p := p) (d := d) j₀ hΩo hφ
    hderiv_ne (hp i₀)
  simpa only [domainRenormalizedEnergy_apply, sub_eq_add_neg, Pi.neg_apply] using
    hdisk'.atBot_add (hcont.neg.tendsto.mono_left nhdsWithin_le_nhds)

/-- **General boundary repulsion on a simply-connected proper domain `Ω ⊂ ℂ` (Section 2.6.1):**
when a singularity of nonzero degree `d i₀ ≠ 0` approaches `∂Ω` along `z n ∈ Ω` with
`Metric.infDist (z n) Ωᶜ → 0`, all fixed singularities `p k` (`k ≠ i₀`) pairwise distinct, and
diagonal conformal factor `(1 - ‖φ (z n)‖²) * ‖φ'(z n)‖ → 0` (which holds whenever `‖φ'(z n)‖`
is bounded, e.g. at smooth boundary points, though not at slit tips), the pullback renormalized
energy `domainRenormalizedEnergy φ (update p i₀ (z n)) d` diverges to `+∞`. -/
theorem tendsto_domainRenormalizedEnergy_boundary {Ω : Set ℂ} {φ ψ : ℂ → ℂ} {N : ℕ}
    {p : Fin N → ℂ} {d : Fin N → ℝ} {i₀ : Fin N}
    (hΩo : IsOpen Ω) (hΩne : Ω ≠ Set.univ)
    (hφ : DifferentiableOn ℂ φ Ω) (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hψ_bij : Set.BijOn ψ (Metric.ball 0 1) Ω) (hφ_maps : Set.MapsTo φ Ω (Metric.ball 0 1))
    (hinv1 : ∀ z ∈ Ω, ψ (φ z) = z)
    (hd : d i₀ ≠ 0) (hp_dom : ∀ k : Fin N, k ≠ i₀ → p k ∈ Ω)
    (hp_inj : ∀ k l : Fin N, k ≠ l → k ≠ i₀ → l ≠ i₀ → p k ≠ p l)
    {z : ℕ → ℂ} (hz_mem : ∀ n : ℕ, z n ∈ Ω)
    (hz_bdry : Filter.Tendsto (fun n ↦ Metric.infDist (z n) Ωᶜ) atTop (𝓝 0))
    (hdiag_tendsto : Filter.Tendsto
      (fun n ↦ (1 - ‖φ (z n)‖ ^ 2) * ‖deriv φ (z n)‖) atTop (𝓝 0)) :
    Filter.Tendsto (fun n : ℕ ↦ domainRenormalizedEnergy φ (Function.update p i₀ (z n)) d)
      atTop Filter.atTop := by
  have _ := hp_inj
  let q : ℕ → Fin N → ℂ := fun n ↦ Function.update p i₀ (z n)
  let M₀_nn : ℝ≥0 := (Finset.univ.erase i₀).sup (fun j ↦ ‖φ (p j)‖₊)
  let M₀ : ℝ := (M₀_nn : ℝ)
  have hM₀_nonneg : 0 ≤ M₀ := M₀_nn.coe_nonneg
  have hM₀_lt : M₀ < 1 := by
    have hlt_nn : M₀_nn < 1 := by
      rw [Finset.sup_lt_iff zero_lt_one]
      intro j hj
      exact mem_ball_zero_iff.mp (hφ_maps (hp_dom j (Finset.ne_of_mem_erase hj)))
    exact_mod_cast hlt_nn
  have hj_le_M₀ : ∀ j : Fin N, j ≠ i₀ → ‖φ (p j)‖ ≤ M₀ := fun j hj ↦ by
    have hnn : ‖φ (p j)‖₊ ≤ M₀_nn :=
      Finset.le_sup (f := fun k ↦ ‖φ (p k)‖₊) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact_mod_cast hnn
  let r : ℝ := (1 + M₀) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hK_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw; rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hw).trans_lt hr_lt
  let K : Set ℂ := ψ '' Metric.closedBall (0 : ℂ) r
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (hψ.continuousOn.mono hK_sub)
  have hK_ne : K.Nonempty := ⟨ψ 0, 0, mem_closedBall_self hr_pos.le, rfl⟩
  have hΩc_ne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩne
  have hinf_cont : Continuous (fun y : ℂ ↦ Metric.infDist y Ωᶜ) :=
    Metric.continuous_infDist_pt Ωᶜ
  obtain ⟨y₀, hy₀_K, hy₀_min⟩ := hK_compact.exists_isMinOn hK_ne hinf_cont.continuousOn
  have hy₀_Ω : y₀ ∈ Ω := by
    rcases hy₀_K with ⟨w, hw, rfl⟩
    exact hψ_bij.mapsTo (hK_sub hw)
  have hδ_pos : 0 < Metric.infDist y₀ Ωᶜ :=
    (Metric.infDist_pos_iff_notMem_closure hΩc_ne).mp
      (by rw [hΩo.isClosed_compl.closure_eq]; simpa using hy₀_Ω)
  have h_outside : ∀ᶠ n in atTop, r < ‖φ (z n)‖ := by
    have hev := hz_bdry.eventually (gt_mem_nhds hδ_pos)
    filter_upwards [hev] with n hn
    by_contra hle
    push Not at hle
    have hzK : z n ∈ K := ⟨φ (z n), mem_closedBall_zero_iff.mpr hle, hinv1 (z n) (hz_mem n)⟩
    have hmin := hy₀_min hzK
    change Metric.infDist y₀ Ωᶜ ≤ Metric.infDist (z n) Ωᶜ at hmin
    linarith
  have hderiv_ne : ∀ n : ℕ, deriv φ (z n) ≠ 0 := fun n ↦ by
    have h_ev : ψ ∘ φ =ᶠ[𝓝 (z n)] id := by
      filter_upwards [hΩo.mem_nhds (hz_mem n)] with y hy; exact hinv1 y hy
    have h1 : HasDerivAt φ (deriv φ (z n)) (z n) :=
      (hφ.differentiableAt (hΩo.mem_nhds (hz_mem n))).hasDerivAt
    have h2 : HasDerivAt ψ (deriv ψ (φ (z n))) (φ (z n)) :=
      (hψ.differentiableAt (isOpen_ball.mem_nhds (hφ_maps (hz_mem n)))).hasDerivAt
    have hmul : deriv ψ (φ (z n)) * deriv φ (z n) = 1 := by
      simpa using ((h2.comp (z n) h1).congr_of_eventuallyEq h_ev.symm).unique
        (hasDerivAt_id (z n))
    intro h0; rw [h0, mul_zero] at hmul; norm_num at hmul
  let rem : ℕ → ℝ := fun n ↦
    -Real.pi * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      d i * d j * Real.log ‖φ (q n i) - φ (q n j)‖) -
    Real.pi * (∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i₀, i₀),
      d x.1 * d x.2 * Real.log ‖1 - conj (φ (q n x.2)) * φ (q n x.1)‖) -
    Real.pi * ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 * Real.log ‖deriv φ (q n i)‖
  have hdecomp : ∀ n : ℕ,
      domainRenormalizedEnergy φ (q n) d =
        (-Real.pi * (d i₀ ^ 2)) * Real.log ((1 - ‖φ (z n)‖ ^ 2) * ‖deriv φ (z n)‖) + rem n := by
    intro n
    have ha : ‖φ (z n)‖ < 1 := mem_ball_zero_iff.mp (hφ_maps (hz_mem n))
    have hnorm_diag : ‖1 - conj (φ (z n)) * φ (z n)‖ = 1 - ‖φ (z n)‖ ^ 2 := by
      have hconj : conj (φ (z n)) * φ (z n) = ((‖φ (z n)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; ring
      rw [hconj]
      have hsub : (1 : ℂ) - ((‖φ (z n)‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖φ (z n)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg (φ (z n))])]
    have hpos1 : 1 - ‖φ (z n)‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (φ (z n))]
    have hpos2 : ‖deriv φ (z n)‖ ≠ 0 := norm_ne_zero_iff.mpr (hderiv_ne n)
    have himg : (∑ i : Fin N, ∑ j : Fin N,
        d i * d j * Real.log ‖1 - conj (φ (q n j)) * φ (q n i)‖) =
        d i₀ ^ 2 * Real.log (1 - ‖φ (z n)‖ ^ 2) +
        ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i₀, i₀),
          d x.1 * d x.2 * Real.log ‖1 - conj (φ (q n x.2)) * φ (q n x.1)‖ := by
      rw [← Fintype.sum_prod_type (fun x : Fin N × Fin N ↦
        d x.1 * d x.2 * Real.log ‖1 - conj (φ (q n x.2)) * φ (q n x.1)‖)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀, i₀))]
      congr 1
      simp only [q, Function.update_self, hnorm_diag]
      ring
    have hderiv_sum : (∑ i : Fin N, d i ^ 2 * Real.log ‖deriv φ (q n i)‖) =
        d i₀ ^ 2 * Real.log ‖deriv φ (z n)‖ +
        ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 * Real.log ‖deriv φ (q n i)‖ := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ d i ^ 2 * Real.log ‖deriv φ (q n i)‖)
        (Finset.mem_univ i₀)]
      simp only [q, Function.update_self]
    simp only [domainRenormalizedEnergy_apply, diskRenormalizedEnergy_apply, Function.comp_def, rem]
    rw [himg, hderiv_sum, Real.log_mul hpos1 hpos2]
    ring
  have hdiag_pos_tendsto : Filter.Tendsto
      (fun n ↦ (1 - ‖φ (z n)‖ ^ 2) * ‖deriv φ (z n)‖) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hdiag_tendsto, ?_⟩
    filter_upwards with n
    have ha : ‖φ (z n)‖ < 1 := mem_ball_zero_iff.mp (hφ_maps (hz_mem n))
    have hpos1 : 0 < 1 - ‖φ (z n)‖ ^ 2 := by nlinarith [norm_nonneg (φ (z n))]
    have hpos2 : 0 < ‖deriv φ (z n)‖ := norm_pos_iff.mpr (hderiv_ne n)
    exact mul_pos hpos1 hpos2
  have hmain_top : Filter.Tendsto
      (fun n : ℕ ↦ (-Real.pi * (d i₀ ^ 2)) *
        Real.log ((1 - ‖φ (z n)‖ ^ 2) * ‖deriv φ (z n)‖))
      atTop Filter.atTop := by
    have hlog := Real.tendsto_log_nhdsNE_zero.comp
      (hdiag_pos_tendsto.mono_right (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx))
    have hc_neg : -Real.pi * (d i₀ ^ 2) < 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hd2 : 0 < d i₀ ^ 2 := sq_pos_of_ne_zero hd
      nlinarith
    exact hlog.const_mul_atBot_of_neg hc_neg
  have hrem_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, C ≤ rem n := by
    let B1 : ℝ := max |Real.log (r - M₀)| |Real.log 2|
    let B2 : ℝ := max |Real.log (1 - M₀)| |Real.log 2|
    let rem_const : ℝ :=
      -Real.pi * (∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ (Finset.univ.erase i).erase i₀,
        d i * d j * Real.log ‖φ (p i) - φ (p j)‖) -
      Real.pi * (∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
        d i * d j * Real.log ‖1 - conj (φ (p j)) * φ (p i)‖) -
      Real.pi * ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 * Real.log ‖deriv φ (p i)‖
    let B_var : ℝ :=
      Real.pi * (2 * ∑ j ∈ Finset.univ.erase i₀, |d i₀ * d j| * B1 +
        2 * ∑ j ∈ Finset.univ.erase i₀, |d i₀ * d j| * B2)
    refine ⟨rem_const - B_var, ?_⟩
    filter_upwards [h_outside] with n hrn
    have hrM : 0 < r - M₀ := by dsimp [r]; linarith
    have h1M : 0 < 1 - M₀ := by linarith
    have hzn1 : ‖φ (z n)‖ < 1 := mem_ball_zero_iff.mp (hφ_maps (hz_mem n))
    have hlog_pair : ∀ j ∈ Finset.univ.erase i₀,
        |d i₀ * d j * Real.log ‖φ (z n) - φ (p j)‖| ≤ |d i₀ * d j| * B1 := fun j hj ↦ by
      have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hjM : ‖φ (p j)‖ ≤ M₀ := hj_le_M₀ j hjne
      have hlo : r - M₀ ≤ ‖φ (z n) - φ (p j)‖ := by
        linarith [norm_sub_norm_le (φ (z n)) (φ (p j))]
      have hhi : ‖φ (z n) - φ (p j)‖ ≤ 2 := by
        calc ‖φ (z n) - φ (p j)‖ ≤ ‖φ (z n)‖ + ‖φ (p j)‖ := norm_sub_le _ _
          _ ≤ 1 + M₀ := by linarith
          _ ≤ 2 := by linarith
      have hlog_lo : Real.log (r - M₀) ≤ Real.log ‖φ (z n) - φ (p j)‖ :=
        Real.log_le_log hrM hlo
      have hlog_hi : Real.log ‖φ (z n) - φ (p j)‖ ≤ Real.log 2 :=
        Real.log_le_log (lt_of_lt_of_le hrM hlo) hhi
      have hlog_abs : |Real.log ‖φ (z n) - φ (p j)‖| ≤ B1 :=
        abs_le.mpr
          ⟨by linarith [neg_abs_le (Real.log (r - M₀)),
              le_max_left |Real.log (r - M₀)| |Real.log 2|],
            hlog_hi.trans (le_abs_self _ |>.trans (le_max_right _ _))⟩
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hlog_abs (abs_nonneg _)
    have hlog_img : ∀ j ∈ Finset.univ.erase i₀,
        |d i₀ * d j * Real.log ‖1 - conj (φ (p j)) * φ (z n)‖| ≤ |d i₀ * d j| * B2 := fun j hj ↦ by
      have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hjM : ‖φ (p j)‖ ≤ M₀ := hj_le_M₀ j hjne
      have hmul_le : ‖conj (φ (p j)) * φ (z n)‖ ≤ M₀ := by
        rw [norm_mul, Complex.norm_conj]
        calc ‖φ (p j)‖ * ‖φ (z n)‖ ≤ M₀ * 1 :=
              mul_le_mul hjM hzn1.le (norm_nonneg _) hM₀_nonneg
          _ = M₀ := mul_one _
      have hlo : 1 - M₀ ≤ ‖1 - conj (φ (p j)) * φ (z n)‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (conj (φ (p j)) * φ (z n))
        rw [norm_one] at htri
        linarith
      have hhi : ‖1 - conj (φ (p j)) * φ (z n)‖ ≤ 2 := by
        calc ‖1 - conj (φ (p j)) * φ (z n)‖ ≤ ‖(1 : ℂ)‖ + ‖conj (φ (p j)) * φ (z n)‖ :=
              norm_sub_le _ _
          _ ≤ 1 + M₀ := by rw [norm_one]; linarith
          _ ≤ 2 := by linarith
      have hlog_lo : Real.log (1 - M₀) ≤ Real.log ‖1 - conj (φ (p j)) * φ (z n)‖ :=
        Real.log_le_log h1M hlo
      have hlog_hi : Real.log ‖1 - conj (φ (p j)) * φ (z n)‖ ≤ Real.log 2 :=
        Real.log_le_log (lt_of_lt_of_le h1M hlo) hhi
      have hlog_abs : |Real.log ‖1 - conj (φ (p j)) * φ (z n)‖| ≤ B2 :=
        abs_le.mpr
          ⟨by linarith [neg_abs_le (Real.log (1 - M₀)),
              le_max_left |Real.log (1 - M₀)| |Real.log 2|],
            hlog_hi.trans (le_abs_self _ |>.trans (le_max_right _ _))⟩
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hlog_abs (abs_nonneg _)
    have hrem_eq : rem n = rem_const -
        Real.pi * (2 * ∑ j ∈ Finset.univ.erase i₀,
          d i₀ * d j * Real.log ‖φ (z n) - φ (p j)‖) -
        Real.pi * (∑ j ∈ Finset.univ.erase i₀,
            d i₀ * d j * Real.log ‖1 - conj (φ (p j)) * φ (z n)‖ +
          ∑ j ∈ Finset.univ.erase i₀,
            d j * d i₀ * Real.log ‖1 - conj (φ (z n)) * φ (p j)‖) := by
      have hpair_split :
          (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            d i * d j * Real.log ‖φ (q n i) - φ (q n j)‖) =
          2 * ∑ j ∈ Finset.univ.erase i₀, d i₀ * d j * Real.log ‖φ (z n) - φ (p j)‖ +
          ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ (Finset.univ.erase i).erase i₀,
            d i * d j * Real.log ‖φ (p i) - φ (p j)‖ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀_term : (∑ j ∈ Finset.univ.erase i₀,
            d i₀ * d j * Real.log ‖φ (q n i₀) - φ (q n j)‖) =
            ∑ j ∈ Finset.univ.erase i₀, d i₀ * d j * Real.log ‖φ (z n) - φ (p j)‖ :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp only [q, Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hrest_split : (∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i,
            d i * d j * Real.log ‖φ (q n i) - φ (q n j)‖) =
            (∑ i ∈ Finset.univ.erase i₀,
              d i * d i₀ * Real.log ‖φ (p i) - φ (z n)‖) +
            (∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ (Finset.univ.erase i).erase i₀,
              d i * d j * Real.log ‖φ (p i) - φ (p j)‖) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hine : i ≠ i₀ := Finset.ne_of_mem_erase hi
          have hi₀mem : i₀ ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hine.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hi₀mem]
          congr 1
          · simp only [q, Function.update_self, Function.update_of_ne hine]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
            simp only [q, Function.update_of_ne hine, Function.update_of_ne hjne]
        have hsymm : (∑ i ∈ Finset.univ.erase i₀,
            d i * d i₀ * Real.log ‖φ (p i) - φ (z n)‖) =
            ∑ j ∈ Finset.univ.erase i₀, d i₀ * d j * Real.log ‖φ (z n) - φ (p j)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_sub_rev]; ring
        rw [hi₀_term, hrest_split, hsymm]
        ring
      have himg_split :
          (∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i₀, i₀),
            d x.1 * d x.2 * Real.log ‖1 - conj (φ (q n x.2)) * φ (q n x.1)‖) =
          (∑ j ∈ Finset.univ.erase i₀,
              d i₀ * d j * Real.log ‖1 - conj (φ (p j)) * φ (z n)‖ +
            ∑ j ∈ Finset.univ.erase i₀,
              d j * d i₀ * Real.log ‖1 - conj (φ (z n)) * φ (p j)‖) +
          ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
            d i * d j * Real.log ‖1 - conj (φ (p j)) * φ (p i)‖ := by
        let f : Fin N × Fin N → ℝ := fun x ↦
          d x.1 * d x.2 * Real.log ‖1 - conj (φ (q n x.2)) * φ (q n x.1)‖
        have hfull : ∑ x : Fin N × Fin N, f x =
            f (i₀, i₀) + ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i₀, i₀), f x :=
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (i₀, i₀))).symm
        have hprod : ∑ x : Fin N × Fin N, f x = ∑ i : Fin N, ∑ j : Fin N, f (i, j) :=
          Fintype.sum_prod_type f
        have hrow : ∑ i : Fin N, ∑ j : Fin N, f (i, j) =
            f (i₀, i₀) +
            (∑ j ∈ Finset.univ.erase i₀, f (i₀, j) + ∑ j ∈ Finset.univ.erase i₀, f (j, i₀)) +
            ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀, f (i, j) := by
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : Fin N, f (i, j))
            (Finset.mem_univ i₀)]
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f (i₀, j)) (Finset.mem_univ i₀)]
          have hcol : (∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin N, f (i, j)) =
              ∑ i ∈ Finset.univ.erase i₀, f (i, i₀) +
              ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀, f (i, j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (Finset.add_sum_erase Finset.univ (fun j ↦ f (i, j)) (Finset.mem_univ i₀)).symm
          rw [hcol]
          ring
        have hsum_eq : ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i₀, i₀), f x =
            (∑ j ∈ Finset.univ.erase i₀, f (i₀, j) + ∑ j ∈ Finset.univ.erase i₀, f (j, i₀)) +
            ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀, f (i, j) := by
          linarith [hfull, hprod, hrow]
        rw [hsum_eq]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [f, q, Function.update_self,
              Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [f, q, Function.update_self,
              Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [f, q, Function.update_of_ne (Finset.ne_of_mem_erase hi),
            Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hder_eq : (∑ i ∈ Finset.univ.erase i₀, d i ^ 2 * Real.log ‖deriv φ (q n i)‖) =
          ∑ i ∈ Finset.univ.erase i₀, d i ^ 2 * Real.log ‖deriv φ (p i)‖ :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [q, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      dsimp only [rem, rem_const]
      rw [hpair_split, himg_split, hder_eq]
      ring
    have hconj_norm : ∀ j : Fin N,
        ‖1 - conj (φ (z n)) * φ (p j)‖ = ‖1 - conj (φ (p j)) * φ (z n)‖ := fun j ↦ by
      have hbar : starRingEnd ℂ (1 - conj (φ (p j)) * φ (z n)) =
          1 - conj (φ (z n)) * φ (p j) := by
        simp [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply]; ring
      rw [← hbar, Complex.norm_conj]
    have hle1 : 2 * ∑ j ∈ Finset.univ.erase i₀, d i₀ * d j * Real.log ‖φ (z n) - φ (p j)‖ ≤
        2 * ∑ j ∈ Finset.univ.erase i₀, |d i₀ * d j| * B1 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
      exact (le_abs_self _).trans (hlog_pair j hj)
    have hle2 : (∑ j ∈ Finset.univ.erase i₀,
          d i₀ * d j * Real.log ‖1 - conj (φ (p j)) * φ (z n)‖ +
        ∑ j ∈ Finset.univ.erase i₀,
          d j * d i₀ * Real.log ‖1 - conj (φ (z n)) * φ (p j)‖) ≤
        2 * ∑ j ∈ Finset.univ.erase i₀, |d i₀ * d j| * B2 := by
      have hsame : (∑ j ∈ Finset.univ.erase i₀,
            d j * d i₀ * Real.log ‖1 - conj (φ (z n)) * φ (p j)‖) =
          ∑ j ∈ Finset.univ.erase i₀,
            d i₀ * d j * Real.log ‖1 - conj (φ (p j)) * φ (z n)‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hconj_norm j]; ring
      rw [hsame, ← two_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
      exact (le_abs_self _).trans (hlog_img j hj)
    rw [hrem_eq]
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    dsimp only [B_var]
    nlinarith [hle1, hle2, hpi]
  rcases hrem_bdd with ⟨C, hC⟩
  have hfun : (fun n : ℕ ↦ domainRenormalizedEnergy φ (q n) d) =
      fun n : ℕ ↦ (-Real.pi * (d i₀ ^ 2)) *
        Real.log ((1 - ‖φ (z n)‖ ^ 2) * ‖deriv φ (z n)‖) + rem n :=
    funext hdecomp
  rw [hfun]
  refine Filter.tendsto_atTop_mono' atTop ?_
    (hmain_top.atTop_add (tendsto_const_nhds (x := C)))
  filter_upwards [hC] with n hn
  linarith

private lemma tendsto_norm_conformal_one_of_infDist {Ω : Set ℂ} {φ ψ : ℂ → ℂ}
    (hΩo : IsOpen Ω) (hΩne : Ω ≠ Set.univ)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hψ_bij : Set.BijOn ψ (Metric.ball 0 1) Ω) (hφ_maps : Set.MapsTo φ Ω (Metric.ball 0 1))
    (hinv1 : ∀ z ∈ Ω, ψ (φ z) = z)
    {z : ℕ → ℂ} (hz_mem : ∀ n : ℕ, z n ∈ Ω)
    (hz_bdry : Filter.Tendsto (fun n ↦ Metric.infDist (z n) Ωᶜ) atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r : ℝ := 1 - min ε 1 / 2
  have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith [min_le_right ε 1]
  have hr_lt : r < 1 := by dsimp [r]; linarith [lt_min hε zero_lt_one]
  have hK_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw; rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hw).trans_lt hr_lt
  let K : Set ℂ := ψ '' Metric.closedBall (0 : ℂ) r
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hψ.continuousOn.mono hK_sub)
  have hK_ne : K.Nonempty := ⟨ψ 0, 0, mem_closedBall_self hr_nonneg, rfl⟩
  have hΩc_ne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩne
  obtain ⟨y₀, hy₀_K, hy₀_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (Metric.continuous_infDist_pt Ωᶜ).continuousOn
  have hy₀_Ω : y₀ ∈ Ω := by
    rcases hy₀_K with ⟨w, hw, rfl⟩
    exact hψ_bij.mapsTo (hK_sub hw)
  have hδ_pos : 0 < Metric.infDist y₀ Ωᶜ :=
    (Metric.infDist_pos_iff_notMem_closure hΩc_ne).mp
      (by rw [hΩo.isClosed_compl.closure_eq]; simpa using hy₀_Ω)
  filter_upwards [hz_bdry.eventually (gt_mem_nhds hδ_pos)] with n hn
  have hr_lt_norm : r < ‖φ (z n)‖ := by
    by_contra hle
    push Not at hle
    have hzK : z n ∈ K := ⟨φ (z n), mem_closedBall_zero_iff.mpr hle, hinv1 (z n) (hz_mem n)⟩
    have hmin := hy₀_min hzK
    change Metric.infDist y₀ Ωᶜ ≤ Metric.infDist (z n) Ωᶜ at hmin
    linarith
  have hnorm_lt : ‖φ (z n)‖ < 1 := mem_ball_zero_iff.mp (hφ_maps (hz_mem n))
  rw [Real.dist_eq, abs_of_neg (by linarith)]
  have hmin_le : min ε 1 ≤ ε := min_le_left ε 1
  dsimp [r] at hr_lt_norm
  linarith

/-- **Boundary repulsion under bounded conformal derivative (Section 2.6.1):** when a singularity
of nonzero degree `d i₀ ≠ 0` approaches `∂Ω` along `z n ∈ Ω` with `Metric.infDist (z n) Ωᶜ → 0`,
all fixed singularities `p k` (`k ≠ i₀`) pairwise distinct, and `‖φ'(z n)‖` eventually bounded
above (e.g. near any smooth boundary point), `(1 - ‖φ (z n)‖²) * ‖φ'(z n)‖ → 0` and hence
`domainRenormalizedEnergy φ (update p i₀ (z n)) d → +∞`. -/
theorem tendsto_domainRenormalizedEnergy_boundary_of_bdd_deriv {Ω : Set ℂ} {φ ψ : ℂ → ℂ} {N : ℕ}
    {p : Fin N → ℂ} {d : Fin N → ℝ} {i₀ : Fin N}
    (hΩo : IsOpen Ω) (hΩne : Ω ≠ Set.univ)
    (hφ : DifferentiableOn ℂ φ Ω) (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hψ_bij : Set.BijOn ψ (Metric.ball 0 1) Ω) (hφ_maps : Set.MapsTo φ Ω (Metric.ball 0 1))
    (hinv1 : ∀ z ∈ Ω, ψ (φ z) = z)
    (hd : d i₀ ≠ 0) (hp_dom : ∀ k : Fin N, k ≠ i₀ → p k ∈ Ω)
    (hp_inj : ∀ k l : Fin N, k ≠ l → k ≠ i₀ → l ≠ i₀ → p k ≠ p l)
    {z : ℕ → ℂ} (hz_mem : ∀ n : ℕ, z n ∈ Ω)
    (hz_bdry : Filter.Tendsto (fun n ↦ Metric.infDist (z n) Ωᶜ) atTop (𝓝 0))
    (hderiv_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, ‖deriv φ (z n)‖ ≤ C) :
    Filter.Tendsto (fun n : ℕ ↦ domainRenormalizedEnergy φ (Function.update p i₀ (z n)) d)
      atTop Filter.atTop := by
  have hnorm_one : Filter.Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) :=
    tendsto_norm_conformal_one_of_infDist hΩo hΩne hψ hψ_bij hφ_maps hinv1 hz_mem hz_bdry
  have h1_sub : Filter.Tendsto (fun n ↦ 1 - ‖φ (z n)‖ ^ 2) atTop (𝓝 0) := by
    have hsq := (hnorm_one.pow 2).const_sub 1
    simpa using hsq
  rcases hderiv_bdd with ⟨C, hC⟩
  have h0_tend : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hC_tend : Filter.Tendsto (fun n ↦ (1 - ‖φ (z n)‖ ^ 2) * C) atTop (𝓝 0) := by
    simpa using h1_sub.mul_const C
  have hdiag : Filter.Tendsto
      (fun n ↦ (1 - ‖φ (z n)‖ ^ 2) * ‖deriv φ (z n)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0_tend hC_tend ?_ ?_
    · filter_upwards with n
      have ha : ‖φ (z n)‖ < 1 := mem_ball_zero_iff.mp (hφ_maps (hz_mem n))
      exact mul_nonneg (by nlinarith [norm_nonneg (φ (z n))]) (norm_nonneg _)
    · filter_upwards [hC] with n hn
      have ha : ‖φ (z n)‖ < 1 := mem_ball_zero_iff.mp (hφ_maps (hz_mem n))
      exact mul_le_mul_of_nonneg_left hn (by nlinarith [norm_nonneg (φ (z n))])
  exact tendsto_domainRenormalizedEnergy_boundary hΩo hΩne hφ hψ hψ_bij hφ_maps hinv1
    hd hp_dom hp_inj hz_mem hz_bdry hdiag

/-! ### Part 4: Concrete non-circular simply-connected witness (upper half-plane) -/

/-- The upper half-plane `{z : ℂ | 0 < z.im}` as a non-circular simply-connected proper domain. -/
def upperHalfPlaneSet : Set ℂ := {z : ℂ | 0 < z.im}

/-- The Cayley transform `z ↦ (z - i) / (z + i)` mapping `upperHalfPlaneSet` conformally onto
the open unit disk `Metric.ball 0 1`. -/
def cayleyToBall (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

/-- The inverse Cayley transform `w ↦ i * (1 + w) / (1 - w)` mapping `Metric.ball 0 1`
conformally onto `upperHalfPlaneSet`. -/
def ballToUpperHalfPlane (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

/-- `upperHalfPlaneSet` is open, simply connected, and proper (`≠ Set.univ`). -/
theorem upperHalfPlaneSet_props :
    IsOpen upperHalfPlaneSet ∧ IsSimplyConnected upperHalfPlaneSet ∧
      upperHalfPlaneSet ≠ Set.univ := by
  have hconv : Convex ℝ upperHalfPlaneSet := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hy
    · have h1 : 0 < a * x.im := mul_pos ha_pos hx
      have h2 : 0 ≤ b * y.im := mul_nonneg hb (le_of_lt hy)
      linarith
  have hne : upperHalfPlaneSet.Nonempty := ⟨Complex.I, by simp [upperHalfPlaneSet]⟩
  have : ContractibleSpace upperHalfPlaneSet := hconv.contractibleSpace hne
  have hsc : IsSimplyConnected upperHalfPlaneSet := SimplyConnectedSpace.ofContractible _
  refine ⟨isOpen_lt continuous_const Complex.continuous_im, hsc, ?_⟩
  intro h
  have hmem : (0 : ℂ) ∈ upperHalfPlaneSet := h ▸ Set.mem_univ 0
  simp [upperHalfPlaneSet] at hmem

private lemma add_I_ne_zero_of_mem_uhp {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    z + Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
  change 0 < z.im at hz
  linarith

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - w ≠ 0 := by
  intro h
  have h1 : w = 1 := (sub_eq_zero.mp h).symm
  rw [mem_ball_zero_iff, h1, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma norm_cayleyToBall_sq {z : ℂ} (hz : z + Complex.I ≠ 0) :
    1 - ‖cayleyToBall z‖ ^ 2 = 4 * z.im / ‖z + Complex.I‖ ^ 2 := by
  rw [cayleyToBall, norm_div, div_pow]
  have hpos : ‖z + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [one_sub_div hpos]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.I_re, add_zero, sub_zero,
    Complex.add_im, Complex.sub_im, Complex.I_im]
  ring

/-- The Cayley pair `(cayleyToBall, ballToUpperHalfPlane)` forms an inverse biholomorphism
between `upperHalfPlaneSet` and `Metric.ball 0 1`, yielding the exact conformal radius
`Complex.conformalRadius z upperHalfPlaneSet = 2 * z.im` and boundary repulsion along
`z n = i / (n + 1)`. -/
theorem upperHalfPlane_cayley_witness :
    DifferentiableOn ℂ cayleyToBall upperHalfPlaneSet ∧
    DifferentiableOn ℂ ballToUpperHalfPlane (Metric.ball 0 1) ∧
    Set.BijOn cayleyToBall upperHalfPlaneSet (Metric.ball 0 1) ∧
    Set.BijOn ballToUpperHalfPlane (Metric.ball 0 1) upperHalfPlaneSet ∧
    (∀ z ∈ upperHalfPlaneSet, Complex.conformalRadius z upperHalfPlaneSet = 2 * z.im) ∧
    Filter.Tendsto (fun n : ℕ ↦ domainRenormalizedEnergy cayleyToBall
        (Function.update ![Complex.I, 1 + Complex.I] 0 (Complex.I / ((n : ℂ) + 1))) ![1, 1])
      atTop Filter.atTop := by
  have hφ_diff : DifferentiableOn ℂ cayleyToBall upperHalfPlaneSet := by
    intro z hz
    exact ((differentiableAt_id (𝕜 := ℂ) |>.sub (differentiableAt_const _)).div
      (differentiableAt_id (𝕜 := ℂ) |>.add (differentiableAt_const _))
      (add_I_ne_zero_of_mem_uhp hz)).differentiableWithinAt
  have hψ_diff : DifferentiableOn ℂ ballToUpperHalfPlane (Metric.ball 0 1) := by
    intro w hw
    exact (((differentiableAt_const _).mul
      ((differentiableAt_const _).add differentiableAt_id)).div
      ((differentiableAt_const _).sub differentiableAt_id)
      (one_sub_ne_zero_of_mem_ball hw)).differentiableWithinAt
  have hφ_maps : Set.MapsTo cayleyToBall upperHalfPlaneSet (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    have hzI := add_I_ne_zero_of_mem_uhp hz
    have hsq := norm_cayleyToBall_sq hzI
    have hpos_den : 0 < ‖z + Complex.I‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hzI)
    have hgt : 0 < 1 - ‖cayleyToBall z‖ ^ 2 := by
      rw [hsq]; exact div_pos (by change 0 < z.im at hz; linarith) hpos_den
    nlinarith [norm_nonneg (cayleyToBall z)]
  have hψ_maps : Set.MapsTo ballToUpperHalfPlane (Metric.ball 0 1) upperHalfPlaneSet := by
    intro w hw
    change 0 < (ballToUpperHalfPlane w).im
    have h1w := one_sub_ne_zero_of_mem_ball hw
    rw [show ballToUpperHalfPlane w =
        (((Complex.normSq (1 - w))⁻¹ : ℝ) : ℂ) *
          (Complex.I * (1 + w) * starRingEnd ℂ (1 - w)) by
      rw [ballToUpperHalfPlane, div_eq_mul_inv, Complex.inv_def]; ring, Complex.im_ofReal_mul]
    have hpos_nsq : 0 < (Complex.normSq (1 - w))⁻¹ := inv_pos.mpr (Complex.normSq_pos.mpr h1w)
    refine mul_pos hpos_nsq ?_
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      map_sub, map_one, Complex.sub_re, Complex.conj_re, Complex.sub_im, Complex.conj_im,
      zero_mul, one_mul, zero_add, zero_sub]
    have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    nlinarith [norm_nonneg w]
  have hinv1 : ∀ z ∈ upperHalfPlaneSet, ballToUpperHalfPlane (cayleyToBall z) = z := by
    intro z hz
    have hzI := add_I_ne_zero_of_mem_uhp hz
    rw [ballToUpperHalfPlane, cayleyToBall]
    field_simp [hzI]
    ring
  have hinv2 : ∀ w ∈ Metric.ball 0 1, cayleyToBall (ballToUpperHalfPlane w) = w := by
    intro w hw
    have h1w := one_sub_ne_zero_of_mem_ball hw
    rw [cayleyToBall, ballToUpperHalfPlane]
    field_simp [h1w]
    ring
  have hφ_bij : Set.BijOn cayleyToBall upperHalfPlaneSet (Metric.ball 0 1) :=
    Set.BijOn.mk hφ_maps (fun z₁ hz₁ z₂ hz₂ heq ↦ by
      rw [← hinv1 z₁ hz₁, ← hinv1 z₂ hz₂, heq])
      (fun w hw ↦ ⟨ballToUpperHalfPlane w, hψ_maps hw, hinv2 w hw⟩)
  have hψ_bij : Set.BijOn ballToUpperHalfPlane (Metric.ball 0 1) upperHalfPlaneSet :=
    Set.BijOn.mk hψ_maps (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      rw [← hinv2 w₁ hw₁, ← hinv2 w₂ hw₂, heq])
      (fun z hz ↦ ⟨cayleyToBall z, hφ_maps hz, hinv1 z hz⟩)
  have hderiv_cayley : ∀ z ∈ upperHalfPlaneSet,
      deriv cayleyToBall z = (2 * Complex.I) / (z + Complex.I) ^ 2 := by
    intro z hz
    have hzI := add_I_ne_zero_of_mem_uhp hz
    have hd : HasDerivAt cayleyToBall
        (((1 - 0) * (z + Complex.I) - (z - Complex.I) * (1 + 0)) / (z + Complex.I) ^ 2) z :=
      ((hasDerivAt_id z).sub (hasDerivAt_const z Complex.I)).div
        ((hasDerivAt_id z).add (hasDerivAt_const z Complex.I)) hzI
    rw [hd.deriv]
    ring
  have hcr : ∀ z ∈ upperHalfPlaneSet, Complex.conformalRadius z upperHalfPlaneSet = 2 * z.im := by
    intro z hz
    have hzI := add_I_ne_zero_of_mem_uhp hz
    rw [conformalRadius_eq_one_sub_norm_sq_div_norm_deriv upperHalfPlaneSet_props.1
      hφ_diff hψ_diff hψ_bij hφ_maps hinv1 hz, norm_cayleyToBall_sq hzI, hderiv_cayley z hz,
      norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow]
    have hpos : ‖z + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hzI)
    field_simp [hpos]
    ring
  have hz_uhp : ∀ n : ℕ, Complex.I / ((n : ℂ) + 1) ∈ upperHalfPlaneSet := fun n ↦ by
    change 0 < (Complex.I / ((n : ℂ) + 1)).im
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have heq_z : (Complex.I / ((n : ℂ) + 1)) =
        ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast,
        one_div, div_eq_mul_inv, mul_comm]
      simp
    rw [heq_z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero]
    exact one_div_pos.mpr hpos
  have hlim : Filter.Tendsto (fun n : ℕ ↦ domainRenormalizedEnergy cayleyToBall
      (Function.update ![Complex.I, 1 + Complex.I] 0 (Complex.I / ((n : ℂ) + 1))) ![1, 1])
      atTop Filter.atTop := by
    refine tendsto_domainRenormalizedEnergy_boundary_of_bdd_deriv upperHalfPlaneSet_props.1
      upperHalfPlaneSet_props.2.2 hφ_diff hψ_diff hψ_bij hφ_maps hinv1
      (by norm_num) (fun k hk ↦ ?_) (fun k l hkl hk hl ↦ ?_) hz_uhp ?_ ⟨2, ?_⟩
    · fin_cases k
      · exact absurd rfl hk
      · change 0 < (1 + Complex.I : ℂ).im; simp
    · fin_cases k
      · exact absurd rfl hk
      · fin_cases l
        · exact absurd rfl hl
        · exact absurd rfl hkl
    · have h0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have hhi : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 hhi
        (fun n ↦ Metric.infDist_nonneg) (fun n ↦ ?_)
      have h0_compl : (0 : ℂ) ∈ upperHalfPlaneSetᶜ := by simp [upperHalfPlaneSet]
      calc Metric.infDist (Complex.I / ((n : ℂ) + 1)) upperHalfPlaneSetᶜ
          ≤ dist (Complex.I / ((n : ℂ) + 1)) 0 := Metric.infDist_le_dist_of_mem h0_compl
        _ = 1 / ((n : ℝ) + 1) := by
          rw [dist_zero_right, norm_div, Complex.norm_I]
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg hpos.le]
    · filter_upwards with n
      rw [hderiv_cayley _ (hz_uhp n), norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one, norm_pow]
      have him_pos : (0 : ℝ) < (Complex.I / ((n : ℂ) + 1)).im := hz_uhp n
      have him_ge : 1 ≤ (Complex.I / ((n : ℂ) + 1) + Complex.I).im := by
        rw [Complex.add_im, Complex.I_im]; linarith
      have hnorm_ge : 1 ≤ ‖Complex.I / ((n : ℂ) + 1) + Complex.I‖ :=
        him_ge.trans (Complex.im_le_norm _)
      have hsq_ge : 1 ≤ ‖Complex.I / ((n : ℂ) + 1) + Complex.I‖ ^ 2 := by nlinarith
      exact div_le_self (by norm_num) hsq_ge
  exact ⟨hφ_diff, hψ_diff, hφ_bij, hψ_bij, hcr, hlim⟩

end Papers.arxiv_2010_16381

end
