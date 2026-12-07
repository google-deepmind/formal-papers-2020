/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Green.HarmonicIdentities
public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import Papers.arxiv_2010_16381.HarmonicConjugate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous

/-!
# Neumann Cross-Field Potentials on General C² Jordan Domains

This module generalizes the scalar Neumann problem (Eq. (19), Section 4.3) of
`arXiv:2010.16381` from the unit disk (`Papers/arxiv_2010_16381/HarmonicConjugate.lean`) to
arbitrary `T`-periodic `C²` regular simple closed Jordan curves `γ`:

- `Papers.arxiv_2010_16381.jordanNeumannPotential`: decomposition
  `H(z) = R(z) + ∑ j, (k j / 4) * log ‖z - p j‖` with regular harmonic part `R` near
  `filledHull Γ` and interior singularities `p j ∈ filledHull Γ \ Γ`.
- `Papers.arxiv_2010_16381.harmonicOnNhd_jordanNeumannPotential`,
  `Papers.arxiv_2010_16381.harmonicAt_jordanNeumannPotential_sub_log`,
  `Papers.arxiv_2010_16381.exists_local_phase_of_jordanNeumannPotential`: harmonicity off the
  poles, exact logarithmic pole weights, and local harmonic conjugate `∇H = ∇^T θ`.
- `Papers.arxiv_2010_16381.integral_normalDerivFlux_jordanNeumannPotential`,
  `Papers.arxiv_2010_16381.sum_weights_eq_four_of_neumann_eq_curvature`: boundary flux formula
  `∫₀ᵀ ∂_n H = (π / 2) * jordanSign γ 0 T * ∑ j, k j` and forced Poincaré–Hopf weight sum
  `∑ j, k j = 4` whenever `∂_n H = κ` along `γ`.
- `Papers.arxiv_2010_16381.diskNeumannPotential_jordan_witness`,
  `Papers.arxiv_2010_16381.ellipseCurve_neumann_flux_witness`: unconditional pointwise unit-disk
  compatibility witness and non-circular 2-by-1 ellipse flux witness.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open TauCeti
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2010_16381

/-! ### Part 1: Neumann potential and flux compatibility on general `C²` Jordan domains -/

/-- The scalar Neumann potential `H(z) = R(z) + ∑ j, (k j / 4) * log ‖z - p j‖` on a general
planar domain, decomposing `H` into a regular harmonic part `R` near `Ω̄` and exact logarithmic
singularities of weights `k j / 4` at interior points `p j ∈ Ω`. -/
def jordanNeumannPotential (R : ℂ → ℝ) {N : ℕ} (p : Fin N → ℂ) (k : Fin N → ℝ)
    (z : ℂ) : ℝ :=
  R z + ∑ j : Fin N, (k j / 4) * Real.log ‖z - p j‖

/-- Definitional unfolding of `jordanNeumannPotential`. -/
theorem jordanNeumannPotential_def (R : ℂ → ℝ) {N : ℕ} (p : Fin N → ℂ) (k : Fin N → ℝ) :
    jordanNeumannPotential R p k =
      fun z ↦ R z + ∑ j : Fin N, (k j / 4) * Real.log ‖z - p j‖ := by
  rfl

/-- Evaluation of `jordanNeumannPotential` at `z`. -/
@[simp, grind =]
theorem jordanNeumannPotential_apply (R : ℂ → ℝ) {N : ℕ} (p : Fin N → ℂ) (k : Fin N → ℝ)
    (z : ℂ) :
    jordanNeumannPotential R p k z = R z + ∑ j : Fin N, (k j / 4) * Real.log ‖z - p j‖ := by
  rfl

private lemma harmonicAt_finset_sum' {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, InnerProductSpace.HarmonicAt (f i) z) :
    InnerProductSpace.HarmonicAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hsum : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w; rw [Finset.sum_insert has]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma harmonicAt_jordanNeumann_log {w z : ℂ} (hz : z ≠ w) :
    InnerProductSpace.HarmonicAt (fun y ↦ Real.log ‖y - w‖) z :=
  (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hz)

/-- Away from the poles `Set.range p`, `jordanNeumannPotential R p k` is harmonic on
`U \ Set.range p` whenever `R` is harmonic on `U`. -/
theorem harmonicOnNhd_jordanNeumannPotential {R : ℂ → ℝ} {N : ℕ} {p : Fin N → ℂ}
    {k : Fin N → ℝ} {U : Set ℂ} (hR : InnerProductSpace.HarmonicOnNhd R U) :
    InnerProductSpace.HarmonicOnNhd (jordanNeumannPotential R p k) (U \ Set.range p) := by
  intro z hz
  have h1 : InnerProductSpace.HarmonicAt R z := hR z hz.1
  have h2 : InnerProductSpace.HarmonicAt
      (fun w ↦ ∑ j : Fin N, (k j / 4) * Real.log ‖w - p j‖) z := by
    refine harmonicAt_finset_sum' fun j _ ↦ ?_
    have hne : z ≠ p j := fun h ↦ hz.2 ⟨j, h.symm⟩
    exact (harmonicAt_jordanNeumann_log hne).const_smul (c := k j / 4)
  exact h1.add h2

/-- Subtracting `(k i / 4) * Real.log ‖z - p i‖` removes the singularity at `p i`, leaving a
function harmonic at `p i` whenever `p` is injective and `R` is harmonic on an open set
containing `p i`. -/
theorem harmonicAt_jordanNeumannPotential_sub_log {R : ℂ → ℝ} {N : ℕ} {p : Fin N → ℂ}
    {k : Fin N → ℝ} {U : Set ℂ} (hp_inj : Function.Injective p)
    (hR : InnerProductSpace.HarmonicOnNhd R U) (i : Fin N) (hi : p i ∈ U) :
    InnerProductSpace.HarmonicAt
      (fun z ↦ jordanNeumannPotential R p k z - (k i / 4) * Real.log ‖z - p i‖) (p i) := by
  have heq : (fun z ↦ jordanNeumannPotential R p k z - (k i / 4) * Real.log ‖z - p i‖) =
      fun z ↦ R z + ∑ j ∈ Finset.univ.erase i, (k j / 4) * Real.log ‖z - p j‖ := by
    ext z
    simp only [jordanNeumannPotential_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (k j / 4) * Real.log ‖z - p j‖)
      (Finset.mem_univ i)]
    ring
  rw [heq]
  refine (hR (p i) hi).add (harmonicAt_finset_sum' fun j hj ↦ ?_)
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  exact (harmonicAt_jordanNeumann_log fun h ↦ hji (hp_inj h).symm).const_smul (c := k j / 4)

private lemma contDiff_one_ac' {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContDiff ℝ 1 γ) :
    AbsolutelyContinuousOnInterval γ a b := by
  have hd_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hd_cont.continuousOn
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K γ (uIcc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ hγ.differentiable one_ne_zero x)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC x hx).trans (le_max_left _ _))
      (convex_uIcc a b)
  exact hlip.absolutelyContinuousOnInterval

private lemma normalDerivFlux_log_norm_sub_eq {w : ℂ} {γ : ℝ → ℂ} {t : ℝ} (ht : γ t ≠ w) :
    PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - w‖) γ t =
      (-2 * Real.pi) *
        PaperLib.Green.normalDerivFlux 1 (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t := by
  have hG : DifferentiableAt ℝ (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) (γ t) :=
    (TauCeti.harmonicAt_planarNewtonianKernel_sub ht).1.differentiableAt (by norm_num)
  have heq : (fun z ↦ Real.log ‖z - w‖) =
      fun z ↦ (-2 * Real.pi) * TauCeti.planarNewtonianKernel (z - w) := by
    ext z
    rw [TauCeti.planarNewtonianKernel_def]
    field_simp [Real.pi_ne_zero]
  rw [heq, PaperLib.Green.normalDerivFlux_apply, PaperLib.Green.normalDerivFlux_apply,
    Pi.one_apply, one_mul, one_mul, PaperLib.Green.planarGrad_const_mul (-2 * Real.pi) hG,
    real_inner_smul_left]

private lemma normalDerivFlux_const_mul_right {c : ℝ} {u : ℂ → ℝ} {γ : ℝ → ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u (γ t)) :
    PaperLib.Green.normalDerivFlux 1 (fun z ↦ c * u z) γ t =
      c * PaperLib.Green.normalDerivFlux 1 u γ t := by
  rw [PaperLib.Green.normalDerivFlux_apply, PaperLib.Green.normalDerivFlux_apply,
    Pi.one_apply, one_mul, one_mul, PaperLib.Green.planarGrad_const_mul c hu, real_inner_smul_left]

private lemma normalDerivFlux_add_right {u v : ℂ → ℝ} {γ : ℝ → ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u (γ t)) (hv : DifferentiableAt ℝ v (γ t)) :
    PaperLib.Green.normalDerivFlux 1 (fun z ↦ u z + v z) γ t =
      PaperLib.Green.normalDerivFlux 1 u γ t + PaperLib.Green.normalDerivFlux 1 v γ t := by
  rw [PaperLib.Green.normalDerivFlux_apply, PaperLib.Green.normalDerivFlux_apply,
    PaperLib.Green.normalDerivFlux_apply, Pi.one_apply, one_mul, one_mul, one_mul,
    show (fun z ↦ u z + v z) = u + v from rfl, PaperLib.Green.planarGrad_add hu hv, inner_add_left]

private lemma normalDerivFlux_sum_right {N : ℕ} {f : Fin N → ℂ → ℝ} {γ : ℝ → ℂ} {t : ℝ}
    (hf : ∀ j : Fin N, DifferentiableAt ℝ (f j) (γ t)) :
    PaperLib.Green.normalDerivFlux 1 (fun z ↦ ∑ j : Fin N, f j z) γ t =
      ∑ j : Fin N, PaperLib.Green.normalDerivFlux 1 (f j) γ t := by
  classical
  induction N with
  | zero => simp [PaperLib.Green.normalDerivFlux_apply]
  | succ N ih =>
    have hsplit : (fun z ↦ ∑ j : Fin (N + 1), f j z) =
        fun z ↦ (∑ j : Fin N, f j.castSucc z) + f (Fin.last N) z := by
      ext z; rw [Fin.sum_univ_castSucc]
    rw [hsplit, normalDerivFlux_add_right
      (DifferentiableAt.fun_sum fun j _ ↦ hf j.castSucc) (hf (Fin.last N)),
      ih fun j ↦ hf j.castSucc, Fin.sum_univ_castSucc]

private lemma intervalIntegrable_normalDerivFlux_of_harmonicOn {u : ℂ → ℝ} {U : Set ℂ}
    {γ : ℝ → ℂ} {a b : ℝ} (hU : IsOpen U) (hu : InnerProductSpace.HarmonicOnNhd u U)
    (hγ : ContDiff ℝ 2 γ) (htrace : γ '' uIcc a b ⊆ U) :
    IntervalIntegrable (PaperLib.Green.normalDerivFlux 1 u γ) volume a b := by
  have hu2 : ContDiffOn ℝ 2 u U :=
    (PaperLib.IsOpen.harmonicOnNhd_iff_contDiffOn_laplacian_eq_zero hU).1 hu |>.1
  have hg_cont : ContinuousOn (PaperLib.Green.planarGrad u) U :=
    PaperLib.ContDiffOn.continuousOn_planarGrad hU (hu2.of_le (by norm_num))
  have hγ_cont : Continuous γ := hγ.continuous
  have hd_cont : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  have hcomp : ContinuousOn (fun t ↦ PaperLib.Green.planarGrad u (γ t)) (uIcc a b) :=
    hg_cont.comp hγ_cont.continuousOn fun t ht ↦ htrace ⟨t, ht, rfl⟩
  have hflux_eq : PaperLib.Green.normalDerivFlux 1 u γ =
      fun t ↦ ⟪PaperLib.Green.planarGrad u (γ t), -Complex.I * deriv γ t⟫_ℝ := by
    ext t; simp [PaperLib.Green.normalDerivFlux_apply]
  rw [hflux_eq]
  exact (hcomp.inner (continuous_const.mul hd_cont).continuousOn).intervalIntegrable

/-- **Logarithmic single-pole normal flux across a `C²` Jordan curve:** if `γ` is a `T`-periodic
(`0 < T`) `C²` simple closed curve and `w` lies strictly inside `filledHull (γ '' uIcc 0 T)`, then
the outward normal flux integral of `log ‖z - w‖` along `γ` equals `2π * jordanSign γ 0 T`. -/
theorem integral_normalDerivFlux_log_norm_sub_jordan {γ : ℝ → ℂ} {T : ℝ} {w : ℂ}
    (hT : 0 < T) (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hinj : InjOn γ (Ico 0 T))
    (hw : w ∈ filledHull (γ '' uIcc 0 T) \ (γ '' uIcc 0 T)) :
    IntervalIntegrable (PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - w‖) γ) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - w‖) γ t) =
        2 * Real.pi * (TauCeti.Contour.jordanSign γ 0 T : ℝ) := by
  have hU : IsOpen ({w}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hu_harm : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) ({w}ᶜ) :=
    fun z hz ↦ TauCeti.harmonicAt_planarNewtonianKernel_sub hz
  have htrace : γ '' uIcc 0 T ⊆ ({w}ᶜ : Set ℂ) := by
    rintro z ⟨t, ht, rfl⟩ hzw
    exact hw.2 (hzw ▸ ⟨t, ht, rfl⟩)
  have hIntG : IntervalIntegrable
      (PaperLib.Green.normalDerivFlux 1 (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ)
      volume 0 T :=
    intervalIntegrable_normalDerivFlux_of_harmonicOn hU hu_harm hγ htrace
  have hEq : Set.EqOn
      (PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - w‖) γ)
      (fun t ↦ (-2 * Real.pi) *
        PaperLib.Green.normalDerivFlux 1 (fun z ↦ TauCeti.planarNewtonianKernel (z - w)) γ t)
      (uIcc 0 T) := fun t ht ↦ by
    have hne : γ t ≠ w := fun h ↦ hw.2 (h ▸ ⟨t, ht, rfl⟩)
    exact normalDerivFlux_log_norm_sub_eq hne
  have hIntLog : IntervalIntegrable
      (PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - w‖) γ) volume 0 T :=
    (hIntG.const_mul (-2 * Real.pi)).congr (hEq.symm.mono uIoc_subset_uIcc)
  refine ⟨hIntLog, ?_⟩
  have hγ_pc1 : IsPiecewiseC1On γ 0 T :=
    IsPiecewiseC1On.of_contDiffOn (hγ.contDiffOn.of_le (by norm_num))
  have hclosed : γ 0 = γ T := by simpa using (hper 0).symm
  let γC : TauCeti.Contour.PiecewiseC1ClosedCurve :=
    TauCeti.Contour.PiecewiseC1ClosedCurve.of γ hγ_pc1 hclosed
  let sgn : ℤ := TauCeti.Contour.jordanSign γ 0 T
  let cW := PaperLib.Green.circlePiecewiseC1 w 1 zero_lt_one
  let C : TauCeti.Contour.Cycle :=
    FreeAbelianGroup.of γC - sgn • FreeAbelianGroup.of cW
  have hC_in : C.IsIn ({w}ᶜ : Set ℂ) := by
    rw [TauCeti.Contour.Cycle.isIn_iff]
    dsimp only [C]
    rw [sub_eq_add_neg]
    refine (TauCeti.Contour.Cycle.trace_add_subset _ _).trans ?_
    rw [TauCeti.Contour.Cycle.trace_neg]
    rintro z (hz | hz)
    · rw [TauCeti.Contour.Cycle.trace_of] at hz
      rcases hz with ⟨t, ht, rfl⟩
      dsimp only [γC] at ht ⊢
      have ha := TauCeti.Contour.PiecewiseC1ClosedCurve.of_a γ hγ_pc1 hclosed
      have hb := TauCeti.Contour.PiecewiseC1ClosedCurve.of_b γ hγ_pc1 hclosed
      rw [ha, hb] at ht
      rw [TauCeti.Contour.PiecewiseC1ClosedCurve.of_apply γ hγ_pc1 hclosed ht]
      exact htrace ⟨t, ht, rfl⟩
    · have hne0 : sgn ≠ 0 :=
        (contDiff_one_ac' (hγ.of_le (by norm_num))).jordanSign_ne_zero hT hclosed hinj
      rw [TauCeti.Contour.Cycle.trace_zsmul _ hne0, TauCeti.Contour.Cycle.trace_of] at hz
      rcases hz with ⟨t, ht, rfl⟩
      dsimp only [cW] at ht ⊢
      rw [PaperLib.Green.circlePiecewiseC1_a, PaperLib.Green.circlePiecewiseC1_b] at ht
      rw [PaperLib.Green.circlePiecewiseC1_apply zero_lt_one ht]
      intro hmem
      have hd : dist (circleMap w 1 t) w = 1 := by
        simp [circleMap, Complex.norm_exp_ofReal_mul_I]
      rw [hmem, dist_self] at hd
      norm_num at hd
  have hC_null : C.IsNullHomologous ({w}ᶜ : Set ℂ) := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro z hz
    have hzw : z = w := by simpa using hz
    subst hzw
    rw [map_sub, map_zsmul, TauCeti.Contour.Cycle.windingNumber_of,
      TauCeti.Contour.Cycle.windingNumber_of]
    have hwγ : TauCeti.Contour.windingNumber (γC : ℝ → ℂ) γC.a γC.b z = (sgn : ℂ) := by
      have ha : γC.a = 0 := TauCeti.Contour.PiecewiseC1ClosedCurve.of_a γ hγ_pc1 hclosed
      have hb : γC.b = T := TauCeti.Contour.PiecewiseC1ClosedCurve.of_b γ hγ_pc1 hclosed
      have hcongr : TauCeti.Contour.windingNumber (γC : ℝ → ℂ) γC.a γC.b z =
          TauCeti.Contour.windingNumber γ 0 T z := by
        conv_rhs => rw [← ha, ← hb]
        refine TauCeti.Contour.windingNumber_congr_curve fun t ht ↦ ?_
        rw [ha, hb] at ht
        exact TauCeti.Contour.PiecewiseC1ClosedCurve.of_apply γ hγ_pc1 hclosed
          (uIoo_subset_uIcc_self ht)
      rw [hcongr]
      exact (contDiff_one_ac' (hγ.of_le (by norm_num)))
        |>.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hT hclosed hinj hw
    have hwc : TauCeti.Contour.windingNumber (cW : ℝ → ℂ) cW.a cW.b z = 1 := by
      have hca : cW.a = 0 := PaperLib.Green.circlePiecewiseC1_a z 1 zero_lt_one
      have hcb : cW.b = 2 * Real.pi := PaperLib.Green.circlePiecewiseC1_b z 1 zero_lt_one
      have hcongr : TauCeti.Contour.windingNumber (cW : ℝ → ℂ) cW.a cW.b z =
          TauCeti.Contour.windingNumber (circleMap z 1) 0 (2 * Real.pi) z := by
        conv_rhs => rw [← hca, ← hcb]
        refine TauCeti.Contour.windingNumber_congr_curve fun t ht ↦ ?_
        rw [hca, hcb] at ht
        exact PaperLib.Green.circlePiecewiseC1_apply zero_lt_one (uIoo_subset_uIcc_self ht)
      rw [hcongr]
      exact TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (by simp)
    rw [hwγ, hwc, zsmul_eq_mul, mul_one, sub_self]
  have hzero := (PaperLib.Contour.Cycle.integral_normalDerivFlux_eq_zero_of_harmonicOn
    C hU hC_in hu_harm hC_null).2
  let Gw : ℂ → ℝ := fun z ↦ TauCeti.planarNewtonianKernel (z - w)
  let L : TauCeti.Contour.Cycle →+ ℝ :=
    FreeAbelianGroup.lift fun η : TauCeti.Contour.PiecewiseC1ClosedCurve ↦
      ∫ t in η.a..η.b, PaperLib.Green.normalDerivFlux 1 Gw η t
  have hLC0 : L C = 0 := by
    have hsum : L C = ∑ η ∈ FreeAbelianGroup.support C, (FreeAbelianGroup.coeff η C : ℝ) *
        ∫ t in η.a..η.b, PaperLib.Green.normalDerivFlux 1 Gw η t := by
      conv_lhs => rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of C]
      simp only [map_sum, map_zsmul, L, FreeAbelianGroup.lift_apply_of, zsmul_eq_mul]
    rw [hsum]
    exact hzero
  have hLγ : L (FreeAbelianGroup.of γC) =
      ∫ t in (0 : ℝ)..T, PaperLib.Green.normalDerivFlux 1 Gw γ t := by
    have ha : γC.a = 0 := TauCeti.Contour.PiecewiseC1ClosedCurve.of_a γ hγ_pc1 hclosed
    have hb : γC.b = T := TauCeti.Contour.PiecewiseC1ClosedCurve.of_b γ hγ_pc1 hclosed
    dsimp only [L]
    rw [FreeAbelianGroup.lift_apply_of]
    conv_rhs => rw [← ha, ← hb]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [ha, hb] at ht
    have heq : EqOn (γC : ℝ → ℂ) γ (uIoo 0 T) := fun s hs ↦
      TauCeti.Contour.PiecewiseC1ClosedCurve.of_apply γ hγ_pc1 hclosed (uIoo_subset_uIcc_self hs)
    have hval : (γC : ℝ → ℂ) t = γ t := heq ht
    have hder : deriv (γC : ℝ → ℂ) t = deriv γ t := heq.deriv isOpen_Ioo ht
    simp only [PaperLib.Green.normalDerivFlux_apply, Pi.one_apply, hval, hder]
  have hLc : L (FreeAbelianGroup.of cW) = -1 := by
    simp only [L, FreeAbelianGroup.lift_apply_of, cW, PaperLib.Green.circlePiecewiseC1_a,
      PaperLib.Green.circlePiecewiseC1_b]
    have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 Gw cW t =
        ∫ t in (0 : ℝ)..(2 * Real.pi), PaperLib.Green.normalDerivFlux 1 Gw (circleMap w 1) t := by
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      have heq : EqOn (cW : ℝ → ℂ) (circleMap w 1) (uIoo 0 (2 * Real.pi)) := fun s hs ↦
        PaperLib.Green.circlePiecewiseC1_apply zero_lt_one (uIoo_subset_uIcc_self hs)
      have hval : (cW : ℝ → ℂ) t = circleMap w 1 t := heq ht
      have hder : deriv (cW : ℝ → ℂ) t = deriv (circleMap w 1) t := heq.deriv isOpen_Ioo ht
      simp only [PaperLib.Green.normalDerivFlux_apply, Pi.one_apply, hval, hder]
    rw [hcongr]
    exact (PaperLib.Green.integral_normalDerivFlux_planarNewtonianKernel_circleMap w zero_lt_one).1
  have hfluxG : ∫ t in (0 : ℝ)..T, PaperLib.Green.normalDerivFlux 1 Gw γ t = -(sgn : ℝ) := by
    have hsub : L C = L (FreeAbelianGroup.of γC) -
        (sgn : ℝ) * L (FreeAbelianGroup.of cW) := by
      dsimp only [C]
      rw [map_sub, map_zsmul, zsmul_eq_mul]
    rw [hLC0, hLγ, hLc] at hsub
    linarith
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const_mul, hfluxG]
  ring

private lemma intervalIntegral_fin_sum {N : ℕ} {f : Fin N → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ j : Fin N, IntervalIntegrable (f j) volume a b) :
    (∫ t in a..b, ∑ j : Fin N, f j t) = ∑ j : Fin N, ∫ t in a..b, f j t := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : (fun t ↦ ∑ j : Fin (N + 1), f j t) =
        fun t ↦ (∑ j : Fin N, f j.castSucc t) + f (Fin.last N) t := by
      ext t; rw [Fin.sum_univ_castSucc]
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ j : Fin N, f j.castSucc t) volume a b := by
      rw [show (fun t ↦ ∑ j : Fin N, f j.castSucc t) = ∑ j : Fin N, f j.castSucc from
        by ext t; simp]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hf j.castSucc
    rw [hsplit, intervalIntegral.integral_add hsum_int (hf (Fin.last N)),
      ih fun j ↦ hf j.castSucc, Fin.sum_univ_castSucc]

/-- **Exact boundary flux of `jordanNeumannPotential` on a `C²` Jordan domain:** if `R` is
harmonic on an open neighborhood `U` of `filledHull (γ '' uIcc 0 T)` and all singularities `p j`
lie strictly inside `filledHull (γ '' uIcc 0 T) \ (γ '' uIcc 0 T)`, then
`∫₀ᵀ ∂_n H = (π / 2) * jordanSign γ 0 T * ∑ j, k j`. -/
theorem integral_normalDerivFlux_jordanNeumannPotential {R : ℂ → ℝ} {N : ℕ} {p : Fin N → ℂ}
    {k : Fin N → ℝ} {U : Set ℂ} {γ : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hinj : InjOn γ (Ico 0 T)) (hU : IsOpen U) (hU_sub : filledHull (γ '' uIcc 0 T) ⊆ U)
    (hR : InnerProductSpace.HarmonicOnNhd R U)
    (hp : ∀ j : Fin N, p j ∈ filledHull (γ '' uIcc 0 T) \ (γ '' uIcc 0 T)) :
    (∫ t in (0 : ℝ)..T, PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential R p k) γ t) =
      (Real.pi / 2) * (TauCeti.Contour.jordanSign γ 0 T : ℝ) * ∑ j : Fin N, k j := by
  have hac : AbsolutelyContinuousOnInterval γ 0 T := contDiff_one_ac' (hγ.of_le (by norm_num))
  have hclosed : γ 0 = γ T := by simpa using (hper 0).symm
  have htrace : γ '' uIcc 0 T ⊆ U := fun z hz ↦ hU_sub (TauCeti.subset_filledHull hz)
  have hindexR : ∀ z ∉ U, TauCeti.Contour.windingNumber γ 0 T z = 0 := fun z hz ↦
    hac.windingNumber_eq_zero_of_notMem_filledHull hclosed fun hm ↦ hz (hU_sub hm)
  have hfluxR :=
    (PaperLib.Green.integral_normalDerivFlux_eq_zero_of_harmonicOn
      hac hclosed hU htrace hR hindexR).2
  have hflux_log : ∀ j : Fin N,
      IntervalIntegrable (PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - p j‖) γ)
        volume 0 T ∧
      (∫ t in (0 : ℝ)..T,
        PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - p j‖) γ t) =
        2 * Real.pi * (TauCeti.Contour.jordanSign γ 0 T : ℝ) := fun j ↦
    integral_normalDerivFlux_log_norm_sub_jordan hT hγ hper hinj (hp j)
  have hEq : Set.EqOn
      (PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential R p k) γ)
      (fun t ↦ PaperLib.Green.normalDerivFlux 1 R γ t +
        ∑ j : Fin N, (k j / 4) *
          PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - p j‖) γ t)
      (uIcc 0 T) := fun t ht ↦ by
    have hRdiff : DifferentiableAt ℝ R (γ t) :=
      (hR (γ t) (htrace ⟨t, ht, rfl⟩)).1.differentiableAt (by norm_num)
    have hLdiff : ∀ j : Fin N, DifferentiableAt ℝ (fun z ↦ Real.log ‖z - p j‖) (γ t) :=
      fun j ↦ (harmonicAt_jordanNeumann_log fun h ↦
        (hp j).2 (by rw [← h]; exact ⟨t, ht, rfl⟩)).1.differentiableAt (by norm_num)
    have hSdiff : DifferentiableAt ℝ
        (fun z ↦ ∑ j : Fin N, (k j / 4) * Real.log ‖z - p j‖) (γ t) :=
      DifferentiableAt.fun_sum fun j _ ↦ (hLdiff j).const_mul (k j / 4)
    rw [jordanNeumannPotential_def, normalDerivFlux_add_right hRdiff hSdiff,
      normalDerivFlux_sum_right fun j ↦ (hLdiff j).const_mul (k j / 4)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ normalDerivFlux_const_mul_right (hLdiff j)
  have hIntR : IntervalIntegrable (PaperLib.Green.normalDerivFlux 1 R γ) volume 0 T :=
    intervalIntegrable_normalDerivFlux_of_harmonicOn hU hR hγ htrace
  have hIntSum : IntervalIntegrable
      (fun t ↦ ∑ j : Fin N, (k j / 4) *
        PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - p j‖) γ t)
      volume 0 T := by
    rw [show (fun t ↦ ∑ j : Fin N, (k j / 4) *
        PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - p j‖) γ t) =
        ∑ j : Fin N, (fun t ↦ (k j / 4) *
          PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - p j‖) γ t) from
      by ext t; simp]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hflux_log j).1.const_mul (k j / 4)
  rw [intervalIntegral.integral_congr hEq,
    intervalIntegral.integral_add hIntR hIntSum, hfluxR, zero_add,
    intervalIntegral_fin_sum fun j ↦ (hflux_log j).1.const_mul (k j / 4)]
  calc ∑ j : Fin N, ∫ t in (0 : ℝ)..T,
          (k j / 4) * PaperLib.Green.normalDerivFlux 1 (fun z ↦ Real.log ‖z - p j‖) γ t
      = ∑ j : Fin N, (k j / 4) *
          (2 * Real.pi * (TauCeti.Contour.jordanSign γ 0 T : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, (hflux_log j).2]
    _ = (Real.pi / 2) *
          (TauCeti.Contour.jordanSign γ 0 T : ℝ) * ∑ j : Fin N, k j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- **General `C²` Jordan compatibility theorem for Eq. (19) (Section 4.3):**
for any `T`-periodic (`0 < T`) `C²` regular simple closed curve `γ`, if
`jordanNeumannPotential R p k` with `R` harmonic near `filledHull (γ '' uIcc 0 T)` and interior
Neumann–curvature boundary condition `∂_n H = κ` along `γ`
(`PaperLib.Green.normalDerivFlux 1 H γ t = TauCeti.angleDeriv (deriv γ) t`), then necessarily
`∑ j, k j = 4`. -/
theorem sum_weights_eq_four_of_neumann_eq_curvature {R : ℂ → ℝ} {N : ℕ} {p : Fin N → ℂ}
    {k : Fin N → ℝ} {U : Set ℂ} {γ : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hreg : ∀ t, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 T))
    (hU : IsOpen U) (hU_sub : filledHull (γ '' uIcc 0 T) ⊆ U)
    (hR : InnerProductSpace.HarmonicOnNhd R U)
    (hp : ∀ j : Fin N, p j ∈ filledHull (γ '' uIcc 0 T) \ (γ '' uIcc 0 T))
    (hneumann : ∀ t ∈ Icc 0 T,
      PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential R p k) γ t =
        TauCeti.angleDeriv (deriv γ) t) :
    ∑ j : Fin N, k j = 4 := by
  have hac : AbsolutelyContinuousOnInterval γ 0 T := contDiff_one_ac' (hγ.of_le (by norm_num))
  have hclosed : γ 0 = γ T := by simpa using (hper 0).symm
  have hsgn_ne : (TauCeti.Contour.jordanSign γ 0 T : ℝ) ≠ 0 := by
    exact_mod_cast hac.jordanSign_ne_zero hT hclosed hinj
  have hflux :=
    integral_normalDerivFlux_jordanNeumannPotential (k := k) hT hγ hper hinj hU hU_sub hR hp
  have hturn : (∫ t in (0 : ℝ)..T,
      PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential R p k) γ t) =
      2 * Real.pi * (TauCeti.Contour.jordanSign γ 0 T : ℝ) := by
    have heq : EqOn (PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential R p k) γ)
        (TauCeti.angleDeriv (deriv γ)) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; exact hneumann
    rw [intervalIntegral.integral_congr heq, ← TauCeti.turningIntegral_def]
    exact TauCeti.turningIntegral_eq_two_pi_mul_jordanSign hT hγ hper hreg hinj
  have heq : (Real.pi / 2) * (TauCeti.Contour.jordanSign γ 0 T : ℝ) * ∑ j : Fin N, k j =
      2 * Real.pi * (TauCeti.Contour.jordanSign γ 0 T : ℝ) := hflux.symm.trans hturn
  have hne : Real.pi * (TauCeti.Contour.jordanSign γ 0 T : ℝ) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero hsgn_ne
  have heq' : (Real.pi * (TauCeti.Contour.jordanSign γ 0 T : ℝ)) * ∑ j : Fin N, k j =
      (Real.pi * (TauCeti.Contour.jordanSign γ 0 T : ℝ)) * 4 := by
    linarith
  exact mul_left_cancel₀ hne heq'

/-- Local existence of the harmonic conjugate phase `θ` satisfying `∇H = ∇^T θ` on any open ball
contained in the punctured domain `U \ Set.range p`. -/
theorem exists_local_phase_of_jordanNeumannPotential {R : ℂ → ℝ} {N : ℕ} {p : Fin N → ℂ}
    {k : Fin N → ℝ} {U : Set ℂ} {z₀ : ℂ} {r : ℝ}
    (hR : InnerProductSpace.HarmonicOnNhd R U)
    (hball : Metric.ball z₀ r ⊆ U \ Set.range p) :
    ∃ θ : ℂ → ℝ,
      AnalyticOnNhd ℂ
        (fun z ↦ (jordanNeumannPotential R p k z : ℂ) + Complex.I * (θ z : ℂ))
        (Metric.ball z₀ r) ∧
      InnerProductSpace.HarmonicOnNhd θ (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r,
        planarGrad (jordanNeumannPotential R p k) z = rotGrad θ z :=
  exists_harmonicConjugate_on_ball ((harmonicOnNhd_jordanNeumannPotential hR).mono hball)

/-! ### Part 2: Pointwise unit-disk compatibility bridge and non-circular ellipse witness -/

private lemma fourSymmetricVortices_half_norm (j : Fin 4) :
    ‖fourSymmetricVortices (1 / 2) j‖ = 1 / 2 := by
  fin_cases j <;> simp [fourSymmetricVortices_apply, Complex.norm_I]

/-- Pointwise bridge on the unit circle `circleMap 0 1`: the disk Neumann potential
`diskNeumannPotential (fourSymmetricVortices (1/2)) (fun _ ↦ 1)` is a `jordanNeumannPotential`
whose normal flux along `circleMap 0 1` equals `TauCeti.angleDeriv (deriv (circleMap 0 1)) = 1`
at every point, instantiating `sum_weights_eq_four_of_neumann_eq_curvature` unconditionally. -/
theorem diskNeumannPotential_jordan_witness :
    let R : ℂ → ℝ := fun z ↦
      ∑ j : Fin 4, (1 / 4 : ℝ) * Real.log ‖1 - conj (fourSymmetricVortices (1 / 2) j) * z‖
    let p := fourSymmetricVortices (1 / 2)
    let k : Fin 4 → ℝ := fun _ ↦ 1
    let γ := circleMap (0 : ℂ) 1
    InnerProductSpace.HarmonicOnNhd R (Metric.ball (0 : ℂ) (3 / 2)) ∧
      filledHull (γ '' uIcc 0 (2 * Real.pi)) ⊆ Metric.ball (0 : ℂ) (3 / 2) ∧
      (∀ j : Fin 4, p j ∈ filledHull (γ '' uIcc 0 (2 * Real.pi)) \
        (γ '' uIcc 0 (2 * Real.pi))) ∧
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential R p k) γ t =
          TauCeti.angleDeriv (deriv γ) t) ∧
      ∑ j : Fin 4, k j = 4 := by
  intro R p k γ
  have hR_harm : InnerProductSpace.HarmonicOnNhd R (Metric.ball (0 : ℂ) (3 / 2)) := by
    intro z hz
    refine harmonicAt_finset_sum' fun j _ ↦ ?_
    have hpj : ‖p j‖ = 1 / 2 := fourSymmetricVortices_half_norm j
    have hmul : ‖conj (p j) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, hpj]
      rw [mem_ball_zero_iff] at hz
      linarith
    have hne : 1 - conj (p j) * z ≠ 0 := fun h ↦ by
      have h1 : ‖conj (p j) * z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
      linarith
    have hana : AnalyticAt ℂ (fun w ↦ 1 - conj (p j) * w) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact (hana.harmonicAt_log_norm hne).const_smul (c := (1 / 4 : ℝ))
  have him : γ '' uIcc 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) 1 := by
    simpa [γ] using Complex.image_circleMap_uIcc (0 : ℂ) 1
  have hfh : filledHull (γ '' uIcc 0 (2 * Real.pi)) = Metric.closedBall (0 : ℂ) 1 := by
    rw [him, TauCeti.filledHull_sphere (0 : ℂ) (by norm_num)]
  have hsub : filledHull (γ '' uIcc 0 (2 * Real.pi)) ⊆ Metric.ball (0 : ℂ) (3 / 2) := by
    rw [hfh]
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    linarith
  have hp_in : ∀ j : Fin 4,
      p j ∈ filledHull (γ '' uIcc 0 (2 * Real.pi)) \ (γ '' uIcc 0 (2 * Real.pi)) := by
    intro j
    rw [hfh, him]
    have hpj : ‖p j‖ = 1 / 2 := fourSymmetricVortices_half_norm j
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hpj]; norm_num
    · rw [mem_sphere_zero_iff_norm, hpj]; norm_num
  have hJ_eq : jordanNeumannPotential R p k = diskNeumannPotential p k := by
    ext z
    simp only [jordanNeumannPotential_apply, diskNeumannPotential_apply, diskNeumannAtom_apply, R,
      k, mul_add, Finset.sum_add_distrib]
    ring
  have hneum : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential R p k) γ t =
        TauCeti.angleDeriv (deriv γ) t := by
    intro t _
    let w : Circle := Circle.exp t
    have hγt : γ t = (w : ℂ) := by
      simp [γ, circleMap, w, Circle.coe_exp]
    have hdγ : deriv γ t = Complex.I * (w : ℂ) := by
      have hd : HasDerivAt γ (γ t * Complex.I) t := by
        simpa [γ] using hasDerivAt_circleMap (0 : ℂ) 1 t
      rw [hd.deriv, hγt, mul_comm]
    have h_angle : TauCeti.angleDeriv (deriv γ) t = 1 := by
      have hd2 : deriv (deriv γ) t = -(w : ℂ) := by
        have hf : deriv γ = fun s : ℝ ↦ Complex.I * circleMap 0 1 s := by
          ext s
          have hd := hasDerivAt_circleMap (0 : ℂ) 1 s
          simp [γ, hd.deriv, mul_comm]
        rw [hf]
        have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * circleMap 0 1 s)
            (Complex.I * (circleMap 0 1 t * Complex.I)) t :=
          (hasDerivAt_circleMap (0 : ℂ) 1 t).const_mul Complex.I
        have hmul : Complex.I * (circleMap 0 1 t * Complex.I) = -(w : ℂ) := by
          calc Complex.I * (circleMap 0 1 t * Complex.I)
              = (Complex.I * Complex.I) * (w : ℂ) := by
                rw [show circleMap 0 1 t = (w : ℂ) from hγt]
                ring
            _ = -(w : ℂ) := by simp
        exact hmul ▸ hd.deriv
      rw [TauCeti.angleDeriv_apply, hdγ, hd2]
      have hw_norm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
      have hw_norm_sq : ‖Complex.I * (w : ℂ)‖ ^ 2 = 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, hw_norm]; norm_num
      rw [hw_norm_sq, div_one]
      have hconj : starRingEnd ℂ (Complex.I * (w : ℂ)) * (-(w : ℂ)) = Complex.I := by
        calc starRingEnd ℂ (Complex.I * (w : ℂ)) * (-(w : ℂ))
            = ((-Complex.I) * starRingEnd ℂ (w : ℂ)) * (-(w : ℂ)) := by
              rw [map_mul, Complex.conj_I]
          _ = Complex.I * (starRingEnd ℂ (w : ℂ) * (w : ℂ)) := by ring
          _ = Complex.I * ((‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.conj_mul']
              push_cast
              ring
          _ = Complex.I := by rw [hw_norm]; norm_num
      rw [hconj, Complex.I_im]
    have h_flux : PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential R p k) γ t = 1 := by
      rw [hJ_eq, PaperLib.Green.normalDerivFlux_eq_mul_fderiv, Pi.one_apply, one_mul, hγt, hdγ]
      have hvec : -Complex.I * (Complex.I * (w : ℂ)) = (w : ℂ) := by
        calc -Complex.I * (Complex.I * (w : ℂ)) = (-Complex.I * Complex.I) * (w : ℂ) := by ring
          _ = (w : ℂ) := by simp
      rw [hvec]
      have hw_norm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
      have hHharm :
          InnerProductSpace.HarmonicAt (diskNeumannPotential p k) ((1 : ℝ) • (w : ℂ)) := by
        rw [one_smul]
        have hdnp : diskNeumannPotential p k =
            fun z ↦ ∑ j : Fin 4, (k j / 4) * diskNeumannAtom (p j) z := by
          ext z; simp [diskNeumannPotential_apply]
        rw [hdnp]
        refine harmonicAt_finset_sum' fun j _ ↦ ?_
        have hpj : ‖p j‖ = 1 / 2 := fourSymmetricVortices_half_norm j
        have hne : (w : ℂ) ≠ p j := fun h ↦
          absurd (congrArg norm h) (by rw [hw_norm, hpj]; norm_num)
        have ha : ‖p j‖ < 1 := by rw [hpj]; norm_num
        have hatom : diskNeumannAtom (p j) =
            (fun z ↦ Real.log ‖z - p j‖) + (fun z ↦ Real.log ‖1 - conj (p j) * z‖) := by
          ext z; simp [diskNeumannAtom_apply]
        rw [hatom]
        exact ((harmonicAt_log_norm_sub hne).add
          (harmonicAt_log_norm_one_sub_conj_mul ha hw_norm.le)).const_smul (c := k j / 4)
      have hHdiff : DifferentiableAt ℝ (diskNeumannPotential p k) ((1 : ℝ) • (w : ℂ)) :=
        hHharm.1.differentiableAt (by norm_num)
      have hline : HasDerivAt (fun r : ℝ ↦ r • (w : ℂ)) (w : ℂ) 1 := by
        simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (w : ℂ)
      have hcomp := hHdiff.hasFDerivAt.comp_hasDerivAt 1 hline
      have hrad := hasDerivAt_diskNeumannPotential_radial
        (p := p) (k := k) (fun j ↦ by rw [fourSymmetricVortices_half_norm j]; norm_num) w
      have heq := hcomp.unique hrad
      rw [one_smul] at heq
      rw [heq]
      norm_num [k]
    rw [h_flux, h_angle]
  exact ⟨hR_harm, hsub, hp_in, hneum, by norm_num [k]⟩

/-- The `2π`-periodic `C²` parametrization `t ↦ 2 * cos t + I * sin t` of a non-circular
2-by-1 ellipse centered at the origin. -/
def ellipseCurve (t : ℝ) : ℂ :=
  2 * (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)

/-- Evaluation of `ellipseCurve`. -/
@[simp, grind =]
theorem ellipseCurve_apply (t : ℝ) :
    ellipseCurve t = 2 * (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
  rfl

/-- `ellipseCurve` is smooth (`ContDiff ℝ 2`) everywhere on `ℝ`. -/
theorem contDiff_ellipseCurve : ContDiff ℝ 2 ellipseCurve := by
  have hre : ContDiff ℝ 2 (fun t : ℝ ↦ (2 : ℂ) * (Real.cos t : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos)
  have him : ContDiff ℝ 2 (fun t : ℝ ↦ Complex.I * (Real.sin t : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin)
  exact hre.add him

/-- `ellipseCurve` is `2π`-periodic. -/
theorem periodic_ellipseCurve : Function.Periodic ellipseCurve (2 * Real.pi) := fun t ↦ by
  simp [ellipseCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Exact derivative of `ellipseCurve`. -/
theorem hasDerivAt_ellipseCurve (t : ℝ) :
    HasDerivAt ellipseCurve (-2 * (Real.sin t : ℂ) + Complex.I * (Real.cos t : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-Real.sin t : ℂ) t := by
    simpa using (Real.hasDerivAt_cos t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (Real.cos t : ℂ) t := by
    simpa using (Real.hasDerivAt_sin t).ofReal_comp
  have h3 := (h1.const_mul (2 : ℂ)).add (h2.const_mul Complex.I)
  have hfn :
      ((fun s : ℝ ↦ (2 : ℂ) * (Real.cos s : ℂ)) + fun s : ℝ ↦ Complex.I * (Real.sin s : ℂ)) =
        ellipseCurve := by
    ext s; rfl
  rw [hfn] at h3
  convert h3 using 1
  ring

/-- `ellipseCurve` has nonvanishing velocity everywhere. -/
theorem deriv_ellipseCurve_ne_zero (t : ℝ) : deriv ellipseCurve t ≠ 0 := by
  rw [(hasDerivAt_ellipseCurve t).deriv]
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
    mul_zero, add_zero, Complex.add_im, Complex.mul_im, Complex.neg_im, one_mul,
    Complex.zero_re, Complex.zero_im] at hre him
  have h1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hs : Real.sin t = 0 := by linarith
  have hc : Real.cos t = 0 := by linarith
  rw [hs, hc] at h1
  norm_num at h1

/-- `ellipseCurve` is injective on `[0, 2π)`. -/
theorem injOn_ellipseCurve : InjOn ellipseCurve (Ico 0 (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [ellipseCurve_apply, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
    mul_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul] at hre him
  have hcos : Real.cos t₁ = Real.cos t₂ := by linarith
  have hsin : Real.sin t₁ = Real.sin t₂ := by linarith
  have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hn' := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at hn'
  have hdiff : t₁ - t₂ = (n : ℝ) * (2 * Real.pi) := by linarith
  have hlt1 : -(2 * Real.pi) < t₁ - t₂ := by linarith [ht₁.1, ht₂.2]
  have hlt2 : t₁ - t₂ < 2 * Real.pi := by linarith [ht₁.2, ht₂.1]
  have hn_lt : (-1 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := by
    constructor <;> nlinarith [Real.pi_pos]
  have hn0 : n = 0 := by
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hn_lt.1
    have h2 : n < (1 : ℤ) := by exact_mod_cast hn_lt.2
    omega
  rw [hn0, Int.cast_zero, zero_mul] at hdiff
  linarith

/-- **Non-circular ellipse witness (Eq. (19) flux & Hopf Umlaufsatz):** on the 2-by-1
ellipse `ellipseCurve`, `0` lies strictly in the interior `filledHull Γ \ Γ`, `jordanSign = 1`,
`turningIntegral ellipseCurve 0 (2π) = 2π`, and `integral_normalDerivFlux_jordanNeumannPotential`
computes the exact total normal flux `2π` for four interior singularities of unit weights. -/
theorem ellipseCurve_neumann_flux_witness :
    let Γ := ellipseCurve '' uIcc 0 (2 * Real.pi)
    let p : Fin 4 → ℂ := fun _ ↦ 0
    let k : Fin 4 → ℝ := fun _ ↦ 1
    (0 : ℂ) ∈ filledHull Γ \ Γ ∧
      TauCeti.Contour.jordanSign ellipseCurve 0 (2 * Real.pi) = 1 ∧
      TauCeti.turningIntegral ellipseCurve 0 (2 * Real.pi) = 2 * Real.pi ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential 0 p k) ellipseCurve t) =
        2 * Real.pi := by
  intro Γ p k
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h0_not : (0 : ℂ) ∉ Γ := by
    rintro ⟨t, _, ht⟩
    have hre := congrArg Complex.re ht
    have him := congrArg Complex.im ht
    simp only [ellipseCurve_apply, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, mul_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul,
      Complex.zero_re, Complex.zero_im] at hre him
    have h1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hc : Real.cos t = 0 := by linarith
    have hs : Real.sin t = 0 := by linarith
    rw [hc, hs] at h1
    norm_num at h1
  have hac : AbsolutelyContinuousOnInterval ellipseCurve 0 (2 * Real.pi) :=
    contDiff_one_ac' (contDiff_ellipseCurve.of_le (by norm_num))
  have hwind_re : 0 < (TauCeti.Contour.windingNumber ellipseCurve 0 (2 * Real.pi) 0).re := by
    rw [hac.windingNumber_eq_integral h0_not]
    have hInt : IntervalIntegrable (fun t ↦ (ellipseCurve t - 0)⁻¹ * deriv ellipseCurve t)
        volume 0 (2 * Real.pi) :=
      hac.intervalIntegrable_inv_sub_mul_deriv h0_not
    set Ival := ∫ t in (0 : ℝ)..(2 * Real.pi),
      (ellipseCurve t - 0)⁻¹ * deriv ellipseCurve t
    have him_eq : Ival.im = ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((ellipseCurve t - 0)⁻¹ * deriv ellipseCurve t).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hInt).symm
    have hpoint : ∀ t : ℝ,
        ((ellipseCurve t - 0)⁻¹ * deriv ellipseCurve t).im =
          2 / (4 * Real.cos t ^ 2 + Real.sin t ^ 2) := fun t ↦ by
      rw [sub_zero, (hasDerivAt_ellipseCurve t).deriv, Complex.inv_def,
        mul_comm (starRingEnd ℂ (ellipseCurve t)) _, mul_assoc, Complex.im_ofReal_mul]
      simp only [ellipseCurve_apply, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofNat, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, sub_zero, mul_zero, add_zero, Complex.add_im, Complex.neg_re, Complex.neg_im,
        one_mul, neg_zero]
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
        mul_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul]
      have h1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      rw [inv_mul_eq_div]
      congr 1
      · linarith
      · ring
    have hbound : ∀ t : ℝ,
        (1 / 2 : ℝ) ≤ 2 / (4 * Real.cos t ^ 2 + Real.sin t ^ 2) := fun t ↦ by
      have h1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      have hpos : 0 < 4 * Real.cos t ^ 2 + Real.sin t ^ 2 := by
        nlinarith [sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)]
      have hle4 : 4 * Real.cos t ^ 2 + Real.sin t ^ 2 ≤ 4 := by
        nlinarith [sq_nonneg (Real.sin t)]
      rw [le_div_iff₀ hpos]
      nlinarith
    have him_pos : 0 < Ival.im := by
      rw [him_eq]
      have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
          ((ellipseCurve t - 0)⁻¹ * deriv ellipseCurve t).im =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            2 / (4 * Real.cos t ^ 2 + Real.sin t ^ 2) :=
        intervalIntegral.integral_congr fun t _ ↦ hpoint t
      rw [hcongr]
      have hInt2 : IntervalIntegrable (fun t ↦ 2 / (4 * Real.cos t ^ 2 + Real.sin t ^ 2))
          volume 0 (2 * Real.pi) := by
        refine (Continuous.div continuous_const ?_ fun t ↦ ?_).intervalIntegrable 0 (2 * Real.pi)
        · exact (continuous_const.mul (Real.continuous_cos.pow 2)).add
            (Real.continuous_sin.pow 2)
        · have h1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
          nlinarith [sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)]
      have hmono := intervalIntegral.integral_mono h2pi.le intervalIntegrable_const hInt2 hbound
      have hconst : (∫ _ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ)) = Real.pi := by
        simp [intervalIntegral.integral_const]; ring
      linarith
    have hre_eq : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Ival).re = Ival.im / (2 * Real.pi) := by
      have hinv : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
          ((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I := by
        apply inv_eq_of_mul_eq_one_left
        have hmul : ((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) * (2 * (Real.pi : ℂ)) = -1 := by
          push_cast
          field_simp [Real.pi_ne_zero]
        calc ((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I)
            = (((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) * (2 * (Real.pi : ℂ))) *
                (Complex.I * Complex.I) := by ring
          _ = (-1 : ℂ) * (-1 : ℂ) := by rw [hmul, Complex.I_mul_I]
          _ = 1 := by ring
      rw [hinv, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]
      simp [div_eq_mul_inv, mul_comm, mul_assoc]
    rw [hre_eq]
    exact div_pos him_pos h2pi
  have hclosed : ellipseCurve 0 = ellipseCurve (2 * Real.pi) := by
    simp [ellipseCurve]
  have h0_fh : (0 : ℂ) ∈ filledHull Γ := by
    by_contra hnot
    have hw0 := hac.windingNumber_eq_zero_of_notMem_filledHull hclosed hnot
    rw [hw0, Complex.zero_re] at hwind_re
    exact lt_irrefl 0 hwind_re
  have h0_in : (0 : ℂ) ∈ filledHull Γ \ Γ := ⟨h0_fh, h0_not⟩
  have hsgn_eq : TauCeti.Contour.jordanSign ellipseCurve 0 (2 * Real.pi) = 1 := by
    have hw_eq := hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff h2pi hclosed
      injOn_ellipseCurve h0_in
    rcases hac.jordanSign_eq_one_or_neg_one h2pi hclosed injOn_ellipseCurve with h1 | hm1
    · exact h1
    · exfalso
      rw [hm1] at hw_eq
      rw [hw_eq] at hwind_re
      norm_num at hwind_re
  have hturn : TauCeti.turningIntegral ellipseCurve 0 (2 * Real.pi) = 2 * Real.pi := by
    rw [TauCeti.turningIntegral_eq_two_pi_mul_jordanSign h2pi contDiff_ellipseCurve
      periodic_ellipseCurve deriv_ellipseCurve_ne_zero injOn_ellipseCurve, hsgn_eq]
    simp
  have hflux : (∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 (jordanNeumannPotential 0 p k) ellipseCurve t) =
      2 * Real.pi := by
    have h0_harm : InnerProductSpace.HarmonicOnNhd (0 : ℂ → ℝ) Set.univ := fun _ _ ↦
      InnerProductSpace.harmonicAt_const (0 : ℝ)
    have h := integral_normalDerivFlux_jordanNeumannPotential (N := 4) (p := p) (k := k)
      h2pi contDiff_ellipseCurve periodic_ellipseCurve injOn_ellipseCurve isOpen_univ
      (subset_univ _) h0_harm (fun _ ↦ h0_in)
    rw [hsgn_eq] at h
    simpa [k] using h.trans (by norm_num; ring)
  exact ⟨h0_in, hsgn_eq, hturn, hflux⟩

end Papers.arxiv_2010_16381

end
