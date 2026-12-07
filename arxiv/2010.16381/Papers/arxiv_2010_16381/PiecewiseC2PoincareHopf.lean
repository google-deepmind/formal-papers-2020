/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.PiecewiseTurningTangents
public import Papers.arxiv_2010_16381.GeneralizedPoincareHopf
public import Papers.arxiv_2010_16381.JordanCrossField

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Instances.AddCircle.LiftIco

/-!
# Generalized Poincaré–Hopf Theorem on Arbitrary Piecewise-`C²` Planar Domains

This module strengthens Section 4.2 (*Generalized Poincaré-Hopf theorem*, Eq. (18))
of Macq, Reberol, Henrotte, Beaufort, Chemin, Remacle, and Van Schaftingen, *Ginzburg-Landau energy
and placement of singularities in generated cross fields* (`arXiv:2010.16381`), from the unit disk
with explicit `hHopf` and `hinc` hypotheses to **arbitrary piecewise-`C²` simple closed planar
domains** (`EuclideanGeometry.PiecewiseC2Loop`) and **perforated piecewise-`C²` domains**.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) by combining `EuclideanGeometry.piecewise_turning_tangents` (Hopf turning-angle
identity), explicit corner-smoothed angle lifting on `Circle`, and Jordan-domain index conservation
(`Papers.arxiv_2010_16381.jordanDomain_circleDegree_eq_sum_interior_index_add_sum_hole`).

## Main declarations

- `Papers.arxiv_2010_16381.piecewiseC2CircleHomeomorph`,
  `Papers.arxiv_2010_16381.isJordanCurve_piecewiseC2Loop`: homeomorphic `Circle ≃ₜ range L.curve`
  parametrization and Jordan curve certificate for any `PiecewiseC2Loop`.
- `Papers.arxiv_2010_16381.piecewiseC2_hopf_turning_identity`: unconditional derivation of `hHopf`
  with `χ = ±1` from `EuclideanGeometry.piecewise_turning_tangents`.
- `Papers.arxiv_2010_16381.cornerSmoothedBoundaryMap`,
  `Papers.arxiv_2010_16381.cornerSmoothedBoundaryMap_tangent_eq`,
  `Papers.arxiv_2010_16381.exists_cornerSmoothedBoundaryLift`: explicit continuous corner-smoothed
  `M`-th power boundary map `u_bdry : C(Circle, Circle)` matching `(unitTangent) ^ M` away from
  corners and deriving the exact lift-increment hypothesis `hinc`.
- `Papers.arxiv_2010_16381.generalizedPoincareHopf_piecewiseC2`,
  `Papers.arxiv_2010_16381.generalizedPoincareHopf_perforated_piecewiseC2`: generalized
  Poincaré–Hopf theorems on arbitrary simply connected and perforated piecewise-`C²` planar domains
  without `hHopf` or `hinc` hypotheses.
- `Papers.arxiv_2010_16381.unitSquarePiecewiseC2Loop`,
  `Papers.arxiv_2010_16381.unitSquarePiecewiseC2Loop_posParam`: explicit non-circular square
  loop witness verifying all hypotheses of `generalizedPoincareHopf_piecewiseC2`.
-/

public section

noncomputable section

open Complex EuclideanGeometry Filter MeasureTheory Metric PaperLib Real Set TauCeti Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2010_16381

/-! ### Section 1: Jordan boundary parametrization of a `PiecewiseC2Loop` -/

private lemma periodic_sub_floor_mem {T : ℝ} (hT : 0 < T) (t : ℝ) :
    t - (⌊t / T⌋ : ℝ) * T ∈ Ico 0 T := by
  have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
  have h2 : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hT.le
    rw [div_mul_cancel₀ t hT.ne'] at this
    linarith
  · have := mul_lt_mul_of_pos_right h2 hT
    rw [div_mul_cancel₀ t hT.ne'] at this
    linarith

private lemma periodic_sub_int_mul {α : Type*} {f : ℝ → α} {T : ℝ}
    (hper : Function.Periodic f T) (t : ℝ) (k : ℤ) : f (t - (k : ℝ) * T) = f t := by
  have h : f (t - (k : ℝ) * T + (k : ℝ) * T) = f (t - (k : ℝ) * T) := hper.int_mul k _
  simpa using h.symm

/-- On `[0, L.period)`, `L.curve` sweeps out the entire range `Set.range L.curve`. -/
theorem piecewiseC2Loop_range_eq_image_Ico (L : PiecewiseC2Loop) :
    Set.range L.curve = L.curve '' Ico 0 L.period := by
  ext z
  simp only [mem_range, mem_image, mem_Ico]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
  refine ⟨t - (⌊t / L.period⌋ : ℝ) * L.period, periodic_sub_floor_mem L.period_pos t, ?_⟩
  rw [periodic_sub_int_mul L.periodic, ht]

/-- Homeomorphism between `Circle` and the trace `Set.range L.curve` of any `PiecewiseC2Loop`,
sending `Circle.exp (2 * π * s / L.period)` to `L.curve s` for all `s ∈ [0, L.period]`. -/
def piecewiseC2CircleHomeomorph (L : PiecewiseC2Loop) : Circle ≃ₜ Set.range L.curve :=
  have : Fact (0 < L.period) := ⟨L.period_pos⟩
  let e : Circle ≃ₜ AddCircle L.period := (AddCircle.homeomorphCircle L.period_pos.ne').symm
  let g : AddCircle L.period → Set.range L.curve := fun x ↦
    ⟨AddCircle.liftIco L.period 0 L.curve x, by
      have hx : AddCircle.liftIco L.period 0 L.curve x ∈
          Set.range (AddCircle.liftIco L.period 0 L.curve) := ⟨x, rfl⟩
      rw [AddCircle.range_liftIco, zero_add, ← piecewiseC2Loop_range_eq_image_Ico L] at hx
      exact hx⟩
  have hg_cont : Continuous g := Continuous.subtype_mk
    (AddCircle.liftIco_zero_continuous (by simpa using (L.periodic 0).symm)
      L.continuous.continuousOn) _
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    have hinj_lift : Function.Injective (AddCircle.liftIco L.period 0 L.curve) := by
      rw [AddCircle.injective_liftIco_iff, zero_add]
      exact L.injOn
    exact hinj_lift (congrArg Subtype.val hxy)
  have hg_surj : Function.Surjective g := by
    rintro ⟨z, hz⟩
    rw [piecewiseC2Loop_range_eq_image_Ico L] at hz
    rcases hz with ⟨s, hs, rfl⟩
    refine ⟨(s : AddCircle L.period), Subtype.ext ?_⟩
    exact AddCircle.liftIco_zero_coe_apply hs
  let f : Circle → Set.range L.curve := g ∘ e
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hg_inj.comp e.injective, hg_surj.comp e.surjective⟩)
    (hg_cont.comp e.continuous)

/-- Evaluation of `piecewiseC2CircleHomeomorph L` at `Circle.exp (2 * π * s / L.period)` for all
`s ∈ [0, L.period]`. -/
theorem piecewiseC2CircleHomeomorph_exp (L : PiecewiseC2Loop) {s : ℝ}
    (hs : s ∈ Icc 0 L.period) :
    (piecewiseC2CircleHomeomorph L (Circle.exp (2 * Real.pi * s / L.period)) : ℂ) = L.curve s := by
  have : Fact (0 < L.period) := ⟨L.period_pos⟩
  have harg : 2 * Real.pi * s / L.period = 2 * Real.pi / L.period * s := by ring
  change AddCircle.liftIco L.period 0 L.curve
    ((AddCircle.homeomorphCircle L.period_pos.ne').symm
      (Circle.exp (2 * Real.pi * s / L.period))) = L.curve s
  rw [harg, AddCircle.homeomorphCircle_symm_exp L.period_pos.ne' s]
  refine AddCircle.liftIco_coe_apply_of_mem_Icc (by simpa using (L.periodic 0).symm) ?_
  simpa only [zero_add] using hs

/-- Every `PiecewiseC2Loop` traces a planar Jordan curve `Set.range L.curve`. -/
theorem isJordanCurve_piecewiseC2Loop (L : PiecewiseC2Loop) : IsJordanCurve (Set.range L.curve) :=
  TauCeti.isJordanCurve_iff.2 ⟨(piecewiseC2CircleHomeomorph L).symm⟩

/-! ### Section 2: Unconditional Hopf turning identity and corner-smoothed boundary lifts -/

/-- Smooth tangent-angle integrand associated with a `PiecewiseC2Loop`. -/
def piecewiseC2SmoothIntegrand (L : PiecewiseC2Loop) : Fin L.numArcs → ℝ → ℝ :=
  fun j s ↦ TauCeti.angleDeriv (deriv (L.arc j)) s

/-- `smoothTangentIntegral` of `piecewiseC2SmoothIntegrand L` equals `L.totalSmoothCurvature`. -/
theorem smoothTangentIntegral_piecewiseC2 (L : PiecewiseC2Loop) :
    smoothTangentIntegral L.nodes (piecewiseC2SmoothIntegrand L) = L.totalSmoothCurvature := by
  rw [smoothTangentIntegral_def, PiecewiseC2Loop.totalSmoothCurvature_def]
  simp_rw [PiecewiseC2Loop.arcCurvatureIntegral_def, TauCeti.turningIntegral_def,
    piecewiseC2SmoothIntegrand]

/-- **Unconditional Hopf turning-angle identity (`hHopf`)** derived from
`EuclideanGeometry.piecewise_turning_tangents`. -/
theorem piecewiseC2_hopf_turning_identity (L : PiecewiseC2Loop) :
    let χ : ℤ := if L.totalTurning = 2 * Real.pi then 1 else -1
    (1 / (2 * Real.pi)) *
        (smoothTangentIntegral L.nodes (piecewiseC2SmoothIntegrand L) +
          ∑ j : Fin L.numArcs, L.turningAngle j) = (χ : ℝ) := by
  intro χ
  rw [smoothTangentIntegral_piecewiseC2, ← L.totalExteriorTurning_def, ← L.totalTurning_def]
  rcases EuclideanGeometry.piecewise_turning_tangents L with h | h
  · have hχ : χ = 1 := by dsimp [χ]; simp only [h, ↓reduceIte]
    rw [hχ, h]; push_cast; field_simp [Real.pi_ne_zero]
  · have hne : L.totalTurning ≠ 2 * Real.pi := by linarith [Real.pi_pos]
    have hχ : χ = -1 := by dsimp [χ]; simp only [hne, ↓reduceIte]
    rw [hχ, h]; push_cast; field_simp [Real.pi_ne_zero]

/-- Smooth turning-angle accumulation along arc `i` starting at node `L.nodes i.castSucc`. -/
private def arcAngleAccum (L : PiecewiseC2Loop) (i : Fin L.numArcs) (s : ℝ) : ℝ :=
  ∫ u in L.nodes i.castSucc..s, TauCeti.angleDeriv (deriv (L.arc i)) u

private lemma arcAngleAccum_start (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    arcAngleAccum L i (L.nodes i.castSucc) = 0 := by
  simp [arcAngleAccum]

private lemma arcAngleAccum_end (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    arcAngleAccum L i (L.nodes i.succ) = L.arcCurvatureIntegral i := by
  rw [PiecewiseC2Loop.arcCurvatureIntegral_def, TauCeti.turningIntegral_def]; rfl

private lemma continuousOn_arcAngleAccum (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    ContinuousOn (arcAngleAccum L i) (Icc (L.nodes i.castSucc) (L.nodes i.succ)) := by
  have hcont : ContinuousOn (TauCeti.angleDeriv (deriv (L.arc i)))
      (Icc (L.nodes i.castSucc) (L.nodes i.succ)) :=
    continuousOn_angleDeriv_of_contDiff (L.arc_contDiff i) (L.arc_regular i)
  have hle : L.nodes i.castSucc ≤ L.nodes i.succ := (L.nodes_strictMono i.castSucc_lt_succ).le
  have hint : IntervalIntegrable (TauCeti.angleDeriv (deriv (L.arc i))) volume
      (L.nodes i.castSucc) (L.nodes i.succ) := hcont.intervalIntegrable_of_Icc hle
  change ContinuousOn
    (fun s ↦ ∫ u in L.nodes i.castSucc..s, TauCeti.angleDeriv (deriv (L.arc i)) u)
    (Icc (L.nodes i.castSucc) (L.nodes i.succ))
  simpa only [uIcc_of_le hle] using
    intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc

/-- Width of the corner-smoothing ramp at the start of arc `i`. -/
private def arcCornerRampWidth (L : PiecewiseC2Loop) (i : Fin L.numArcs) : ℝ :=
  (L.nodes i.succ - L.nodes i.castSucc) / 4

private lemma arcCornerRampWidth_pos (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    0 < arcCornerRampWidth L i := by
  dsimp [arcCornerRampWidth]
  linarith [L.nodes_strictMono i.castSucc_lt_succ]

private lemma node_add_ramp_lt_succ (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    L.nodes i.castSucc + arcCornerRampWidth L i < L.nodes i.succ := by
  dsimp [arcCornerRampWidth]
  linarith [L.nodes_strictMono i.castSucc_lt_succ]

/-- Continuous piecewise angle contribution on `ℝ` from arc `i`, ramping linearly on
`[t_i, t_i + ε_i]` by `M * (minimalTurnMod M (δ_i) + ψ_i(t_i + ε_i))`, following
`M * (minimalTurnMod M (δ_i) + ψ_i(s))` on `[t_i + ε_i, t_{i+1}]`, and remaining constant after
`t_{i+1}`. -/
private def arcSmoothedAngle (M : ℕ) (L : PiecewiseC2Loop) (i : Fin L.numArcs) (s : ℝ) : ℝ :=
  let a := L.nodes i.castSucc
  let b := L.nodes i.succ
  let ε := arcCornerRampWidth L i
  if s ≤ a then 0
  else if s ≤ a + ε then
    ((s - a) / ε) * ((M : ℝ) * (minimalTurnMod M (L.turningAngle i) + arcAngleAccum L i (a + ε)))
  else if s ≤ b then
    (M : ℝ) * (minimalTurnMod M (L.turningAngle i) + arcAngleAccum L i s)
  else
    (M : ℝ) * (minimalTurnMod M (L.turningAngle i) + arcAngleAccum L i b)

private lemma continuous_arcSmoothedAngle (M : ℕ) (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    Continuous (arcSmoothedAngle M L i) := by
  let a := L.nodes i.castSucc
  let b := L.nodes i.succ
  let ε := arcCornerRampWidth L i
  have hε : 0 < ε := arcCornerRampWidth_pos L i
  have hlt : a + ε < b := node_add_ramp_lt_succ L i
  let f1 : ℝ → ℝ := fun _ ↦ 0
  let f2 : ℝ → ℝ := fun s ↦
    ((s - a) / ε) * ((M : ℝ) * (minimalTurnMod M (L.turningAngle i) + arcAngleAccum L i (a + ε)))
  let f3 : ℝ → ℝ := fun s ↦
    (M : ℝ) * (minimalTurnMod M (L.turningAngle i) + arcAngleAccum L i s)
  let f4 : ℝ → ℝ := fun _ ↦
    (M : ℝ) * (minimalTurnMod M (L.turningAngle i) + arcAngleAccum L i b)
  have hf12 : ContinuousOn (fun s ↦ if s ≤ a then f1 s else f2 s) (Iic (a + ε)) := by
    have hEq1 : Set.EqOn (fun s ↦ if s ≤ a then f1 s else f2 s) f1 (Iic a) := fun s hs ↦ by
      rw [mem_Iic] at hs; dsimp only; simp only [hs, ↓reduceIte]
    have hEq2 : Set.EqOn (fun s ↦ if s ≤ a then f1 s else f2 s) f2 (Icc a (a + ε)) := fun s hs ↦ by
      dsimp only
      by_cases hsa : s ≤ a
      · have heq : s = a := le_antisymm hsa hs.1
        simp only [heq, le_rfl, ↓reduceIte, f1, f2, sub_self, zero_div, zero_mul]
      · simp only [hsa, ↓reduceIte]
    have hU : Iic a ∪ Icc a (a + ε) = Iic (a + ε) := by
      ext s; simp only [mem_union, mem_Iic, mem_Icc]; constructor
      · rintro (h | h)
        · linarith
        · exact h.2
      · intro h; by_cases hsa : s ≤ a
        · exact Or.inl hsa
        · exact Or.inr ⟨le_of_not_ge hsa, h⟩
    rw [← hU]
    exact ContinuousOn.union_of_isClosed
      (continuousOn_const.congr hEq1)
      ((by fun_prop : Continuous f2).continuousOn.congr hEq2)
      isClosed_Iic isClosed_Icc
  have hf34 : ContinuousOn (fun s ↦ if s ≤ b then f3 s else f4 s) (Ici (a + ε)) := by
    have hEq3 : Set.EqOn (fun s ↦ if s ≤ b then f3 s else f4 s) f3 (Icc (a + ε) b) := fun s hs ↦ by
      dsimp only; simp only [hs.2, ↓reduceIte]
    have hEq4 : Set.EqOn (fun s ↦ if s ≤ b then f3 s else f4 s) f4 (Ici b) := fun s hs ↦ by
      rw [mem_Ici] at hs; dsimp only
      by_cases hsb : s ≤ b
      · have heq : s = b := le_antisymm hsb hs
        simp only [heq, le_rfl, ↓reduceIte, f3, f4]
      · simp only [hsb, ↓reduceIte]
    have hc3 : ContinuousOn f3 (Icc (a + ε) b) := by
      have hsub : Icc (a + ε) b ⊆ Icc a b := Icc_subset_Icc_left (by linarith)
      exact continuousOn_const.mul
        (continuousOn_const.add ((continuousOn_arcAngleAccum L i).mono hsub))
    have hU : Icc (a + ε) b ∪ Ici b = Ici (a + ε) := by
      ext s; simp only [mem_union, mem_Icc, mem_Ici]; constructor
      · rintro (h | h)
        · exact h.1
        · linarith
      · intro h; by_cases hsb : s ≤ b
        · exact Or.inl ⟨h, hsb⟩
        · exact Or.inr (le_of_not_ge hsb)
    rw [← hU]
    exact ContinuousOn.union_of_isClosed
      (hc3.congr hEq3)
      (continuousOn_const.congr hEq4)
      isClosed_Icc isClosed_Ici
  rw [← continuousOn_univ, ← Iic_union_Ici (a := a + ε)]
  refine ContinuousOn.union_of_isClosed
    (hf12.congr fun s hs ↦ ?_)
    (hf34.congr fun s hs ↦ ?_)
    isClosed_Iic isClosed_Ici
  · rw [mem_Iic] at hs
    change arcSmoothedAngle M L i s = if s ≤ a then f1 s else f2 s
    dsimp [arcSmoothedAngle]
    by_cases hsa : s ≤ L.nodes i.castSucc
    · have hsa' : s ≤ a := hsa
      simp only [hsa, hsa', ↓reduceIte, f1]
    · have hsa' : ¬ s ≤ a := hsa
      have hsae : s ≤ L.nodes i.castSucc + arcCornerRampWidth L i := hs
      simp only [hsa, hsa', hsae, ↓reduceIte, f2]
      rfl
  · rw [mem_Ici] at hs
    have haεs : a + ε ≤ s := hs
    have hna : ¬ s ≤ L.nodes i.castSucc := by linarith
    change arcSmoothedAngle M L i s = if s ≤ b then f3 s else f4 s
    dsimp [arcSmoothedAngle]
    simp only [hna, ↓reduceIte]
    by_cases hsae : s ≤ L.nodes i.castSucc + arcCornerRampWidth L i
    · have heq : s = a + ε := le_antisymm hsae haεs
      have hsb : a + ε ≤ b := by linarith
      simp only [heq, a, ε, le_rfl, hsb, ↓reduceIte]
      dsimp only [f2, f3]
      rw [show (a + ε - a) / ε = 1 from by rw [add_sub_cancel_left, div_self hε.ne'], one_mul]
    · simp only [hsae, ↓reduceIte]
      rfl

private lemma arcSmoothedAngle_of_le (M : ℕ) (L : PiecewiseC2Loop) (i : Fin L.numArcs) {s : ℝ}
    (hs : s ≤ L.nodes i.castSucc) : arcSmoothedAngle M L i s = 0 := by
  simp [arcSmoothedAngle, hs]

private lemma arcSmoothedAngle_of_mem_smooth (M : ℕ) (L : PiecewiseC2Loop) (i : Fin L.numArcs)
    {s : ℝ} (hs1 : L.nodes i.castSucc + arcCornerRampWidth L i ≤ s) (hs2 : s ≤ L.nodes i.succ) :
    arcSmoothedAngle M L i s =
      (M : ℝ) * (minimalTurnMod M (L.turningAngle i) + arcAngleAccum L i s) := by
  have hε : 0 < arcCornerRampWidth L i := arcCornerRampWidth_pos L i
  have hna : ¬ s ≤ L.nodes i.castSucc := by linarith
  dsimp [arcSmoothedAngle]
  simp only [hna, ↓reduceIte]
  by_cases hsae : s ≤ L.nodes i.castSucc + arcCornerRampWidth L i
  · have heq : s = L.nodes i.castSucc + arcCornerRampWidth L i := le_antisymm hsae hs1
    simp only [heq, le_rfl, ↓reduceIte, add_sub_cancel_left, div_self hε.ne', one_mul]
  · simp only [hsae, hs2, ↓reduceIte]

private lemma arcSmoothedAngle_of_ge (M : ℕ) (L : PiecewiseC2Loop) (i : Fin L.numArcs) {s : ℝ}
    (hs : L.nodes i.succ ≤ s) :
    arcSmoothedAngle M L i s =
      (M : ℝ) * (minimalTurnMod M (L.turningAngle i) + L.arcCurvatureIntegral i) := by
  have hlt : L.nodes i.castSucc + arcCornerRampWidth L i < L.nodes i.succ :=
    node_add_ramp_lt_succ L i
  have hna : ¬ s ≤ L.nodes i.castSucc := by
    linarith [L.nodes_strictMono i.castSucc_lt_succ]
  have hnae : ¬ s ≤ L.nodes i.castSucc + arcCornerRampWidth L i := by linarith
  dsimp [arcSmoothedAngle]
  simp only [hna, hnae, ↓reduceIte]
  by_cases hsb : s ≤ L.nodes i.succ
  · have heq : s = L.nodes i.succ := le_antisymm hsb hs
    simp only [heq, le_rfl, ↓reduceIte, arcAngleAccum_end]
  · simp only [hsb, ↓reduceIte, arcAngleAccum_end]

/-- Total continuous corner-smoothed phase function `ℝ → ℝ` on `[0, L.period]` for an
`M`-directional field tangent to `L` away from corners. -/
private def smoothedLoopPhase (M : ℕ) (L : PiecewiseC2Loop) (s : ℝ) : ℝ :=
  (M : ℝ) * Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
    ∑ i : Fin L.numArcs, arcSmoothedAngle M L i s

private lemma continuous_smoothedLoopPhase (M : ℕ) (L : PiecewiseC2Loop) :
    Continuous (smoothedLoopPhase M L) := by
  refine continuous_const.add ?_
  induction (Finset.univ : Finset (Fin L.numArcs)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (continuous_arcSmoothedAngle M L a).add ih

private lemma smoothedLoopPhase_zero (M : ℕ) (L : PiecewiseC2Loop) :
    smoothedLoopPhase M L 0 = (M : ℝ) * Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) := by
  have hzero : ∀ i : Fin L.numArcs, arcSmoothedAngle M L i 0 = 0 := fun i ↦
    arcSmoothedAngle_of_le M L i
      (by rw [← L.nodes_zero]; exact L.nodes_strictMono.monotone (Fin.zero_le _))
  simp [smoothedLoopPhase, hzero]

private lemma smoothedLoopPhase_period (M : ℕ) (L : PiecewiseC2Loop) :
    smoothedLoopPhase M L L.period =
      (M : ℝ) * Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
        (M : ℝ) * (L.totalSmoothCurvature +
          ∑ i : Fin L.numArcs, minimalTurnMod M (L.turningAngle i)) := by
  have hper : ∀ i : Fin L.numArcs, arcSmoothedAngle M L i L.period =
      (M : ℝ) * (minimalTurnMod M (L.turningAngle i) + L.arcCurvatureIntegral i) := fun i ↦
    arcSmoothedAngle_of_ge M L i
      (by rw [← L.nodes_last]; exact L.nodes_strictMono.monotone (Fin.le_last _))
  simp_rw [smoothedLoopPhase, hper, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← L.totalSmoothCurvature_def]
  ring

private lemma smoothedLoopPhase_increment (M : ℕ) (L : PiecewiseC2Loop) :
    smoothedLoopPhase M L L.period - smoothedLoopPhase M L 0 =
      (M : ℝ) * (L.totalSmoothCurvature +
        ∑ i : Fin L.numArcs, minimalTurnMod M (L.turningAngle i)) := by
  rw [smoothedLoopPhase_period, smoothedLoopPhase_zero]; ring

private lemma circleExp_smoothedLoopPhase_period_eq_zero (M : ℕ) (L : PiecewiseC2Loop) :
    Circle.exp (smoothedLoopPhase M L 0) = Circle.exp (smoothedLoopPhase M L L.period) := by
  by_cases hM0 : M = 0
  · subst hM0
    simp [smoothedLoopPhase_zero, smoothedLoopPhase_period]
  have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast hM0
  rcases EuclideanGeometry.piecewise_turning_tangents L with hturn | hturn
  · have hk : smoothedLoopPhase M L L.period =
        smoothedLoopPhase M L 0 +
          ((M : ℤ) - ∑ i : Fin L.numArcs, cornerSingularityMult M (L.turningAngle i) : ℤ) *
            (2 * Real.pi) := by
      rw [smoothedLoopPhase_period, smoothedLoopPhase_zero]
      have hmin : ∑ i : Fin L.numArcs, minimalTurnMod M (L.turningAngle i) =
          L.totalExteriorTurning -
            (∑ i : Fin L.numArcs, (cornerSingularityMult M (L.turningAngle i) : ℝ)) *
              (2 * Real.pi / (M : ℝ)) := by
        simp_rw [minimalTurnMod_def, Finset.sum_sub_distrib, ← Finset.sum_mul,
          L.totalExteriorTurning_def]
      rw [hmin]
      have htot : L.totalSmoothCurvature + L.totalExteriorTurning = 2 * Real.pi := by
        rw [← L.totalTurning_def, hturn]
      calc (M : ℝ) * Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
            (M : ℝ) * (L.totalSmoothCurvature + (L.totalExteriorTurning -
              (∑ i, (cornerSingularityMult M (L.turningAngle i) : ℝ)) *
                (2 * Real.pi / (M : ℝ))))
          = (M : ℝ) * Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
            (M : ℝ) * (2 * Real.pi) -
            (∑ i, (cornerSingularityMult M (L.turningAngle i) : ℝ)) * (2 * Real.pi) := by
              rw [← add_sub_assoc, htot]; field_simp [hMpos]; ring
        _ = (M : ℝ) * Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
            ((M : ℤ) - ∑ i : Fin L.numArcs, cornerSingularityMult M (L.turningAngle i) : ℤ) *
              (2 * Real.pi) := by push_cast; ring
    exact (Circle.exp_eq_exp.2 ⟨-((M : ℤ) - ∑ i, cornerSingularityMult M (L.turningAngle i)),
      by rw [hk]; push_cast; ring⟩)
  · have hk : smoothedLoopPhase M L L.period =
        smoothedLoopPhase M L 0 +
          (-(M : ℤ) - ∑ i : Fin L.numArcs, cornerSingularityMult M (L.turningAngle i) : ℤ) *
            (2 * Real.pi) := by
      rw [smoothedLoopPhase_period, smoothedLoopPhase_zero]
      have hmin : ∑ i : Fin L.numArcs, minimalTurnMod M (L.turningAngle i) =
          L.totalExteriorTurning -
            (∑ i : Fin L.numArcs, (cornerSingularityMult M (L.turningAngle i) : ℝ)) *
              (2 * Real.pi / (M : ℝ)) := by
        simp_rw [minimalTurnMod_def, Finset.sum_sub_distrib, ← Finset.sum_mul,
          L.totalExteriorTurning_def]
      rw [hmin]
      have htot : L.totalSmoothCurvature + L.totalExteriorTurning = -(2 * Real.pi) := by
        rw [← L.totalTurning_def, hturn]
      calc (M : ℝ) * Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
            (M : ℝ) * (L.totalSmoothCurvature + (L.totalExteriorTurning -
              (∑ i, (cornerSingularityMult M (L.turningAngle i) : ℝ)) *
                (2 * Real.pi / (M : ℝ))))
          = (M : ℝ) * Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
            (-(M : ℝ)) * (2 * Real.pi) -
            (∑ i, (cornerSingularityMult M (L.turningAngle i) : ℝ)) * (2 * Real.pi) := by
              rw [← add_sub_assoc, htot]; field_simp [hMpos]; ring
        _ = (M : ℝ) * Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
            (-(M : ℤ) - ∑ i : Fin L.numArcs, cornerSingularityMult M (L.turningAngle i) : ℤ) *
              (2 * Real.pi) := by push_cast; ring
    exact (Circle.exp_eq_exp.2 ⟨-(-(M : ℤ) - ∑ i, cornerSingularityMult M (L.turningAngle i)),
      by rw [hk]; push_cast; ring⟩)

/-- Canonical continuous corner-smoothed `M`-th power boundary map `u_bdry : C(Circle, Circle)`
on an arbitrary `PiecewiseC2Loop`. -/
def cornerSmoothedBoundaryMap (M : ℕ) (L : PiecewiseC2Loop) : C(Circle, Circle) :=
  have : Fact (0 < L.period) := ⟨L.period_pos⟩
  { toFun := AddCircle.liftIco L.period 0 (fun s ↦ Circle.exp (smoothedLoopPhase M L s)) ∘
      (AddCircle.homeomorphCircle L.period_pos.ne').symm
    continuous_toFun := by
      refine (AddCircle.liftIco_zero_continuous ?_ ?_).comp
        (AddCircle.homeomorphCircle L.period_pos.ne').symm.continuous
      · exact circleExp_smoothedLoopPhase_period_eq_zero M L
      · exact (Circle.exp.continuous.comp (continuous_smoothedLoopPhase M L)).continuousOn }

private lemma cornerSmoothedBoundaryMap_exp (M : ℕ) (L : PiecewiseC2Loop) {s : ℝ}
    (hs : s ∈ Icc 0 L.period) :
    cornerSmoothedBoundaryMap M L (Circle.exp (2 * Real.pi * s / L.period)) =
      Circle.exp (smoothedLoopPhase M L s) := by
  have : Fact (0 < L.period) := ⟨L.period_pos⟩
  have harg : 2 * Real.pi * s / L.period = 2 * Real.pi / L.period * s := by ring
  change AddCircle.liftIco L.period 0 (fun t ↦ Circle.exp (smoothedLoopPhase M L t))
    ((AddCircle.homeomorphCircle L.period_pos.ne').symm
      (Circle.exp (2 * Real.pi * s / L.period))) = Circle.exp (smoothedLoopPhase M L s)
  rw [harg, AddCircle.homeomorphCircle_symm_exp L.period_pos.ne' s]
  refine AddCircle.liftIco_coe_apply_of_mem_Icc
    (by simpa only [zero_add] using circleExp_smoothedLoopPhase_period_eq_zero M L) ?_
  simpa only [zero_add] using hs

private lemma norm_unitTangent (L : PiecewiseC2Loop) (i : Fin L.numArcs) {t : ℝ}
    (ht : t ∈ Icc (L.nodes i.castSucc) (L.nodes i.succ)) :
    ‖complexUnitDir (deriv (L.arc i) t)‖ = 1 :=
  norm_complexUnitDir (L.arc_regular i t ht)

private lemma corner_exp_eq (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    L.inUnitTangent i * Complex.exp (Complex.I * (L.turningAngle i : ℂ)) = L.outUnitTangent i := by
  have hin : ‖L.inUnitTangent i‖ = 1 := by
    rw [L.inUnitTangent_def]
    exact norm_unitTangent L (cyclicPrevFin i)
      ⟨(L.nodes_strictMono (cyclicPrevFin i).castSucc_lt_succ).le, le_rfl⟩
  have hout : ‖L.outUnitTangent i‖ = 1 := by
    rw [L.outUnitTangent_def]
    exact norm_unitTangent L i ⟨le_rfl, (L.nodes_strictMono i.castSucc_lt_succ).le⟩
  have hin_conj : L.inUnitTangent i * starRingEnd ℂ (L.inUnitTangent i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hin]; norm_num
  by_cases hcusp : L.outUnitTangent i = -L.inUnitTangent i
  · have hc' : complexUnitDir (deriv (L.arc i) (L.nodes i.castSucc)) =
        -complexUnitDir (deriv (L.arc (cyclicPrevFin i)) (L.nodes (cyclicPrevFin i).succ)) := by
      simpa [L.outUnitTangent_def, L.inUnitTangent_def] using hcusp
    rcases (L.turningAngle_cusp i hc').1 with hpi | hpi <;>
      simp [hpi, hcusp, Complex.exp_pi_mul_I, mul_comm Complex.I]
  · have hnc : complexUnitDir (deriv (L.arc i) (L.nodes i.castSucc)) ≠
        -complexUnitDir (deriv (L.arc (cyclicPrevFin i)) (L.nodes (cyclicPrevFin i).succ)) := by
      simpa [L.outUnitTangent_def, L.inUnitTangent_def] using hcusp
    have harg := L.turningAngle_noncusp i hnc
    rw [← L.inUnitTangent_def, ← L.outUnitTangent_def] at harg
    have hnorm : ‖starRingEnd ℂ (L.inUnitTangent i) * L.outUnitTangent i‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, hin, hout, mul_one]
    rw [harg, exp_I_mul_arg_of_norm_eq_one hnorm, ← mul_assoc, hin_conj, one_mul]

private lemma complex_arc_transport (L : PiecewiseC2Loop) (i : Fin L.numArcs) {s : ℝ}
    (hs1 : L.nodes i.castSucc ≤ s) (hs2 : s ≤ L.nodes i.succ) :
    Complex.exp (Complex.I * (arcAngleAccum L i s : ℂ)) * L.outUnitTangent i =
      complexUnitDir (deriv (L.arc i) s) := by
  rw [L.outUnitTangent_def]
  have hdγ1 : ContDiff ℝ 1 (deriv (L.arc i)) := (contDiff_succ_iff_deriv.mp (L.arc_contDiff i)).2.2
  have hw_diff : ∀ t ∈ Icc (L.nodes i.castSucc) s, DifferentiableAt ℝ (deriv (L.arc i)) t :=
    fun t _ ↦ (hdγ1.differentiable one_ne_zero) t
  have hw_cont : ContinuousOn (deriv (deriv (L.arc i))) (Icc (L.nodes i.castSucc) s) :=
    (hdγ1.continuous_deriv le_rfl).continuousOn
  have hne : ∀ t ∈ Icc (L.nodes i.castSucc) s, deriv (L.arc i) t ≠ 0 := fun t ht ↦
    L.arc_regular i t ⟨ht.1, ht.2.trans hs2⟩
  simpa only [complexUnitDir_def, Complex.real_smul, Complex.ofReal_inv, arcAngleAccum] using
    TauCeti.exp_I_mul_integral_angleDeriv hs1 hw_diff hw_cont hne

private lemma complex_prefix_tangent (L : PiecewiseC2Loop) :
    ∀ k : ℕ, (hk : k < L.numArcs) →
      Complex.exp (Complex.I * (Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < k),
          (L.turningAngle i + L.arcCurvatureIntegral i) : ℂ)) =
        L.inUnitTangent ⟨k, hk⟩
  | 0, hk => by
    have hin0 : ‖L.inUnitTangent ⟨0, L.numArcs_pos⟩‖ = 1 := by
      rw [L.inUnitTangent_def]
      exact norm_complexUnitDir (L.arc_regular (cyclicPrevFin ⟨0, L.numArcs_pos⟩) _
        ⟨(L.nodes_strictMono (cyclicPrevFin ⟨0, L.numArcs_pos⟩).castSucc_lt_succ).le, le_rfl⟩)
    simp [exp_I_mul_arg_of_norm_eq_one hin0]
  | k + 1, hk => by
    have hk_lt : k < L.numArcs := Nat.lt_of_succ_lt hk
    have ih := complex_prefix_tangent L k hk_lt
    let ik : Fin L.numArcs := ⟨k, hk_lt⟩
    let ik1 : Fin L.numArcs := ⟨k + 1, hk⟩
    have hsplit : Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < k + 1) =
        insert ik (Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, ik]
      omega
    have hnot : ik ∉ Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < k) := by
      simp [ik]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < k + 1),
          (L.turningAngle i + L.arcCurvatureIntegral i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < k),
          (L.turningAngle i + L.arcCurvatureIntegral i)) +
          (L.turningAngle ik + L.arcCurvatureIntegral ik) := by
      rw [hsplit, Finset.sum_insert hnot, add_comm]
    have hprev : cyclicPrevFin ik1 = ik := by
      ext; simp [cyclicPrevFin_def, ik, ik1]
    have hin_eq : L.inUnitTangent ik1 = complexUnitDir (deriv (L.arc ik) (L.nodes ik.succ)) := by
      rw [L.inUnitTangent_def, hprev]
    rw [hsum, Complex.ofReal_add, ← add_assoc, mul_add, Complex.exp_add, ih,
      Complex.ofReal_add, mul_add, Complex.exp_add]
    calc _ = (L.inUnitTangent ik * Complex.exp (Complex.I * (L.turningAngle ik : ℂ))) *
            Complex.exp (Complex.I * (L.arcCurvatureIntegral ik : ℂ)) := by ring
      _ = Complex.exp (Complex.I * (arcAngleAccum L ik (L.nodes ik.succ) : ℂ)) *
            L.outUnitTangent ik := by rw [corner_exp_eq L ik, arcAngleAccum_end]; ring
      _ = complexUnitDir (deriv (L.arc ik) (L.nodes ik.succ)) :=
            complex_arc_transport L ik (L.nodes_strictMono ik.castSucc_lt_succ).le le_rfl
      _ = L.inUnitTangent ik1 := hin_eq.symm

/-- Away from the corner smoothing intervals `[t_j, t_j + (t_{j+1} - t_j) / 4]`,
`cornerSmoothedBoundaryMap M L` agrees identically with
`(complexUnitDir (deriv (L.arc j) s)) ^ M`. -/
theorem cornerSmoothedBoundaryMap_tangent_eq {M : ℕ} (hM : 0 < M) (L : PiecewiseC2Loop)
    (j : Fin L.numArcs) {s : ℝ}
    (hs1 : L.nodes j.castSucc + (L.nodes j.succ - L.nodes j.castSucc) / 4 ≤ s)
    (hs2 : s ≤ L.nodes j.succ) :
    (cornerSmoothedBoundaryMap M L (Circle.exp (2 * Real.pi * s / L.period)) : ℂ) =
      (complexUnitDir (deriv (L.arc j) s)) ^ M := by
  have hs1' : L.nodes j.castSucc + arcCornerRampWidth L j ≤ s := hs1
  have hs_mem : s ∈ Icc 0 L.period := by
    have h0 : 0 ≤ L.nodes j.castSucc := by
      rw [← L.nodes_zero]; exact L.nodes_strictMono.monotone (Fin.zero_le _)
    have hε : 0 < arcCornerRampWidth L j := arcCornerRampWidth_pos L j
    have hT : L.nodes j.succ ≤ L.period := by
      rw [← L.nodes_last]; exact L.nodes_strictMono.monotone (Fin.le_last _)
    exact ⟨by linarith, hs2.trans hT⟩
  rw [cornerSmoothedBoundaryMap_exp M L hs_mem, Circle.coe_exp]
  have hsum : ∑ i : Fin L.numArcs, arcSmoothedAngle M L i s =
      (∑ i ∈ Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < j.val),
        (M : ℝ) * (minimalTurnMod M (L.turningAngle i) + L.arcCurvatureIntegral i)) +
      (M : ℝ) * (minimalTurnMod M (L.turningAngle j) + arcAngleAccum L j s) := by
    have hpart : (Finset.univ : Finset (Fin L.numArcs)) =
        insert j (Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < j.val)) ∪
        Finset.univ.filter (fun i : Fin L.numArcs ↦ j.val < i.val) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
        true_and, true_iff]; omega
    have hdisj1 : Disjoint
        (insert j (Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < j.val)))
        (Finset.univ.filter (fun i : Fin L.numArcs ↦ j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rcases hi1 with rfl | hi1 <;> omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < j.val) := by simp
    have hlt_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < j.val),
        arcSmoothedAngle M L i s =
          (M : ℝ) * (minimalTurnMod M (L.turningAngle i) + L.arcCurvatureIntegral i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi_le : L.nodes i.succ ≤ L.nodes j.castSucc :=
        L.nodes_strictMono.monotone (show i.succ ≤ j.castSucc by simp [Fin.le_def]; omega)
      have hε : 0 < arcCornerRampWidth L j := arcCornerRampWidth_pos L j
      exact arcSmoothedAngle_of_ge M L i (by linarith)
    have hgt_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin L.numArcs ↦ j.val < i.val),
        arcSmoothedAngle M L i s = 0 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hj_le : L.nodes j.succ ≤ L.nodes i.castSucc :=
        L.nodes_strictMono.monotone (show j.succ ≤ i.castSucc by simp [Fin.le_def]; omega)
      exact arcSmoothedAngle_of_le M L i (hs2.trans hj_le)
    have huniv : ∑ i : Fin L.numArcs, arcSmoothedAngle M L i s =
        ∑ i ∈ insert j (Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < j.val)) ∪
          Finset.univ.filter (fun i : Fin L.numArcs ↦ j.val < i.val),
          arcSmoothedAngle M L i s := by
      rw [← hpart]
    rw [huniv, Finset.sum_union hdisj1, Finset.sum_insert hnot,
      Finset.sum_congr rfl hlt_eq, Finset.sum_congr rfl hgt_eq, Finset.sum_const_zero, add_zero,
      arcSmoothedAngle_of_mem_smooth M L j hs1' hs2, add_comm]
  have hM_mod : ∀ δ : ℝ, Complex.exp (Complex.I * ((M : ℂ) * (minimalTurnMod M δ : ℂ))) =
      Complex.exp (Complex.I * (δ : ℂ)) ^ M := fun δ ↦ by
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hdiff : (M : ℝ) * minimalTurnMod M δ =
        (M : ℝ) * δ + (-cornerSingularityMult M δ : ℤ) * (2 * Real.pi) := by
      rw [minimalTurnMod_def]; push_cast; field_simp [hM0]; ring
    have hc : (M : ℂ) * (minimalTurnMod M δ : ℂ) =
        (M : ℂ) * (δ : ℂ) + ((-cornerSingularityMult M δ : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) := by
      exact_mod_cast hdiff
    rw [hc, mul_add, Complex.exp_add,
      show Complex.I * (((-cornerSingularityMult M δ : ℤ) : ℂ) * (2 * (Real.pi : ℂ))) =
        ((-cornerSingularityMult M δ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one,
      show Complex.I * ((M : ℂ) * (δ : ℂ)) = (M : ℂ) * (Complex.I * (δ : ℂ)) by ring,
      Complex.exp_nat_mul]
  have hj_le : L.nodes j.castSucc ≤ s := by
    linarith [arcCornerRampWidth_pos L j]
  have hexp_split : Complex.exp (Complex.I * (smoothedLoopPhase M L s : ℂ)) =
      (Complex.exp (Complex.I * (Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin L.numArcs ↦ i.val < j.val),
          (L.turningAngle i + L.arcCurvatureIntegral i) : ℂ)) *
        Complex.exp (Complex.I * (L.turningAngle j : ℂ)) *
        Complex.exp (Complex.I * (arcAngleAccum L j s : ℂ))) ^ M := by
    rw [smoothedLoopPhase, hsum]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_add, Complex.exp_add]
    have hprod_eq : Complex.exp (Complex.I * ∑ i ∈ Finset.univ.filter
          (fun i : Fin L.numArcs ↦ i.val < j.val),
          ((M : ℂ) * (minimalTurnMod M (L.turningAngle i) : ℂ) +
            (M : ℂ) * (L.arcCurvatureIntegral i : ℂ))) =
        (Complex.exp (Complex.I * ∑ i ∈ Finset.univ.filter
          (fun i : Fin L.numArcs ↦ i.val < j.val),
          ((L.turningAngle i : ℂ) + (L.arcCurvatureIntegral i : ℂ)))) ^ M := by
      simp_rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_add, Complex.exp_add, mul_add, Complex.exp_add, mul_pow, hM_mod,
        show Complex.I * ((M : ℂ) * (L.arcCurvatureIntegral i : ℂ)) =
          (M : ℂ) * (Complex.I * (L.arcCurvatureIntegral i : ℂ)) by ring,
        Complex.exp_nat_mul]
    rw [hprod_eq, hM_mod,
      show Complex.I * ((M : ℂ) * (Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) : ℂ)) =
        (M : ℂ) * (Complex.I * (Complex.arg (L.inUnitTangent ⟨0, L.numArcs_pos⟩) : ℂ)) by ring,
      show Complex.I * ((M : ℂ) * (arcAngleAccum L j s : ℂ)) =
        (M : ℂ) * (Complex.I * (arcAngleAccum L j s : ℂ)) by ring,
      Complex.exp_nat_mul, Complex.exp_nat_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    ring
  rw [mul_comm (smoothedLoopPhase M L s : ℂ) Complex.I, hexp_split,
    complex_prefix_tangent L j.val j.isLt, corner_exp_eq L j,
    mul_comm (L.outUnitTangent j), complex_arc_transport L j hj_le hs2]

/-- **Unconditional existence of a corner-smoothed boundary map and exact circle lift (`hinc`)**:
for any `M > 0` and any `PiecewiseC2Loop` `L`, `cornerSmoothedBoundaryMap M L` admits a continuous
circle lift `F` whose increment over `[0, 2π]` equals
`M * (smoothTangentIntegral L.nodes (piecewiseC2SmoothIntegrand L) + ∑ j, minimalTurnMod M (δ j))`.
-/
theorem exists_cornerSmoothedBoundaryLift (M : ℕ) (L : PiecewiseC2Loop) :
    ∃ F : ℝ → ℝ, (cornerSmoothedBoundaryMap M L).IsCircleLift F ∧
      F (2 * Real.pi) - F 0 =
        (M : ℝ) * (smoothTangentIntegral L.nodes (piecewiseC2SmoothIntegrand L) +
          ∑ j : Fin L.numArcs, minimalTurnMod M (L.turningAngle j)) := by
  obtain ⟨F, hF⟩ := (cornerSmoothedBoundaryMap M L).exists_isCircleLift
  refine ⟨F, hF, ?_⟩
  let g : ℝ → ℝ := fun θ ↦ F θ - smoothedLoopPhase M L (θ * L.period / (2 * Real.pi))
  have hg_cont : ContinuousOn g (Icc 0 (2 * Real.pi)) :=
    (hF.continuous.sub ((continuous_smoothedLoopPhase M L).comp
      ((continuous_id.mul continuous_const).div_const _))).continuousOn
  have hg_exp : ∀ θ ∈ Icc 0 (2 * Real.pi), Complex.exp (Complex.I * (g θ : ℂ)) = 1 := by
    intro θ hθ
    have hs : θ * L.period / (2 * Real.pi) ∈ Icc 0 L.period := by
      refine ⟨div_nonneg (mul_nonneg hθ.1 L.period_pos.le) Real.two_pi_pos.le, ?_⟩
      rw [div_le_iff₀ Real.two_pi_pos]
      calc θ * L.period ≤ (2 * Real.pi) * L.period :=
            mul_le_mul_of_nonneg_right hθ.2 L.period_pos.le
        _ = L.period * (2 * Real.pi) := mul_comm _ _
    have hθ_eq : 2 * Real.pi * (θ * L.period / (2 * Real.pi)) / L.period = θ := by
      field_simp [Real.two_pi_pos.ne', L.period_pos.ne']
    have hFθ := hF.exp_eq θ
    have hmap := cornerSmoothedBoundaryMap_exp M L hs
    rw [hθ_eq] at hmap
    have heq_exp : Circle.exp (F θ) =
        Circle.exp (smoothedLoopPhase M L (θ * L.period / (2 * Real.pi))) :=
      hFθ.trans hmap
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 heq_exp
    have hg_eq : g θ = (m : ℝ) * (2 * Real.pi) := by dsimp [g]; linarith
    rw [hg_eq, Complex.ofReal_mul, Complex.ofReal_intCast,
      show Complex.I * ((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hconst := eq_of_continuousOn_exp_I_mul_eq_one Real.two_pi_pos.le hg_cont hg_exp
  have hg2 : g (2 * Real.pi) = F (2 * Real.pi) - smoothedLoopPhase M L L.period := by
    dsimp [g]
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hg0 : g 0 = F 0 - smoothedLoopPhase M L 0 := by
    dsimp [g]; simp
  rw [hg2, hg0] at hconst
  calc F (2 * Real.pi) - F 0 = smoothedLoopPhase M L L.period - smoothedLoopPhase M L 0 := by
        linarith
    _ = (M : ℝ) * (smoothTangentIntegral L.nodes (piecewiseC2SmoothIntegrand L) +
          ∑ j : Fin L.numArcs, minimalTurnMod M (L.turningAngle j)) := by
        rw [smoothedLoopPhase_increment, smoothTangentIntegral_piecewiseC2]

/-! ### Section 3: Generalized Poincaré–Hopf Theorem on Piecewise-`C²` Planar Domains -/

/-- **Generalized Poincaré–Hopf Theorem on arbitrary piecewise-`C²` Jordan domains** (eliminating
both `hHopf` and `hinc`): for any positively oriented simple closed piecewise-`C²` loop `L`
(`L.totalTurning = 2π`) and any continuous `M`-th power field `g : ℂ → ℂ` with finite interior
zero set `Z ⊂ jordanInside (range L.curve)` matching `cornerSmoothedBoundaryMap M L` on the
boundary (in particular matching `(complexUnitDir (deriv (L.arc j) s)) ^ M` away from corners),
the interior `M`-directional index sum equals `boundaryValence + (1 / (2π)) ∫ dφ`, and adding the
corner singularity indices recovers `1`. -/
theorem generalizedPoincareHopf_piecewiseC2 {M : ℕ} (hM : 0 < M) (L : PiecewiseC2Loop)
    (hpos : IsPosJordanParam (Set.range L.curve) (piecewiseC2CircleHomeomorph L))
    (hturn : L.totalTurning = 2 * Real.pi)
    {g : ℂ → ℂ} (hg : Continuous g) {Z : Finset ℂ}
    (hZ : ∀ z ∈ filledHull (Set.range L.curve), z ∈ Z ↔ g z = 0)
    (hZin : ∀ z ∈ Z, z ∈ jordanInside (Set.range L.curve))
    (hu : ∀ w : Circle,
      (cornerSmoothedBoundaryMap M L w : ℂ) =
        (‖g (piecewiseC2CircleHomeomorph L w)‖⁻¹ : ℝ) • g (piecewiseC2CircleHomeomorph L w)) :
    (∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      boundaryValence M L.turningAngle +
        (1 / (2 * Real.pi)) * smoothTangentIntegral L.nodes (piecewiseC2SmoothIntegrand L)) ∧
    (∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) +
      ∑ j : Fin L.numArcs, (cornerSingularityMult M (L.turningAngle j) : ℝ) / (M : ℝ) = 1) := by
  obtain ⟨F, hF, hinc⟩ := exists_cornerSmoothedBoundaryLift M L
  have hHopf_raw := piecewiseC2_hopf_turning_identity L
  dsimp only at hHopf_raw
  simp only [hturn, ↓reduceIte] at hHopf_raw
  have hdeg_idx := jordanCircleDegree_eq_sum_vectorFieldIndex (isJordanCurve_piecewiseC2Loop L) hpos
    hg hZ hZin (cornerSmoothedBoundaryMap M L) hu
  have hdeg_div : ((cornerSmoothedBoundaryMap M L).circleDegree : ℝ) / (M : ℝ) =
      boundaryValence M L.turningAngle +
        (1 / (2 * Real.pi)) * smoothTangentIntegral L.nodes (piecewiseC2SmoothIntegrand L) :=
    circleDegree_div_eq_boundaryValence_add_smoothTangentIntegral hM L.nodes
      (piecewiseC2SmoothIntegrand L) L.turningAngle (cornerSmoothedBoundaryMap M L) hF hinc
  have hdecomp := boundaryValence_add_smoothTangentIntegral_eq hM L.nodes
    (piecewiseC2SmoothIntegrand L) L.turningAngle (χ := 1) hHopf_raw
  have hsum_eq : ∑ z ∈ Z, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      ((cornerSmoothedBoundaryMap M L).circleDegree : ℝ) / (M : ℝ) := by
    rw [← Finset.sum_div, ← Int.cast_sum, ← hdeg_idx]
  rw [hsum_eq, hdeg_div]
  refine ⟨rfl, ?_⟩
  linarith

/-- **Generalized Poincaré–Hopf Theorem on perforated piecewise-`C²` Jordan domains** (eliminating
both `hHopf` and `hinc`): for a positively oriented outer piecewise-`C²` loop `L_ext` enclosing
`N_int` pairwise-disjointly-filled Jordan holes `Γ_hole k` with positive parametrizations
`β_hole k` and boundary `M`-th power degree `-M * I_hole k / (2π)` (e.g. `I_hole k = -2π` for a
circular or Jordan hole with index `+1`), the interior `M`-directional index sum equals
`boundaryValence + (1 / (2π)) * I_ext + ∑ k, (1 / (2π)) * I_hole k`, and adding corner
singularity indices recovers `1 - N_int` when `L_ext.totalTurning = 2π` and `I_hole k = -2π`. -/
theorem generalizedPoincareHopf_perforated_piecewiseC2 {M N_int : ℕ} (hM : 0 < M)
    (L_ext : PiecewiseC2Loop)
    (hpos_ext : IsPosJordanParam (Set.range L_ext.curve) (piecewiseC2CircleHomeomorph L_ext))
    (hturn_ext : L_ext.totalTurning = 2 * Real.pi)
    {Γ_hole : Fin N_int → Set ℂ} (hΓ_hole : ∀ k, IsJordanCurve (Γ_hole k))
    (hencl : ∀ k, JordanStrictlyEncloses (Γ_hole k) (Set.range L_ext.curve))
    (hdisj : Pairwise fun j k ↦ Disjoint (filledHull (Γ_hole j)) (filledHull (Γ_hole k)))
    {β_hole : ∀ k, Circle ≃ₜ Γ_hole k} (hpos_hole : ∀ k, IsPosJordanParam (Γ_hole k) (β_hole k))
    (I_hole : Fin N_int → ℝ)
    {g : ℂ → ℂ} (hg : Continuous g) {Z Z_int : Finset ℂ}
    (hZ : ∀ z ∈ filledHull (Set.range L_ext.curve), z ∈ Z ↔ g z = 0)
    (hZin : ∀ z ∈ Z, z ∈ jordanInside (Set.range L_ext.curve))
    (havoid : ∀ k, ∀ z ∈ Γ_hole k, g z ≠ 0)
    (hZ_int : ∀ z, z ∈ Z_int ↔ z ∈ Z ∧ ∀ k, z ∉ filledHull (Γ_hole k))
    (hu_ext : ∀ w : Circle,
      (cornerSmoothedBoundaryMap M L_ext w : ℂ) =
        (‖g (piecewiseC2CircleHomeomorph L_ext w)‖⁻¹ : ℝ) •
          g (piecewiseC2CircleHomeomorph L_ext w))
    (u_hole : Fin N_int → C(Circle, Circle))
    (hdeg_hole : ∀ k, ((u_hole k).circleDegree : ℝ) / (M : ℝ) = -(1 / (2 * Real.pi)) * I_hole k)
    (hu_hole : ∀ (k : Fin N_int) (w : Circle),
      (u_hole k w : ℂ) = (‖g (β_hole k w)‖⁻¹ : ℝ) • g (β_hole k w)) :
    (∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      boundaryValence M L_ext.turningAngle +
        (1 / (2 * Real.pi)) *
          smoothTangentIntegral L_ext.nodes (piecewiseC2SmoothIntegrand L_ext) +
        ∑ k : Fin N_int, (1 / (2 * Real.pi)) * I_hole k) ∧
    ((∀ k, I_hole k = -(2 * Real.pi)) →
      ∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) +
        ∑ j : Fin L_ext.numArcs, (cornerSingularityMult M (L_ext.turningAngle j) : ℝ) / (M : ℝ) =
        (surfaceEulerChar 0 (1 + N_int) : ℝ)) := by
  obtain ⟨F, hF, hinc⟩ := exists_cornerSmoothedBoundaryLift M L_ext
  have hHopf_raw := piecewiseC2_hopf_turning_identity L_ext
  dsimp only at hHopf_raw
  simp only [hturn_ext, ↓reduceIte] at hHopf_raw
  have hcons := jordanDomain_circleDegree_eq_sum_interior_index_add_sum_hole
    (isJordanCurve_piecewiseC2Loop L_ext) hpos_ext hΓ_hole hencl hdisj hpos_hole hg hZ hZin havoid
    hZ_int (cornerSmoothedBoundaryMap M L_ext) hu_ext u_hole hu_hole
  have hdeg_div : ((cornerSmoothedBoundaryMap M L_ext).circleDegree : ℝ) / (M : ℝ) =
      boundaryValence M L_ext.turningAngle +
        (1 / (2 * Real.pi)) *
          smoothTangentIntegral L_ext.nodes (piecewiseC2SmoothIntegrand L_ext) :=
    circleDegree_div_eq_boundaryValence_add_smoothTangentIntegral hM L_ext.nodes
      (piecewiseC2SmoothIntegrand L_ext) L_ext.turningAngle
      (cornerSmoothedBoundaryMap M L_ext) hF hinc
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsum_eq : ∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      ((cornerSmoothedBoundaryMap M L_ext).circleDegree : ℝ) / (M : ℝ) -
        ∑ k : Fin N_int, ((u_hole k).circleDegree : ℝ) / (M : ℝ) := by
    have hconsR : ((cornerSmoothedBoundaryMap M L_ext).circleDegree : ℝ) =
        (∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ)) +
          ∑ k : Fin N_int, ((u_hole k).circleDegree : ℝ) := by exact_mod_cast hcons
    rw [← Finset.sum_div, ← Finset.sum_div]
    field_simp [hM0]
    linarith
  have hmain : ∑ z ∈ Z_int, (planarVectorFieldIndex hg z : ℝ) / (M : ℝ) =
      boundaryValence M L_ext.turningAngle +
        (1 / (2 * Real.pi)) *
          smoothTangentIntegral L_ext.nodes (piecewiseC2SmoothIntegrand L_ext) +
        ∑ k : Fin N_int, (1 / (2 * Real.pi)) * I_hole k := by
    rw [hsum_eq, hdeg_div]
    simp_rw [hdeg_hole, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  refine ⟨hmain, fun hcirc ↦ ?_⟩
  have hdecomp := boundaryValence_add_smoothTangentIntegral_eq hM L_ext.nodes
    (piecewiseC2SmoothIntegrand L_ext) L_ext.turningAngle (χ := 1) hHopf_raw
  have hhole_sum : ∑ k : Fin N_int, (1 / (2 * Real.pi)) * I_hole k = -(N_int : ℝ) := by
    simp only [hcirc, mul_neg, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
  rw [hmain, hhole_sum, surfaceEulerChar_planar]
  push_cast
  linarith

/-! ### Section 4: Concrete non-circular square `PiecewiseC2Loop` witness -/

/-- Counterclockwise unit square `[0, 1] × [0, 1]` parametrized at unit speed on `[0, 4]`. -/
def unitSquareCurve (t : ℝ) : ℂ :=
  let s := t - (⌊t / 4⌋ : ℝ) * 4
  if s ≤ 1 then (s : ℂ)
  else if s ≤ 2 then 1 + Complex.I * ((s - 1 : ℝ) : ℂ)
  else if s ≤ 3 then ((3 - s : ℝ) : ℂ) + Complex.I
  else Complex.I * ((4 - s : ℝ) : ℂ)

private lemma unitSquareCurve_periodic : Function.Periodic unitSquareCurve 4 := fun t ↦ by
  dsimp [unitSquareCurve]
  have hfl : ⌊(t + 4) / 4⌋ = ⌊t / 4⌋ + 1 := by
    rw [add_div, div_self (by norm_num : (4 : ℝ) ≠ 0), Int.floor_add_one]
  rw [hfl]
  push_cast
  ring_nf

private lemma unitSquareCurve_apply_of_mem_Ico {s : ℝ} (hs : s ∈ Ico 0 4) :
    unitSquareCurve s =
      if s ≤ 1 then (s : ℂ)
      else if s ≤ 2 then 1 + Complex.I * ((s - 1 : ℝ) : ℂ)
      else if s ≤ 3 then ((3 - s : ℝ) : ℂ) + Complex.I
      else Complex.I * ((4 - s : ℝ) : ℂ) := by
  have hfl : ⌊s / 4⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  dsimp [unitSquareCurve]; rw [hfl]; simp

private lemma continuous_unitSquareCurve : Continuous unitSquareCurve := by
  have hcont_Icc : ContinuousOn unitSquareCurve (Icc 0 4) := by
    have h01 : ContinuousOn (fun s : ℝ ↦ (s : ℂ)) (Icc 0 1) := by fun_prop
    have h12 : ContinuousOn (fun s : ℝ ↦ 1 + Complex.I * ((s - 1 : ℝ) : ℂ)) (Icc 1 2) := by
      fun_prop
    have h23 : ContinuousOn (fun s : ℝ ↦ ((3 - s : ℝ) : ℂ) + Complex.I) (Icc 2 3) := by fun_prop
    have h34 : ContinuousOn (fun s : ℝ ↦ Complex.I * ((4 - s : ℝ) : ℂ)) (Icc 3 4) := by fun_prop
    have h34' : ContinuousOn unitSquareCurve (Icc 3 4) := h34.congr fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rw [show unitSquareCurve 4 = unitSquareCurve (0 + 4) by norm_num,
          unitSquareCurve_periodic 0, unitSquareCurve_apply_of_mem_Ico ⟨le_rfl, by norm_num⟩]
        simp
      · rw [unitSquareCurve_apply_of_mem_Ico ⟨by linarith [hs.1], hlt⟩]
        have h1 : ¬ s ≤ 1 := by linarith [hs.1]
        have h2 : ¬ s ≤ 2 := by linarith [hs.1]
        by_cases h3 : s ≤ 3
        · have heq : s = 3 := le_antisymm h3 hs.1
          subst heq
          norm_num
        · simp only [h1, h2, h3, ↓reduceIte]
    have h24 : ContinuousOn unitSquareCurve (Icc 2 4) := by
      rw [← Icc_union_Icc_eq_Icc (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)]
      refine ContinuousOn.union_of_isClosed (h23.congr fun s hs ↦ ?_) h34'
        isClosed_Icc isClosed_Icc
      rw [unitSquareCurve_apply_of_mem_Ico ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      have h1 : ¬ s ≤ 1 := by linarith [hs.1]
      by_cases h2 : s ≤ 2
      · have heq : s = 2 := le_antisymm h2 hs.1
        subst heq
        norm_num
      · simp only [h1, h2, hs.2, ↓reduceIte]
    have h14 : ContinuousOn unitSquareCurve (Icc 1 4) := by
      rw [← Icc_union_Icc_eq_Icc (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)]
      refine ContinuousOn.union_of_isClosed (h12.congr fun s hs ↦ ?_) h24
        isClosed_Icc isClosed_Icc
      rw [unitSquareCurve_apply_of_mem_Ico ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      by_cases h1 : s ≤ 1
      · have heq : s = 1 := le_antisymm h1 hs.1
        subst heq
        norm_num
      · simp only [h1, hs.2, ↓reduceIte]
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 4)]
    refine ContinuousOn.union_of_isClosed (h01.congr fun s hs ↦ ?_) h14 isClosed_Icc isClosed_Icc
    rw [unitSquareCurve_apply_of_mem_Ico ⟨hs.1, by linarith [hs.2]⟩]
    simp only [hs.2, ↓reduceIte]
  have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  have hlift : Continuous (AddCircle.liftIco 4 0 unitSquareCurve) :=
    AddCircle.liftIco_zero_continuous (by simpa using (unitSquareCurve_periodic 0).symm) hcont_Icc
  have hcomp : unitSquareCurve =
      (AddCircle.liftIco 4 0 unitSquareCurve) ∘ (fun t : ℝ ↦ (t : AddCircle (4 : ℝ))) := by
    ext t
    let s := t - (⌊t / 4⌋ : ℝ) * 4
    have hs : s ∈ Ico 0 4 := periodic_sub_floor_mem (by norm_num : (0 : ℝ) < 4) t
    have hcoe : (t : AddCircle (4 : ℝ)) = (s : AddCircle (4 : ℝ)) := by
      rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem]
      change (t - (⌊t / 4⌋ : ℝ) * 4) - t ∈ AddSubgroup.zmultiples (4 : ℝ)
      refine ⟨-⌊t / 4⌋, ?_⟩
      simp [zsmul_eq_mul]
    change unitSquareCurve t = AddCircle.liftIco (4 : ℝ) 0 unitSquareCurve (t : AddCircle (4 : ℝ))
    rw [hcoe, AddCircle.liftIco_zero_coe_apply hs,
      ← periodic_sub_int_mul unitSquareCurve_periodic t]
  rw [hcomp]
  exact hlift.comp continuous_quotient_mk'

private def unitSquareArc (i : Fin 4) (t : ℝ) : ℂ :=
  match i with
  | 0 => (t : ℂ)
  | 1 => 1 + Complex.I * ((t - 1 : ℝ) : ℂ)
  | 2 => ((3 - t : ℝ) : ℂ) + Complex.I
  | 3 => Complex.I * ((4 - t : ℝ) : ℂ)

private lemma deriv_unitSquareArc (i : Fin 4) (t : ℝ) :
    deriv (unitSquareArc i) t =
      match i with
      | 0 => 1
      | 1 => Complex.I
      | 2 => -1
      | 3 => -Complex.I := by
  fin_cases i
  · exact (Complex.ofRealCLM.hasDerivAt).deriv
  · have h : HasDerivAt (fun x : ℝ ↦ 1 + Complex.I * ((x - 1 : ℝ) : ℂ)) Complex.I t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ ((x - 1 : ℝ) : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t |>.sub_const (1 : ℝ)).ofReal_comp
      convert (hasDerivAt_const t (1 : ℂ)).add ((hasDerivAt_const t Complex.I).mul h1) using 1
      ring
    exact h.deriv
  · have h : HasDerivAt (fun x : ℝ ↦ ((3 - x : ℝ) : ℂ) + Complex.I) (-1) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ ((3 - x : ℝ) : ℂ)) (-1) t := by
        simpa using ((hasDerivAt_const t (3 : ℝ)).sub (hasDerivAt_id t)).ofReal_comp
      convert h1.add (hasDerivAt_const t Complex.I) using 1
      ring
    exact h.deriv
  · have h : HasDerivAt (fun x : ℝ ↦ Complex.I * ((4 - x : ℝ) : ℂ)) (-Complex.I) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ ((4 - x : ℝ) : ℂ)) (-1) t := by
        simpa using ((hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_id t)).ofReal_comp
      convert (hasDerivAt_const t Complex.I).mul h1 using 1
      ring
    exact h.deriv

/-- Concrete counterclockwise unit-square `PiecewiseC2Loop` on `[0, 4]` with 4 straight sides and
exterior turning angles `π / 2`. -/
def unitSquarePiecewiseC2Loop : PiecewiseC2Loop where
  period := 4
  period_pos := by norm_num
  numArcs := 4
  numArcs_pos := by norm_num
  nodes := fun i ↦ (i.val : ℝ)
  nodes_zero := by simp
  nodes_last := by simp
  nodes_strictMono := fun _ _ h ↦ Nat.cast_lt.2 h
  curve := unitSquareCurve
  periodic := unitSquareCurve_periodic
  continuous := continuous_unitSquareCurve
  injOn := fun a ha b hb hab ↦ by
    rw [unitSquareCurve_apply_of_mem_Ico ha, unitSquareCurve_apply_of_mem_Ico hb] at hab
    have hre := congrArg Complex.re hab
    have him := congrArg Complex.im hab
    split_ifs at hre him <;> simp at hre him <;> linarith [ha.1, ha.2, hb.1, hb.2]
  arc := unitSquareArc
  arc_contDiff i := by
    fin_cases i
    · exact Complex.ofRealCLM.contDiff
    · exact contDiff_const.add (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)))
    · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).add contDiff_const
    · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id))
  arc_eq i t ht := by
    fin_cases i
    · have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
      rw [unitSquareCurve_apply_of_mem_Ico ⟨ht'.1, by linarith [ht'.2]⟩]
      simp only [ht'.2, ↓reduceIte]; rfl
    · have ht' : 1 ≤ t ∧ t ≤ 2 := by simpa using ht
      rw [unitSquareCurve_apply_of_mem_Ico ⟨by linarith [ht'.1], by linarith [ht'.2]⟩]
      by_cases h1 : t ≤ 1
      · have heq : t = 1 := le_antisymm h1 ht'.1; subst heq; norm_num [unitSquareArc]
      · simp only [h1, ht'.2, ↓reduceIte]; rfl
    · have ht' : 2 ≤ t ∧ t ≤ 3 := by simpa using ht
      rw [unitSquareCurve_apply_of_mem_Ico ⟨by linarith [ht'.1], by linarith [ht'.2]⟩]
      have h1 : ¬ t ≤ 1 := by linarith [ht'.1]
      by_cases h2 : t ≤ 2
      · have heq : t = 2 := le_antisymm h2 ht'.1; subst heq; norm_num [unitSquareArc]
      · simp only [h1, h2, ht'.2, ↓reduceIte]; rfl
    · have ht' : 3 ≤ t ∧ t ≤ 4 := by simpa using ht
      by_cases h4 : t = 4
      · subst h4
        rw [show unitSquareCurve 4 = unitSquareCurve (0 + 4) by norm_num,
          unitSquareCurve_periodic 0, unitSquareCurve_apply_of_mem_Ico ⟨le_rfl, by norm_num⟩]
        simp [unitSquareArc]
      · have hlt : t < 4 := lt_of_le_of_ne ht'.2 h4
        rw [unitSquareCurve_apply_of_mem_Ico ⟨by linarith [ht'.1], hlt⟩]
        have h1 : ¬ t ≤ 1 := by linarith [ht'.1]
        have h2 : ¬ t ≤ 2 := by linarith [ht'.1]
        by_cases h3 : t ≤ 3
        · have heq : t = 3 := le_antisymm h3 ht'.1; subst heq; norm_num [unitSquareArc]
        · simp only [h1, h2, h3, ↓reduceIte]; rfl
  arc_regular i t _ := by
    rw [deriv_unitSquareArc i t]
    fin_cases i <;> simp [Complex.I_ne_zero]
  turningAngle _ := Real.pi / 2
  turningAngle_mem _ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  turningAngle_noncusp i _ := by
    fin_cases i <;> simp [cyclicPrevFin_def, deriv_unitSquareArc, complexUnitDir_def]
  turningAngle_cusp i hc := by
    exfalso
    fin_cases i <;>
      simp only [cyclicPrevFin_def, Fin.isValue, ↓reduceIte, Nat.add_one_sub_one, Fin.mk_one,
        Fin.val_one, one_ne_zero, deriv_unitSquareArc, complexUnitDir_def] at hc <;>
      have hre := congrArg Complex.re hc <;>
      norm_num at hre

/-- Exact curvature, valence, and turning-angle invariants of `unitSquarePiecewiseC2Loop`. -/
theorem unitSquarePiecewiseC2Loop_invariants :
    unitSquarePiecewiseC2Loop.totalSmoothCurvature = 0 ∧
      unitSquarePiecewiseC2Loop.totalTurning = 2 * Real.pi ∧
      boundaryValence 4 unitSquarePiecewiseC2Loop.turningAngle = 0 ∧
      ∑ j : Fin unitSquarePiecewiseC2Loop.numArcs,
        cornerSingularityMult 4 (unitSquarePiecewiseC2Loop.turningAngle j) = 4 := by
  have hcurv : unitSquarePiecewiseC2Loop.totalSmoothCurvature = 0 := by
    rw [PiecewiseC2Loop.totalSmoothCurvature_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [PiecewiseC2Loop.arcCurvatureIntegral_def, TauCeti.turningIntegral_def]
    have hzero : (fun t ↦ TauCeti.angleDeriv (deriv (unitSquarePiecewiseC2Loop.arc i)) t) = 0 := by
      ext t
      have hderiv_const : deriv (unitSquarePiecewiseC2Loop.arc i) = fun _ ↦
          deriv (unitSquarePiecewiseC2Loop.arc i) 0 := by
        ext s
        change deriv (unitSquareArc ⟨i.val, i.isLt⟩) s = deriv (unitSquareArc ⟨i.val, i.isLt⟩) 0
        rw [deriv_unitSquareArc, deriv_unitSquareArc]
      rw [TauCeti.angleDeriv_apply, hderiv_const, deriv_const]
      simp
    simp_rw [hzero]
    exact intervalIntegral.integral_zero
  have htot : unitSquarePiecewiseC2Loop.totalTurning = 2 * Real.pi := by
    rw [PiecewiseC2Loop.totalTurning_def, hcurv, zero_add,
      PiecewiseC2Loop.totalExteriorTurning_def]
    change ∑ _ : Fin 4, (Real.pi / 2) = 2 * Real.pi
    simp; ring
  have hred := minimalTurnMod_eq_of_mem_Ioc (M := 4) (by norm_num)
    (show Real.pi / 2 = 0 + ((1 : ℤ) : ℝ) * (2 * Real.pi / (4 : ℕ)) by push_cast; ring)
    ⟨by linarith [Real.pi_pos], by positivity⟩
  have hval : boundaryValence 4 unitSquarePiecewiseC2Loop.turningAngle = 0 := by
    rw [boundaryValence_def]
    change (1 / (2 * Real.pi)) * ∑ _ : Fin 4, minimalTurnMod 4 (Real.pi / 2) = 0
    rw [hred.2]
    simp
  have hsing : ∑ j : Fin unitSquarePiecewiseC2Loop.numArcs,
      cornerSingularityMult 4 (unitSquarePiecewiseC2Loop.turningAngle j) = 4 := by
    change ∑ _ : Fin 4, cornerSingularityMult 4 (Real.pi / 2) = 4
    rw [hred.1]
    norm_num
  exact ⟨hcurv, htot, hval, hsing⟩

private def unitSquareAngle (s : ℝ) : ℝ :=
  if s ≤ 1 then -Real.pi / 2 + Real.arctan (2 * s - 1)
  else if s ≤ 2 then Real.arctan (2 * s - 3)
  else if s ≤ 3 then Real.pi / 2 + Real.arctan (2 * s - 5)
  else Real.pi + Real.arctan (2 * s - 7)

private lemma continuousOn_unitSquareAngle : ContinuousOn unitSquareAngle (Icc 0 4) := by
  have h01 : ContinuousOn (fun s : ℝ ↦ -Real.pi / 2 + Real.arctan (2 * s - 1)) (Icc 0 1) := by
    fun_prop
  have h12 : ContinuousOn (fun s : ℝ ↦ Real.arctan (2 * s - 3)) (Icc 1 2) := by fun_prop
  have h23 : ContinuousOn (fun s : ℝ ↦ Real.pi / 2 + Real.arctan (2 * s - 5)) (Icc 2 3) := by
    fun_prop
  have h34 : ContinuousOn (fun s : ℝ ↦ Real.pi + Real.arctan (2 * s - 7)) (Icc 3 4) := by
    fun_prop
  have h34' : ContinuousOn unitSquareAngle (Icc 3 4) := h34.congr fun s hs ↦ by
    have h1 : ¬ s ≤ 1 := by linarith [hs.1]
    have h2 : ¬ s ≤ 2 := by linarith [hs.1]
    by_cases h3 : s ≤ 3
    · have heq : s = 3 := le_antisymm h3 hs.1
      subst heq
      rw [unitSquareAngle]
      norm_num [Real.arctan_one]
      ring
    · rw [unitSquareAngle]; simp only [h1, h2, h3, ↓reduceIte]
  have h24 : ContinuousOn unitSquareAngle (Icc 2 4) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)]
    refine ContinuousOn.union_of_isClosed (h23.congr fun s hs ↦ ?_) h34' isClosed_Icc isClosed_Icc
    have h1 : ¬ s ≤ 1 := by linarith [hs.1]
    by_cases h2 : s ≤ 2
    · have heq : s = 2 := le_antisymm h2 hs.1
      subst heq
      rw [unitSquareAngle]
      norm_num [Real.arctan_one]
      ring
    · rw [unitSquareAngle]; simp only [h1, h2, hs.2, ↓reduceIte]
  have h14 : ContinuousOn unitSquareAngle (Icc 1 4) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)]
    refine ContinuousOn.union_of_isClosed (h12.congr fun s hs ↦ ?_) h24 isClosed_Icc isClosed_Icc
    by_cases h1 : s ≤ 1
    · have heq : s = 1 := le_antisymm h1 hs.1
      subst heq
      rw [unitSquareAngle]
      norm_num [Real.arctan_one]
      ring
    · rw [unitSquareAngle]; simp only [h1, hs.2, ↓reduceIte]
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 4)]
  refine ContinuousOn.union_of_isClosed (h01.congr fun s hs ↦ ?_) h14 isClosed_Icc isClosed_Icc
  rw [unitSquareAngle]; simp only [hs.2, ↓reduceIte]

private lemma unitSquareAngle_zero : unitSquareAngle 0 = -(3 * Real.pi / 4) := by
  rw [unitSquareAngle]
  norm_num [Real.arctan_one]
  ring

private lemma unitSquareAngle_four : unitSquareAngle 4 = -(3 * Real.pi / 4) + 2 * Real.pi := by
  rw [unitSquareAngle]
  norm_num [Real.arctan_one]
  ring

private lemma unitSquareAngle_exp_eq {s : ℝ} (hs : s ∈ Ico 0 4) :
    (Circle.exp (unitSquareAngle s) : ℂ) =
      (‖unitSquareCurve s - (1 / 2 + Complex.I / 2)‖⁻¹ : ℝ) •
        (unitSquareCurve s - (1 / 2 + Complex.I / 2)) := by
  have hnorm_half : ∀ a b : ℝ,
      ‖(1 / 2 : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))‖ = (1 / 2 : ℝ) * √(a ^ 2 + b ^ 2) := by
    intro a b
    have hsqrt : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ = √(a ^ 2 + b ^ 2) := by
      calc ‖(a : ℂ) + Complex.I * (b : ℂ)‖
          = √(‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = √(a ^ 2 + b ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq, mul_comm Complex.I (b : ℂ), Complex.normSq_add_mul_I]
    rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), hsqrt]
  rw [Circle.coe_exp, Complex.exp_mul_I, unitSquareCurve_apply_of_mem_Ico hs]
  split_ifs with h1 h2 h3
  · have hsum : (Real.cos (-Real.pi / 2 + Real.arctan (2 * s - 1)) : ℂ) +
        (Real.sin (-Real.pi / 2 + Real.arctan (2 * s - 1)) : ℂ) * Complex.I =
        ((Real.sin (Real.arctan (2 * s - 1)) : ℂ) -
          Complex.I * (Real.cos (Real.arctan (2 * s - 1)) : ℂ)) := by
      have hc : Real.cos (-Real.pi / 2 + Real.arctan (2 * s - 1)) =
          Real.sin (Real.arctan (2 * s - 1)) := by
        rw [add_comm, show Real.arctan (2 * s - 1) + -Real.pi / 2 =
          Real.arctan (2 * s - 1) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
      have hsi : Real.sin (-Real.pi / 2 + Real.arctan (2 * s - 1)) =
          -Real.cos (Real.arctan (2 * s - 1)) := by
        rw [add_comm, show Real.arctan (2 * s - 1) + -Real.pi / 2 =
          Real.arctan (2 * s - 1) - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
      rw [hc, hsi]; push_cast; ring
    have heq_z : (s : ℂ) - (1 / 2 + Complex.I / 2) =
        (1 / 2 : ℂ) * (((2 * s - 1 : ℝ) : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)) := by
      push_cast; ring
    have hnorm : ‖(s : ℂ) - (1 / 2 + Complex.I / 2)‖ =
        (1 / 2 : ℝ) * √(1 + (2 * s - 1) ^ 2) := by
      rw [heq_z, hnorm_half]; ring_nf
    have hpos : 0 < √(1 + (2 * s - 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [unitSquareAngle]
    simp only [h1, ↓reduceIte]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hsum, Real.sin_arctan, Real.cos_arctan,
      hnorm, heq_z, Complex.real_smul]
    apply Complex.ext
    · simp; field_simp [hpos.ne']
    · simp
  · have heq_z : 1 + Complex.I * ((s - 1 : ℝ) : ℂ) - (1 / 2 + Complex.I / 2) =
        (1 / 2 : ℂ) * (((1 : ℝ) : ℂ) + Complex.I * ((2 * s - 3 : ℝ) : ℂ)) := by
      push_cast; ring
    have hnorm : ‖1 + Complex.I * ((s - 1 : ℝ) : ℂ) - (1 / 2 + Complex.I / 2)‖ =
        (1 / 2 : ℝ) * √(1 + (2 * s - 3) ^ 2) := by
      rw [heq_z, hnorm_half]; ring_nf
    have hpos : 0 < √(1 + (2 * s - 3) ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [unitSquareAngle]
    simp only [h1, h2, ↓reduceIte]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan,
      hnorm, heq_z, Complex.real_smul]
    apply Complex.ext
    · simp
    · simp; field_simp [hpos.ne']
  · have hsum : (Real.cos (Real.pi / 2 + Real.arctan (2 * s - 5)) : ℂ) +
        (Real.sin (Real.pi / 2 + Real.arctan (2 * s - 5)) : ℂ) * Complex.I =
        (-(Real.sin (Real.arctan (2 * s - 5)) : ℂ) +
          Complex.I * (Real.cos (Real.arctan (2 * s - 5)) : ℂ)) := by
      simp only [add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      push_cast; ring
    have heq_z : ((3 - s : ℝ) : ℂ) + Complex.I - (1 / 2 + Complex.I / 2) =
        (1 / 2 : ℂ) * ((-(2 * s - 5) : ℝ) + Complex.I * ((1 : ℝ) : ℂ)) := by
      push_cast; ring
    have hnorm : ‖((3 - s : ℝ) : ℂ) + Complex.I - (1 / 2 + Complex.I / 2)‖ =
        (1 / 2 : ℝ) * √(1 + (2 * s - 5) ^ 2) := by
      rw [heq_z, hnorm_half]; ring_nf
    have hpos : 0 < √(1 + (2 * s - 5) ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [unitSquareAngle]
    simp only [h1, h2, h3, ↓reduceIte]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hsum, Real.cos_arctan, Real.sin_arctan,
      hnorm, heq_z, Complex.real_smul]
    apply Complex.ext
    · simp; field_simp [hpos.ne']; ring
    · simp
  · have hsum : (Real.cos (Real.pi + Real.arctan (2 * s - 7)) : ℂ) +
        (Real.sin (Real.pi + Real.arctan (2 * s - 7)) : ℂ) * Complex.I =
        (-(Real.cos (Real.arctan (2 * s - 7)) : ℂ) -
          Complex.I * (Real.sin (Real.arctan (2 * s - 7)) : ℂ)) := by
      simp only [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi]
      push_cast; ring
    have heq_z : Complex.I * ((4 - s : ℝ) : ℂ) - (1 / 2 + Complex.I / 2) =
        (1 / 2 : ℂ) * (((-1 : ℝ) : ℂ) + Complex.I * ((-(2 * s - 7) : ℝ) : ℂ)) := by
      push_cast; ring
    have hnorm : ‖Complex.I * ((4 - s : ℝ) : ℂ) - (1 / 2 + Complex.I / 2)‖ =
        (1 / 2 : ℝ) * √(1 + (2 * s - 7) ^ 2) := by
      rw [heq_z, hnorm_half]; ring_nf
    have hpos : 0 < √(1 + (2 * s - 7) ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [unitSquareAngle]
    simp only [h1, h2, h3, ↓reduceIte]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hsum, Real.cos_arctan, Real.sin_arctan,
      hnorm, heq_z, Complex.real_smul]
    apply Complex.ext
    · simp
    · simp; field_simp [hpos.ne']; ring

/-- **Positively oriented square-domain witness**: the counterclockwise unit square
`unitSquarePiecewiseC2Loop` satisfies `IsPosJordanParam` relative to `z₀ = 1/2 + I/2`, and
hence unconditionally instantiates `generalizedPoincareHopf_piecewiseC2` without circular-domain
or `hHopf`/`hinc` assumptions. -/
theorem unitSquarePiecewiseC2Loop_posParam :
    IsPosJordanParam (Set.range unitSquarePiecewiseC2Loop.curve)
      (piecewiseC2CircleHomeomorph unitSquarePiecewiseC2Loop) := by
  let L := unitSquarePiecewiseC2Loop
  let β := piecewiseC2CircleHomeomorph L
  let Γ := Set.range L.curve
  have hΓ : IsJordanCurve Γ := isJordanCurve_piecewiseC2Loop L
  let z₀ : ℂ := 1 / 2 + Complex.I / 2
  have hz₀_not : z₀ ∉ Γ := by
    rw [show Γ = L.curve '' Ico 0 L.period from piecewiseC2Loop_range_eq_image_Ico L]
    rintro ⟨s, hs, hsq⟩
    change unitSquareCurve s = z₀ at hsq
    rw [unitSquareCurve_apply_of_mem_Ico hs] at hsq
    have hre := congrArg Complex.re hsq
    have him := congrArg Complex.im hsq
    split_ifs at hre him <;> simp [z₀] at hre him
  have hΓ_sub : Γ ⊆ closedBall (0 : ℂ) 2 := by
    rw [show Γ = L.curve '' Ico 0 L.period from piecewiseC2Loop_range_eq_image_Ico L]
    rintro z ⟨s, hs, rfl⟩
    rw [mem_closedBall_zero_iff]
    change ‖unitSquareCurve s‖ ≤ 2
    rw [unitSquareCurve_apply_of_mem_Ico hs]
    have hs4 : 0 ≤ s ∧ s < 4 := hs
    split_ifs with h1 h2 h3
    · rw [Complex.norm_real, Real.norm_of_nonneg hs4.1]; linarith
    · calc ‖1 + Complex.I * ((s - 1 : ℝ) : ℂ)‖ ≤
          ‖(1 : ℂ)‖ + ‖Complex.I * ((s - 1 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = 1 + |s - 1| := by
          rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    · calc ‖((3 - s : ℝ) : ℂ) + Complex.I‖ ≤ ‖((3 - s : ℝ) : ℂ)‖ + ‖Complex.I‖ :=
          norm_add_le _ _
        _ = |3 - s| + 1 := by rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
        _ ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    · have hnorm_eq : ‖Complex.I * ((4 - s : ℝ) : ℂ)‖ = |4 - s| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq, abs_of_nonneg (by linarith [hs4.2])]; linarith
  have h3_out : (3 : ℂ) ∈ jordanOutside Γ := by
    rw [mem_jordanOutside_iff]
    intro h3in
    have hfh : filledHull Γ ⊆ closedBall (0 : ℂ) 2 := by
      have hsph : Γ ⊆ filledHull (Metric.sphere (0 : ℂ) 2) := by
        rwa [TauCeti.filledHull_sphere (0 : ℂ) (by norm_num)]
      have h1 := TauCeti.subset_filledHull_iff.1 hsph
      rwa [TauCeti.filledHull_sphere (0 : ℂ) (by norm_num)] at h1
    have h3ball := hfh h3in
    rw [mem_closedBall_zero_iff] at h3ball
    norm_num at h3ball
  have h3_not : (3 : ℂ) ∉ Γ := jordanOutside_subset_compl Γ h3_out
  have hz₀_in : z₀ ∈ jordanInside Γ := by
    have hsep : JordanSeparates Γ z₀ 3 := by
      rw [hΓ.jordanSeparates_iff_forall_path_inter_nonempty hz₀_not h3_not]
      intro γ
      let g : ℝ → ℂ := fun t ↦ γ (Set.projIcc 0 1 zero_le_one t)
      have hg_cont : Continuous g := γ.continuous.comp continuous_projIcc
      let f : ℝ → ℝ := fun t ↦ max |(g t).re - 1 / 2| |(g t).im - 1 / 2|
      have hf_cont : Continuous f :=
        (((Complex.continuous_re.comp hg_cont).sub continuous_const).abs).max
          (((Complex.continuous_im.comp hg_cont).sub continuous_const).abs)
      have hf0 : f 0 = 0 := by
        have hg0 : g 0 = z₀ := by
          dsimp [g]; rw [Set.projIcc_left]; exact γ.source
        simp [f, hg0, z₀]
      have hf1 : 1 / 2 ≤ f 1 := by
        have hg1 : g 1 = 3 := by
          dsimp [g]; rw [Set.projIcc_right]; exact γ.target
        have hle : |(g 1).re - 1 / 2| ≤ f 1 := le_max_left _ _
        rw [hg1] at hle
        simp at hle
        linarith
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf_cont.continuousOn
        ⟨by linarith, hf1⟩
      let tI : unitInterval := ⟨t, ht⟩
      have hgt : g t = γ tI := by
        dsimp [g]; congr 1; exact Set.projIcc_of_mem zero_le_one ht
      refine ⟨γ tI, Set.mem_inter ⟨tI, rfl⟩ ?_⟩
      let x := (γ tI).re
      let y := (γ tI).im
      have hx_le : |x - 1 / 2| ≤ 1 / 2 := by
        have : |(g t).re - 1 / 2| ≤ f t := le_max_left _ _
        rw [hgt] at this; linarith
      have hy_le : |y - 1 / 2| ≤ 1 / 2 := by
        have : |(g t).im - 1 / 2| ≤ f t := le_max_right _ _
        rw [hgt] at this; linarith
      have hx01 : 0 ≤ x ∧ x ≤ 1 := by
        have := abs_le.1 hx_le; constructor <;> linarith
      have hy01 : 0 ≤ y ∧ y ≤ 1 := by
        have := abs_le.1 hy_le; constructor <;> linarith
      have hmax : |x - 1 / 2| = 1 / 2 ∨ |y - 1 / 2| = 1 / 2 := by
        rcases max_choice |(g t).re - 1 / 2| |(g t).im - 1 / 2| with h | h
        · left; dsimp [x, f] at hft ⊢; rw [← hgt]; exact h.symm.trans hft
        · right; dsimp [y, f] at hft ⊢; rw [← hgt]; exact h.symm.trans hft
      have hxy_z : (x : ℂ) + Complex.I * (y : ℂ) = γ tI := by
        rw [mul_comm Complex.I]; exact Complex.re_add_im (γ tI)
      rcases hmax with hx_eq | hy_eq
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hx_eq with hx1 | hx0
        · have hx_val : x = 1 := by linarith
          refine ⟨1 + y, ?_⟩
          rcases eq_or_lt_of_le hy01.2 with hy1 | hylt
          · change unitSquareCurve (1 + y) = γ tI
            rw [hy1, show (1 + 1 : ℝ) = 2 by norm_num,
              unitSquareCurve_apply_of_mem_Ico ⟨by norm_num, by norm_num⟩]
            simp [← hxy_z, hx_val, hy1]; norm_num
          · change unitSquareCurve (1 + y) = γ tI
            rw [unitSquareCurve_apply_of_mem_Ico ⟨by linarith [hy01.1], by linarith⟩]
            by_cases hy0 : y = 0
            · simp [← hxy_z, hx_val, hy0]
            · have hn1 : ¬ 1 + y ≤ 1 := by linarith [lt_of_le_of_ne hy01.1 (Ne.symm hy0)]
              have hle2 : 1 + y ≤ 2 := by linarith [hy01.2]
              simp only [hn1, hle2, ↓reduceIte]
              rw [← hxy_z, hx_val]; push_cast; ring
        · have hx_val : x = 0 := by linarith
          by_cases hy0 : y = 0
          · refine ⟨0, ?_⟩
            change unitSquareCurve 0 = γ tI
            rw [unitSquareCurve_apply_of_mem_Ico ⟨le_rfl, by norm_num⟩]
            simp [← hxy_z, hx_val, hy0]
          · refine ⟨4 - y, ?_⟩
            change unitSquareCurve (4 - y) = γ tI
            have hypos : 0 < y := lt_of_le_of_ne hy01.1 (Ne.symm hy0)
            rw [unitSquareCurve_apply_of_mem_Ico ⟨by linarith [hy01.2], by linarith⟩]
            have hn1 : ¬ 4 - y ≤ 1 := by linarith [hy01.2]
            have hn2 : ¬ 4 - y ≤ 2 := by linarith [hy01.2]
            by_cases hy1 : y = 1
            · simp [← hxy_z, hx_val, hy1]; norm_num
            · have hn3 : ¬ 4 - y ≤ 3 := by linarith [lt_of_le_of_ne hy01.2 hy1]
              simp only [hn1, hn2, hn3, ↓reduceIte]
              rw [← hxy_z, hx_val]; push_cast; ring
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hy_eq with hy1 | hy0
        · have hy_val : y = 1 := by linarith
          refine ⟨3 - x, ?_⟩
          change unitSquareCurve (3 - x) = γ tI
          rw [unitSquareCurve_apply_of_mem_Ico ⟨by linarith [hx01.2], by linarith [hx01.1]⟩]
          have hn1 : ¬ 3 - x ≤ 1 := by linarith [hx01.2]
          by_cases hx1 : x = 1
          · simp [← hxy_z, hy_val, hx1]; norm_num
          · have hn2 : ¬ 3 - x ≤ 2 := by linarith [lt_of_le_of_ne hx01.2 hx1]
            have hle3 : 3 - x ≤ 3 := by linarith [hx01.1]
            simp only [hn1, hn2, hle3, ↓reduceIte]
            rw [← hxy_z, hy_val]; push_cast; ring
        · have hy_val : y = 0 := by linarith
          refine ⟨x, ?_⟩
          change unitSquareCurve x = γ tI
          rw [unitSquareCurve_apply_of_mem_Ico ⟨hx01.1, by linarith [hx01.2]⟩]
          simp only [hx01.2, ↓reduceIte]
          rw [← hxy_z, hy_val]; simp
    rcases jordanSeparates_iff.1 hsep with ⟨hz, _⟩ | ⟨_, h3in⟩
    · exact hz
    · exact absurd h3in ((disjoint_jordanInside_jordanOutside Γ).notMem_of_mem_right h3_out)
  let u0 : C(Circle, Circle) :=
    ⟨fun w ↦ unitCircleOfNeZero ((β w : ℂ) - z₀) (sub_ne_zero.2 fun h ↦
        hz₀_not (by have hw : (β w : ℂ) = z₀ := h; exact hw ▸ (β w).2)),
      continuous_unitCircleOfNeZero
        ((continuous_subtype_val.comp β.continuous).sub continuous_const)
        (fun w h ↦ hz₀_not (by
          have heq : (β w : ℂ) = z₀ := sub_eq_zero.1 h
          exact heq ▸ (β w).2))⟩
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let φ : ℝ → ℝ := fun t ↦ unitSquareAngle (2 * t / Real.pi) - t
  have hφ_per : φ 0 = φ (2 * Real.pi) := by
    dsimp [φ]
    rw [mul_zero, zero_div, show 2 * (2 * Real.pi) / Real.pi = 4 by
        field_simp [Real.pi_ne_zero]; ring,
      unitSquareAngle_zero, unitSquareAngle_four]
    ring
  have hφ_cont : ContinuousOn φ (Icc 0 (2 * Real.pi)) := by
    have hmap : ContinuousOn (fun t : ℝ ↦ 2 * t / Real.pi) (Icc 0 (2 * Real.pi)) := by fun_prop
    have hsub : MapsTo (fun t : ℝ ↦ 2 * t / Real.pi) (Icc 0 (2 * Real.pi)) (Icc 0 4) := by
      intro t ht
      refine ⟨div_nonneg (mul_nonneg (by norm_num) ht.1) Real.pi_pos.le, ?_⟩
      rw [div_le_iff₀ Real.pi_pos]
      linarith [ht.2]
    exact (continuousOn_unitSquareAngle.comp hmap hsub).sub continuousOn_id
  let F : ℝ → ℝ := fun θ ↦
    θ + AddCircle.liftIco (2 * Real.pi) 0 φ (θ : AddCircle (2 * Real.pi))
  have hF_lift : u0.IsCircleLift F := by
    rw [ContinuousMap.isCircleLift_iff]
    refine ⟨continuous_id.add
      ((AddCircle.liftIco_zero_continuous hφ_per hφ_cont).comp continuous_quotient_mk'), ?_⟩
    intro θ
    let t := θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
    have ht : t ∈ Ico 0 (2 * Real.pi) := periodic_sub_floor_mem Real.two_pi_pos θ
    have hcoe_t : (θ : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) := by
      rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem]
      change (θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)) - θ ∈
        AddSubgroup.zmultiples (2 * Real.pi)
      refine ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
      simp [zsmul_eq_mul]
    have hFt : F θ = unitSquareAngle (2 * t / Real.pi) +
        (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
      dsimp [F]
      rw [hcoe_t, AddCircle.liftIco_zero_coe_apply ht]
      dsimp [φ, t]
      ring
    have hFexp : Circle.exp (F θ) = Circle.exp (unitSquareAngle (2 * t / Real.pi)) := by
      rw [hFt, Circle.exp_eq_exp]
      exact ⟨⌊θ / (2 * Real.pi)⌋, by ring⟩
    have hθexp : Circle.exp θ = Circle.exp t := by
      rw [Circle.exp_eq_exp]
      exact ⟨⌊θ / (2 * Real.pi)⌋, by dsimp [t]; ring⟩
    have hs_mem : 2 * t / Real.pi ∈ Ico 0 4 := by
      refine ⟨div_nonneg (mul_nonneg (by norm_num) ht.1) Real.pi_pos.le, ?_⟩
      rw [div_lt_iff₀ Real.pi_pos]
      linarith [ht.2]
    have ht_eq : 2 * Real.pi * (2 * t / Real.pi) / L.period = t := by
      change 2 * Real.pi * (2 * t / Real.pi) / 4 = t
      field_simp [Real.pi_ne_zero]; ring
    have hβt : (β (Circle.exp t) : ℂ) = L.curve (2 * t / Real.pi) := by
      conv_lhs => rw [← ht_eq]
      exact piecewiseC2CircleHomeomorph_exp L ⟨hs_mem.1, hs_mem.2.le⟩
    apply Circle.coe_injective
    rw [hFexp, hθexp]
    change (Circle.exp (unitSquareAngle (2 * t / Real.pi)) : ℂ) =
      (unitCircleOfNeZero ((β (Circle.exp t) : ℂ) - z₀) _ : ℂ)
    rw [coe_unitCircleOfNeZero, hβt]
    exact unitSquareAngle_exp_eq hs_mem
  have hF_inc : F (2 * Real.pi) - F 0 = (1 : ℤ) * (2 * Real.pi) := by
    dsimp [F]
    have hcoe : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (0 : AddCircle (2 * Real.pi)) := by
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨1, by simp⟩
    rw [hcoe]
    ring
  have hdeg : u0.circleDegree = 1 := by
    have h0 := hF_lift.add_two_pi 0
    rw [zero_add] at h0
    have hreal : ((u0.circleDegree : ℤ) : ℝ) * (2 * Real.pi) = ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
      linarith
    exact Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' hreal)
  exact (isPosJordanParam_def _ _).2 ⟨z₀, hz₀_in, u0, fun _ ↦ coe_unitCircleOfNeZero _ _, hdeg⟩

end Papers.arxiv_2010_16381

end
