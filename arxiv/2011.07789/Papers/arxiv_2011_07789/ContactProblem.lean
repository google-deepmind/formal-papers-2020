module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-hua Weng, Tao Chen, Nan-jing Huang,
   Donal O'Regan, "A new class of fractional impulsive differential hemivariational inequalities
   with an application", arXiv:2011.07789v1, https://arxiv.org/abs/2011.07789. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.KornClampedProof
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
public import PaperLib.Analysis.Variational.ClarkeIntegral.Contact
public import PaperLib.Analysis.Variational.Hemivariational.ContactElasticity
public import Papers.arxiv_2011_07789.Defs

import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Variational.Hemivariational.ContactTraceCompactness
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Frictional Contact Problem Formulations, Boundary Traces, and Green's Formula

This module formalizes the geometric setting, function spaces, boundary trace operators,
elasticity and contact energy functionals, classical problem (Problem 5.1),
variational-hemivariational formulation (Problem 5.2), and abstract operator
formulation (Problem 5.3) of Section 5 (lines 653–810) of
Weng–Chen–Huang–O'Regan (`arXiv:2011.07789v1`), under standard Lean axioms.

## Main declarations

* Function spaces & boundary partitions: `Papers.«arxiv-2011.07789».VolumeL2Vec`,
  `Papers.«arxiv-2011.07789».BoundaryL2Vec`, `Papers.«arxiv-2011.07789».ContactDisplacementSpace`,
  `Papers.«arxiv-2011.07789».IsContactBoundaryPartition`, `Papers.«arxiv-2011.07789».SymmMatrix`,
  `Papers.«arxiv-2011.07789».StrainL2Space`.
* Trace operators, `L²` vector identification, compactness, and non-surjectivity:
  `Papers.«arxiv-2011.07789».contactTraceL`,
  `Papers.«arxiv-2011.07789».tractionTraceL`,
  `Papers.«arxiv-2011.07789».boundaryL2VecEquivLp`,
  `Papers.«arxiv-2011.07789».contactTraceLpL`,
  `Papers.«arxiv-2011.07789».isCompactOperator_frontierTraceEuclidL`,
  `Papers.«arxiv-2011.07789».isCompactOperator_contactTrace`,
  `Papers.«arxiv-2011.07789».isCompactOperator_contactTraceLpL`,
  `Papers.«arxiv-2011.07789».not_surjective_contactTrace`,
  `Papers.«arxiv-2011.07789».not_surjective_contactTraceLpL`.
* Elasticity, load, and contact potential operators:
  `Papers.«arxiv-2011.07789».contactStrainL`,
  `Papers.«arxiv-2011.07789».pointwiseStrain`,
  `Papers.«arxiv-2011.07789».elasticForm`,
  `Papers.«arxiv-2011.07789».contactLoadOp`,
  `Papers.«arxiv-2011.07789».contactPotentialJ`.
* Contact problem formulations and equivalences (Problems 5.1, 5.2, and 5.3):
  `Papers.«arxiv-2011.07789».IsStrongContactSolution`,
  `Papers.«arxiv-2011.07789».IsVariationalContactSolution`,
  `Papers.«arxiv-2011.07789».strongContactSolution_to_variational`,
  `Papers.«arxiv-2011.07789».IsAbstractContactSolution`,
  `Papers.«arxiv-2011.07789».isVariationalContactSolution_iff_isAbstractContactSolution`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set PaperLib.Variational.Hemivariational TauCeti
  TauCeti.PDE TopologicalSpace Topology VariationalAnalysis
open scoped Distributions ENNReal InnerProductSpace NNReal TestFunction

namespace Papers.arxiv_2011_07789

/-! ### 1. Contact Spaces, Boundary Partitions, and Compact Trace Operators -/

section ContactSpaces

variable {d : ℕ}

/-- Vector-valued `L²(Ω; ℝ^d)` space on an open domain `Ω ⊆ ℝ^d`. -/
abbrev VolumeL2Vec (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- Vector-valued `L²(Γ; ℝ^d)` boundary space with respect to `(d - 1)`-dimensional Euclidean
surface measure restricted to `Γ ⊆ ∂Ω`. -/
abbrev BoundaryL2Vec (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦
    Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ))

/-- Admissible contact displacement space `𝒱 = {v ∈ H¹(Ω; ℝ^d) | v = 0 on Σ₁}`
equipped with the symmetric strain inner product `(u, v)_𝒱 = (ε(u), ε(v))_ℋ` and norm
`‖u‖_𝒱 = ‖ε(u)‖_{L²(Ω)}` (Section 5, lines 695–698). -/
def ContactDisplacementSpace (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) : Type _ :=
  ClampedStrainSpace hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    NormedAddCommGroup
      (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :=
  inferInstanceAs
    (NormedAddCommGroup (ClampedStrainSpace hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos))

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    InnerProductSpace ℝ
      (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :=
  inferInstanceAs
    (InnerProductSpace ℝ (ClampedStrainSpace hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos))

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    CompleteSpace
      (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :=
  inferInstanceAs
    (CompleteSpace (ClampedStrainSpace hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos))

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    TopologicalSpace.SeparableSpace
      (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) := by
  have : SecondCountableTopology ↥(TauCeti.W1p volume Ω 2) :=
    TauCeti.W1p.secondCountableTopology (by norm_num)
  have : SecondCountableTopology (SobolevH1Vec Ω) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d ↦ ↥(TauCeti.W1p volume Ω 2))).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology ↥(MixedDirichletH1Vec hd hΩ S₁) :=
    Subtype.secondCountableTopology (MixedDirichletH1Vec hd hΩ S₁ : Set (SobolevH1Vec Ω))
  have : SecondCountableTopology
      (ClampedStrainSpace hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos) :=
    (clampedStrainEquiv hd hΩ hconn hS₁_meas hS₁_sub
      hS₁_pos).toHomeomorph.secondCountableTopology
  exact inferInstanceAs
    (TopologicalSpace.SeparableSpace (ClampedStrainSpace hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos))

/-- Topological linear equivalence `ContactDisplacementSpace ≃L[ℝ] MixedDirichletH1Vec`. -/
def ContactDisplacementSpace.toMixedDirichletEquiv (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos ≃L[ℝ]
      MixedDirichletH1Vec hd hΩ S₁ :=
  clampedStrainEquiv hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos

/-- Canonical embedding of `ContactDisplacementSpace` into `MixedDirichletH1Vec`. -/
def ContactDisplacementSpace.toMixedDirichletL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →L[ℝ]
      MixedDirichletH1Vec hd hΩ S₁ :=
  (clampedStrainEquiv hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos).toContinuousLinearMap

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    CoeOut (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)
      (MixedDirichletH1Vec hd hΩ S₁) where
  coe u := ContactDisplacementSpace.toMixedDirichletL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u

instance (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    CoeOut (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)
      (SobolevH1Vec Ω) where
  coe u := ((ContactDisplacementSpace.toMixedDirichletL hd hΩ hconn S₁ hS₁_meas hS₁_sub
    hS₁_pos u : MixedDirichletH1Vec hd hΩ S₁) : SobolevH1Vec Ω)

/-- Three-way measurable disjoint boundary partition `∂Ω = Σ₁ ∪ Σ₂ ∪ Σ₃` with `σ_∂(Σ₁) > 0`
(Section 5, line 657). -/
def IsContactBoundaryPartition (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet S₁ ∧ MeasurableSet S₂ ∧ MeasurableSet S₃ ∧
  Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
  S₁ ∪ S₂ ∪ S₃ = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
  0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁

/-- Definitional characterization of `IsContactBoundaryPartition`. -/
@[simp] theorem isContactBoundaryPartition_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    IsContactBoundaryPartition Ω S₁ S₂ S₃ ↔
      MeasurableSet S₁ ∧ MeasurableSet S₂ ∧ MeasurableSet S₃ ∧
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      S₁ ∪ S₂ ∪ S₃ = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁ :=
  Iff.rfl

/-- Measurability of the clamped part `Σ₁` in `IsContactBoundaryPartition`. -/
theorem IsContactBoundaryPartition.clampedMeasurable {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))} (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃) :
    MeasurableSet S₁ :=
  hpart.1

/-- Boundary inclusion `Σ₁ ⊆ ∂Ω` in `IsContactBoundaryPartition`. -/
theorem IsContactBoundaryPartition.clampedSubset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))} (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃) :
    S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  rw [← hpart.2.2.2.2.2.2.1]
  exact Or.inl (Or.inl hx)

/-- Positive surface measure `0 < σ_∂(Σ₁)` in `IsContactBoundaryPartition`. -/
theorem IsContactBoundaryPartition.clampedMeasurePos {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))} (hpart : IsContactBoundaryPartition Ω S₁ S₂ S₃) :
    0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁ :=
  hpart.2.2.2.2.2.2.2

/-- Contact boundary trace operator `γ : 𝒱 →L[ℝ] L²(Σ₃; ℝ^d)` (Eq. (30)). -/
def contactTraceL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁)
    (S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) :=
  ((vecPartialBoundaryTraceL hd hΩ S₃).comp (mixedDirichletSubmodule hd hΩ S₁).subtypeL).comp
    (ContactDisplacementSpace.toMixedDirichletL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)

/-- Componentwise evaluation of `contactTraceL`. -/
@[simp] theorem contactTraceL_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) (i : Fin d) :
    contactTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ u i =
      partialBoundaryTraceL hd hΩ S₃ ((u : SobolevH1Vec Ω) i) :=
  vecPartialBoundaryTraceL_apply hd hΩ S₃ _ i

/-- Neumann traction boundary trace operator `γ_{Σ₂} : 𝒱 →L[ℝ] L²(Σ₂; ℝ^d)`. -/
def tractionTraceL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁)
    (S₂ : Set (EuclideanSpace ℝ (Fin d))) :
    ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₂)) :=
  ((vecPartialBoundaryTraceL hd hΩ S₂).comp (mixedDirichletSubmodule hd hΩ S₁).subtypeL).comp
    (ContactDisplacementSpace.toMixedDirichletL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)

/-- Componentwise evaluation of `tractionTraceL`. -/
@[simp] theorem tractionTraceL_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) (i : Fin d) :
    tractionTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ u i =
      partialBoundaryTraceL hd hΩ S₂ ((u : SobolevH1Vec Ω) i) :=
  vecPartialBoundaryTraceL_apply hd hΩ S₂ _ i

/-- Volume evaluation map `𝒱 →L[ℝ] L²(Ω; ℝ^d)`. -/
def contactValueL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →L[ℝ] VolumeL2Vec Ω :=
  ((sobolevH1VecValueL (Ω := Ω)).comp (mixedDirichletSubmodule hd hΩ S₁).subtypeL).comp
    (ContactDisplacementSpace.toMixedDirichletL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)

/-- Componentwise evaluation of `contactValueL`. -/
@[simp] theorem contactValueL_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) (i : Fin d) :
    contactValueL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i =
      W1p.value ((u : SobolevH1Vec Ω) i) :=
  sobolevH1VecValueL_apply _ i

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Canonical linear isometric equivalence identifying `BoundaryL2Vec Ω Γ`
(`PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (σ_∂ ⌞ Γ))`) with `Lp (EuclideanSpace ℝ (Fin d)) 2 (σ_∂ ⌞ Γ)`. -/
def boundaryL2VecEquivLp (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    BoundaryL2Vec Ω Γ ≃ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) :=
  piLpEuclidLpEquiv ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ)

/-- Almost-everywhere component formula for `boundaryL2VecEquivLp`. -/
theorem boundaryL2VecEquivLp_ae (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (w : BoundaryL2Vec Ω Γ) :
    (boundaryL2VecEquivLp Ω Γ w :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ (w i : EuclideanSpace ℝ (Fin d) → ℝ) x) :=
  piLpEuclidLpEquiv_apply_ae w

/-- Contact trace operator valued directly in `Lp (EuclideanSpace ℝ (Fin d)) 2 (σ_∂ ⌞ Σ₃)`. -/
def contactTraceLpL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁)
    (S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) :=
  (boundaryL2VecEquivLp Ω S₃).toLinearIsometry.toContinuousLinearMap.comp
    (contactTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃)

/-- **Compactness of the scalar Euclidean frontier trace** `frontierTraceEuclidL` on bounded
Lipschitz domains. -/
theorem isCompactOperator_frontierTraceEuclidL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (frontierTraceEuclidL hd hΩ) :=
  PaperLib.Variational.Hemivariational.isCompactOperator_frontierTraceEuclidL hd hΩ

/-- **Compactness of the contact boundary trace** `contactTraceL : 𝒱 →L[ℝ] L²(Σ₃; ℝ^d)`
(Section 5, line 820). -/
theorem isCompactOperator_contactTrace (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁)
    (S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (contactTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃) :=
  ((isCompactOperator_vecPartialBoundaryTraceL hd hΩ S₃).comp_clm
    (mixedDirichletSubmodule hd hΩ S₁).subtypeL).comp_clm
    (ContactDisplacementSpace.toMixedDirichletL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)

/-- Compactness of `contactTraceLpL : 𝒱 →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (σ_∂ ⌞ Σ₃)`. -/
theorem isCompactOperator_contactTraceLpL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁)
    (S₃ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃) := by
  rw [contactTraceLpL]
  exact (isCompactOperator_contactTrace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃).clm_comp
    (boundaryL2VecEquivLp Ω S₃).toLinearIsometry.toContinuousLinearMap

/-- **Non-surjectivity of the contact trace operator** whenever `L²(Σ₃; ℝ^d)` is
infinite-dimensional (supporting `README.md#formalization-notes` on Section 3 `(HN)` and Section 5
line 820). -/
theorem not_surjective_contactTrace (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁)
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (hinf : ¬ FiniteDimensional ℝ (BoundaryL2Vec Ω S₃)) :
    ¬ Function.Surjective (contactTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃) :=
  not_surjective_of_isCompactOperator_of_infiniteDimensional hinf
    (isCompactOperator_contactTrace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃)

/-- Non-surjectivity of `contactTraceLpL` when `Lp (EuclideanSpace ℝ (Fin d)) 2 (σ_∂ ⌞ Σ₃)` is
infinite-dimensional. -/
theorem not_surjective_contactTraceLpL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁)
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (hinf : ¬ FiniteDimensional ℝ
      (Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))) :
    ¬ Function.Surjective (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃) :=
  not_surjective_of_isCompactOperator_of_infiniteDimensional hinf
    (isCompactOperator_contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃)

end ContactSpaces

/-! ### 2. Symmetric Strain, Elasticity Pairing, and Contact Potential Functional -/

section ElasticAndContactForms

variable {d : ℕ}

/-- Space `𝕊^d` of `d × d` real symmetric matrices equipped with the Frobenius inner product
`⟪ξ, ζ⟫ = ∑_{i,j} ξ_{ij} ζ_{ij}` (Section 5, line 660). -/
def SymmMatrix (d : ℕ) :
    Submodule ℝ (PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ))) where
  carrier := {ξ | ∀ i j : Fin d, ξ i j = ξ j i}
  add_mem' ha hb i j := by simp [ha i j, hb i j]
  zero_mem' i j := by simp
  smul_mem' c {x} hx i j := by simp [hx i j]

/-- Frobenius inner product formula on `SymmMatrix d`. -/
theorem inner_symmMatrix_eq (ξ ζ : SymmMatrix d) :
    ⟪ξ, ζ⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d, (ξ.1 i) j * (ζ.1 i) j := by
  change ⟪(ξ : PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ))),
    (ζ : PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦ ℝ)))⟫_ℝ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Squared Frobenius norm on `SymmMatrix d`. -/
theorem norm_symmMatrix_sq (ξ : SymmMatrix d) :
    ‖ξ‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ((ξ.1 i) j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_symmMatrix_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Space `ℋ` of `L²(Ω; ℝ^{d×d})` symmetric-strain tensor fields (Eq. (32)). -/
abbrev StrainL2Space (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))

/-- Linearized symmetric strain operator `ε : 𝒱 →L[ℝ] ℋ` restricted to `𝒱`. -/
def contactStrainL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →L[ℝ] StrainL2Space Ω :=
  ((sobolevSymmStrainL (Ω := Ω)).comp (mixedDirichletSubmodule hd hΩ S₁).subtypeL).comp
    (ContactDisplacementSpace.toMixedDirichletL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)

/-- Strain compatibility between `ContactDisplacementSpace` and `sobolevSymmStrainL`. -/
theorem contactStrainL_eq_sobolevSymmStrainL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u =
      sobolevSymmStrainL (u : SobolevH1Vec Ω) := by
  rfl

/-- Exact strain norm identity `‖u‖_𝒱 = ‖ε(u)‖_{L²(Ω)}` on `ContactDisplacementSpace`. -/
theorem norm_contactDisplacementSpace_eq_strain (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    ‖u‖ = ‖contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u‖ := by
  let u' : ClampedStrainSpace hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos := u
  have hu : contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u =
      sobolevSymmStrainL (u'.val : SobolevH1Vec Ω) := by
    rw [contactStrainL_eq_sobolevSymmStrainL]
    change sobolevSymmStrainL (((clampedStrainEquiv hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos u' :
      MixedDirichletH1Vec hd hΩ S₁) : SobolevH1Vec Ω)) = _
    rw [clampedStrainEquiv_apply]
  rw [hu]
  exact norm_clampedStrainSpace u'

/-- Norm and strain compatibility between `ContactDisplacementSpace` and `MixedDirichletH1Vec`. -/
theorem norm_toMixedDirichlet_and_contactStrainL (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    ‖u‖ ≤ ‖(u : MixedDirichletH1Vec hd hΩ S₁)‖ ∧
      contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u =
        sobolevSymmStrainL (u : SobolevH1Vec Ω) := by
  refine ⟨?_, rfl⟩
  rw [norm_contactDisplacementSpace_eq_strain, contactStrainL_eq_sobolevSymmStrainL]
  have hgrad : ‖sobolevGradL (u : SobolevH1Vec Ω)‖ ≤ ‖(u : SobolevH1Vec Ω)‖ :=
    le_of_sq_le_sq (by
      rw [norm_sobolevH1Vec_sq_eq]
      linarith [sq_nonneg ‖sobolevH1VecValueL (u : SobolevH1Vec Ω)‖])
      (norm_nonneg (u : SobolevH1Vec Ω))
  exact (norm_sobolevSymmStrainL_le_norm_sobolevGradL (u : SobolevH1Vec Ω)).trans
    (hgrad.trans_eq (Submodule.norm_coe (u : MixedDirichletH1Vec hd hΩ S₁)))

/-- Exact strain inner product identity `⟪u, v⟫_𝒱 = ⟪ε(u), ε(v)⟫_ℋ` on
`ContactDisplacementSpace`. -/
theorem inner_contactDisplacementSpace_eq_strain (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (u v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    ⟪u, v⟫_ℝ = ⟪contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u,
      contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v⟫_ℝ := by
  let u' : ClampedStrainSpace hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos := u
  let v' : ClampedStrainSpace hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos := v
  have hu : contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u =
      sobolevSymmStrainL (u'.val : SobolevH1Vec Ω) := by
    rw [contactStrainL_eq_sobolevSymmStrainL]
    change sobolevSymmStrainL (((clampedStrainEquiv hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos u' :
      MixedDirichletH1Vec hd hΩ S₁) : SobolevH1Vec Ω)) = _
    rw [clampedStrainEquiv_apply]
  have hv : contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v =
      sobolevSymmStrainL (v'.val : SobolevH1Vec Ω) := by
    rw [contactStrainL_eq_sobolevSymmStrainL]
    change sobolevSymmStrainL (((clampedStrainEquiv hd hΩ hconn hS₁_meas hS₁_sub hS₁_pos v' :
      MixedDirichletH1Vec hd hΩ S₁) : SobolevH1Vec Ω)) = _
    rw [clampedStrainEquiv_apply]
  rw [hu, hv]
  exact inner_clampedStrainSpace u' v'

/-- Operator norm bound `‖contactStrainL‖ ≤ 1` under the strain norm on `𝒱`. -/
theorem norm_contactStrainL_le_one (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁) :
    ‖contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, norm_contactDisplacementSpace_eq_strain]

/-- Pointwise symmetrized strain matrix `ε(u)(x) ∈ 𝕊^d` for `u ∈ 𝒱`. -/
def pointwiseStrain (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)
    (x : EuclideanSpace ℝ (Fin d)) : SymmMatrix d :=
  ⟨WithLp.toLp 2 (fun i : Fin d ↦ WithLp.toLp 2 (fun j : Fin d ↦
    (1 / 2 : ℝ) * ((contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j :
        EuclideanSpace ℝ (Fin d) → ℝ) x +
      (contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u j i :
        EuclideanSpace ℝ (Fin d) → ℝ) x))),
    fun i j ↦ by simp [add_comm]⟩

/-- Almost everywhere on `Ω`, `pointwiseStrain u x` agrees entrywise with `contactStrainL u`. -/
theorem pointwiseStrain_ae_eq (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ i j : Fin d,
        ((pointwiseStrain hd hΩ u x).1 i) j =
          (contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j :
            EuclideanSpace ℝ (Fin d) → ℝ) x := by
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  have hsym : contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u j i =
      contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j :=
    sobolevSymmStrainL_symm (u : SobolevH1Vec Ω) j i
  have hae : (contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u j i :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j :
        EuclideanSpace ℝ (Fin d) → ℝ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) hsym)
  filter_upwards [hae] with x hx
  simp only [pointwiseStrain, hx]
  ring

/-- `pointwiseStrain` is `ℝ`-linear in `u` a.e. on `Ω`. -/
theorem pointwiseStrain_add_ae (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (u v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      pointwiseStrain hd hΩ (u + v) x =
        pointwiseStrain hd hΩ u x + pointwiseStrain hd hΩ v x := by
  have hall : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ i j : Fin d, ((contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos (u + v) i j :
        _ → ℝ) x) =
        ((contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j : _ → ℝ) x) +
          ((contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v i j : _ → ℝ) x) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      rw [map_add, PiLp.add_apply, PiLp.add_apply]
      exact Lp.coeFn_add _ _
  filter_upwards [hall] with x hx
  ext i j
  simp only [pointwiseStrain, Submodule.coe_add, PiLp.add_apply, hx i j, hx j i]
  ring

/-- `pointwiseStrain` commutes with scalar multiplication a.e. on `Ω`. -/
theorem pointwiseStrain_smul_ae (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (c : ℝ)
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      pointwiseStrain hd hΩ (c • u) x = c • pointwiseStrain hd hΩ u x := by
  have hall : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ i j : Fin d, ((contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos (c • u) i j :
        _ → ℝ) x) =
        c * ((contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j : _ → ℝ) x) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      rw [map_smul, PiLp.smul_apply, PiLp.smul_apply]
      filter_upwards [Lp.coeFn_smul c
        (contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j)] with x hx
      simpa [smul_eq_mul] using hx
  filter_upwards [hall] with x hx
  ext i j
  simp only [pointwiseStrain, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, hx i j, hx j i]
  ring

/-- Volume `L²` norm identity `∫ x in Ω, ‖pointwiseStrain u x‖² = ‖contactStrainL u‖²`. -/
theorem integral_norm_sq_pointwiseStrain (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (u : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    ∫ x, ‖pointwiseStrain hd hΩ u x‖ ^ 2
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      ‖contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hae : (fun x ↦ ‖pointwiseStrain hd hΩ u x‖ ^ 2) =ᵐ[μ]
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        ((contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j :
          EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    filter_upwards [pointwiseStrain_ae_eq hd hΩ u] with x hx
    rw [norm_symmMatrix_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx i j]
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun x ↦
        ((contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j :
          EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2)
        μ := fun i j ↦
    (Lp.memLp (contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j)).integrable_sq
  have hint_i : ∀ i : Fin d,
      Integrable (fun x ↦ ∑ j : Fin d,
        ((contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j :
          EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) μ := fun i ↦
    integrable_finset_sum_real Finset.univ _ fun j _ ↦ hint_ij i j
  have hnorm_sq : ‖contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ‖contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦
      PiLp.norm_sq_eq_of_L2
        (fun _ : Fin d ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i)
  rw [integral_congr_ae hae, integral_finset_sum_real Finset.univ _ fun i _ ↦ hint_i i, hnorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum_real Finset.univ _ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : ⟪contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j,
      contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j⟫_ℝ =
      ‖contactStrainL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos u i j‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  rw [← hij, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial]; ring

/-- Nonlinear elastic strain-energy pairing `(𝔸 ε(u), ε(v))_ℋ` (Eq. (32)). -/
def elasticForm (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (u v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) : ℝ :=
  ∫ x, ⟪𝔸 x (pointwiseStrain hd hΩ u x), pointwiseStrain hd hΩ v x⟫_ℝ
    ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Definitional formula for `elasticForm`. -/
theorem elasticForm_def (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (u v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    elasticForm hd hΩ 𝔸 u v =
      ∫ x, ⟪𝔸 x (pointwiseStrain hd hΩ u x), pointwiseStrain hd hΩ v x⟫_ℝ
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rfl

/-- Contact boundary superpotential functional `J : ℝ → L²(Σ₃; ℝ^d) → ℝ` (Eq. (34)):
`J(t, w) = ∫_{Σ₃} (j_ν(t, x, w_ν(x)) + j_τ(t, x, w_τ(x))) dσ`. -/
def contactPotentialJ (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) : ℝ :=
  integralFunctional
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)
    (fun x v ↦ j_ν t x (normalComp (ν x) v) + j_τ t x (tangentialComp (ν x) v)) w

/-- Definitional formula for `contactPotentialJ`. -/
theorem contactPotentialJ_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) :
    contactPotentialJ Ω S₃ ν j_ν j_τ t w =
      ∫ x, (j_ν t x (normalComp (ν x) (w x)) + j_τ t x (tangentialComp (ν x) (w x)))
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) := by
  simp [contactPotentialJ, integralFunctional_def]

/-- Combined volume body-force and surface-traction load functional `g(t, f₂) ∈ 𝒱^*`
(Eq. (35)): `⟨g(t, f₂), v⟩ = (f₀(t), v)_{L²(Ω; ℝ^d)} + (f₂, γ_{Σ₂} v)_{L²(Σ₂; ℝ^d)}`. -/
def contactLoadOp (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (S₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁)
    (S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (f₀ : ℝ → VolumeL2Vec Ω) (t : ℝ) (f₂ : BoundaryL2Vec Ω S₂) :
    StrongDual ℝ (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :=
  ((innerSL ℝ (f₀ t)).comp
      (contactValueL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)) +
    ((innerSL ℝ f₂).comp
      (tractionTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂))

/-- Evaluation formula for `contactLoadOp`. -/
@[simp] theorem contactLoadOp_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁}
    {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (f₀ : ℝ → VolumeL2Vec Ω) (t : ℝ) (f₂ : BoundaryL2Vec Ω S₂)
    (v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos) :
    contactLoadOp hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ f₀ t f₂ v =
      ⟪f₀ t, contactValueL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v⟫_ℝ +
        ⟪f₂, tractionTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ v⟫_ℝ := by
  simp [contactLoadOp]

end ElasticAndContactForms

/-! ### 3. Problem 5.1, Problem 5.2, Problem 5.3, and Green's Formula Equivalence -/

section ContactProblems

variable {d m : ℕ} {g : ImpulseGrid m}

/-- **Problem 5.1 (lines 678–690)**: classical strong contact problem for a stress
field `σ`, surface traction density `f₂`, and displacement field `u`, governed by the elastic
constitutive law (Eq. (20)), equilibrium (Eq. (21)), clamping on `Σ₁` (Eq. (22)),
traction continuity on `Σ₂` (Eq. (23)), impulsive fractional Caputo traction law
(Eqs. (26)–(27)), and normal/tangential Clarke subdifferential contact-friction
conditions on `Σ₃` (Eqs. (28)–(29)), connected to weak test displacements via
Green's divergence-traction identity (Eq. (31)). -/
def IsStrongContactSolution (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    {hS₁_meas : MeasurableSet S₁} {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (f₂₀ : BoundaryL2Vec Ω S₂)
    (Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂)
    (F_op : ℝ → BoundaryL2Vec Ω S₂ →
      ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos → BoundaryL2Vec Ω S₂)
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (f₀ : ℝ → VolumeL2Vec Ω)
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → SymmMatrix d)
    (σ_bdry : ℝ → BoundaryL2Vec Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂))
    (u : ImpulsiveCont g
      (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)) : Prop :=
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  let f₂_cont : ℝ → BoundaryL2Vec Ω S₂ :=
    fun t ↦ f₂ t - ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), f₂.jump i
  -- Fractional impulsive Caputo ODE for surface traction `f₂` (Eqs. (26)–(27))
  (∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) →
    HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (fun s ↦ f₂_cont s - f₂_cont 0))
      (F_op t (f₂ t) (u t)) t) ∧
  (∀ j : Fin m, f₂.jump j = Θ j (f₂ (g.node j))) ∧
  f₂ 0 = f₂₀ ∧
  ∀ t ∈ Icc 0 g.T,
    -- Elastic constitutive law `σ(t) = 𝔸 ε(u(t))` (Eq. (20))
    (∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      σ t x = 𝔸 x (pointwiseStrain hd hΩ (u t) x)) ∧
    -- Green's formula + equilibrium `Div σ(t) + f₀(t) = 0` (Eqs. (21), (31))
    (∀ v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos,
      (∫ x, ⟪σ t x, pointwiseStrain hd hΩ v x⟫_ℝ
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) -
        ⟪f₀ t, contactValueL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v⟫_ℝ =
      ⟪f₂ t, tractionTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ v⟫_ℝ +
        ∫ x, ⟪(boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) (σ_bdry t) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x,
          (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ ∂μ₃) ∧
    -- Contact and friction Clarke subdifferential inclusions (Eqs. (28)–(29))
    (∀ᵐ x ∂μ₃,
      let s_x := (boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (σ_bdry t) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
      let u_x := (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ (u t) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
      (-normalComp (ν x) s_x) • ContinuousLinearMap.id ℝ ℝ ∈
          clarkeSubdiff (j_ν t x) (normalComp (ν x) u_x) ∧
        innerSL ℝ (-tangentialComp (ν x) s_x) ∈
          clarkeSubdiff (j_τ t x) (tangentialComp (ν x) u_x))

/-- **Problem 5.2 (lines 771–781)**: variational-hemivariational contact problem
obtained from Problem 5.1 via Green's formula. -/
def IsVariationalContactSolution (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    {hS₁_meas : MeasurableSet S₁} {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (f₂₀ : BoundaryL2Vec Ω S₂)
    (Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂)
    (F_op : ℝ → BoundaryL2Vec Ω S₂ →
      ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos → BoundaryL2Vec Ω S₂)
    (𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d)
    (f₀ : ℝ → VolumeL2Vec Ω)
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂))
    (u : ImpulsiveCont g
      (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)) : Prop :=
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  let f₂_cont : ℝ → BoundaryL2Vec Ω S₂ :=
    fun t ↦ f₂ t - ∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ g.node j < t), f₂.jump i
  (∀ t ∈ Ioo 0 g.T, (∀ j : Fin m, t ≠ g.node j) →
    HasDerivAt (riemannLiouvilleIntegral (1 - κ) 0 (fun s ↦ f₂_cont s - f₂_cont 0))
      (F_op t (f₂ t) (u t)) t) ∧
  (∀ j : Fin m, f₂.jump j = Θ j (f₂ (g.node j))) ∧
  f₂ 0 = f₂₀ ∧
  ∀ t ∈ Icc 0 g.T, ∀ v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos,
    ⟪f₂ t, tractionTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ v⟫_ℝ +
        ⟪f₀ t, contactValueL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v⟫_ℝ ≤
      elasticForm hd hΩ 𝔸 (u t) v +
        ∫ x, (clarkeDirDeriv (j_ν t x)
            (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ (u t) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
          clarkeDirDeriv (j_τ t x)
            (tangentialComp (ν x)
              ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ (u t) :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (tangentialComp (ν x)
              ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))) ∂μ₃

private lemma spatial_strong_to_variational (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁} {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (hS₃ : S₃ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {f₀_t : VolumeL2Vec Ω} {f₂_t : BoundaryL2Vec Ω S₂}
    {j_νt : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ_t : EuclideanSpace ℝ (Fin d) → SymmMatrix d}
    {σ_bdry_t : BoundaryL2Vec Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_t : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos}
    (hconst : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      σ_t x = 𝔸 x (pointwiseStrain hd hΩ u_t x))
    (hgreen : ∀ v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos,
      (∫ x, ⟪σ_t x, pointwiseStrain hd hΩ v x⟫_ℝ
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) -
        ⟪f₀_t, contactValueL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v⟫_ℝ =
      ⟪f₂_t, tractionTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ v⟫_ℝ +
        ∫ x, ⟪(boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) σ_bdry_t :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x,
          (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hsub : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      let s_x := (boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
        σ_bdry_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
      let u_x := (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ u_t :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x
      (-normalComp (ν x) s_x) • ContinuousLinearMap.id ℝ ℝ ∈
          clarkeSubdiff (j_νt x) (normalComp (ν x) u_x) ∧
        innerSL ℝ (-tangentialComp (ν x) s_x) ∈
          clarkeSubdiff (j_τt x) (tangentialComp (ν x) u_x))
    (v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)
    (hint_dir : Integrable (fun x ↦
      clarkeDirDeriv (j_νt x)
        (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ u_t :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
        (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
      clarkeDirDeriv (j_τt x)
        (tangentialComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ u_t :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
        (tangentialComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) :
    ⟪f₂_t, tractionTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ v⟫_ℝ +
        ⟪f₀_t, contactValueL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v⟫_ℝ ≤
      elasticForm hd hΩ 𝔸 u_t v +
        ∫ x, (clarkeDirDeriv (j_νt x)
            (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ u_t :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
          clarkeDirDeriv (j_τt x)
            (tangentialComp (ν x)
              ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ u_t :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (tangentialComp (ν x)
              ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)))
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  let bdryVal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    (boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) σ_bdry_t :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  let traceVal : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦
    (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ w :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  have hel : (∫ x, ⟪σ_t x, pointwiseStrain hd hΩ v x⟫_ℝ ∂μ) = elasticForm hd hΩ 𝔸 u_t v := by
    refine integral_congr_ae ?_
    filter_upwards [hconst] with x hx
    rw [hx]
  have htrac_int : Integrable (fun x ↦ ⟪bdryVal x, traceVal v x⟫_ℝ) μ₃ := by
    have hb_mem : MemLp bdryVal 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
      Lp.memLp (boundaryL2VecEquivLp Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) σ_bdry_t)
    have hres : ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).restrict S₃ = μ₃ :=
      Measure.restrict_restrict_of_subset hS₃
    have hb_mem₃ : MemLp bdryVal 2 μ₃ := hres ▸ hb_mem.restrict S₃
    exact hb_mem₃.integrable_inner
      (Lp.memLp (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v))
  have hpt_bd : ∀ᵐ x ∂μ₃,
      -⟪bdryVal x, traceVal v x⟫_ℝ ≤
      clarkeDirDeriv (j_νt x)
        (normalComp (ν x) (traceVal u_t x))
        (normalComp (ν x) (traceVal v x)) +
      clarkeDirDeriv (j_τt x)
        (tangentialComp (ν x) (traceVal u_t x))
        (tangentialComp (ν x) (traceVal v x)) := by
    filter_upwards [hν_unit, hsub] with x hνx ⟨hsub_ν, hsub_τ⟩
    have hsplit_inner : ⟪bdryVal x, traceVal v x⟫_ℝ =
        normalComp (ν x) (bdryVal x) * normalComp (ν x) (traceVal v x) +
          ⟪tangentialComp (ν x) (bdryVal x), tangentialComp (ν x) (traceVal v x)⟫_ℝ := by
      have hν_sq : ⟪ν x, ν x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hνx, one_pow]
      simp only [normalComp_def, tangentialComp_def, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (ν x), hν_sq]
      ring
    have h1 : (-normalComp (ν x) (bdryVal x)) * normalComp (ν x) (traceVal v x) ≤
        clarkeDirDeriv (j_νt x)
          (normalComp (ν x) (traceVal u_t x))
          (normalComp (ν x) (traceVal v x)) := by
      simpa using hsub_ν (normalComp (ν x) (traceVal v x))
    have h2 : ⟪-tangentialComp (ν x) (bdryVal x), tangentialComp (ν x) (traceVal v x)⟫_ℝ ≤
        clarkeDirDeriv (j_τt x)
          (tangentialComp (ν x) (traceVal u_t x))
          (tangentialComp (ν x) (traceVal v x)) := by
      simpa using hsub_τ (tangentialComp (ν x) (traceVal v x))
    rw [inner_neg_left] at h2
    have h3 : -⟪bdryVal x, traceVal v x⟫_ℝ =
        (-normalComp (ν x) (bdryVal x)) * normalComp (ν x) (traceVal v x) +
          -⟪tangentialComp (ν x) (bdryVal x), tangentialComp (ν x) (traceVal v x)⟫_ℝ := by
      rw [hsplit_inner]; ring
    rw [h3]
    exact add_le_add h1 h2
  have hint_le : -(∫ x, ⟪bdryVal x, traceVal v x⟫_ℝ ∂μ₃) ≤
      ∫ x, (clarkeDirDeriv (j_νt x)
          (normalComp (ν x) (traceVal u_t x))
          (normalComp (ν x) (traceVal v x)) +
        clarkeDirDeriv (j_τt x)
          (tangentialComp (ν x) (traceVal u_t x))
          (tangentialComp (ν x) (traceVal v x))) ∂μ₃ := by
    rw [← integral_neg]
    exact integral_mono_ae htrac_int.neg hint_dir hpt_bd
  have hg0 : elasticForm hd hΩ 𝔸 u_t v -
        ⟪f₀_t, contactValueL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v⟫_ℝ =
      ⟪f₂_t, tractionTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ v⟫_ℝ +
        ∫ x, ⟪bdryVal x, traceVal v x⟫_ℝ ∂μ₃ := by
    rw [← hel]
    exact hgreen v
  have h1 : ⟪f₂_t, tractionTraceL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ v⟫_ℝ +
        ⟪f₀_t, contactValueL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos v⟫_ℝ =
      elasticForm hd hΩ 𝔸 u_t v + -∫ x, ⟪bdryVal x, traceVal v x⟫_ℝ ∂μ₃ := by
    linarith [hg0]
  rw [h1]
  exact add_le_add le_rfl hint_le

/-- **Green's formula derivation (`Problem 5.1 → Problem 5.2`, lines 770–782)**: every classical
solution `(σ, σ_bdry, f₂, u)` of Problem 5.1 satisfies the variational hemivariational inequality
of Problem 5.2. -/
theorem strongContactSolution_to_variational (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁} {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (hS₃ : S₃ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    {κ : ℝ} {f₂₀ : BoundaryL2Vec Ω S₂}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ →
      ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {f₀ : ℝ → VolumeL2Vec Ω}
    {j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → SymmMatrix d}
    {σ_bdry : ℝ → BoundaryL2Vec Ω (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂)}
    {u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)}
    (hint_dir : ∀ t ∈ Icc 0 g.T,
      ∀ v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos,
      Integrable (fun x ↦
        clarkeDirDeriv (j_ν t x)
          (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ (u t) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
          (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
        clarkeDirDeriv (j_τ t x)
          (tangentialComp (ν x)
            ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ (u t) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
          (tangentialComp (ν x)
            ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)))
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hsol : IsStrongContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 f₀ j_ν j_τ
      σ σ_bdry f₂ u) :
    IsVariationalContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 f₀ j_ν j_τ f₂ u := by
  obtain ⟨hode, hjump, hinit, hspatial⟩ := hsol
  refine ⟨hode, hjump, hinit, fun t ht v ↦ ?_⟩
  obtain ⟨hconst, hgreen, hsub⟩ := hspatial t ht
  exact spatial_strong_to_variational hd hΩ hS₃ hν_unit hconst hgreen hsub v (hint_dir t ht v)

/-- **Problem 5.3 (lines 798–809)**: abstract operator formulation of the contact problem as an
instance of Problem 2.1 with `Z₁ = L²(Σ₂; ℝ^d)`, `Z₂ = 𝒱`, and `Y = L²(Σ₃; ℝ^d)`. -/
def IsAbstractContactSolution (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d)))
    {hS₁_meas : MeasurableSet S₁} {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (κ : ℝ) (f₂₀ : BoundaryL2Vec Ω S₂)
    (Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂)
    (F_op : ℝ → BoundaryL2Vec Ω S₂ →
      ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos → BoundaryL2Vec Ω S₂)
    (A_op : ℝ → ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →
      StrongDual ℝ (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos))
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f₀ : ℝ → VolumeL2Vec Ω)
    (f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂))
    (u : ImpulsiveCont g
      (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)) : Prop :=
  IsFIDHVIDiffSolution κ f₂₀ Θ F_op A_op
    (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃)
    (contactPotentialJ Ω S₃ ν j_ν j_τ)
    (contactLoadOp hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ f₀) f₂ u

/-- Unfolding lemma for `IsAbstractContactSolution`. -/
@[simp] theorem isAbstractContactSolution_iff (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁} {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {κ : ℝ} {f₂₀ : BoundaryL2Vec Ω S₂}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ →
      ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos → BoundaryL2Vec Ω S₂}
    {A_op : ℝ → ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →
      StrongDual ℝ (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)}
    {j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₀ : ℝ → VolumeL2Vec Ω}
    {f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂)}
    {u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)} :
    IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op A_op j_ν j_τ f₀ f₂ u ↔
      IsFIDHVIDiffSolution κ f₂₀ Θ F_op A_op
        (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃)
        (contactPotentialJ Ω S₃ ν j_ν j_τ)
        (contactLoadOp hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₂ f₀) f₂ u :=
  Iff.rfl

private lemma clarkeDirDeriv_contactPotentialJ_eq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (S₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {c_bar0 c_bar1 α_ν1 α_ν2 : ℝ}
    (hμ₃_fin : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    (hc0 : 0 ≤ c_bar0) (hc1 : 0 ≤ c_bar1) {t : ℝ}
    (hjν_meas : ∀ r : ℝ,
      AEStronglyMeasurable (fun x ↦ j_ν t x r)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjν_loc : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      LocallyLipschitzOn Set.univ (j_ν t x))
    (hjν_gr : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ∀ r : ℝ, ∀ ξ ∈ clarkeSubdiff (j_ν t x) r, ‖ξ‖ ≤ c_bar0 * (1 + |r|))
    (hjν0 : Integrable (fun x ↦ j_ν t x 0)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjν_rm : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ∀ r₁ r₂ : ℝ,
        clarkeDirDeriv (j_ν t x) r₁ (r₂ - r₁) + clarkeDirDeriv (j_ν t x) r₂ (r₁ - r₂) ≤
          α_ν1 * |r₁ - r₂| ^ 2)
    (hjτ_meas : ∀ z : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun x ↦ j_τ t x z)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjτ_loc : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      LocallyLipschitzOn Set.univ (j_τ t x))
    (hjτ_gr : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ∀ z : EuclideanSpace ℝ (Fin d), ∀ ξ ∈ clarkeSubdiff (j_τ t x) z, ‖ξ‖ ≤ c_bar1 * (1 + ‖z‖))
    (hjτ0 : Integrable (fun x ↦ j_τ t x 0)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjτ_rm : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
        clarkeDirDeriv (j_τ t x) z₁ (z₂ - z₁) + clarkeDirDeriv (j_τ t x) z₂ (z₁ - z₂) ≤
          α_ν2 * ‖z₁ - z₂‖ ^ 2)
    (w z : Lp (EuclideanSpace ℝ (Fin d)) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃)) :
    clarkeDirDeriv (contactPotentialJ Ω S₃ ν j_ν j_τ t) w z =
      ∫ x, (clarkeDirDeriv (j_ν t x) (normalComp (ν x) (w x)) (normalComp (ν x) (z x)) +
        clarkeDirDeriv (j_τ t x) (tangentialComp (ν x) (w x)) (tangentialComp (ν x) (z x)))
        ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) := by
  let μ₃ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃
  have : IsFiniteMeasure μ₃ := hμ₃_fin
  let j_split : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x v ↦ j_ν t x (normalComp (ν x) v) + j_τ t x (tangentialComp (ν x) v)
  have hsplit_meas : ∀ v : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun x ↦ j_split x v) μ₃ := fun v ↦
    aestronglyMeasurable_splitContactIntegrand hν_meas hjν_meas
      (hjν_loc.mono fun _ hx ↦ continuousOn_univ.mp hx.continuousOn)
      hjτ_meas
      (hjτ_loc.mono fun _ hx ↦ continuousOn_univ.mp hx.continuousOn) v
  have hsplit_loc : ∀ᵐ x ∂μ₃, LocallyLipschitzOn Set.univ (j_split x) := by
    filter_upwards [hjν_loc, hjτ_loc] with x hxν hxτ
    exact locallyLipschitzOn_splitContactIntegrand hxν hxτ
  have hsplit_gr : ∀ᵐ x ∂μ₃, ∀ v : EuclideanSpace ℝ (Fin d),
      ∀ ζ ∈ clarkeSubdiff (j_split x) v, ‖ζ‖ ≤ (c_bar0 + c_bar1) * (1 + ‖v‖) := by
    filter_upwards [hν_unit, hjν_loc, hjν_gr, hjτ_loc, hjτ_gr]
      with x hνx hxν_l hxν_g hxτ_l hxτ_g v ζ hζ
    exact norm_le_of_mem_clarkeSubdiff_splitContactIntegrand hνx hxν_l hc0 hxν_g hxτ_l hc1
      hxτ_g hζ
  have hsplit0 : Integrable (fun x ↦ j_split x 0) μ₃ := by
    have h0 : (fun x ↦ j_split x 0) = fun x ↦ j_ν t x 0 + j_τ t x 0 := by
      ext x; simp [j_split, normalComp_def, tangentialComp_def]
    rw [h0]
    exact hjν0.add hjτ0
  have hsplit_rm : ∀ᵐ x ∂μ₃, ∀ s₁ s₂ : EuclideanSpace ℝ (Fin d),
      clarkeDirDeriv (j_split x) s₁ (s₂ - s₁) + clarkeDirDeriv (j_split x) s₂ (s₁ - s₂) ≤
        max α_ν1 α_ν2 * ‖s₁ - s₂‖ ^ 2 := by
    filter_upwards [hν_unit, hjν_loc, hjτ_loc, hjν_rm, hjτ_rm]
      with x hνx hxν_l hxτ_l hxν_r hxτ_r s₁ s₂
    exact relaxedMonotone_splitContactIntegrand hνx hxν_l hxτ_l hxν_r hxτ_r s₁ s₂
  have heq1 := clarkeDirDeriv_integralFunctional_eq_of_relaxedMonotone (μ := μ₃)
    hsplit_meas hsplit_loc (add_nonneg hc0 hc1) hsplit_gr hsplit0 hsplit_rm w z
  have hae_dir : (fun x ↦ clarkeDirDeriv (j_split x) (w x) (z x)) =ᵐ[μ₃]
      fun x ↦ clarkeDirDeriv (j_ν t x) (normalComp (ν x) (w x)) (normalComp (ν x) (z x)) +
        clarkeDirDeriv (j_τ t x) (tangentialComp (ν x) (w x)) (tangentialComp (ν x) (z x)) := by
    filter_upwards [hν_unit, hjν_loc, hjτ_loc, hjν_rm, hjτ_rm]
      with x hνx hxν_l hxτ_l hxν_r hxτ_r
    exact clarkeDirDeriv_splitContactIntegrand_eq_of_relaxedMonotone hνx hxν_l hxτ_l
      hxν_r hxτ_r (w x) (z x)
  exact heq1.trans (integral_congr_ae hae_dir)

/-- **Equivalence between Problem 5.2 and Problem 5.3** (Section 5, Eq. (36), lines 797–827):
under a.e. relaxed monotonicity of `j_ν` and `j_τ`, the integral Clarke directional derivative
splits additively into normal and tangential parts, identifying variational solutions with abstract
operator solutions. -/
theorem isVariationalContactSolution_iff_isAbstractContactSolution (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    {hS₁_meas : MeasurableSet S₁} {hS₁_sub : S₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hS₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) S₁}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {κ : ℝ} {f₂₀ : BoundaryL2Vec Ω S₂}
    {Θ : Fin m → BoundaryL2Vec Ω S₂ → BoundaryL2Vec Ω S₂}
    {F_op : ℝ → BoundaryL2Vec Ω S₂ →
      ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos → BoundaryL2Vec Ω S₂}
    {𝔸 : EuclideanSpace ℝ (Fin d) → SymmMatrix d → SymmMatrix d}
    {A_op : ℝ → ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos →
      StrongDual ℝ (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)}
    {f₀ : ℝ → VolumeL2Vec Ω}
    {j_ν : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {j_τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {c_bar0 c_bar1 α_ν1 α_ν2 : ℝ}
    (hA_eq : ∀ t ∈ Icc 0 g.T,
      ∀ u v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos,
      A_op t u v = elasticForm hd hΩ 𝔸 u v)
    (hμ₃_fin : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
      ‖ν x‖ = 1)
    (hc0 : 0 ≤ c_bar0) (hc1 : 0 ≤ c_bar1)
    (hjν_meas : ∀ t ∈ Icc 0 g.T, ∀ r : ℝ,
      AEStronglyMeasurable (fun x ↦ j_ν t x r)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjν_loc : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        LocallyLipschitzOn Set.univ (j_ν t x))
    (hjν_gr : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        ∀ r : ℝ, ∀ ξ ∈ clarkeSubdiff (j_ν t x) r, ‖ξ‖ ≤ c_bar0 * (1 + |r|))
    (hjν0 : ∀ t ∈ Icc 0 g.T,
      Integrable (fun x ↦ j_ν t x 0)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjν_rm : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        ∀ r₁ r₂ : ℝ,
          clarkeDirDeriv (j_ν t x) r₁ (r₂ - r₁) + clarkeDirDeriv (j_ν t x) r₂ (r₁ - r₂) ≤
            α_ν1 * |r₁ - r₂| ^ 2)
    (hjτ_meas : ∀ t ∈ Icc 0 g.T, ∀ z : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun x ↦ j_τ t x z)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjτ_loc : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        LocallyLipschitzOn Set.univ (j_τ t x))
    (hjτ_gr : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        ∀ z : EuclideanSpace ℝ (Fin d), ∀ ξ ∈ clarkeSubdiff (j_τ t x) z, ‖ξ‖ ≤ c_bar1 * (1 + ‖z‖))
    (hjτ0 : ∀ t ∈ Icc 0 g.T,
      Integrable (fun x ↦ j_τ t x 0)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃))
    (hjτ_rm : ∀ t ∈ Icc 0 g.T,
      ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃),
        ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
          clarkeDirDeriv (j_τ t x) z₁ (z₂ - z₁) + clarkeDirDeriv (j_τ t x) z₂ (z₁ - z₂) ≤
            α_ν2 * ‖z₁ - z₂‖ ^ 2)
    (f₂ : ImpulsiveCont g (BoundaryL2Vec Ω S₂))
    (u : ImpulsiveCont g (ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos)) :
    IsVariationalContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op 𝔸 f₀ j_ν j_τ f₂ u ↔
      IsAbstractContactSolution hd hΩ S₁ S₂ S₃ ν κ f₂₀ Θ F_op A_op j_ν j_τ f₀ f₂ u := by
  have hJ_dir : ∀ t ∈ Icc 0 g.T,
      ∀ v : ContactDisplacementSpace hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos,
      clarkeDirDeriv (contactPotentialJ Ω S₃ ν j_ν j_τ t)
          (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ (u t))
          (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v) =
        ∫ x, (clarkeDirDeriv (j_ν t x)
            (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ (u t) :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (normalComp (ν x) ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) +
          clarkeDirDeriv (j_τ t x)
            (tangentialComp (ν x)
              ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ (u t) :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x))
            (tangentialComp (ν x)
              ((contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)))
          ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S₃) :=
    fun t ht v ↦ clarkeDirDeriv_contactPotentialJ_eq Ω S₃ ν j_ν j_τ hμ₃_fin hν_meas hν_unit
      hc0 hc1 (hjν_meas t ht) (hjν_loc t ht) (hjν_gr t ht) (hjν0 t ht) (hjν_rm t ht)
      (hjτ_meas t ht) (hjτ_loc t ht) (hjτ_gr t ht) (hjτ0 t ht) (hjτ_rm t ht)
      (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ (u t))
      (contactTraceLpL hd hΩ hconn S₁ hS₁_meas hS₁_sub hS₁_pos S₃ v)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    refine (isFIDHVIDiffSolution_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨h1, h2, h3, fun t ht v ↦ ?_⟩
    rw [contactLoadOp_apply, hA_eq t ht (u t) v, hJ_dir t ht v, add_comm]
    exact h4 t ht v
  · obtain ⟨h1, h2, h3, h4⟩ := (isFIDHVIDiffSolution_iff _ _ _ _ _ _ _ _ _ _).mp h
    refine ⟨h1, h2, h3, fun t ht v ↦ ?_⟩
    have h4v := h4 t ht v
    rw [contactLoadOp_apply, hA_eq t ht (u t) v, hJ_dir t ht v, add_comm] at h4v
    exact h4v

end ContactProblems

end Papers.arxiv_2011_07789
