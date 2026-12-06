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

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Steady-State Modifier Adaptation and KKT Matching

This module formalizes the steady-state real-time optimization (RTO) and modifier-adaptation (MA)
framework from Section 2.1 of E. A. del Rio-Chanona, P. Petsagkourakis, E. Bradford,
J. E. A. Graciano, and B. Chachuat, *Real-Time Optimization Meets Bayesian Optimization and
Derivative-Free Optimization: A Tale of Modifier Adaptation* (`arXiv:2009.08819v2`). All
declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_08819.rtoNonlinearProgram` and
  `Papers.arxiv_2009_08819.domainRtoNonlinearProgram`: canonical `Optimization.NonlinearProgram`
  formulations of inequality-constrained RTO problems with upper-bounded process constraints
  $G_i(u) \le 0$ and optional control-domain constraints $G_{\mathrm{Dom}, j}(u) \le 0$.
- `Papers.arxiv_2009_08819.plantInputOutputProgram` and
  `Papers.arxiv_2009_08819.modelInputOutputProgram`: composite input-output plant and parametric
  model RTO programs $g_i(u, y^{\mathrm{p}}(u))$ and $g_i(u, y(u, \theta))$.
- `Papers.arxiv_2009_08819.modifiedRtoProgram` and
  `Papers.arxiv_2009_08819.domainModifiedRtoProgram`: modifier-adapted nonlinear programs with
  linear cost correction $\langle \lambda_{G_0}, u \rangle$ and affine constraint corrections
  $G_i(u) + \varepsilon_{G_i} + \langle \lambda_{G_i}, u - u^k \rangle \le 0$.
- `Papers.arxiv_2009_08819.zerothOrderModifier`,
  `Papers.arxiv_2009_08819.firstOrderModifier`, and
  `Papers.arxiv_2009_08819.modifierFilterUpdate`: zeroth-order and first-order plant-model
  mismatch modifiers and exponential filter updates, together with fixed-point characterization
  `Papers.arxiv_2009_08819.modifierFilterUpdate_eq_self_iff` and
  `Papers.arxiv_2009_08819.literal_zerothOrderFilter_eq_target`.
- `Papers.arxiv_2009_08819.gpModifiedCost`, `Papers.arxiv_2009_08819.gpModifiedRtoProgram`, and
  `Papers.arxiv_2009_08819.domainGpModifiedRtoProgram`: GP-corrected RTO cost $[G_0 +
  \mu_{\delta G_0}]$ and modified optimization subproblems without trust region.
- `Papers.arxiv_2009_08819.kktPoint_modified_iff_plant`,
  `Papers.arxiv_2009_08819.kktPoint_domainModified_iff_plant`, and
  `Papers.arxiv_2009_08819.hasLICQ_modified_iff_plant`: exact equivalence of KKT points and LICQ
  between the modifier-adapted model problem and the plant problem at a converged point $u^\infty$.

## Source correspondence

- `CACE_revision1.tex` (`arXiv:2009.08819v2`), Section 2.1 (lines 203–237):
  - Plant problem Eq. (1) (lines 207–210): `rtoNonlinearProgram`,
    `domainRtoNonlinearProgram`, `plantInputOutputProgram`.
  - Parametric model problem Eq. (2) (lines 214–217):
    `modelInputOutputProgram`.
  - Modifier-adapted problem Eq. (3) (lines 223–226):
    `modifiedRtoProgram`, `domainModifiedRtoProgram`.
  - Exact modifier matching conditions and KKT equivalence (lines 227–231):
    `zerothOrderModifier`, `firstOrderModifier`, `kktPoint_modified_iff_plant`,
    `kktPoint_domainModified_iff_plant`, `hasLICQ_modified_iff_plant`.
  - Exponential modifier filter (unnumbered display, lines 233–236; and Section 3.2, Eqs. (13)–(14),
    lines 451–456): `modifierFilterUpdate`, `modifierFilterUpdate_eq_self_iff`,
    `literal_zerothOrderFilter_eq_target`.
- `CACE_revision1.tex` (`arXiv:2009.08819v2`), Section 3.1 (lines 323–326):
  - GP-modified RTO problem Eq. (7): `gpModifiedCost`,
    `gpModifiedRtoProgram`, `domainGpModifiedRtoProgram`.

## Formalization notes

In `CACE_revision1.tex` (`arXiv:2009.08819v2`), Section 2.1 (line 234) and Section 3.2, Eq. (13)
(line 453) print $\varepsilon^{k+1}_{\delta G_i}$ (resp. $\varepsilon^{k+1}_{\delta y_i}$) in place
of $\varepsilon^k_{\delta G_i}$ on the right-hand side of the zeroth-order filter update;
`modifierFilterUpdate` formalizes the standard filter recursion
$(1 - \eta) m + \eta m_{\mathrm{target}}$.
-/

public section

namespace Papers.arxiv_2009_08819

open Filter Set Optimization
open scoped Topology BigOperators Gradient InnerProductSpace

/-! ### 1. Steady-State Plant and Model RTO Nonlinear Programs -/

section RTOPrograms
variable {E Y Θ ιDom ιIneq : Type*}

/-- Canonical `Optimization.NonlinearProgram` encoding an inequality-constrained steady-state RTO
problem $\min_u G_0(u)$ subject to $G_i(u) \le 0$ ($0 \le -G_i(u)$) and no equality constraints. -/
def rtoNonlinearProgram (G₀ : E → ℝ) (G : ιIneq → E → ℝ) : NonlinearProgram E Empty ιIneq where
  obj := G₀
  eqCon := isEmptyElim
  ineqCon i u := -G i u

/-- Definitional unfolding of `rtoNonlinearProgram`. -/
theorem rtoNonlinearProgram_def (G₀ : E → ℝ) (G : ιIneq → E → ℝ) :
    rtoNonlinearProgram G₀ G = ⟨G₀, isEmptyElim, fun i u ↦ -G i u⟩ := by rfl

@[simp, grind =] theorem rtoNonlinearProgram_obj (G₀ : E → ℝ) (G : ιIneq → E → ℝ) :
    (rtoNonlinearProgram G₀ G).obj = G₀ := by rfl

@[simp, grind =] theorem rtoNonlinearProgram_eqCon (G₀ : E → ℝ) (G : ιIneq → E → ℝ) (i : Empty) :
    (rtoNonlinearProgram G₀ G).eqCon i = isEmptyElim i := by exact i.elim

@[simp, grind =] theorem rtoNonlinearProgram_ineqCon (G₀ : E → ℝ) (G : ιIneq → E → ℝ) (i : ιIneq)
    (u : E) : (rtoNonlinearProgram G₀ G).ineqCon i u = -G i u := by rfl

theorem isFeasible_rtoNonlinearProgram_iff (G₀ : E → ℝ) (G : ιIneq → E → ℝ)
    (u : E) : (rtoNonlinearProgram G₀ G).IsFeasible u ↔ ∀ i, G i u ≤ 0 := by
  simp [NonlinearProgram.isFeasible_iff]

theorem mem_activeSet_rtoNonlinearProgram_iff (G₀ : E → ℝ) (G : ιIneq → E → ℝ)
    {u : E} {i : ιIneq} : i ∈ (rtoNonlinearProgram G₀ G).activeSet u ↔ G i u = 0 := by
  simp [NonlinearProgram.mem_activeSet_iff]

/-- Steady-state RTO nonlinear program incorporating both control-domain inequality constraints
$G_{\mathrm{Dom}, j}(u) \le 0$ and process constraints $G_i(u) \le 0$. -/
def domainRtoNonlinearProgram (G₀ : E → ℝ) (GDom : ιDom → E → ℝ) (G : ιIneq → E → ℝ) :
    NonlinearProgram E Empty (ιDom ⊕ ιIneq) where
  obj := G₀
  eqCon := isEmptyElim
  ineqCon := Sum.elim (fun j u ↦ -GDom j u) (fun i u ↦ -G i u)

/-- Definitional unfolding of `domainRtoNonlinearProgram`. -/
theorem domainRtoNonlinearProgram_def (G₀ : E → ℝ) (GDom : ιDom → E → ℝ) (G : ιIneq → E → ℝ) :
    domainRtoNonlinearProgram G₀ GDom G =
      ⟨G₀, isEmptyElim, Sum.elim (fun j u ↦ -GDom j u) (fun i u ↦ -G i u)⟩ := by rfl

@[simp, grind =] theorem domainRtoNonlinearProgram_obj (G₀ : E → ℝ) (GDom : ιDom → E → ℝ)
    (G : ιIneq → E → ℝ) : (domainRtoNonlinearProgram G₀ GDom G).obj = G₀ := by rfl

@[simp, grind =] theorem domainRtoNonlinearProgram_eqCon (G₀ : E → ℝ) (GDom : ιDom → E → ℝ)
    (G : ιIneq → E → ℝ) (i : Empty) :
    (domainRtoNonlinearProgram G₀ GDom G).eqCon i = isEmptyElim i := by exact i.elim

@[simp, grind =] theorem domainRtoNonlinearProgram_ineqCon_inl (G₀ : E → ℝ) (GDom : ιDom → E → ℝ)
    (G : ιIneq → E → ℝ) (j : ιDom) (u : E) :
    (domainRtoNonlinearProgram G₀ GDom G).ineqCon (Sum.inl j) u = -GDom j u := by rfl

@[simp, grind =] theorem domainRtoNonlinearProgram_ineqCon_inr (G₀ : E → ℝ) (GDom : ιDom → E → ℝ)
    (G : ιIneq → E → ℝ) (i : ιIneq) (u : E) :
    (domainRtoNonlinearProgram G₀ GDom G).ineqCon (Sum.inr i) u = -G i u := by rfl

theorem isFeasible_domainRtoNonlinearProgram_iff (G₀ : E → ℝ)
    (GDom : ιDom → E → ℝ) (G : ιIneq → E → ℝ) (u : E) :
    (domainRtoNonlinearProgram G₀ GDom G).IsFeasible u ↔
      (∀ j, GDom j u ≤ 0) ∧ (∀ i, G i u ≤ 0) := by
  simp [NonlinearProgram.isFeasible_iff, Sum.forall]

/-- Composite steady-state plant optimization problem with objective $g_0(u, y^{\mathrm{p}}(u))$
and inequality constraints $g_i(u, y^{\mathrm{p}}(u)) \le 0$ for plant map $y^{\mathrm{p}}$. -/
def plantInputOutputProgram (g₀ : E × Y → ℝ) (g : ιIneq → E × Y → ℝ) (yPlant : E → Y) :
    NonlinearProgram E Empty ιIneq :=
  rtoNonlinearProgram (fun u ↦ g₀ (u, yPlant u)) (fun i u ↦ g i (u, yPlant u))

/-- Definitional unfolding of `plantInputOutputProgram`. -/
theorem plantInputOutputProgram_def (g₀ : E × Y → ℝ) (g : ιIneq → E × Y → ℝ) (yPlant : E → Y) :
    plantInputOutputProgram g₀ g yPlant =
      rtoNonlinearProgram (fun u ↦ g₀ (u, yPlant u)) (fun i u ↦ g i (u, yPlant u)) := by rfl

@[simp, grind =] theorem plantInputOutputProgram_obj (g₀ : E × Y → ℝ) (g : ιIneq → E × Y → ℝ)
    (yPlant : E → Y) (u : E) : (plantInputOutputProgram g₀ g yPlant).obj u = g₀ (u, yPlant u) := by
  rfl

@[simp, grind =] theorem plantInputOutputProgram_ineqCon (g₀ : E × Y → ℝ) (g : ιIneq → E × Y → ℝ)
    (yPlant : E → Y) (i : ιIneq) (u : E) :
    (plantInputOutputProgram g₀ g yPlant).ineqCon i u = -g i (u, yPlant u) := by rfl

/-- Parametric model-based optimization problem with objective $g_0(u, y(u, \theta))$ and
inequality constraints $g_i(u, y(u, \theta)) \le 0$ for adjustable model parameters $\theta$. -/
def modelInputOutputProgram (g₀ : E × Y → ℝ) (g : ιIneq → E × Y → ℝ) (yModel : E × Θ → Y)
    (θ : Θ) : NonlinearProgram E Empty ιIneq :=
  rtoNonlinearProgram (fun u ↦ g₀ (u, yModel (u, θ))) (fun i u ↦ g i (u, yModel (u, θ)))

/-- Definitional unfolding of `modelInputOutputProgram`. -/
theorem modelInputOutputProgram_def (g₀ : E × Y → ℝ) (g : ιIneq → E × Y → ℝ)
    (yModel : E × Θ → Y) (θ : Θ) :
    modelInputOutputProgram g₀ g yModel θ =
      rtoNonlinearProgram (fun u ↦ g₀ (u, yModel (u, θ)))
        (fun i u ↦ g i (u, yModel (u, θ))) := by rfl

@[simp, grind =] theorem modelInputOutputProgram_obj (g₀ : E × Y → ℝ) (g : ιIneq → E × Y → ℝ)
    (yModel : E × Θ → Y) (θ : Θ) (u : E) :
    (modelInputOutputProgram g₀ g yModel θ).obj u = g₀ (u, yModel (u, θ)) := by rfl

@[simp, grind =] theorem modelInputOutputProgram_ineqCon (g₀ : E × Y → ℝ) (g : ιIneq → E × Y → ℝ)
    (yModel : E × Θ → Y) (θ : Θ) (i : ιIneq) (u : E) :
    (modelInputOutputProgram g₀ g yModel θ).ineqCon i u = -g i (u, yModel (u, θ)) := by rfl

end RTOPrograms

/-! ### 2. Modifier-Adapted Optimization Programs, Modifiers, and Filter Updates -/

section ModifiedPrograms
variable {E ιDom ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Modifier-adapted RTO nonlinear program around operating point `uCurr`, minimizing
$G_0(u) + \langle \lambda_{G_0}, u \rangle$ subject to affine-corrected constraints
$G_i(u) + \varepsilon_{G_i} + \langle \lambda_{G_i}, u - u_{\mathrm{curr}} \rangle \le 0$. -/
def modifiedRtoProgram (G₀ : E → ℝ) (G : ιIneq → E → ℝ) (uCurr : E) (lamG₀ : E)
    (epsG : ιIneq → ℝ) (lamG : ιIneq → E) : NonlinearProgram E Empty ιIneq where
  obj u := G₀ u + ⟪lamG₀, u⟫_ℝ
  eqCon := isEmptyElim
  ineqCon i u := -(G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ)

/-- Definitional unfolding of `modifiedRtoProgram`. -/
theorem modifiedRtoProgram_def (G₀ : E → ℝ) (G : ιIneq → E → ℝ) (uCurr : E) (lamG₀ : E)
    (epsG : ιIneq → ℝ) (lamG : ιIneq → E) :
    modifiedRtoProgram G₀ G uCurr lamG₀ epsG lamG =
      ⟨fun u ↦ G₀ u + ⟪lamG₀, u⟫_ℝ, isEmptyElim,
        fun i u ↦ -(G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ)⟩ := by rfl

@[simp, grind =] theorem modifiedRtoProgram_obj (G₀ : E → ℝ) (G : ιIneq → E → ℝ) (uCurr : E)
    (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E) (u : E) :
    (modifiedRtoProgram G₀ G uCurr lamG₀ epsG lamG).obj u = G₀ u + ⟪lamG₀, u⟫_ℝ := by rfl

@[simp, grind =] theorem modifiedRtoProgram_eqCon (G₀ : E → ℝ) (G : ιIneq → E → ℝ) (uCurr : E)
    (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E) (i : Empty) :
    (modifiedRtoProgram G₀ G uCurr lamG₀ epsG lamG).eqCon i = isEmptyElim i := by exact i.elim

@[simp, grind =] theorem modifiedRtoProgram_ineqCon (G₀ : E → ℝ) (G : ιIneq → E → ℝ) (uCurr : E)
    (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E) (i : ιIneq) (u : E) :
    (modifiedRtoProgram G₀ G uCurr lamG₀ epsG lamG).ineqCon i u =
      -(G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ) := by rfl

theorem isFeasible_modifiedRtoProgram_iff (G₀ : E → ℝ) (G : ιIneq → E → ℝ)
    (uCurr : E) (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E) (u : E) :
    (modifiedRtoProgram G₀ G uCurr lamG₀ epsG lamG).IsFeasible u ↔
      ∀ i, G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ ≤ 0 := by
  rw [NonlinearProgram.isFeasible_iff]
  simp only [modifiedRtoProgram_ineqCon, Left.nonneg_neg_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isEmptyElim, h⟩⟩

/-- Modifier-adapted RTO nonlinear program on a control domain $G_{\mathrm{Dom}, j}(u) \le 0$,
preserving the exact control-domain constraints while applying zeroth- and first-order modifiers
to the model objective and process constraints. -/
def domainModifiedRtoProgram (G₀ : E → ℝ) (GDom : ιDom → E → ℝ) (G : ιIneq → E → ℝ)
    (uCurr : E) (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E) :
    NonlinearProgram E Empty (ιDom ⊕ ιIneq) where
  obj u := G₀ u + ⟪lamG₀, u⟫_ℝ
  eqCon := isEmptyElim
  ineqCon := Sum.elim (fun j u ↦ -GDom j u)
    (fun i u ↦ -(G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ))

/-- Definitional unfolding of `domainModifiedRtoProgram`. -/
theorem domainModifiedRtoProgram_def (G₀ : E → ℝ) (GDom : ιDom → E → ℝ) (G : ιIneq → E → ℝ)
    (uCurr : E) (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E) :
    domainModifiedRtoProgram G₀ GDom G uCurr lamG₀ epsG lamG =
      ⟨fun u ↦ G₀ u + ⟪lamG₀, u⟫_ℝ, isEmptyElim,
        Sum.elim (fun j u ↦ -GDom j u)
          (fun i u ↦ -(G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ))⟩ := by rfl

@[simp, grind =] theorem domainModifiedRtoProgram_obj (G₀ : E → ℝ) (GDom : ιDom → E → ℝ)
    (G : ιIneq → E → ℝ) (uCurr : E) (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E) (u : E) :
    (domainModifiedRtoProgram G₀ GDom G uCurr lamG₀ epsG lamG).obj u = G₀ u + ⟪lamG₀, u⟫_ℝ := by
  rfl

@[simp, grind =] theorem domainModifiedRtoProgram_eqCon (G₀ : E → ℝ) (GDom : ιDom → E → ℝ)
    (G : ιIneq → E → ℝ) (uCurr : E) (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E)
    (i : Empty) :
    (domainModifiedRtoProgram G₀ GDom G uCurr lamG₀ epsG lamG).eqCon i = isEmptyElim i := by
  exact i.elim

@[simp, grind =] theorem domainModifiedRtoProgram_ineqCon_inl (G₀ : E → ℝ) (GDom : ιDom → E → ℝ)
    (G : ιIneq → E → ℝ) (uCurr : E) (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E)
    (j : ιDom) (u : E) :
    (domainModifiedRtoProgram G₀ GDom G uCurr lamG₀ epsG lamG).ineqCon (Sum.inl j) u =
      -GDom j u := by rfl

@[simp, grind =] theorem domainModifiedRtoProgram_ineqCon_inr (G₀ : E → ℝ) (GDom : ιDom → E → ℝ)
    (G : ιIneq → E → ℝ) (uCurr : E) (lamG₀ : E) (epsG : ιIneq → ℝ) (lamG : ιIneq → E)
    (i : ιIneq) (u : E) :
    (domainModifiedRtoProgram G₀ GDom G uCurr lamG₀ epsG lamG).ineqCon (Sum.inr i) u =
      -(G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ) := by rfl

theorem isFeasible_domainModifiedRtoProgram_iff (G₀ : E → ℝ)
    (GDom : ιDom → E → ℝ) (G : ιIneq → E → ℝ) (uCurr : E) (lamG₀ : E) (epsG : ιIneq → ℝ)
    (lamG : ιIneq → E) (u : E) :
    (domainModifiedRtoProgram G₀ GDom G uCurr lamG₀ epsG lamG).IsFeasible u ↔
      (∀ j, GDom j u ≤ 0) ∧ (∀ i, G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ ≤ 0) := by
  rw [NonlinearProgram.isFeasible_iff]
  simp only [Sum.forall, domainModifiedRtoProgram_ineqCon_inl,
    domainModifiedRtoProgram_ineqCon_inr, Left.nonneg_neg_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isEmptyElim, h⟩⟩

end ModifiedPrograms

section ModifiersAndFilter

/-- Zeroth-order plant-model mismatch modifier $G^{\mathrm{p}}(u^\infty) - G(u^\infty)$ evaluated
at an operating point $u^\infty$. -/
def zerothOrderModifier {E : Type*} (Gp G : E → ℝ) (uInf : E) : ℝ := Gp uInf - G uInf

/-- Definitional unfolding of `zerothOrderModifier`. -/
theorem zerothOrderModifier_def {E : Type*} (Gp G : E → ℝ) :
    zerothOrderModifier Gp G = fun uInf ↦ Gp uInf - G uInf := by rfl

@[simp, grind =] theorem zerothOrderModifier_apply {E : Type*} (Gp G : E → ℝ) (uInf : E) :
    zerothOrderModifier Gp G uInf = Gp uInf - G uInf := by rfl

/-- First-order plant-model gradient mismatch modifier
$\nabla G^{\mathrm{p}}(u^\infty) - \nabla G(u^\infty)$ on a complete real inner product space. -/
noncomputable def firstOrderModifier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Gp G : E → ℝ) (uInf : E) : E := ∇ Gp uInf - ∇ G uInf

/-- Definitional unfolding of `firstOrderModifier`. -/
theorem firstOrderModifier_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Gp G : E → ℝ) :
    firstOrderModifier Gp G = fun uInf ↦ ∇ Gp uInf - ∇ G uInf := by rfl

@[simp, grind =] theorem firstOrderModifier_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Gp G : E → ℝ) (uInf : E) :
    firstOrderModifier Gp G uInf = ∇ Gp uInf - ∇ G uInf := by rfl

/-- First-order exponential filter update $(1 - \eta) m + \eta m_{\mathrm{target}}$ for scalar or
vector modifiers with filter gain $\eta \in \mathbb{R}$. -/
def modifierFilterUpdate {M : Type*} [AddCommGroup M] [Module ℝ M] (η : ℝ) (m mTarget : M) : M :=
  (1 - η) • m + η • mTarget

/-- Definitional unfolding of `modifierFilterUpdate`. -/
theorem modifierFilterUpdate_def {M : Type*} [AddCommGroup M] [Module ℝ M] (η : ℝ) :
    modifierFilterUpdate (M := M) η = fun m mTarget ↦ (1 - η) • m + η • mTarget := by rfl

@[simp, grind =] theorem modifierFilterUpdate_apply {M : Type*} [AddCommGroup M] [Module ℝ M]
    (η : ℝ) (m mTarget : M) : modifierFilterUpdate η m mTarget = (1 - η) • m + η • mTarget := by
  rfl

/-- For any nonzero filter gain $\eta \ne 0$, a modifier is a fixed point of
`modifierFilterUpdate η` if and only if it equals the target mismatch modifier. -/
theorem modifierFilterUpdate_eq_self_iff {M : Type*} [AddCommGroup M] [Module ℝ M] {η : ℝ}
    (hη : η ≠ 0) (m mTarget : M) : modifierFilterUpdate η m mTarget = m ↔ m = mTarget := by
  rw [modifierFilterUpdate_apply, sub_smul, one_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; abel⟩
  have hsub : η • (mTarget - m) = 0 := by
    rw [smul_sub]
    calc η • mTarget - η • m = (m - η • m + η • mTarget) - m := by abel
      _ = m - m := by rw [h]
      _ = 0 := sub_self m
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hη)).symm

/-- If the zeroth-order filter is solved with `mNext` on both sides, as printed literally in
Section 2.1 (line 234) and Section 3.2, Eq. (13) (line 453), then for any $\eta \ne 0$ the filter
output collapses to `mTarget`, independent of the previous iterate `mPrev`. -/
theorem literal_zerothOrderFilter_eq_target {M : Type*} [AddCommGroup M] [Module ℝ M] {η : ℝ}
    (hη : η ≠ 0) (mNext mTarget : M) (h : (1 - η) • mNext + η • mTarget = mNext) :
    mNext = mTarget :=
  (modifierFilterUpdate_eq_self_iff hη mNext mTarget).mp h

/-- Concrete counterexample showing the literal printed filter equation (Section 2.1, line 234;
Section 3.2, Eq. (13), line 453) with `ε^{k+1}` on the right-hand side disagrees with the
exponential filter `modifierFilterUpdate` for `η = 1 / 2`, `ε^k = 0`, and `mTarget = 1`. -/
theorem literal_zerothOrderFilter_counterexample :
    ∃ (η εPrev mTarget εLiteral : ℝ),
      0 < η ∧ η < 1 ∧
      (1 - η) * εLiteral + η * mTarget = εLiteral ∧
      εLiteral ≠ modifierFilterUpdate η εPrev mTarget := by
  refine ⟨1 / 2, 0, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  simp [modifierFilterUpdate_apply]

/-- GP-modified cost or constraint function $[G + \mu_{\delta G}](u) := G(u) +
\mu_{\delta G}(u)$. -/
def gpModifiedCost {E : Type*} (G μG : E → ℝ) (u : E) : ℝ := G u + μG u

/-- Definitional unfolding of `gpModifiedCost`. -/
theorem gpModifiedCost_def {E : Type*} (G μG : E → ℝ) :
    gpModifiedCost G μG = fun u ↦ G u + μG u := by rfl

@[simp, grind =] theorem gpModifiedCost_apply {E : Type*} (G μG : E → ℝ) (u : E) :
    gpModifiedCost G μG u = G u + μG u := by rfl

/-- GP-modified RTO nonlinear program without trust region (Section 3.1, Eq. (7)),
minimizing $[G_0 + \mu_{\delta G_0}](u)$ subject to $[G_i + \mu_{\delta G_i}](u) \le 0$. -/
def gpModifiedRtoProgram {E ιIneq : Type*} (G₀ μG₀ : E → ℝ) (G μG : ιIneq → E → ℝ) :
    NonlinearProgram E Empty ιIneq :=
  rtoNonlinearProgram (gpModifiedCost G₀ μG₀) (fun i ↦ gpModifiedCost (G i) (μG i))

/-- Definitional unfolding of `gpModifiedRtoProgram`. -/
theorem gpModifiedRtoProgram_def {E ιIneq : Type*} (G₀ μG₀ : E → ℝ) (G μG : ιIneq → E → ℝ) :
    gpModifiedRtoProgram G₀ μG₀ G μG =
      rtoNonlinearProgram (gpModifiedCost G₀ μG₀) (fun i ↦ gpModifiedCost (G i) (μG i)) := by rfl

@[simp, grind =] theorem gpModifiedRtoProgram_obj {E ιIneq : Type*} (G₀ μG₀ : E → ℝ)
    (G μG : ιIneq → E → ℝ) (u : E) :
    (gpModifiedRtoProgram G₀ μG₀ G μG).obj u = G₀ u + μG₀ u := by rfl

@[simp, grind =] theorem gpModifiedRtoProgram_ineqCon {E ιIneq : Type*} (G₀ μG₀ : E → ℝ)
    (G μG : ιIneq → E → ℝ) (i : ιIneq) (u : E) :
    (gpModifiedRtoProgram G₀ μG₀ G μG).ineqCon i u = -(G i u + μG i u) := by rfl

/-- GP-modified RTO nonlinear program with explicit control-domain constraints
$G_{\mathrm{Dom}, j}(u) \le 0$. -/
def domainGpModifiedRtoProgram {E ιDom ιIneq : Type*} (G₀ μG₀ : E → ℝ)
    (GDom : ιDom → E → ℝ) (G μG : ιIneq → E → ℝ) :
    NonlinearProgram E Empty (ιDom ⊕ ιIneq) :=
  domainRtoNonlinearProgram (gpModifiedCost G₀ μG₀) GDom (fun i ↦ gpModifiedCost (G i) (μG i))

/-- Definitional unfolding of `domainGpModifiedRtoProgram`. -/
theorem domainGpModifiedRtoProgram_def {E ιDom ιIneq : Type*} (G₀ μG₀ : E → ℝ)
    (GDom : ιDom → E → ℝ) (G μG : ιIneq → E → ℝ) :
    domainGpModifiedRtoProgram G₀ μG₀ GDom G μG =
      domainRtoNonlinearProgram (gpModifiedCost G₀ μG₀) GDom
        (fun i ↦ gpModifiedCost (G i) (μG i)) := by rfl

@[simp, grind =] theorem domainGpModifiedRtoProgram_obj {E ιDom ιIneq : Type*} (G₀ μG₀ : E → ℝ)
    (GDom : ιDom → E → ℝ) (G μG : ιIneq → E → ℝ) (u : E) :
    (domainGpModifiedRtoProgram G₀ μG₀ GDom G μG).obj u = G₀ u + μG₀ u := by rfl

@[simp, grind =] theorem domainGpModifiedRtoProgram_ineqCon_inl {E ιDom ιIneq : Type*}
    (G₀ μG₀ : E → ℝ) (GDom : ιDom → E → ℝ) (G μG : ιIneq → E → ℝ) (j : ιDom) (u : E) :
    (domainGpModifiedRtoProgram G₀ μG₀ GDom G μG).ineqCon (Sum.inl j) u = -GDom j u := by rfl

@[simp, grind =] theorem domainGpModifiedRtoProgram_ineqCon_inr {E ιDom ιIneq : Type*}
    (G₀ μG₀ : E → ℝ) (GDom : ιDom → E → ℝ) (G μG : ιIneq → E → ℝ) (i : ιIneq) (u : E) :
    (domainGpModifiedRtoProgram G₀ μG₀ GDom G μG).ineqCon (Sum.inr i) u =
      -(G i u + μG i u) := by rfl

end ModifiersAndFilter

/-! ### 3. KKT-Point and LICQ Matching Upon Modifier Convergence -/

section ZerothOrderMatching
variable {E ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At the converged reference point $u^\infty$, zeroth-order constraint modifiers make every
modified inequality constraint value coincide with the plant inequality constraint value. -/
theorem modifiedRtoProgram_ineqCon_center {Gp G : ιIneq → E → ℝ} (G₀ : E → ℝ) {uInf : E}
    (lamG₀ : E) {epsG : ιIneq → ℝ} (lamG : ιIneq → E) (i : ιIneq)
    (heps : epsG i = zerothOrderModifier (Gp i) (G i) uInf) :
    (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).ineqCon i uInf =
      (rtoNonlinearProgram G₀ Gp).ineqCon i uInf := by simp [heps]

/-- Feasibility of $u^\infty$ in the modifier-adapted problem is equivalent to plant feasibility
when the zeroth-order modifiers match the plant-model constraint mismatch at $u^\infty$. -/
theorem isFeasible_modifiedRtoProgram_iff_plant {G₀p G₀ : E → ℝ} {Gp G : ιIneq → E → ℝ}
    {uInf : E} (lamG₀ : E) {epsG : ιIneq → ℝ} (lamG : ιIneq → E)
    (heps : ∀ i, epsG i = zerothOrderModifier (Gp i) (G i) uInf) :
    (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).IsFeasible uInf ↔
      (rtoNonlinearProgram G₀p Gp).IsFeasible uInf := by
  simp [heps]

/-- Active inequality sets of the modifier-adapted problem and the plant problem coincide at
$u^\infty$ under exact zeroth-order constraint modifiers. -/
theorem activeSet_modifiedRtoProgram_eq_plant {G₀p G₀ : E → ℝ} {Gp G : ιIneq → E → ℝ}
    {uInf : E} (lamG₀ : E) {epsG : ιIneq → ℝ} (lamG : ιIneq → E)
    (heps : ∀ i, epsG i = zerothOrderModifier (Gp i) (G i) uInf) :
    (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).activeSet uInf =
      (rtoNonlinearProgram G₀p Gp).activeSet uInf := by
  ext i; simp [NonlinearProgram.mem_activeSet_iff, heps i]

end ZerothOrderMatching

section KKTMatching
variable {E ιDom ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasFDerivAt_inner_const_left (c x : E) :
    HasFDerivAt (fun u : E ↦ ⟪c, u⟫_ℝ) (InnerProductSpace.toDual ℝ E c) x :=
  (InnerProductSpace.toDual ℝ E c).hasFDerivAt

private lemma hasFDerivAt_inner_sub_const_left (c uCurr x : E) :
    HasFDerivAt (fun u : E ↦ ⟪c, u - uCurr⟫_ℝ) (InnerProductSpace.toDual ℝ E c) x := by
  rw [show (fun u : E ↦ ⟪c, u - uCurr⟫_ℝ) = fun u ↦ ⟪c, u⟫_ℝ - ⟪c, uCurr⟫_ℝ by
    ext u; exact inner_sub_right c u uCurr]
  exact (hasFDerivAt_inner_const_left c x).sub_const ⟪c, uCurr⟫_ℝ

/-- First-order cost modifier matching equates the Fréchet derivative of the modified objective at
$u^\infty$ to that of the plant objective. -/
theorem fderiv_modifiedRtoProgram_obj_eq_plant {G₀p G₀ : E → ℝ} (Gp G : ιIneq → E → ℝ)
    (uCurr : E) {uInf lamG₀ : E} (epsG : ιIneq → ℝ) (lamG : ιIneq → E)
    (hG₀ : DifferentiableAt ℝ G₀ uInf) (hlam₀ : lamG₀ = firstOrderModifier G₀p G₀ uInf) :
    fderiv ℝ (modifiedRtoProgram G₀ G uCurr lamG₀ epsG lamG).obj uInf =
      fderiv ℝ (rtoNonlinearProgram G₀p Gp).obj uInf := by
  have hmod : HasFDerivAt (fun u ↦ G₀ u + ⟪lamG₀, u⟫_ℝ)
      (fderiv ℝ G₀ uInf + InnerProductSpace.toDual ℝ E lamG₀) uInf :=
    hG₀.hasFDerivAt.add (hasFDerivAt_inner_const_left lamG₀ uInf)
  rw [show (modifiedRtoProgram G₀ G uCurr lamG₀ epsG lamG).obj = fun u ↦ G₀ u + ⟪lamG₀, u⟫_ℝ from
    funext (modifiedRtoProgram_obj G₀ G uCurr lamG₀ epsG lamG), rtoNonlinearProgram_obj,
    hmod.fderiv, hlam₀, firstOrderModifier_apply, map_sub, toDual_gradient, toDual_gradient]
  abel

/-- First-order constraint modifier matching equates the Fréchet derivative of each modified
inequality constraint at $u^\infty$ to that of the corresponding plant inequality constraint. -/
theorem fderiv_modifiedRtoProgram_ineqCon_eq_plant {G₀p G₀ : E → ℝ} {Gp G : ιIneq → E → ℝ}
    (uCurr : E) {uInf : E} (lamG₀ : E) (epsG : ιIneq → ℝ) {lamG : ιIneq → E} (i : ιIneq)
    (hGi : DifferentiableAt ℝ (G i) uInf)
    (hlami : lamG i = firstOrderModifier (Gp i) (G i) uInf) :
    fderiv ℝ ((modifiedRtoProgram G₀ G uCurr lamG₀ epsG lamG).ineqCon i) uInf =
      fderiv ℝ ((rtoNonlinearProgram G₀p Gp).ineqCon i) uInf := by
  have hneg : HasFDerivAt (fun u ↦ -(G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ))
      (-(fderiv ℝ (G i) uInf + InnerProductSpace.toDual ℝ E (lamG i))) uInf :=
    ((hGi.hasFDerivAt.add_const (epsG i)).add
      (hasFDerivAt_inner_sub_const_left (lamG i) uCurr uInf)).neg
  rw [show (modifiedRtoProgram G₀ G uCurr lamG₀ epsG lamG).ineqCon i =
      fun u ↦ -(G i u + epsG i + ⟪lamG i, u - uCurr⟫_ℝ) from
      funext (modifiedRtoProgram_ineqCon G₀ G uCurr lamG₀ epsG lamG i),
    show (rtoNonlinearProgram G₀p Gp).ineqCon i = -(Gp i) from
      funext (rtoNonlinearProgram_ineqCon G₀p Gp i),
    hneg.fderiv, fderiv_neg, hlami, firstOrderModifier_apply, map_sub, toDual_gradient,
    toDual_gradient]
  abel

/-- Under exact zeroth- and first-order constraint modifiers at $u^\infty$, the modified program
satisfies LICQ at $u^\infty$ if and only if the plant program satisfies LICQ at $u^\infty$. -/
theorem hasLICQ_modified_iff_plant (G₀p G₀ : E → ℝ) {Gp G : ιIneq → E → ℝ} {uInf : E}
    (lamG₀ : E) {epsG : ιIneq → ℝ} {lamG : ιIneq → E}
    (hG : ∀ i, DifferentiableAt ℝ (G i) uInf)
    (heps : ∀ i, epsG i = zerothOrderModifier (Gp i) (G i) uInf)
    (hlam : ∀ i, lamG i = firstOrderModifier (Gp i) (G i) uInf) :
    (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).HasLICQ uInf ↔
      (rtoNonlinearProgram G₀p Gp).HasLICQ uInf := by
  rw [NonlinearProgram.hasLICQ_iff, NonlinearProgram.hasLICQ_iff]
  have hineq : ∀ i, (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).ineqCon i uInf =
      (rtoNonlinearProgram G₀p Gp).ineqCon i uInf := fun i ↦ by simp [heps i]
  let e : (Empty ⊕
        {j : ιIneq // (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).ineqCon j uInf = 0}) ≃
      (Empty ⊕ {j : ιIneq // (rtoNonlinearProgram G₀p Gp).ineqCon j uInf = 0}) :=
    Equiv.sumCongr (Equiv.refl Empty)
      ⟨fun ⟨j, hj⟩ ↦ ⟨j, by rwa [← hineq j]⟩, fun ⟨j, hj⟩ ↦ ⟨j, by rwa [hineq j]⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hcomp :
      (Sum.elim (fun i ↦ fderiv ℝ ((rtoNonlinearProgram G₀p Gp).eqCon i) uInf)
          (fun j ↦ fderiv ℝ ((rtoNonlinearProgram G₀p Gp).ineqCon j.1) uInf)) ∘ e =
        Sum.elim (fun i ↦ fderiv ℝ ((modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).eqCon i) uInf)
          (fun j ↦ fderiv ℝ
            ((modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).ineqCon j.1) uInf) :=
    funext fun
      | Sum.inl i => i.elim
      | Sum.inr ⟨j, _⟩ =>
        (fderiv_modifiedRtoProgram_ineqCon_eq_plant (G₀p := G₀p) (G₀ := G₀) uInf lamG₀ epsG j
          (hG j) (hlam j)).symm
  rw [← linearIndependent_equiv e, hcomp]

/-- **Modifier-Adaptation KKT Matching Theorem**: at a converged operating point $u^\infty$, when
the zeroth- and first-order modifiers match the plant-model value and gradient differences at
$u^\infty$, $u^\infty$ is a KKT point of the modifier-adapted model problem with multipliers
$(\mu, \lambda)$ if and only if $u^\infty$ is a KKT point of the plant problem with the same
multipliers. -/
theorem kktPoint_modified_iff_plant [Fintype ιIneq] {G₀p G₀ : E → ℝ} {Gp G : ιIneq → E → ℝ}
    {uInf lamG₀ : E} {epsG : ιIneq → ℝ} {lamG : ιIneq → E}
    (hG₀ : DifferentiableAt ℝ G₀ uInf) (hG : ∀ i, DifferentiableAt ℝ (G i) uInf)
    (heps : ∀ i, epsG i = zerothOrderModifier (Gp i) (G i) uInf)
    (hlam₀ : lamG₀ = firstOrderModifier G₀p G₀ uInf)
    (hlam : ∀ i, lamG i = firstOrderModifier (Gp i) (G i) uInf)
    (μ : Empty → ℝ) (lam : ιIneq → ℝ) :
    (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).IsKKTPoint uInf μ lam ↔
      (rtoNonlinearProgram G₀p Gp).IsKKTPoint uInf μ lam := by
  rw [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isKKTPoint_iff]
  have hfeas := isFeasible_modifiedRtoProgram_iff_plant (G₀p := G₀p) (G₀ := G₀) lamG₀ lamG heps
  have hobj := fderiv_modifiedRtoProgram_obj_eq_plant Gp G uInf epsG lamG hG₀ hlam₀
  have hineq : ∀ j, (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).ineqCon j uInf =
      (rtoNonlinearProgram G₀p Gp).ineqCon j uInf := fun j ↦ by simp [heps j]
  have hfderiv : ∀ j,
      fderiv ℝ ((modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).ineqCon j) uInf =
        fderiv ℝ ((rtoNonlinearProgram G₀p Gp).ineqCon j) uInf :=
    fun j ↦ fderiv_modifiedRtoProgram_ineqCon_eq_plant uInf lamG₀ epsG j (hG j) (hlam j)
  simp only [hfeas, hobj, hineq, hfderiv, Fintype.sum_empty]

/-- **Modifier-Adaptation KKT Matching Theorem with Control Domain**: when control-domain
constraints $G_{\mathrm{Dom}, j}(u) \le 0$ are preserved unchanged alongside modifier-adapted
process constraints, $u^\infty$ is a KKT point of `domainModifiedRtoProgram` with multipliers
$(\mu, \mathrm{Sum.elim}\;\lambda_{\mathrm{Dom}}\;\lambda)$ if and only if it is a KKT point of
`domainRtoNonlinearProgram` with the same multipliers. -/
theorem kktPoint_domainModified_iff_plant [Fintype ιDom] [Fintype ιIneq] {G₀p G₀ : E → ℝ}
    {GDom : ιDom → E → ℝ} {Gp G : ιIneq → E → ℝ} {uInf lamG₀ : E}
    {epsG : ιIneq → ℝ} {lamG : ιIneq → E}
    (hG₀ : DifferentiableAt ℝ G₀ uInf) (hG : ∀ i, DifferentiableAt ℝ (G i) uInf)
    (heps : ∀ i, epsG i = zerothOrderModifier (Gp i) (G i) uInf)
    (hlam₀ : lamG₀ = firstOrderModifier G₀p G₀ uInf)
    (hlam : ∀ i, lamG i = firstOrderModifier (Gp i) (G i) uInf)
    (μ : Empty → ℝ) (lamDom : ιDom → ℝ) (lam : ιIneq → ℝ) :
    (domainModifiedRtoProgram G₀ GDom G uInf lamG₀ epsG lamG).IsKKTPoint uInf μ
        (Sum.elim lamDom lam) ↔
      (domainRtoNonlinearProgram G₀p GDom Gp).IsKKTPoint uInf μ (Sum.elim lamDom lam) := by
  rw [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isKKTPoint_iff]
  have hfeas : (domainModifiedRtoProgram G₀ GDom G uInf lamG₀ epsG lamG).IsFeasible uInf ↔
      (domainRtoNonlinearProgram G₀p GDom Gp).IsFeasible uInf := by
    simp [heps]
  have hobj : fderiv ℝ (domainModifiedRtoProgram G₀ GDom G uInf lamG₀ epsG lamG).obj uInf =
      fderiv ℝ (domainRtoNonlinearProgram G₀p GDom Gp).obj uInf := by
    rw [show (domainModifiedRtoProgram G₀ GDom G uInf lamG₀ epsG lamG).obj =
        (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).obj by ext u; simp,
      domainRtoNonlinearProgram_obj,
      fderiv_modifiedRtoProgram_obj_eq_plant Gp G uInf epsG lamG hG₀ hlam₀,
      rtoNonlinearProgram_obj]
  have hineq : ∀ k : ιDom ⊕ ιIneq,
      (domainModifiedRtoProgram G₀ GDom G uInf lamG₀ epsG lamG).ineqCon k uInf =
        (domainRtoNonlinearProgram G₀p GDom Gp).ineqCon k uInf := by
    rintro (j | i) <;> simp [heps]
  have hfderiv : ∀ k : ιDom ⊕ ιIneq,
      fderiv ℝ ((domainModifiedRtoProgram G₀ GDom G uInf lamG₀ epsG lamG).ineqCon k) uInf =
        fderiv ℝ ((domainRtoNonlinearProgram G₀p GDom Gp).ineqCon k) uInf := by
    rintro (j | i)
    · rw [show (domainModifiedRtoProgram G₀ GDom G uInf lamG₀ epsG lamG).ineqCon (Sum.inl j) =
          (domainRtoNonlinearProgram G₀p GDom Gp).ineqCon (Sum.inl j) by ext u; simp]
    · rw [show (domainModifiedRtoProgram G₀ GDom G uInf lamG₀ epsG lamG).ineqCon (Sum.inr i) =
          (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).ineqCon i by ext u; simp,
        show (domainRtoNonlinearProgram G₀p GDom Gp).ineqCon (Sum.inr i) =
          (rtoNonlinearProgram G₀p Gp).ineqCon i by ext u; simp]
      exact fderiv_modifiedRtoProgram_ineqCon_eq_plant uInf lamG₀ epsG i (hG i) (hlam i)
  simp only [hfeas, hobj, hineq, hfderiv, Fintype.sum_empty]

/-- Under full differentiability of plant and model functions at $u^\infty$, the Lagrangian
gradient of the modifier-adapted problem at $u^\infty$ coincides with that of the plant problem. -/
theorem gradient_lagrangian_modified_eq_plant [Fintype ιIneq] {G₀p G₀ : E → ℝ}
    {Gp G : ιIneq → E → ℝ} {uInf lamG₀ : E} {epsG : ιIneq → ℝ} {lamG : ιIneq → E}
    (hG₀p : DifferentiableAt ℝ G₀p uInf) (hG₀ : DifferentiableAt ℝ G₀ uInf)
    (hGp : ∀ i, DifferentiableAt ℝ (Gp i) uInf) (hG : ∀ i, DifferentiableAt ℝ (G i) uInf)
    (hlam₀ : lamG₀ = firstOrderModifier G₀p G₀ uInf)
    (hlam : ∀ i, lamG i = firstOrderModifier (Gp i) (G i) uInf)
    (μ : Empty → ℝ) (lam : ιIneq → ℝ) :
    ∇ (fun u ↦ (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).lagrangian u μ lam) uInf =
      ∇ (fun u ↦ (rtoNonlinearProgram G₀p Gp).lagrangian u μ lam) uInf := by
  have hModObj : DifferentiableAt ℝ (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).obj uInf := by
    rw [show (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).obj = fun u ↦ G₀ u + ⟪lamG₀, u⟫_ℝ from
      funext (modifiedRtoProgram_obj G₀ G uInf lamG₀ epsG lamG)]
    exact hG₀.add (hasFDerivAt_inner_const_left lamG₀ uInf).differentiableAt
  have hModIneq : ∀ j,
      DifferentiableAt ℝ ((modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).ineqCon j) uInf := by
    intro j
    rw [show (modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).ineqCon j =
      fun u ↦ -(G j u + epsG j + ⟪lamG j, u - uInf⟫_ℝ) from
      funext (modifiedRtoProgram_ineqCon G₀ G uInf lamG₀ epsG lamG j)]
    exact (((hG j).add_const (epsG j)).add
      (hasFDerivAt_inner_sub_const_left (lamG j) uInf uInf).differentiableAt).neg
  have hPlantObj : DifferentiableAt ℝ (rtoNonlinearProgram G₀p Gp).obj uInf := by
    rwa [rtoNonlinearProgram_obj]
  have hPlantIneq : ∀ j, DifferentiableAt ℝ ((rtoNonlinearProgram G₀p Gp).ineqCon j) uInf := by
    intro j
    rw [show (rtoNonlinearProgram G₀p Gp).ineqCon j = -(Gp j) from
      funext (rtoNonlinearProgram_ineqCon G₀p Gp j)]
    exact (hGp j).neg
  rw [(modifiedRtoProgram G₀ G uInf lamG₀ epsG lamG).gradient_lagrangian μ lam hModObj isEmptyElim
      hModIneq,
    (rtoNonlinearProgram G₀p Gp).gradient_lagrangian μ lam hPlantObj isEmptyElim hPlantIneq]
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [Fintype.sum_empty, sub_zero, map_sub, map_sum, map_smul, toDual_gradient]
  rw [fderiv_modifiedRtoProgram_obj_eq_plant Gp G uInf epsG lamG hG₀ hlam₀]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_modifiedRtoProgram_ineqCon_eq_plant (G₀p := G₀p) (G₀ := G₀) uInf lamG₀ epsG j
    (hG j) (hlam j)]

end KKTMatching

end Papers.arxiv_2009_08819
