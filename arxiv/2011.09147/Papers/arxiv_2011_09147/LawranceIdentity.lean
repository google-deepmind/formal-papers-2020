module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicola Cufaro Petroni and Piergiacomo Sabino, "Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes", arXiv:2011.09147v1, https://arxiv.org/abs/2011.09147. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2011_09147.OUPreliminaries
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

import Mathlib.Data.Finset.Sort
import Papers.arxiv_2011_09147.TemperedStableLaws
import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Lawrance's Shot-Noise Representation (`arXiv:2011.09147v1`, Section 3)

Formalization of Lawrance's identity (`alpha0`, `eq:law`) at the end of Section 3 of Nicola Cufaro
Petroni and Piergiacomo Sabino, *Tempered stable distributions and finite variation
Ornstein-Uhlenbeck processes* (`arXiv:2011.09147v1`):

For a homogeneous Poisson process on $(0, \infty)$ of rate $\lambda > 0$ with arrival times
$\tau_0 < \tau_1 < \cdots$ and count $N(t)$ on $[0, t]$, and an i.i.d. jump sequence $(J_k)$
independent of the Poisson process,
$$\sum_{k=0}^{N(t)-1} J_k e^{-b(t - \tau_k)}
  \stackrel{d}{=} \sum_{k=0}^{N(t)-1} J_k e^{-b t U_k}$$
where $U_k \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(0, 1)$, so both coincide in law with the
compound Poisson distribution of intensity $\lambda t$ and jump distribution
$\mu_J.\mathrm{map}\,(\lambda x \mapsto x e^{-b t U})$.

## Main declarations

* `Papers.arxiv_2011_09147.lawranceArrivalSum`,
  `Papers.arxiv_2011_09147.lawranceUniformSum`,
  `Papers.arxiv_2011_09147.hasLaw_lawranceUniformSum_compoundPoisson`,
  `Papers.arxiv_2011_09147.hasLaw_lawranceArrivalSum_compoundPoisson`,
  `Papers.arxiv_2011_09147.lawrance_identDistrib`,
  `Papers.arxiv_2011_09147.ouCompoundPoissonTransition_eq_lawranceUniform`.

## Source correspondence

* `Cufaro_Sabino_CTSOUCTS.tex`: Section 3 (`\label{alpha0}`,
  `\label{eq:law}`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2011_09147

section LawranceIdentity

/-- Random cash-flow / OU shot-noise sum over Poisson arrival times on $(0, t]$ (`alpha0`):
$$\sum_{k=0}^{N([0, t])-1} J_k e^{-b(t - \tau_k)}.$$ -/
def lawranceArrivalSum (b t : ℝ) (N : Measure ℝ≥0) (J : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊(N (Iic (Real.toNNReal t))).toNNReal⌋₊),
    J k * Real.exp (-b * (t - (N.occurrenceTime k).toReal))

/-- Uniform-order-statistic representation of the shot-noise sum (`eq:law`):
$$\sum_{k=0}^{N-1} J_k e^{-b t U_k}.$$ -/
def lawranceUniformSum (b t : ℝ) (N : ℕ) (J U : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, J k * Real.exp (-b * t * U k)

private lemma map_prod_infinitePi_eq {α β : ℕ → Measure ℝ}
    [∀ k, IsProbabilityMeasure (α k)] [∀ k, IsProbabilityMeasure (β k)] :
    ((Measure.infinitePi α).prod (Measure.infinitePi β)).map
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ (p.1 k, p.2 k)) =
    Measure.infinitePi fun k ↦ (α k).prod (β k) := by
  let ψ : (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ × ℝ := fun p k ↦ (p.1 k, p.2 k)
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  let e : ((s → ℝ) × (s → ℝ)) ≃ᵐ (s → ℝ × ℝ) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      measurable_invFun :=
        (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)) }
  let res : (ℕ → ℝ) → (s → ℝ) := s.restrict
  have hpre : ψ ⁻¹' ((s : Set ℕ).pi t) =
      (Prod.map res res) ⁻¹' (e ⁻¹' (Set.univ.pi fun i : s ↦ t i.1)) := by
    ext ⟨x, y⟩; simp [ψ, res, e, Set.pi]
  have hrestr : ((Measure.infinitePi α).prod (Measure.infinitePi β)).map (Prod.map res res) =
      (Measure.pi fun i : s ↦ α i.1).prod (Measure.pi fun i : s ↦ β i.1) := by
    rw [← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
      Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  have hpi_prod : ((Measure.pi fun i : s ↦ α i.1).prod (Measure.pi fun i : s ↦ β i.1)).map e =
      Measure.pi fun i : s ↦ (α i.1).prod (β i.1) := by
    refine e.symm.map_measurableEquiv_injective ?_
    have he_inv : (Measure.pi fun i : s ↦ (α i.1).prod (β i.1)).map e.symm =
        (Measure.pi fun i : s ↦ α i.1).prod (Measure.pi fun i : s ↦ β i.1) := by
      have hdisint : ∀ (γ δ : s → Measure ℝ) [∀ i, IsProbabilityMeasure (γ i)]
          [∀ i, IsProbabilityMeasure (δ i)] (M : Measure ((Π _ : s, ℝ) × (Π _ : s, ℝ)))
          [IsFiniteMeasure M]
          (hM : ∀ (A B : s → Set ℝ), (∀ i, MeasurableSet (A i)) → (∀ i, MeasurableSet (B i)) →
            M ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) = (∏ i : s, γ i (A i)) * ∏ i : s, δ i (B i)),
          ∀ (A : s → Set ℝ) (S₂ : Set (Π _ : s, ℝ)),
            (∀ i, MeasurableSet (A i)) → MeasurableSet S₂ →
            M ((Set.univ.pi A) ×ˢ S₂) = (Measure.pi γ) (Set.univ.pi A) * (Measure.pi δ) S₂ := by
        intro γ δ _ _ M _ hM A S₂ hA hS₂
        let μL : Measure (Π _ : s, ℝ) := (M.restrict ((Set.univ.pi A) ×ˢ Set.univ)).snd
        have hμL_apply : ∀ T : Set (Π _ : s, ℝ), MeasurableSet T →
            μL T = M ((Set.univ.pi A) ×ˢ T) := by
          intro T hT; rw [Measure.snd_apply hT, Measure.restrict_apply (measurable_snd hT)]
          congr 1; ext p; rcases p with ⟨u, v⟩; simp [and_comm]
        have hfinL : IsFiniteMeasure μL :=
          ⟨by rw [hμL_apply Set.univ MeasurableSet.univ]; exact measure_lt_top _ _⟩
        let cA : ℝ≥0∞ := (Measure.pi γ) (Set.univ.pi A)
        have hcA_top : cA ≠ ∞ := measure_ne_top _ _
        have hbox : ∀ B : s → Set ℝ, (∀ i, MeasurableSet (B i)) →
            μL (Set.univ.pi B) = cA * ∏ i : s, δ i (B i) := by
          intro B hB
          rw [hμL_apply (Set.univ.pi B) (MeasurableSet.univ_pi hB), hM A B hA hB]
          dsimp only [cA]; rw [Measure.pi_pi]
        have hμL_eq : μL = cA • Measure.pi δ := by
          by_cases hcA0 : cA = 0
          · have h0 : μL Set.univ = 0 := by
              rw [show (Set.univ : Set (Π _ : s, ℝ)) = Set.univ.pi fun _ ↦ Set.univ by ext; simp,
                hbox _ fun _ ↦ MeasurableSet.univ, hcA0, zero_mul]
            rw [Measure.measure_univ_eq_zero.mp h0, hcA0, zero_smul]
          · have hinv : cA⁻¹ • μL = Measure.pi δ := by
              refine (Measure.pi_eq fun B hB ↦ ?_).symm
              rw [smul_apply, smul_eq_mul, hbox B hB, ← mul_assoc,
                ENNReal.inv_mul_cancel hcA0 hcA_top, one_mul]
            rw [← hinv, smul_smul, ENNReal.mul_inv_cancel hcA0 hcA_top, one_smul]
        simpa only [hμL_apply S₂ hS₂, smul_apply, smul_eq_mul] using
          congrArg (fun ν : Measure (Π _ : s, ℝ) ↦ ν S₂) hμL_eq
      have hbox_e : ∀ (A B : s → Set ℝ), (∀ i, MeasurableSet (A i)) → (∀ i, MeasurableSet (B i)) →
          ((Measure.pi fun i : s ↦ (α i.1).prod (β i.1)).map e.symm)
            ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) =
          (∏ i : s, α i.1 (A i)) * ∏ i : s, β i.1 (B i) := by
        intro A B hA hB
        rw [e.symm.measurableEmbedding.map_apply,
          show e.symm ⁻¹' ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) =
            Set.univ.pi fun i : s ↦ A i ×ˢ B i by ext z; simp [e, Set.pi, forall_and],
          Measure.pi_pi, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod _ _
      refine (Measure.prod_eq fun S₁ S₂ hS₁ hS₂ ↦ ?_).symm
      have huniv_pi : (Set.univ.pi fun _ : s ↦ (Set.univ : Set ℝ)) = Set.univ := by ext; simp
      have hμ_eq : ((Measure.pi fun i : s ↦ (α i.1).prod (β i.1)).map e.symm) (S₁ ×ˢ S₂) =
          (Measure.pi fun i : s ↦ α i.1) S₁ * (Measure.pi fun i : s ↦ β i.1) S₂ := by
        let νL : Measure (Π _ : s, ℝ) :=
          (((Measure.pi fun i : s ↦ (α i.1).prod (β i.1)).map e.symm).restrict
            (Set.univ ×ˢ S₂)).fst
        have hνL_apply : ∀ T : Set (Π _ : s, ℝ), MeasurableSet T →
            νL T = ((Measure.pi fun i : s ↦ (α i.1).prod (β i.1)).map e.symm) (T ×ˢ S₂) := by
          intro T hT; rw [Measure.fst_apply hT, Measure.restrict_apply (measurable_fst hT)]
          congr 1; ext p; rcases p with ⟨u, v⟩; simp [and_comm]
        have hfinνL : IsFiniteMeasure νL :=
          ⟨by rw [hνL_apply Set.univ MeasurableSet.univ]; exact measure_lt_top _ _⟩
        let cB : ℝ≥0∞ := (Measure.pi fun i : s ↦ β i.1) S₂
        have hcB_top : cB ≠ ∞ := measure_ne_top _ _
        have hνL_eq : νL = cB • Measure.pi fun i : s ↦ α i.1 := by
          by_cases hcB0 : cB = 0
          · have h0 : νL Set.univ = 0 := by
              rw [hνL_apply Set.univ MeasurableSet.univ, ← huniv_pi,
                hdisint (fun i : s ↦ α i.1) (fun i : s ↦ β i.1) _ hbox_e _ S₂
                  (fun _ ↦ MeasurableSet.univ) hS₂]
              dsimp only [cB] at hcB0; rw [hcB0, mul_zero]
            rw [Measure.measure_univ_eq_zero.mp h0, hcB0, zero_smul]
          · have hinv : cB⁻¹ • νL = Measure.pi fun i : s ↦ α i.1 := by
              refine (Measure.pi_eq fun A hA ↦ ?_).symm
              rw [smul_apply, smul_eq_mul, hνL_apply (Set.univ.pi A) (MeasurableSet.univ_pi hA),
                hdisint (fun i : s ↦ α i.1) (fun i : s ↦ β i.1) _ hbox_e A S₂ hA hS₂]
              dsimp only [cB]
              rw [mul_left_comm, ENNReal.inv_mul_cancel hcB0 hcB_top, mul_one, Measure.pi_pi]
            rw [← hinv, smul_smul, ENNReal.mul_inv_cancel hcB0 hcB_top, one_smul]
        simpa only [hνL_apply S₁ hS₁, smul_apply, smul_eq_mul, mul_comm] using
          congrArg (fun ν : Measure (Π _ : s, ℝ) ↦ ν S₁) hνL_eq
      exact hμ_eq
    rw [← he_inv, Measure.map_map e.symm.measurable e.measurable]
    simp
  rw [Measure.map_apply hψ (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i), hpre,
    ← Measure.map_apply ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s))
      (e.measurable (MeasurableSet.univ_pi fun i : s ↦ ht i.1)),
    ← Measure.map_apply e.measurable (MeasurableSet.univ_pi fun i : s ↦ ht i.1),
    hrestr, hpi_prod, Measure.pi_pi]
  exact s.prod_coe_sort fun i ↦ ((α i).prod (β i)) (t i)

/-- **Lawrance's right-hand side (`eq:law`)**: when $N \sim \mathrm{Pois}(\lambda t)$, $(J_k)$ are
i.i.d. with law $\mu_J$, $(U_k)$ are i.i.d. $\mathrm{Unif}(0, 1)$, and $(N, J, U)$ are mutually
independent, $\sum_{k=0}^{N-1} J_k e^{-b t U_k}$ has the compound Poisson distribution with
intensity $\lambda t$ and jump law $\mu_J.\mathrm{map}\,(\lambda x \mapsto x e^{-b t U})$. -/
theorem hasLaw_lawranceUniformSum_compoundPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam b t : ℝ}
    {μJ : Measure ℝ} [IsProbabilityMeasure μJ]
    {N : Ω → ℕ} {J U : ℕ → Ω → ℝ}
    (hN : HasLaw N (poissonMeasure (Real.toNNReal (lam * t))) P)
    (hJ : iIndepFun J P) (hJ_law : ∀ k, HasLaw (J k) μJ P)
    (hU : iIndepFun U P) (hU_law : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P)
    (hJU : IndepFun (fun ω k ↦ J k ω) (fun ω k ↦ U k ω) P)
    (hN_JU : IndepFun N (fun ω k ↦ (J k ω, U k ω)) P) :
    HasLaw (fun ω ↦ lawranceUniformSum b t (N ω) (fun k ↦ J k ω) (fun k ↦ U k ω))
      (compoundPoissonMeasure (Real.toNNReal (lam * t))
        ((μJ.prod (uniformMeasure 0 1)).map fun p : ℝ × ℝ ↦ p.1 * Real.exp (-b * t * p.2))) P := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ J k ω * Real.exp (-b * t * U k ω)
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.exp (-b * t * p.2)
  have hφ : Measurable φ := by fun_prop
  have hJU_pair : ∀ k, HasLaw (fun ω ↦ (J k ω, U k ω)) (μJ.prod (uniformMeasure 0 1)) P := fun k ↦
    (hJU.comp (measurable_pi_apply k) (measurable_pi_apply k)).hasLaw_prod (hJ_law k) (hU_law k)
  have hY_law : ∀ k, HasLaw (Y k) ((μJ.prod (uniformMeasure 0 1)).map φ) P := fun k ↦
    (hasLaw_map (P := μJ.prod (uniformMeasure 0 1)) hφ.aemeasurable).comp (hJU_pair k)
  have hY_indep : iIndepFun Y P := by
    have hpair_indep : iIndepFun (fun k ω ↦ (J k ω, U k ω)) P := by
      let hJ_m : ℕ → Ω → ℝ := fun k ↦ (hJ_law k).aemeasurable.mk (J k)
      let hU_m : ℕ → Ω → ℝ := fun k ↦ (hU_law k).aemeasurable.mk (U k)
      have hJ_meas : ∀ k, Measurable (hJ_m k) := fun k ↦ (hJ_law k).aemeasurable.measurable_mk
      have hU_meas : ∀ k, Measurable (hU_m k) := fun k ↦ (hU_law k).aemeasurable.measurable_mk
      have hpair_m : iIndepFun (fun k ω ↦ (hJ_m k ω, hU_m k ω)) P := by
        rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ (hJ_meas k).prodMk (hU_meas k))]
        have hJ_pi : P.map (fun ω k ↦ hJ_m k ω) = Measure.infinitePi fun k ↦ P.map (hJ_m k) :=
          (hJ.congr fun k ↦ (hJ_law k).aemeasurable.ae_eq_mk).map_fun_eq_infinitePi_map hJ_meas
        have hU_pi : P.map (fun ω k ↦ hU_m k ω) = Measure.infinitePi fun k ↦ P.map (hU_m k) :=
          (hU.congr fun k ↦ (hU_law k).aemeasurable.ae_eq_mk).map_fun_eq_infinitePi_map hU_meas
        have hJ_seq_ae : (fun ω k ↦ J k ω) =ᵐ[P] fun ω k ↦ hJ_m k ω :=
          (ae_all_iff.mpr fun k ↦ (hJ_law k).aemeasurable.ae_eq_mk).mono fun _ ↦ funext
        have hU_seq_ae : (fun ω k ↦ U k ω) =ᵐ[P] fun ω k ↦ hU_m k ω :=
          (ae_all_iff.mpr fun k ↦ (hU_law k).aemeasurable.ae_eq_mk).mono fun _ ↦ funext
        have hJU_mk : IndepFun (fun ω k ↦ hJ_m k ω) (fun ω k ↦ hU_m k ω) P :=
          hJU.congr hJ_seq_ae hU_seq_ae
        have hprod_map : P.map (fun ω ↦ ((fun k ↦ hJ_m k ω), (fun k ↦ hU_m k ω))) =
            (P.map (fun ω k ↦ hJ_m k ω)).prod (P.map (fun ω k ↦ hU_m k ω)) :=
          (indepFun_iff_map_prod_eq_prod_map_map
            (measurable_pi_iff.mpr hJ_meas).aemeasurable
            (measurable_pi_iff.mpr hU_meas).aemeasurable).mp hJU_mk
        let ψ : (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ × ℝ := fun p k ↦ (p.1 k, p.2 k)
        have hψ : Measurable ψ := measurable_pi_iff.mpr fun k ↦
          ((measurable_pi_apply k).comp measurable_fst).prodMk
            ((measurable_pi_apply k).comp measurable_snd)
        have hcomp : P.map (fun ω k ↦ (hJ_m k ω, hU_m k ω)) =
            (P.map (fun ω ↦ ((fun k ↦ hJ_m k ω), (fun k ↦ hU_m k ω)))).map ψ := by
          rw [Measure.map_map hψ
            ((measurable_pi_iff.mpr hJ_meas).prodMk (measurable_pi_iff.mpr hU_meas))]
          rfl
        have hJm_law : ∀ k, HasLaw (hJ_m k) μJ P := fun k ↦
          (hJ_law k).congr (hJ_law k).aemeasurable.ae_eq_mk.symm
        have hUm_law : ∀ k, HasLaw (hU_m k) (uniformMeasure 0 1) P := fun k ↦
          (hU_law k).congr (hU_law k).aemeasurable.ae_eq_mk.symm
        have hpair_law : ∀ k,
            HasLaw (fun ω ↦ (hJ_m k ω, hU_m k ω)) (μJ.prod (uniformMeasure 0 1)) P := fun k ↦
          (hJU_mk.comp (measurable_pi_apply k) (measurable_pi_apply k)).hasLaw_prod
            (hJm_law k) (hUm_law k)
        have hJ_pi' : P.map (fun ω k ↦ hJ_m k ω) = Measure.infinitePi fun _ ↦ μJ := by
          rw [hJ_pi]; congr 1; funext k; exact (hJm_law k).map_eq
        have hU_pi' : P.map (fun ω k ↦ hU_m k ω) =
            Measure.infinitePi fun _ ↦ uniformMeasure 0 1 := by
          rw [hU_pi]; congr 1; funext k; exact (hUm_law k).map_eq
        rw [hcomp, hprod_map, hJ_pi', hU_pi', map_prod_infinitePi_eq]
        congr 1; funext k; exact (hpair_law k).map_eq.symm
      exact hpair_m.congr fun k ↦ by
        filter_upwards [(hJ_law k).aemeasurable.ae_eq_mk,
          (hU_law k).aemeasurable.ae_eq_mk] with ω h1 h2
        exact Prod.ext h1.symm h2.symm
    exact hpair_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hNY : IndepFun N (fun ω k ↦ Y k ω) P := by
    let Ψ : (ℕ → ℝ × ℝ) → (ℕ → ℝ) := fun z k ↦ φ (z k)
    have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun k ↦ hφ.comp (measurable_pi_apply k)
    exact hN_JU.comp measurable_id hΨ
  simpa only [lawranceUniformSum, Y, φ] using
    hY_indep.hasLaw_sum_range_compoundPoissonMeasure hY_law hN hNY

private lemma exists_perm_occTime_sum_dirac {n : ℕ} (x : ℕ → ℝ≥0)
    (hx_inj : InjOn x (Finset.range n)) :
    ∃ perm : Equiv.Perm (Fin n), ∀ k : Fin n,
      (∑ i ∈ Finset.range n, Measure.dirac (x i)).occurrenceTime k.val =
        (x (perm k).val : ℝ≥0∞) := by
  let μ : Measure ℝ≥0 := ∑ i ∈ Finset.range n, Measure.dirac (x i)
  have hfin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let S : Finset ℝ≥0 := (Finset.range n).image x
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injOn hx_inj, Finset.card_range]
  let e : Fin n ≃o S := S.orderIsoOfFin hcard
  let s : Fin n → ℝ≥0 := fun k ↦ (e k).1
  have hs_strict : StrictMono s := fun j k hjk ↦ Subtype.coe_lt_coe.mpr (e.strictMono hjk)
  have hex_inj : Function.Injective (fun i : Fin n ↦
      (⟨x i.val, Finset.mem_image_of_mem x (Finset.mem_range.mpr i.isLt)⟩ : S)) := by
    intro i j h
    exact Fin.ext (hx_inj (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt)
      (Subtype.ext_iff.mp h))
  let ex : Fin n ≃ S := Equiv.ofBijective
    (fun i : Fin n ↦ ⟨x i.val, Finset.mem_image_of_mem x (Finset.mem_range.mpr i.isLt)⟩)
    ⟨hex_inj, ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hex_inj, by simp [hcard]⟩).2⟩
  let perm : Equiv.Perm (Fin n) := e.toEquiv.trans ex.symm
  have hxperm : ∀ k : Fin n, x (perm k).val = s k := fun k ↦ by
    have h := Subtype.ext_iff.mp (ex.apply_symm_apply (e k))
    exact h
  have hμ_eval : ∀ t : ℝ≥0, μ (Iic t) = ∑ j : Fin n, Measure.dirac (s j) (Iic t) := fun t ↦ by
    have hsum_dirac : μ (Iic t) = ∑ i ∈ Finset.range n, Measure.dirac (x i) (Iic t) := by
      dsimp only [μ]
      induction Finset.range n using Finset.induction with
      | empty => simp
      | insert a S ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_dirac, ← Fin.sum_univ_eq_sum_range]
    refine (Fintype.sum_equiv perm _ _ fun j ↦ ?_).symm
    rw [hxperm j]
  refine ⟨perm, fun k ↦ ?_⟩
  rw [hxperm k]
  refine le_antisymm ?_ ?_
  · refine Measure.occurrenceTime_le_of_le μ ?_
    rw [hμ_eval (s k)]
    let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val ≤ k.val
    have hI_img : I.image Fin.val = Finset.range (k.val + 1) := by
      ext m; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun ⟨j, hj, hm⟩ ↦ hm ▸ hj, fun hm ↦ ⟨⟨m, Nat.lt_of_le_of_lt hm k.isLt⟩, hm, rfl⟩⟩
    have hI_card : I.card = k.val + 1 := by
      rw [← Finset.card_image_of_injective I Fin.val_injective, hI_img, Finset.card_range]
    have hsum_le : (∑ _ ∈ I, (1 : ℝ≥0∞)) ≤ ∑ j : Fin n, Measure.dirac (s j) (Iic (s k)) := by
      calc (∑ _ ∈ I, (1 : ℝ≥0∞))
          = ∑ j ∈ I, Measure.dirac (s j) (Iic (s k)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≤ k := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2
            rw [Measure.dirac_apply' _ measurableSet_Iic,
              indicator_of_mem (mem_Iic.mpr (hs_strict.monotone hjk)), Pi.one_apply]
        _ ≤ ∑ j : Fin n, Measure.dirac (s j) (Iic (s k)) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ I)
    simpa only [Finset.sum_const, hI_card, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_one]
      using hsum_le
  · rw [Measure.occurrenceTime_def]
    refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    by_contra hlt
    push Not at hlt
    norm_cast at hlt
    rw [hμ_eval t] at ht
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < k.val
    have hJ_img : J.image Fin.val = Finset.range k.val := by
      ext m; simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨j, hj, hm⟩ ↦ hm ▸ hj, fun hm ↦ ⟨⟨m, hm.trans k.isLt⟩, hm, rfl⟩⟩
    have hJ_card : J.card = k.val := by
      rw [← Finset.card_image_of_injective J Fin.val_injective, hJ_img, Finset.card_range]
    have hsum_J : (∑ j : Fin n, Measure.dirac (s j) (Iic t)) ≤ ∑ _ ∈ J, (1 : ℝ≥0∞) := by
      rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hjJ ↦ ?_)]
      · refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Measure.dirac_apply' _ measurableSet_Iic]
        exact indicator_le_self' (fun _ _ ↦ by positivity) _
      · have hjk : k ≤ j := Fin.le_iff_val_le_val.mpr (not_lt.mp (by simpa [J] using hjJ))
        have hnot : s j ∉ Iic t := Set.notMem_Iic.mpr (hlt.trans_le (hs_strict.monotone hjk))
        rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem hnot]
    have hlt_k : (k.val + 1 : ℝ≥0∞) ≤ (k.val : ℝ≥0∞) := by
      have h1 := ht.trans hsum_J
      simpa only [Finset.sum_const, hJ_card, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_one]
        using h1
    exact not_lt.mpr hlt_k (by exact_mod_cast Nat.lt_succ_self k.val)

private lemma uniformMeasure_singleton (c : ℝ) : uniformMeasure 0 1 {c} = 0 := by
  rw [uniformMeasure_apply]
  have h0 : volume ({c} ∩ Ioc (0 : ℝ) 1) = 0 :=
    measure_mono_null inter_subset_left (measure_singleton c)
  simp [h0]

private lemma ae_good_uniform_tuple (n : ℕ) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1),
      (∀ i < n, u i ∈ Ioo 0 1) ∧ InjOn u (Finset.range n) := by
  let μU : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  have h1 : ∀ᵐ u ∂μU, ∀ i < n, u i ∈ Ioo 0 1 := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    by_cases hi : i < n
    · have hev : {u : ℕ → ℝ | ¬ (i < n → u i ∈ Ioo 0 1)} =
          (fun u : ℕ → ℝ ↦ u i) ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := by
        ext u; simp [hi]
      rw [hev, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioo.compl,
        Measure.infinitePi_map_eval]
      have hIoo : uniformMeasure 0 1 (Ioo 0 1) = 1 := by
        have hIoc : uniformMeasure 0 1 (Ioc 0 1) = 1 := by
          rw [uniformMeasure_apply, inter_self, Real.volume_Ioc]; norm_num
        have hsplit : Ioc (0 : ℝ) 1 = Ioo 0 1 ∪ {1} := (Ioo_union_right zero_lt_one).symm
        rw [hsplit, measure_union (by simp) (measurableSet_singleton 1),
          uniformMeasure_singleton 1, add_zero] at hIoc
        exact hIoc
      rw [prob_compl_eq_one_sub measurableSet_Ioo, hIoo]; norm_num
    · have hev : {u : ℕ → ℝ | ¬ (i < n → u i ∈ Ioo 0 1)} = ∅ := by
        ext u; simp [hi]
      rw [hev, measure_empty]
  have h2 : ∀ᵐ u ∂μU, InjOn u (Finset.range n) := by
    have hpairs : ∀ p : Fin n × Fin n, ∀ᵐ u ∂μU, p.1 ≠ p.2 → u p.1.val ≠ u p.2.val := by
      intro p
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h ↦ False.elim (h hp)
      · have hpval : p.1.val ≠ p.2.val := Fin.val_ne_of_ne hp
        rw [ae_iff]
        have hev : {u : ℕ → ℝ | ¬ (p.1 ≠ p.2 → u p.1.val ≠ u p.2.val)} =
            (fun u : ℕ → ℝ ↦ (u p.1.val, u p.2.val)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} := by
          ext u; simp [hp]
        have hdiag : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        have hprod0 : ((uniformMeasure 0 1).prod (uniformMeasure 0 1))
            {q : ℝ × ℝ | q.1 = q.2} = 0 := by
          rw [Measure.prod_apply hdiag]
          refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
          have hsec : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by
            ext y; simp [eq_comm]
          dsimp only [Pi.zero_apply]
          rw [hsec, uniformMeasure_singleton x]
        have hpi_pair : μU.map (fun u : ℕ → ℝ ↦ (u p.1.val, u p.2.val)) =
            (uniformMeasure 0 1).prod (uniformMeasure 0 1) :=
          Measure.infinitePi_map_eval_prod hpval
        rw [hev, ← hprod0, ← hpi_pair,
          Measure.map_apply
            ((measurable_pi_apply p.1.val).prodMk (measurable_pi_apply p.2.val)) hdiag]
    filter_upwards [ae_all_iff.mpr hpairs] with u hu i hi j hj hij
    by_contra hne
    exact hu ⟨⟨i, Finset.mem_range.mp hi⟩, ⟨j, Finset.mem_range.mp hj⟩⟩
      (fun h ↦ hne (congrArg Fin.val h)) hij
  filter_upwards [h1, h2] with u hu1 hu2
  exact ⟨hu1, hu2⟩

private lemma map_uniformMeasure_one_sub :
    (uniformMeasure 0 1).map (fun x : ℝ ↦ 1 - x) = uniformMeasure 0 1 := by
  have hmeas : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have h01 : uniformMeasure 0 1 = volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul]; norm_num
  have hmap : Measure.map (fun x : ℝ ↦ 1 - x) volume = volume := by
    have h1 : (fun x : ℝ ↦ 1 - x) = (fun x : ℝ ↦ 1 + x) ∘ Neg.neg := by
      ext x; simp [sub_eq_add_neg]
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_neg_eq_self,
      (measurePreserving_add_left volume 1).map_eq]
  refine Measure.ext fun s hs ↦ ?_
  rw [h01, Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hpre_eq : (fun x : ℝ ↦ 1 - x) ⁻¹' s ∩ Ioc 0 1 =
      (fun x : ℝ ↦ 1 - x) ⁻¹' (s ∩ Ico 0 1) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [hpre_eq, ← Measure.map_apply hmeas (hs.inter measurableSet_Ico), hmap]
  have hdiff : ((s ∩ Ico (0 : ℝ) 1) \ {0, 1}) = ((s ∩ Ioc (0 : ℝ) 1) \ {0, 1}) := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Ico, mem_Ioc, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hxs, hx0, hx1⟩, hne⟩
      refine ⟨⟨hxs, lt_of_le_of_ne hx0 (Ne.symm (fun h ↦ hne (Or.inl h))), hx1.le⟩, hne⟩
    · rintro ⟨⟨hxs, hx0, hx1⟩, hne⟩
      refine ⟨⟨hxs, hx0.le, lt_of_le_of_ne hx1 (fun h ↦ hne (Or.inr h))⟩, hne⟩
  have hnull : volume ({(0 : ℝ), 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  rw [← measure_sdiff_null (s := s ∩ Ico (0 : ℝ) 1) hnull,
    ← measure_sdiff_null (s := s ∩ Ioc (0 : ℝ) 1) hnull, hdiff]

/-- **Lawrance's left-hand side (`alpha0`, `eq:law`)**: for a homogeneous Poisson random measure $N$
on $\mathbb{R}_{\ge 0}$ of rate $\lambda > 0$, an i.i.d. jump sequence $(J_k)$ with law $\mu_J$,
and $N$ independent of $J$, the arrival-time shot-noise sum
$\sum_{k=0}^{N([0,t])-1} J_k e^{-b(t - \tau_k)}$ has the compound Poisson distribution with
intensity $\lambda t$ and jump law $\mu_J.\mathrm{map}\,(\lambda x \mapsto x e^{-b t U})$. -/
theorem hasLaw_lawranceArrivalSum_compoundPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam b t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    {μJ : Measure ℝ} [IsProbabilityMeasure μJ]
    {N : Ω → Measure ℝ≥0} {J : ℕ → Ω → ℝ}
    (hN : IsPoissonRandomMeasure P N ((ENNReal.ofReal lam) • TauCeti.nnvolume))
    (hJ : iIndepFun J P) (hJ_law : ∀ k, HasLaw (J k) μJ P)
    (hNJ : IndepFun N (fun ω k ↦ J k ω) P) :
    HasLaw (fun ω ↦ lawranceArrivalSum b t (N ω) (fun k ↦ J k ω))
      (compoundPoissonMeasure (Real.toNNReal (lam * t))
        ((μJ.prod (uniformMeasure 0 1)).map fun p : ℝ × ℝ ↦ p.1 * Real.exp (-b * t * p.2))) P := by
  let t_nn : ℝ≥0 := Real.toNNReal t
  let r : ℝ≥0 := Real.toNNReal (lam * t)
  let Q : Measure ℝ≥0 := (uniformMeasure 0 t).map Real.toNNReal
  have : IsProbabilityMeasure (uniformMeasure 0 t) := isProbabilityMeasure_uniformMeasure ht
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  let hJ_m : ℕ → Ω → ℝ := fun k ↦ (hJ_law k).aemeasurable.mk (J k)
  have hJ_meas : ∀ k, Measurable (hJ_m k) := fun k ↦ (hJ_law k).aemeasurable.measurable_mk
  have hJ_seq_ae : (fun ω k ↦ J k ω) =ᵐ[P] fun ω k ↦ hJ_m k ω := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hJ_law k).aemeasurable.ae_eq_mk] with ω hω
    exact funext hω
  have hN_restr_meas : Measurable fun ω ↦ (N ω).restrict (Iic t_nn) := by
    refine Measure.measurable_measure.mpr fun A hA ↦ ?_
    simpa only [Measure.restrict_apply hA, Function.comp_def] using
      (Measure.measurable_coe (hA.inter measurableSet_Iic)).comp hN.measurable
  have h_ae_eq_restr :
      (fun ω ↦ lawranceArrivalSum b t (N ω) (fun k ↦ J k ω)) =ᵐ[P]
        (fun ω ↦ lawranceArrivalSum b t ((N ω).restrict (Iic t_nn)) (fun k ↦ hJ_m k ω)) := by
    have hfin_m : ∀ m : ℕ, ∀ᵐ ω ∂P, N ω (Iic (m : ℝ≥0)) < ∞ := fun m ↦
      hN.ae_lt_top measurableSet_Iic (by
        rw [smul_apply, smul_eq_mul, TauCeti.nnvolume_Iic]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
    have hcount_nat := hN.ae_exists_eq_natCast (A := Iic t_nn) measurableSet_Iic (by
      rw [smul_apply, smul_eq_mul, TauCeti.nnvolume_Iic]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
    filter_upwards [ae_all_iff.mpr hfin_m, hcount_nat, hJ_seq_ae] with ω hfin ⟨n, hn⟩ hJeq
    have hloc : IsLocallyFiniteMeasure (N ω) := by
      refine ⟨fun x ↦ ⟨Iio (x + 1), Iio_mem_nhds (lt_add_one x), ?_⟩⟩
      have hsub : Iio (x + 1) ⊆ Iic (⌈x + 1⌉₊ : ℝ≥0) :=
        Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr (Nat.le_ceil (x + 1)))
      exact (measure_mono hsub).trans_lt (hfin ⌈x + 1⌉₊)
    have hJeq' : ∀ k, J k ω = hJ_m k ω := congrFun hJeq
    dsimp only [lawranceArrivalSum]
    change ∑ k ∈ Finset.range ⌊((N ω) (Iic t_nn)).toNNReal⌋₊,
        J k ω * Real.exp (-b * (t - ((N ω).occurrenceTime k).toReal)) =
      ∑ k ∈ Finset.range ⌊(((N ω).restrict (Iic t_nn)) (Iic t_nn)).toNNReal⌋₊,
        hJ_m k ω * Real.exp (-b * (t - (((N ω).restrict (Iic t_nn)).occurrenceTime k).toReal))
    rw [Measure.restrict_apply_self, hn]
    simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast, hJeq']
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hle_t : (N ω).occurrenceTime k ≤ t_nn := by
      rw [Measure.occurrenceTime_le_iff, hn]
      exact_mod_cast Nat.succ_le_of_lt hk_lt
    rw [Measure.occurrenceTime_restrict_Iic (N ω) t_nn k, ite_eq_left hle_t]
  have h_int_eq : ((ENNReal.ofReal lam) • TauCeti.nnvolume).restrict (Iic t_nn) =
      (r : ℝ≥0∞) • Q := by
    ext s hs
    rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      TauCeti.nnvolume_apply, Measure.map_apply measurable_real_toNNReal hs,
      uniformMeasure_apply, sub_zero]
    have hpref : (r : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal lam := by
      have hr_coe : (r : ℝ≥0∞) = ENNReal.ofReal (lam * t) :=
        ENNReal.coe_toNNReal ENNReal.ofReal_ne_top
      rw [hr_coe, ENNReal.ofReal_mul hlam.le, mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, mul_one]
    rw [← mul_assoc, hpref]
    congr 1
    have hdiff : (((↑) : ℝ≥0 → ℝ) '' (s ∩ Iic t_nn)) \ {0} =
        ((Real.toNNReal ⁻¹' s) ∩ Ioc (0 : ℝ) t) \ {0} := by
      ext x; simp only [Set.mem_sdiff, mem_image, mem_inter_iff, mem_Iic, mem_preimage, mem_Ioc,
        mem_singleton_iff]
      constructor
      · rintro ⟨⟨y, ⟨hys, hyt⟩, rfl⟩, hy0⟩
        have hy_pos : 0 < (y : ℝ) := lt_of_le_of_ne y.coe_nonneg (Ne.symm hy0)
        refine ⟨⟨?_, hy_pos, ?_⟩, hy0⟩
        · simpa only [Real.toNNReal_coe] using hys
        · have hyt' : (y : ℝ) ≤ (t_nn : ℝ) := NNReal.coe_le_coe.mpr hyt
          rwa [Real.coe_toNNReal t ht.le] at hyt'
      · rintro ⟨⟨hxs, hx0, hxt⟩, _⟩
        refine ⟨⟨Real.toNNReal x, ⟨hxs, (Real.toNNReal_le_iff_le_coe).mpr ?_⟩,
          Real.coe_toNNReal x hx0.le⟩, hx0.ne'⟩
        rwa [Real.coe_toNNReal t ht.le]
    have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := measure_singleton 0
    rw [← measure_sdiff_null (s := ((↑) : ℝ≥0 → ℝ) '' (s ∩ Iic t_nn)) hnull,
      ← measure_sdiff_null (s := (Real.toNNReal ⁻¹' s) ∩ Ioc (0 : ℝ) t) hnull, hdiff]
  have hN_restr_prm : IsPoissonRandomMeasure P (fun ω ↦ (N ω).restrict (Iic t_nn))
      ((r : ℝ≥0∞) • Q) := by
    rw [← h_int_eq]
    exact hN.restrict (measurableSet_Iic : MeasurableSet (Iic t_nn))
  have hN_restr_law : P.map (fun ω ↦ (N ω).restrict (Iic t_nn)) = finitePoissonLaw r Q :=
    ((hN_restr_prm.identDistrib (isPoissonRandomMeasure_finitePoissonLaw r Q)).map_eq).trans
      Measure.map_id
  have hJ_pi : P.map (fun ω k ↦ hJ_m k ω) = Measure.infinitePi fun _ : ℕ ↦ μJ := by
    rw [(hJ.congr fun k ↦ (hJ_law k).aemeasurable.ae_eq_mk).map_fun_eq_infinitePi_map hJ_meas]
    congr 1; funext k; exact ((hJ_law k).congr (hJ_law k).aemeasurable.ae_eq_mk.symm).map_eq
  have hNJ_indep : IndepFun (fun ω ↦ (N ω).restrict (Iic t_nn)) (fun ω k ↦ hJ_m k ω) P := by
    have hrestr_map : Measurable fun ξ : Measure ℝ≥0 ↦ ξ.restrict (Iic t_nn) := by
      refine Measure.measurable_measure.mpr fun A hA ↦ ?_
      simpa only [Measure.restrict_apply hA, Function.comp_def] using
        Measure.measurable_coe (hA.inter measurableSet_Iic)
    exact (hNJ.congr EventuallyEq.rfl hJ_seq_ae).comp hrestr_map measurable_id
  have hjoint : P.map (fun ω ↦ ((N ω).restrict (Iic t_nn), fun k ↦ hJ_m k ω)) =
      (finitePoissonLaw r Q).prod (Measure.infinitePi fun _ : ℕ ↦ μJ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hN_restr_meas.aemeasurable
      (measurable_pi_iff.mpr hJ_meas).aemeasurable).mp hNJ_indep, hN_restr_law, hJ_pi]
  let g : Measure ℝ≥0 × (ℕ → ℝ) → ℝ := fun p ↦ lawranceArrivalSum b t p.1 p.2
  have hg_meas : Measurable g := by
    let φn : ℕ × (Measure ℝ≥0 × (ℕ → ℝ)) → ℝ := fun q ↦
      ∑ k ∈ Finset.range q.1,
        q.2.2 k * Real.exp (-b * (t - (q.2.1.occurrenceTime k).toReal))
    have hφn : Measurable φn := by
      refine measurable_from_prod_countable_right fun n ↦ ?_
      refine Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_
      have h1 : Measurable fun p : Measure ℝ≥0 × (ℕ → ℝ) ↦ p.2 k :=
        (measurable_pi_apply k).comp measurable_snd
      have h2 : Measurable fun p : Measure ℝ≥0 × (ℕ → ℝ) ↦
          Real.exp (-b * (t - (p.1.occurrenceTime k).toReal)) :=
        Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
          (ENNReal.measurable_toReal.comp
            ((Measure.measurable_occurrenceTime k).comp measurable_fst))))
      exact h1.mul h2
    have hidx : Measurable fun p : Measure ℝ≥0 × (ℕ → ℝ) ↦
        (⌊(p.1 (Iic t_nn)).toNNReal⌋₊, p) :=
      (((Measure.measurable_coe measurableSet_Iic).comp
        measurable_fst).ennreal_toNNReal.nat_floor).prodMk measurable_id
    exact hφn.comp hidx
  have hlaw_g : P.map (fun ω ↦ lawranceArrivalSum b t (N ω) (fun k ↦ J k ω)) =
      ((finitePoissonLaw r Q).prod (Measure.infinitePi fun _ : ℕ ↦ μJ)).map g := by
    rw [Measure.map_congr h_ae_eq_restr, ← hjoint, Measure.map_map hg_meas
      (hN_restr_meas.prodMk (measurable_pi_iff.mpr hJ_meas))]
    rfl
  let μJ_pi : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μJ
  let μU_pi : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  have hQ_eq : Q = (uniformMeasure 0 1).map (fun u : ℝ ↦ Real.toNNReal (t * u)) := by
    dsimp only [Q]
    have haff : (uniformMeasure 0 1).map (fun u : ℝ ↦ t * u) = uniformMeasure 0 t := by
      simpa only [zero_add, sub_zero] using map_uniformMeasure_affine ht
    rw [← haff, Measure.map_map measurable_real_toNNReal (by fun_prop)]
    rfl
  let Φ : ℕ × (ℕ → ℝ) → Measure ℝ≥0 := fun q ↦
    ∑ i ∈ Finset.range q.1, Measure.dirac (Real.toNNReal (t * q.2 i))
  have hΦ_meas : Measurable Φ := by
    refine measurable_from_prod_countable_right fun n ↦ ?_
    refine Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_
    exact Measure.measurable_dirac.comp (measurable_real_toNNReal.comp
      (measurable_const.mul (measurable_pi_apply i)))
  have hfin_law_eq : finitePoissonLaw r Q = ((poissonMeasure r).prod μU_pi).map Φ := by
    have hinf_pi : (Measure.infinitePi fun _ : ℕ ↦ Q) =
        μU_pi.map (fun u : ℕ → ℝ ↦ fun i ↦ Real.toNNReal (t * u i)) := by
      have hmp := Measure.infinitePi_map_pi (fun _ : ℕ ↦ uniformMeasure 0 1)
        (fun _ ↦ measurable_real_toNNReal.comp (measurable_const_mul t))
      change μU_pi.map (fun u : ℕ → ℝ ↦ fun i ↦ Real.toNNReal (t * u i)) =
        Measure.infinitePi fun _ : ℕ ↦ (uniformMeasure 0 1).map (fun u : ℝ ↦ Real.toNNReal (t * u))
        at hmp
      rw [hmp]
      congr 1; funext _; exact hQ_eq
    rw [finitePoissonLaw_eq_map_prod_infinitePi r Q, hinf_pi]
    have hmp := Measure.map_prod_map (poissonMeasure r) μU_pi measurable_id
      (measurable_pi_iff.mpr fun i ↦
        measurable_real_toNNReal.comp ((measurable_const_mul t).comp (measurable_pi_apply i)))
    have hmp' : (poissonMeasure r).prod
          (μU_pi.map (fun u : ℕ → ℝ ↦ fun i ↦ Real.toNNReal (t * u i))) =
        ((poissonMeasure r).prod μU_pi).map
          (Prod.map id fun u : ℕ → ℝ ↦ fun i ↦ Real.toNNReal (t * u i)) := by
      simpa [Function.comp_def] using hmp
    let ψ : ℕ × (ℕ → ℝ≥0) → Measure ℝ≥0 := fun p ↦
      ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
    have hψ_meas : Measurable ψ :=
      measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun i _ ↦
          Measure.measurable_dirac.comp (measurable_pi_apply i)
    have hψ_comp : ψ ∘ (Prod.map id fun u : ℕ → ℝ ↦ fun i ↦ Real.toNNReal (t * u i)) = Φ := rfl
    have hg_meas : Measurable (Prod.map id fun u : ℕ → ℝ ↦ fun i ↦ Real.toNNReal (t * u i)) :=
      Measurable.prodMap (measurable_id : Measurable (id : ℕ → ℕ)) (measurable_pi_iff.mpr fun i ↦
        measurable_real_toNNReal.comp (measurable_const.mul (measurable_pi_apply i)))
    rw [hmp', ← hψ_comp]
    exact Measure.map_map hψ_meas hg_meas
  let Ψ : (ℕ × ((ℕ → ℝ) × (ℕ → ℝ))) → Measure ℝ≥0 × (ℕ → ℝ) := fun q ↦ (Φ (q.1, q.2.2), q.2.1)
  have hΨ_meas : Measurable Ψ :=
    (hΦ_meas.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst
  have hΨ_map : ((poissonMeasure r).prod (μJ_pi.prod μU_pi)).map Ψ =
      (finitePoissonLaw r Q).prod μJ_pi := by
    refine (Measure.prod_eq fun S₁ S₂ hS₁ hS₂ ↦ ?_).symm
    rw [Measure.map_apply hΨ_meas (hS₁.prod hS₂), Measure.prod_apply (hΨ_meas (hS₁.prod hS₂)),
      hfin_law_eq, Measure.map_apply hΦ_meas hS₁, Measure.prod_apply (hΦ_meas hS₁)]
    have hsec : ∀ n : ℕ, Prod.mk n ⁻¹' (Ψ ⁻¹' (S₁ ×ˢ S₂)) =
        (S₂ ×ˢ (Prod.mk n ⁻¹' (Φ ⁻¹' S₁))) := fun n ↦ by ext ⟨j, u⟩; simp [Ψ, and_comm]
    simp_rw [hsec, Measure.prod_prod]
    rw [lintegral_const_mul' _ _ (measure_ne_top μJ_pi S₂), mul_comm]
  let lhsSum : ℕ × ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun q ↦ g (Ψ q)
  let rhsSum : ℕ × ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun q ↦
    lawranceUniformSum b t q.1 q.2.1 (fun k ↦ 1 - q.2.2 k)
  have hlhs_meas : Measurable lhsSum := hg_meas.comp hΨ_meas
  have hrhs_meas : Measurable rhsSum := by
    dsimp only [rhsSum, lawranceUniformSum]
    refine measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_
    exact ((measurable_pi_apply k).comp measurable_fst).mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
        ((measurable_pi_apply k).comp measurable_snd))))
  have hlhs_eq_rhs : ((poissonMeasure r).prod (μJ_pi.prod μU_pi)).map lhsSum =
      ((poissonMeasure r).prod (μJ_pi.prod μU_pi)).map rhsSum := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hlhs_meas hs, Measure.map_apply hrhs_meas hs,
      Measure.prod_apply (hlhs_meas hs), Measure.prod_apply (hrhs_meas hs)]
    refine lintegral_congr fun n ↦ ?_
    have hm1 : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | lhsSum (n, p) ∈ s} :=
      (hlhs_meas hs).preimage measurable_prodMk_left
    have hm2 : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | rhsSum (n, p) ∈ s} :=
      (hrhs_meas hs).preimage measurable_prodMk_left
    change (μJ_pi.prod μU_pi) {p : (ℕ → ℝ) × (ℕ → ℝ) | lhsSum (n, p) ∈ s} =
      (μJ_pi.prod μU_pi) {p : (ℕ → ℝ) × (ℕ → ℝ) | rhsSum (n, p) ∈ s}
    rw [Measure.prod_apply_symm hm1, Measure.prod_apply_symm hm2]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good_uniform_tuple n] with u ⟨hu_mem, hu_inj⟩
    let x : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (t * u i)
    have hx_inj : InjOn x (Finset.range n) := by
      intro i hi j hj hij
      have hti : 0 < t * u i := mul_pos ht (hu_mem i (Finset.mem_range.mp hi)).1
      have htj : 0 < t * u j := mul_pos ht (hu_mem j (Finset.mem_range.mp hj)).1
      have hcoe : (x i : ℝ) = (x j : ℝ) := congrArg NNReal.toReal hij
      rw [Real.coe_toNNReal _ hti.le, Real.coe_toNNReal _ htj.le] at hcoe
      exact hu_inj hi hj (mul_left_cancel₀ ht.ne' hcoe)
    obtain ⟨perm, hperm⟩ := exists_perm_occTime_sum_dirac x hx_inj
    let perm_nat : Equiv.Perm ℕ :=
      { toFun := fun k ↦ if hk : k < n then (perm ⟨k, hk⟩).val else k
        invFun := fun k ↦ if hk : k < n then (perm.symm ⟨k, hk⟩).val else k
        left_inv := fun k ↦ by
          by_cases hk : k < n
          · simp [hk, (perm ⟨k, hk⟩).isLt]
          · simp [hk]
        right_inv := fun k ↦ by
          by_cases hk : k < n
          · simp [hk, (perm.symm ⟨k, hk⟩).isLt]
          · simp [hk] }
    have hcount_n : ⌊((Φ (n, u)) (Iic t.toNNReal)).toNNReal⌋₊ = n := by
      have hsum_phi : (Φ (n, u)) (Iic t.toNNReal) =
          ∑ i ∈ Finset.range n, Measure.dirac (x i) (Iic t.toNNReal) := by
        dsimp only [Φ, x]
        induction Finset.range n using Finset.induction with
        | empty => simp
        | insert a S ha ih => simp [Finset.sum_insert ha, ih]
      have hsum1 : (Φ (n, u)) (Iic t.toNNReal) = (n : ℝ≥0∞) := by
        rw [hsum_phi]
        have hall : ∀ i ∈ Finset.range n, Measure.dirac (x i) (Iic t.toNNReal) = 1 := fun i hi ↦ by
          rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem, Pi.one_apply]
          rw [mem_Iic, Real.toNNReal_le_iff_le_coe, Real.coe_toNNReal t ht.le]
          have hu1 := (hu_mem i (Finset.mem_range.mp hi)).2; nlinarith
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hsum1]; simp
    have hperm_j : μJ_pi.map (fun j : ℕ → ℝ ↦ j ∘ perm_nat.symm) = μJ_pi :=
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μJ) perm_nat.symm.injective
    have hset_eq : (fun j : ℕ → ℝ ↦ (j, u)) ⁻¹' {p : (ℕ → ℝ) × (ℕ → ℝ) | lhsSum (n, p) ∈ s} =
        (fun j : ℕ → ℝ ↦ j ∘ perm_nat.symm) ⁻¹'
          ((fun j : ℕ → ℝ ↦ (j, u)) ⁻¹' {p : (ℕ → ℝ) × (ℕ → ℝ) | rhsSum (n, p) ∈ s}) := by
      ext j
      simp only [mem_preimage, Set.mem_ofPred_eq, lhsSum, rhsSum, g, Ψ, lawranceArrivalSum,
        lawranceUniformSum]
      rw [hcount_n]
      suffices hsum_eq :
          (∑ k ∈ Finset.range n, j k * Real.exp (-b * (t - ((Φ (n, u)).occurrenceTime k).toReal))) =
            ∑ m ∈ Finset.range n, (j ∘ perm_nat.symm) m * Real.exp (-b * t * (1 - u m)) by
        rw [hsum_eq]
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv perm _ _ fun k ↦ ?_
      have hocc := hperm k
      dsimp only [Φ, x] at hocc
      rw [hocc, ENNReal.coe_toReal,
        Real.coe_toNNReal _ (mul_pos ht (hu_mem (perm k).val (perm k).isLt).1).le]
      have hsymm_val : perm_nat.symm (perm k) = k.val := by simp [perm_nat, (perm k).isLt]
      simp only [Function.comp_apply, hsymm_val]
      congr 2; ring
    have hm_rhs : MeasurableSet
        ((fun j : ℕ → ℝ ↦ (j, u)) ⁻¹' {p : (ℕ → ℝ) × (ℕ → ℝ) | rhsSum (n, p) ∈ s}) :=
      hm2.preimage measurable_prodMk_right
    have hperm_j_eval : μJ_pi ((fun j : ℕ → ℝ ↦ j ∘ perm_nat.symm) ⁻¹'
        ((fun j : ℕ → ℝ ↦ (j, u)) ⁻¹' {p : (ℕ → ℝ) × (ℕ → ℝ) | rhsSum (n, p) ∈ s})) =
      μJ_pi ((fun j : ℕ → ℝ ↦ (j, u)) ⁻¹' {p : (ℕ → ℝ) × (ℕ → ℝ) | rhsSum (n, p) ∈ s}) := by
      have h1 := Measure.map_apply
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (perm_nat.symm k)) hm_rhs (μ := μJ_pi)
      change (μJ_pi.map (fun j : ℕ → ℝ ↦ j ∘ perm_nat.symm)) _ = _ at h1
      rw [hperm_j] at h1
      exact h1.symm
    rw [hset_eq, hperm_j_eval]
  have hflip_U : μU_pi.map (fun u : ℕ → ℝ ↦ fun k ↦ 1 - u k) = μU_pi := by
    have hmp := Measure.infinitePi_map_pi (fun _ : ℕ ↦ uniformMeasure 0 1)
      (fun _ ↦ (by fun_prop : Measurable fun x : ℝ ↦ 1 - x))
    rw [hmp]; congr 1; funext _; exact map_uniformMeasure_one_sub
  let rhsSum₀ : ℕ × ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun q ↦ lawranceUniformSum b t q.1 q.2.1 q.2.2
  have hrhs₀_meas : Measurable rhsSum₀ := by
    dsimp only [rhsSum₀, lawranceUniformSum]
    refine measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_
    exact ((measurable_pi_apply k).comp measurable_fst).mul
      (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)))
  have hrhs_eq_rhs₀ : ((poissonMeasure r).prod (μJ_pi.prod μU_pi)).map rhsSum =
      ((poissonMeasure r).prod (μJ_pi.prod μU_pi)).map rhsSum₀ := by
    let T_flip : (ℕ × ((ℕ → ℝ) × (ℕ → ℝ))) → (ℕ × ((ℕ → ℝ) × (ℕ → ℝ))) := fun q ↦
      (q.1, (q.2.1, fun k ↦ 1 - q.2.2 k))
    have hT_meas : Measurable T_flip :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk
        (measurable_pi_iff.mpr fun k ↦ measurable_const.sub
          ((measurable_pi_apply k).comp measurable_snd.snd)))
    have hT_pres : ((poissonMeasure r).prod (μJ_pi.prod μU_pi)).map T_flip =
        (poissonMeasure r).prod (μJ_pi.prod μU_pi) := by
      have hflip1 : Measurable fun u : ℕ → ℝ ↦ fun k ↦ 1 - u k :=
        measurable_pi_iff.mpr fun k ↦ measurable_const (a := (1 : ℝ)).sub (measurable_pi_apply k)
      have h1 := Measure.map_prod_map (poissonMeasure r) (μJ_pi.prod μU_pi)
        (measurable_id : Measurable (id : ℕ → ℕ))
        (Measurable.prodMap (measurable_id : Measurable (id : (ℕ → ℝ) → (ℕ → ℝ))) hflip1)
      have h2 := Measure.map_prod_map μJ_pi μU_pi
        (measurable_id : Measurable (id : (ℕ → ℝ) → (ℕ → ℝ))) hflip1
      simp only [Measure.map_id, hflip_U] at h1 h2
      rw [← h2] at h1
      exact h1.symm
    have hflip_comp : rhsSum ∘ T_flip = rhsSum₀ := by
      ext q; simp [rhsSum, rhsSum₀, T_flip]
    nth_rw 1 [← hT_pres]
    rw [Measure.map_map hrhs_meas hT_meas, hflip_comp]
  let Ω_can := ℕ × ((ℕ → ℝ) × (ℕ → ℝ))
  let P_can : Measure Ω_can := (poissonMeasure r).prod (μJ_pi.prod μU_pi)
  have hJ_mp : MeasurePreserving (fun q : Ω_can ↦ q.2.1) P_can μJ_pi :=
    measurePreserving_fst.comp measurePreserving_snd
  have hU_mp : MeasurePreserving (fun q : Ω_can ↦ q.2.2) P_can μU_pi :=
    measurePreserving_snd.comp measurePreserving_snd
  have hcan_law : HasLaw rhsSum₀
      (compoundPoissonMeasure r
        ((μJ.prod (uniformMeasure 0 1)).map
          fun p : ℝ × ℝ ↦ p.1 * Real.exp (-b * t * p.2))) P_can := by
    refine hasLaw_lawranceUniformSum_compoundPoisson
      (N := fun q : Ω_can ↦ q.1) (J := fun k (q : Ω_can) ↦ q.2.1 k)
      (U := fun k (q : Ω_can) ↦ q.2.2 k)
      measurePreserving_fst.hasLaw ?_
      (fun k ↦ ((measurePreserving_eval_infinitePi _ k).comp hJ_mp).hasLaw)
      ?_ (fun k ↦ ((measurePreserving_eval_infinitePi _ k).comp hU_mp).hasLaw) ?_ ?_
    · change iIndepFun (fun k ↦ (fun f : ℕ → ℝ ↦ f k) ∘ fun q : Ω_can ↦ q.2.1) P_can
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map
        fun k ↦ (measurable_pi_apply k).comp hJ_mp.measurable,
        show (fun ω i ↦ ((fun f : ℕ → ℝ ↦ f i) ∘ fun q : Ω_can ↦ q.2.1) ω) =
          (fun q : Ω_can ↦ q.2.1) from rfl, hJ_mp.map_eq]
      dsimp only [μJ_pi]
      congr 1; funext k; rw [((measurePreserving_eval_infinitePi _ k).comp hJ_mp).map_eq]
    · change iIndepFun (fun k ↦ (fun f : ℕ → ℝ ↦ f k) ∘ fun q : Ω_can ↦ q.2.2) P_can
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map
        fun k ↦ (measurable_pi_apply k).comp hU_mp.measurable,
        show (fun ω i ↦ ((fun f : ℕ → ℝ ↦ f i) ∘ fun q : Ω_can ↦ q.2.2) ω) =
          (fun q : Ω_can ↦ q.2.2) from rfl, hU_mp.map_eq]
      dsimp only [μU_pi]
      congr 1; funext k; rw [((measurePreserving_eval_infinitePi _ k).comp hU_mp).map_eq]
    · rw [indepFun_iff_map_prod_eq_prod_map_map
        hJ_mp.measurable.aemeasurable hU_mp.measurable.aemeasurable,
        hJ_mp.map_eq, hU_mp.map_eq]
      exact measurePreserving_snd.map_eq
    · have hind12 : IndepFun (fun q : Ω_can ↦ q.1) (fun q : Ω_can ↦ q.2) P_can := by
        rw [indepFun_iff_map_prod_eq_prod_map_map
          measurable_fst.aemeasurable measurable_snd.aemeasurable,
          measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
        exact Measure.map_id
      exact hind12.comp measurable_id (measurable_pi_iff.mpr fun k ↦
        ((measurable_pi_apply k).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd))
  have hmeas_arr : AEMeasurable (fun ω ↦ lawranceArrivalSum b t (N ω) (fun k ↦ J k ω)) P :=
    (hg_meas.comp (hN_restr_meas.prodMk (measurable_pi_iff.mpr hJ_meas))).aemeasurable.congr
      h_ae_eq_restr.symm
  refine ⟨hmeas_arr, ?_⟩
  rw [hlaw_g, ← hΨ_map, Measure.map_map hg_meas hΨ_meas,
    show g ∘ Ψ = lhsSum from rfl, hlhs_eq_rhs, hrhs_eq_rhs₀, hcan_law.map_eq]

/-- **Lawrance's identity (`alpha0`, `eq:law`)**: for a homogeneous Poisson random measure $N$ on
$\mathbb{R}_{\ge 0}$ of rate $\lambda > 0$ independent of i.i.d. jumps $(J_k)$ with law $\mu_J$,
and an independent Poisson random variable $N' \sim \mathrm{Pois}(\lambda t)$ with i.i.d. jumps
$(J'_k) \sim \mu_J$ and i.i.d. uniform variables $(U'_k) \sim \mathrm{Unif}(0, 1)$,
$$\sum_{k=0}^{N([0, t])-1} J_k e^{-b(t - \tau_k)}
  \stackrel{d}{=} \sum_{k=0}^{N'-1} J'_k e^{-b t U'_k}.$$ -/
theorem lawrance_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {lam b t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    {μJ : Measure ℝ} [IsProbabilityMeasure μJ]
    {N : Ω → Measure ℝ≥0} {J : ℕ → Ω → ℝ}
    (hN : IsPoissonRandomMeasure P N ((ENNReal.ofReal lam) • TauCeti.nnvolume))
    (hJ : iIndepFun J P) (hJ_law : ∀ k, HasLaw (J k) μJ P)
    (hNJ : IndepFun N (fun ω k ↦ J k ω) P)
    {N' : Ω' → ℕ} {J' U' : ℕ → Ω' → ℝ}
    (hN' : HasLaw N' (poissonMeasure (Real.toNNReal (lam * t))) P')
    (hJ' : iIndepFun J' P') (hJ'_law : ∀ k, HasLaw (J' k) μJ P')
    (hU' : iIndepFun U' P') (hU'_law : ∀ k, HasLaw (U' k) (uniformMeasure 0 1) P')
    (hJU' : IndepFun (fun ω k ↦ J' k ω) (fun ω k ↦ U' k ω) P')
    (hN'_JU' : IndepFun N' (fun ω k ↦ (J' k ω, U' k ω)) P') :
    IdentDistrib
      (fun ω ↦ lawranceArrivalSum b t (N ω) (fun k ↦ J k ω))
      (fun ω' ↦ lawranceUniformSum b t (N' ω') (fun k ↦ J' k ω') (fun k ↦ U' k ω')) P P' :=
  (hasLaw_lawranceArrivalSum_compoundPoisson hlam ht hN hJ hJ_law hNJ).identDistrib
    (hasLaw_lawranceUniformSum_compoundPoisson hN' hJ' hJ'_law hU' hU'_law hJU' hN'_JU')

/-- **Compound-Poisson OU transition law via Lawrance's representation (`eq:cp:bdlp`, `eq:law`)**:
for an OU process with time scale $T > 0$, rate $b > 0$, and compound-Poisson BDLP Lévy density
$\nu_L(x) = T \lambda f_J(x)$ ($\lambda > 0$, jump PDF $f_J$ supported on $(0, \infty)$ with jump
law $\mu_J$), the pure-jump OU transition innovation law at time $t > 0$ equals
$\mathrm{CP}(\lambda t,\, \mu_J \otimes \mathrm{Unif}(0,1) \circ ((x, u) \mapsto x e^{-b t u}))$. -/
theorem ouCompoundPoissonTransition_eq_lawranceUniform {T b t lam : ℝ}
    (hT : 0 < T) (hb : 0 < b) (ht : 0 < t) (hlam : 0 < lam)
    {fJ : ℝ → ℝ} (hfJ_meas : Measurable fJ) (hfJ_nn : ∀ x, 0 ≤ fJ x)
    (hfJ_zero : ∀ x ≤ 0, fJ x = 0) (hfJ_int : IntegrableOn fJ (Ioi 0))
    (hfJ_one : ∫ x in Ioi (0 : ℝ), fJ x = 1) :
    let νL : ℝ → ℝ := fun x ↦ T * lam * fJ x
    let μJ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (fJ x)
    have hνL_meas : Measurable νL := measurable_const.mul hfJ_meas
    have hνL_nn : ∀ x, 0 ≤ νL x := fun x ↦ mul_nonneg (by positivity) (hfJ_nn x)
    have hνL_zero : ∀ x ≤ 0, νL x = 0 := fun x hx ↦ by simp [νL, hfJ_zero x hx]
    have hsubL : IsSubordinatorLevyMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (νL x)) := by
      rw [isSubordinatorLevyMeasure_withDensity_iff hνL_meas hνL_nn hνL_zero]
      have hint_νL : IntegrableOn νL (Ioi 0) := hfJ_int.const_mul (T * lam)
      refine hint_νL.bdd_mul (c := 1)
        (measurable_id.inf measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (le_min hx.le zero_le_one)]
      exact min_le_right x 1
    have hsubZ := isSubordinatorLevyMeasure_ouTransitionLevyDensity hνL_meas hνL_nn hνL_zero
      hsubL hT hb ht.le
    pureJumpLevyMeasure 0
        (volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x))
        (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsubZ).2 =
      compoundPoissonMeasure (Real.toNNReal (lam * t))
        ((μJ.prod (uniformMeasure 0 1)).map fun p : ℝ × ℝ ↦ p.1 * Real.exp (-b * t * p.2)) := by
  intro νL μJ hνL_meas hνL_nn hνL_zero hsubL hsubZ
  have hfJ_int_univ : Integrable fJ := by
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
    refine (integrableOn_zero.congr_fun
      (fun x hx ↦ (hfJ_zero x hx).symm) measurableSet_Iic).union hfJ_int
  have hμJ_prob : IsProbabilityMeasure μJ := by
    refine ⟨?_⟩
    dsimp only [μJ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfJ_int_univ (ae_of_all _ hfJ_nn),
      ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrableOn_zero.congr_fun (fun x hx ↦ (hfJ_zero x hx).symm) measurableSet_Iic) hfJ_int,
      setIntegral_eq_zero_of_forall_eq_zero hfJ_zero, zero_add, hfJ_one, ENNReal.ofReal_one]
  let νZ : Measure ℝ :=
    volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)
  have hfvZ : IsFiniteVariationLevyMeasure νZ :=
    (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsubZ).2
  let μJump : Measure ℝ :=
    (μJ.prod (uniformMeasure 0 1)).map fun p : ℝ × ℝ ↦ p.1 * Real.exp (-b * t * p.2)
  have hφ_meas : Measurable fun p : ℝ × ℝ ↦ p.1 * Real.exp (-b * t * p.2) := by fun_prop
  have hμJump_prob : IsProbabilityMeasure μJump :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_pureJumpLevyMeasure 0 νZ hfvZ u, pureJumpCharFun_def,
    charFun_compoundPoissonMeasure (Real.toNNReal (lam * t)) μJump u]
  congr 1
  rw [Complex.ofReal_one, one_mul,
    ← pureJumpCharExp_ouTransition hνL_meas hνL_nn hνL_zero hsubL hT hb ht.le u]
  have hνL_smul : (volume.withDensity fun x ↦ ENNReal.ofReal (νL x)) =
      ENNReal.ofReal (T * lam) • μJ := by
    ext s hs
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul _ hfJ_meas.ennreal_ofReal]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hcexp_s : ∀ s : ℝ,
      pureJumpCharExp (volume.withDensity fun x ↦ ENNReal.ofReal (νL x)) 0
        (u * Real.exp (-b * s)) =
      ((T * lam : ℝ) : ℂ) *
        ∫ x, (Complex.exp (Complex.I * x * (u * Real.exp (-b * s))) - 1) ∂μJ := by
    intro s
    rw [hνL_smul, pureJumpCharExp_def]
    have hfv_smul : IsFiniteVariationLevyMeasure (ENNReal.ofReal (T * lam) • μJ) :=
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp (hνL_smul ▸ hsubL)).2
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
      Complex.ofReal_mul]
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_add]
    congr 2; ext x; ring
  simp_rw [hcexp_s]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.le]
  have h_int_prod : Integrable
      (Function.uncurry fun (s x : ℝ) ↦
        Complex.exp (Complex.I * x * (u * Real.exp (-b * s))) - 1)
      ((volume.restrict (Ioc 0 t)).prod μJ) := by
    have hfin_vol : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound (by fun_prop) 2 (Eventually.of_forall fun p ↦ ?_)
    have hnorm1 : ‖Complex.exp (Complex.I * p.2 * (u * Real.exp (-b * p.1)))‖ = 1 := by
      have harg : Complex.I * (p.2 : ℂ) * ((u : ℂ) * (Real.exp (-b * p.1) : ℂ)) =
          Complex.I * ((p.2 * (u * Real.exp (-b * p.1)) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    calc ‖Function.uncurry
          (fun (s x : ℝ) ↦ Complex.exp (Complex.I * x * (u * Real.exp (-b * s))) - 1) p‖
        ≤ ‖Complex.exp (Complex.I * p.2 * (u * Real.exp (-b * p.1)))‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [hnorm1, norm_one]; norm_num
  have hfin_vol : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  rw [MeasureTheory.integral_integral_swap h_int_prod]
  have hinner : ∀ x : ℝ,
      (∫ s in Ioc (0 : ℝ) t, (Complex.exp (Complex.I * x * (u * Real.exp (-b * s))) - 1)) =
      (t : ℂ) * ∫ v, (Complex.exp (Complex.I * (x * Real.exp (-b * t * v)) * u) - 1)
        ∂uniformMeasure 0 1 := by
    intro x
    rw [← intervalIntegral.integral_of_le ht.le]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ Complex.exp (Complex.I * x * (u * Real.exp (-b * s))) - 1) ht.ne'
      (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [mul_zero, mul_one, Complex.real_smul] at hsub
    have hmul_t : (t : ℂ) *
        ∫ v in (0 : ℝ)..1, (Complex.exp (Complex.I * x * (u * Real.exp (-b * (t * v)))) - 1) =
        ∫ s in (0 : ℝ)..t, (Complex.exp (Complex.I * x * (u * Real.exp (-b * s))) - 1) := by
      rw [hsub, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne',
        Complex.ofReal_one, one_mul]
    rw [← hmul_t, integral_uniformMeasure zero_le_one]
    simp only [sub_zero, inv_one, one_smul]
    congr 1; refine intervalIntegral.integral_congr fun v _ ↦ ?_; congr 2; push_cast; ring
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  have h_prod_ju : Integrable
      (fun q : ℝ × ℝ ↦ Complex.exp (Complex.I * (q.1 * Real.exp (-b * t * q.2)) * u) - 1)
      (μJ.prod (uniformMeasure 0 1)) := by
    refine Integrable.of_bound (by fun_prop) 2 (Eventually.of_forall fun q ↦ ?_)
    have hnorm1 : ‖Complex.exp (Complex.I * (q.1 * Real.exp (-b * t * q.2)) * u)‖ = 1 := by
      have harg : Complex.I * ((q.1 : ℂ) * (Real.exp (-b * t * q.2) : ℂ)) * (u : ℂ) =
          Complex.I * (((q.1 * Real.exp (-b * t * q.2)) * u : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    calc ‖Complex.exp (Complex.I * (q.1 * Real.exp (-b * t * q.2)) * u) - 1‖
        ≤ ‖Complex.exp (Complex.I * (q.1 * Real.exp (-b * t * q.2)) * u)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [hnorm1, norm_one]; norm_num
  have hchar_sub : charFun μJump u - 1 =
      ∫ y, (Complex.exp (Complex.I * y * u) - 1) ∂μJump := by
    rw [charFun_apply_real, integral_sub
      (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
        have harg : Complex.I * (y : ℂ) * (u : ℂ) = Complex.I * ((y * u : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_I_mul_ofReal]))
      (integrable_const 1), integral_const]
    simp only [probReal_univ, one_smul]
    congr 2; ext y; congr 1; ring
  have hmap_int : (∫ q : ℝ × ℝ,
        (Complex.exp (Complex.I * ((q.1 * Real.exp (-b * t * q.2) : ℝ) : ℂ) * u) - 1)
          ∂(μJ.prod (uniformMeasure 0 1))) =
      ∫ y, (Complex.exp (Complex.I * y * u) - 1) ∂μJump :=
    (MeasureTheory.integral_map (f := fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)) - 1)
      hφ_meas.aemeasurable (by fun_prop)).symm
  simp only [Complex.ofReal_mul] at hmap_int
  rw [← MeasureTheory.integral_prod _ h_prod_ju, hmap_int, hchar_sub,
    Real.coe_toNNReal (lam * t) (mul_nonneg hlam.le ht.le), Complex.ofReal_mul]
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  calc (1 / (T : ℂ)) * (((T : ℂ) * (lam : ℂ)) * ((t : ℂ) *
        ∫ y, (Complex.exp (Complex.I * y * u) - 1) ∂μJump))
      = ((T : ℂ) / (T : ℂ)) * (((lam : ℂ) * (t : ℂ)) *
          ∫ y, (Complex.exp (Complex.I * y * u) - 1) ∂μJump) := by ring
    _ = ↑(lam * t) * ∫ y, (Complex.exp (Complex.I * y * u) - 1) ∂μJump := by
          rw [div_self hT_ne, one_mul, Complex.ofReal_mul]

end LawranceIdentity

end Papers.arxiv_2011_09147

end
