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

public import Papers.arxiv_2004_12308.Model
public import Papers.arxiv_2004_12308.Preliminaries
public import Papers.arxiv_2004_12308.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Caputo Well-Posedness and Equivalence for the Fractional SEIHDR Model

Establishes the exact equivalence between mild Volterra integral solutions (`IsSEIHDRVolterraSolOn`)
and pointwise Caputo-differentiable solutions (`IsSEIHDRCaputoSolOn`) for $0 < \alpha < 1$ under
local Lipschitz regularity of the time-varying rates $\lambda_k, \kappa_k$, together with the
pointwise Caputo formulation of Theorem 3.1 on $[0, T]$ and $[0, \infty)$, a unified
$0 < \alpha \le 1$ Theorem 3.1 covering both $0 < \alpha < 1$ (`IsSEIHDRCaputoSolOn`) and
$\alpha = 1$ (`HasDerivWithinAt`), and a concrete non-vacuous witness using Section 4's smooth
exponential rate parameterizations.

## Main declarations

- `Papers.arxiv_2004_12308.locallyLipschitzOn_seihdrVecRhs`: local Lipschitz continuity of
  `(t, v) ↦ seihdrVecRhs p t v` when $\lambda_k, \kappa_k$ are locally Lipschitz.
- `Papers.arxiv_2004_12308.isSEIHDRCaputoSolOn_Icc_iff_isSEIHDRVolterraSolOn`,
  `Papers.arxiv_2004_12308.isSEIHDRCaputoSolOn_Ici_iff_isSEIHDRVolterraSolOn`: equivalence
  between pointwise Caputo and mild Volterra SEIHDR solutions for $0 < \alpha < 1$.
- `Papers.arxiv_2004_12308.existsUnique_seihdrCaputoSolOn_Icc`,
  `Papers.arxiv_2004_12308.existsUnique_seihdrCaputoSolOn_Ici`,
  `Papers.arxiv_2004_12308.existsUnique_seihdrCaputoSolOn_Ici_of_nontrivial`: Theorem 3.1 for
  pointwise Caputo solutions ($0 < \alpha < 1$).
- `Papers.arxiv_2004_12308.existsUnique_seihdrSolOn_Ici`: unified Theorem 3.1 for
  $0 < \alpha \le 1$.
- `Papers.arxiv_2004_12308.sampleSEIHDR_global_caputo_wellPosed`: concrete Caputo well-posedness
  witness on `sampleSEIHDRParams`.

## Source correspondence

* `ND_luzhenzhen-submitted_version.tex` (`arXiv:2004.12308v1`):
  - Section 2.2 (lines 179–186) & Section 3.1 (Theorem 3.1, lines 207–245):
    `IsSEIHDRCaputoSolOn`, `existsUnique_seihdrCaputoSolOn_*`, `existsUnique_seihdrSolOn_Ici`.
  - Section 4 (line 323): `locallyLipschitzOn_expRecoveryRate`, `locallyLipschitzOn_expDeathRate`,
    `sampleSEIHDR_global_caputo_wellPosed`.
-/

public section

namespace Papers.arxiv_2004_12308

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

noncomputable section

private lemma norm_seihdrVecRhs_sub_time_le {n : ℕ} (p : SEIHDRParams n) {t₁ t₂ R C : ℝ}
    {v : Fin n → Fin 6 → ℝ} (hC : 0 ≤ C) (hv : ∀ k, |v k 3| ≤ R)
    (hC_ge : ∀ k, (|p.lam k t₁ - p.lam k t₂| + |p.κ k t₁ - p.κ k t₂|) * R ≤ C) :
    ‖seihdrVecRhs p t₁ v - seihdrVecRhs p t₂ v‖ ≤ C := by
  rw [pi_norm_le_iff_of_nonneg hC]; intro k
  rw [pi_norm_le_iff_of_nonneg hC]; intro c
  have hk_le := hC_ge k
  fin_cases c
  · change |seihdrVecRhs p t₁ v k 0 - seihdrVecRhs p t₂ v k 0| ≤ C
    simp only [seihdrVecRhs_apply_0, sub_self, abs_zero]; exact hC
  · change |seihdrVecRhs p t₁ v k 1 - seihdrVecRhs p t₂ v k 1| ≤ C
    simp only [seihdrVecRhs_apply_1, sub_self, abs_zero]; exact hC
  · change |seihdrVecRhs p t₁ v k 2 - seihdrVecRhs p t₂ v k 2| ≤ C
    simp only [seihdrVecRhs_apply_2, sub_self, abs_zero]; exact hC
  · change |seihdrVecRhs p t₁ v k 3 - seihdrVecRhs p t₂ v k 3| ≤ C
    simp only [seihdrVecRhs_apply_3]
    rw [show (p.δ k * v k 2 - p.lam k t₁ * v k 3 - p.κ k t₁ * v k 3) -
        (p.δ k * v k 2 - p.lam k t₂ * v k 3 - p.κ k t₂ * v k 3) =
        ((p.lam k t₂ - p.lam k t₁) + (p.κ k t₂ - p.κ k t₁)) * v k 3 by ring, abs_mul]
    calc |p.lam k t₂ - p.lam k t₁ + (p.κ k t₂ - p.κ k t₁)| * |v k 3|
        ≤ (|p.lam k t₁ - p.lam k t₂| + |p.κ k t₁ - p.κ k t₂|) * R :=
          mul_le_mul ((abs_add_le _ _).trans_eq (by
            rw [abs_sub_comm (p.lam k t₂), abs_sub_comm (p.κ k t₂)]))
            (hv k) (abs_nonneg _) (by positivity)
      _ ≤ C := hk_le
  · change |seihdrVecRhs p t₁ v k 4 - seihdrVecRhs p t₂ v k 4| ≤ C
    simp only [seihdrVecRhs_apply_4, ← sub_mul, abs_mul]
    exact (mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) (hv k) (abs_nonneg _)
      (by positivity)).trans hk_le
  · change |seihdrVecRhs p t₁ v k 5 - seihdrVecRhs p t₂ v k 5| ≤ C
    simp only [seihdrVecRhs_apply_5]
    rw [show (p.μ₁ k * v k 1 + p.μ₂ k * v k 2 + p.κ k t₁ * v k 3) -
        (p.μ₁ k * v k 1 + p.μ₂ k * v k 2 + p.κ k t₂ * v k 3) =
        (p.κ k t₁ - p.κ k t₂) * v k 3 by ring, abs_mul]
    exact (mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) (hv k) (abs_nonneg _)
      (by positivity)).trans hk_le

private lemma mem_closedBall_zero_of_mem_closedBall_one {E : Type*} [SeminormedAddCommGroup E]
    {v₀ v : E} (hv : v ∈ Metric.closedBall v₀ 1) :
    v ∈ Metric.closedBall (0 : E) (‖v₀‖ + 1) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_closedBall, dist_eq_norm] at hv
  calc ‖v‖ = ‖(v - v₀) + v₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - v₀‖ + ‖v₀‖ := norm_add_le _ _
    _ ≤ ‖v₀‖ + 1 := by linarith

private lemma abs_coord_three_le_of_mem_closedBall {n : ℕ} {v : Fin n → Fin 6 → ℝ} {R : ℝ}
    (hv : v ∈ Metric.closedBall (0 : Fin n → Fin 6 → ℝ) R) (k : Fin n) :
    |v k 3| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  exact (Real.norm_eq_abs _).symm.trans_le
    ((norm_le_pi_norm (v k) 3).trans ((norm_le_pi_norm v k).trans hv))

/-- Local Lipschitz continuity of `(t, v) ↦ seihdrVecRhs p t v` on `I ×ˢ Set.univ` whenever
`I ⊆ Ici 0` and each $\lambda_k, \kappa_k$ is locally Lipschitz on `I`. -/
theorem locallyLipschitzOn_seihdrVecRhs {n : ℕ} {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    {I : Set ℝ} (hI : I ⊆ Ici 0) (hlam : ∀ k, LocallyLipschitzOn I (p.lam k))
    (hκ : ∀ k, LocallyLipschitzOn I (p.κ k)) :
    LocallyLipschitzOn (I ×ˢ Set.univ) (Function.uncurry (seihdrVecRhs p)) := by
  intro ⟨t₀, v₀⟩ ⟨ht₀, _⟩
  let R : ℝ := ‖v₀‖ + 1
  have hR : 0 ≤ R := by positivity
  choose Klam slam hslam hKlam using fun k ↦ hlam k ht₀
  choose Kκ sκ hsκ hKκ using fun k ↦ hκ k ht₀
  let s_t : Set ℝ := (⋂ k, slam k ∩ sκ k) ∩ I
  have hs_t : s_t ∈ 𝓝[I] t₀ := inter_mem
    (Filter.iInter_mem.mpr fun k ↦ inter_mem (hslam k) (hsκ k)) self_mem_nhdsWithin
  obtain ⟨u, hu_open, hu_mem, hu_sub⟩ := mem_nhdsWithin.mp hs_t
  have hs_prod : s_t ×ˢ Metric.closedBall v₀ 1 ∈ 𝓝[I ×ˢ Set.univ] (t₀, v₀) :=
    mem_nhdsWithin.mpr ⟨u ×ˢ Metric.ball v₀ 1, hu_open.prod Metric.isOpen_ball,
      ⟨hu_mem, Metric.mem_ball_self zero_lt_one⟩,
      fun ⟨t, v⟩ ⟨⟨ht, hv⟩, ⟨htI, _⟩⟩ ↦ ⟨hu_sub ⟨ht, htI⟩, Metric.ball_subset_closedBall hv⟩⟩
  let LtR : ℝ := (∑ k : Fin n, ((Klam k : ℝ) + Kκ k)) * R
  have hLtR_nn : 0 ≤ LtR := by positivity
  let Lt : ℝ≥0 := ⟨LtR, hLtR_nn⟩
  let Lv : ℝ≥0 := seihdrBoxLip p (fun _ ↦ R)
  refine ⟨Lt + Lv, s_t ×ˢ Metric.closedBall v₀ 1, hs_prod, fun ⟨t₁, v₁⟩ h₁ ⟨t₂, v₂⟩ h₂ ↦ ?_⟩
  have hv₁ : v₁ ∈ Metric.closedBall (0 : Fin n → Fin 6 → ℝ) R :=
    mem_closedBall_zero_of_mem_closedBall_one h₁.2
  have hv₂ : v₂ ∈ Metric.closedBall (0 : Fin n → Fin 6 → ℝ) R :=
    mem_closedBall_zero_of_mem_closedBall_one h₂.2
  have hv₁_3 : ∀ k, |v₁ k 3| ≤ R := abs_coord_three_le_of_mem_closedBall hv₁
  have ht_lip : ‖seihdrVecRhs p t₁ v₁ - seihdrVecRhs p t₂ v₁‖ ≤ LtR * dist t₁ t₂ :=
    norm_seihdrVecRhs_sub_time_le p (mul_nonneg hLtR_nn dist_nonneg) hv₁_3 fun k ↦ by
      have hlam_k : |p.lam k t₁ - p.lam k t₂| ≤ (Klam k : ℝ) * dist t₁ t₂ := by
        rw [← Real.dist_eq]
        exact (hKlam k).dist_le_mul _ (mem_iInter.mp h₁.1.1 k).1 _ (mem_iInter.mp h₂.1.1 k).1
      have hκ_k : |p.κ k t₁ - p.κ k t₂| ≤ (Kκ k : ℝ) * dist t₁ t₂ := by
        rw [← Real.dist_eq]
        exact (hKκ k).dist_le_mul _ (mem_iInter.mp h₁.1.1 k).2 _ (mem_iInter.mp h₂.1.1 k).2
      have hk_le : ((Klam k : ℝ) + Kκ k) * R ≤ LtR := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun m : Fin n ↦ ((Klam m : ℝ) + Kκ m))
          (fun m _ ↦ by positivity) (Finset.mem_univ k)) hR
      calc (|p.lam k t₁ - p.lam k t₂| + |p.κ k t₁ - p.κ k t₂|) * R
          ≤ ((Klam k : ℝ) * dist t₁ t₂ + (Kκ k : ℝ) * dist t₁ t₂) * R :=
            mul_le_mul_of_nonneg_right (add_le_add hlam_k hκ_k) hR
        _ = ((Klam k : ℝ) + Kκ k) * R * dist t₁ t₂ := by ring
        _ ≤ LtR * dist t₁ t₂ := mul_le_mul_of_nonneg_right hk_le dist_nonneg
  have hv_lip : ‖seihdrVecRhs p t₂ v₁ - seihdrVecRhs p t₂ v₂‖ ≤ (Lv : ℝ) * dist v₁ v₂ := by
    rw [← dist_eq_norm]
    exact (lipschitzOnWith_seihdrVecRhs_closedBall hp hR (hI h₂.1.2)).dist_le_mul v₁ hv₁ v₂ hv₂
  have hdist_le :
      dist (seihdrVecRhs p t₁ v₁) (seihdrVecRhs p t₂ v₂) ≤
        ((Lt + Lv : ℝ≥0) : ℝ) * dist (t₁, v₁) (t₂, v₂) := by
    rw [dist_eq_norm]
    have h1 : dist t₁ t₂ ≤ dist (t₁, v₁) (t₂, v₂) := le_max_left _ _
    have h2 : dist v₁ v₂ ≤ dist (t₁, v₁) (t₂, v₂) := le_max_right _ _
    calc ‖seihdrVecRhs p t₁ v₁ - seihdrVecRhs p t₂ v₂‖
        ≤ ‖seihdrVecRhs p t₁ v₁ - seihdrVecRhs p t₂ v₁‖ +
            ‖seihdrVecRhs p t₂ v₁ - seihdrVecRhs p t₂ v₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ LtR * dist t₁ t₂ + (Lv : ℝ) * dist v₁ v₂ := add_le_add ht_lip hv_lip
      _ ≤ LtR * dist (t₁, v₁) (t₂, v₂) + (Lv : ℝ) * dist (t₁, v₁) (t₂, v₂) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hLtR_nn) (mul_le_mul_of_nonneg_left h2 Lv.2)
      _ = ((Lt + Lv : ℝ≥0) : ℝ) * dist (t₁, v₁) (t₂, v₂) := by
          rw [NNReal.coe_add, show (Lt : ℝ) = LtR from rfl]; ring
  calc edist (Function.uncurry (seihdrVecRhs p) (t₁, v₁))
          (Function.uncurry (seihdrVecRhs p) (t₂, v₂))
      = ENNReal.ofReal (dist (seihdrVecRhs p t₁ v₁) (seihdrVecRhs p t₂ v₂)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (((Lt + Lv : ℝ≥0) : ℝ) * dist (t₁, v₁) (t₂, v₂)) :=
        ENNReal.ofReal_le_ofReal hdist_le
    _ = ((Lt + Lv : ℝ≥0) : ENNReal) * edist (t₁, v₁) (t₂, v₂) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, edist_dist]

/-- Volterra-to-Caputo implication on `[0, T]` for $0 < \alpha < 1$ when $\lambda_k, \kappa_k$
are locally Lipschitz on `[0, T]`. -/
theorem IsSEIHDRVolterraSolOn.isSEIHDRCaputoSolOn_Icc {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (hα1 : p.α < 1) {T : ℝ} (hT : 0 ≤ T)
    (hlam : ∀ k, LocallyLipschitzOn (Icc 0 T) (p.lam k))
    (hκ : ∀ k, LocallyLipschitzOn (Icc 0 T) (p.κ k)) {x₀ : Fin n → CityState}
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ x) :
    IsSEIHDRCaputoSolOn p (Icc 0 T) x₀ x := by
  rw [isSEIHDRCaputoSolOn_def]; rw [isSEIHDRVolterraSolOn_def] at hx
  exact IsNonautonomousVolterraSolOn.isNonautonomousCaputoSolOn_Icc hp.hα_pos hα1 hT
    (locallyLipschitzOn_seihdrVecRhs hp Icc_subset_Ici_self hlam hκ) hx

/-- Volterra-to-Caputo implication on `[0, ∞)` for $0 < \alpha < 1$ when $\lambda_k, \kappa_k$
are locally Lipschitz on `[0, ∞)`. -/
theorem IsSEIHDRVolterraSolOn.isSEIHDRCaputoSolOn_Ici {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (hα1 : p.α < 1)
    (hlam : ∀ k, LocallyLipschitzOn (Ici 0) (p.lam k))
    (hκ : ∀ k, LocallyLipschitzOn (Ici 0) (p.κ k)) {x₀ : Fin n → CityState}
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x) :
    IsSEIHDRCaputoSolOn p (Ici 0) x₀ x := by
  rw [isSEIHDRCaputoSolOn_def]; rw [isSEIHDRVolterraSolOn_def] at hx
  exact IsNonautonomousVolterraSolOn.isNonautonomousCaputoSolOn_Ici hp.hα_pos hα1
    (locallyLipschitzOn_seihdrVecRhs hp Subset.rfl hlam hκ) hx

/-- **Equivalence between pointwise Caputo and mild Volterra SEIHDR solutions on `[0, T]`**
for $0 < \alpha < 1$ and locally Lipschitz $\lambda_k, \kappa_k$. -/
theorem isSEIHDRCaputoSolOn_Icc_iff_isSEIHDRVolterraSolOn {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (hα1 : p.α < 1) {T : ℝ} (hT : 0 ≤ T)
    (hlam : ∀ k, LocallyLipschitzOn (Icc 0 T) (p.lam k))
    (hκ : ∀ k, LocallyLipschitzOn (Icc 0 T) (p.κ k))
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState} :
    IsSEIHDRCaputoSolOn p (Icc 0 T) x₀ x ↔ IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ x :=
  ⟨fun hx ↦ hx.isSEIHDRVolterraSolOn hp.hα_pos hα1 ⟨le_rfl, hT⟩ Icc_subset_Ici_self,
   fun hx ↦ hx.isSEIHDRCaputoSolOn_Icc hp hα1 hT hlam hκ⟩

/-- **Equivalence between pointwise Caputo and mild Volterra SEIHDR solutions on `[0, ∞)`**
for $0 < \alpha < 1$ and locally Lipschitz $\lambda_k, \kappa_k$. -/
theorem isSEIHDRCaputoSolOn_Ici_iff_isSEIHDRVolterraSolOn {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (hα1 : p.α < 1)
    (hlam : ∀ k, LocallyLipschitzOn (Ici 0) (p.lam k))
    (hκ : ∀ k, LocallyLipschitzOn (Ici 0) (p.κ k))
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState} :
    IsSEIHDRCaputoSolOn p (Ici 0) x₀ x ↔ IsSEIHDRVolterraSolOn p (Ici 0) x₀ x :=
  ⟨fun hx ↦ hx.isSEIHDRVolterraSolOn hp.hα_pos hα1 self_mem_Ici Subset.rfl,
   fun hx ↦ hx.isSEIHDRCaputoSolOn_Ici hp hα1 hlam hκ⟩

/-- **Theorem 3.1 (Pointwise Caputo formulation on `[0, T]`, $0 < \alpha < 1$)**: global
existence, uniqueness, componentwise nonnegativity, exact population conservation, and uniform
boundedness of pointwise Caputo-differentiable SEIHDR solutions on $[0, T]$. -/
theorem existsUnique_seihdrCaputoSolOn_Icc {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (hα1 : p.α < 1) {T : ℝ} (hT : 0 ≤ T)
    (hlam : ∀ k, LocallyLipschitzOn (Icc 0 T) (p.lam k))
    (hκ : ∀ k, LocallyLipschitzOn (Icc 0 T) (p.κ k))
    {x₀ : Fin n → CityState} (hx₀ : ∀ k, (x₀ k).Nonneg) :
    ∃ x : ℝ → Fin n → CityState,
      IsSEIHDRCaputoSolOn p (Icc 0 T) x₀ x ∧
      (∀ t ∈ Icc 0 T, ∀ k,
        (x t k).Nonneg ∧ (x t k).total = (x₀ k).total ∧ (x t k).BoundedBy (x₀ k).total) ∧
      (∀ y : ℝ → Fin n → CityState,
        IsSEIHDRCaputoSolOn p (Icc 0 T) x₀ y → EqOn y x (Icc 0 T)) := by
  obtain ⟨x, hx_vol, hx_bd, hx_uniq⟩ := existsUnique_seihdrVolterraSolOn_Icc hp hT hx₀
  exact ⟨x, hx_vol.isSEIHDRCaputoSolOn_Icc hp hα1 hT hlam hκ, hx_bd, fun y hy ↦
    hx_uniq y (hy.isSEIHDRVolterraSolOn hp.hα_pos hα1 ⟨le_rfl, hT⟩ Icc_subset_Ici_self)⟩

/-- **Theorem 3.1 (Pointwise Caputo formulation on `[0, ∞)`, $0 < \alpha < 1$)**: global
existence, uniqueness, componentwise nonnegativity, exact population conservation, and uniform
boundedness of pointwise Caputo-differentiable SEIHDR solutions on $[0, \infty)$. -/
theorem existsUnique_seihdrCaputoSolOn_Ici {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (hα1 : p.α < 1)
    (hlam : ∀ k, LocallyLipschitzOn (Ici 0) (p.lam k))
    (hκ : ∀ k, LocallyLipschitzOn (Ici 0) (p.κ k))
    {x₀ : Fin n → CityState} (hx₀ : ∀ k, (x₀ k).Nonneg) :
    ∃ x : ℝ → Fin n → CityState,
      IsSEIHDRCaputoSolOn p (Ici 0) x₀ x ∧
      (∀ t ∈ Ici 0, ∀ k,
        (x t k).Nonneg ∧ (x t k).total = (x₀ k).total ∧ (x t k).BoundedBy (x₀ k).total) ∧
      (∀ y : ℝ → Fin n → CityState,
        IsSEIHDRCaputoSolOn p (Ici 0) x₀ y → EqOn y x (Ici 0)) := by
  obtain ⟨x, hx_vol, hx_bd, hx_uniq⟩ := existsUnique_seihdrVolterraSolOn_Ici hp hx₀
  exact ⟨x, hx_vol.isSEIHDRCaputoSolOn_Ici hp hα1 hlam hκ, hx_bd, fun y hy ↦
    hx_uniq y (hy.isSEIHDRVolterraSolOn hp.hα_pos hα1 self_mem_Ici Subset.rfl)⟩

/-- Specialization of the pointwise Caputo Theorem 3.1 ($0 < \alpha < 1$) to nontrivial initial
states $X_k(0) \ge (\not\equiv) 0$ with $N_k = (x_{0,k}).\mathrm{total}$. -/
theorem existsUnique_seihdrCaputoSolOn_Ici_of_nontrivial {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (hα1 : p.α < 1)
    (hlam : ∀ k, LocallyLipschitzOn (Ici 0) (p.lam k))
    (hκ : ∀ k, LocallyLipschitzOn (Ici 0) (p.κ k)) {x₀ : Fin n → CityState}
    (hx₀ : ∀ k, (x₀ k).Nonneg ∧ x₀ k ≠ 0) (hN : ∀ k, p.N k = (x₀ k).total) :
    ∃ x : ℝ → Fin n → CityState,
      IsSEIHDRCaputoSolOn p (Ici 0) x₀ x ∧
      (∀ t ∈ Ici 0, ∀ k,
        (x t k).Nonneg ∧ 0 < (x t k).total ∧ (x t k).total = p.N k ∧
          (x t k).BoundedBy (p.N k)) ∧
      (∀ y : ℝ → Fin n → CityState,
        IsSEIHDRCaputoSolOn p (Ici 0) x₀ y → EqOn y x (Ici 0)) := by
  obtain ⟨x, hx_vol, hx_bd, hx_uniq⟩ :=
    existsUnique_seihdrVolterraSolOn_Ici_of_nontrivial hp hx₀ hN
  exact ⟨x, hx_vol.isSEIHDRCaputoSolOn_Ici hp hα1 hlam hκ, hx_bd, fun y hy ↦
    hx_uniq y (hy.isSEIHDRVolterraSolOn hp.hα_pos hα1 self_mem_Ici Subset.rfl)⟩

/-- **Unified Theorem 3.1 on `[0, ∞)` for $0 < \alpha \le 1$**: yields the unique nonnegative,
population-conserving, bounded Volterra trajectory `x` on $[0, \infty)$, together with pointwise
Caputo differentiability `IsSEIHDRCaputoSolOn` whenever $\alpha < 1$ and classical ODE
differentiability `HasDerivWithinAt` whenever $\alpha = 1$. -/
theorem existsUnique_seihdrSolOn_Ici {n : ℕ} {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    (hlam : ∀ k, LocallyLipschitzOn (Ici 0) (p.lam k))
    (hκ : ∀ k, LocallyLipschitzOn (Ici 0) (p.κ k)) {x₀ : Fin n → CityState}
    (hx₀ : ∀ k, (x₀ k).Nonneg ∧ x₀ k ≠ 0) (hN : ∀ k, p.N k = (x₀ k).total) :
    ∃ x : ℝ → Fin n → CityState,
      IsSEIHDRVolterraSolOn p (Ici 0) x₀ x ∧
      (p.α < 1 → IsSEIHDRCaputoSolOn p (Ici 0) x₀ x) ∧
      (p.α = 1 → ∀ t ∈ Ici 0, HasDerivWithinAt (fun s k ↦ (x s k).toFin6)
        (seihdrVecRhs p t (fun j ↦ (x t j).toFin6)) (Ici 0) t) ∧
      (∀ t ∈ Ici 0, ∀ k,
        (x t k).Nonneg ∧ 0 < (x t k).total ∧ (x t k).total = p.N k ∧
          (x t k).BoundedBy (p.N k)) ∧
      (∀ y : ℝ → Fin n → CityState,
        IsSEIHDRVolterraSolOn p (Ici 0) x₀ y → EqOn y x (Ici 0)) := by
  obtain ⟨x, hx_vol, hx_bd, hx_uniq⟩ :=
    existsUnique_seihdrVolterraSolOn_Ici_of_nontrivial hp hx₀ hN
  exact ⟨x, hx_vol, fun hα1 ↦ hx_vol.isSEIHDRCaputoSolOn_Ici hp hα1 hlam hκ,
    fun hα1 t ht ↦ hasDerivWithinAt_of_isSEIHDRVolterraSolOn_one_Ici hp hα1 hx_vol ht,
    hx_bd, hx_uniq⟩

/-- Local Lipschitz regularity of Section 4's exponential recovery rate `expRecoveryRate`. -/
lemma locallyLipschitzOn_expRecoveryRate (lam₀ lam₁ : ℝ) :
    LocallyLipschitzOn (Ici 0) (expRecoveryRate lam₀ lam₁) := by
  have hc : ContDiff ℝ 1 (expRecoveryRate lam₀ lam₁) :=
    contDiff_const.mul (contDiff_const.sub
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  exact hc.contDiffOn.locallyLipschitzOn (convex_Ici 0)

/-- Local Lipschitz regularity of Section 4's exponential mortality rate `expDeathRate`. -/
lemma locallyLipschitzOn_expDeathRate (κ₀ κ₁ : ℝ) :
    LocallyLipschitzOn (Ici 0) (expDeathRate κ₀ κ₁) := by
  have hc : ContDiff ℝ 1 (expDeathRate κ₀ κ₁) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact hc.contDiffOn.locallyLipschitzOn (convex_Ici 0)

/-- Non-vacuity instantiation of Theorem 3.1 in the pointwise Caputo sense on
`sampleSEIHDRParams` ($\alpha = 1/2$) with nontrivial initial states $(990, 5, 5, 0, 0, 0)$. -/
theorem sampleSEIHDR_global_caputo_wellPosed :
    let x₀ : Fin 2 → CityState := fun _ ↦ ⟨990, 5, 5, 0, 0, 0⟩
    ∃ x : ℝ → Fin 2 → CityState,
      IsSEIHDRCaputoSolOn sampleSEIHDRParams (Ici 0) x₀ x ∧
      (∀ t ∈ Ici 0, ∀ k,
        (x t k).Nonneg ∧ 0 < (x t k).total ∧ (x t k).total = sampleSEIHDRParams.N k ∧
          (x t k).BoundedBy (sampleSEIHDRParams.N k)) := by
  let x₀ : Fin 2 → CityState := fun _ ↦ ⟨990, 5, 5, 0, 0, 0⟩
  have hx₀ : ∀ k, (x₀ k).Nonneg ∧ x₀ k ≠ 0 := fun _ ↦
    ⟨by simp [x₀], fun h ↦ by have := congrArg CityState.S h; norm_num [x₀] at this⟩
  have hN : ∀ k, sampleSEIHDRParams.N k = (x₀ k).total := fun _ ↦ by
    rw [CityState.total_def]; change (1000 : ℝ) = 990 + 5 + 5 + 0 + 0 + 0; norm_num
  obtain ⟨x, hx_cap, hx_bd, _⟩ := existsUnique_seihdrCaputoSolOn_Ici_of_nontrivial
    sampleValidSEIHDRParams (by change (1 / 2 : ℝ) < 1; norm_num)
    (fun _ ↦ locallyLipschitzOn_expRecoveryRate _ _)
    (fun _ ↦ locallyLipschitzOn_expDeathRate _ _) hx₀ hN
  exact ⟨x, hx_cap, hx_bd⟩

end

end Papers.arxiv_2004_12308

end
