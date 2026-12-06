module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshio Nagano, Naoya Miyazaki, "Generalized
   Fresnel integrals as oscillatory integrals with positive real power phase functions and
   applications to asymptotic expansions", arXiv:2005.12754, https://arxiv.org/abs/2005.12754.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_12754.SchwartzCutoffAndFourier
public import Papers.arxiv_2005_12754.SymbolClass
public import Papers.arxiv_2005_12754.AdjointIBP
public import Papers.arxiv_2005_12754.OscillatoryExistence
public import Papers.arxiv_2005_12754.FresnelImproperIntegral
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Counterexamples for Sections 3–5 Discrepancies

This module formalizes concrete counterexamples on the canonical carriers of the paper refuting
the literal statements of Theorem 3.3 (iv), Theorem 4.2 (ii), Proposition 4.3, and
Theorem 5.2 (i)–(ii) in Nagano and Miyazaki (`arXiv:2005.12754`):

1. `erratum_Lax02_iv_small_lambda`: refutes uniformity of
   `‖tildeI s p q a lam‖ ≤ C * symbolSeminorm τ δ l a` across all `lam > 0` in Theorem 3.3 (iv),
   using `p = 1`, `q = 1`, `τ = 0`, `δ = -1`, and `a ≡ 1`, where `‖tildeI 1 1 1 1 lam‖ = lam⁻¹`.
2. `erratum_th01_ii_zero_pole`, `erratum_th01_ii_zero_q_in_p`, and `erratum_beta_prop_q3_zero`:
   exhibit the omitted `j = 0` (`q = 0`) simple pole of `q ↦ generalizedFresnel s p q` for
   `p ≠ 0`, the failure of the `p`-meromorphicity claim at `q = 0` on `ℂ \ {0}`, and the failure
   of Proposition 4.3 at `q₁ = 1/2`, `q₂ = -1/2`, `q₃ = q₁ + q₂ = 0`.
3. `erratum_th02_constant_theta_part1` and `erratum_th02_constant_theta_part2`: refute the
   existence of an `x`-independent Taylor remainder parameter `θ ∈ (0, 1)` in Theorem 5.2 (i)–(ii),
   even at fixed `lam = 1`, using `p = 2` (`m = 2`), `N = 3`, and `a(x) = x⁴ + x⁶ ∈ A⁶₀(ℝ)`.

## Main declarations

* `Papers.arxiv_2005_12754.erratum_Lax02_iv_small_lambda`
* `Papers.arxiv_2005_12754.erratum_th01_ii_zero_pole`
* `Papers.arxiv_2005_12754.erratum_th01_ii_zero_q_in_p`
* `Papers.arxiv_2005_12754.erratum_beta_prop_q3_zero`
* `Papers.arxiv_2005_12754.erratum_th02_constant_theta_part1`
* `Papers.arxiv_2005_12754.erratum_th02_constant_theta_part2`

## Source correspondence

* Section 3, Theorem 3.3 (iv): `erratum_Lax02_iv_small_lambda`.
* Section 4, Theorem 4.2 (ii) and Proposition 4.3: `erratum_th01_ii_zero_pole`,
  `erratum_th01_ii_zero_q_in_p`, `erratum_beta_prop_q3_zero`.
* Section 5, Theorem 5.2 (i)–(ii): `erratum_th02_constant_theta_part1`,
  `erratum_th02_constant_theta_part2`.
-/

public section

namespace Papers.arxiv_2005_12754

open Filter MeasureTheory Real Set Topology
open scoped ContDiff SchwartzMap

noncomputable section

/-! ### Small-`λ` blowup in Theorem 3.3 (iv) -/

section Erratum3

private lemma symbolSeminorm_const_one (l : ℕ) :
    symbolSeminorm 0 (-1) l (fun _ : ℝ ↦ (1 : ℂ)) = 1 := by
  apply le_antisymm
  · rw [symbolSeminorm_le_iff inClassA_one]
    intro k _ x
    rw [iteratedDeriv_const]
    split_ifs with hk
    · subst hk; simp
    · rw [norm_zero, one_mul]; exact (jpBracket1D_rpow_pos x _).le
  · have h0 := (inClassA_one : InClassA 0 (-1) (fun _ : ℝ ↦ (1 : ℂ)))
      |>.norm_iteratedDeriv_le_symbolSeminorm (Nat.zero_le l) 0
    simpa using h0

private lemma tendsto_schwartz_dilated_atTop (χ : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ -Complex.I * Complex.exp (Complex.I * (x : ℂ)) * χ (ε * x))
      atTop (𝓝 0) := by
  let M : ℝ := (SchwartzMap.seminorm ℝ 1 0 χ : ℝ)
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun x : ℝ ↦ (M / ε) * x⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := M / ε)).mul hinv
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hexp : ‖-Complex.I * Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  rw [norm_mul, hexp, one_mul]
  have hsem : ‖ε * x‖ ^ 1 * ‖iteratedFDeriv ℝ 0 χ (ε * x)‖ ≤ M :=
    SchwartzMap.le_seminorm ℝ 1 0 χ (ε * x)
  rw [pow_one, Real.norm_of_nonneg (mul_pos hε hx).le, norm_iteratedFDeriv_zero] at hsem
  have hdiv : ‖χ (ε * x)‖ ≤ M / (ε * x) := (le_div_iff₀' (mul_pos hε hx)).2 hsem
  exact hdiv.trans_eq (by field_simp)

private lemma tildeI_one_one_one_const_one :
    tildeI 1 1 1 (fun _ : ℝ ↦ (1 : ℂ)) 1 = Complex.I := by
  obtain ⟨χ, hχ⟩ := exists_cutoff_schwartz ℝ
  have hosc := hasOscillatoryIntegralOn_tildeI (s := 1) (lam := 1) (p := 1) (q := 1)
    (τ := 0) (δ := -1) (Or.inl rfl) zero_lt_one zero_lt_one zero_lt_one le_rfl
    (by norm_num) inClassA_one
  have ht0 := hosc.tendsto_cutoff χ hχ
  have hp3 := thm_Lax02_part3 (s := 1) (lam := 1) (p := 1) (q := 1) (τ := 0) (δ := -1)
    (Or.inl rfl) zero_lt_one zero_lt_one zero_lt_one le_rfl (by norm_num) inClassA_one
    one_ne_zero χ hχ
  have hlim_sum : Tendsto (fun ε : ℝ ↦
      (∫ x in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (((1 * 1 : ℝ) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ))) *
          (((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * 1) * χ (ε • x)) +
      (-Complex.I) * ∫ x in Ioi (0 : ℝ),
        Complex.exp (((1 : ℝ) : ℂ) * Complex.I * (((1 : ℝ) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ))) *
          (((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * (1 * iteratedDeriv 1 (fun y ↦ χ (ε * y)) x)))
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (tildeI 1 1 1 (fun _ : ℝ ↦ (1 : ℂ)) 1)) := by
    have hmul := (tendsto_const_nhds (x := (-Complex.I : ℂ))).mul hp3.2
    rw [mul_zero] at hmul
    simpa only [add_zero] using ht0.add hmul
  have heq : (fun ε : ℝ ↦
      (∫ x in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (((1 * 1 : ℝ) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ))) *
          (((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * 1) * χ (ε • x)) +
      (-Complex.I) * ∫ x in Ioi (0 : ℝ),
        Complex.exp (((1 : ℝ) : ℂ) * Complex.I * (((1 : ℝ) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ))) *
          (((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * (1 * iteratedDeriv 1 (fun y ↦ χ (ε * y)) x))) =ᶠ[
      𝓝[Ioo (0 : ℝ) 1] 0] fun _ : ℝ ↦ Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let F : ℝ → ℂ := fun x ↦ -Complex.I * Complex.exp (Complex.I * (x : ℂ)) * χ (ε * x)
    let g₁ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ)) * χ (ε * x)
    let g₂ : ℝ → ℂ := fun x ↦
      Complex.exp (Complex.I * (x : ℂ)) * iteratedDeriv 1 (fun y ↦ χ (ε * y)) x
    have hg₁_int : IntegrableOn g₁ (Ioi 0) :=
      (hosc.integrable_cutoff χ hχ ε hε).congr_fun (fun x _ ↦ by
        dsimp only [g₁]
        rw [Real.rpow_one, sub_self, Real.rpow_zero, smul_eq_mul]
        simp) measurableSet_Ioi
    have hg₂_int : IntegrableOn g₂ (Ioi 0) :=
      (hp3.1 ε hε).congr_fun (fun x _ ↦ by
        dsimp only [g₂]
        rw [Real.rpow_one, sub_self, Real.rpow_zero]
        simp) measurableSet_Ioi
    have hχ_smooth : ContDiff ℝ ∞ (fun y : ℝ ↦ χ (ε * y)) :=
      (χ.smooth ⊤).comp (contDiff_const.mul contDiff_id)
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (g₁ x + (-Complex.I) * g₂ x) x := by
      intro x _
      have hd_ofReal : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      have hd1 : HasDerivAt (fun y : ℝ ↦ -Complex.I * Complex.exp (Complex.I * (y : ℂ)))
          (Complex.exp (Complex.I * (x : ℂ))) x := by
        have h := ((hd_ofReal.const_mul Complex.I).cexp).const_mul (-Complex.I)
        refine h.congr_deriv ?_
        calc -Complex.I * (Complex.exp (Complex.I * (x : ℂ)) * (Complex.I * 1))
            = (-Complex.I * Complex.I) * Complex.exp (Complex.I * (x : ℂ)) := by ring
          _ = Complex.exp (Complex.I * (x : ℂ)) := by simp [Complex.I_mul_I]
      have hd2 : HasDerivAt (fun y : ℝ ↦ χ (ε * y))
          (iteratedDeriv 1 (fun y ↦ χ (ε * y)) x) x := by
        rw [iteratedDeriv_one]
        exact (hχ_smooth.differentiable (by simp) x).hasDerivAt
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp only [g₁, g₂]; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hg₁_int.add (hg₂_int.const_mul (-Complex.I))) (tendsto_schwartz_dilated_atTop χ hε.1)
    have hF0 : (0 : ℂ) - F 0 = Complex.I := by simp [F, hχ]
    rw [hF0, integral_add hg₁_int (hg₂_int.const_mul (-Complex.I)), integral_const_mul] at hftc
    have h1 : (∫ x in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (((1 * 1 : ℝ) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ))) *
          (((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * 1) * χ (ε • x)) = ∫ x in Ioi (0 : ℝ), g₁ x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp only [g₁]
        rw [Real.rpow_one, sub_self, Real.rpow_zero, smul_eq_mul]
        simp
    have h2 : (∫ x in Ioi (0 : ℝ),
        Complex.exp (((1 : ℝ) : ℂ) * Complex.I * (((1 : ℝ) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ))) *
          (((x ^ ((1 : ℝ) - 1) : ℝ) : ℂ) * (1 * iteratedDeriv 1 (fun y ↦ χ (ε * y)) x))) =
        ∫ x in Ioi (0 : ℝ), g₂ x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp only [g₂]
        rw [Real.rpow_one, sub_self, Real.rpow_zero]
        simp
    rw [h1, h2, hftc]
  have hne : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
    rw [← Ioi_inter_Iio, nhdsWithin_inter_of_mem'
      (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one))]
    infer_instance
  exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ hne (hlim_sum.congr' heq) tendsto_const_nhds

/-- Refutation of the small-`λ` bound in Theorem 3.3 (iv): there is no constant `C > 0`
bounding `‖tildeI s p q a lam‖ ≤ C * symbolSeminorm τ δ l a` uniformly across all `lam > 0`
(witnessed by `p = 1`, `q = 1`, `τ = 0`, `δ = -1`, and `a ≡ 1`, where
`‖tildeI 1 1 1 1 lam‖ = lam⁻¹ → ∞` as `lam → 0⁺`). -/
theorem erratum_Lax02_iv_small_lambda :
    ¬ (∀ (p q τ δ : ℝ), 0 < p → 0 < q → -1 ≤ δ → δ < p - 1 →
      ∀ l : ℕ, indexLpq p q τ δ ≤ l →
        ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ → ℂ, InClassA τ δ a →
          ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ lam : ℝ, 0 < lam →
            ‖tildeI s p q a lam‖ ≤ C * symbolSeminorm τ δ l a) := by
  intro h
  let l₀ : ℕ := indexLpq 1 1 0 (-1)
  obtain ⟨C, hC, hbd⟩ := h 1 1 0 (-1) zero_lt_one zero_lt_one le_rfl (by norm_num) l₀ le_rfl
  have hlam : 0 < (C + 1)⁻¹ := inv_pos.mpr (by linarith)
  have hinst := hbd (fun _ ↦ (1 : ℂ)) inClassA_one 1 (Or.inl rfl) (C + 1)⁻¹ hlam
  rw [tildeI_const_one_scaling (Or.inl rfl) hlam zero_lt_one zero_lt_one,
    tildeI_one_one_one_const_one, symbolSeminorm_const_one, mul_one, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hlam _).le,
    div_self one_ne_zero, Real.rpow_neg_one, inv_inv] at hinst
  linarith

end Erratum3

/-! ### Missing `q = 0` pole in Theorem 4.2 (ii) and Proposition 4.3 -/

section Erratum4

private lemma not_analyticAt_of_meromorphicOrderAt_eq_neg_one {f : ℂ → ℂ} {z₀ : ℂ}
    (hord : meromorphicOrderAt f z₀ = -1) : ¬ AnalyticAt ℂ f z₀ := by
  intro han
  rw [han.meromorphicOrderAt_eq] at hord
  have hnonneg : (0 : WithTop ℤ) ≤ (analyticOrderAt f z₀).map (Nat.cast : ℕ → ℤ) := by
    cases analyticOrderAt f z₀ with
    | top => exact le_top
    | coe n =>
      change ((0 : ℤ) : WithTop ℤ) ≤ ((n : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg n)
  rw [hord] at hnonneg
  exact absurd hnonneg (by decide)

private lemma meromorphicAt_and_order_generalizedFresnel_zero (s : ℝ) {p : ℂ} (hp : p ≠ 0) :
    MeromorphicAt (fun q : ℂ ↦ generalizedFresnel s p q) 0 ∧
      meromorphicOrderAt (fun q : ℂ ↦ generalizedFresnel s p q) 0 = -1 ∧
      ¬ AnalyticAt ℂ (fun q : ℂ ↦ generalizedFresnel s p q) 0 := by
  let E : ℂ → ℂ := fun q ↦
    p⁻¹ * Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q / p))
  let G : ℂ → ℂ := fun q ↦ Complex.Gamma (q / p)
  have hfg : (fun q : ℂ ↦ generalizedFresnel s p q) = E * G := by
    ext q; rw [Pi.mul_apply, generalizedFresnel_def]
  have hE_an : AnalyticAt ℂ E 0 := by
    dsimp only [E]
    fun_prop
  have hE_ne : E 0 ≠ 0 := mul_ne_zero (inv_ne_zero hp) (Complex.exp_ne_zero _)
  let H : ℂ → ℂ := fun q ↦ (Complex.Gamma (q / p))⁻¹
  have hH_an : AnalyticAt ℂ H 0 :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const p)).analyticAt 0
  have hH_ord : analyticOrderAt H 0 = 1 := by
    apply hH_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp [H, Complex.Gamma_zero]
    · have hd1 : HasDerivAt (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) 1 ((0 : ℂ) / p) := by
        rw [zero_div]
        simpa using Complex.hasDerivAt_inv_Gamma_neg_nat 0
      have hd2 : HasDerivAt (fun q : ℂ ↦ q / p) p⁻¹ 0 := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℂ)).mul_const p⁻¹
      have hd : HasDerivAt H (1 * p⁻¹) 0 := by
        change HasDerivAt ((fun z : ℂ ↦ (Complex.Gamma z)⁻¹) ∘ fun q : ℂ ↦ q / p) (1 * p⁻¹) 0
        exact hd1.comp (0 : ℂ) hd2
      rw [hd.deriv, one_mul]
      exact inv_ne_zero hp
  have hG_mero : MeromorphicAt G 0 := by
    have h := hH_an.meromorphicAt.inv
    simpa only [G, H, Pi.inv_def, inv_inv] using h
  have hG_ord : meromorphicOrderAt G 0 = -1 := by
    have hq : meromorphicOrderAt H 0 = 1 := by
      rw [hH_an.meromorphicOrderAt_eq, hH_ord]; simp
    have hinv : H⁻¹ = G := by ext q; simp [G, H]
    rw [← hinv, meromorphicOrderAt_inv, hq]
  rw [hfg]
  have hord : meromorphicOrderAt (E * G) 0 = -1 := by
    rw [meromorphicOrderAt_mul_of_ne_zero hE_an hE_ne, hG_ord]
  exact ⟨hE_an.meromorphicAt.mul hG_mero, hord,
    not_analyticAt_of_meromorphicOrderAt_eq_neg_one hord⟩

/-- Refutation of the `q`-meromorphicity pole list in Theorem 4.2 (ii): at `p = 1 ≠ 0`, `q = 0`
does not belong to `{-p * j | j ≥ 1}`, yet `q ↦ generalizedFresnel s 1 q` has a simple pole at
`q = 0` (`meromorphicOrderAt = -1`) and is not analytic there. -/
theorem erratum_th01_ii_zero_pole (s : ℝ) :
    (1 : ℂ) ≠ 0 ∧
      (∀ j : ℕ, 1 ≤ j → (0 : ℂ) ≠ -(1 : ℂ) * (j : ℂ)) ∧
      MeromorphicAt (fun q : ℂ ↦ generalizedFresnel s 1 q) 0 ∧
      meromorphicOrderAt (fun q : ℂ ↦ generalizedFresnel s 1 q) 0 = -1 ∧
      ¬ AnalyticAt ℂ (fun q : ℂ ↦ generalizedFresnel s 1 q) 0 := by
  refine ⟨one_ne_zero, fun j hj h0 ↦ ?_,
    meromorphicAt_and_order_generalizedFresnel_zero s one_ne_zero⟩
  have hj0 : (j : ℂ) = 0 := by linear_combination h0
  exact absurd (Nat.cast_eq_zero.mp hj0) (by omega)

/-- Refutation of the `p`-meromorphicity claim at `q = 0` in Theorem 4.2 (ii): none of the claimed
poles `p = -0 / j` (`j ≥ 1`) lie in the domain `ℂ \ {0}`, while every `p ∈ ℂ \ {0}` lies on the
polar divisor `q = 0` where `q ↦ generalizedFresnel s p q` has a simple pole. -/
theorem erratum_th01_ii_zero_q_in_p (s : ℝ) :
    (∀ j : ℕ, 1 ≤ j → -(0 : ℂ) / (j : ℂ) ∉ ({(0 : ℂ)}ᶜ : Set ℂ)) ∧
      (∀ p : ℂ, p ≠ 0 →
        meromorphicOrderAt (fun q : ℂ ↦ generalizedFresnel s p q) 0 = -1 ∧
          ¬ AnalyticAt ℂ (fun q : ℂ ↦ generalizedFresnel s p q) 0) := by
  refine ⟨fun j _ ↦ by simp, fun p hp ↦ ?_⟩
  obtain ⟨_, hord, hnan⟩ := meromorphicAt_and_order_generalizedFresnel_zero s hp
  exact ⟨hord, hnan⟩

private lemma half_ne_neg_nat (n : ℕ) : (1 / 2 : ℂ) ≠ -(n : ℂ) := by
  intro h
  have h2 : ((2 * n + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination 2 * h
  exact absurd (Nat.cast_eq_zero.mp h2) (by omega)

private lemma neg_half_ne_neg_nat (n : ℕ) : (-1 / 2 : ℂ) ≠ -(n : ℂ) := by
  intro h
  rcases n with _ | m
  · norm_num at h
  · have h2 : ((2 * m + 1 : ℕ) : ℂ) = 0 := by push_cast at h ⊢; linear_combination 2 * h
    exact absurd (Nat.cast_eq_zero.mp h2) (by omega)

/-- Counterexample to the Section 4 Beta proposition when `q₁ + q₂ = 0`: taking
`p₁ = p₂ = p₃ = 1`, `q₁ = 1/2`, and `q₂ = -1/2`, all three points `q₁, q₂, q₁ + q₂` avoid
`{-j | j ≥ 1}`, `generalizedFresnel s 1 q₁ ≠ 0`, and `generalizedFresnel s 1 q₂ ≠ 0`, yet
`q ↦ generalizedFresnel s 1 q` has a simple pole at `q₁ + q₂` (`meromorphicOrderAt = -1`), and on
a punctured neighborhood of `q₂` where all three factors are nonzero, the quotient
`generalizedFresnel s 1 q₁ * generalizedFresnel s 1 z / generalizedFresnel s 1 (q₁ + z)` tends to
`0` whereas `Γ(q₁) * Γ(q₂) ≠ 0`. -/
theorem erratum_beta_prop_q3_zero (s : ℝ) :
    let q₁ : ℂ := 1 / 2
    let q₂ : ℂ := -1 / 2
    (∀ j : ℕ, 1 ≤ j → q₁ ≠ -(1 : ℂ) * (j : ℂ) ∧ q₂ ≠ -(1 : ℂ) * (j : ℂ) ∧
      q₁ + q₂ ≠ -(1 : ℂ) * (j : ℂ)) ∧
      generalizedFresnel s 1 q₁ ≠ 0 ∧
      generalizedFresnel s 1 q₂ ≠ 0 ∧
      Complex.Gamma q₁ * Complex.Gamma q₂ ≠ 0 ∧
      meromorphicOrderAt (fun q : ℂ ↦ generalizedFresnel s 1 q) (q₁ + q₂) = -1 ∧
      (∀ᶠ z in 𝓝[≠] q₂,
        generalizedFresnel s 1 z ≠ 0 ∧ generalizedFresnel s 1 (q₁ + z) ≠ 0) ∧
      Tendsto (fun z : ℂ ↦
        generalizedFresnel s 1 q₁ * generalizedFresnel s 1 z / generalizedFresnel s 1 (q₁ + z))
        (𝓝[≠] q₂) (𝓝 0) := by
  intro q₁ q₂
  have hsum : q₁ + q₂ = 0 := by dsimp only [q₁, q₂]; ring
  have hΓ1 : Complex.Gamma q₁ ≠ 0 := Complex.Gamma_ne_zero half_ne_neg_nat
  have hΓ2 : Complex.Gamma q₂ ≠ 0 := Complex.Gamma_ne_zero neg_half_ne_neg_nat
  have hF1 : generalizedFresnel s 1 q₁ ≠ 0 := by
    rw [generalizedFresnel_def, inv_one, one_mul, div_one]
    exact mul_ne_zero (Complex.exp_ne_zero _) hΓ1
  have hF2 : generalizedFresnel s 1 q₂ ≠ 0 := by
    rw [generalizedFresnel_def, inv_one, one_mul, div_one]
    exact mul_ne_zero (Complex.exp_ne_zero _) hΓ2
  have hpunct : ∀ᶠ z in 𝓝[≠] q₂,
      generalizedFresnel s 1 z ≠ 0 ∧ generalizedFresnel s 1 (q₁ + z) ≠ 0 := by
    have hball : Metric.ball q₂ (1 / 2 : ℝ) ∈ 𝓝[≠] q₂ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds q₂ (by norm_num))
    filter_upwards [hball, self_mem_nhdsWithin] with z hz hzne
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [mem_compl_singleton_iff] at hzne
    have hz_nat : ∀ n : ℕ, z ≠ -(n : ℂ) := by
      intro n hzn; subst hzn
      have hre : |(-(n : ℝ)) - (-1 / 2 : ℝ)| ≤ ‖(-(n : ℂ)) - q₂‖ := by
        simpa [q₂] using Complex.abs_re_le_norm (-(n : ℂ) - q₂)
      have hlt : |(-(n : ℝ)) - (-1 / 2 : ℝ)| < 1 / 2 := hre.trans_lt hz
      rw [abs_lt] at hlt
      rcases n with _ | m
      · linarith
      · push_cast at hlt; linarith
    have hqz_nat : ∀ n : ℕ, q₁ + z ≠ -(n : ℂ) := by
      intro n hqzn
      rcases n with _ | m
      · exact hzne (by dsimp only [q₁, q₂] at hqzn ⊢; linear_combination hqzn)
      · have heq : z - q₂ = -((m + 1 : ℕ) : ℂ) := by
          dsimp only [q₁, q₂] at hqzn ⊢
          linear_combination hqzn
        rw [heq, norm_neg, Complex.norm_natCast] at hz
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
    refine ⟨?_, ?_⟩
    · rw [generalizedFresnel_def, inv_one, one_mul, div_one]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero hz_nat)
    · rw [generalizedFresnel_def, inv_one, one_mul, div_one]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero hqz_nat)
  have htend : Tendsto (fun z : ℂ ↦
      generalizedFresnel s 1 q₁ * generalizedFresnel s 1 z / generalizedFresnel s 1 (q₁ + z))
      (𝓝[≠] q₂) (𝓝 0) := by
    let g : ℂ → ℂ := fun z ↦
      Complex.Gamma q₁ * Complex.Gamma z * (Complex.Gamma (q₁ + z))⁻¹
    have hg_cont : ContinuousAt g q₂ := by
      have hΓ_at : ContinuousAt Complex.Gamma q₂ :=
        (Complex.analyticAt_Gamma neg_half_ne_neg_nat).continuousAt
      refine (continuousAt_const.mul hΓ_at).mul ?_
      exact (Complex.differentiable_one_div_Gamma.continuous.comp
        (continuous_const.add continuous_id)).continuousAt
    have hg0 : g q₂ = 0 := by simp [g, hsum, Complex.Gamma_zero]
    have hlim_g : Tendsto g (𝓝[≠] q₂) (𝓝 0) :=
      hg0 ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim_g.congr' ?_
    filter_upwards [hpunct] with z _
    dsimp only [g]
    simp only [generalizedFresnel_def, inv_one, one_mul, div_one]
    let e₁ : ℂ := Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * q₁)
    let e₂ : ℂ := Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * z)
    have hexp_add :
        Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q₁ + z)) = e₁ * e₂ := by
      dsimp only [e₁, e₂]; rw [← Complex.exp_add]; congr 1; ring
    have he1 : e₁ ≠ 0 := Complex.exp_ne_zero _
    have he2 : e₂ ≠ 0 := Complex.exp_ne_zero _
    change Complex.Gamma q₁ * Complex.Gamma z * (Complex.Gamma (q₁ + z))⁻¹ =
      e₁ * Complex.Gamma q₁ * (e₂ * Complex.Gamma z) /
        (Complex.exp ((s : ℂ) * Complex.I * ((Real.pi : ℂ) / 2) * (q₁ + z)) *
          Complex.Gamma (q₁ + z))
    rw [hexp_add, div_eq_mul_inv, mul_inv, mul_inv]
    calc Complex.Gamma q₁ * Complex.Gamma z * (Complex.Gamma (q₁ + z))⁻¹
        = (e₁ * e₁⁻¹) * (e₂ * e₂⁻¹) *
            (Complex.Gamma q₁ * Complex.Gamma z * (Complex.Gamma (q₁ + z))⁻¹) := by
          rw [mul_inv_cancel₀ he1, mul_inv_cancel₀ he2, one_mul, one_mul]
      _ = e₁ * Complex.Gamma q₁ * (e₂ * Complex.Gamma z) *
            ((e₁⁻¹ * e₂⁻¹) * (Complex.Gamma (q₁ + z))⁻¹) := by ring
  refine ⟨fun j hj ↦ ⟨?_, ?_, ?_⟩, hF1, hF2, mul_ne_zero hΓ1 hΓ2,
    hsum ▸ (meromorphicAt_and_order_generalizedFresnel_zero s one_ne_zero).2.1, hpunct, htend⟩
  · dsimp only [q₁]; simpa using half_ne_neg_nat j
  · dsimp only [q₂]; simpa using neg_half_ne_neg_nat j
  · rw [hsum]
    exact (erratum_th01_ii_zero_pole s).2.1 j hj

end Erratum4

/-! ### Non-existence of constant `θ ∈ (0, 1)` in Theorem 5.2 (i)–(ii) -/

section Erratum5

private lemma iteratedDeriv_ofReal_pow (k n : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ (y : ℂ) ^ n) x =
      if k ≤ n then (Nat.descFactorial n k : ℂ) * (x : ℂ) ^ (n - k) else 0 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun y : ℝ ↦ (y : ℂ) ^ n) =
      fun y : ℝ ↦ if k ≤ n then (Nat.descFactorial n k : ℂ) * (y : ℂ) ^ (n - k) else 0
      from funext ih]
    by_cases hkn1 : k + 1 ≤ n
    · have hkn : k ≤ n := Nat.le_of_succ_le hkn1
      simp only [hkn, hkn1, ↓reduceIte]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn1
      have hsub1 : n - k = m + 1 := by omega
      have hsub2 : n - (k + 1) = m := by omega
      have hd_ofReal : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      have hd : HasDerivAt (fun y : ℝ ↦ (Nat.descFactorial n k : ℂ) * (y : ℂ) ^ (m + 1))
          ((Nat.descFactorial n k : ℂ) * (((m + 1 : ℕ) : ℂ) * (x : ℂ) ^ m)) x := by
        simpa using ((hd_ofReal.pow (m + 1)).const_mul (Nat.descFactorial n k : ℂ))
      rw [hsub1, hsub2, hd.deriv, Nat.descFactorial_succ, hsub1]
      push_cast; ring
    · simp only [hkn1, ↓reduceIte]
      by_cases hkn : k ≤ n
      · have heq : k = n := by omega
        subst heq; simp
      · simp [hkn]

private lemma inClassA_ofReal_pow {n : ℕ} {τ : ℝ} (hn : (n : ℝ) ≤ τ) :
    InClassA τ 0 (fun x : ℝ ↦ (x : ℂ) ^ n) := by
  rw [inClassA_def]
  refine ⟨Complex.ofRealCLM.contDiff.pow n, fun k ↦ ?_⟩
  refine ⟨(Nat.descFactorial n k : ℝ) + 1, by positivity, fun x ↦ ?_⟩
  rw [iteratedDeriv_ofReal_pow, zero_mul, add_zero]
  split_ifs with hkn
  · rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hpow : |x| ^ (n - k) ≤ jpBracket1D x ^ τ := by
      calc |x| ^ (n - k)
          ≤ jpBracket1D x ^ (n - k) :=
            pow_le_pow_left₀ (abs_nonneg x) (abs_le_jpBracket1D x) (n - k)
        _ = jpBracket1D x ^ (((n - k : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
        _ ≤ jpBracket1D x ^ τ := by
            refine jpBracket1D_rpow_le_rpow_of_le ?_
            have hle : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
            exact hle.trans hn
    calc (Nat.descFactorial n k : ℝ) * |x| ^ (n - k)
        ≤ ((Nat.descFactorial n k : ℝ) + 1) * |x| ^ (n - k) := by
          gcongr; linarith
      _ ≤ ((Nat.descFactorial n k : ℝ) + 1) * jpBracket1D x ^ τ := by gcongr
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (jpBracket1D_rpow_pos x τ).le

private lemma tildeI_zero_right (s p q lam : ℝ) :
    tildeI s p q (fun _ : ℝ ↦ (0 : ℂ)) lam = 0 := by
  rw [tildeI_def]
  have h0 : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q - 1) : ℝ) : ℂ) * 0) (s * lam) 0 :=
    ⟨fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  exact h0.oscillatoryIntegralOn_eq

private lemma tildeI_congr_Ioi {s lam p q₁ q₂ τ₁ τ₂ δ₁ δ₂ : ℝ} (hs : s = 1 ∨ s = -1)
    (hlam : 0 < lam) (hp : 0 < p) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hδ₁ : -1 ≤ δ₁) (hδ₁p : δ₁ < p - 1) (hδ₂ : -1 ≤ δ₂) (hδ₂p : δ₂ < p - 1)
    {a₁ a₂ : ℝ → ℂ} (ha₁ : InClassA τ₁ δ₁ a₁) (ha₂ : InClassA τ₂ δ₂ a₂)
    (heq : ∀ x > (0 : ℝ),
      ((x ^ (q₁ - 1) : ℝ) : ℂ) * a₁ x = ((x ^ (q₂ - 1) : ℝ) : ℂ) * a₂ x) :
    tildeI s p q₁ a₁ lam = tildeI s p q₂ a₂ lam := by
  have h1 := hasOscillatoryIntegralOn_tildeI hs hlam hp hq₁ hδ₁ hδ₁p ha₁
  have h2 := hasOscillatoryIntegralOn_tildeI hs hlam hp hq₂ hδ₂ hδ₂p ha₂
  have h1' : HasOscillatoryIntegralOn (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ ((x ^ (q₂ - 1) : ℝ) : ℂ) * a₂ x) (s * lam) (tildeI s p q₁ a₁ lam) := by
    refine ⟨fun χ hχ ε hε ↦ (h1.integrable_cutoff χ hχ ε hε).congr_fun
      (fun x hx ↦ by dsimp only; rw [heq x hx]) measurableSet_Ioi, fun χ hχ ↦ ?_⟩
    refine (h1.tendsto_cutoff χ hχ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [heq x hx]
  exact h1'.unique h2

private lemma tildeI_two_one_const_one_ne_zero :
    tildeI 1 2 1 (fun _ : ℝ ↦ (1 : ℂ)) 1 ≠ 0 := by
  have hsplit := tildeJ_eq_tildeI_add_tildeI_neg (s := 1) (lam := 1) (m := 2) (by norm_num)
    (Or.inl rfl) zero_lt_one (τ := 0) (δ := -1) le_rfl (by norm_num) inClassA_one
  have hsp : (signPow 2 : ℝ) * 1 = 1 := by rw [signPow_def]; norm_num
  rw [hsp, ← two_mul] at hsplit
  intro hI0
  have hJ0 : tildeJ 1 2 (fun _ : ℝ ↦ (1 : ℂ)) 1 = 0 := by
    norm_num [hI0] at hsplit; exact hsplit
  let χ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  have hχ0 : χ 0 = 1 := by simp [χ, SchwartzMap.gaussian_apply]
  have hJ := hasOscillatoryIntegral_tildeJ (s := 1) (lam := 1) (m := 2) (by norm_num)
    (Or.inl rfl) zero_lt_one (τ := 0) (δ := -1) le_rfl (by norm_num) inClassA_one
  have ht := ((hasOscillatoryIntegral_iff _ _ _ _).1 hJ).2 χ hχ0
  rw [hJ0] at ht
  have ht_sq : Tendsto (fun ε : ℝ ↦
      (∫ x : ℝ, Complex.exp (Complex.I * (((1 * 1 : ℝ) : ℂ) * ((x ^ 2 : ℝ) : ℂ))) *
        (1 : ℂ) * χ (ε • x)) ^ 2)
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    simpa using ht.pow 2
  have heq : (fun ε : ℝ ↦
      (∫ x : ℝ, Complex.exp (Complex.I * (((1 * 1 : ℝ) : ℂ) * ((x ^ 2 : ℝ) : ℂ))) *
        (1 : ℂ) * χ (ε • x)) ^ 2) =ᶠ[𝓝[Ioo (0 : ℝ) 1] 0]
      fun ε : ℝ ↦ (Real.pi : ℂ) / (((ε ^ 2 : ℝ) : ℂ) - Complex.I) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let b : ℂ := ((ε ^ 2 : ℝ) : ℂ) - Complex.I
    have hb_re : 0 < b.re := by
      have hre : b.re = ε ^ 2 := by simp [b, -Complex.ofReal_pow]
      rw [hre]
      exact sq_pos_of_pos hε.1
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hb_re
      exact lt_irrefl 0 hb_re
    have hfun : (fun x : ℝ ↦
        Complex.exp (Complex.I * (((1 * 1 : ℝ) : ℂ) * ((x ^ 2 : ℝ) : ℂ))) *
          (1 : ℂ) * χ (ε • x)) =
        fun x : ℝ ↦ Complex.exp (-b * (x : ℂ) ^ 2) := by
      ext x
      simp only [χ, SchwartzMap.gaussian_apply, smul_eq_mul, Real.norm_eq_abs,
        ← Complex.ofReal_pow, sq_abs, mul_one]
      rw [← Complex.exp_add]
      congr 1
      push_cast [b]
      ring
    rw [hfun, integral_gaussian_complex hb_re, sq]
    have hne : (Real.pi : ℂ) / b ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hb_ne
    rw [← Complex.cpow_add _ _ hne]
    dsimp only [b]
    norm_num
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ (Real.pi : ℂ) / (((ε ^ 2 : ℝ) : ℂ) - Complex.I))
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 ((Real.pi : ℂ) / (-Complex.I))) := by
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ (Real.pi : ℂ) / (((ε ^ 2 : ℝ) : ℂ) - Complex.I)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by simp)
      exact ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).sub
        continuous_const).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hne_filt : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
    rw [← Ioi_inter_Iio, nhdsWithin_inter_of_mem'
      (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one))]
    infer_instance
  have h0_eq : (0 : ℂ) = (Real.pi : ℂ) / (-Complex.I) :=
    @tendsto_nhds_unique _ _ _ _ _ _ _ _ hne_filt (ht_sq.congr' heq) hlim_rhs
  have hne0 : (Real.pi : ℂ) / (-Complex.I) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (neg_ne_zero.mpr Complex.I_ne_zero)
  exact hne0 h0_eq.symm

private lemma tildeI_two_five_const_one :
    tildeI 1 2 5 (fun _ : ℝ ↦ (1 : ℂ)) 1 =
      -(3 / 4 : ℂ) * tildeI 1 2 1 (fun _ : ℝ ↦ (1 : ℂ)) 1 := by
  have hred := tildeI_eq_sum_iteratedDeriv_of_lt (s := 1) (lam := 1) (p := 2) (q := 5)
    (τ := 0) (δ := -1) (Or.inl rfl) zero_lt_one (by norm_num) (by norm_num) le_rfl
    (by norm_num) inClassA_one
  have hl0 : indexL0 2 5 = 2 := by
    rw [indexL0_def, strictFloor_def]
    have hc : ⌈(5 : ℝ) / 2⌉ = 3 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc]; rfl
  have hadj : adjCoeff 2 5 2 0 = 3 := by
    rw [adjCoeff_zero_right]
    have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hset]; norm_num
  rw [hl0] at hred
  rw [hred, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hd1 : iteratedDeriv 1 (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    ext x; rw [iteratedDeriv_const]; simp
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    ext x; rw [iteratedDeriv_const]; simp
  rw [iteratedDeriv_zero, hd1, hd2, tildeI_zero_right, tildeI_zero_right, hadj]
  norm_num [show (5 : ℝ) - 2 * (2 : ℝ) + 0 = 1 by ring]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma tildeI_two_seven_const_one :
    tildeI 1 2 7 (fun _ : ℝ ↦ (1 : ℂ)) 1 =
      -(15 / 8 : ℂ) * Complex.I * tildeI 1 2 1 (fun _ : ℝ ↦ (1 : ℂ)) 1 := by
  have hred := tildeI_eq_sum_iteratedDeriv_of_lt (s := 1) (lam := 1) (p := 2) (q := 7)
    (τ := 0) (δ := -1) (Or.inl rfl) zero_lt_one (by norm_num) (by norm_num) le_rfl
    (by norm_num) inClassA_one
  have hl0 : indexL0 2 7 = 3 := by
    rw [indexL0_def, strictFloor_def]
    have hc : ⌈(7 : ℝ) / 2⌉ = 4 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hc]; rfl
  have hadj : adjCoeff 2 7 3 0 = 15 := by
    rw [adjCoeff_zero_right]
    have hset : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hset]; norm_num
  rw [hl0] at hred
  rw [hred, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hd (j : ℕ) (hj : j ≠ 0) : iteratedDeriv j (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 := by
    ext x; rw [iteratedDeriv_const]; simp [hj]
  rw [iteratedDeriv_zero, hd 1 one_ne_zero, hd 2 (by decide), hd 3 (by decide),
    tildeI_zero_right, tildeI_zero_right, tildeI_zero_right, hadj]
  norm_num [show (7 : ℝ) - 2 * (3 : ℝ) + 0 = 1 by ring]
  have hI3 : (Complex.I / 2 : ℂ) ^ 3 = -(1 / 8 : ℂ) * Complex.I := by
    calc (Complex.I / 2 : ℂ) ^ 3 = (1 / 8 : ℂ) * (Complex.I ^ 2 * Complex.I) := by ring
      _ = -(1 / 8 : ℂ) * Complex.I := by rw [Complex.I_sq]; ring
  rw [hI3]
  ring

private def erratum5Amp (x : ℝ) : ℂ := (x : ℂ) ^ 4 + (x : ℂ) ^ 6

private lemma inClassA_erratum5Amp : InClassA 6 0 erratum5Amp :=
  (inClassA_ofReal_pow (n := 4) (τ := 6) (by norm_num)).add
    (inClassA_ofReal_pow (n := 6) (τ := 6) (by norm_num))

private lemma iteratedDeriv_erratum5Amp_zero {k : ℕ} (hk : k < 3) :
    iteratedDeriv k erratum5Amp 0 = 0 := by
  have heq := iteratedDeriv_add (x := (0 : ℝ)) (n := k)
    (f := fun y : ℝ ↦ (y : ℂ) ^ 4) (g := fun y : ℝ ↦ (y : ℂ) ^ 6)
    ((Complex.ofRealCLM.contDiff.pow 4).contDiffAt.of_le (by exact_mod_cast le_top))
    ((Complex.ofRealCLM.contDiff.pow 6).contDiffAt.of_le (by exact_mod_cast le_top))
  change iteratedDeriv k ((fun y : ℝ ↦ (y : ℂ) ^ 4) + (fun y : ℝ ↦ (y : ℂ) ^ 6)) 0 = 0
  rw [heq, iteratedDeriv_ofReal_pow, iteratedDeriv_ofReal_pow]
  have hk4 : k ≤ 4 := by omega
  have hk6 : k ≤ 6 := by omega
  have hne4 : 4 - k ≠ 0 := by omega
  have hne6 : 6 - k ≠ 0 := by omega
  simp [hk4, hk6, zero_pow hne4, zero_pow hne6]

private lemma iteratedDeriv_three_erratum5Amp (y : ℝ) :
    iteratedDeriv 3 erratum5Amp y = 24 * (y : ℂ) + 120 * (y : ℂ) ^ 3 := by
  have heq := iteratedDeriv_add (x := y) (n := 3)
    (f := fun t : ℝ ↦ (t : ℂ) ^ 4) (g := fun t : ℝ ↦ (t : ℂ) ^ 6)
    ((Complex.ofRealCLM.contDiff.pow 4).contDiffAt.of_le (by exact_mod_cast le_top))
    ((Complex.ofRealCLM.contDiff.pow 6).contDiffAt.of_le (by exact_mod_cast le_top))
  change iteratedDeriv 3 ((fun t : ℝ ↦ (t : ℂ) ^ 4) + (fun t : ℝ ↦ (t : ℂ) ^ 6)) y = _
  rw [heq, iteratedDeriv_ofReal_pow, iteratedDeriv_ofReal_pow]
  norm_num [Nat.descFactorial]

private lemma tildeI_erratum5Amp_eq :
    tildeI 1 2 1 erratum5Amp 1 =
      (-(3 / 4 : ℂ) - (15 / 8 : ℂ) * Complex.I) * tildeI 1 2 1 (fun _ : ℝ ↦ (1 : ℂ)) 1 := by
  have ha4 : InClassA 6 0 (fun x : ℝ ↦ (x : ℂ) ^ 4) := inClassA_ofReal_pow (by norm_num)
  have ha6 : InClassA 6 0 (fun x : ℝ ↦ (x : ℂ) ^ 6) := inClassA_ofReal_pow (by norm_num)
  have hadd := tildeI_add
    (hasOscillatoryIntegralOn_tildeI (s := 1) (lam := 1) (p := 2) (q := 1)
      (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num) ha4)
    (hasOscillatoryIntegralOn_tildeI (s := 1) (lam := 1) (p := 2) (q := 1)
      (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num) ha6)
  have h4 : tildeI 1 2 1 (fun x : ℝ ↦ (x : ℂ) ^ 4) 1 = tildeI 1 2 5 (fun _ ↦ (1 : ℂ)) 1 :=
    tildeI_congr_Ioi (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) le_rfl (by norm_num) ha4 inClassA_one fun x _ ↦ by
        rw [sub_self, Real.rpow_zero, show (5 : ℝ) - 1 = (4 : ℕ) by norm_num,
          Real.rpow_natCast]
        push_cast; ring
  have h6 : tildeI 1 2 1 (fun x : ℝ ↦ (x : ℂ) ^ 6) 1 = tildeI 1 2 7 (fun _ ↦ (1 : ℂ)) 1 :=
    tildeI_congr_Ioi (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) le_rfl (by norm_num) ha6 inClassA_one fun x _ ↦ by
        rw [sub_self, Real.rpow_zero, show (7 : ℝ) - 1 = (6 : ℕ) by norm_num,
          Real.rpow_natCast]
        push_cast; ring
  change tildeI 1 2 1 (fun x ↦ (x : ℂ) ^ 4 + (x : ℂ) ^ 6) 1 = _
  rw [hadd, h4, h6, tildeI_two_five_const_one, tildeI_two_seven_const_one]
  ring

private lemma tildeI_erratum5Rem_eq (θ : ℝ) :
    ((Nat.factorial 3 : ℝ) : ℂ)⁻¹ *
        tildeI 1 2 ((3 : ℝ) + 1) (fun x : ℝ ↦ iteratedDeriv 3 erratum5Amp (θ * x)) 1 =
      (-(3 * (θ : ℂ)) - (75 / 2 : ℂ) * (θ : ℂ) ^ 3 * Complex.I) *
        tildeI 1 2 1 (fun _ : ℝ ↦ (1 : ℂ)) 1 := by
  have ha4 : InClassA 6 0 (fun x : ℝ ↦ (x : ℂ) ^ 4) := inClassA_ofReal_pow (by norm_num)
  have ha6 : InClassA 6 0 (fun x : ℝ ↦ (x : ℂ) ^ 6) := inClassA_ofReal_pow (by norm_num)
  have hθ_in : InClassA 3 0 (fun x : ℝ ↦ iteratedDeriv 3 erratum5Amp (θ * x)) := by
    have hfun : (fun x : ℝ ↦ iteratedDeriv 3 erratum5Amp (θ * x)) =
        fun x : ℝ ↦ (24 * (θ : ℂ)) * (x : ℂ) ^ 1 + (120 * (θ : ℂ) ^ 3) * (x : ℂ) ^ 3 := by
      ext x; rw [iteratedDeriv_three_erratum5Amp]; push_cast; ring
    rw [hfun]
    exact ((inClassA_ofReal_pow (n := 1) (τ := 3) (by norm_num)).const_mul _).add
      ((inClassA_ofReal_pow (n := 3) (τ := 3) (by norm_num)).const_mul _)
  let gθ : ℝ → ℂ := fun x ↦ (24 * (θ : ℂ)) * (x : ℂ) ^ 4 + (120 * (θ : ℂ) ^ 3) * (x : ℂ) ^ 6
  have hgθ : InClassA 6 0 gθ := (ha4.const_mul _).add (ha6.const_mul _)
  have hcongr : tildeI 1 2 ((3 : ℝ) + 1) (fun x : ℝ ↦ iteratedDeriv 3 erratum5Amp (θ * x)) 1 =
      tildeI 1 2 1 gθ 1 :=
    tildeI_congr_Ioi (Or.inl rfl) zero_lt_one (by norm_num) (by norm_num) zero_lt_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ_in hgθ fun x _ ↦ by
        dsimp only [gθ]
        rw [show ((3 : ℝ) + 1) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, sub_self,
          Real.rpow_zero, iteratedDeriv_three_erratum5Amp]
        push_cast; ring
  have ho4 := hasOscillatoryIntegralOn_tildeI (s := 1) (lam := 1) (p := 2) (q := 1)
    (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num) ha4
  have ho6 := hasOscillatoryIntegralOn_tildeI (s := 1) (lam := 1) (p := 2) (q := 1)
    (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num) ha6
  have ho4c := hasOscillatoryIntegralOn_tildeI (s := 1) (lam := 1) (p := 2) (q := 1)
    (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    (ha4.const_mul (24 * (θ : ℂ)))
  have ho6c := hasOscillatoryIntegralOn_tildeI (s := 1) (lam := 1) (p := 2) (q := 1)
    (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    (ha6.const_mul (120 * (θ : ℂ) ^ 3))
  have h4 : tildeI 1 2 1 (fun x : ℝ ↦ (x : ℂ) ^ 4) 1 = tildeI 1 2 5 (fun _ ↦ (1 : ℂ)) 1 :=
    tildeI_congr_Ioi (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) le_rfl (by norm_num) ha4 inClassA_one fun x _ ↦ by
        rw [sub_self, Real.rpow_zero, show (5 : ℝ) - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
        push_cast; ring
  have h6 : tildeI 1 2 1 (fun x : ℝ ↦ (x : ℂ) ^ 6) 1 = tildeI 1 2 7 (fun _ ↦ (1 : ℂ)) 1 :=
    tildeI_congr_Ioi (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) le_rfl (by norm_num) ha6 inClassA_one fun x _ ↦ by
        rw [sub_self, Real.rpow_zero, show (7 : ℝ) - 1 = (6 : ℕ) by norm_num, Real.rpow_natCast]
        push_cast; ring
  rw [hcongr]
  dsimp only [gθ]
  rw [tildeI_add ho4c ho6c, tildeI_const_mul _ ho4, tildeI_const_mul _ ho6, h4, h6,
    tildeI_two_five_const_one, tildeI_two_seven_const_one]
  norm_num [Nat.factorial]
  ring

private lemma not_exists_theta_algebraic (θ : ℝ)
    (heq : tildeI 1 2 1 erratum5Amp 1 =
      ((Nat.factorial 3 : ℝ) : ℂ)⁻¹ *
        tildeI 1 2 ((3 : ℝ) + 1) (fun x : ℝ ↦ iteratedDeriv 3 erratum5Amp (θ * x)) 1) :
    False := by
  rw [tildeI_erratum5Amp_eq, tildeI_erratum5Rem_eq] at heq
  have hcoef := mul_right_cancel₀ tildeI_two_one_const_one_ne_zero heq
  rw [← Complex.ofReal_pow] at hcoef
  have hre : -(3 / 4 : ℝ) = -(3 * θ) := by
    simpa [-Complex.ofReal_pow] using congrArg Complex.re hcoef
  have him : -(15 / 8 : ℝ) = -(75 / 2 : ℝ) * θ ^ 3 := by
    simpa [-Complex.ofReal_pow] using congrArg Complex.im hcoef
  have hθ : θ = 1 / 4 := by linarith
  rw [hθ] at him
  norm_num at him

/-- Refutation of the constant-`θ` Taylor remainder formula in Theorem 5.2 (i): even at fixed
`lam = 1`, `p = 2`, `N = 3`, and `s = 1`, for `a(x) = x⁴ + x⁶ ∈ A⁶₀(ℝ)` there is no scalar
`θ ∈ (0, 1)` (nor any `θ : ℝ`) for which the remainder equals
`(1 / N!) * tildeI s p (N + 1) (fun x ↦ a^{(N)}(θ * x)) lam`. -/
theorem erratum_th02_constant_theta_part1 :
    ¬ (∀ (lam p τ δ : ℝ), 0 < lam → 0 < p → -1 ≤ δ → δ < p - 1 →
      ∀ a : ℝ → ℂ, InClassA τ δ a → ∀ N : ℕ, p + 1 ≤ (N : ℝ) →
        ∀ s : ℝ, (s = 1 ∨ s = -1) →
          ∃ θ ∈ Ioo (0 : ℝ) 1,
            tildeI s p 1 a lam =
              (∑ k ∈ Finset.range (N - Nat.floor p),
                generalizedFresnel s (p : ℂ) ((k : ℂ) + 1) *
                  (iteratedDeriv k a 0 / (Nat.factorial k : ℂ)) *
                  ((lam ^ (-(((k : ℝ) + 1) / p)) : ℝ) : ℂ)) +
              ((∑ k ∈ Finset.Ico (N - Nat.floor p) N,
                generalizedFresnel s (p : ℂ) ((k : ℂ) + 1) *
                  (iteratedDeriv k a 0 / (Nat.factorial k : ℂ)) *
                  ((lam ^ (-(((k : ℝ) + 1) / p)) : ℝ) : ℂ)) +
              ((Nat.factorial N : ℝ) : ℂ)⁻¹ *
                tildeI s p ((N : ℝ) + 1) (fun x ↦ iteratedDeriv N a (θ * x)) lam)) := by
  intro h
  obtain ⟨θ, _, hθeq⟩ := h 1 2 6 0 zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    erratum5Amp inClassA_erratum5Amp 3 (by norm_num) 1 (Or.inl rfl)
  have hsum1 : (∑ k ∈ Finset.range (3 - Nat.floor (2 : ℝ)),
      generalizedFresnel 1 ((2 : ℝ) : ℂ) ((k : ℂ) + 1) *
        (iteratedDeriv k erratum5Amp 0 / (Nat.factorial k : ℂ)) *
        ((1 ^ (-(((k : ℝ) + 1) / 2)) : ℝ) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk3 : k < 3 := (Finset.mem_range.1 hk).trans_le (Nat.sub_le _ _)
    rw [iteratedDeriv_erratum5Amp_zero hk3]; simp
  have hsum2 : (∑ k ∈ Finset.Ico (3 - Nat.floor (2 : ℝ)) 3,
      generalizedFresnel 1 ((2 : ℝ) : ℂ) ((k : ℂ) + 1) *
        (iteratedDeriv k erratum5Amp 0 / (Nat.factorial k : ℂ)) *
        ((1 ^ (-(((k : ℝ) + 1) / 2)) : ℝ) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [iteratedDeriv_erratum5Amp_zero (Finset.mem_Ico.1 hk).2]; simp
  rw [hsum1, hsum2, zero_add, zero_add] at hθeq
  exact not_exists_theta_algebraic θ hθeq

/-- Refutation of the constant-`θ` Taylor remainder formula in Theorem 5.2 (ii): even at fixed
`lam = 1`, `m = 2`, `N = 3`, and `s = 1`, for `a(x) = x⁴ + x⁶ ∈ A⁶₀(ℝ)` there is no scalar
`θ ∈ (0, 1)` (nor any `θ : ℝ`) for which the full-line remainder equals
`(1 / N!) * tildeJ s m (fun x ↦ x^N * a^{(N)}(θ * x)) lam`. -/
theorem erratum_th02_constant_theta_part2 :
    ¬ (∀ (lam : ℝ) (m : ℕ) (τ δ : ℝ), 0 < lam → 1 ≤ m → -1 ≤ δ → δ < (m : ℝ) - 1 →
      ∀ a : ℝ → ℂ, InClassA τ δ a → ∀ N : ℕ, m < N →
        ∀ s : ℝ, (s = 1 ∨ s = -1) →
          ∃ θ ∈ Ioo (0 : ℝ) 1,
            tildeJ s m a lam =
              (∑ k ∈ Finset.range (N - m),
                (generalizedFresnel s (m : ℂ) ((k : ℂ) + 1) +
                  ((-1 : ℂ) ^ k) *
                    generalizedFresnel ((signPow m : ℝ) * s) (m : ℂ) ((k : ℂ) + 1)) *
                  (iteratedDeriv k a 0 / (Nat.factorial k : ℂ)) *
                  ((lam ^ (-(((k : ℝ) + 1) / (m : ℝ))) : ℝ) : ℂ)) +
              ((∑ k ∈ Finset.Ico (N - m) N,
                (generalizedFresnel s (m : ℂ) ((k : ℂ) + 1) +
                  ((-1 : ℂ) ^ k) *
                    generalizedFresnel ((signPow m : ℝ) * s) (m : ℂ) ((k : ℂ) + 1)) *
                  (iteratedDeriv k a 0 / (Nat.factorial k : ℂ)) *
                  ((lam ^ (-(((k : ℝ) + 1) / (m : ℝ))) : ℝ) : ℂ)) +
              ((Nat.factorial N : ℝ) : ℂ)⁻¹ *
                tildeJ s m (fun x ↦ (x : ℂ) ^ N * iteratedDeriv N a (θ * x)) lam)) := by
  intro h
  obtain ⟨θ, _, hθeq⟩ := h 1 2 6 0 zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    erratum5Amp inClassA_erratum5Amp 3 (by norm_num) 1 (Or.inl rfl)
  have hsum1 : (∑ k ∈ Finset.range (3 - 2 : ℕ),
      (generalizedFresnel 1 ((2 : ℕ) : ℂ) ((k : ℂ) + 1) +
        ((-1 : ℂ) ^ k) *
          generalizedFresnel ((signPow 2 : ℝ) * 1) ((2 : ℕ) : ℂ) ((k : ℂ) + 1)) *
        (iteratedDeriv k erratum5Amp 0 / (Nat.factorial k : ℂ)) *
        ((1 ^ (-(((k : ℝ) + 1) / ((2 : ℕ) : ℝ))) : ℝ) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk3 : k < 3 := (Finset.mem_range.1 hk).trans_le (Nat.sub_le _ _)
    rw [iteratedDeriv_erratum5Amp_zero hk3]; simp
  have hsum2 : (∑ k ∈ Finset.Ico (3 - 2 : ℕ) 3,
      (generalizedFresnel 1 ((2 : ℕ) : ℂ) ((k : ℂ) + 1) +
        ((-1 : ℂ) ^ k) *
          generalizedFresnel ((signPow 2 : ℝ) * 1) ((2 : ℕ) : ℂ) ((k : ℂ) + 1)) *
        (iteratedDeriv k erratum5Amp 0 / (Nat.factorial k : ℂ)) *
        ((1 ^ (-(((k : ℝ) + 1) / ((2 : ℕ) : ℝ))) : ℝ) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [iteratedDeriv_erratum5Amp_zero (Finset.mem_Ico.1 hk).2]; simp
  rw [hsum1, hsum2, zero_add, zero_add] at hθeq
  have hsp : (signPow 2 : ℝ) * 1 = 1 := by rw [signPow_def]; norm_num
  have hJ_lhs : tildeJ 1 2 erratum5Amp 1 = 2 * tildeI 1 2 1 erratum5Amp 1 := by
    rw [tildeJ_eq_tildeI_add_tildeI_neg (by norm_num) (Or.inl rfl) zero_lt_one (by norm_num)
      (by norm_num) inClassA_erratum5Amp, hsp]
    have heven : (fun y : ℝ ↦ erratum5Amp (-y)) = erratum5Amp := by
      ext y; dsimp only [erratum5Amp]; push_cast; ring
    rw [heven]; norm_num [two_mul]
  let fθ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ 3 * iteratedDeriv 3 erratum5Amp (θ * x)
  have hfθ_in : InClassA 6 0 fθ := by
    have hfun : fθ = fun x : ℝ ↦
        (24 * (θ : ℂ)) * (x : ℂ) ^ 4 + (120 * (θ : ℂ) ^ 3) * (x : ℂ) ^ 6 := by
      ext x; dsimp only [fθ]; rw [iteratedDeriv_three_erratum5Amp]; push_cast; ring
    rw [hfun]
    exact ((inClassA_ofReal_pow (n := 4) (τ := 6) (by norm_num)).const_mul _).add
      ((inClassA_ofReal_pow (n := 6) (τ := 6) (by norm_num)).const_mul _)
  have hJ_rhs : tildeJ 1 2 fθ 1 =
      2 * tildeI 1 2 ((3 : ℝ) + 1) (fun x ↦ iteratedDeriv 3 erratum5Amp (θ * x)) 1 := by
    rw [tildeJ_eq_tildeI_add_tildeI_neg (by norm_num) (Or.inl rfl) zero_lt_one (by norm_num)
      (by norm_num) hfθ_in, hsp]
    have heven : (fun y : ℝ ↦ fθ (-y)) = fθ := by
      ext y; dsimp only [fθ]; rw [iteratedDeriv_three_erratum5Amp,
        iteratedDeriv_three_erratum5Amp]; push_cast; ring
    have hθ_in : InClassA 3 0 (fun x : ℝ ↦ iteratedDeriv 3 erratum5Amp (θ * x)) := by
      have hfun : (fun x : ℝ ↦ iteratedDeriv 3 erratum5Amp (θ * x)) =
          fun x : ℝ ↦ (24 * (θ : ℂ)) * (x : ℂ) ^ 1 + (120 * (θ : ℂ) ^ 3) * (x : ℂ) ^ 3 := by
        ext x; rw [iteratedDeriv_three_erratum5Amp]; push_cast; ring
      rw [hfun]
      exact ((inClassA_ofReal_pow (n := 1) (τ := 3) (by norm_num)).const_mul _).add
        ((inClassA_ofReal_pow (n := 3) (τ := 3) (by norm_num)).const_mul _)
    have hcongr : tildeI 1 2 1 fθ 1 =
        tildeI 1 2 ((3 : ℝ) + 1) (fun x ↦ iteratedDeriv 3 erratum5Amp (θ * x)) 1 :=
      tildeI_congr_Ioi (Or.inl rfl) zero_lt_one (by norm_num) zero_lt_one (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfθ_in hθ_in fun x _ ↦ by
          dsimp only [fθ]
          rw [sub_self, Real.rpow_zero, show ((3 : ℝ) + 1) - 1 = (3 : ℕ) by norm_num,
            Real.rpow_natCast]
          push_cast; ring
    rw [Nat.cast_ofNat, heven, hcongr]; ring
  change tildeJ 1 2 erratum5Amp 1 = ((Nat.factorial 3 : ℝ) : ℂ)⁻¹ * tildeJ 1 2 fθ 1 at hθeq
  rw [hJ_lhs, hJ_rhs, show ((Nat.factorial 3 : ℝ) : ℂ)⁻¹ *
      (2 * tildeI 1 2 ((3 : ℝ) + 1) (fun x ↦ iteratedDeriv 3 erratum5Amp (θ * x)) 1) =
    2 * (((Nat.factorial 3 : ℝ) : ℂ)⁻¹ *
      tildeI 1 2 ((3 : ℝ) + 1) (fun x ↦ iteratedDeriv 3 erratum5Amp (θ * x)) 1) by ring] at hθeq
  exact not_exists_theta_algebraic θ (mul_left_cancel₀ two_ne_zero hθeq)

end Erratum5

end

end Papers.arxiv_2005_12754
