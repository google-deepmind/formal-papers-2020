module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Analytic Cutoff Bounds for the Cauchy Identity (`arXiv:2003.09215`)

Helper bounds for the normed-field cutoff limit of Theorem 7 (`CauchyID`,
`SchurPolynomialsThroughLGVLemma.tex:225-228,257`) in
`Papers.arxiv_2003_09215.CauchyIdentityLGV`, allowing arbitrary (not necessarily injective)
variables `u, v : Fin n → K` with `‖u i * v j‖ < 1`.
-/

public section

namespace Papers.arxiv_2003_09215

open Finset

/-- Polynomial bound `(D + 1) ^ (n * n)` on the number of bounded semistandard Young tableaux of
shape `μ` fitting inside the `n × D` rectangle. -/
theorem card_boundedSSYT_le_of_colLen_rowLen {n D : ℕ} {μ : YoungDiagram}
    (hcol : μ.colLen 0 ≤ n) (hrow : μ.rowLen 0 ≤ D) :
    Fintype.card (TauCeti.BoundedSSYT n μ) ≤ (D + 1) ^ (n * n) := by
  classical
  let b : TauCeti.BoundedSSYT n μ → Fin n → Fin n → Fin (D + 1) := fun T i j ↦
    ⟨((Finset.range (μ.rowLen i)).filter (fun c ↦ T.1 i c ≤ (j : ℕ))).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans <| by
        rw [Finset.card_range]; exact (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hrow)⟩
  have hchar : ∀ (T : TauCeti.BoundedSSYT n μ) (i j : Fin n) {c : ℕ},
      c < μ.rowLen i → (T.1 i c ≤ (j : ℕ) ↔ c < (b T i j : ℕ)) := by
    intro T i j c hc
    set S := (Finset.range (μ.rowLen i)).filter (fun c' ↦ T.1 i c' ≤ (j : ℕ))
    have hdown : ∀ c' ∈ S, ∀ c'' ≤ c', c'' ∈ S := fun c' hc' c'' hc'' ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_range] at hc' ⊢
      refine ⟨lt_of_le_of_lt hc'' hc'.1, le_trans ?_ hc'.2⟩
      exact T.1.row_weak_of_le hc'' (YoungDiagram.mem_iff_lt_rowLen.mpr hc'.1)
    constructor
    · intro hle
      have hsub : Finset.range (c + 1) ⊆ S := fun c'' hc'' ↦
        hdown c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hle⟩) c''
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc''))
      simpa using Finset.card_le_card hsub
    · intro hlt
      by_contra hnot
      have hsub : S ⊆ Finset.range c := fun c' hc' ↦ by
        rw [Finset.mem_range]; by_contra hle
        exact hnot (Finset.mem_filter.mp (hdown c' hc' c (not_lt.mp hle))).2
      exact absurd (Finset.card_le_card hsub) (by simpa using hlt)
  have hinj : Function.Injective b := by
    intro T₁ T₂ hbeq
    refine Subtype.ext (SemistandardYoungTableau.ext fun i c ↦ ?_)
    by_cases hmem : (i, c) ∈ μ
    · have hi : i < n := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
        (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) hmem)) hcol
      have hc : c < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have h1 : T₁.1 i c < n := TauCeti.BoundedSSYT.entry_lt T₁ hmem
      have h2 : T₂.1 i c < n := TauCeti.BoundedSSYT.entry_lt T₂ hmem
      have hle₁₂ : T₁.1 i c ≤ T₂.1 i c := by
        have hbv : (b T₁ ⟨i, hi⟩ ⟨T₂.1 i c, h2⟩ : ℕ) = (b T₂ ⟨i, hi⟩ ⟨T₂.1 i c, h2⟩ : ℕ) :=
          congrArg Fin.val (congrFun (congrFun hbeq ⟨i, hi⟩) ⟨T₂.1 i c, h2⟩)
        have hm2 := (hchar T₂ ⟨i, hi⟩ ⟨T₂.1 i c, h2⟩ hc).mp le_rfl
        rw [← hbv] at hm2
        exact (hchar T₁ ⟨i, hi⟩ ⟨T₂.1 i c, h2⟩ hc).mpr hm2
      have hle₂₁ : T₂.1 i c ≤ T₁.1 i c := by
        have hbv : (b T₁ ⟨i, hi⟩ ⟨T₁.1 i c, h1⟩ : ℕ) = (b T₂ ⟨i, hi⟩ ⟨T₁.1 i c, h1⟩ : ℕ) :=
          congrArg Fin.val (congrFun (congrFun hbeq ⟨i, hi⟩) ⟨T₁.1 i c, h1⟩)
        have hm1 := (hchar T₁ ⟨i, hi⟩ ⟨T₁.1 i c, h1⟩ hc).mp le_rfl
        rw [hbv] at hm1
        exact (hchar T₂ ⟨i, hi⟩ ⟨T₁.1 i c, h1⟩ hc).mpr hm1
      exact le_antisymm hle₁₂ hle₂₁
    · rw [T₁.1.zeros hmem, T₂.1.zeros hmem]
  calc
    Fintype.card (TauCeti.BoundedSSYT n μ) ≤ Fintype.card (Fin n → Fin n → Fin (D + 1)) :=
      Fintype.card_le_of_injective b hinj
    _ = (D + 1) ^ (n * n) := by simp [pow_mul]

/-- The difference between the product of degree-`≤ D` geometric partial sums and the sum of
complete homogeneous polynomials `∑_{d ≤ D} h_d(u_i v_j)` converges to `0` as `D → ∞`. -/
theorem cauchy_prod_geom_sub_sum_hsymm_tendsto_zero {K : Type*} [NormedField K] {n : ℕ}
    (hn : 0 < n) (u v : Fin n → K) (hnorm : ∀ i j, ‖u i * v j‖ < 1) :
    Filter.Tendsto (fun D : ℕ ↦
        (∏ p : Fin n × Fin n, ∑ k ∈ Finset.range (D + 1), (u p.1 * v p.2) ^ k) -
          ∑ d ∈ Finset.range (D + 1),
            MvPolynomial.aeval (fun p : Fin n × Fin n ↦ u p.1 * v p.2)
              (MvPolynomial.hsymm (Fin n × Fin n) K d))
      Filter.atTop (nhds 0) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let r : ℝ := Finset.sup' Finset.univ ⟨(i₀, i₀), Finset.mem_univ _⟩
    (fun p : Fin n × Fin n ↦ ‖u p.1 * v p.2‖)
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖u p.1 * v p.2‖) (Finset.mem_univ (i₀, i₀)))
  have hr1 : r < 1 := (Finset.sup'_lt_iff ⟨(i₀, i₀), Finset.mem_univ _⟩).mpr
    fun p _ ↦ hnorm p.1 p.2
  have hdiff : ∀ D : ℕ,
      (∏ p : Fin n × Fin n, ∑ k ∈ Finset.range (D + 1), (u p.1 * v p.2) ^ k) -
        (∑ d ∈ Finset.range (D + 1),
          MvPolynomial.aeval (fun p : Fin n × Fin n ↦ u p.1 * v p.2)
            (MvPolynomial.hsymm (Fin n × Fin n) K d)) =
      ∑ γ ∈ (Fintype.piFinset fun _ : Fin n × Fin n ↦ Finset.range (D + 1)).filter
          (fun γ ↦ D < ∑ p : Fin n × Fin n, γ p),
        ∏ p : Fin n × Fin n, (u p.1 * v p.2) ^ γ p := fun D ↦ by
    have hP_exp : (∏ p : Fin n × Fin n, ∑ k ∈ Finset.range (D + 1), (u p.1 * v p.2) ^ k) =
        ∑ γ ∈ Fintype.piFinset (fun _ : Fin n × Fin n ↦ Finset.range (D + 1)),
          ∏ p : Fin n × Fin n, (u p.1 * v p.2) ^ γ p := by
      rw [Finset.prod_univ_sum]
    have hS_exp : (∑ d ∈ Finset.range (D + 1),
          MvPolynomial.aeval (fun p : Fin n × Fin n ↦ u p.1 * v p.2)
            (MvPolynomial.hsymm (Fin n × Fin n) K d)) =
        ∑ γ ∈ (Fintype.piFinset
            (fun _ : Fin n × Fin n ↦ Finset.range (D + 1))).filter
              (fun γ ↦ ∑ p : Fin n × Fin n, γ p ≤ D),
          ∏ p : Fin n × Fin n, (u p.1 * v p.2) ^ γ p := by
      simp_rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum, map_prod, map_pow, MvPolynomial.aeval_X]
      rw [Finset.sum_sigma' (s := Finset.range (D + 1))
        (t := fun d ↦ Finset.univ.piAntidiag d)
        (f := fun _ γ ↦ ∏ p : Fin n × Fin n, (u p.1 * v p.2) ^ γ p)]
      refine Finset.sum_bij (fun s _ ↦ s.2) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
        (fun γ hγ ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hs
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun p ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), by rw [hs.2.1]; omega⟩
        exact (Finset.single_le_sum (f := s.2) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ p)).trans (hs.2.1 ▸ Nat.le_of_lt_succ hs.1)
      · rw [Finset.mem_sigma, Finset.mem_piAntidiag] at hs₁ hs₂
        have hd : s₁.1 = s₂.1 := by rw [← hs₁.2.1, ← hs₂.2.1, h]
        exact Sigma.ext hd (heq_of_eq h)
      · rw [Finset.mem_filter, Fintype.mem_piFinset] at hγ
        refine ⟨⟨∑ p, γ p, γ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hγ.2),
          Finset.mem_piAntidiag.mpr ⟨rfl, fun p _ ↦ Finset.mem_univ p⟩⟩, rfl⟩
    rw [hP_exp, hS_exp, ← Finset.sum_filter_add_sum_filter_not
      (Fintype.piFinset fun _ : Fin n × Fin n ↦ Finset.range (D + 1))
      (fun γ ↦ ∑ p : Fin n × Fin n, γ p ≤ D)]
    simp_rw [not_le, add_sub_cancel_left]
  refine squeeze_zero_norm (fun D ↦ ?_) ((tendsto_pow_const_mul_const_pow_of_lt_one
    (n * n) hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1))
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ γ ∈ (Fintype.piFinset fun _ : Fin n × Fin n ↦ Finset.range (D + 1)).filter
      (fun γ ↦ D < ∑ p : Fin n × Fin n, γ p),
      ‖∏ p : Fin n × Fin n, (u p.1 * v p.2) ^ γ p‖ ≤ r ^ (D + 1) := fun γ hγ ↦ by
    rw [Finset.mem_filter] at hγ
    rw [norm_prod]
    calc
      ∏ p : Fin n × Fin n, ‖(u p.1 * v p.2) ^ γ p‖
          ≤ ∏ p : Fin n × Fin n, r ^ γ p := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun p _ ↦ by
              rw [norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _)
                (Finset.le_sup' (fun q : Fin n × Fin n ↦ ‖u q.1 * v q.2‖) (Finset.mem_univ p)) _
      _ = r ^ (∑ p : Fin n × Fin n, γ p) := Finset.prod_pow_eq_pow_sum Finset.univ γ r
      _ ≤ r ^ (D + 1) := pow_le_pow_of_le_one hr0 hr1.le hγ.2
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Fintype.piFinset fun _ : Fin n × Fin n ↦ Finset.range (D + 1)).filter
      (fun γ ↦ D < ∑ p, γ p)).card ≤ (D + 1) ^ (n * n) :=
    (Finset.card_filter_le _ _).trans <| by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Finset.card_range]
  have hcard_r : (((Fintype.piFinset fun _ : Fin n × Fin n ↦ Finset.range (D + 1)).filter
      (fun γ ↦ D < ∑ p, γ p)).card : ℝ) ≤ (D + 1 : ℝ) ^ (n * n) := by exact_mod_cast hcard
  calc
    (((Fintype.piFinset fun _ : Fin n × Fin n ↦ Finset.range (D + 1)).filter
        (fun γ ↦ D < ∑ p, γ p)).card : ℝ) * r ^ (D + 1)
        ≤ (D + 1 : ℝ) ^ (n * n) * r ^ (D + 1) :=
          mul_le_mul_of_nonneg_right hcard_r (pow_nonneg hr0 _)
    _ = ((fun m : ℕ ↦ (m : ℝ) ^ (n * n) * r ^ m) ∘ fun D : ℕ ↦ D + 1) D := by
          dsimp only [Function.comp_def]; push_cast; rfl

/-- Polynomial-vs-geometric tail bound for the Young-diagram cutoff sum over diagrams
`μ ∈ F D` satisfying `μ.colLen 0 ≤ n`, `μ.rowLen 0 ≤ D`, `D < μ.card`, and
`(F D).card ≤ (D + 1) ^ n`. -/
theorem cauchy_tail_diagrams_tendsto_zero {K : Type*} [NormedField K] {n : ℕ}
    (hn : 0 < n) (u v : Fin n → K) (hnorm : ∀ i j, ‖u i * v j‖ < 1)
    (F : ℕ → Finset YoungDiagram)
    (hF_mem : ∀ D μ, μ ∈ F D → μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ D ∧ D < μ.card)
    (hF_card : ∀ D, (F D).card ≤ (D + 1) ^ n) :
    Filter.Tendsto (fun D : ℕ ↦ ∑ μ ∈ F D,
        MvPolynomial.aeval u (TauCeti.diagramSchurPoly n K μ) *
          MvPolynomial.aeval v (TauCeti.diagramSchurPoly n K μ))
      Filter.atTop (nhds 0) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let r : ℝ := Finset.sup' Finset.univ ⟨(i₀, i₀), Finset.mem_univ _⟩
    (fun p : Fin n × Fin n ↦ ‖u p.1 * v p.2‖)
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖u p.1 * v p.2‖) (Finset.mem_univ (i₀, i₀)))
  have hr1 : r < 1 := (Finset.sup'_lt_iff ⟨(i₀, i₀), Finset.mem_univ _⟩).mpr
    fun p _ ↦ hnorm p.1 p.2
  let U : ℝ := Finset.sup' Finset.univ ⟨i₀, Finset.mem_univ _⟩ (fun i ↦ ‖u i‖)
  let V : ℝ := Finset.sup' Finset.univ ⟨i₀, Finset.mem_univ _⟩ (fun j ↦ ‖v j‖)
  have hUV : U * V ≤ r := by
    obtain ⟨iu, _, hiu⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ _⟩ (fun i ↦ ‖u i‖)
    obtain ⟨jv, _, hjv⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ _⟩ (fun j ↦ ‖v j‖)
    dsimp only [U, V, r]; rw [hiu, hjv, ← norm_mul]
    exact Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖u p.1 * v p.2‖) (Finset.mem_univ (iu, jv))
  have hnorm_poly : ∀ (w : Fin n → K) (W : ℝ), (∀ i, ‖w i‖ ≤ W) → (0 ≤ W) →
      ∀ (μ : YoungDiagram), ‖MvPolynomial.aeval w (TauCeti.diagramSchurPoly n K μ)‖ ≤
        (Fintype.card (TauCeti.BoundedSSYT n μ) : ℝ) * W ^ μ.card := by
    intro w W hw hW μ
    change ‖MvPolynomial.eval w (TauCeti.diagramSchurPoly n K μ)‖ ≤ _
    rw [TauCeti.eval_diagramSchurPoly]
    refine (norm_sum_le _ _).trans ?_
    have hT : ∀ T : TauCeti.BoundedSSYT n μ,
        ‖∏ i : Fin n, w i ^ TauCeti.BoundedSSYT.weight T i‖ ≤ W ^ μ.card := fun T ↦ by
      rw [norm_prod]
      calc
        ∏ i : Fin n, ‖w i ^ TauCeti.BoundedSSYT.weight T i‖
            ≤ ∏ i : Fin n, W ^ TauCeti.BoundedSSYT.weight T i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
                rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw i) _
        _ = W ^ (∑ i : Fin n, TauCeti.BoundedSSYT.weight T i) :=
              Finset.prod_pow_eq_pow_sum Finset.univ (TauCeti.BoundedSSYT.weight T) W
        _ = W ^ μ.card := by rw [TauCeti.BoundedSSYT.sum_weight]
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun T _ ↦ hT T).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  refine squeeze_zero_norm (fun D ↦ ?_) ((tendsto_pow_const_mul_const_pow_of_lt_one
    (n + 2 * (n * n)) hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1))
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ μ ∈ F D,
      ‖MvPolynomial.aeval u (TauCeti.diagramSchurPoly n K μ) *
        MvPolynomial.aeval v (TauCeti.diagramSchurPoly n K μ)‖ ≤
        ((D + 1 : ℝ) ^ (n * n)) ^ 2 * r ^ (D + 1) := fun μ hμ ↦ by
    obtain ⟨hcol, hrow, hcard_gt⟩ := hF_mem D μ hμ
    have hU0 : 0 ≤ U := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun i ↦ ‖u i‖) (Finset.mem_univ i₀))
    have hV0 : 0 ≤ V := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ i₀))
    have hu_norm := hnorm_poly u U
      (fun i ↦ Finset.le_sup' (fun i ↦ ‖u i‖) (Finset.mem_univ i)) hU0 μ
    have hv_norm := hnorm_poly v V
      (fun j ↦ Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ j)) hV0 μ
    have hcard_ssyt : (Fintype.card (TauCeti.BoundedSSYT n μ) : ℝ) ≤ (D + 1 : ℝ) ^ (n * n) := by
      exact_mod_cast card_boundedSSYT_le_of_colLen_rowLen hcol hrow
    rw [norm_mul]
    calc
      ‖MvPolynomial.aeval u (TauCeti.diagramSchurPoly n K μ)‖ *
          ‖MvPolynomial.aeval v (TauCeti.diagramSchurPoly n K μ)‖
          ≤ ((Fintype.card (TauCeti.BoundedSSYT n μ) : ℝ) * U ^ μ.card) *
              ((Fintype.card (TauCeti.BoundedSSYT n μ) : ℝ) * V ^ μ.card) :=
            mul_le_mul hu_norm hv_norm (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hU0 _))
      _ = (Fintype.card (TauCeti.BoundedSSYT n μ) : ℝ) ^ 2 * (U * V) ^ μ.card := by
            rw [mul_pow]; ring
      _ ≤ ((D + 1 : ℝ) ^ (n * n)) ^ 2 * r ^ (D + 1) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_ssyt 2)
              ((pow_le_pow_left₀ (mul_nonneg hU0 hV0) hUV _).trans
                (pow_le_pow_of_le_one hr0 hr1.le hcard_gt))
              (pow_nonneg (mul_nonneg hU0 hV0) _) (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_yd_r : ((F D).card : ℝ) ≤ (D + 1 : ℝ) ^ n := by exact_mod_cast hF_card D
  calc
    ((F D).card : ℝ) * (((D + 1 : ℝ) ^ (n * n)) ^ 2 * r ^ (D + 1))
        ≤ (D + 1 : ℝ) ^ n * (((D + 1 : ℝ) ^ (n * n)) ^ 2 * r ^ (D + 1)) :=
          mul_le_mul_of_nonneg_right hcard_yd_r
            (mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))
    _ = ((fun m : ℕ ↦ (m : ℝ) ^ (n + 2 * (n * n)) * r ^ m) ∘ fun D : ℕ ↦ D + 1) D := by
          dsimp only [Function.comp_def]; push_cast
          rw [← pow_mul, mul_comm (n * n) 2, ← mul_assoc, ← pow_add]

end Papers.arxiv_2003_09215
