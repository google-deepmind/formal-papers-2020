module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. P. Pakshirajan and M. Sreehari,
"An elementary construction of the Wiener measure", arXiv:2011.05584 (v1),
https://arxiv.org/abs/2011.05584. Original paper copyright (c) 2020 R. P. Pakshirajan and
M. Sreehari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_05584.Defs

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Papers.arxiv_2011_05584.CompactSetFunction
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Elementary Tightness of $\varphi$ and $\mu(\mathbf{C}) = 1$ (`arXiv:2011.05584v1`)

This module establishes the tightness identity $\mu(\mathbf{C}) = 1$ (`wienerOuterSetFun_univ`,
`wienerSetFunReal_univ`) directly from the intrinsic definitions of `compactPhi` and
`wienerOuterSetFun` in `Defs.lean`, without appealing to `Donsker` or any pre-existing Wiener
measure.

The proof combines:
1. Compactness of Hölder-equicontinuous balls `holderCompactSet M` in `WienerPath0` via
   Arzelà–Ascoli (`ArzelaAscoli.isCompact_closure_range_of_equicontinuous`).
2. Piecewise linear path interpolation `pwlPath` mapping any finite time-grid vector satisfying a
   discrete $1/8$-Hölder bound into `holderCompactSet (3 * C)`.
3. A uniform finite-set dyadic chaining bound under `fddGaussian u` using Gaussian 4th moments
   (`TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal`) and Markov's inequality.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_05584

/-! ### 1. Compact Hölder balls in `WienerPath0` -/

/-- The closed $(1/8)$-Hölder ball of radius $M \ge 0$ in `WienerPath0`. -/
def holderCompactSet (M : ℝ) : Set WienerPath0 :=
  {x : WienerPath0 | ∀ s t : unitInterval,
    |(x : C(unitInterval, ℝ)) t - (x : C(unitInterval, ℝ)) s| ≤
      M * |(t : ℝ) - (s : ℝ)| ^ (1 / 8 : ℝ)}

/-- Unfolding identity for `holderCompactSet`. -/
theorem holderCompactSet_def (M : ℝ) :
    holderCompactSet M =
      {x : WienerPath0 | ∀ s t : unitInterval,
        |(x : C(unitInterval, ℝ)) t - (x : C(unitInterval, ℝ)) s| ≤
          M * |(t : ℝ) - (s : ℝ)| ^ (1 / 8 : ℝ)} :=
  (rfl)

@[simp, grind =]
theorem mem_holderCompactSet_iff {M : ℝ} {x : WienerPath0} :
    x ∈ holderCompactSet M ↔
      ∀ s t : unitInterval,
        |(x : C(unitInterval, ℝ)) t - (x : C(unitInterval, ℝ)) s| ≤
          M * |(t : ℝ) - (s : ℝ)| ^ (1 / 8 : ℝ) :=
  (Iff.rfl)

/-- For every $M \in \mathbb{R}$, `holderCompactSet M` is compact in `WienerPath0`. -/
theorem isCompact_holderCompactSet (M : ℝ) : IsCompact (holderCompactSet M) := by
  by_cases hM : M < 0
  · have hempty : holderCompactSet M = ∅ := by
      ext x
      simp only [mem_holderCompactSet_iff, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      refine ⟨0, 1, ?_⟩
      have h0 : (x : C(unitInterval, ℝ)) 0 = 0 := WienerPath0.eval_zero x
      rw [h0]
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero, abs_one, Real.one_rpow, mul_one]
      have hx1 := abs_nonneg ((x : C(unitInterval, ℝ)) 1)
      linarith
    rw [hempty]
    exact isCompact_empty
  have hM₀ : 0 ≤ M := not_lt.mp hM
  let K : Set C(unitInterval, ℝ) := Subtype.val '' holderCompactSet M
  have hK_closed : IsClosed K := by
    have hKeq : K =
        {γ : C(unitInterval, ℝ) | γ 0 = 0} ∩
          ⋂ (s : unitInterval) (t : unitInterval),
            {γ : C(unitInterval, ℝ) | |γ t - γ s| ≤ M * |(t : ℝ) - (s : ℝ)| ^ (1 / 8 : ℝ)} := by
      ext γ
      simp only [K, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
        Subtype.exists]
      constructor
      · rintro ⟨x, hx_sub, hx_mem, rfl⟩
        exact ⟨mem_wienerSubmodule0_iff.mp hx_sub, fun s t ↦ hx_mem s t⟩
      · rintro ⟨h0, hholder⟩
        exact ⟨γ, mem_wienerSubmodule0_iff.mpr h0, fun s t ↦ hholder s t, rfl⟩
    rw [hKeq]
    refine (isClosed_eq (ContinuousMap.evalCLM ℝ (0 : unitInterval)).continuous
      continuous_const).inter ?_
    refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ ?_
    exact isClosed_le
      ((ContinuousMap.evalCLM ℝ t).continuous.sub
        (ContinuousMap.evalCLM ℝ s).continuous).abs
      continuous_const
  let f : holderCompactSet M → C(unitInterval, ℝ) := fun x ↦ (x.1 : C(unitInterval, ℝ))
  have hf_equi : Equicontinuous fun x : holderCompactSet M ↦ ⇑(f x) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    by_cases hM0 : M = 0
    · refine ⟨1, zero_lt_one, fun t _ x ↦ ?_⟩
      have hx : |(x.1 : C(unitInterval, ℝ)) t - (x.1 : C(unitInterval, ℝ)) s| ≤ 0 := by
        simpa [hM0] using x.2 s t
      exact lt_of_le_of_lt (by simpa [Real.dist_eq, abs_sub_comm] using hx) hε
    · have hMpos : 0 < M := lt_of_le_of_ne hM₀ (Ne.symm hM0)
      refine ⟨(ε / (2 * M)) ^ (8 : ℝ), Real.rpow_pos_of_pos (by positivity) _,
        fun t ht x ↦ ?_⟩
      have hx := x.2 t s
      have hdist_lt : |(s : ℝ) - (t : ℝ)| < (ε / (2 * M)) ^ (8 : ℝ) := by
        simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using ht
      have hrpow : |(s : ℝ) - (t : ℝ)| ^ (1 / 8 : ℝ) ≤
          ((ε / (2 * M)) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hdist_lt.le (by positivity)
      have hrpow_eq : ((ε / (2 * M)) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) = ε / (2 * M) := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      calc
        dist ((f x) s) ((f x) t) = |(x.1 : C(unitInterval, ℝ)) s -
            (x.1 : C(unitInterval, ℝ)) t| := Real.dist_eq _ _
        _ ≤ M * |(s : ℝ) - (t : ℝ)| ^ (1 / 8 : ℝ) := hx
        _ ≤ M * (ε / (2 * M)) :=
          mul_le_mul_of_nonneg_left (hrpow.trans_eq hrpow_eq) hM₀
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  have hf_pt : ∀ t : unitInterval,
      ∃ Q : Set ℝ, IsCompact Q ∧ ∀ x : holderCompactSet M, f x t ∈ Q := by
    intro t
    refine ⟨Set.Icc (-M) M, isCompact_Icc, fun x ↦ ?_⟩
    have hx := x.2 0 t
    rw [WienerPath0.eval_zero, sub_zero, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at hx
    have ht1 : (t : ℝ) ^ (1 / 8 : ℝ) ≤ 1 :=
      Real.rpow_le_one t.2.1 t.2.2 (by positivity)
    exact abs_le.mp (hx.trans (mul_le_of_le_one_right hM₀ ht1))
  have hclosure : IsCompact (closure (Set.range f)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hf_equi hf_pt
  have hrange : Set.range f = K := by
    ext γ
    simp [f, K]
  rw [hrange, hK_closed.closure_eq] at hclosure
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  exact hclosure

/-! ### 2. Piecewise linear path interpolation on finite grids -/

private noncomputable def pwlFun {m : ℕ} (s : Fin (m + 1) → unitInterval)
    (val : Fin (m + 1) → ℝ) (t : unitInterval) : ℝ :=
  ∑ j : Fin m,
    ((val j.succ - val j.castSucc) / ((s j.succ : ℝ) - (s j.castSucc : ℝ))) *
      max 0 (min (t : ℝ) (s j.succ : ℝ) - (s j.castSucc : ℝ))

private lemma continuous_pwlFun {m : ℕ} (s : Fin (m + 1) → unitInterval)
    (val : Fin (m + 1) → ℝ) : Continuous (pwlFun s val) := by
  unfold pwlFun
  fun_prop

private lemma pwlFun_zero {m : ℕ} {s : Fin (m + 1) → unitInterval} (hs0 : s 0 = 0)
    (hs : StrictMono s) (val : Fin (m + 1) → ℝ) : pwlFun s val 0 = 0 := by
  unfold pwlFun
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0j : (0 : ℝ) ≤ (s j.castSucc : ℝ) := by
    rw [← Set.Icc.coe_zero, ← hs0]
    exact Subtype.coe_le_coe.mpr (hs.monotone (Fin.zero_le _))
  have hmin : min (0 : ℝ) (s j.succ : ℝ) - (s j.castSucc : ℝ) ≤ 0 := by
    linarith [min_le_left (0 : ℝ) (s j.succ : ℝ)]
  rw [Set.Icc.coe_zero, max_eq_left hmin, mul_zero]

private noncomputable def pwlPath {m : ℕ} {s : Fin (m + 1) → unitInterval} (hs0 : s 0 = 0)
    (hs : StrictMono s) (val : Fin (m + 1) → ℝ) : WienerPath0 :=
  ⟨⟨pwlFun s val, continuous_pwlFun s val⟩, mem_wienerSubmodule0_iff.mpr (pwlFun_zero hs0 hs val)⟩

private lemma pwlFun_apply_node {m : ℕ} {s : Fin (m + 1) → unitInterval} (hs : StrictMono s)
    (val : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    pwlFun s val (s k) = val k - val 0 := by
  unfold pwlFun
  have hterm : ∀ j : Fin m,
      ((val j.succ - val j.castSucc) / ((s j.succ : ℝ) - (s j.castSucc : ℝ))) *
        max 0 (min (s k : ℝ) (s j.succ : ℝ) - (s j.castSucc : ℝ)) =
      if j.1 < k.1 then val j.succ - val j.castSucc else 0 := by
    intro j
    by_cases hj : j.1 < k.1
    · simp only [hj, ↓reduceIte]
      have hjk : j.succ ≤ k := hj
      have hsjk : (s j.succ : ℝ) ≤ (s k : ℝ) := Subtype.coe_le_coe.mpr (hs.monotone hjk)
      have hs_lt : (s j.castSucc : ℝ) < (s j.succ : ℝ) :=
        Subtype.coe_lt_coe.mpr (hs j.castSucc_lt_succ)
      rw [min_eq_right hsjk, max_eq_right (sub_nonneg.mpr hs_lt.le),
        div_mul_cancel₀ _ (sub_ne_zero.mpr hs_lt.ne')]
    · simp only [hj, ↓reduceIte]
      have hkj : k ≤ j.castSucc := Fin.le_def.mpr (not_lt.mp hj)
      have hskj : (s k : ℝ) ≤ (s j.castSucc : ℝ) := Subtype.coe_le_coe.mpr (hs.monotone hkj)
      have hmin : min (s k : ℝ) (s j.succ : ℝ) - (s j.castSucc : ℝ) ≤ 0 :=
        sub_nonpos.mpr ((min_le_left _ _).trans hskj)
      rw [max_eq_left hmin, mul_zero]
  simp_rw [hterm]
  have hsum : ∀ (n : ℕ) (hn : n ≤ m),
      (∑ j : Fin m, if j.1 < n then val j.succ - val j.castSucc else 0) =
        val ⟨n, Nat.lt_succ_of_le hn⟩ - val 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      have hn_lt : n < m := hn
      have hsplit : ∀ j : Fin m,
          (if j.1 < n + 1 then val j.succ - val j.castSucc else 0) =
            (if j.1 < n then val j.succ - val j.castSucc else 0) +
              (if j.1 = n then val j.succ - val j.castSucc else 0) := by
        intro j
        split_ifs <;> first | omega | ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih hn_lt.le]
      have hsingle :
          (∑ j : Fin m, if j.1 = n then val j.succ - val j.castSucc else 0) =
            val ⟨n + 1, Nat.lt_succ_of_le hn⟩ - val ⟨n, Nat.lt_succ_of_le hn_lt.le⟩ := by
        rw [Finset.sum_eq_single ⟨n, hn_lt⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ n := fun h ↦ hb (Fin.ext h)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsingle]
      ring
  exact hsum k.1 (Nat.le_of_lt_succ k.isLt)

private lemma pwlFun_eq_of_ge_last {m : ℕ} {s : Fin (m + 1) → unitInterval} (hs : StrictMono s)
    (val : Fin (m + 1) → ℝ) {t : unitInterval} (ht : s (Fin.last m) ≤ t) :
    pwlFun s val t = val (Fin.last m) - val 0 := by
  rw [← pwlFun_apply_node hs val (Fin.last m)]
  unfold pwlFun
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj1 : (s j.succ : ℝ) ≤ (s (Fin.last m) : ℝ) :=
    Subtype.coe_le_coe.mpr (hs.monotone (Fin.le_last j.succ))
  have hj2 : (s j.succ : ℝ) ≤ (t : ℝ) := hj1.trans (Subtype.coe_le_coe.mpr ht)
  rw [min_eq_right hj2, min_eq_right hj1]

private lemma pwlFun_eq_on_segment {m : ℕ} {s : Fin (m + 1) → unitInterval} (hs : StrictMono s)
    (val : Fin (m + 1) → ℝ) (i : Fin m) {t : unitInterval}
    (ht₁ : s i.castSucc ≤ t) (ht₂ : t ≤ s i.succ) :
    pwlFun s val t =
      (val i.castSucc - val 0) +
        ((val i.succ - val i.castSucc) / ((s i.succ : ℝ) - (s i.castSucc : ℝ))) *
          ((t : ℝ) - (s i.castSucc : ℝ)) := by
  have hbase : pwlFun s val (s i.castSucc) = val i.castSucc - val 0 :=
    pwlFun_apply_node hs val i.castSucc
  have hdiff : pwlFun s val t - pwlFun s val (s i.castSucc) =
      ((val i.succ - val i.castSucc) / ((s i.succ : ℝ) - (s i.castSucc : ℝ))) *
        ((t : ℝ) - (s i.castSucc : ℝ)) := by
    unfold pwlFun
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · have h1 : min (t : ℝ) (s i.succ : ℝ) - (s i.castSucc : ℝ) =
          (t : ℝ) - (s i.castSucc : ℝ) := by
        rw [min_eq_left (Subtype.coe_le_coe.mpr ht₂)]
      have h2 : min (s i.castSucc : ℝ) (s i.succ : ℝ) - (s i.castSucc : ℝ) = 0 := by
        have hlt : (s i.castSucc : ℝ) ≤ (s i.succ : ℝ) :=
          Subtype.coe_le_coe.mpr (hs.monotone (Fin.castSucc_le_succ i))
        rw [min_eq_left hlt, sub_self]
      rw [h1, h2, max_eq_right (sub_nonneg.mpr (Subtype.coe_le_coe.mpr ht₁)), max_self, mul_zero,
        sub_zero]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hj_le : j.succ ≤ i.castSucc := hlt
        have h1 : (s j.succ : ℝ) ≤ (s i.castSucc : ℝ) :=
          Subtype.coe_le_coe.mpr (hs.monotone hj_le)
        have h2 : (s j.succ : ℝ) ≤ (t : ℝ) := h1.trans (Subtype.coe_le_coe.mpr ht₁)
        rw [min_eq_right h2, min_eq_right h1, sub_self]
      · have hi_le : i.succ ≤ j.castSucc := hgt
        have h1 : (t : ℝ) ≤ (s j.castSucc : ℝ) :=
          (Subtype.coe_le_coe.mpr ht₂).trans (Subtype.coe_le_coe.mpr (hs.monotone hi_le))
        have h2 : (s i.castSucc : ℝ) ≤ (s j.castSucc : ℝ) :=
          (Subtype.coe_le_coe.mpr ht₁).trans h1
        have hm1 : min (t : ℝ) (s j.succ : ℝ) - (s j.castSucc : ℝ) ≤ 0 :=
          sub_nonpos.mpr ((min_le_left _ _).trans h1)
        have hm2 : min (s i.castSucc : ℝ) (s j.succ : ℝ) - (s j.castSucc : ℝ) ≤ 0 :=
          sub_nonpos.mpr ((min_le_left _ _).trans h2)
        rw [max_eq_left hm1, max_eq_left hm2, mul_zero, sub_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  linarith

private lemma exists_segment_of_le_last {m : ℕ} {s : Fin (m + 1) → unitInterval}
    (hs0 : s 0 = 0) (_hs : StrictMono s) {t : unitInterval} (ht : t ≤ s (Fin.last m)) (hm : 0 < m) :
    ∃ i : Fin m, s i.castSucc ≤ t ∧ t ≤ s i.succ := by
  by_contra hnone
  push Not at hnone
  have hstep : ∀ j : ℕ, (hj : j ≤ m) → s ⟨j, Nat.lt_succ_of_le hj⟩ ≤ t := by
    intro j
    induction j with
    | zero =>
      intro _
      change s 0 ≤ t
      rw [hs0]
      exact t.2.1
    | succ j ih =>
      intro hj
      have hj_lt : j < m := hj
      have hprev : s ⟨j, Nat.lt_succ_of_le hj_lt.le⟩ ≤ t := ih hj_lt.le
      exact (hnone ⟨j, hj_lt⟩ hprev).le
  have hlast := hstep m le_rfl
  change s (Fin.last m) ≤ t at hlast
  have h_eq : t = s (Fin.last m) := le_antisymm ht hlast
  have hm1 : m - 1 < m := Nat.sub_lt hm zero_lt_one
  have hlt1 : s ⟨m - 1, Nat.lt_succ_of_le hm1.le⟩ ≤ t := hstep (m - 1) hm1.le
  have hsucc : (⟨m - 1, hm1⟩ : Fin m).succ = Fin.last m := by
    ext
    simp [Nat.sub_add_cancel hm]
  have hcontra := hnone ⟨m - 1, hm1⟩ hlt1
  rw [hsucc, ← h_eq] at hcontra
  exact lt_irrefl _ hcontra

private lemma pwlFun_sub_le_of_segment {m : ℕ} {s : Fin (m + 1) → unitInterval} (hs : StrictMono s)
    {val : Fin (m + 1) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ j k : Fin (m + 1), |val j - val k| ≤ C * |(s j : ℝ) - (s k : ℝ)| ^ (1 / 8 : ℝ))
    (i : Fin m) {a b : unitInterval} (ha₁ : s i.castSucc ≤ a) (ha₂ : a ≤ s i.succ)
    (hb₁ : s i.castSucc ≤ b) (hb₂ : b ≤ s i.succ) :
    |pwlFun s val b - pwlFun s val a| ≤ C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by
  rw [pwlFun_eq_on_segment hs val i hb₁ hb₂, pwlFun_eq_on_segment hs val i ha₁ ha₂]
  have hlen : 0 < (s i.succ : ℝ) - (s i.castSucc : ℝ) :=
    sub_pos.mpr (Subtype.coe_lt_coe.mpr (hs i.castSucc_lt_succ))
  have hslope : |val i.succ - val i.castSucc| ≤
      C * ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (1 / 8 : ℝ) := by
    simpa [abs_of_pos hlen] using hval i.succ i.castSucc
  have hdiff_eq :
      ((val i.castSucc - val 0) +
        ((val i.succ - val i.castSucc) / ((s i.succ : ℝ) - (s i.castSucc : ℝ))) *
          ((b : ℝ) - (s i.castSucc : ℝ))) -
      ((val i.castSucc - val 0) +
        ((val i.succ - val i.castSucc) / ((s i.succ : ℝ) - (s i.castSucc : ℝ))) *
          ((a : ℝ) - (s i.castSucc : ℝ))) =
      ((val i.succ - val i.castSucc) / ((s i.succ : ℝ) - (s i.castSucc : ℝ))) *
        ((b : ℝ) - (a : ℝ)) := by
    ring
  rw [hdiff_eq, abs_mul, abs_div, abs_of_pos hlen]
  have hba_le : |(b : ℝ) - (a : ℝ)| ≤ (s i.succ : ℝ) - (s i.castSucc : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Subtype.coe_le_coe.mpr ha₁, Subtype.coe_le_coe.mpr ha₂,
      Subtype.coe_le_coe.mpr hb₁, Subtype.coe_le_coe.mpr hb₂]
  by_cases hba0 : |(b : ℝ) - (a : ℝ)| = 0
  · rw [hba0, mul_zero]
    positivity
  have hba_pos : 0 < |(b : ℝ) - (a : ℝ)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hba0)
  have hratio_le : |(b : ℝ) - (a : ℝ)| / ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ≤ 1 :=
    (div_le_one hlen).mpr hba_le
  have hratio_pow :
      (|(b : ℝ) - (a : ℝ)| / ((s i.succ : ℝ) - (s i.castSucc : ℝ))) ^ (7 / 8 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hba_pos.le hlen.le) hratio_le (by positivity)
  have hrpow_id :
      ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (1 / 8 : ℝ) /
          ((s i.succ : ℝ) - (s i.castSucc : ℝ)) * |(b : ℝ) - (a : ℝ)| =
        (|(b : ℝ) - (a : ℝ)| / ((s i.succ : ℝ) - (s i.castSucc : ℝ))) ^ (7 / 8 : ℝ) *
          |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by
    rw [Real.div_rpow hba_pos.le hlen.le]
    have h1 : |(b : ℝ) - (a : ℝ)| ^ (7 / 8 : ℝ) * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) =
        |(b : ℝ) - (a : ℝ)| := by
      rw [← Real.rpow_add hba_pos]
      norm_num
    have h2 : ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (7 / 8 : ℝ) *
        ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (1 / 8 : ℝ) =
        (s i.succ : ℝ) - (s i.castSucc : ℝ) := by
      rw [← Real.rpow_add hlen]
      norm_num
    calc
      ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (1 / 8 : ℝ) /
          ((s i.succ : ℝ) - (s i.castSucc : ℝ)) * |(b : ℝ) - (a : ℝ)|
          = ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (1 / 8 : ℝ) /
              (((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (7 / 8 : ℝ) *
                ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (1 / 8 : ℝ)) *
              (|(b : ℝ) - (a : ℝ)| ^ (7 / 8 : ℝ) * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ)) := by
            rw [h1, h2]
      _ = |(b : ℝ) - (a : ℝ)| ^ (7 / 8 : ℝ) /
            ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (7 / 8 : ℝ) *
            |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by
            have hne : ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (1 / 8 : ℝ) ≠ 0 :=
              (Real.rpow_pos_of_pos hlen _).ne'
            field_simp
  calc
    |val i.succ - val i.castSucc| / ((s i.succ : ℝ) - (s i.castSucc : ℝ)) * |(b : ℝ) - (a : ℝ)|
        ≤ C * ((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (1 / 8 : ℝ) /
            ((s i.succ : ℝ) - (s i.castSucc : ℝ)) * |(b : ℝ) - (a : ℝ)| := by
          gcongr
    _ = C * (((s i.succ : ℝ) - (s i.castSucc : ℝ)) ^ (1 / 8 : ℝ) /
          ((s i.succ : ℝ) - (s i.castSucc : ℝ)) * |(b : ℝ) - (a : ℝ)|) := by
          ring
    _ = C * ((|(b : ℝ) - (a : ℝ)| / ((s i.succ : ℝ) - (s i.castSucc : ℝ))) ^ (7 / 8 : ℝ) *
          |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ)) := by
          rw [hrpow_id]
    _ ≤ C * (1 * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ)) := by
          gcongr
    _ = C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by rw [one_mul]

private lemma pwlPath_mem_holderCompactSet {m : ℕ} {s : Fin (m + 1) → unitInterval}
    (hs0 : s 0 = 0) (hs : StrictMono s) {val : Fin (m + 1) → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ j k : Fin (m + 1), |val j - val k| ≤ C * |(s j : ℝ) - (s k : ℝ)| ^ (1 / 8 : ℝ)) :
    pwlPath hs0 hs val ∈ holderCompactSet (3 * C) := by
  have hsymm : ∀ a b : unitInterval, a ≤ b →
      |pwlFun s val b - pwlFun s val a| ≤ 3 * C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by
    intro a b hab
    by_cases hab_eq : a = b
    · subst hab_eq
      simp only [sub_self, abs_zero]
      positivity
    have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    by_cases hm0 : m = 0
    · subst hm0
      have h0a : s (Fin.last 0) ≤ a := by
        change s 0 ≤ a
        rw [hs0]
        exact a.2.1
      have h0b : s (Fin.last 0) ≤ b := h0a.trans hab
      rw [pwlFun_eq_of_ge_last hs val h0b, pwlFun_eq_of_ge_last hs val h0a, sub_self, abs_zero]
      exact mul_nonneg (by positivity)
        (Real.rpow_nonneg (abs_nonneg ((b : ℝ) - (a : ℝ))) (1 / 8 : ℝ))
    have hm : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hlast_a : s (Fin.last m) ≤ a
    · have hlast_b : s (Fin.last m) ≤ b := hlast_a.trans hab
      rw [pwlFun_eq_of_ge_last hs val hlast_b, pwlFun_eq_of_ge_last hs val hlast_a, sub_self,
        abs_zero]
      exact mul_nonneg (by positivity)
        (Real.rpow_nonneg (abs_nonneg ((b : ℝ) - (a : ℝ))) (1 / 8 : ℝ))
    have ha_le_last : a ≤ s (Fin.last m) := (not_le.mp hlast_a).le
    obtain ⟨i, hai₁, hai₂⟩ := exists_segment_of_le_last hs0 hs ha_le_last hm
    by_cases hlast_b : s (Fin.last m) ≤ b
    · have hb_val : pwlFun s val b = pwlFun s val (s (Fin.last m)) := by
        rw [pwlFun_eq_of_ge_last hs val hlast_b, pwlFun_apply_node hs val (Fin.last m)]
      have htri : |pwlFun s val b - pwlFun s val a| ≤
          |pwlFun s val (s (Fin.last m)) - pwlFun s val (s i.succ)| +
            |pwlFun s val (s i.succ) - pwlFun s val a| := by
        rw [hb_val]
        exact abs_sub_le _ _ _
      have h1 : |pwlFun s val (s (Fin.last m)) - pwlFun s val (s i.succ)| ≤
          C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by
        rw [pwlFun_apply_node hs val (Fin.last m), pwlFun_apply_node hs val i.succ]
        have heq : (val (Fin.last m) - val 0) - (val i.succ - val 0) =
            val (Fin.last m) - val i.succ := by ring
        rw [heq]
        refine (hval (Fin.last m) i.succ).trans (mul_le_mul_of_nonneg_left ?_ hC)
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
        have h1 : (s i.succ : ℝ) ≤ (s (Fin.last m) : ℝ) :=
          Subtype.coe_le_coe.mpr (hs.monotone (Fin.le_last _))
        rw [abs_of_nonneg (sub_nonneg.mpr h1),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))]
        linarith [Subtype.coe_le_coe.mpr hai₂, Subtype.coe_le_coe.mpr hlast_b]
      have h2 : |pwlFun s val (s i.succ) - pwlFun s val a| ≤
          C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by
        refine (pwlFun_sub_le_of_segment hs hC hval i hai₁ hai₂
          (hs.monotone (Fin.castSucc_le_succ i)) le_rfl).trans
          (mul_le_mul_of_nonneg_left ?_ hC)
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
        rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hai₂)),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))]
        have hsi_last : (s i.succ : ℝ) ≤ (s (Fin.last m) : ℝ) :=
          Subtype.coe_le_coe.mpr (hs.monotone (Fin.le_last _))
        linarith [Subtype.coe_le_coe.mpr hlast_b]
      have hnonneg : 0 ≤ C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) :=
        mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
      linarith
    have hb_le_last : b ≤ s (Fin.last m) := (not_le.mp hlast_b).le
    obtain ⟨j, hbj₁, hbj₂⟩ := exists_segment_of_le_last hs0 hs hb_le_last hm
    have hij_le : i ≤ j := by
      by_contra hlt_not
      have hji : j < i := lt_of_not_ge hlt_not
      have h_le : b ≤ a := hbj₂.trans ((hs.monotone hji).trans hai₁)
      exact hab_lt.not_ge h_le
    by_cases hij_eq : i = j
    · subst hij_eq
      have h1 := pwlFun_sub_le_of_segment hs hC hval i hai₁ hai₂ hbj₁ hbj₂
      have hnonneg : 0 ≤ C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) :=
        mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
      linarith
    have hij_lt : i < j := lt_of_le_of_ne hij_le hij_eq
    have hsi_sj : s i.succ ≤ s j.castSucc := hs.monotone hij_lt
    have htri1 : |pwlFun s val b - pwlFun s val a| ≤
        |pwlFun s val b - pwlFun s val (s j.castSucc)| +
          |pwlFun s val (s j.castSucc) - pwlFun s val a| :=
      abs_sub_le _ _ _
    have htri2 : |pwlFun s val (s j.castSucc) - pwlFun s val a| ≤
        |pwlFun s val (s j.castSucc) - pwlFun s val (s i.succ)| +
          |pwlFun s val (s i.succ) - pwlFun s val a| :=
      abs_sub_le _ _ _
    have hpart1 : |pwlFun s val b - pwlFun s val (s j.castSucc)| ≤
        C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by
      refine (pwlFun_sub_le_of_segment hs hC hval j le_rfl (hs.monotone (Fin.castSucc_le_succ j))
        hbj₁ hbj₂).trans (mul_le_mul_of_nonneg_left ?_ hC)
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hbj₁)),
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))]
      linarith [Subtype.coe_le_coe.mpr hai₂, Subtype.coe_le_coe.mpr hsi_sj]
    have hpart2 : |pwlFun s val (s j.castSucc) - pwlFun s val (s i.succ)| ≤
        C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by
      rw [pwlFun_apply_node hs val j.castSucc, pwlFun_apply_node hs val i.succ]
      have heq : (val j.castSucc - val 0) - (val i.succ - val 0) =
          val j.castSucc - val i.succ := by ring
      rw [heq]
      refine (hval j.castSucc i.succ).trans (mul_le_mul_of_nonneg_left ?_ hC)
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hsi_sj)),
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))]
      linarith [Subtype.coe_le_coe.mpr hai₂, Subtype.coe_le_coe.mpr hbj₁]
    have hpart3 : |pwlFun s val (s i.succ) - pwlFun s val a| ≤
        C * |(b : ℝ) - (a : ℝ)| ^ (1 / 8 : ℝ) := by
      refine (pwlFun_sub_le_of_segment hs hC hval i hai₁ hai₂
        (hs.monotone (Fin.castSucc_le_succ i)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ?_ hC)
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hai₂)),
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))]
      linarith [Subtype.coe_le_coe.mpr hsi_sj, Subtype.coe_le_coe.mpr hbj₁]
    linarith
  intro s_pt t_pt
  change |pwlFun s val t_pt - pwlFun s val s_pt| ≤ 3 * C * |(t_pt : ℝ) - (s_pt : ℝ)| ^ (1 / 8 : ℝ)
  rcases le_total s_pt t_pt with hst | hts
  · exact hsymm s_pt t_pt hst
  · rw [abs_sub_comm (pwlFun s val t_pt), abs_sub_comm (t_pt : ℝ)]
    exact hsymm t_pt s_pt hts

/-! ### 3. Gaussian increment 4th-moment bounds and finite-set dyadic chaining -/

private lemma map_linear_fddGaussian_eq_gaussianReal {k : ℕ} (u : Fin k → unitInterval)
    (w : EuclideanSpace ℝ (Fin k)) (v : ℝ≥0)
    (hquad : w.ofLp ⬝ᵥ (bmCovMatrix u).mulVec w.ofLp = (v : ℝ)) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ inner ℝ w x) (gaussianReal 0 v) (fddGaussian u) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ inner ℝ w x) := by fun_prop
  refine ⟨hmeas.aemeasurable, ?_⟩
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_apply_real, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub]
  have hmap_int :
      ∫ y : ℝ, Complex.exp (↑ξ * ↑y * Complex.I)
          ∂((fddGaussian u).map fun x ↦ inner ℝ w x) =
        ∫ x : EuclideanSpace ℝ (Fin k),
          Complex.exp (↑(inner ℝ (ξ • w) x) * Complex.I) ∂(fddGaussian u) := by
    rw [integral_map hmeas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [real_inner_smul_left]
  rw [hmap_int]
  have hcf := charFun_fddGaussian u (ξ • w)
  rw [charFun_apply] at hcf
  have heq_in :
      (fun x : EuclideanSpace ℝ (Fin k) ↦ Complex.exp (↑(inner ℝ (ξ • w) x) * Complex.I)) =
        (fun x : EuclideanSpace ℝ (Fin k) ↦ Complex.exp (↑(inner ℝ x (ξ • w)) * Complex.I)) := by
    ext x
    rw [real_inner_comm]
  rw [heq_in, hcf]
  congr 1
  have hq : ((ξ • w).ofLp ⬝ᵥ (bmCovMatrix u).mulVec (ξ • w).ofLp : ℝ) = (v : ℝ) * ξ ^ 2 := by
    have hsmul : (ξ • w).ofLp = ξ • w.ofLp := rfl
    rw [hsmul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hquad]
    ring
  rw [hq]
  push_cast
  ring

private lemma hasLaw_eval_sub_eval_fddGaussian {k : ℕ} (u : Fin k → unitInterval) (j r : Fin k) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ x j - x r)
      (gaussianReal 0 (nndist (u j) (u r))) (fddGaussian u) := by
  let w : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j 1 - EuclideanSpace.single r 1
  have hfn : (fun x : EuclideanSpace ℝ (Fin k) ↦ x j - x r) = (fun x ↦ inner ℝ w x) := by
    ext x
    simp [w, inner_sub_left, EuclideanSpace.inner_single_left]
  rw [hfn]
  refine map_linear_fddGaussian_eq_gaussianReal u w (nndist (u j) (u r)) ?_
  have hquad : w.ofLp ⬝ᵥ (bmCovMatrix u).mulVec w.ofLp =
      (u j : ℝ) + (u r : ℝ) - 2 * min (u j : ℝ) (u r : ℝ) := by
    have hev (i : Fin k) : ((bmCovMatrix u).mulVec w.ofLp) i =
        min (u i : ℝ) (u j : ℝ) - min (u i : ℝ) (u r : ℝ) := by
      rw [Matrix.mulVec, dotProduct]
      have hw : ∀ m : Fin k, w.ofLp m = (if m = j then (1 : ℝ) else 0) -
          (if m = r then (1 : ℝ) else 0) := by
        intro m
        simp [w, PiLp.single_apply]
      simp_rw [hw, mul_sub, Finset.sum_sub_distrib]
      have hj : ∑ m : Fin k, (bmCovMatrix u i m) * (if m = j then (1 : ℝ) else 0) =
          min (u i : ℝ) (u j : ℝ) := by
        simp [bmCovMatrix_apply]
      have hr : ∑ m : Fin k, (bmCovMatrix u i m) * (if m = r then (1 : ℝ) else 0) =
          min (u i : ℝ) (u r : ℝ) := by
        simp [bmCovMatrix_apply]
      rw [hj, hr]
    rw [dotProduct]
    have hw : ∀ m : Fin k, w.ofLp m = (if m = j then (1 : ℝ) else 0) -
        (if m = r then (1 : ℝ) else 0) := by
      intro m
      simp [w, PiLp.single_apply]
    simp_rw [hev, hw, sub_mul, Finset.sum_sub_distrib]
    have hj : ∑ m : Fin k, (if m = j then (1 : ℝ) else 0) *
        (min (u m : ℝ) (u j : ℝ) - min (u m : ℝ) (u r : ℝ)) =
        min (u j : ℝ) (u j : ℝ) - min (u j : ℝ) (u r : ℝ) := by simp
    have hr : ∑ m : Fin k, (if m = r then (1 : ℝ) else 0) *
        (min (u m : ℝ) (u j : ℝ) - min (u m : ℝ) (u r : ℝ)) =
        min (u r : ℝ) (u j : ℝ) - min (u r : ℝ) (u r : ℝ) := by simp
    rw [hj, hr, min_self, min_self, min_comm (u r : ℝ) (u j : ℝ)]
    ring
  rw [hquad]
  simp only [coe_nndist, Subtype.dist_eq, Real.dist_eq]
  rcases le_total (u j : ℝ) (u r : ℝ) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private lemma hasLaw_eval_fddGaussian {k : ℕ} (u : Fin k → unitInterval) (j : Fin k) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ x j)
      (gaussianReal 0 (nndist (u j) 0)) (fddGaussian u) := by
  let w : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j 1
  have hfn : (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) = (fun x ↦ inner ℝ w x) := by
    ext x
    simp [w, EuclideanSpace.inner_single_left]
  rw [hfn]
  refine map_linear_fddGaussian_eq_gaussianReal u w (nndist (u j) 0) ?_
  have hev (i : Fin k) : ((bmCovMatrix u).mulVec w.ofLp) i = min (u i : ℝ) (u j : ℝ) := by
    rw [Matrix.mulVec, dotProduct]
    have hw : ∀ m : Fin k, w.ofLp m = if m = j then (1 : ℝ) else 0 := by
      intro m
      simp [w, PiLp.single_apply]
    simp [hw, bmCovMatrix_apply]
  rw [dotProduct]
  have hw : ∀ m : Fin k, w.ofLp m = if m = j then (1 : ℝ) else 0 := by
    intro m
    simp [w, PiLp.single_apply]
  simp_rw [hev, hw]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    min_self, coe_nndist, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
    abs_of_nonneg (u j).2.1]

private noncomputable def augTime {k : ℕ} (u : Fin k → unitInterval) : Fin (k + 1) → unitInterval :=
  Fin.cons 0 u

private def augCoord {k : ℕ} (a : Fin (k + 1)) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Fin.cases 0 (fun j ↦ x j) a

private lemma measurable_augCoord {k : ℕ} (a : Fin (k + 1)) :
    Measurable (augCoord (k := k) a) := by
  cases a using Fin.cases with
  | zero => exact measurable_const
  | succ j => exact (EuclideanSpace.proj j).continuous.measurable

private lemma hasLaw_augCoord_sub_fddGaussian {k : ℕ} (u : Fin k → unitInterval)
    (a b : Fin (k + 1)) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ augCoord a x - augCoord b x)
      (gaussianReal 0 (nndist (augTime u a) (augTime u b))) (fddGaussian u) := by
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero =>
      simp only [augCoord, Fin.cases_zero, sub_self, augTime, Fin.cons_zero, nndist_self]
      refine ⟨measurable_const.aemeasurable, ?_⟩
      rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
    | succ j =>
      simp only [augCoord, Fin.cases_zero, Fin.cases_succ, zero_sub, augTime, Fin.cons_zero,
        Fin.cons_succ]
      have hneg : (fun x : EuclideanSpace ℝ (Fin k) ↦ -x j) =
          (fun y : ℝ ↦ -y) ∘ (fun x ↦ x j) := rfl
      rw [hneg, nndist_comm]
      have hmap : Measure.map (fun y : ℝ ↦ -y) (gaussianReal 0 (nndist (u j) 0)) =
          gaussianReal 0 (nndist (u j) 0) := by
        simpa using (gaussianReal_map_neg (μ := 0) (v := nndist (u j) 0))
      rw [← hmap]
      exact HasLaw.comp ⟨measurable_neg.aemeasurable, rfl⟩ (hasLaw_eval_fddGaussian u j)
  | succ i =>
    cases b using Fin.cases with
    | zero =>
      simp only [augCoord, Fin.cases_succ, Fin.cases_zero, sub_zero, augTime, Fin.cons_succ,
        Fin.cons_zero]
      exact hasLaw_eval_fddGaussian u i
    | succ j =>
      simp only [augCoord, Fin.cases_succ, augTime, Fin.cons_succ]
      exact hasLaw_eval_sub_eval_fddGaussian u i j

private lemma fddGaussian_augCoord_sub_gt_le {k : ℕ} (u : Fin k → unitInterval)
    (a b : Fin (k + 1)) {c : ℝ} (hc : 0 < c) :
    fddGaussian u {x | c < |augCoord a x - augCoord b x|} ≤
      ENNReal.ofReal (3 * ((augTime u a : ℝ) - (augTime u b : ℝ)) ^ 2 / c ^ 4) := by
  have hlaw := hasLaw_augCoord_sub_fddGaussian u a b
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal ((augCoord a x - augCoord b x) ^ 4)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((measurable_augCoord a).sub (measurable_augCoord b)).pow_const 4
  have hint_eq :
      ∫⁻ x, ENNReal.ofReal ((augCoord a x - augCoord b x) ^ 4) ∂fddGaussian u =
        ENNReal.ofReal (3 * ((augTime u a : ℝ) - (augTime u b : ℝ)) ^ 2) := by
    have hcomp :
        ∫⁻ x, ENNReal.ofReal ((augCoord a x - augCoord b x) ^ 4) ∂fddGaussian u =
          ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 4)
            ∂gaussianReal 0 (nndist (augTime u a) (augTime u b)) := by
      simpa using hlaw.lintegral_comp (f := fun y : ℝ ↦ ENNReal.ofReal (y ^ 4)) (by fun_prop)
    rw [hcomp]
    have hmom : ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 (nndist (augTime u a) (augTime u b)) =
        3 * ((augTime u a : ℝ) - (augTime u b : ℝ)) ^ 2 := by
      have hm := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
        0 (nndist (augTime u a) (augTime u b)) 2
      simp only [sub_zero, Nat.reduceMul, Nat.reduceSub] at hm
      have hdouble : (Nat.doubleFactorial 3 : ℝ) = 3 := by norm_num
      have hdist : (nndist (augTime u a) (augTime u b) : ℝ) ^ 2 =
          ((augTime u a : ℝ) - (augTime u b : ℝ)) ^ 2 := by
        simp [Subtype.dist_eq, Real.dist_eq]
      rw [hm, hdouble, hdist, mul_comm]
    have hl := ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrable_pow_gaussianReal 0 (nndist (augTime u a) (augTime u b)) 4)
      (Filter.Eventually.of_forall fun y ↦ by positivity)
    rw [← hl, hmom]
  have hsub : {x : EuclideanSpace ℝ (Fin k) | c < |augCoord a x - augCoord b x|} ⊆
      {x | ENNReal.ofReal (c ^ 4) ≤ ENNReal.ofReal ((augCoord a x - augCoord b x) ^ 4)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have habs : c ^ 4 ≤ |augCoord a x - augCoord b x| ^ 4 :=
      pow_le_pow_left₀ hc.le hx.le 4
    have heven : |augCoord a x - augCoord b x| ^ 4 = (augCoord a x - augCoord b x) ^ 4 :=
      (by decide : Even 4).pow_abs _
    exact habs.trans_eq heven
  have hmarkov :=
    mul_meas_ge_le_lintegral₀ (μ := fddGaussian u) hmeas.aemeasurable (ENNReal.ofReal (c ^ 4))
  have hc4_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c ^ 4) := ENNReal.ofReal_pos.mpr (by positivity)
  have hle1 : fddGaussian u {x | c < |augCoord a x - augCoord b x|} ≤
      ENNReal.ofReal (3 * ((augTime u a : ℝ) - (augTime u b : ℝ)) ^ 2) /
        ENNReal.ofReal (c ^ 4) := by
    refine (measure_mono hsub).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc4_pos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmarkov.trans_eq hint_eq
  refine hle1.trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]

private lemma fddGaussian_augCoord_eq_zero_measure {k : ℕ} (u : Fin k → unitInterval)
    {a b : Fin (k + 1)} (hab : augTime u a = augTime u b) :
    fddGaussian u {x | augCoord a x ≠ augCoord b x} = 0 := by
  have hlaw := hasLaw_augCoord_sub_fddGaussian u a b
  rw [hab, nndist_self, gaussianReal_zero_var] at hlaw
  have hmeas : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  have hpre : {x : EuclideanSpace ℝ (Fin k) | augCoord a x ≠ augCoord b x} =
      (fun x ↦ augCoord a x - augCoord b x) ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext x
    simp [sub_ne_zero]
  have hmeas_diff : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ augCoord a x - augCoord b x) :=
    (measurable_augCoord a).sub (measurable_augCoord b)
  rw [hpre, ← Measure.map_apply hmeas_diff hmeas, hlaw.map_eq, Measure.dirac_apply' _ hmeas]
  simp

private noncomputable def dyadBucket {k : ℕ} (u₀ : Fin (k + 1) → unitInterval) (m b : ℕ) :
    Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i ↦ Nat.floor ((u₀ i : ℝ) * (2 : ℝ) ^ m) = b

private lemma mem_dyadBucket_self {k : ℕ} (u₀ : Fin (k + 1) → unitInterval) (m : ℕ)
    (i : Fin (k + 1)) :
    i ∈ dyadBucket u₀ m (Nat.floor ((u₀ i : ℝ) * (2 : ℝ) ^ m)) := by
  simp [dyadBucket]

private lemma floor_mul_two_pow_le {k : ℕ} (u₀ : Fin (k + 1) → unitInterval) (m : ℕ)
    (i : Fin (k + 1)) :
    Nat.floor ((u₀ i : ℝ) * (2 : ℝ) ^ m) ≤ 2 ^ m := by
  refine Nat.floor_le_of_le ?_
  calc
    (u₀ i : ℝ) * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m := by gcongr; exact (u₀ i).2.2
    _ = ((2 ^ m : ℕ) : ℝ) := by push_cast; ring

private lemma floor_mul_two_pow_succ_div_two (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    Nat.floor (x * (2 : ℝ) ^ (m + 1)) / 2 = Nat.floor (x * (2 : ℝ) ^ m) := by
  let j := Nat.floor (x * (2 : ℝ) ^ m)
  have hj1 : (j : ℝ) ≤ x * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
  have hj2 : x * (2 : ℝ) ^ m < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : (2 * j : ℕ) ≤ Nat.floor (x * (2 : ℝ) ^ (m + 1)) := by
    refine Nat.le_floor ?_
    calc
      ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) := by push_cast; rfl
      _ ≤ 2 * (x * (2 : ℝ) ^ m) := by gcongr
      _ = x * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hlt : Nat.floor (x * (2 : ℝ) ^ (m + 1)) < 2 * j + 2 := by
    refine Nat.floor_lt (by positivity) |>.mpr ?_
    calc
      x * (2 : ℝ) ^ (m + 1) = 2 * (x * (2 : ℝ) ^ m) := by rw [pow_succ]; ring
      _ < 2 * ((j : ℝ) + 1) := by gcongr
      _ = ((2 * j + 2 : ℕ) : ℝ) := by push_cast; ring
  omega

private lemma dyadBucket_abs_sub_lt {k : ℕ} {u₀ : Fin (k + 1) → unitInterval} {m b₁ b₂ : ℕ}
    {i₁ i₂ : Fin (k + 1)} (hi₁ : i₁ ∈ dyadBucket u₀ m b₁) (hi₂ : i₂ ∈ dyadBucket u₀ m b₂)
    (hb : b₂ ≤ b₁ + 1) (hb' : b₁ ≤ b₂ + 1) :
    |(u₀ i₁ : ℝ) - (u₀ i₂ : ℝ)| < 2 * (2 : ℝ) ^ (-(m : ℝ)) := by
  simp only [dyadBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  have h1_lo : (b₁ : ℝ) ≤ (u₀ i₁ : ℝ) * (2 : ℝ) ^ m :=
    hi₁ ▸ Nat.floor_le (mul_nonneg (u₀ i₁).2.1 (by positivity))
  have h1_hi : (u₀ i₁ : ℝ) * (2 : ℝ) ^ m < (b₁ : ℝ) + 1 := hi₁ ▸ Nat.lt_floor_add_one _
  have h2_lo : (b₂ : ℝ) ≤ (u₀ i₂ : ℝ) * (2 : ℝ) ^ m :=
    hi₂ ▸ Nat.floor_le (mul_nonneg (u₀ i₂).2.1 (by positivity))
  have h2_hi : (u₀ i₂ : ℝ) * (2 : ℝ) ^ m < (b₂ : ℝ) + 1 := hi₂ ▸ Nat.lt_floor_add_one _
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiff_pow : |(u₀ i₁ : ℝ) * (2 : ℝ) ^ m - (u₀ i₂ : ℝ) * (2 : ℝ) ^ m| < 2 := by
    rw [abs_lt]
    have hb1 : (b₁ : ℝ) ≤ (b₂ : ℝ) + 1 := by exact_mod_cast hb'
    have hb2 : (b₂ : ℝ) ≤ (b₁ : ℝ) + 1 := by exact_mod_cast hb
    constructor <;> linarith
  have hpow_eq : ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  calc
    |(u₀ i₁ : ℝ) - (u₀ i₂ : ℝ)| =
        |(u₀ i₁ : ℝ) * (2 : ℝ) ^ m - (u₀ i₂ : ℝ) * (2 : ℝ) ^ m| * ((2 : ℝ) ^ m)⁻¹ := by
      rw [← sub_mul, abs_mul, abs_of_pos hpow, mul_inv_cancel_right₀ hpow.ne']
    _ < 2 * ((2 : ℝ) ^ m)⁻¹ := by gcongr
    _ = 2 * (2 : ℝ) ^ (-(m : ℝ)) := by rw [hpow_eq]

private lemma dyadBucket_parent_abs_sub_lt {k : ℕ} {u₀ : Fin (k + 1) → unitInterval} {m b : ℕ}
    {i₁ i₂ : Fin (k + 1)} (hi₁ : i₁ ∈ dyadBucket u₀ (m + 1) b)
    (hi₂ : i₂ ∈ dyadBucket u₀ m (b / 2)) :
    |(u₀ i₁ : ℝ) - (u₀ i₂ : ℝ)| < (2 : ℝ) ^ (-(m : ℝ)) := by
  simp only [dyadBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  have hfl : Nat.floor ((u₀ i₁ : ℝ) * (2 : ℝ) ^ m) = b / 2 := by
    rw [← floor_mul_two_pow_succ_div_two (u₀ i₁ : ℝ) (u₀ i₁).2.1 m, hi₁]
  have h1_lo : ((b / 2 : ℕ) : ℝ) ≤ (u₀ i₁ : ℝ) * (2 : ℝ) ^ m :=
    hfl ▸ Nat.floor_le (mul_nonneg (u₀ i₁).2.1 (by positivity))
  have h1_hi : (u₀ i₁ : ℝ) * (2 : ℝ) ^ m < ((b / 2 : ℕ) : ℝ) + 1 :=
    hfl ▸ Nat.lt_floor_add_one _
  have h2_lo : ((b / 2 : ℕ) : ℝ) ≤ (u₀ i₂ : ℝ) * (2 : ℝ) ^ m :=
    hi₂ ▸ Nat.floor_le (mul_nonneg (u₀ i₂).2.1 (by positivity))
  have h2_hi : (u₀ i₂ : ℝ) * (2 : ℝ) ^ m < ((b / 2 : ℕ) : ℝ) + 1 :=
    hi₂ ▸ Nat.lt_floor_add_one _
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiff_pow : |(u₀ i₁ : ℝ) * (2 : ℝ) ^ m - (u₀ i₂ : ℝ) * (2 : ℝ) ^ m| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hpow_eq : ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  calc
    |(u₀ i₁ : ℝ) - (u₀ i₂ : ℝ)| =
        |(u₀ i₁ : ℝ) * (2 : ℝ) ^ m - (u₀ i₂ : ℝ) * (2 : ℝ) ^ m| * ((2 : ℝ) ^ m)⁻¹ := by
      rw [← sub_mul, abs_mul, abs_of_pos hpow, mul_inv_cancel_right₀ hpow.ne']
    _ < 1 * ((2 : ℝ) ^ m)⁻¹ := by gcongr
    _ = (2 : ℝ) ^ (-(m : ℝ)) := by rw [one_mul, hpow_eq]

private lemma exists_dyadic_bracket_unit {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    ∃ m₀ : ℕ, (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ)) < d ∧ d ≤ (2 : ℝ) ^ (-(m₀ : ℝ)) := by
  have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ))) atTop (𝓝 0) := by
    have h2 : (2 : ℝ)⁻¹ < 1 := by norm_num
    simpa [Real.rpow_neg (zero_le_two), Real.rpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hd0)).exists
  have hdec : ∀ m : ℕ, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < (2 : ℝ) ^ (-(m : ℝ)) := by
    intro m
    refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
    push_cast
    linarith
  have hex : ∃ m : ℕ, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < d := ⟨N, (hdec N).trans hN⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  match hfind : Nat.find hex with
  | 0 => simpa using hd1
  | m + 1 =>
    have hnot := Nat.find_min hex (hfind ▸ Nat.lt_succ_self m)
    exact not_lt.mp hnot

/-- Universal probability constant in the finite-set Gaussian dyadic chaining bound. -/
noncomputable def dyadChainingProbConst : ℝ :=
  84 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))

/-- Unfolding identity for `dyadChainingProbConst`. -/
theorem dyadChainingProbConst_def :
    dyadChainingProbConst = 84 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
  (rfl)

/-- Universal Hölder-radius multiplier in the finite-set Gaussian dyadic chaining bound. -/
noncomputable def dyadChainingHoldConst : ℝ :=
  3 * ((1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * (2 : ℝ) ^ (1 / 8 : ℝ))

/-- Unfolding identity for `dyadChainingHoldConst`. -/
theorem dyadChainingHoldConst_def :
    dyadChainingHoldConst =
      3 * ((1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * (2 : ℝ) ^ (1 / 8 : ℝ)) :=
  (rfl)

private lemma geom_partial_sum_rpow_le (m₀ M : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (∑ m ∈ Finset.Ico m₀ M, (2 : ℝ) ^ (-γ * (m : ℝ))) ≤
      (2 : ℝ) ^ (-γ * (m₀ : ℝ)) / (1 - (2 : ℝ) ^ (-γ)) := by
  let r : ℝ := (2 : ℝ) ^ (-γ)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hγ)
  have hterm (m : ℕ) : (2 : ℝ) ^ (-γ * (m : ℝ)) = r ^ m := by
    rw [← Real.rpow_natCast r m, ← Real.rpow_mul (zero_le_two)]
  simp_rw [hterm]
  by_cases hm : m₀ ≤ M
  · have hsum : (∑ m ∈ Finset.Ico m₀ M, r ^ m) =
        ∑ j ∈ Finset.range (M - m₀), r ^ (m₀ + j) := by
      rw [Finset.sum_Ico_eq_sum_range]
    rw [hsum]
    simp_rw [pow_add, ← Finset.mul_sum]
    rw [geom_sum_eq hr1.ne]
    have hnum : 1 - r ^ (M - m₀) ≤ 1 := by linarith [pow_nonneg hr0.le (M - m₀)]
    have hden : 0 < 1 - r := sub_pos.mpr hr1
    have hflip : (r ^ (M - m₀) - 1) / (r - 1) = (1 - r ^ (M - m₀)) / (1 - r) := by
      have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      have hne2 : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      field_simp
      ring
    rw [hflip]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hden.le)
      (pow_nonneg hr0.le m₀)).trans_eq ?_
    rw [← hterm, mul_one_div]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (by positivity) (sub_pos.mpr hr1).le

private lemma fddGaussian_coordProj_holderCompactSet_ge {k : ℕ} (u : Fin k → unitInterval)
    {C : ℝ} (hC : 0 < C) :
    1 - ENNReal.ofReal (dyadChainingProbConst / C ^ 4) ≤
      fddGaussian u (coordProj u '' holderCompactSet (dyadChainingHoldConst * C)) := by
  let u₀ : Fin (k + 1) → unitInterval := augTime u
  have hM_exists : ∃ M : ℕ, ∀ a b : Fin (k + 1), u₀ a ≠ u₀ b →
      (2 : ℝ) ^ (-(M : ℝ)) < |(u₀ a : ℝ) - (u₀ b : ℝ)| := by
    have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ))) atTop (𝓝 0) := by
      have h2 : (2 : ℝ)⁻¹ < 1 := by norm_num
      simpa [Real.rpow_neg (zero_le_two), Real.rpow_natCast, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2
    have hev : ∀ p : Fin (k + 1) × Fin (k + 1), ∀ᶠ M : ℕ in atTop,
        u₀ p.1 ≠ u₀ p.2 → (2 : ℝ) ^ (-(M : ℝ)) < |(u₀ p.1 : ℝ) - (u₀ p.2 : ℝ)| := by
      rintro ⟨a, b⟩
      by_cases hab : u₀ a = u₀ b
      · exact Eventually.of_forall fun _ hne ↦ absurd hab hne
      · have hpos : 0 < |(u₀ a : ℝ) - (u₀ b : ℝ)| :=
          abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab))
        filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with M hM _
        exact hM
    obtain ⟨M, hM⟩ := (eventually_all.mpr hev).exists
    exact ⟨M, fun a b hab ↦ hM (a, b) hab⟩
  obtain ⟨M, hM⟩ := hM_exists
  let badEq : Set (EuclideanSpace ℝ (Fin k)) :=
    ⋃ p ∈ (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))),
      if u₀ p.1 = u₀ p.2 then {x | augCoord p.1 x ≠ augCoord p.2 x} else ∅
  let badAdj (m : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
    ⋃ b₁ ∈ (Finset.univ : Finset (Fin (2 ^ m + 1))),
      ⋃ b₂ ∈ ({b₁.1, b₁.1 + 1} : Finset ℕ),
        if h : (dyadBucket u₀ m b₁.1).Nonempty ∧ (dyadBucket u₀ m b₂).Nonempty then
          {x | C * (2 : ℝ) ^ (-(m : ℝ) / 8) <
            |augCoord ((dyadBucket u₀ m b₁.1).min' h.1) x -
              augCoord ((dyadBucket u₀ m b₂).min' h.2) x|}
        else ∅
  let badPar (m : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
    ⋃ b ∈ (Finset.univ : Finset (Fin (2 ^ (m + 1) + 1))),
      if h : (dyadBucket u₀ (m + 1) b.1).Nonempty ∧ (dyadBucket u₀ m (b.1 / 2)).Nonempty then
        {x | C * (2 : ℝ) ^ (-(m : ℝ) / 8) <
          |augCoord ((dyadBucket u₀ (m + 1) b.1).min' h.1) x -
            augCoord ((dyadBucket u₀ m (b.1 / 2)).min' h.2) x|}
      else ∅
  let badSet : Set (EuclideanSpace ℝ (Fin k)) :=
    badEq ∪ (⋃ m ∈ Finset.range M, badAdj m ∪ badPar m)
  have hbadEq_meas : fddGaussian u badEq = 0 := by
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun p _ ↦ ?_
    by_cases hp : u₀ p.1 = u₀ p.2
    · simp only [hp, ↓reduceIte]
      exact fddGaussian_augCoord_eq_zero_measure u hp
    · simp only [hp, ↓reduceIte, measure_empty]
  have hbadAdj_le (m : ℕ) :
      fddGaussian u (badAdj m) ≤
        ENNReal.ofReal ((24 * (2 : ℝ) ^ m + 24) / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) := by
    refine (measure_biUnion_finset_le (μ := fddGaussian u) _ _).trans ?_
    have hterm (b₁ : Fin (2 ^ m + 1)) :
        fddGaussian u (⋃ b₂ ∈ ({b₁.1, b₁.1 + 1} : Finset ℕ),
          if h : (dyadBucket u₀ m b₁.1).Nonempty ∧ (dyadBucket u₀ m b₂).Nonempty then
            {x | C * (2 : ℝ) ^ (-(m : ℝ) / 8) <
              |augCoord ((dyadBucket u₀ m b₁.1).min' h.1) x -
                augCoord ((dyadBucket u₀ m b₂).min' h.2) x|}
          else ∅) ≤
        2 * ENNReal.ofReal (12 / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) := by
      refine (measure_biUnion_finset_le (μ := fddGaussian u) _ _).trans ?_
      have hinner (b₂ : ℕ) (hb₂ : b₂ ∈ ({b₁.1, b₁.1 + 1} : Finset ℕ)) :
          fddGaussian u (if h : (dyadBucket u₀ m b₁.1).Nonempty ∧ (dyadBucket u₀ m b₂).Nonempty then
            {x | C * (2 : ℝ) ^ (-(m : ℝ) / 8) <
              |augCoord ((dyadBucket u₀ m b₁.1).min' h.1) x -
                augCoord ((dyadBucket u₀ m b₂).min' h.2) x|}
          else ∅) ≤ ENNReal.ofReal (12 / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) := by
        split_ifs with h
        · have hc_pos : 0 < C * (2 : ℝ) ^ (-(m : ℝ) / 8) := by positivity
          have hprob := fddGaussian_augCoord_sub_gt_le u
            ((dyadBucket u₀ m b₁.1).min' h.1) ((dyadBucket u₀ m b₂).min' h.2) hc_pos
          refine hprob.trans (ENNReal.ofReal_le_ofReal ?_)
          have hb_adj : b₂ ≤ b₁.1 + 1 ∧ b₁.1 ≤ b₂ + 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb₂
            rcases hb₂ with rfl | rfl <;> omega
          have hdist := dyadBucket_abs_sub_lt (Finset.min'_mem _ h.1) (Finset.min'_mem _ h.2)
            hb_adj.1 hb_adj.2
          have hsq : ((u₀ ((dyadBucket u₀ m b₁.1).min' h.1) : ℝ) -
              (u₀ ((dyadBucket u₀ m b₂).min' h.2) : ℝ)) ^ 2 ≤
              (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ 2 := by
            nlinarith [abs_nonneg ((u₀ ((dyadBucket u₀ m b₁.1).min' h.1) : ℝ) -
              (u₀ ((dyadBucket u₀ m b₂).min' h.2) : ℝ)),
              sq_abs ((u₀ ((dyadBucket u₀ m b₁.1).min' h.1) : ℝ) -
              (u₀ ((dyadBucket u₀ m b₂).min' h.2) : ℝ))]
          have hrpow : ((2 : ℝ) ^ (-(m : ℝ) / 8)) ^ 4 = (2 : ℝ) ^ (-(1 / 2 : ℝ) * m) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (zero_le_two)]
            ring_nf
          have hrpow2 : ((2 : ℝ) ^ (-(m : ℝ))) ^ 2 = (2 : ℝ) ^ (-(2 : ℝ) * m) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (zero_le_two)]
            ring_nf
          have hrpow3 : (2 : ℝ) ^ (-(2 : ℝ) * m) / (2 : ℝ) ^ (-(1 / 2 : ℝ) * m) =
              (2 : ℝ) ^ (-(3 / 2 : ℝ) * m) := by
            rw [← Real.rpow_sub (zero_lt_two)]
            ring_nf
          calc
            3 * ((u₀ ((dyadBucket u₀ m b₁.1).min' h.1) : ℝ) -
                (u₀ ((dyadBucket u₀ m b₂).min' h.2) : ℝ)) ^ 2 /
                  (C * (2 : ℝ) ^ (-(m : ℝ) / 8)) ^ 4
                ≤ 3 * (2 * (2 : ℝ) ^ (-(m : ℝ))) ^ 2 /
                    (C * (2 : ℝ) ^ (-(m : ℝ) / 8)) ^ 4 := by gcongr
            _ = 12 / C ^ 4 * (((2 : ℝ) ^ (-(m : ℝ))) ^ 2 / ((2 : ℝ) ^ (-(m : ℝ) / 8)) ^ 4) := by
                  ring
            _ = 12 / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m) := by
                  rw [hrpow, hrpow2, hrpow3]
        · simp
      refine (Finset.sum_le_sum hinner).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ({b₁.1, b₁.1 + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      have hcard' : (({b₁.1, b₁.1 + 1} : Finset ℕ).card : ℝ≥0∞) ≤ 2 := by exact_mod_cast hcard
      gcongr
    refine (Finset.sum_le_sum fun b₁ _ ↦ hterm b₁).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hcoeff : ((2 ^ m + 1 : ℕ) : ℝ≥0∞) *
        (2 * ENNReal.ofReal (12 / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m))) =
        ENNReal.ofReal ((24 * (2 : ℝ) ^ m + 24) / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) := by
      have h1 : ((2 ^ m + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ m + 1) := by
        rw [← ENNReal.ofReal_natCast]
        congr 1
        push_cast
        ring
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [h1, h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    exact hcoeff.le
  have hbadPar_le (m : ℕ) :
      fddGaussian u (badPar m) ≤
        ENNReal.ofReal ((6 * (2 : ℝ) ^ m + 3) / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) := by
    refine (measure_biUnion_finset_le (μ := fddGaussian u) _ _).trans ?_
    have hterm (b : Fin (2 ^ (m + 1) + 1)) :
        fddGaussian u (if h : (dyadBucket u₀ (m + 1) b.1).Nonempty ∧
            (dyadBucket u₀ m (b.1 / 2)).Nonempty then
          {x | C * (2 : ℝ) ^ (-(m : ℝ) / 8) <
            |augCoord ((dyadBucket u₀ (m + 1) b.1).min' h.1) x -
              augCoord ((dyadBucket u₀ m (b.1 / 2)).min' h.2) x|}
        else ∅) ≤ ENNReal.ofReal (3 / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) := by
      split_ifs with h
      · have hc_pos : 0 < C * (2 : ℝ) ^ (-(m : ℝ) / 8) := by positivity
        have hprob := fddGaussian_augCoord_sub_gt_le u
          ((dyadBucket u₀ (m + 1) b.1).min' h.1) ((dyadBucket u₀ m (b.1 / 2)).min' h.2) hc_pos
        refine hprob.trans (ENNReal.ofReal_le_ofReal ?_)
        have hdist := dyadBucket_parent_abs_sub_lt (Finset.min'_mem _ h.1) (Finset.min'_mem _ h.2)
        have hsq : ((u₀ ((dyadBucket u₀ (m + 1) b.1).min' h.1) : ℝ) -
            (u₀ ((dyadBucket u₀ m (b.1 / 2)).min' h.2) : ℝ)) ^ 2 ≤
            ((2 : ℝ) ^ (-(m : ℝ))) ^ 2 := by
          nlinarith [abs_nonneg ((u₀ ((dyadBucket u₀ (m + 1) b.1).min' h.1) : ℝ) -
            (u₀ ((dyadBucket u₀ m (b.1 / 2)).min' h.2) : ℝ)),
            sq_abs ((u₀ ((dyadBucket u₀ (m + 1) b.1).min' h.1) : ℝ) -
              (u₀ ((dyadBucket u₀ m (b.1 / 2)).min' h.2) : ℝ))]
        have hrpow : ((2 : ℝ) ^ (-(m : ℝ) / 8)) ^ 4 = (2 : ℝ) ^ (-(1 / 2 : ℝ) * m) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (zero_le_two)]
          ring_nf
        have hrpow2 : ((2 : ℝ) ^ (-(m : ℝ))) ^ 2 = (2 : ℝ) ^ (-(2 : ℝ) * m) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (zero_le_two)]
          ring_nf
        have hrpow3 : (2 : ℝ) ^ (-(2 : ℝ) * m) / (2 : ℝ) ^ (-(1 / 2 : ℝ) * m) =
            (2 : ℝ) ^ (-(3 / 2 : ℝ) * m) := by
          rw [← Real.rpow_sub (zero_lt_two)]
          ring_nf
        calc
          3 * ((u₀ ((dyadBucket u₀ (m + 1) b.1).min' h.1) : ℝ) -
              (u₀ ((dyadBucket u₀ m (b.1 / 2)).min' h.2) : ℝ)) ^ 2 /
                (C * (2 : ℝ) ^ (-(m : ℝ) / 8)) ^ 4
              ≤ 3 * ((2 : ℝ) ^ (-(m : ℝ))) ^ 2 / (C * (2 : ℝ) ^ (-(m : ℝ) / 8)) ^ 4 := by gcongr
          _ = 3 / C ^ 4 * (((2 : ℝ) ^ (-(m : ℝ))) ^ 2 / ((2 : ℝ) ^ (-(m : ℝ) / 8)) ^ 4) := by
                ring
          _ = 3 / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m) := by
                rw [hrpow, hrpow2, hrpow3]
      · simp
    refine (Finset.sum_le_sum fun b _ ↦ hterm b).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hcoeff : ((2 ^ (m + 1) + 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (3 / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) =
        ENNReal.ofReal ((6 * (2 : ℝ) ^ m + 3) / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) := by
      have h1 : ((2 ^ (m + 1) + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (2 : ℝ) ^ m + 1) := by
        rw [← ENNReal.ofReal_natCast]
        congr 1
        push_cast
        rw [pow_succ]
        ring
      rw [h1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    exact hcoeff.le
  have hbadLevel_le (m : ℕ) :
      fddGaussian u (badAdj m ∪ badPar m) ≤
        ENNReal.ofReal (84 / C ^ 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * m)) := by
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (hbadAdj_le m) (hbadPar_le m)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hrpow_split : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * m) := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (zero_lt_two)]
      ring_nf
    calc
      (24 * (2 : ℝ) ^ m + 24) / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m) +
          (6 * (2 : ℝ) ^ m + 3) / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)
          = (30 * (2 : ℝ) ^ m + 27) / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m) := by ring
      _ ≤ (30 * (2 : ℝ) ^ m + 54 * (2 : ℝ) ^ m) / C ^ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m) := by
            gcongr; linarith
      _ = 84 / C ^ 4 * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(3 / 2 : ℝ) * m)) := by ring
      _ = 84 / C ^ 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * m) := by rw [hrpow_split]
  have hbad_le : fddGaussian u badSet ≤ ENNReal.ofReal (dyadChainingProbConst / C ^ 4) := by
    calc
      fddGaussian u badSet
          ≤ fddGaussian u badEq + fddGaussian u (⋃ m ∈ Finset.range M, badAdj m ∪ badPar m) :=
            measure_union_le _ _
      _ = fddGaussian u (⋃ m ∈ Finset.range M, badAdj m ∪ badPar m) := by
            rw [hbadEq_meas, zero_add]
      _ ≤ ∑ m ∈ Finset.range M, fddGaussian u (badAdj m ∪ badPar m) :=
            measure_biUnion_finset_le _ _
      _ ≤ ∑ m ∈ Finset.range M, ENNReal.ofReal (84 / C ^ 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * m)) :=
            Finset.sum_le_sum fun m _ ↦ hbadLevel_le m
      _ = ENNReal.ofReal (∑ m ∈ Finset.range M, 84 / C ^ 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * m)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      _ ≤ ENNReal.ofReal (dyadChainingProbConst / C ^ 4) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            have hgeom := geom_partial_sum_rpow_le 0 M (γ := 1 / 2) (by norm_num)
            simp only [Nat.cast_zero, mul_zero, Real.rpow_zero] at hgeom
            have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
            calc
              84 / C ^ 4 * ∑ m ∈ Finset.range M, (2 : ℝ) ^ (-(1 / 2 : ℝ) * (m : ℝ))
                  = 84 / C ^ 4 * ∑ m ∈ Finset.Ico 0 M, (2 : ℝ) ^ (-(1 / 2 : ℝ) * (m : ℝ)) := by
                    rw [Nat.Ico_zero_eq_range]
              _ ≤ 84 / C ^ 4 * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
                    gcongr
              _ = dyadChainingProbConst / C ^ 4 := by
                    rw [dyadChainingProbConst_def]
                    ring
  have hgood_sub : badSetᶜ ⊆ coordProj u '' holderCompactSet (dyadChainingHoldConst * C) := by
    intro x hx_compl
    have hx_not : x ∉ badSet := hx_compl
    have hx_eq : ∀ a b : Fin (k + 1), u₀ a = u₀ b → augCoord a x = augCoord b x := by
      intro a b hab
      by_contra hne
      apply hx_not
      refine Set.mem_union_left _ ?_
      refine Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_univ _, ?_⟩
      simpa [hab] using hne
    have hx_adj : ∀ m < M, ∀ (b₁ b₂ : ℕ), b₁ ≤ 2 ^ m → b₂ ≤ 2 ^ m →
        b₁ ≤ b₂ → b₂ ≤ b₁ + 1 →
        ∀ (h₁ : (dyadBucket u₀ m b₁).Nonempty) (h₂ : (dyadBucket u₀ m b₂).Nonempty),
          |augCoord ((dyadBucket u₀ m b₁).min' h₁) x -
            augCoord ((dyadBucket u₀ m b₂).min' h₂) x| ≤ C * (2 : ℝ) ^ (-(m : ℝ) / 8) := by
      intro m hm b₁ b₂ hb₁ hb₂ h12 h21 h₁ h₂
      by_contra hgt
      rw [not_le] at hgt
      apply hx_not
      refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm,
        Set.mem_union_left _ ?_⟩)
      refine Set.mem_iUnion₂.mpr ⟨⟨b₁, Nat.lt_succ_of_le hb₁⟩, Finset.mem_univ _, ?_⟩
      refine Set.mem_iUnion₂.mpr ⟨b₂, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · simp only [h₁, h₂, and_self, ↓reduceDIte]
        exact hgt
    have hx_par : ∀ m < M, ∀ b : ℕ, b ≤ 2 ^ (m + 1) →
        ∀ (h₁ : (dyadBucket u₀ (m + 1) b).Nonempty)
          (h₂ : (dyadBucket u₀ m (b / 2)).Nonempty),
          |augCoord ((dyadBucket u₀ (m + 1) b).min' h₁) x -
            augCoord ((dyadBucket u₀ m (b / 2)).min' h₂) x| ≤ C * (2 : ℝ) ^ (-(m : ℝ) / 8) := by
      intro m hm b hb h₁ h₂
      by_contra hgt
      rw [not_le] at hgt
      apply hx_not
      refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm,
        Set.mem_union_right _ ?_⟩)
      refine Set.mem_iUnion₂.mpr ⟨⟨b, Nat.lt_succ_of_le hb⟩, Finset.mem_univ _, ?_⟩
      simp only [h₁, h₂, and_self, ↓reduceDIte]
      exact hgt
    have h18_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
    have hx_holder : ∀ a b : Fin (k + 1),
        |augCoord a x - augCoord b x| ≤
          ((1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * (2 : ℝ) ^ (1 / 8 : ℝ) * C) *
            |(u₀ a : ℝ) - (u₀ b : ℝ)| ^ (1 / 8 : ℝ) := by
      intro a b
      by_cases hab : u₀ a = u₀ b
      · rw [hx_eq a b hab, sub_self, abs_zero]
        exact mul_nonneg (by positivity)
          (Real.rpow_nonneg (abs_nonneg ((u₀ a : ℝ) - (u₀ b : ℝ))) (1 / 8 : ℝ))
      have hd_pos : 0 < |(u₀ a : ℝ) - (u₀ b : ℝ)| :=
        abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab))
      have hd_le1 : |(u₀ a : ℝ) - (u₀ b : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(u₀ a).2.1, (u₀ a).2.2, (u₀ b).2.1, (u₀ b).2.2]
      obtain ⟨m₀, hm₀_lt, hm₀_le⟩ := exists_dyadic_bracket_unit hd_pos hd_le1
      have hm₀_lt_M : m₀ < M := by
        by_contra hge
        have hM_le : M ≤ m₀ := not_lt.mp hge
        have hpow_le : (2 : ℝ) ^ (-(m₀ : ℝ)) ≤ (2 : ℝ) ^ (-(M : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          linarith [Nat.cast_le (α := ℝ).mpr hM_le]
        linarith [hM a b hab]
      let rep : ℕ → Fin (k + 1) → Fin (k + 1) := fun m c ↦
        (dyadBucket u₀ m (Nat.floor ((u₀ c : ℝ) * (2 : ℝ) ^ m))).min'
          ⟨c, mem_dyadBucket_self u₀ m c⟩
      have hrep_M : ∀ c : Fin (k + 1), augCoord (rep M c) x = augCoord c x := by
        intro c
        refine hx_eq (rep M c) c ?_
        by_contra hne
        have hmem1 := Finset.min'_mem _ ⟨c, mem_dyadBucket_self u₀ M c⟩
        simp only [dyadBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1
        have hpow : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
        have h1_lo := hmem1 ▸ Nat.floor_le (mul_nonneg (u₀ (rep M c)).2.1 hpow.le)
        have h1_hi := hmem1 ▸ Nat.lt_floor_add_one ((u₀ (rep M c) : ℝ) * (2 : ℝ) ^ M)
        have h2_lo := Nat.floor_le (mul_nonneg (u₀ c).2.1 hpow.le)
        have h2_hi := Nat.lt_floor_add_one ((u₀ c : ℝ) * (2 : ℝ) ^ M)
        have hdiff_pow : |(u₀ (rep M c) : ℝ) * (2 : ℝ) ^ M - (u₀ c : ℝ) * (2 : ℝ) ^ M| < 1 :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        have hpow_eq : ((2 : ℝ) ^ M)⁻¹ = (2 : ℝ) ^ (-(M : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hsame : |(u₀ (rep M c) : ℝ) - (u₀ c : ℝ)| < (2 : ℝ) ^ (-(M : ℝ)) := by
          calc |(u₀ (rep M c) : ℝ) - (u₀ c : ℝ)|
              = |(u₀ (rep M c) : ℝ) * (2 : ℝ) ^ M - (u₀ c : ℝ) * (2 : ℝ) ^ M| *
                  ((2 : ℝ) ^ M)⁻¹ := by
                rw [← sub_mul, abs_mul, abs_of_pos hpow, mul_inv_cancel_right₀ hpow.ne']
            _ < 1 * ((2 : ℝ) ^ M)⁻¹ := by gcongr
            _ = (2 : ℝ) ^ (-(M : ℝ)) := by rw [one_mul, hpow_eq]
        linarith [hM (rep M c) c hne]
      have hchain_tail : ∀ c : Fin (k + 1),
          |augCoord c x - augCoord (rep m₀ c) x| ≤
            C * ((2 : ℝ) ^ (-(m₀ : ℝ) / 8) / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) := by
        intro c
        rw [← hrep_M c]
        have hstep (m : ℕ) (hm : m < M) :
            |augCoord (rep (m + 1) c) x - augCoord (rep m c) x| ≤
              C * (2 : ℝ) ^ (-(m : ℝ) / 8) := by
          have hb_fl : Nat.floor ((u₀ c : ℝ) * (2 : ℝ) ^ (m + 1)) / 2 =
              Nat.floor ((u₀ c : ℝ) * (2 : ℝ) ^ m) :=
            floor_mul_two_pow_succ_div_two (u₀ c : ℝ) (u₀ c).2.1 m
          have hpar := hx_par m hm (Nat.floor ((u₀ c : ℝ) * (2 : ℝ) ^ (m + 1)))
            (floor_mul_two_pow_le u₀ (m + 1) c)
            ⟨c, mem_dyadBucket_self u₀ (m + 1) c⟩
            (by rw [hb_fl]; exact ⟨c, mem_dyadBucket_self u₀ m c⟩)
          simpa only [rep, hb_fl] using hpar
        have htele : ∀ n : ℕ, m₀ ≤ n → n ≤ M →
            |augCoord (rep n c) x - augCoord (rep m₀ c) x| ≤
              ∑ m ∈ Finset.Ico m₀ n, |augCoord (rep (m + 1) c) x - augCoord (rep m c) x| := by
          intro n
          induction n with
          | zero =>
            intro h1 _
            have hm0 : m₀ = 0 := Nat.eq_zero_of_le_zero h1
            subst hm0
            simp
          | succ n ih =>
            intro h1 h2
            rcases Nat.eq_or_lt_of_le h1 with heq | hlt
            · subst heq
              simp
            · have hn_ge : m₀ ≤ n := Nat.le_of_lt_succ hlt
              have hn_le : n ≤ M := Nat.le_of_succ_le h2
              rw [Finset.sum_Ico_succ_top hn_ge]
              have htri := abs_sub_le (augCoord (rep (n + 1) c) x)
                (augCoord (rep n c) x) (augCoord (rep m₀ c) x)
              have ih' := ih hn_ge hn_le
              linarith
        have htelescope := htele M hm₀_lt_M.le le_rfl
        refine htelescope.trans ?_
        have hsum_le :
            ∑ m ∈ Finset.Ico m₀ M, |augCoord (rep (m + 1) c) x - augCoord (rep m c) x| ≤
              ∑ m ∈ Finset.Ico m₀ M, C * (2 : ℝ) ^ (-(m : ℝ) / 8) :=
          Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Ico.mp hm).2
        refine hsum_le.trans ?_
        rw [← Finset.mul_sum]
        have hneg_div (m : ℕ) : -(m : ℝ) / 8 = -(1 / 8 : ℝ) * (m : ℝ) := by ring
        simp_rw [hneg_div]
        gcongr
        simpa [hneg_div] using geom_partial_sum_rpow_le m₀ M (γ := 1 / 8) (by norm_num)
      have hclose_m₀ :
          |augCoord (rep m₀ a) x - augCoord (rep m₀ b) x| ≤ C * (2 : ℝ) ^ (-(m₀ : ℝ) / 8) := by
        have hfa : Nat.floor ((u₀ a : ℝ) * (2 : ℝ) ^ m₀) ≤ 2 ^ m₀ :=
          floor_mul_two_pow_le u₀ m₀ a
        have hfb : Nat.floor ((u₀ b : ℝ) * (2 : ℝ) ^ m₀) ≤ 2 ^ m₀ :=
          floor_mul_two_pow_le u₀ m₀ b
        have hadj_fl :
            Nat.floor ((u₀ b : ℝ) * (2 : ℝ) ^ m₀) ≤
              Nat.floor ((u₀ a : ℝ) * (2 : ℝ) ^ m₀) + 1 ∧
            Nat.floor ((u₀ a : ℝ) * (2 : ℝ) ^ m₀) ≤
              Nat.floor ((u₀ b : ℝ) * (2 : ℝ) ^ m₀) + 1 := by
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m₀ := by positivity
          have hdiff_mul : |(u₀ a : ℝ) * (2 : ℝ) ^ m₀ - (u₀ b : ℝ) * (2 : ℝ) ^ m₀| ≤ 1 := by
            rw [← sub_mul, abs_mul, abs_of_pos hpow_pos]
            have hpow_eq : (2 : ℝ) ^ (-(m₀ : ℝ)) * (2 : ℝ) ^ m₀ = 1 := by
              rw [Real.rpow_neg (by positivity), Real.rpow_natCast,
                inv_mul_cancel₀ hpow_pos.ne']
            exact (mul_le_mul_of_nonneg_right hm₀_le hpow_pos.le).trans_eq hpow_eq
          have ha_lo := Nat.floor_le (mul_nonneg (u₀ a).2.1 hpow_pos.le)
          have ha_hi := Nat.lt_floor_add_one ((u₀ a : ℝ) * (2 : ℝ) ^ m₀)
          have hb_lo := Nat.floor_le (mul_nonneg (u₀ b).2.1 hpow_pos.le)
          have hb_hi := Nat.lt_floor_add_one ((u₀ b : ℝ) * (2 : ℝ) ^ m₀)
          rw [abs_le] at hdiff_mul
          have h1 : (Nat.floor ((u₀ b : ℝ) * (2 : ℝ) ^ m₀) : ℝ) <
              (Nat.floor ((u₀ a : ℝ) * (2 : ℝ) ^ m₀) : ℝ) + 2 := by linarith
          have h2 : (Nat.floor ((u₀ a : ℝ) * (2 : ℝ) ^ m₀) : ℝ) <
              (Nat.floor ((u₀ b : ℝ) * (2 : ℝ) ^ m₀) : ℝ) + 2 := by linarith
          have h1' : Nat.floor ((u₀ b : ℝ) * (2 : ℝ) ^ m₀) <
              Nat.floor ((u₀ a : ℝ) * (2 : ℝ) ^ m₀) + 2 := by exact_mod_cast h1
          have h2' : Nat.floor ((u₀ a : ℝ) * (2 : ℝ) ^ m₀) <
              Nat.floor ((u₀ b : ℝ) * (2 : ℝ) ^ m₀) + 2 := by exact_mod_cast h2
          omega
        rcases le_total (Nat.floor ((u₀ a : ℝ) * (2 : ℝ) ^ m₀))
            (Nat.floor ((u₀ b : ℝ) * (2 : ℝ) ^ m₀)) with hle | hle
        · exact hx_adj m₀ hm₀_lt_M _ _ hfa hfb hle hadj_fl.1
            ⟨a, mem_dyadBucket_self u₀ m₀ a⟩ ⟨b, mem_dyadBucket_self u₀ m₀ b⟩
        · rw [abs_sub_comm]
          exact hx_adj m₀ hm₀_lt_M _ _ hfb hfa hle hadj_fl.2
            ⟨b, mem_dyadBucket_self u₀ m₀ b⟩ ⟨a, mem_dyadBucket_self u₀ m₀ a⟩
      have htri : |augCoord a x - augCoord b x| ≤
          |augCoord a x - augCoord (rep m₀ a) x| +
            |augCoord (rep m₀ a) x - augCoord (rep m₀ b) x| +
            |augCoord b x - augCoord (rep m₀ b) x| := by
        have h1 : |augCoord a x - augCoord b x| ≤
            |augCoord a x - augCoord (rep m₀ a) x| + |augCoord (rep m₀ a) x - augCoord b x| :=
          abs_sub_le _ _ _
        have h2 : |augCoord (rep m₀ a) x - augCoord b x| ≤
            |augCoord (rep m₀ a) x - augCoord (rep m₀ b) x| +
              |augCoord (rep m₀ b) x - augCoord b x| :=
          abs_sub_le _ _ _
        rw [abs_sub_comm (augCoord (rep m₀ b) x) (augCoord b x)] at h2
        linarith
      have hpow_cmp : (2 : ℝ) ^ (-(m₀ : ℝ) / 8) ≤
          (2 : ℝ) ^ (1 / 8 : ℝ) * |(u₀ a : ℝ) - (u₀ b : ℝ)| ^ (1 / 8 : ℝ) := by
        have hm₀_lt' : ((2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) ≤
            |(u₀ a : ℝ) - (u₀ b : ℝ)| ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hm₀_lt.le (by positivity)
        have hlhs : ((2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) =
            (2 : ℝ) ^ (-(1 / 8 : ℝ)) * (2 : ℝ) ^ (-(m₀ : ℝ) / 8) := by
          rw [← Real.rpow_mul (zero_le_two), ← Real.rpow_add (zero_lt_two)]
          congr 1
          push_cast
          ring
        have hinv : (2 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(1 / 8 : ℝ)) = 1 := by
          rw [← Real.rpow_add (zero_lt_two)]
          norm_num
        calc
          (2 : ℝ) ^ (-(m₀ : ℝ) / 8) =
              (2 : ℝ) ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (-(1 / 8 : ℝ)) * (2 : ℝ) ^ (-(m₀ : ℝ) / 8)) := by
            rw [← mul_assoc, hinv, one_mul]
          _ = (2 : ℝ) ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) := by
            rw [hlhs]
          _ ≤ (2 : ℝ) ^ (1 / 8 : ℝ) * |(u₀ a : ℝ) - (u₀ b : ℝ)| ^ (1 / 8 : ℝ) := by gcongr
      calc
        |augCoord a x - augCoord b x|
            ≤ C * ((2 : ℝ) ^ (-(m₀ : ℝ) / 8) / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) +
                C * (2 : ℝ) ^ (-(m₀ : ℝ) / 8) +
                C * ((2 : ℝ) ^ (-(m₀ : ℝ) / 8) / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) := by
              linarith [hchain_tail a, hclose_m₀, hchain_tail b]
        _ = (1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * C * (2 : ℝ) ^ (-(m₀ : ℝ) / 8) := by
              ring
        _ ≤ (1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * C *
              ((2 : ℝ) ^ (1 / 8 : ℝ) * |(u₀ a : ℝ) - (u₀ b : ℝ)| ^ (1 / 8 : ℝ)) := by
              have hfac : 0 ≤ (1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * C := by positivity
              exact mul_le_mul_of_nonneg_left hpow_cmp hfac
        _ = ((1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * (2 : ℝ) ^ (1 / 8 : ℝ) * C) *
              |(u₀ a : ℝ) - (u₀ b : ℝ)| ^ (1 / 8 : ℝ) := by ring
    let S : Finset unitInterval := Finset.univ.image u₀
    have h0S : (0 : unitInterval) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    let mS : ℕ := S.card - 1
    have hmS : mS + 1 = S.card := Nat.sub_add_cancel hcard_pos
    let e' : Fin (mS + 1) ≃o S := (Fin.castOrderIso hmS).trans e
    let s : Fin (mS + 1) → unitInterval := fun j ↦ (e' j : unitInterval)
    have hs_strict : StrictMono s := fun i j hij ↦ Subtype.coe_lt_coe.mpr (e'.strictMono hij)
    have hs0 : s 0 = 0 := by
      refine le_antisymm ?_ (s 0).2.1
      have h0_mem : (⟨0, h0S⟩ : S) = e' (e'.symm ⟨0, h0S⟩) := (e'.apply_symm_apply _).symm
      have hle : e' 0 ≤ e' (e'.symm ⟨0, h0S⟩) := e'.monotone (Fin.zero_le _)
      rw [← h0_mem] at hle
      exact Subtype.coe_le_coe.mpr hle
    let idxOf : S → Fin (k + 1) := fun a ↦ (Finset.mem_image.mp a.2).choose
    have hidxOf (a : S) : u₀ (idxOf a) = a.1 := (Finset.mem_image.mp a.2).choose_spec.2
    let val : Fin (mS + 1) → ℝ := fun j ↦ augCoord (idxOf (e' j)) x
    have hval_hold : ∀ j₁ j₂ : Fin (mS + 1),
        |val j₁ - val j₂| ≤
          ((1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * (2 : ℝ) ^ (1 / 8 : ℝ) * C) *
            |(s j₁ : ℝ) - (s j₂ : ℝ)| ^ (1 / 8 : ℝ) := by
      intro j₁ j₂
      have hs1 : u₀ (idxOf (e' j₁)) = s j₁ := hidxOf (e' j₁)
      have hs2 : u₀ (idxOf (e' j₂)) = s j₂ := hidxOf (e' j₂)
      simpa only [val, hs1, hs2] using hx_holder (idxOf (e' j₁)) (idxOf (e' j₂))
    let f : WienerPath0 := pwlPath hs0 hs_strict val
    have hf_mem : f ∈ holderCompactSet (dyadChainingHoldConst * C) := by
      have hC_nonneg :
          0 ≤ (1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * (2 : ℝ) ^ (1 / 8 : ℝ) * C := by
        positivity
      have hf' := pwlPath_mem_holderCompactSet hs0 hs_strict hC_nonneg hval_hold
      have hconst : 3 * ((1 + 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))) * (2 : ℝ) ^ (1 / 8 : ℝ) * C) =
          dyadChainingHoldConst * C := by
        rw [dyadChainingHoldConst_def]
        ring
      rwa [hconst] at hf'
    have hval0 : val 0 = 0 := by
      have hu0 : u₀ (idxOf (e' 0)) = u₀ 0 := by
        rw [hidxOf (e' 0)]
        exact hs0
      simpa [val, augCoord] using hx_eq (idxOf (e' 0)) 0 hu0
    have hf_proj : coordProj u f = x := by
      ext i
      rw [coordProj_apply]
      have hiS : u i ∈ S := Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩
      let j : Fin (mS + 1) := e'.symm ⟨u i, hiS⟩
      have hsj : s j = u i := congr_arg Subtype.val (e'.apply_symm_apply ⟨u i, hiS⟩)
      have hidx_eq : u₀ (idxOf (e' j)) = u₀ i.succ := by
        rw [hidxOf (e' j)]
        exact hsj
      calc
        (f : C(unitInterval, ℝ)) (u i) = pwlFun s val (s j) := by rw [← hsj]; rfl
        _ = val j - val 0 := pwlFun_apply_node hs_strict val j
        _ = augCoord (idxOf (e' j)) x - 0 := by rw [hval0]
        _ = augCoord i.succ x := by rw [sub_zero, hx_eq _ i.succ hidx_eq]
        _ = x i := rfl
    exact ⟨f, hf_mem, hf_proj⟩
  have hcompl : 1 ≤ fddGaussian u badSet + fddGaussian u badSetᶜ := by
    rw [← measure_univ (μ := fddGaussian u)]
    have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin k))) = badSet ∪ badSetᶜ :=
      (Set.union_compl_self badSet).symm
    rw [huniv]
    exact measure_union_le _ _
  have hle_good : 1 - ENNReal.ofReal (dyadChainingProbConst / C ^ 4) ≤ fddGaussian u badSetᶜ := by
    refine tsub_le_iff_left.mpr ?_
    exact hcompl.trans (add_le_add hbad_le le_rfl)
  exact hle_good.trans (measure_mono hgood_sub)

/-! ### 4. Tightness $\mu(\mathbf{C}) = 1$ -/

/-- For every sequence $t : \mathbb{N} \to [0, 1]$ and $C > 0$, the compact Hölder ball
`holderCompactSet (dyadChainingHoldConst * C)` has $\varphi$-measure at least
$1 - \mathrm{ENNReal.ofReal}(C_{\mathrm{prob}} / C^4)$. -/
theorem compactPhi_holderCompactSet_ge (t : ℕ → unitInterval) {C : ℝ} (hC : 0 < C) :
    1 - ENNReal.ofReal (dyadChainingProbConst / C ^ 4) ≤
      compactPhi t (holderCompactSet (dyadChainingHoldConst * C)) := by
  rw [compactPhi_def]
  exact le_iInf fun n ↦ fddGaussian_coordProj_holderCompactSet_ge (prefixTime t n) hC

/-- Full-space tightness of $\mu$ without density assumptions:
`wienerOuterSetFun t Set.univ = 1` for every sequence $t : \mathbb{N} \to [0, 1]$. -/
theorem wienerOuterSetFun_univ_of_seq (t : ℕ → unitInterval) :
    wienerOuterSetFun t Set.univ = 1 := by
  refine le_antisymm (wienerOuterSetFun_le_one t Set.univ) ?_
  have hlim : Tendsto (fun n : ℕ ↦
      1 - ENNReal.ofReal (dyadChainingProbConst / ((n : ℝ) + 1) ^ 4)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ dyadChainingProbConst / ((n : ℝ) + 1) ^ 4) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 4) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hpow
    have hof : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (dyadChainingProbConst / ((n : ℝ) + 1) ^ 4)) atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
    have hsub : Tendsto (fun n : ℕ ↦
        1 - ENNReal.ofReal (dyadChainingProbConst / ((n : ℝ) + 1) ^ 4)) atTop (𝓝 (1 - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hof (by simp)
    simpa only [tsub_zero] using hsub
  refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact (compactPhi_holderCompactSet_ge t hn).trans
    (compactPhi_le_wienerOuterSetFun_of_subset (Set.subset_univ _)
      (isCompact_holderCompactSet _))

/-- For every sequence $t : \mathbb{N} \to [0, 1]$ with dense range,
`wienerOuterSetFun t Set.univ = 1`. -/
theorem wienerOuterSetFun_univ {t : ℕ → unitInterval} (_ht_dense : Dense (Set.range t)) :
    wienerOuterSetFun t Set.univ = 1 :=
  wienerOuterSetFun_univ_of_seq t

/-- For every sequence $t : \mathbb{N} \to [0, 1]$ with dense range, $\mu(\mathbf{C}) = 1$. -/
theorem wienerSetFunReal_univ {t : ℕ → unitInterval} (ht_dense : Dense (Set.range t)) :
    wienerSetFunReal t Set.univ = 1 := by
  rw [wienerSetFunReal_def, wienerOuterSetFun_univ ht_dense, ENNReal.toReal_one]

end Papers.arxiv_2011_05584
