module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaid Laadjal, Nacer Adjeroud, "Sharp
   estimates for the unique solution of the Hadamard-type two-point fractional boundary value
   problems", arXiv:2008.05301 (v1), https://arxiv.org/abs/2008.05301. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05301.Defs

import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Hadamard Fractional Kernel Characterization and Left-Inversion (Lemma 6)

Formalizes the Hadamard fractional kernel characterization and left-inversion formula (Lemma 6,
Eqs. (8)--(9), `main.tex:245-260`) of Laadjal and Adjeroud (`arXiv:2008.05301v1`), using standard
Lean axioms:

- **Kernel annihilation** (`lemma_l1_kernel_forward`): annihilation of logarithmic-power sums by
  the Hadamard fractional derivative.
- **General $L^1$ / $AC_\delta^n$ left-inversion and kernel representation** (`lemma_l1_inversion`,
  `lemma_l1_kernel`): full 1:1 hypotheses $u \in L^1((a, b))$ and
  $J_{a^+}^{\lceil \sigma \rceil - \sigma} u \in AC_\delta^{\lceil \sigma \rceil}[a, b]$ on
  $(a, b]$.
- **Pointwise $(a, b]$ corollaries and singular basis witness**
  (`lemma_l1_kernel_of_continuousOn_Ioc`, `lemma_l1_inversion_of_continuousOn_Ioc`,
  `lemma_l1_singular_basis_witness`): pointwise identities on $(a, b]$ under
  `ContinuousOn u (Ioc a b)` plus an explicit singular basis witness $(\log x)^{-1/2}$ on $[1, e]$.

## Main declarations

- `Papers.arxiv_2008_05301.lemma_l1_kernel_forward`,
  `Papers.arxiv_2008_05301.lemma_l1_kernel`,
  `Papers.arxiv_2008_05301.lemma_l1_kernel_of_continuousOn_Ioc`,
  `Papers.arxiv_2008_05301.lemma_l1_inversion`,
  `Papers.arxiv_2008_05301.lemma_l1_inversion_of_continuousOn_Ioc`,
  `Papers.arxiv_2008_05301.lemma_l1_singular_basis_witness`
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_2008_05301

/-! ### Kernel Characterization and Left-Inversion -/

/-- Any real linear combination of the logarithmic-power basis functions
$s \mapsto (\log(s / a))^{\sigma - i}$ ($1 \le i \le \lceil \sigma \rceil_+$) is annihilated by
the Hadamard fractional derivative of order $\sigma > 0$ at every $x > a$. -/
theorem lemma_l1_kernel_forward {σ a x : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hax : a < x)
    (c : Fin (Nat.ceil σ) → ℝ) :
    hadamardDeriv σ a
      (fun s ↦ ∑ i : Fin (Nat.ceil σ), c i * (Real.log (s / a)) ^ (σ - ((i : ℕ) + 1 : ℝ))) x =
      0 := by
  let n : ℕ := Nat.ceil σ
  have hceil_pos : 0 < n := Nat.ceil_pos.mpr hσ
  have hlo : (n : ℝ) - 1 < σ := by
    have h := ((Nat.ceil_eq_iff hceil_pos.ne').mp rfl).1
    rw [Nat.cast_sub hceil_pos, Nat.cast_one] at h
    exact h
  have hle : σ ≤ (n : ℝ) := Nat.le_ceil σ
  have hx : 0 < x := ha.trans hax
  have hlog : Real.log a < Real.log x := Real.log_lt_log ha hax
  rcases hle.eq_or_lt with hEq | hlt
  · have hnat := hadamardDeriv_natCast n a
      (fun s ↦ ∑ i : Fin n, c i * (Real.log (s / a)) ^ (σ - ((i : ℕ) + 1 : ℝ))) x
    rw [← hEq] at hnat
    rw [hnat, iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n _ hx]
    have hcomp :
        ((fun s ↦ ∑ i : Fin n, c i * (Real.log (s / a)) ^ (σ - ((i : ℕ) + 1 : ℝ))) ∘
          Real.exp) =
        fun u ↦ ∑ i : Fin n, c i * (u - Real.log a) ^ (n - (i.1 + 1)) := by
      ext u
      simp only [Function.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]
      have hsub : σ - ((i : ℕ) + 1 : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) := by
        rw [hEq, Nat.cast_sub (Nat.succ_le_of_lt i.2)]
        push_cast
        ring
      rw [hsub, Real.rpow_natCast]
    rw [hcomp, iteratedDeriv_fun_sum (fun i _ ↦
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _)).contDiffAt)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hterm :
        iteratedDeriv n (fun u ↦ c i * (u - Real.log a) ^ (n - (i.1 + 1))) (Real.log x) =
          c i * hadamardDeriv (n : ℝ) a
            (fun s ↦ (Real.log (s / a)) ^ ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ))) x := by
      rw [hadamardDeriv_natCast, iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n _ hx,
        ← iteratedDeriv_const_mul_field]
      congr 1
      ext u
      simp only [Function.comp_apply, Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]
      have hsub : (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) = ((n - (i.1 + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt i.2)]
      rw [hsub, Real.rpow_natCast]
    rw [hterm, ← hEq,
      hadamardDeriv_log_div_rpow_eq_zero hσ (Nat.succ_le_succ (Nat.zero_le _))
        (Nat.succ_le_of_lt i.2) ha hax,
      mul_zero]
  · rw [hadamardDeriv_eq_riemannLiouvilleDerivOrder hσ hlt ha hax]
    have hcomp :
        ((fun s ↦ ∑ i : Fin n, c i * (Real.log (s / a)) ^ (σ - ((i : ℕ) + 1 : ℝ))) ∘
          Real.exp) =
        fun u ↦ ∑ i : Fin n, c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ)) := by
      ext u
      simp only [Function.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]
    change riemannLiouvilleDerivOrder n σ (Real.log a) _ (Real.log x) = 0
    rw [hcomp]
    have hβ0 : 0 < (n : ℝ) - σ := sub_pos.mpr hlt
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ∀ᶠ y in 𝓝 (Real.log x),
          RiemannLiouvilleIntegrable ((n : ℝ) - σ) (Real.log a)
            (fun u ↦ c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) y := by
      intro i _
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hexp : -1 < σ - ((i : ℕ) + 1 : ℝ) := by
        have hi : ((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt i.2
        linarith
      simpa [smul_eq_mul] using
        (riemannLiouvilleIntegrable_sub_rpow hβ0 hexp (Real.log a) y).smul (c i)
    have hcd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ n
          (riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
            (fun u ↦ c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))))
          (Real.log x) := by
      intro i _
      have hexp : -1 < σ - ((i : ℕ) + 1 : ℝ) := by
        have hi : ((i : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt i.2
        linarith
      let K : ℝ := c i * (Real.Gamma (σ - ((i : ℕ) + 1 : ℝ) + 1) /
        Real.Gamma ((n : ℝ) - σ + (σ - ((i : ℕ) + 1 : ℝ)) + 1))
      have hpoly : ContDiffAt ℝ n
          (fun y ↦ K * (y - Real.log a) ^ (n - (i.1 + 1))) (Real.log x) :=
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _)).contDiffAt
      refine hpoly.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hlog] with y hy
      have hsmul : riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
          (fun u ↦ c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) y =
          c i * riemannLiouvilleIntegral ((n : ℝ) - σ) (Real.log a)
            (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) y :=
        riemannLiouvilleIntegral_const_smul ((n : ℝ) - σ) (Real.log a) (c i)
          (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) y
      rw [hsmul, riemannLiouvilleIntegral_sub_rpow hβ0 hexp hy]
      have hsub : (n : ℝ) - σ + (σ - ((i : ℕ) + 1 : ℝ)) = ((n - (i.1 + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt i.2)]
        push_cast
        ring
      dsimp only [K]
      rw [hsub, Real.rpow_natCast]
      ring
    rw [riemannLiouvilleDerivOrder_sum Finset.univ hint hcd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsmul :
        riemannLiouvilleDerivOrder n σ (Real.log a)
          (fun u ↦ c i * (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) (Real.log x) =
        c i * riemannLiouvilleDerivOrder n σ (Real.log a)
          (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) (Real.log x) :=
      riemannLiouvilleDerivOrder_smul n σ (Real.log a) (c i)
        (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) (Real.log x)
    rw [hsmul]
    have hterm :
        riemannLiouvilleDerivOrder n σ (Real.log a)
          (fun u ↦ (u - Real.log a) ^ (σ - ((i : ℕ) + 1 : ℝ))) (Real.log x) =
        hadamardDeriv σ a
          (fun s ↦ (Real.log (s / a)) ^ (σ - ((i.1 + 1 : ℕ) : ℝ))) x := by
      rw [hadamardDeriv_eq_riemannLiouvilleDerivOrder hσ hlt ha hax]
      refine riemannLiouvilleDerivOrder_congr (a := Real.log a) (b := Real.log x + 1)
        ⟨hlog, by linarith⟩ fun u _ ↦ ?_
      simp only [Function.comp_apply, Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp,
        Nat.cast_add, Nat.cast_one]
    rw [hterm,
      hadamardDeriv_log_div_rpow_eq_zero hσ (Nat.succ_le_succ (Nat.zero_le _))
        (Nat.succ_le_of_lt i.2) ha hax,
      mul_zero]

private lemma contDiffOn_iteratedDeltaDerivWithin {n : ℕ} {a b : ℝ} (hab : a < b) :
    ∀ k ≤ n, ∀ {g : ℝ → ℝ}, ContDiffOn ℝ n g (Icc a b) →
      ContDiffOn ℝ ((n - k : ℕ) : WithTop ℕ∞)
        (iteratedDeltaDerivWithin k (Icc a b) g) (Icc a b) := by
  intro k hk
  induction k with
  | zero =>
    intro g hg
    exact hg.congr fun x _ ↦ iteratedDeltaDerivWithin_zero (Icc a b) g x
  | succ k ih =>
    intro g hg
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have ihg : ContDiffOn ℝ ((n - k : ℕ) : WithTop ℕ∞)
        (iteratedDeltaDerivWithin k (Icc a b) g) (Icc a b) := ih hk' hg
    have hderiv : ContDiffOn ℝ ((n - (k + 1) : ℕ) : WithTop ℕ∞)
        (derivWithin (iteratedDeltaDerivWithin k (Icc a b) g) (Icc a b)) (Icc a b) := by
      refine ihg.derivWithin (uniqueDiffOn_Icc hab) ?_
      exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n - k)
    have heq : EqOn (iteratedDeltaDerivWithin (k + 1) (Icc a b) g)
        (fun x ↦ x * derivWithin (iteratedDeltaDerivWithin k (Icc a b) g) (Icc a b) x)
        (Icc a b) := fun x _ ↦ iteratedDeltaDerivWithin_succ k (Icc a b) g x
    exact (contDiffOn_id.mul hderiv).congr heq

private lemma contDiffOn_isACDeltaN {n : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (_hn : 1 ≤ n) (_ha : 0 < a) (hab : a < b) (hg : ContDiffOn ℝ n g (Icc a b)) :
    IsACDeltaN n a b g := by
  rw [isACDeltaN_iff]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hcd := contDiffOn_iteratedDeltaDerivWithin hab k (by omega) hg
    exact hcd.differentiableOn (by exact_mod_cast (show (n - k : ℕ) ≠ 0 by omega))
  · have hcd := contDiffOn_iteratedDeltaDerivWithin hab (n - 1) (Nat.sub_le n 1) hg
    have hcd1 : ContDiffOn ℝ 1 (iteratedDeltaDerivWithin (n - 1) (Icc a b) g) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact hcd.of_le (by exact_mod_cast (show 1 ≤ n - (n - 1) by omega))
    exact hcd1.absolutelyContinuousOnInterval

private lemma exp_mem_Icc_of_mem_Icc_log {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t ∈ Icc (Real.log a) (Real.log b)) : Real.exp t ∈ Icc a b :=
  ⟨by simpa [Real.exp_log ha] using Real.exp_le_exp.mpr ht.1,
   by simpa [Real.exp_log (ha.trans_le hab)] using Real.exp_le_exp.mpr ht.2⟩

private lemma isACDeltaN_comp_exp_props {n : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (_hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) (hg : IsACDeltaN n a b g) :
    (∀ k ≤ n - 1, ∀ t ∈ Icc (Real.log a) (Real.log b),
      iteratedDerivWithin k (g ∘ Real.exp) (Icc (Real.log a) (Real.log b)) t =
        iteratedDeltaDerivWithin k (Icc a b) g (Real.exp t)) ∧
    (∀ k < n - 1, DifferentiableOn ℝ
      (iteratedDerivWithin k (g ∘ Real.exp) (Icc (Real.log a) (Real.log b)))
      (Icc (Real.log a) (Real.log b))) ∧
    AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (n - 1) (g ∘ Real.exp) (Icc (Real.log a) (Real.log b)))
      (Real.log a) (Real.log b) := by
  set A : ℝ := Real.log a
  set B : ℝ := Real.log b
  have hAB : A < B := Real.log_lt_log ha hab
  have huAB : UniqueDiffOn ℝ (Icc A B) := uniqueDiffOn_Icc hAB
  rw [isACDeltaN_iff] at hg
  have hrec : ∀ k, k ≤ n - 1 →
      (∀ t ∈ Icc A B,
        iteratedDerivWithin k (g ∘ Real.exp) (Icc A B) t =
          iteratedDeltaDerivWithin k (Icc a b) g (Real.exp t)) ∧
      (k < n - 1 → DifferentiableOn ℝ
        (iteratedDerivWithin k (g ∘ Real.exp) (Icc A B)) (Icc A B)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun t _ ↦ by
          rw [iteratedDerivWithin_zero, iteratedDeltaDerivWithin_zero, Function.comp_apply],
        fun hk0 ↦ ?_⟩
      have hdiff : DifferentiableOn ℝ (fun t ↦ g (Real.exp t)) (Icc A B) :=
        ((hg.1 0 hk0).congr (fun x _ ↦ (iteratedDeltaDerivWithin_zero (Icc a b) g x).symm)).comp
          Real.differentiable_exp.differentiableOn
          fun t ht ↦ exp_mem_Icc_of_mem_Icc_log ha hab.le ht
      exact hdiff.congr fun t _ ↦ by simp [iteratedDerivWithin_zero]
    | succ k ih =>
      intro hk_le
      obtain ⟨ih_eq, ih_diff⟩ := ih (Nat.le_of_succ_le hk_le)
      have hk_lt : k < n - 1 := hk_le
      have hdk : DifferentiableOn ℝ (iteratedDeltaDerivWithin k (Icc a b) g) (Icc a b) :=
        hg.1 k hk_lt
      have heq_succ : ∀ t ∈ Icc A B,
          iteratedDerivWithin (k + 1) (g ∘ Real.exp) (Icc A B) t =
            iteratedDeltaDerivWithin (k + 1) (Icc a b) g (Real.exp t) := by
        intro t ht
        rw [iteratedDerivWithin_succ]
        have hcongr : derivWithin (iteratedDerivWithin k (g ∘ Real.exp) (Icc A B)) (Icc A B) t =
            derivWithin (fun s ↦ iteratedDeltaDerivWithin k (Icc a b) g (Real.exp s))
              (Icc A B) t :=
          derivWithin_congr (fun s hs ↦ ih_eq s hs) (ih_eq t ht)
        have hchain : HasDerivWithinAt
            (fun s ↦ iteratedDeltaDerivWithin k (Icc a b) g (Real.exp s))
            (derivWithin (iteratedDeltaDerivWithin k (Icc a b) g) (Icc a b) (Real.exp t) *
              Real.exp t) (Icc A B) t :=
          (hdk (Real.exp t) (exp_mem_Icc_of_mem_Icc_log ha hab.le ht)).hasDerivWithinAt.comp t
            (Real.hasDerivAt_exp t).hasDerivWithinAt
            (fun s hs ↦ exp_mem_Icc_of_mem_Icc_log ha hab.le hs)
        rw [hcongr, hchain.derivWithin (huAB t ht), iteratedDeltaDerivWithin_succ]
        ring
      refine ⟨heq_succ, fun hk1_lt ↦ ?_⟩
      have hdk1 : DifferentiableOn ℝ (iteratedDeltaDerivWithin (k + 1) (Icc a b) g) (Icc a b) :=
        hg.1 (k + 1) hk1_lt
      have hdiff1 : DifferentiableOn ℝ
          (fun t ↦ iteratedDeltaDerivWithin (k + 1) (Icc a b) g (Real.exp t)) (Icc A B) :=
        hdk1.comp Real.differentiable_exp.differentiableOn
          fun t ht ↦ exp_mem_Icc_of_mem_Icc_log ha hab.le ht
      exact hdiff1.congr heq_succ
  refine ⟨fun k hk ↦ (hrec k hk).1, fun k hk ↦ (hrec k hk.le).2 hk, ?_⟩
  have hexp_ac : AbsolutelyContinuousOnInterval Real.exp A B :=
    (Real.contDiff_exp (n := 1)).contDiffOn.absolutelyContinuousOnInterval
  have hcomp_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ iteratedDeltaDerivWithin (n - 1) (Icc a b) g (Real.exp t)) A B :=
    hg.2.comp_monotoneOn hexp_ac (Real.exp_strictMono.monotone.monotoneOn _) fun t ht ↦ by
      rw [uIcc_of_le hAB.le] at ht
      rw [uIcc_of_le hab.le]
      exact exp_mem_Icc_of_mem_Icc_log ha hab.le ht
  exact hcomp_ac.congr fun t ht ↦ by
    rw [uIcc_of_le hAB.le] at ht
    exact ((hrec (n - 1) le_rfl).1 t ht).symm

private lemma continuousOn_finset_sum' {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (s : Set ℝ) (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
    {α β A t : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (h1 : 1 ≤ α + β) (hAt : A ≤ t)
    (hf : IntegrableOn f (Ioo A t)) :
    riemannLiouvilleIntegral α A (riemannLiouvilleIntegral β A f) t =
      riemannLiouvilleIntegral (α + β) A f t := by
  let a : ℝ := Real.exp A
  let x : ℝ := Real.exp t
  let F : ℝ → ℝ := f ∘ Real.log
  have ha : 0 < a := Real.exp_pos A
  have hax : a ≤ x := Real.exp_le_exp.mpr hAt
  have hF_had : HadamardIntegrable 1 a F x := by
    rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable 1 ha hax,
      riemannLiouvilleIntegrable_iff]
    simp only [a, x, Real.log_exp]
    refine hf.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    simp only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.Gamma_one, div_one,
      smul_eq_mul, one_mul, Function.comp_apply, F, Real.log_exp]
  rw [hadamardIntegrable_iff] at hF_had
  have hF_int : IntegrableOn (fun s : ℝ ↦ s⁻¹ • F s) (Ioo a x) := by
    refine hF_had.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    simp [smul_eq_mul]
  have hsemi := hadamardIntegral_hadamardIntegral_of_integrableOn hα hβ h1 ha hax hF_int
  rw [hadamardIntegral_eq_riemannLiouvilleIntegral α ha hax,
    hadamardIntegral_eq_riemannLiouvilleIntegral (α + β) ha hax] at hsemi
  simp only [a, x, Real.log_exp] at hsemi
  have hLHS : riemannLiouvilleIntegral α A (hadamardIntegral β (Real.exp A) F ∘ Real.exp) t =
      riemannLiouvilleIntegral α A (riemannLiouvilleIntegral β A f) t := by
    refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    simp only [Function.comp_apply]
    rw [hadamardIntegral_eq_riemannLiouvilleIntegral β (Real.exp_pos A)
      (Real.exp_le_exp.mpr hu.1.le), Real.log_exp, Real.log_exp]
    exact riemannLiouvilleIntegral_congr fun v _ ↦ by
      simp only [Function.comp_apply, F, Real.log_exp]
  have hRHS : riemannLiouvilleIntegral (α + β) A (F ∘ Real.exp) t =
      riemannLiouvilleIntegral (α + β) A f t :=
    riemannLiouvilleIntegral_congr fun u _ ↦ by
      simp only [Function.comp_apply, F, Real.log_exp]
  rwa [hLHS, hRHS] at hsemi

private lemma isACDeltaN_taylor_remainder {n : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b) (hg : IsACDeltaN n a b g) :
    let A := Real.log a
    let B := Real.log b
    let h := g ∘ Real.exp
    let q := deriv (iteratedDerivWithin (n - 1) h (Icc A B))
    IntegrableOn q (Ioo A B) ∧
      (∀ t ∈ Ioo A B, q t = iteratedDeriv n h t) ∧
      ∀ t ∈ Icc A B,
        h t = (∑ k ∈ Finset.range n,
            ((t - A) ^ k / (k.factorial : ℝ)) * iteratedDerivWithin k h (Icc A B) A) +
          riemannLiouvilleIntegral (n : ℝ) A q t := by
  set A : ℝ := Real.log a
  set B : ℝ := Real.log b
  set h : ℝ → ℝ := g ∘ Real.exp
  set q : ℝ → ℝ := deriv (iteratedDerivWithin (n - 1) h (Icc A B))
  have hAB : A < B := Real.log_lt_log ha hab
  obtain ⟨_, hdiff, hac⟩ := isACDeltaN_comp_exp_props hn ha hab hg
  have hq_ii : IntervalIntegrable q volume A B := hac.intervalIntegrable_deriv
  have hq_int : IntegrableOn q (Ioo A B) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hAB.le).mp hq_ii
  have hq_eq : ∀ t ∈ Ioo A B, q t = iteratedDeriv n h t := by
    have hrec_loc : ∀ k ≤ n - 1, ∀ t ∈ Ioo A B,
        iteratedDerivWithin k h (Icc A B) =ᶠ[𝓝 t] iteratedDeriv k h := by
      intro k
      induction k with
      | zero =>
        intro _ t _
        exact Eventually.of_forall fun s ↦ by simp [iteratedDerivWithin_zero]
      | succ k ih =>
        intro hk t ht
        have hev : ∀ s ∈ Ioo A B,
            iteratedDerivWithin (k + 1) h (Icc A B) s = iteratedDeriv (k + 1) h s := by
          intro s hs
          have hderiv_eq : derivWithin (iteratedDerivWithin k h (Icc A B)) (Icc A B) s =
              deriv (iteratedDerivWithin k h (Icc A B)) s :=
            derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
          rw [iteratedDerivWithin_succ, hderiv_eq, (ih (Nat.le_of_succ_le hk) s hs).deriv_eq,
            iteratedDeriv_succ]
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hev s hs
    intro t ht
    have hderiv_eq : q t = deriv (iteratedDeriv (n - 1) h) t :=
      (hrec_loc (n - 1) le_rfl t ht).deriv_eq
    rw [hderiv_eq, ← iteratedDeriv_succ, show n - 1 + 1 = n by omega]
  have hcont_k : ∀ k ≤ n - 1, ContinuousOn (iteratedDerivWithin k h (Icc A B)) (Icc A B) := by
    intro k hk
    rcases hk.eq_or_lt with rfl | hk_lt
    · simpa only [h, A, B, uIcc_of_le hAB.le] using hac.continuousOn
    · exact (hdiff k hk_lt).continuousOn
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ t ∈ Icc A B,
      iteratedDerivWithin (n - m) h (Icc A B) t =
        (∑ j ∈ Finset.range m,
          ((t - A) ^ j / (j.factorial : ℝ)) * iteratedDerivWithin (n - m + j) h (Icc A B) A) +
          riemannLiouvilleIntegral (m : ℝ) A q t := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      intro hm_le t ht
      rcases eq_or_lt_of_le hm1 with h_eq | hm_ge
      · have hm0 : m = 0 := by omega
        subst hm0
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, one_mul, add_zero]
        have hftc : ∫ s in A..t, q s =
            iteratedDerivWithin (n - 1) h (Icc A B) t -
              iteratedDerivWithin (n - 1) h (Icc A B) A := by
          have hac_sub : AbsolutelyContinuousOnInterval
              (iteratedDerivWithin (n - 1) h (Icc A B)) A t :=
            hac.mono (by rw [uIcc_of_le hAB.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
          exact hac_sub.integral_deriv_eq_sub
        have hrl1 : riemannLiouvilleIntegral (1 : ℝ) A q t = ∫ s in A..t, q s := by
          rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le ht.1,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, smul_eq_mul, one_mul]
        rw [hrl1, hftc]
        ring
      · have hm1' : 1 ≤ m := by omega
        have hm_le' : m ≤ n := by omega
        have ih_m := ih hm1' hm_le'
        set k : ℕ := n - (m + 1)
        have hk_lt : k < n - 1 := by omega
        have hk1_eq : k + 1 = n - m := by omega
        rcases eq_or_lt_of_le ht.1 with rfl | hAt
        · simp [Finset.sum_range_succ', riemannLiouvilleIntegral_same]
        · have hsub : Icc A t ⊆ Icc A B := Icc_subset_Icc_right ht.2
          have hf_cont : ContinuousOn (iteratedDerivWithin k h (Icc A B)) (Icc A t) :=
            (hcont_k k (by omega)).mono hsub
          have hf'_cont : ContinuousOn (iteratedDerivWithin (k + 1) h (Icc A B)) (Icc A t) :=
            (hcont_k (k + 1) (by omega)).mono hsub
          have hftc : ∫ s in A..t, iteratedDerivWithin (k + 1) h (Icc A B) s =
              iteratedDerivWithin k h (Icc A B) t - iteratedDerivWithin k h (Icc A B) A := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hf_cont
              (fun s hs ↦ ?_) (hf'_cont.intervalIntegrable_of_Icc ht.1)
            have hsAB : s ∈ Ioo A B := ⟨hs.1, hs.2.trans_le ht.2⟩
            have hd_at : DifferentiableAt ℝ (iteratedDerivWithin k h (Icc A B)) s :=
              (hdiff k hk_lt).differentiableAt (Icc_mem_nhds hsAB.1 hsAB.2)
            have hd_val : deriv (iteratedDerivWithin k h (Icc A B)) s =
                iteratedDerivWithin (k + 1) h (Icc A B) s := by
              rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hsAB.1 hsAB.2)]
            exact hd_val ▸ hd_at.hasDerivAt
          have hint_eq : ∫ s in A..t, iteratedDerivWithin (n - m) h (Icc A B) s =
              (∑ j ∈ Finset.range m,
                ((t - A) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
                  iteratedDerivWithin (n - m + j) h (Icc A B) A) +
                riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) A q t := by
            have hcongr_int : ∫ s in A..t, iteratedDerivWithin (n - m) h (Icc A B) s =
                ∫ s in A..t, (∑ j ∈ Finset.range m,
                  ((s - A) ^ j / (j.factorial : ℝ)) *
                    iteratedDerivWithin (n - m + j) h (Icc A B) A) +
                  riemannLiouvilleIntegral (m : ℝ) A q s := by
              refine intervalIntegral.integral_congr fun s hs ↦ ?_
              rw [uIcc_of_le ht.1] at hs
              exact ih_m s (hsub hs)
            have hint_poly : ∀ j : ℕ, IntervalIntegrable
                (fun s ↦ ((s - A) ^ j / (j.factorial : ℝ)) *
                  iteratedDerivWithin (n - m + j) h (Icc A B) A) volume A t := fun j ↦
              (((continuousOn_id.sub continuousOn_const).pow j |>.div_const _).mul
                continuousOn_const).intervalIntegrable_of_Icc ht.1
            have hint_poly_sum : ∀ S : Finset ℕ, IntervalIntegrable
                (fun s ↦ ∑ j ∈ S, ((s - A) ^ j / (j.factorial : ℝ)) *
                  iteratedDerivWithin (n - m + j) h (Icc A B) A) volume A t ∧
                (∫ s in A..t, ∑ j ∈ S, ((s - A) ^ j / (j.factorial : ℝ)) *
                  iteratedDerivWithin (n - m + j) h (Icc A B) A) =
                  ∑ j ∈ S, ∫ s in A..t, ((s - A) ^ j / (j.factorial : ℝ)) *
                    iteratedDerivWithin (n - m + j) h (Icc A B) A := by
              intro S
              refine Finset.induction_on S (by simp) fun j s hj ⟨ih1, ih2⟩ ↦ ?_
              simp_rw [Finset.sum_insert hj]
              exact ⟨(hint_poly j).add ih1,
                by rw [intervalIntegral.integral_add (hint_poly j) ih1, ih2]⟩
            have hpoly_cont : ContinuousOn (fun r ↦ ∑ j ∈ Finset.range m,
                ((r - A) ^ j / (j.factorial : ℝ)) *
                  iteratedDerivWithin (n - m + j) h (Icc A B) A) (Icc A t) :=
              continuousOn_finset_sum' _ _ _ fun j _ ↦
                (((continuousOn_id.sub continuousOn_const).pow j |>.div_const _).mul
                  continuousOn_const)
            have hrl_m_cont : ContinuousOn (riemannLiouvilleIntegral (m : ℝ) A q) (Icc A t) := by
              refine (((hcont_k (n - m) (by omega)).mono hsub).sub hpoly_cont).congr fun r hr ↦ ?_
              rw [Pi.sub_apply, ih_m r (hsub hr)]
              ring
            have hint_rl : IntervalIntegrable (riemannLiouvilleIntegral (m : ℝ) A q) volume A t :=
              hrl_m_cont.intervalIntegrable_of_Icc ht.1
            rw [hcongr_int,
              intervalIntegral.integral_add (hint_poly_sum (Finset.range m)).1 hint_rl,
              (hint_poly_sum (Finset.range m)).2]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [intervalIntegral.integral_mul_const]
              congr 1
              rw [intervalIntegral.integral_div]
              have hpow_int : ∫ s in A..t, (s - A) ^ j = (t - A) ^ (j + 1) / (j + 1 : ℝ) := by
                have hftc_p := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := A) (b := t)
                  (f := fun s ↦ (s - A) ^ (j + 1) / (j + 1 : ℝ)) (f' := fun s ↦ (s - A) ^ j)
                  (fun s _ ↦ by
                    have h1 : HasDerivAt (fun r : ℝ ↦ (r - A) ^ (j + 1) / (j + 1 : ℝ))
                        ((((j + 1 : ℕ) : ℝ) * (s - A) ^ j * 1) / (j + 1 : ℝ)) s :=
                      (((hasDerivAt_id s).sub_const A).pow (j + 1)).div_const (j + 1 : ℝ)
                    refine h1.congr_deriv ?_
                    rw [Nat.cast_add, Nat.cast_one]
                    field_simp)
                  (((continuous_id.sub continuous_const).pow j).intervalIntegrable A t)
                simpa [sub_self, zero_pow (Nat.succ_ne_zero j)] using hftc_p
              rw [hpow_int, Nat.factorial_succ]
              push_cast
              field_simp
            · have hrl1 : ∫ s in A..t, riemannLiouvilleIntegral (m : ℝ) A q s =
                  riemannLiouvilleIntegral (1 : ℝ) A (riemannLiouvilleIntegral (m : ℝ) A q) t := by
                rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le ht.1,
                  integral_Ioc_eq_integral_Ioo]
                refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
                rw [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, smul_eq_mul, one_mul]
              rw [hrl1, riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
                zero_lt_one (Nat.cast_pos.mpr hm1')
                (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1'])
                ht.1 (hq_int.mono_set (Ioo_subset_Ioo_right ht.2)),
                show (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
          have hsum_shift :
              iteratedDerivWithin k h (Icc A B) A +
                ∑ j ∈ Finset.range m,
                  ((t - A) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
                    iteratedDerivWithin (n - m + j) h (Icc A B) A =
              ∑ j ∈ Finset.range (m + 1),
                ((t - A) ^ j / (j.factorial : ℝ)) *
                  iteratedDerivWithin (k + j) h (Icc A B) A := by
            rw [Finset.sum_range_succ']
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, add_zero]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show k + (j + 1) = n - m + j by omega]
          have heq_f : iteratedDerivWithin k h (Icc A B) t =
              iteratedDerivWithin k h (Icc A B) A +
                ∫ s in A..t, iteratedDerivWithin (n - m) h (Icc A B) s := by
            rw [← hk1_eq]
            linarith
          rw [heq_f, hint_eq, ← add_assoc, hsum_shift]
  refine ⟨hq_int, hq_eq, fun t ht ↦ ?_⟩
  simpa [Nat.sub_self, iteratedDerivWithin_zero, zero_add] using hind n hn le_rfl t ht

private lemma integrableOn_riemannLiouvilleIntegral_of_integrableOn {α A B : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (_hAB : A < B) (hf : IntegrableOn f (Ioo A B)) :
    IntegrableOn (riemannLiouvilleIntegral α A f) (Ioo A B) ∧
      ∀ᵐ t ∂volume.restrict (Ioo A B), RiemannLiouvilleIntegrable α A f t := by
  let μ : Measure ℝ := volume.restrict (Ioo A B)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let Φ (t s : ℝ) : ℝ := (t - s) ^ (α - 1) / Real.Gamma α
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦ Φ p.1 p.2 * f p.2
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := AEStronglyMeasurable.indicator
    (((((measurable_fst.sub measurable_snd).pow_const _).div_const _).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_snd)
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hinner : ∀ s ∈ Ioo A B, ∫ t in Ioo s B, Φ t s = (B - s) ^ α / Real.Gamma (α + 1) := by
    intro s hs
    have hpow : ∫ t in Ioo s B, (t - s) ^ (α - 1) = (B - s) ^ α / α := by
      have h' : ∫ t in s..B, (t - s) ^ (α - 1) = (B - s) ^ α / α := by
        rw [intervalIntegral.integral_comp_sub_right (f := fun u : ℝ ↦ u ^ (α - 1)) s,
          sub_self, integral_rpow (Or.inl (by linarith))]
        simp [show α - 1 + 1 = α by ring, Real.zero_rpow (by linarith : α ≠ 0)]
      rwa [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo] at h'
    rw [show (∫ t in Ioo s B, Φ t s) = (Real.Gamma α)⁻¹ * ∫ t in Ioo s B, (t - s) ^ (α - 1) by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp [Φ]; ring]
    rw [hpow, Real.Gamma_add_one hα.ne']
    ring
  have hres_left : ∀ s ∈ Ioo A B, μ.restrict (Ioo s B) = volume.restrict (Ioo s B) := fun s hs ↦
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)
  have hK_s : ∀ s ∈ Ioo A B, ∀ t ∈ Ioo A B,
      K (t, s) = (Ioo s B).indicator (fun t ↦ Φ t s * f s) t := fun s _ t ht ↦ by
    by_cases hst : s < t <;> simp [K, S, hst, indicator_of_mem, ht.2]
  have hK_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas.prod_swap]
    refine ⟨?_, (hf.norm.const_mul ((B - A) ^ α / Real.Gamma (α + 1))).mono'
      hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub_int : Integrable ((Ioo s B).indicator fun t ↦ Φ t s * f s) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres_left s hs]
        have hrpow : IntegrableOn (fun t ↦ (t - s) ^ (α - 1)) (Ioo s B) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp (by
            simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
              (a := 0) (b := B - s) (by linarith)).comp_sub_right s)
        exact (hrpow.div_const (Real.Gamma α)).mul_const (f s)
      exact hsub_int.congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hK_s s hs t ht).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hae : ∫ t, ‖K (t, s)‖ ∂μ =
          ∫ t, (Ioo s B).indicator (fun t ↦ Φ t s * |f s|) t ∂μ :=
        integral_congr_ae <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [hK_s s hs t ht]
          by_cases hmem : t ∈ Ioo s B
          · rw [indicator_of_mem hmem, indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by dsimp [Φ]; exact div_nonneg (Real.rpow_nonneg
                (sub_nonneg.mpr hmem.1.le) _) hGα.le)]
          · simp [hmem]
      dsimp only [Prod.swap]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hae,
        integral_indicator measurableSet_Ioo, hres_left s hs, integral_mul_const, hinner s hs]
      have hBs : 0 ≤ B - s := sub_nonneg.mpr hs.2.le
      have hrpow_le : (B - s) ^ α ≤ (B - A) ^ α :=
        Real.rpow_le_rpow hBs (by linarith [hs.1]) hα.le
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow_le hGα1.le) (abs_nonneg _)
  have hK_int : Integrable K (μ.prod μ) := hK_swap.swap
  have hK_prod := (integrable_prod_iff hK_meas).mp hK_int
  refine ⟨?_, ?_⟩
  · have hint_outer := hK_int.integral_prod_left
    refine hint_outer.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [riemannLiouvilleIntegral_def]
    have hK_t : ∀ s ∈ Ioo A B, K (t, s) = (Ioo A t).indicator (fun s ↦ Φ t s * f s) s :=
      fun s hs ↦ by by_cases hst : s < t <;> simp [K, S, hst, hs.1, indicator_of_mem]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ hK_t s hs),
      integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp [Φ, smul_eq_mul]
  · filter_upwards [hK_prod.1, ae_restrict_mem measurableSet_Ioo] with t ht_int ht
    rw [riemannLiouvilleIntegrable_iff]
    have hres_t : μ.restrict (Ioo A t) = volume.restrict (Ioo A t) :=
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)
    have hsub_int : Integrable (fun s ↦ K (t, s)) (volume.restrict (Ioo A t)) := by
      rw [← hres_t]
      exact ht_int.integrableOn
    refine hsub_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp [K, S, Φ, hs.2, smul_eq_mul]

private lemma integrableOn_Ioo_comp_exp {a b : ℝ} {u : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hu : IntegrableOn u (Ioo a b)) :
    IntegrableOn (u ∘ Real.exp) (Ioo (Real.log a) (Real.log b)) := by
  have hint1 : HadamardIntegrable 1 a (fun x ↦ x * u x) b := by
    rw [hadamardIntegrable_iff]
    refine hu.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hs_pos : 0 < s := ha.trans hs.1
    rw [sub_self, Real.rpow_zero, Real.Gamma_one, one_mul, smul_eq_mul]
    field_simp [hs_pos.ne']
  rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable 1 ha hab.le,
    riemannLiouvilleIntegrable_iff] at hint1
  have hmul_int : IntegrableOn (fun t ↦ Real.exp t * u (Real.exp t))
      (Ioo (Real.log a) (Real.log b)) := by
    refine hint1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    simp [sub_self, Real.rpow_zero, Real.Gamma_one, smul_eq_mul]
  have hinv_bdd : ContinuousOn (fun t ↦ (Real.exp t)⁻¹) (Icc (Real.log a) (Real.log b)) :=
    fun t _ ↦ (Real.continuous_exp.continuousAt.inv₀ (Real.exp_pos t).ne').continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_bdd
  refine (hmul_int.norm.const_mul C).mono' ?_ ?_
  · have hae : AEStronglyMeasurable (fun t ↦ (Real.exp t)⁻¹ * (Real.exp t * u (Real.exp t)))
        (volume.restrict (Ioo (Real.log a) (Real.log b))) :=
      (Continuous.aestronglyMeasurable (Real.continuous_exp.inv₀ fun t ↦ (Real.exp_pos t).ne')).mul
        hmul_int.aestronglyMeasurable
    refine hae.congr ?_
    filter_upwards with t
    simp [(Real.exp_pos t).ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hle := hC t (Ioo_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.exp_pos t))] at hle
    calc ‖(u ∘ Real.exp) t‖ = |(Real.exp t)⁻¹ * (Real.exp t * u (Real.exp t))| := by
          simp [Function.comp_apply, (Real.exp_pos t).ne']
      _ = (Real.exp t)⁻¹ * |Real.exp t * u (Real.exp t)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.exp_pos t))]
      _ ≤ C * ‖Real.exp t * u (Real.exp t)‖ := mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private lemma ae_eq_zero_Ioo_of_comp_exp_ae_eq_zero {a b : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b)
    (hw_int : IntegrableOn w (Ioo (Real.log a) (Real.log b)))
    (hw_zero : w =ᵐ[volume.restrict (Ioo (Real.log a) (Real.log b))] 0) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), w (Real.log x) = 0 := by
  have hexp_int : IntegrableOn (fun t ↦ Real.exp t * |w t|)
      (Ioo (Real.log a) (Real.log b)) := by
    refine hw_int.abs.bdd_mul (Real.continuous_exp.continuousOn.aestronglyMeasurable
      measurableSet_Ioo) (c := b) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact (Real.exp_le_exp.mpr ht.2.le).trans (by rw [Real.exp_log (ha.trans hab)])
  have hrl_zero : riemannLiouvilleIntegral 1 (Real.log a) (fun t ↦ Real.exp t * |w t|)
      (Real.log b) = 0 := by
    rw [riemannLiouvilleIntegral_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hw_zero] with t ht
    simp [ht]
  have hhad_int : HadamardIntegrable 1 a (fun x ↦ x * |w (Real.log x)|) b := by
    rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable 1 ha hab.le,
      riemannLiouvilleIntegrable_iff]
    refine hexp_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    simp [sub_self, Real.rpow_zero, Real.Gamma_one, smul_eq_mul]
  rw [hadamardIntegrable_iff] at hhad_int
  have hlog_int : IntegrableOn (fun x ↦ |w (Real.log x)|) (Ioo a b) := by
    refine hhad_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hx_pos : 0 < x := ha.trans hx.1
    simp only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.Gamma_one, one_mul,
      smul_eq_mul]
    field_simp [hx_pos.ne']
  have hlog_eq_zero : ∫ x in Ioo a b, |w (Real.log x)| = 0 := by
    have hcongr : ∫ x in Ioo a b, |w (Real.log x)| =
        hadamardIntegral 1 a (fun x ↦ x * |w (Real.log x)|) b := by
      rw [hadamardIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx_pos : 0 < x := ha.trans hx.1
      simp only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.Gamma_one, one_mul,
        smul_eq_mul]
      field_simp [hx_pos.ne']
    rw [hcongr, hadamardIntegral_eq_riemannLiouvilleIntegral 1 ha hab.le]
    simpa [Function.comp_apply, Real.log_exp] using hrl_zero
  have hae_abs : (fun x ↦ |w (Real.log x)|) =ᵐ[volume.restrict (Ioo a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hlog_int).mp hlog_eq_zero
  filter_upwards [hae_abs] with x hx
  exact abs_eq_zero.mp hx

private lemma ae_eq_zero_of_riemannLiouvilleIntegral_ae_eq_zero {β A B : ℝ} {w : ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hAB : A < B) (hw_int : IntegrableOn w (Ioo A B))
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo A B), riemannLiouvilleIntegral β A w t = 0) :
    w =ᵐ[volume.restrict (Ioo A B)] 0 := by
  have hint1 : ∀ t ∈ Ioo A B, riemannLiouvilleIntegral 1 A w t = 0 := by
    intro t ht
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
      (sub_pos.mpr hβ1) hβ0 (by linarith) ht.1.le (hw_int.mono_set (Ioo_subset_Ioo_right ht.2.le))
    rw [sub_add_cancel] at hsemi
    rw [← hsemi, riemannLiouvilleIntegral_def]
    refine integral_eq_zero_of_ae ?_
    have hae_t : ∀ᵐ s ∂volume.restrict (Ioo A t), riemannLiouvilleIntegral β A w s = 0 :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hzero
    filter_upwards [hae_t] with s hs
    simp [hs]
  have hw_ii : IntervalIntegrable w volume A B :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hAB.le).mpr hw_int
  have hae_d := hw_ii.ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae hae_d, ae_restrict_mem measurableSet_Ioo] with t hdt ht
  have hdt' : HasDerivAt (fun x ↦ ∫ s in A..x, w s) (w t) t :=
    hdt ((uIcc_of_le hAB.le).symm ▸ Ioo_subset_Icc_self ht) A left_mem_uIcc
  have hconst : (fun x ↦ ∫ s in A..x, w s) =ᶠ[𝓝 t] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    have hrl1 : riemannLiouvilleIntegral 1 A w x = ∫ s in Ioo A x, w s := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, smul_eq_mul, one_mul]
    rw [← hrl1, hint1 x hx, Pi.zero_apply]
  have hd0 : HasDerivAt (fun x ↦ ∫ s in A..x, w s) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hconst
  exact hdt'.unique hd0

/-- Left-inversion formula for the Hadamard fractional derivative of order $\sigma > 0$
(Lemma 6, Eq. (9), `main.tex:245-260`): for $u \in L^1((a, b))$
such that $J_{a^+}^{\lceil \sigma \rceil - \sigma} u$ agrees on $(a, b]$ with a function in
$AC_\delta^{\lceil \sigma \rceil}[a, b]$, there exist constants
$c_1, \dots, c_{\lceil \sigma \rceil}$ such that
$(J_{a^+}^\sigma {}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u)(x) =
u(x) + \sum_i c_i (\log(x / a))^{\sigma - i}$ almost everywhere on $(a, b)$. -/
theorem lemma_l1_inversion {σ a b : ℝ} {u : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) (hu : IntegrableOn u (Ioo a b))
    (hg : ∃ g : ℝ → ℝ, IsACDeltaN (Nat.ceil σ) a b g ∧
      EqOn (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a u) g (Ioc a b)) :
    ∃ c : Fin (Nat.ceil σ) → ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b),
      hadamardIntegral σ a (hadamardDeriv σ a u) x =
        u x + ∑ i : Fin (Nat.ceil σ), c i * (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) := by
  obtain ⟨g, hg_ac, hg_eq⟩ := hg
  set n : ℕ := Nat.ceil σ
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hσ).ne'
  have hlo : (n : ℝ) - 1 < σ := by
    have h := ((Nat.ceil_eq_iff (Nat.ceil_pos.mpr hσ).ne').mp rfl).1
    rw [Nat.cast_sub (Nat.ceil_pos.mpr hσ), Nat.cast_one] at h
    exact h
  have hle : σ ≤ (n : ℝ) := Nat.le_ceil σ
  set A : ℝ := Real.log a
  set B : ℝ := Real.log b
  have hAB : A < B := Real.log_lt_log ha hab
  set h : ℝ → ℝ := g ∘ Real.exp
  set q : ℝ → ℝ := deriv (iteratedDerivWithin (n - 1) h (Icc A B))
  obtain ⟨hq_int, hq_eq, htay⟩ := isACDeltaN_taylor_remainder hn ha hab hg_ac
  have hD_eq : ∀ s ∈ Ioo a b, hadamardDeriv σ a u s = q (Real.log s) := by
    intro s hs
    have hcongr_D : hadamardDeriv σ a u s =
        iteratedDeltaDeriv n (hadamardIntegralUnital ((n : ℝ) - σ) a u) s := by
      rw [hadamardDeriv_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hσ.ne']
    have hcongr_g : iteratedDeltaDeriv n (hadamardIntegralUnital ((n : ℝ) - σ) a u) s =
        iteratedDeltaDeriv n g s :=
      iteratedDeltaDeriv_congr isOpen_Ioo (fun r hr ↦ hg_eq (Ioo_subset_Ioc_self hr)) hs
    rw [hcongr_D, hcongr_g, iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n g (ha.trans hs.1)]
    exact (hq_eq (Real.log s) ⟨Real.log_lt_log ha hs.1,
      Real.log_lt_log (ha.trans hs.1) hs.2⟩).symm
  have hID_eq : ∀ x ∈ Ioc a b,
      hadamardIntegral σ a (hadamardDeriv σ a u) x =
        riemannLiouvilleIntegral σ A q (Real.log x) := by
    intro x hx
    rw [hadamardIntegral_eq_riemannLiouvilleIntegral σ ha hx.1.le]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have hlt_exp : a < Real.exp t := by
      simpa [A, Real.exp_log ha] using Real.exp_lt_exp.mpr ht.1
    have hlt2 : Real.exp t < x := by
      simpa [Real.exp_log (ha.trans hx.1)] using Real.exp_lt_exp.mpr ht.2
    have hexp : Real.exp t ∈ Ioo a b := ⟨hlt_exp, hlt2.trans_le hx.2⟩
    simp only [Function.comp_apply, hD_eq _ hexp, Real.log_exp]
  let d : ℕ → ℝ := fun k ↦
    (Real.Gamma (σ - (n : ℝ) + (k : ℝ) + 1))⁻¹ *
      iteratedDerivWithin k h (Icc A B) A
  refine ⟨fun i ↦ -d (n - 1 - i.1), ?_⟩
  have hsum_eq : ∀ x ∈ Ioc a b,
      ∑ i : Fin n, (-d (n - 1 - i.1)) * (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) =
        -(∑ k ∈ Finset.range n,
          (Real.log x - A) ^ (σ - (n : ℝ) + (k : ℝ)) * d k) := by
    intro x hx
    rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    have hrev := Equiv.sum_comp (Fin.revPerm (n := n))
      (fun i : Fin n ↦ (-d (n - 1 - i.1)) * (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)))
    rw [← hrev]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 < n := k.2
    simp only [Fin.revPerm_apply, Fin.val_rev, neg_mul, Real.log_div (ha.trans hx.1).ne' ha.ne']
    congr 1
    rw [mul_comm]
    congr 1
    · congr 1
      have hsub : ((n - (k.1 + 1) : ℕ) : ℝ) = (n : ℝ) - ((k.1 : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hsub]; ring
    · rw [show n - 1 - (n - (k.1 + 1)) = k.1 by omega]
  rcases hle.eq_or_lt with hEq | hlt
  · have hgu : EqOn g u (Ioc a b) := fun x hx ↦ by
      have heq := hg_eq hx
      rw [← hEq, sub_self, hadamardIntegralUnital_zero] at heq
      exact heq.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_ioc : x ∈ Ioc a b := Ioo_subset_Ioc_self hx
    have hlogx : Real.log x ∈ Icc A B :=
      ⟨Real.log_le_log ha hx.1.le, Real.log_le_log (ha.trans hx.1) hx.2.le⟩
    have ht := htay (Real.log x) hlogx
    have hux : h (Real.log x) = u x := by
      simp [h, hgu hx_ioc, Real.exp_log (ha.trans hx.1)]
    change h (Real.log x) = _ at ht
    rw [hux] at ht
    have hsum_nat :
        ∑ k ∈ Finset.range n, (Real.log x - A) ^ (σ - (n : ℝ) + (k : ℝ)) * d k =
          ∑ k ∈ Finset.range n, ((Real.log x - A) ^ k / (k.factorial : ℝ)) *
            iteratedDerivWithin k h (Icc A B) A := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [d]
      rw [← hEq, sub_self, zero_add, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
      ring
    rw [hID_eq x hx_ioc, hsum_eq x hx_ioc, hsum_nat, hEq]
    linarith
  · have hβ0 : 0 < (n : ℝ) - σ := sub_pos.mpr hlt
    have hβ1 : (n : ℝ) - σ < 1 := by linarith
    have hne : ((n : ℝ) - σ) ≠ 0 := hβ0.ne'
    let w : ℝ → ℝ := fun t ↦
      (u ∘ Real.exp) t -
        (∑ k ∈ Finset.range n, (t - A) ^ (σ - (n : ℝ) + (k : ℝ)) * d k) -
        riemannLiouvilleIntegral σ A q t
    have hu_exp_int : IntegrableOn (u ∘ Real.exp) (Ioo A B) :=
      integrableOn_Ioo_comp_exp ha hab hu
    have hsum_int : IntegrableOn (fun t ↦ ∑ k ∈ Finset.range n,
        (t - A) ^ (σ - (n : ℝ) + (k : ℝ)) * d k) (Ioo A B) := by
      refine Finset.induction_on (Finset.range n) (by simp) fun k s hk ih ↦ ?_
      have hexp : -1 < σ - (n : ℝ) + (k : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrpow : IntegrableOn (fun t ↦ (t - A) ^ (σ - (n : ℝ) + (k : ℝ))) (Ioo A B) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hAB.le).mp (by
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
            (a := 0) (b := B - A) hexp).comp_sub_right A)
      simp_rw [Finset.sum_insert hk]
      exact (hrpow.mul_const (d k)).add ih
    obtain ⟨hRL_q_int, _⟩ := integrableOn_riemannLiouvilleIntegral_of_integrableOn hσ hAB hq_int
    have hw_int : IntegrableOn w (Ioo A B) := (hu_exp_int.sub hsum_int).sub hRL_q_int
    have hae_u := (integrableOn_riemannLiouvilleIntegral_of_integrableOn hβ0 hAB hu_exp_int).2
    have hae_q := (integrableOn_riemannLiouvilleIntegral_of_integrableOn hβ0 hAB hRL_q_int).2
    have hRL_w_zero : ∀ᵐ t ∂volume.restrict (Ioo A B),
        riemannLiouvilleIntegral ((n : ℝ) - σ) A w t = 0 := by
      filter_upwards [hae_u, hae_q, ae_restrict_mem measurableSet_Ioo] with t hI_u hI_q ht
      let ψ : ℕ → ℝ → ℝ := fun k s ↦
        ((t - s) ^ ((n : ℝ) - σ - 1) / Real.Gamma ((n : ℝ) - σ)) *
          ((s - A) ^ (σ - (n : ℝ) + (k : ℝ)) * d k)
      have hI_sum_term : ∀ k : ℕ, IntegrableOn (ψ k) (Ioo A t) := fun k ↦ by
        have hexp : -1 < σ - (n : ℝ) + (k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have hr := riemannLiouvilleIntegrable_sub_rpow hβ0 hexp A t
        rw [riemannLiouvilleIntegrable_iff] at hr
        exact IntegrableOn.congr_fun (hr.mul_const (d k))
          (fun _ _ ↦ by rw [smul_eq_mul, mul_assoc]) measurableSet_Ioo
      have hsum_rl : IntegrableOn (fun s ↦ ∑ k ∈ Finset.range n, ψ k s) (Ioo A t) ∧
          (∫ s in Ioo A t, ∑ k ∈ Finset.range n, ψ k s) =
            ∑ k ∈ Finset.range n, ∫ s in Ioo A t, ψ k s := by
        refine Finset.induction_on (Finset.range n) (by simp) fun k s hk ⟨ih1, ih2⟩ ↦ ?_
        simp_rw [Finset.sum_insert hk]
        exact ⟨(hI_sum_term k).add ih1, by rw [integral_add (hI_sum_term k) ih1, ih2]⟩
      have hI_sum : RiemannLiouvilleIntegrable ((n : ℝ) - σ) A
          (fun s ↦ ∑ k ∈ Finset.range n, (s - A) ^ (σ - (n : ℝ) + (k : ℝ)) * d k) t := by
        rw [riemannLiouvilleIntegrable_iff]
        simp_rw [smul_eq_mul, Finset.mul_sum]
        exact hsum_rl.1
      rw [show riemannLiouvilleIntegral ((n : ℝ) - σ) A w t =
            riemannLiouvilleIntegral ((n : ℝ) - σ) A (u ∘ Real.exp) t -
            riemannLiouvilleIntegral ((n : ℝ) - σ) A
              (fun s ↦ ∑ k ∈ Finset.range n, (s - A) ^ (σ - (n : ℝ) + (k : ℝ)) * d k) t -
            riemannLiouvilleIntegral ((n : ℝ) - σ) A (riemannLiouvilleIntegral σ A q) t from
        (riemannLiouvilleIntegral_sub (hI_u.sub hI_sum) hI_q).trans
          (by rw [riemannLiouvilleIntegral_sub hI_u hI_sum])]
      have h1_val : riemannLiouvilleIntegral ((n : ℝ) - σ) A (u ∘ Real.exp) t = h t := by
        have hlt_exp : a < Real.exp t := by
          simpa [A, Real.exp_log ha] using Real.exp_lt_exp.mpr ht.1
        have hle_exp : Real.exp t ≤ b := by
          simpa [B, Real.exp_log (ha.trans hab)] using Real.exp_le_exp.mpr ht.2.le
        have hexp_mem : Real.exp t ∈ Ioc a b := ⟨hlt_exp, hle_exp⟩
        have heq_u := hg_eq hexp_mem
        rw [hadamardIntegralUnital_of_ne_zero hne,
          hadamardIntegral_eq_riemannLiouvilleIntegral _ ha hexp_mem.1.le, Real.log_exp] at heq_u
        exact heq_u
      have h2_val : riemannLiouvilleIntegral ((n : ℝ) - σ) A
          (fun s ↦ ∑ k ∈ Finset.range n, (s - A) ^ (σ - (n : ℝ) + (k : ℝ)) * d k) t =
          ∑ k ∈ Finset.range n, ((t - A) ^ k / (k.factorial : ℝ)) *
            iteratedDerivWithin k h (Icc A B) A := by
        rw [riemannLiouvilleIntegral_def]
        simp_rw [smul_eq_mul, Finset.mul_sum]
        rw [hsum_rl.2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : -1 < σ - (n : ℝ) + (k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have hGpos : 0 < Real.Gamma (σ - (n : ℝ) + (k : ℝ) + 1) :=
          Real.Gamma_pos_of_pos (by linarith)
        have hpull : (∫ s in Ioo A t, ψ k s) =
            (riemannLiouvilleIntegral ((n : ℝ) - σ) A
              (fun s : ℝ ↦ (s - A) ^ (σ - (n : ℝ) + (k : ℝ))) t) * d k := by
          rw [riemannLiouvilleIntegral_def, ← integral_mul_const]
          exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
            dsimp only [ψ]; rw [smul_eq_mul, mul_assoc]
        rw [hpull, riemannLiouvilleIntegral_sub_rpow hβ0 hexp ht.1,
          show (n : ℝ) - σ + (σ - (n : ℝ) + (k : ℝ)) + 1 = (k : ℝ) + 1 by ring,
          show (n : ℝ) - σ + (σ - (n : ℝ) + (k : ℝ)) = (k : ℝ) by ring,
          Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
        dsimp only [d]; field_simp [hGpos.ne']
      have h3_val : riemannLiouvilleIntegral ((n : ℝ) - σ) A
          (riemannLiouvilleIntegral σ A q) t = riemannLiouvilleIntegral (n : ℝ) A q t := by
        have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn
          hβ0 hσ (by rw [sub_add_cancel]; exact Nat.one_le_cast.mpr hn) ht.1.le
          (hq_int.mono_set (Ioo_subset_Ioo_right ht.2.le))
        rwa [sub_add_cancel] at hsemi
      have ht_t := htay t (Ioo_subset_Icc_self ht)
      change h t = _ at ht_t
      rw [h1_val, h2_val, h3_val, ht_t]
      ring
    have hw_zero := ae_eq_zero_of_riemannLiouvilleIntegral_ae_eq_zero hβ0 hβ1 hAB hw_int hRL_w_zero
    have hw_log := ae_eq_zero_Ioo_of_comp_exp_ae_eq_zero ha hab hw_int hw_zero
    filter_upwards [hw_log, ae_restrict_mem measurableSet_Ioo] with x hx_w hx
    have hx_ioc : x ∈ Ioc a b := Ioo_subset_Ioc_self hx
    dsimp only [w, Function.comp_apply] at hx_w
    rw [Real.exp_log (ha.trans hx.1)] at hx_w
    rw [hID_eq x hx_ioc, hsum_eq x hx_ioc]
    linarith

/-- General kernel representation for the Hadamard fractional derivative of order $\sigma > 0$
(Lemma 6, Eq. (8), `main.tex:245-253`): for $u \in L^1((a, b))$
such that $J_{a^+}^{\lceil \sigma \rceil - \sigma} u$ agrees on $(a, b]$ with a function in
$AC_\delta^{\lceil \sigma \rceil}[a, b]$ and ${}^{\mathcal{H}}\mathfrak{D}_{a^+}^\sigma u = 0$
almost everywhere on $(a, b)$, $u$ equals a real linear combination of
$(\log(x / a))^{\sigma - i}$ almost everywhere on $(a, b)$. -/
theorem lemma_l1_kernel {σ a b : ℝ} {u : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) (hu : IntegrableOn u (Ioo a b))
    (hg : ∃ g : ℝ → ℝ, IsACDeltaN (Nat.ceil σ) a b g ∧
      EqOn (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a u) g (Ioc a b))
    (hzero : ∀ᵐ x ∂volume.restrict (Ioo a b), hadamardDeriv σ a u x = 0) :
    ∃ c : Fin (Nat.ceil σ) → ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b),
      u x = ∑ i : Fin (Nat.ceil σ), c i * (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) := by
  obtain ⟨c, hc⟩ := lemma_l1_inversion hσ ha hab hu hg
  refine ⟨fun i ↦ -c i, ?_⟩
  filter_upwards [hc, ae_restrict_mem measurableSet_Ioo] with x hx_inv hx
  have hI0 : hadamardIntegral σ a (hadamardDeriv σ a u) x = 0 := by
    rw [hadamardIntegral_def]
    refine integral_eq_zero_of_ae ?_
    have hae_x := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le) hzero
    filter_upwards [hae_x] with s hs
    simp [hs]
  rw [hI0] at hx_inv
  simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

private lemma eqOn_Ioc_of_continuousOn_of_ae_eq_Ioo {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Ioc a b)) (hg : ContinuousOn g (Ioc a b))
    (hae : ∀ᵐ y ∂volume.restrict (Ioo a b), f y = g y) : EqOn f g (Ioc a b) := by
  intro x hx
  have hdiff_cont : ContinuousOn (fun y ↦ f y - g y) (Ioc a b) := hf.sub hg
  have hdiff_ae : ∀ᵐ y ∂volume.restrict (Ioo a b), f y - g y = 0 := by
    filter_upwards [hae] with y hy
    exact sub_eq_zero.mpr hy
  by_contra hne
  have hpos : 0 < |f x - g x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmem_nhds : {y | |f x - g x| / 2 < |f y - g y|} ∈ 𝓝[Ioc a b] x :=
    (hdiff_cont.abs x hx) (Ioi_mem_nhds (by linarith))
  rw [Metric.mem_nhdsWithin_iff] at hmem_nhds
  obtain ⟨δ, hδ, hsub⟩ := hmem_nhds
  have hmeet : (Ioo a b ∩ Metric.ball x δ).Nonempty := by
    rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · refine ⟨max ((a + b) / 2) (b - δ / 2), ?_, ?_⟩
      · exact ⟨lt_max_iff.mpr (Or.inl (by linarith)), max_lt (by linarith) (by linarith)⟩
      · rw [Metric.mem_ball, hxb, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right ((a + b) / 2) (b - δ / 2),
          max_lt (by linarith : (a + b) / 2 < b) (by linarith : b - δ / 2 < b)]
    · exact ⟨x, ⟨hx.1, hxb⟩, Metric.mem_ball_self hδ⟩
  obtain ⟨y₀, hy₀_oo, hy₀_ball⟩ := hmeet
  obtain ⟨ε₁, hε₁, hball1⟩ := Metric.isOpen_iff.mp isOpen_Ioo y₀ hy₀_oo
  obtain ⟨ε₂, hε₂, hball2⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y₀ hy₀_ball
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hball_sub : Metric.ball y₀ ε ⊆ Ioo a b ∩ Metric.ball x δ := fun y hy ↦
    ⟨hball1 (Metric.ball_subset_ball (min_le_left _ _) hy),
      hball2 (Metric.ball_subset_ball (min_le_right _ _) hy)⟩
  have hvol_pos : 0 < volume.restrict (Ioo a b) (Metric.ball y₀ ε) := by
    rw [Measure.restrict_apply measurableSet_ball,
      inter_eq_self_of_subset_left (hball_sub.trans inter_subset_left), Real.volume_ball]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hAE_mem : ∃ y ∈ Metric.ball y₀ ε, f y - g y = 0 := by
    by_contra hall
    push Not at hall
    have hsub_null : Metric.ball y₀ ε ⊆ {y | f y - g y ≠ 0} := hall
    exact hvol_pos.ne' (measure_mono_null hsub_null (ae_iff.mp hdiff_ae))
  obtain ⟨y, hy_ball, hy_zero⟩ := hAE_mem
  have hy_pair := hball_sub hy_ball
  have hy_gt := hsub ⟨hy_pair.2, Ioo_subset_Ioc_self hy_pair.1⟩
  rw [Set.mem_ofPred_eq, hy_zero, abs_zero] at hy_gt
  linarith

private lemma continuousOn_sum_log_rpow {σ a b : ℝ} {n : ℕ} (ha : 0 < a) (c : Fin n → ℝ) :
    ContinuousOn
      (fun y ↦ ∑ i : Fin n, c i * (Real.log (y / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)))
      (Ioc a b) := by
  refine continuousOn_finset_sum' _ _ _ fun i _ ↦ continuousOn_const.mul ?_
  refine ContinuousOn.rpow_const ?_ fun y hy ↦ Or.inl ?_
  · exact (continuousOn_id.div_const a).log fun y hy ↦ (div_pos (ha.trans hy.1) ha).ne'
  · exact (Real.log_pos ((one_lt_div ha).mpr hy.1)).ne'

/-- Pointwise kernel representation on $(a, b]$ under continuity on $(a, b]$
(Lemma 6, Eq. (8), `main.tex:245-253`): includes singular kernel
basis elements $(\log(x / a))^{\sigma - i}$ ($1 \le i \le \lceil \sigma \rceil_+$) that blow up
at $x = a$ when $\sigma \notin \mathbb{N}$. -/
theorem lemma_l1_kernel_of_continuousOn_Ioc {σ a b : ℝ} {u : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) (hu_int : IntegrableOn u (Ioo a b))
    (hu_cont : ContinuousOn u (Ioc a b))
    (hg : ∃ g : ℝ → ℝ, IsACDeltaN (Nat.ceil σ) a b g ∧
      EqOn (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a u) g (Ioc a b))
    (hzero : ∀ x ∈ Ioo a b, hadamardDeriv σ a u x = 0) :
    ∃ c : Fin (Nat.ceil σ) → ℝ, ∀ x ∈ Ioc a b,
      u x = ∑ i : Fin (Nat.ceil σ), c i * (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) := by
  obtain ⟨c, hc⟩ := lemma_l1_kernel hσ ha hab hu_int hg
    (ae_restrict_of_forall_mem measurableSet_Ioo hzero)
  exact ⟨c, eqOn_Ioc_of_continuousOn_of_ae_eq_Ioo hab hu_cont
    (continuousOn_sum_log_rpow ha c) hc⟩

private lemma continuousOn_riemannLiouvilleIntegral_of_ge_one {σ A B : ℝ} {q : ℝ → ℝ}
    (hσ : 1 ≤ σ) (hAB : A < B) (hq : IntegrableOn q (Ioo A B)) :
    ContinuousOn (riemannLiouvilleIntegral σ A q) (Icc A B) := by
  rcases hσ.eq_or_lt with rfl | hσ1
  · have hq_ii : IntervalIntegrable q volume A B :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hAB.le).mpr hq
    have hprim : ContinuousOn (fun t ↦ ∫ s in A..t, q s) (Icc A B) := by
      have hac := hq_ii.absolutelyContinuousOnInterval_intervalIntegral (c := A) left_mem_uIcc
      simpa only [uIcc_of_le hAB.le] using hac.continuousOn
    refine hprim.congr fun t ht ↦ ?_
    change riemannLiouvilleIntegral 1 A q t = ∫ s in A..t, q s
    rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.Gamma_one, div_one,
      smul_eq_mul, one_mul]
  · have hσ0 : 0 < σ := by linarith
    have hσ1' : 0 < σ - 1 := sub_pos.mpr hσ1
    have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
    let F : ℝ → ℝ → ℝ := fun t s ↦ ((max 0 (t - s)) ^ (σ - 1) / Real.Gamma σ) * q s
    let bound : ℝ → ℝ := fun s ↦ ((B - A) ^ (σ - 1) / Real.Gamma σ) * |q s|
    have hF_cont : ∀ s : ℝ, ContinuousOn (fun t ↦ F t s) (Icc A B) := fun s ↦
      ((((continuous_const.max (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr hσ1'.le).div_const _).mul continuous_const).continuousOn
    have hF_dom : ContinuousOn (fun t ↦ ∫ s in Ioo A B, F t s) (Icc A B) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_
        (hq.abs.const_mul _) (Eventually.of_forall hF_cont)
      · intro t _
        have hkm : Measurable (fun s ↦ (max 0 (t - s)) ^ (σ - 1) / Real.Gamma σ) :=
          ((continuous_const.max (continuous_const.sub continuous_id)).rpow_const
            fun _ ↦ Or.inr hσ1'.le).div_const _ |>.measurable
        exact hkm.aestronglyMeasurable.mul hq.aestronglyMeasurable
      · intro t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hG]
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hG.le) (abs_nonneg _)
        have hmax_nn : 0 ≤ max 0 (t - s) := le_max_left _ _
        rw [abs_of_nonneg (Real.rpow_nonneg hmax_nn _)]
        refine Real.rpow_le_rpow hmax_nn (max_le (sub_nonneg.mpr hAB.le) ?_) hσ1'.le
        linarith [ht.2, hs.1]
    refine hF_dom.congr fun t ht ↦ ?_
    have hind : EqOn (F t)
        ((Ioo A t).indicator (fun s ↦ ((t - s) ^ (σ - 1) / Real.Gamma σ) • q s)) (Ioo A B) := by
      intro s hs
      by_cases hst : s < t
      · have hmem : s ∈ Ioo A t := ⟨hs.1, hst⟩
        rw [indicator_of_mem hmem, smul_eq_mul]
        dsimp only [F]
        rw [max_eq_right (sub_nonneg.mpr hst.le)]
      · rw [indicator_of_notMem (mt (fun h : s ∈ Ioo A t ↦ h.2) hst)]
        dsimp only [F]
        rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hst)), Real.zero_rpow hσ1'.ne', zero_div,
          zero_mul]
    dsimp only
    rw [riemannLiouvilleIntegral_def, setIntegral_congr_fun measurableSet_Ioo hind,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo_right ht.2)]

/-- Pointwise left-inversion formula on $(a, b]$ for orders $\sigma \ge 1$ under continuity on
$(a, b]$ (Lemma 6, Eq. (9), `main.tex:245-260`). -/
theorem lemma_l1_inversion_of_continuousOn_Ioc {σ a b : ℝ} {u : ℝ → ℝ}
    (hσ : 1 ≤ σ) (ha : 0 < a) (hab : a < b) (hu_int : IntegrableOn u (Ioo a b))
    (hu_cont : ContinuousOn u (Ioc a b))
    (hg : ∃ g : ℝ → ℝ, IsACDeltaN (Nat.ceil σ) a b g ∧
      EqOn (hadamardIntegralUnital ((Nat.ceil σ : ℝ) - σ) a u) g (Ioc a b)) :
    ∃ c : Fin (Nat.ceil σ) → ℝ, ∀ x ∈ Ioc a b,
      hadamardIntegral σ a (hadamardDeriv σ a u) x =
        u x + ∑ i : Fin (Nat.ceil σ), c i * (Real.log (x / a)) ^ (σ - ((i : ℕ) + 1 : ℝ)) := by
  have hσ0 : 0 < σ := by linarith
  obtain ⟨g, hg_ac, hg_eq⟩ := hg
  set n : ℕ := Nat.ceil σ
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hσ0).ne'
  set A : ℝ := Real.log a
  set B : ℝ := Real.log b
  have hAB : A < B := Real.log_lt_log ha hab
  set h : ℝ → ℝ := g ∘ Real.exp
  set q : ℝ → ℝ := deriv (iteratedDerivWithin (n - 1) h (Icc A B))
  obtain ⟨hq_int, hq_eq, _⟩ := isACDeltaN_taylor_remainder hn ha hab hg_ac
  obtain ⟨c, hc⟩ := lemma_l1_inversion hσ0 ha hab hu_int ⟨g, hg_ac, hg_eq⟩
  let lhs : ℝ → ℝ := fun y ↦ hadamardIntegral σ a (hadamardDeriv σ a u) y
  let rhs : ℝ → ℝ := fun y ↦
    u y + ∑ i : Fin n, c i * (Real.log (y / a)) ^ (σ - ((i : ℕ) + 1 : ℝ))
  have hlhs_eq : ∀ y ∈ Ioc a b, lhs y = riemannLiouvilleIntegral σ A q (Real.log y) := by
    intro y hy
    rw [show lhs y = hadamardIntegral σ a (hadamardDeriv σ a u) y from rfl,
      hadamardIntegral_eq_riemannLiouvilleIntegral σ ha hy.1.le]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have hlt_exp : a < Real.exp t := by
      simpa [A, Real.exp_log ha] using Real.exp_lt_exp.mpr ht.1
    have hle_exp : Real.exp t < b := by
      have h2 := Real.exp_lt_exp.mpr ht.2
      rw [Real.exp_log (ha.trans hy.1)] at h2
      exact h2.trans_le hy.2
    have hexp : Real.exp t ∈ Ioo a b := ⟨hlt_exp, hle_exp⟩
    have hcongr_D : hadamardDeriv σ a u (Real.exp t) =
        iteratedDeltaDeriv n (hadamardIntegralUnital ((n : ℝ) - σ) a u) (Real.exp t) := by
      rw [hadamardDeriv_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hσ0.ne']
    have hcongr_g : iteratedDeltaDeriv n (hadamardIntegralUnital ((n : ℝ) - σ) a u) (Real.exp t) =
        iteratedDeltaDeriv n g (Real.exp t) :=
      iteratedDeltaDeriv_congr isOpen_Ioo (fun r hr ↦ hg_eq (Ioo_subset_Ioc_self hr)) hexp
    simp only [Function.comp_apply, hcongr_D, hcongr_g,
      iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp n g (Real.exp_pos t), Real.log_exp]
    exact (hq_eq t ⟨ht.1, ht.2.trans_le (Real.log_le_log (ha.trans hy.1) hy.2)⟩).symm
  have hrl_cont : ContinuousOn (riemannLiouvilleIntegral σ A q) (Icc A B) :=
    continuousOn_riemannLiouvilleIntegral_of_ge_one hσ hAB hq_int
  have hlog_cont : ContinuousOn Real.log (Ioc a b) := fun y hy ↦
    (Real.continuousAt_log (ha.trans hy.1).ne').continuousWithinAt
  have hlog_maps : MapsTo Real.log (Ioc a b) (Icc A B) := fun y hy ↦
    ⟨Real.log_le_log ha hy.1.le, Real.log_le_log (ha.trans hy.1) hy.2⟩
  have hlhs_cont : ContinuousOn lhs (Ioc a b) :=
    (hrl_cont.comp hlog_cont hlog_maps).congr fun y hy ↦ hlhs_eq y hy
  have hrhs_cont : ContinuousOn rhs (Ioc a b) := hu_cont.add (continuousOn_sum_log_rpow ha c)
  exact ⟨c, eqOn_Ioc_of_continuousOn_of_ae_eq_Ioo hab hlhs_cont hrhs_cont hc⟩

/-- Singular kernel basis witness for Lemma 6 (`main.tex:245-253`):
for $\sigma = 3/2$ ($n = 2$) on $[1, e]$, the singular basis function
$u(x) = (\log x)^{-1/2}$ belongs to $L^1((1, e)) \cap C((1, e])$ (blowing up at $x = 1$),
its fractional integral $J_{1^+}^{1/2} u$ agrees on $(1, e]$ with the constant $\sqrt{\pi}$ in
$AC_\delta^2[1, e]$, ${}^{\mathcal{H}}\mathfrak{D}_{1^+}^{3/2} u = 0$ on $(1, e)$, and
`lemma_l1_kernel_of_continuousOn_Ioc` applies directly to $u$. -/
theorem lemma_l1_singular_basis_witness :
    let u : ℝ → ℝ := fun x ↦ (Real.log (x / 1)) ^ ((3 / 2 : ℝ) - 2)
    IntegrableOn u (Ioo 1 (Real.exp 1)) ∧
      ContinuousOn u (Ioc 1 (Real.exp 1)) ∧
      (∃ g : ℝ → ℝ, IsACDeltaN (Nat.ceil (3 / 2 : ℝ)) 1 (Real.exp 1) g ∧
        EqOn (hadamardIntegralUnital ((Nat.ceil (3 / 2 : ℝ) : ℝ) - 3 / 2) 1 u) g
          (Ioc 1 (Real.exp 1))) ∧
      (∀ x ∈ Ioo 1 (Real.exp 1), hadamardDeriv (3 / 2 : ℝ) 1 u x = 0) := by
  intro u
  have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hceil : Nat.ceil (3 / 2 : ℝ) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrl := riemannLiouvilleIntegrable_sub_rpow one_pos
      (by norm_num : (-1 : ℝ) < (3 / 2 : ℝ) - 2) (Real.log 1) (Real.log (Real.exp 1))
    rw [riemannLiouvilleIntegrable_iff] at hrl
    have hu_comp : IntegrableOn (fun t ↦ (t - Real.log 1) ^ ((3 / 2 : ℝ) - 2))
        (Ioo (Real.log 1) (Real.log (Real.exp 1))) := by
      refine hrl.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      simp only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.Gamma_one, div_one,
        smul_eq_mul, one_mul]
    have hexp_int : IntegrableOn (fun t ↦ Real.exp t * (t - Real.log 1) ^ ((3 / 2 : ℝ) - 2))
        (Ioo (Real.log 1) (Real.log (Real.exp 1))) := by
      refine hu_comp.bdd_mul (Real.continuous_exp.continuousOn.aestronglyMeasurable
        measurableSet_Ioo) (c := Real.exp 1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr (by simpa [Real.log_exp] using ht.2.le)
    have hhad_int : HadamardIntegrable 1 1 (fun x ↦ x * u x) (Real.exp 1) := by
      rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable 1 zero_lt_one he.le,
        riemannLiouvilleIntegrable_iff]
      refine hexp_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      simp only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.Gamma_one, div_one,
        smul_eq_mul, one_mul, Function.comp_apply, u, Real.log_exp, Real.log_one, sub_zero]
    rw [hadamardIntegrable_iff] at hhad_int
    refine hhad_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hx_pos : 0 < x := zero_lt_one.trans hx.1
    simp only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.Gamma_one,
      one_mul, smul_eq_mul]
    field_simp [hx_pos.ne']
  · refine ContinuousOn.rpow_const ?_ fun x hx ↦ Or.inl (Real.log_pos (by linarith [hx.1])).ne'
    exact (continuousOn_id.div_const (1 : ℝ)).log fun x hx ↦
      (div_pos (zero_lt_one.trans hx.1) zero_lt_one).ne'
  · rw [hceil]
    refine ⟨fun _ ↦ Real.Gamma (1 / 2 : ℝ),
      contDiffOn_isACDeltaN (by norm_num) zero_lt_one he contDiffOn_const, fun x hx ↦ ?_⟩
    rw [Nat.cast_ofNat, hadamardIntegralUnital_of_ne_zero (by norm_num)]
    have hval := hadamardIntegral_log_div_rpow (by norm_num : (0 : ℝ) < 2 - 3 / 2)
      (by norm_num : (-1 : ℝ) < (3 / 2 : ℝ) - 2) zero_lt_one hx.1
    simpa only [u, show (2 : ℝ) - 3 / 2 + ((3 / 2 : ℝ) - 2) = 0 by ring, Real.rpow_zero,
      mul_one, show (0 : ℝ) + 1 = 1 by ring, Real.Gamma_one, div_one,
      show (3 / 2 : ℝ) - 2 + 1 = 1 / 2 by ring] using hval
  · intro x hx
    simpa only [u, Nat.cast_ofNat] using
      hadamardDeriv_log_div_rpow_eq_zero (i := 2) (by norm_num) (by norm_num)
        (by rw [hceil]) zero_lt_one hx.1

end Papers.arxiv_2008_05301
