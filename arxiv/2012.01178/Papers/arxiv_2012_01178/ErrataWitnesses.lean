module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "An elementary approach to solve recursions relative to the
   enumeration of S-Motzkin paths", arXiv:2012.01178v2, https://arxiv.org/abs/2012.01178.
   Copyright © 2020 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2012_01178.Coefficients

import Mathlib.Tactic.LinearCombination

/-!
# Counterexample Witnesses for Source Discrepancies in `arXiv:2012.01178v2`

Concrete counterexample theorems on canonical carriers witnessing the six minor source
discrepancies recorded in `README.md#formalization-notes` for Helmut Prodinger, *An elementary
approach to solve recursions relative to the enumeration of S-Motzkin paths* (`arXiv:2012.01178v2`).

## Main declarations

* `Papers.arxiv_2012_01178.erratum_fSeries_fourTerm_at_zero`: at $k = 0$ (with $f_{-1} = 0$),
  $[X^3] f_0 = 1 \ne 2 = [X^3](2 X f_1 - X^2 f_2 + 1)$, witnessing that `main.tex:207` holds for
  $k \ge 1$ whereas the $k = 0$ boundary equation is $f_0 - X f_1 = 1$.
* `Papers.arxiv_2012_01178.erratum_rootR2_expansion_at_nine_div_49`,
  `Papers.arxiv_2012_01178.erratum_rootR2_expansion_not_littleO_id`: exact rational witness at
  $t = 9 / 49 \in (0, 1 / 3)$ and asymptotic non-vanishing as $t \to 0^+$ showing the omitted
  leading $+ t$ term in `main.tex:289`.
* `Papers.arxiv_2012_01178.erratum_psiSeries_matrix_rhs_at_four`,
  `Papers.arxiv_2012_01178.erratum_phiSeries_zero_ne_X_sq_div_one_sub_t`: constant-coefficient
  witnesses for `main.tex:359, 366` showing row `0` of $\mathcal{M}_4 \psi$ has constant term `0`
  whereas $\varphi_0(0) = 1$, and $\varphi_0(0) = 1 \ne 0 = [X^0](X^2 (1 - t(X^3))^{-1})$.
* `Papers.arxiv_2012_01178.erratum_tauDiffSeq_gf_numerator`: constant-coefficient witness over any
  nontrivial commutative ring `R` and any `(z, t)` with $z^3 = t(1 - t)^2$ showing that clearing
  the denominator in `main.tex:400` yields constant term `0 ≠ 1` without the numerator factor $w$.
* `Papers.arxiv_2012_01178.erratum_aSeq_six_zero_binomial_shift`,
  `Papers.arxiv_2012_01178.erratum_aSeq_five_four_domain`: witnesses for `main.tex:446, 448` showing
  that at $(n, k) = (6, 0)$, $a_{6, 0} = 3$ whereas the shifted lower-index expression in
  `main.tex:446` evaluates to $\binom{7}{1} - 3 \binom{6}{0} = 4$, and at $(n, k) = (5, 4)$
  ($5 \equiv 2 \cdot 4 \pmod{3}$ and $5 \ge 4$, but $5 < 2 \cdot 4$), $a_{5, 4} = 0$.
* `Papers.arxiv_2012_01178.erratum_coeff_tSeriesZ_nine_one_zero`: witness for `main.tex:485` at
  $(n, k, M) = (9, 1, 0)$ showing $[X^{12}] t(X^3)^2 = 18$ whereas the printed expression with
  upper index $n - k - M - 1$ evaluates to $\binom{10}{2} - 3 \binom{7}{1} = 24$.

## Source correspondence

Corresponds to Items 1–6 of `README.md#formalization-notes` (`arXiv:2012.01178v2`,
`main.tex` lines `207`, `289`, `359`, `366`, `400`, `446`, `448`,
`485`).
-/

@[expose] public section

namespace Papers.arxiv_2012_01178

open scoped Matrix PowerSeries Topology
open Filter

/-- **Erratum 1 (`main.tex:207`)**: At $k = 0$ (interpreting $f_{-1} = 0$), the eliminated
four-term expression $2 X f_1 - X^2 f_2 + 1$ has $X^3$-coefficient `2`, whereas $f_0$ has
$X^3$-coefficient $a_{3,0} = 1$, so $f_0 \ne 2 X f_1 - X^2 f_2 + 1$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem erratum_fSeries_fourTerm_at_zero :
    PowerSeries.coeff 3 (fSeries ℤ 0) = 1 ∧
      PowerSeries.coeff 3
          (2 * PowerSeries.X * fSeries ℤ 1 - PowerSeries.X ^ 2 * fSeries ℤ 2 + 1) = 2 ∧
      fSeries ℤ 0 ≠ 2 * PowerSeries.X * fSeries ℤ 1 - PowerSeries.X ^ 2 * fSeries ℤ 2 + 1 := by
  have ha30 : aSeq 3 0 = 1 := by
    simpa using aSeq_three_mul_zero 1
  have ha21 : aSeq 2 1 = 1 := by
    rw [aSeq_succ_succ, bSeq_succ, aSeq_zero_zero, bSeq_zero, aSeq_eq_zero_of_lt_two_mul (by omega)]
  have ha12 : aSeq 1 2 = 0 := aSeq_eq_zero_of_lt_two_mul (by omega)
  have hc_lhs : PowerSeries.coeff 3 (fSeries ℤ 0) = 1 := by
    rw [coeff_fSeries, ha30, Nat.cast_one]
  have hc_rhs : PowerSeries.coeff 3
      (2 * PowerSeries.X * fSeries ℤ 1 - PowerSeries.X ^ 2 * fSeries ℤ 2 + 1) = 2 := by
    have h1 : PowerSeries.coeff 3 (2 * PowerSeries.X * fSeries ℤ 1) = 2 := by
      rw [mul_assoc, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, coeff_fSeries, ha21, Nat.cast_one, mul_one]
    have h2 : PowerSeries.coeff 3 (PowerSeries.X ^ 2 * fSeries ℤ 2) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by decide), show 3 - 2 = 1 by rfl,
        coeff_fSeries, ha12, Nat.cast_zero]
    rw [map_add, map_sub, h1, h2, PowerSeries.coeff_one, ite_eq_right (by decide)]
    ring
  refine ⟨hc_lhs, hc_rhs, fun heq ↦ ?_⟩
  have h := congrArg (PowerSeries.coeff 3) heq
  rw [hc_lhs, hc_rhs] at h
  norm_num at h

/-- **Erratum 2a (`main.tex:289`)**: At the rational point $t = 9 / 49 \in (0, 1 / 3)$, where
$W(9 / 49) = 39 / 49$ and $(9 / 49)^{1/2} = 3 / 7$, the exact root is $r_2(9 / 49) = 576 / 2401$,
whereas the truncated expression without the leading $+ t$ term,
$-\frac{1}{2} t^2 + t^{3/2} - \frac{3}{8} t^{5/2}$, equals $7587 / 134456$ (differing by close to
$t = 9 / 49$). -/
theorem erratum_rootR2_expansion_at_nine_div_49 :
    (0 : ℝ) < 9 / 49 ∧ (9 / 49 : ℝ) < 1 / 3 ∧
      rootR2 (9 / 49) = 576 / 2401 ∧
      (-(1 / 2 : ℝ) * (9 / 49) ^ 2 + (9 / 49 : ℝ) ^ (3 / 2 : ℝ) -
        (3 / 8 : ℝ) * (9 / 49) ^ (5 / 2 : ℝ)) = 7587 / 134456 ∧
      rootR2 (9 / 49) ≠
        -(1 / 2 : ℝ) * (9 / 49) ^ 2 + (9 / 49 : ℝ) ^ (3 / 2 : ℝ) -
          (3 / 8 : ℝ) * (9 / 49 : ℝ) ^ (5 / 2 : ℝ) := by
  have hrad : radW (9 / 49) = 39 / 49 := by
    rw [radW_def, show (4 : ℝ) * (9 / 49) - 3 * (9 / 49) ^ 2 = (39 / 49 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (9 / 49) = 3 / 7 := by
    rw [show (9 / 49 : ℝ) = (3 / 7 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrpow3 : (9 / 49 : ℝ) ^ (3 / 2 : ℝ) = 27 / 343 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow, hsqrt]
    norm_num
  have hrpow5 : (9 / 49 : ℝ) ^ (5 / 2 : ℝ) = 243 / 16807 := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_two, ← Real.sqrt_eq_rpow, hsqrt]
    norm_num
  have hr2 : rootR2 (9 / 49) = 576 / 2401 := by rw [rootR2_def, hrad]; norm_num
  have htrunc : (-(1 / 2 : ℝ) * (9 / 49) ^ 2 + (9 / 49 : ℝ) ^ (3 / 2 : ℝ) -
      (3 / 8 : ℝ) * (9 / 49 : ℝ) ^ (5 / 2 : ℝ)) = 7587 / 134456 := by
    rw [hrpow3, hrpow5]; norm_num
  refine ⟨by norm_num, by norm_num, hr2, htrunc, ?_⟩
  rw [hr2, htrunc]
  norm_num

/-- **Erratum 2b (`main.tex:289`)**: As $t \to 0^+$, the difference between `rootR2 t` and the
printed expansion $-\frac{1}{2} t^2 + t^{3/2} - \frac{3}{8} t^{5/2}$ divided by $t$ tends to `1`
rather than `0`. -/
theorem erratum_rootR2_expansion_not_littleO_id :
    Tendsto (fun t : ℝ ↦
      (rootR2 t - (-(1 / 2 : ℝ) * t ^ 2 + t ^ (3 / 2 : ℝ) - (3 / 8 : ℝ) * t ^ (5 / 2 : ℝ))) / t)
      (𝓝[>] 0) (𝓝 1) ∧
    ¬ Tendsto (fun t : ℝ ↦
      (rootR2 t - (-(1 / 2 : ℝ) * t ^ 2 + t ^ (3 / 2 : ℝ) - (3 / 8 : ℝ) * t ^ (5 / 2 : ℝ))) / t)
      (𝓝[>] 0) (𝓝 0) := by
  have hsub_lim : Tendsto (fun t : ℝ ↦
      -(1 / 2 : ℝ) * t + Real.sqrt t - (3 / 8 : ℝ) * (t * Real.sqrt t)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦
        -(1 / 2 : ℝ) * t + Real.sqrt t - (3 / 8 : ℝ) * (t * Real.sqrt t)) := by fun_prop
    simpa [Real.sqrt_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun t : ℝ ↦
      (rootR2 t - (-(1 / 2 : ℝ) * t ^ 2 + t ^ (3 / 2 : ℝ) - (3 / 8 : ℝ) * t ^ (5 / 2 : ℝ))) / t)
      (𝓝[>] 0) (𝓝 1) := by
    have hdiff : Tendsto (fun t : ℝ ↦
        rootR2 t / t - (-(1 / 2 : ℝ) * t + Real.sqrt t - (3 / 8 : ℝ) * (t * Real.sqrt t)))
        (𝓝[>] 0) (𝓝 (1 - 0)) := tendsto_rootR2_div_id.sub hsub_lim
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have ht_ne : t ≠ 0 := ht0.ne'
    have hr3 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hr5 : t ^ (5 / 2 : ℝ) = t * (t * Real.sqrt t) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one, hr3]
    rw [hr3, hr5]
    field_simp [ht_ne]
  refine ⟨hlim1, fun hlim0 ↦ ?_⟩
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim1 hlim0
  exact one_ne_zero h10

/-- **Erratum 3a (`main.tex:359`)**: For the `4 × 4` transposed matrix displayed in
`main.tex:354–364`, entry `0` of $\mathcal{M}_4(X) (\psi_0, \psi_1, \psi_2, \psi_3)^{\mathsf{T}}$
has constant coefficient `0`, whereas entry `0` of $\varphi_0 (1, 0, 0, 0)^{\mathsf{T}}$ has
constant coefficient `1`. -/
theorem erratum_psiSeries_matrix_rhs_at_four :
    PowerSeries.constantCoeff
        ((prodingerTransMat (PowerSeries.X : ℤ⟦X⟧) 4 *ᵥ
          fun i : Fin 4 ↦ psiSeries ℤ i) 0) = 0 ∧
      PowerSeries.constantCoeff
        ((Pi.single 0 (phiSeries ℤ 0) : Fin 4 → ℤ⟦X⟧) 0) = 1 ∧
      prodingerTransMat (PowerSeries.X : ℤ⟦X⟧) 4 *ᵥ (fun i : Fin 4 ↦ psiSeries ℤ i) ≠
        Pi.single 0 (phiSeries ℤ 0) := by
  obtain ⟨rem, hrem, hmul⟩ := prodingerTransMat_mulVec_psiSeries ℤ 4
  have hc_lhs : PowerSeries.constantCoeff
      ((prodingerTransMat (PowerSeries.X : ℤ⟦X⟧) 4 *ᵥ
        fun i : Fin 4 ↦ psiSeries ℤ i) 0) = 0 := by
    rw [hmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, map_add, map_mul,
      map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide), zero_mul, zero_add,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hrem 0 0 (by decide)]
  have hc_rhs : PowerSeries.constantCoeff
      ((Pi.single 0 (phiSeries ℤ 0) : Fin 4 → ℤ⟦X⟧) 0) = 1 := by
    rw [Pi.single_eq_same, constantCoeff_phiSeries, ite_eq_left rfl]
  refine ⟨hc_lhs, hc_rhs, fun heq ↦ ?_⟩
  have h := congrArg (fun v : Fin 4 → ℤ⟦X⟧ ↦ PowerSeries.constantCoeff (v 0)) heq
  rw [hc_lhs, hc_rhs] at h
  exact zero_ne_one h

/-- **Erratum 3b (`main.tex:366`)**: $\varphi_0(X) = f_0(X) = (1 - t(X^3))^{-1}$ has constant
coefficient `1`, whereas $X^2 (1 - t(X^3))^{-1}$ has constant coefficient `0`, so
$\varphi_0 \ne X^2 (1 - t(X^3))^{-1}$. -/
theorem erratum_phiSeries_zero_ne_X_sq_div_one_sub_t :
    PowerSeries.constantCoeff (phiSeries ℤ 0) = 1 ∧
      PowerSeries.constantCoeff (PowerSeries.X ^ 2 * invOneSubTSeriesZ ℤ) = 0 ∧
      phiSeries ℤ 0 ≠ PowerSeries.X ^ 2 * invOneSubTSeriesZ ℤ := by
  have hc1 : PowerSeries.constantCoeff (phiSeries ℤ 0) = 1 := by
    rw [constantCoeff_phiSeries, ite_eq_left rfl]
  have hc2 : PowerSeries.constantCoeff (PowerSeries.X ^ 2 * invOneSubTSeriesZ ℤ) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide), zero_mul]
  refine ⟨hc1, hc2, fun heq ↦ ?_⟩
  have h := congrArg PowerSeries.constantCoeff heq
  rw [hc1, hc2] at h
  exact one_ne_zero h

/-- **Erratum 4 (`main.tex:400`)**: Over any nontrivial commutative ring `R` and any `z, t : R`
satisfying $z^3 = t(1 - t)^2$, the product of $\sum_{i \ge 0} (\tau_i - t \tau_{i-1}) X^i$ with the
quadratic denominator $1 - 2 X + X^2 + t X - 2 t X^2 + t^2 X^2$ equals `X` (constant term `0`), not
`1` (constant term `1`). -/
theorem erratum_tauDiffSeq_gf_numerator {R : Type*} [CommRing R] [Nontrivial R] (z t : R)
    (hz : z ^ 3 = t * (1 - t) ^ 2) :
    PowerSeries.constantCoeff
        (PowerSeries.mk (tauDiffSeq z t) *
          (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.C t * PowerSeries.X -
            2 * PowerSeries.C t * PowerSeries.X ^ 2 + PowerSeries.C (t ^ 2) * PowerSeries.X ^ 2)) =
      0 ∧
    PowerSeries.mk (tauDiffSeq z t) *
        (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.C t * PowerSeries.X -
          2 * PowerSeries.C t * PowerSeries.X ^ 2 + PowerSeries.C (t ^ 2) * PowerSeries.X ^ 2) ≠
      1 := by
  have hgf := tauDiffSeq_gf z t hz
  have hc : PowerSeries.constantCoeff
      (PowerSeries.mk (tauDiffSeq z t) *
        (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.C t * PowerSeries.X -
          2 * PowerSeries.C t * PowerSeries.X ^ 2 + PowerSeries.C (t ^ 2) * PowerSeries.X ^ 2)) =
      0 := by
    rw [hgf, PowerSeries.constantCoeff_X]
  refine ⟨hc, fun heq ↦ ?_⟩
  have h := congrArg PowerSeries.constantCoeff heq
  rw [hc, map_one] at h
  exact zero_ne_one h

/-- **Erratum 5a (`main.tex:446`)**: At $(n, k) = (6, 0)$, $a_{6, 0} = 3$ (enumerating the three
S-Motzkin paths of length `6`), whereas the shifted lower-index formula printed in `main.tex:446`
evaluates to $\binom{7}{1} - 3 \binom{6}{0} = 4$. -/
theorem erratum_aSeq_six_zero_binomial_shift :
    aSeq 6 0 = 3 ∧
      (Nat.choose (6 + 1) ((6 - 2 * 0) / 3 - 1) : ℤ) -
        3 * (Nat.choose 6 ((6 - 2 * 0) / 3 - 2) : ℤ) = 4 ∧
      (aSeq 6 0 : ℤ) ≠
        (Nat.choose (6 + 1) ((6 - 2 * 0) / 3 - 1) : ℤ) -
          3 * (Nat.choose 6 ((6 - 2 * 0) / 3 - 2) : ℤ) := by
  have ha60 : aSeq 6 0 = 3 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, aSeq_three_mul_zero]
    decide
  have hshift : (Nat.choose (6 + 1) ((6 - 2 * 0) / 3 - 1) : ℤ) -
      3 * (Nat.choose 6 ((6 - 2 * 0) / 3 - 2) : ℤ) = 4 := by decide
  refine ⟨ha60, hshift, ?_⟩
  rw [ha60, hshift]
  decide

/-- **Erratum 5b (`main.tex:448`)**: At $(n, k) = (5, 4)$, both conditions $5 \equiv 2 \cdot 4
\pmod{3}$ and $5 \ge 4$ printed in `main.tex:448` hold, yet $5 < 2 \cdot 4$ so $a_{5, 4} = 0$
(every partial S-Motzkin path at height $k$ has at least $k$ level steps and $k$ up steps, hence
length $n \ge 2 k$). -/
theorem erratum_aSeq_five_four_domain :
    5 ≡ 2 * 4 [MOD 3] ∧ 4 ≤ 5 ∧ 5 < 2 * 4 ∧ aSeq 5 4 = 0 :=
  ⟨by decide, by decide, by decide, aSeq_eq_zero_of_lt_two_mul (by decide)⟩

/-- **Erratum 6 (`main.tex:485`)**: At $(n, k, M) = (9, 1, 0)$ (where $9 \equiv 1 - 1 \pmod{3}$,
$n + 2 k + 1 = 12$, and $(n - k + 1) / 3 - 1 = 2$), $[X^{12}](t(X^3)^2 (t(X^3) - 1)^0) = 18 =
\binom{10}{2} - 3 \binom{9}{1}$, whereas the printed formula with upper index $n - k - M - 1 = 7$
evaluates to $\binom{10}{2} - 3 \binom{7}{1} = 24$. -/
theorem erratum_coeff_tSeriesZ_nine_one_zero :
    9 ≡ 1 - 1 [MOD 3] ∧
      PowerSeries.coeff (9 + 2 * 1 + 1)
          (tSeriesZ ℤ ^ (1 + 1) *
            (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (0 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) = 18 ∧
      (Int.negOnePow 0 : ℤ) *
          (((9 + 1 - 0 : ℕ).choose ((9 - 1 + 1) / 3 - 1) : ℤ) -
            3 * ((9 - 1 - 0 - 1 : ℕ).choose ((9 - 1 + 1) / 3 - 2) : ℤ)) = 24 ∧
      PowerSeries.coeff (9 + 2 * 1 + 1)
          (tSeriesZ ℤ ^ (1 + 1) *
            (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (0 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) ≠
        (Int.negOnePow 0 : ℤ) *
          (((9 + 1 - 0 : ℕ).choose ((9 - 1 + 1) / 3 - 1) : ℤ) -
            3 * ((9 - 1 - 0 - 1 : ℕ).choose ((9 - 1 + 1) / 3 - 2) : ℤ)) := by
  have hc := coeff_tSeriesZ_pow_mul_sub_one_zpow_nat ℤ (n := 9) (k := 1) (by decide)
    (by decide) (M := 0) (by decide)
  have hc_val : PowerSeries.coeff (9 + 2 * 1 + 1)
      (tSeriesZ ℤ ^ (1 + 1) *
        (((isUnit_tSeriesZ_sub_one ℤ).unit ^ (0 : ℤ) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) = 18 := by
    rw [hc]
    decide
  have hprint : (Int.negOnePow 0 : ℤ) *
      (((9 + 1 - 0 : ℕ).choose ((9 - 1 + 1) / 3 - 1) : ℤ) -
        3 * ((9 - 1 - 0 - 1 : ℕ).choose ((9 - 1 + 1) / 3 - 2) : ℤ)) = 24 := by
    decide
  refine ⟨by decide, hc_val, hprint, ?_⟩
  rw [hc_val, hprint]
  decide

end Papers.arxiv_2012_01178
