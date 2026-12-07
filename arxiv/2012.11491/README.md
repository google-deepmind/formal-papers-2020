# Formalization of *Solution estimates and stability tests for linear neutral differential equations* (`arXiv:2012.11491v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview

This directory contains a Lean 4 formalization of Leonid Berezansky and Elena Braverman,
*Solution estimates and stability tests for linear neutral differential equations*
(`arXiv:2012.11491v1`, *Applied Mathematics Letters* **108** (2020), #106515).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in namespace `Papers.arxiv_2012_11491` and exported through
`Papers/arxiv-2012.11491.lean`.

## Formalization Notes

**Source**: Leonid Berezansky, Elena Braverman, *Solution estimates and stability tests for linear
neutral differential equations*, `arXiv:2012.11491v1` (DOI: `10.1016/j.aml.2020.106515`, Appl. Math.
Lett. 108 (2020), #106515), compiled source
`Berezansky_Braverman_AML_2020_for_arxiv.tex`.

Every discrepancy recorded below concerns a compiled mathematical claim in `arXiv:2012.11491v1` under
its standing hypotheses. All counterexamples and adjusted formulations are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). All downstream stability theorems of the paper
(Theorem 2, Corollary 1, Corollary 2, and Propositions 1–2) hold literally as stated.

---

### 1. Cauchy representation formula Eq. `(2.4)` — upper integration limits

- **Location**: `Berezansky_Braverman_AML_2020_for_arxiv.tex:274-281` (Eq. `(2.4)`),
  `arXiv:2012.11491v1`.
- **Note**: The initial-function terms in Eq. `(2.4)` are integrated over `[t₀, t₀ + σ]` and
  `[t₀, t₀ + τ_k]`:
  $$
  \int_{t_0}^{t_0+\sigma} X(t,s)[(I-S)^{-1}(a(\cdot)\psi(g(\cdot)))](s)\,ds
  - \sum_{k=1}^m \int_{t_0}^{t_0+\tau_k} X(t,s)[(I-S)^{-1}(b_k(\cdot)\varphi(h_k(\cdot)))](s)\,ds.
  $$
  Although the raw cutoffs `a(·)ψ(g(·))` and `b_k(·)φ(h_k(·))` vanish beyond `t₀ + σ` and
  `t₀ + τ_k`, applying the Neumann inverse `(I - S)⁻¹ = ∑_{n=0}^∞ S^n` propagates their support
  forward across `[t₀, t]` (and when `t < t₀ + σ` or `t < t₀ + τ_k`, the literal upper limit
  exceeds `t`, though `X(t, s) = 0` for `s > t`).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2012_11491.cauchy_formula_literal_false`
  (`Papers/arxiv-2012.11491/WellPosedness.lean`). On the admissible equation `t₀ = 0`, `m = 1`,
  `a(t) = 1/2`, `b₁(t) = 0`, `g(t) = h₁(t) = t - 1`, `σ = τ₁ = 1`, `f = 0`, `φ = 0`, `ψ = 1`, the
  exact solution satisfies `x(2) = 3/4`, whereas the literal Eq. `(2.4)` integral truncated at
  `t₀ + σ = 1` evaluates to `1/2`.
- **Formalization**: `Papers.arxiv_2012_11491.cauchy_representation`
  (`Papers/arxiv-2012.11491/WellPosedness.lean`) proves the exact Cauchy representation formula
  with upper limit `t` on every integral (`∫ s in t₀..t`).

---

### 2. Proof of Lemma 1 — jump at `t₀` in intermediate display

- **Location**: `Berezansky_Braverman_AML_2020_for_arxiv.tex:328-336` (proof of Lemma 1),
  `arXiv:2012.11491v1`.
- **Note**: **The statement of Lemma 1 is completely valid as written** and is proved literally in
  `Papers.arxiv_2012_11491.lemma3_1` (with joint non-vacuity witness
  `Papers.arxiv_2012_11491.lemma3_1_hypotheses_inhabited` in
  `Papers/arxiv-2012.11491/AuxiliaryLemma.lean`).
- **Note**: Line 328 rewrites `y(t) - y(h_k(t))` as `∫_{h_k(t)}^t y'(ξ) dξ` for the
  fundamental solution `y(t) = Y(t, t₀)` (`y(t₀) = 1`, `y(ξ) = 0` for `ξ < t₀`). Whenever
  `h_k(t) < t₀`, this omits the jump `y(t₀) - y(h_k(t)) = 1`, so the variation-of-constants
  representation on lines 331–336 omits the extra boundary contribution over the set
  `A_k = {s ∈ [t₀, t] : h_k(s) < t₀}`.
- **Repair in proof**: Evaluating the exponential weight `w(A_k)` directly yields the sharp
  inequality `w(A_k) ≤ (e^{-Q(t₀)} + w(A_k)) M τ_k`, which absorbs the jump term without changing
  the constant `K₀` or the conclusion `|Y(t, s)| ≤ (1 - K₀)⁻¹`.

---

### 3. Theorem 1 solution estimate Eq. `(3.3)`

- **Location**: `Berezansky_Braverman_AML_2020_for_arxiv.tex:378-388` (Theorem 1,
  Eq. `(3.3)`), `arXiv:2012.11491v1`.
- **What holds literally**: The exponential estimate for the fundamental function,
  `|X(t, s)| ≤ M₀ e^{-λ(t - s)}` for `t ≥ s ≥ t₀`, holds literally as stated and is proved in
  `Papers.arxiv_2012_11491.theorem4_1_fundamental` and `theorem4_1_hasExpEstimate`
  (`Papers/arxiv-2012.11491/MainTheorems.lean`).
- **Note**: The solution bound `(3.3)` is derived on lines 424–438 by combining the
  truncated Cauchy formula `(2.4)` with a pointwise replacement of `|(I - S)⁻¹ r(s)|` by
  `‖(I - S)⁻¹‖ · |r(s)|`. Because `(I - S)⁻¹` shifts mass forward in time across `[t₀, t]` and
  increases the exponential kernel `e^{λ s}` by up to `e^{λ σ}` at each iteration, the literal
  inequality `(3.3)` is false under all standing and local hypotheses of Theorem 1.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2012_11491.theorem4_1_literal_false` (with joint
  non-vacuity witness `Papers.arxiv_2012_11491.theorem4_1_hypotheses_inhabited` in
  `Papers/arxiv-2012.11491/Counterexamples.lean`). On an explicit admissible equation with
  `t₀ = 0`, `m = 1`, `a(t) = 1/10`, `b₁(t) = 1`, `σ = 1`, `τ₁ = 1/100`, `λ = 1/10`, `α = 9/10`,
  `f = 0`, `ψ = 0`, `φ(s) = -1` for `s < 0` and `φ(s) = 0` for `s ≥ 0`, piecewise neutral delay
  `g(s) = (1/99)(s - 1/100)` for `s ∈ [1/100, 1]` and `g(s) = s - 1` otherwise, piecewise
  non-neutral delay `h₁(s) = s - 1/100` for `s < 1/100` and `h₁(s) = s` for `s ≥ 1/100`, and an
  explicit global solution `x`, the literal right-hand side of `(3.3)` at `t = 1` is strictly less
  than `1/50`, whereas `|x(1)| = 1/10 - (9/100) e^{-99/100} > 1/50`.
- **Adjusted formulations** (`Papers/arxiv-2012.11491/MainTheorems.lean`):
  - `Papers.arxiv_2012_11491.theorem4_1_repaired_with_min_delay`: sharp exponential bound for any
    admissible neutral delay satisfying `σ_min ≤ τ - g(τ) ≤ σ`, replacing
    `(e^{λ δ} - 1) / (λ (1 - ‖a‖))` by
    `(e^{λ δ} / (1 - e^{λ σ} ‖a‖) - 1 / (1 - e^{λ σ_min} ‖a‖)) / λ` (with the pointwise supremum
    `sup_{u ∈ [t₀ - τ_k, t₀]} |φ(u)|` for `φ`, since `h_k` is only assumed Lebesgue measurable
    without the null-set preimage condition `(1.3)`).
  - `Papers.arxiv_2012_11491.theorem4_1_repaired`: general measurable delay case (`σ_min = 0`).
  - `Papers.arxiv_2012_11491.theorem4_1_repaired_const_delay`: constant neutral delay
    `g(τ) = τ - σ` (`σ_min = σ`), where the denominator `1 - ‖a‖` in the initial-function terms of
    `(3.3)` is replaced by `1 - e^{λ σ} ‖a‖`.
  - All downstream stability results (`theorem4_2`, `corollary4_1`, `corollary4_2`) follow cleanly
    from the amended bound and hold literally as stated.

---

### 4. Section 4 comparison between Proposition 1 and Corollary 2

- **Location**: `Berezansky_Braverman_AML_2020_for_arxiv.tex:494`, `arXiv:2012.11491v1`.
- **Note**: Line 494 states that if any one of assumptions `(1.4)`–`(1.6)` holds, then the
  conditions of Corollary 2 also hold. This implication does not hold in general.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2012_11491.comparison_5_1_implies_cor4_2_false`
  (`Papers/arxiv-2012.11491/Counterexamples.lean`). For the admissible constant-coefficient
  equation `a(t) = 2/5`, `b(t) = 1`, `g(t) = t - 1`, `h(t) = t - e⁻¹`, `σ = 1`, `τ = e⁻¹` on
  `[0, ∞)`, condition `(1.4)` holds (`‖b‖ τ = e⁻¹` and `‖a‖ + ‖b‖ ‖a/b‖ = 4/5 < 1`), whereas the
  Corollary 2 condition fails (`(‖a/b‖ + τ) ‖b‖ = 2/5 + e⁻¹ > 3/5 = 1 - ‖a‖`).

---

### 5. Example 1 — applicability of conditions `(1.5)` and `(1.6)` to equation `(4.1)`

- **Location**: `Berezansky_Braverman_AML_2020_for_arxiv.tex:509` (Example 1),
  `arXiv:2012.11491v1`.
- **Note**: Line 509 states that conditions `(1.4)`–`(1.6)` of Proposition 1
  fail for equation `(4.1)` (`a = 0.15`, `b = 1`,
  `h(t) = t - e⁻¹ - 0.1 sin t`, `τ = e⁻¹ + 0.1`). While condition `(1.4)` indeed fails
  (`‖b‖ τ = e⁻¹ + 0.1 > e⁻¹`), both `(1.5)` and `(1.6)` are in fact satisfied for every `σ > 0`:
  - `(1.5)` evaluates to `0.15 · (1 + 0.1 e) / 0.85 + 0.1 e ≈ 0.496 < 1`.
  - `(1.6)` evaluates to `1 · (0.15 + 0.1) = 0.25 < 0.85 = 1 - ‖a‖`.
- **Formal verification** (`Papers/arxiv-2012.11491/Examples.lean`):
  `example5_1_cond51_fails`, `example5_1_cond52_holds`, and `example5_1_cond53_holds`. The
  remaining claims of Example 1 (stability via Corollary 1, Proposition 2 holding for
  `0 < σ < 2.165`, and Proposition 2 failing for `σ ≥ 2.2`) hold literally and are proved in
  `example5_1_uniformly_exp_stable`, `example5_1_prop52_holds_of_lt`,
  `example5_1_stable_of_prop52`, and `example5_1_prop52_fails_of_ge`.

---

### 6. Example 2 — numerical prefactors in Eqs. `(4.3)` and `(4.5)`

- **Location**: `Berezansky_Braverman_AML_2020_for_arxiv.tex:547-551, 563-567` (Example 2,
  Eqs. `(4.3)` and `(4.5)`), `arXiv:2012.11491v1`.
- **What holds literally**: The fundamental function bounds
  `|X(t, s)| ≤ 25.61 e^{-0.1(t - s)}` for `(4.2)` and `|X(t, s)| ≤ 25.5 e^{-0.06(t - s)}` for
  `(4.4)` hold literally and are proved in `example5_2a_M0_le`, `example5_2a_fundamental`,
  `example5_2b_M0_le`, and `example5_2b_fundamental` (`Papers/arxiv-2012.11491/Examples.lean`).
- **Discrepancy in derivation**: Line 547 notes `‖ψ‖ = 3` and `‖φ‖ = 1` for
  `ψ(t) = sin(2t) + 2` and `φ(t) = cos t`, but the quoted prefactors `42.4` in `(4.3)` and
  `54.5` in `(4.5)` arise from substituting `‖ψ‖ = 1` (rather than `‖ψ‖ = 3`, or `‖ψ‖_{[-0.5, 0]} ≤ 2`)
  into the literal (unmodified) formula `(3.3)`.
- **Rigorous bounds from amended Theorem 1** (`Papers/arxiv-2012.11491/Examples.lean`):
  - For `(4.2)`: `|x(t)| ≤ 44.9 e^{-0.1 t}` (`example5_2a_solution_const_delay`, using constant
    delay `σ = 0.5` and `‖ψ‖_{[-0.5, 0]} ≤ 2`) and `|x(t)| ≤ 48.5 e^{-0.1 t}`
    (`example5_2a_solution_general`, general amended bound).
  - For `(4.4)`: `|x(t)| ≤ 92 e^{-0.06 t}` (`example5_2b_solution_min_delay`, using minimum delay
    `σ_min = 2.4`) and `|x(t)| ≤ 112.3 e^{-0.06 t}` (`example5_2b_solution_general`, general
    amended bound).

## Source & Attribution

- **Title**: *Solution estimates and stability tests for linear neutral differential equations*
- **Author(s)**: Leonid Berezansky, Elena Braverman
- **Copyright**: Copyright © 2020 Leonid Berezansky, Elena Braverman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11491 (`arXiv:2012.11491v1`); DOI: https://doi.org/10.1016/j.aml.2020.106515; Appl. Math. Lett., V. 108 (2020), October 2020, # 106515, 8 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

Every mathematical definition, proposition, lemma, theorem, corollary, and analytical example in
the compiled source `Berezansky_Braverman_AML_2020_for_arxiv.tex`
is formalized, including complete proofs of Propositions 1 and 2 from Section 1 (cited from
`[BB1]` and `[BB2]`) and the well-posedness and Cauchy representation theorem of Section 2 (cited
from `[AzbSim]`).

During formalization, several discrepancies were identified in the source paper; for each false
literal claim, a formal counterexample and (where applicable) a sharp amended theorem are proved
under standard Lean axioms. Full details appear in [Formalization Notes](#formalization-notes):

1. **Cauchy representation formula `(2.4)` (lines 274–281)**: the literal truncation of the
   initial-function integrals at `t₀ + σ` and `t₀ + τ_k` is disproved
   (`cauchy_formula_literal_false`), and the exact representation with upper limit `t` is proved
   (`cauchy_representation`).
2. **Proof of Lemma 1 (lines 328–336)**: Lemma 1 itself holds literally as stated (`lemma3_1`);
   the formal proof accounts for the jump at `t₀` omitted on line 328.
3. **Theorem 1 solution bound `(3.3)` (lines 378–388)**: the fundamental function estimate
   `|X(t, s)| ≤ M₀ e^{-λ(t-s)}` holds literally (`theorem4_1_fundamental`), while literal `(3.3)`
   is disproved on an admissible equation (`theorem4_1_literal_false`). Sharp amended bounds are
   proved for general measurable delays (`theorem4_1_repaired`), delays with a positive lower bound
   (`theorem4_1_repaired_with_min_delay`), and constant neutral delays
   (`theorem4_1_repaired_const_delay`), using `sSup` for `φ` since `h_k` is only assumed Lebesgue
   measurable without condition `(1.3)`. All downstream stability theorems (Theorem 2, Corollaries
   1 and 2) hold literally as stated.
4. **Section 4 comparison remark (line 494) & Example 1 remark (line 509)**: the claim that
   `(1.4)`–`(1.6)` imply Corollary 2 is disproved (`comparison_5_1_implies_cor4_2_false`), and for
   Example 1 it is proved that `(1.4)` fails (`example5_1_cond51_fails`) while `(1.5)` and `(1.6)`
   both hold (`example5_1_cond52_holds`, `example5_1_cond53_holds`).
5. **Example 2 solution prefactors `(4.3)` and `(4.5)` (lines 550, 566)**: the fundamental
   estimates `25.61 e^{-0.1(t-s)}` and `25.5 e^{-0.06(t-s)}` hold literally; rigorous repaired
   solution bounds are proved (`44.9 e^{-0.1 t}` / `48.5 e^{-0.1 t}` for `(4.2)` and
   `92 e^{-0.06 t}` / `112.3 e^{-0.06 t}` for `(4.4)`).

Non-theorem material not formalized: the numerical trajectory comparison plots in Figure 1
(`example_sig_0_5a.ps`, `example_sig_2_4_to_3a.ps`, lines 570–578) and the five open research
directions listed at the end of Section 4 (lines 581–594).

## Module Map

| File | Role |
|:--- |:--- |
| `Papers/arxiv-2012.11491.lean` | Umbrella export of all modules |
| `Papers/arxiv-2012.11491/Defs.lean` | Essential supremum norm `essSupNorm`, neutral shift operator `S`, Neumann series `(I - S)⁻¹` and norm bound `(2.5)`, `NeutralEq`, `Admissible`, `InitialData`, `IsSolution`, `IsFundamentalFunction`, `IsUniformlyExpStable`, `HasExpEstimate`, `AuxNeutralEq`, and constants `K₀`, `p`, `M₁`, `M₀`, `thm42Test` |
| `Papers/arxiv-2012.11491/WellPosedness.lean` | Global existence (`exists_isSolution`), uniqueness (`isSolution_unique`), canonical fundamental function (`fundamentalFunc`), repaired Cauchy formula (`cauchy_representation`), and disproof of literal `(2.4)` (`cauchy_formula_literal_false`) |
| `Papers/arxiv-2012.11491/AuxiliaryLemma.lean` | Derivative bound `(2.9)` (`aux_deriv_essSupNorm_le`), Lemma 1 (`lemma3_1`), and non-vacuity witness (`lemma3_1_hypotheses_inhabited`) |
| `Papers/arxiv-2012.11491/MainTheorems.lean` | Theorem 1 fundamental bound (`theorem4_1_fundamental`, `theorem4_1_hasExpEstimate`), Neumann exponential integral bound (`neumann_exp_integral_bound`), amended Theorem 1 solution estimates (`theorem4_1_repaired_with_min_delay`, `theorem4_1_repaired`, `theorem4_1_repaired_const_delay`), Theorem 2 (`theorem4_2`), Corollary 1 (`corollary4_1`), and Corollary 2 (`corollary4_2`) |
| `Papers/arxiv-2012.11491/Counterexamples.lean` | Disproof of literal `(3.3)` (`theorem4_1_literal_false`), joint non-vacuity witnesses (`theorem4_1_hypotheses_inhabited`, `theorem4_2_hypotheses_inhabited`), and disproof of the Section 4 comparison remark (`comparison_5_1_implies_cor4_2_false`) |
| `Papers/arxiv-2012.11491/Proposition1.lean` | Bohl–Perron exponential stability reduction and unconditional proofs of Proposition 1 (`proposition5_1_a`, `proposition5_1_b`, `proposition5_1_c`, `proposition5_1`) plus non-vacuity witness (`proposition5_1_hypotheses_inhabited`) |
| `Papers/arxiv-2012.11491/Proposition2.lean` | Unconditional proof of Proposition 2 (`proposition5_2`, `[BB2, Theorem 1(a)]`) plus non-vacuity witness (`proposition5_2_hypotheses_inhabited`) |
| `Papers/arxiv-2012.11491/Examples.lean` | Analytical verification of Example 1 (`example5_1_*`) and Example 2 Parts (a) and (b) (`example5_2a_*`, `example5_2b_*`) |

## Correspondence with the Source Paper

All Lean identifiers below live in `namespace Papers.arxiv_2012_11491`.

| Paper Item | TeX Lines | Lean Declaration(s) |
|:--- |:--- |:--- |
| Proposition 1 (Eqs. `(1.4)`–`(1.6)`) | 115–137 | `proposition5_1`, `proposition5_1_a`, `proposition5_1_b`, `proposition5_1_c` |
| Proposition 2 | 139–143 | `proposition5_2` |
| Standing assumptions & IVP `(2.1)`–`(2.2)` | 183–214 | `NeutralEq`, `NeutralEq.Admissible`, `InitialData` |
| Definition 1 (solution & fundamental function `(2.3)`) | 216–232 | `IsSolution`, `IsFundamentalFunction`, `fundamentalFunc` |
| Definition 2 (uniform exponential stability & exponential estimate) | 234–248 | `IsUniformlyExpStable`, `HasExpEstimate` |
| Shift operator `S`, `(I - S)⁻¹`, norm bound `(2.5)` | 250–288 | `neutralShiftOp`, `neumannSeries`, `essSupNorm_neumannSeries_le` |
| Existence, uniqueness & Cauchy formula `(2.4)` | 266–288 | `exists_isSolution`, `isSolution_unique`, `cauchy_representation`, `cauchy_formula_literal_false` |
| Lemma 1 (Eqs. `(2.6)`–`(2.9)`) | 297–353 | `AuxNeutralEq`, `AuxNeutralEq.K0`, `aux_deriv_essSupNorm_le`, `lemma3_1` |
| Theorem 1 (Eqs. `(3.1)`–`(3.3)`) | 364–450 | `thm41P`, `thm41M1`, `thm41M0`, `theorem4_1_fundamental`, `theorem4_1_hasExpEstimate`, `theorem4_1_repaired_with_min_delay`, `theorem4_1_repaired`, `theorem4_1_repaired_const_delay`, `theorem4_1_literal_false` |
| Theorem 2 | 456–466 | `thm42Test`, `theorem4_2` |
| Corollary 1 | 468–474 | `corollary4_1` |
| Corollary 2 | 478–484 | `corollary4_2` |
| Section 4 comparison remark | 494 | `comparison_5_1_implies_cor4_2_false` |
| Example 1 (Eq. `(4.1)`) | 503–513 | `example51Eq`, `example5_1_admissible`, `example5_1_uniformly_exp_stable`, `example5_1_cond51_fails`, `example5_1_cond52_holds`, `example5_1_cond53_holds`, `example5_1_prop52_holds_of_lt`, `example5_1_stable_of_prop52`, `example5_1_prop52_fails_of_ge` |
| Example 2 (Eqs. `(4.2)`–`(4.5)`) | 527–579 | `example52aEq`, `example52bEq`, `example5_2_initialData`, `example5_2a_M0_le`, `example5_2a_fundamental`, `example5_2a_solution_const_delay`, `example5_2a_solution_general`, `example5_2b_admissible`, `example5_2b_M0_le`, `example5_2b_fundamental`, `example5_2b_solution_min_delay`, `example5_2b_solution_general` |
