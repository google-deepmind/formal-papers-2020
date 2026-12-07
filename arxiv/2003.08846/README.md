# A Note on Hayman's Conjecture (`arXiv:2003.08846v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ta Thi Hoai An and Nguyen Viet Phuong**, *"A note on Hayman's conjecture"*, `arXiv:2003.08846v1` (19 March 2020).

## Formalization Notes

The notes below record three statement and proof discrepancies identified while formalizing Ta Thi Hoai An and Nguyen Viet Phuong, *"A note on Hayman's conjecture"*, `arXiv:2003.08846v1` (19 March 2020), along with the corresponding Lean 4 counterexamples in `Papers/arxiv_2003_08846/Examples.lean` and the amended theorems proved in `Papers/arxiv_2003_08846/Theorem2.lean` and `Papers/arxiv_2003_08846/Theorem3.lean`.

---

### 1. Derivation Note Preceding Corollary 4 (`main.tex`, L137–140)

* **Source location**: `main.tex` (`arXiv:2003.08846v1`), Section 1, lines 137–140 (Corollary 4, citing W. K. Hayman, *Ann. of Math.* (2) **70** (1959), Theorem 9).
* **Note**: Lines 137–138 state that Corollary 4 (*if $f$ is transcendental meromorphic, $n \ge 5$, and $a \neq 0$, then $f'(z) - a f(z)^n$ takes every finite complex value $b$ infinitely often*) follows from Theorem 2 ($Q(f) + P(f^{(k)})$ with $q \ge (k + 1) p + l + 2$) by specializing $k = 1$, $P(z) = z$, and $Q(z) = -a z^n + b$. When $b = 0$, $Q(z) = -a z^n$ has $l = 1$ distinct root ($z = 0$), so $q \ge 2 \cdot 1 + 1 + 2 = 5$ holds for $n \ge 5$. When $b \neq 0$ and $a \neq 0$, however, $Q(z) = -a z^n + b$ and $Q'(z) = -n a z^{n-1}$ are coprime in $\mathbb{C}[z]$, so $Q$ is separable and has $l = n$ distinct roots in $\mathbb{C}$. The degree hypothesis $q \ge (k + 1) p + l + 2$ then becomes $n \ge 2 \cdot 1 + n + 2 = n + 4$, which fails for every $n \ge 1$.
* **Lean counterexample to the specialization step**: `Papers.arxiv_2003_08846.erratum1_th3_hyp_fails` in `Papers/arxiv_2003_08846/Examples.lean` proves that for every $a \neq 0$, $b \neq 0$, and $n \ge 1$, setting $P = X$ and $Q = -a X^n + b$ yields `Q.roots.toFinset.card = n` and `Q.natDegree < (1 + 1) * P.natDegree + Q.roots.toFinset.card + 2`.
* **Resolution**: The statement of Corollary 4 itself holds for all $b \in \mathbb{C}$ (including $b \neq 0$) without adding any hypotheses. In `Papers.arxiv_2003_08846.corollary4` (`Papers/arxiv_2003_08846/Theorem2.lean`), it is proved unconditionally under standard Lean axioms via Hayman's logarithmic-derivative identity
  $$a f^{n-1} H = f'' - \frac{\psi'}{\psi} f' + b \frac{\psi'}{\psi}, \qquad \psi = f' - a f^n - b, \quad H = n f' - \frac{\psi'}{\psi} f.$$

---

### 2. Shifted-Factor Non-Degeneracy and Proof Typo in Theorem 3 (`main.tex`, L142–146, L265–331)

* **Source location**: `main.tex` (`arXiv:2003.08846v1`), Section 1, lines 142–146 (Theorem 3), and Section 2, lines 265–331 (specifically lines 273–275 and line 327).
* **Note**:
  1. Theorem 3 quantifies over arbitrary $c_1, c_2 \in \mathbb{C}$ without excluding the case where $Q\bigl(f(z + c_1) + c_2 f(z)\bigr)$ vanishes identically. When $Q\bigl(f(z + c_1) + c_2 f(z)\bigr) \equiv 0$, we have $G(z) = P(f(z)) Q\bigl(f(z + c_1) + c_2 f(z)\bigr) \equiv 0$, so both the Second Main Theorem step for $G$ at $\{0, \infty, \alpha\}$ (line 266) and division by $G$ (lines 273–275) are inapplicable, and $G(z) - \alpha(z) = -\alpha(z)$ can omit $0$ completely (for instance when $\alpha \equiv 1$).
  2. In the proof of the entire case at line 327, combining $T(r, G) \le (h + l) T(r, f) + \overline{N}(r, 1/(G - \alpha)) + S(r, f)$ (line 306) with $T(r, G) \ge p T(r, f) + S(r, f)$ (line 324) is written as $(p - h - l) T(r, G) \le \overline{N}(r, 1/(G - \alpha)) + S(r, f)$ instead of $(p - h - l) T(r, f) \le \overline{N}(r, 1/(G - \alpha)) + S(r, f)$.
* **Lean counterexample**: `Papers.arxiv_2003_08846.erratum2_th2_counterexample` in `Papers/arxiv_2003_08846/Examples.lean` sets $P(z) = z^7$ ($p = 7, h = 1$), $Q(z) = z$ ($q = 1, l = 1$), $f(z) = e^z$ (transcendental entire of finite Nevanlinna order $1$), $\alpha(z) \equiv 1$, $c_1 = 2\pi i$, and $c_2 = -1$. Every standing assumption ($P, Q \neq 0$, $\alpha \not\equiv 0$ small) and both degree bounds ($p - q - h - 2l - 2 = 1 > 0$ and $p - h - l = 5 > 0$) hold, yet $f(z + 2\pi i) - f(z) \equiv 0$ and $P(f(z)) Q\bigl(f(z + c_1) + c_2 f(z)\bigr) - \alpha(z) \equiv -1$ has an empty zero set.
* **Formalized statement**: `Papers.arxiv_2003_08846.th2_meromorphic` and `Papers.arxiv_2003_08846.th2_entire` in `Papers/arxiv_2003_08846/Theorem3.lean` include the non-degeneracy hypothesis `¬ ((fun z ↦ Q.eval (f (z + c₁) + c₂ * f z)) =ᶠ[codiscrete ℂ] 0)` (together with `Q ≠ 0` and `¬ (α =ᶠ[codiscrete ℂ] 0)` from the standing conventions on lines 102–103 and 142).

---

### 3. Omitted Hypotheses in Corollary 5 (`main.tex`, L150–151)

* **Source location**: `main.tex` (`arXiv:2003.08846v1`), Section 1, lines 150–151 (Corollary 5, citing K. Liu, T. Cao, and X. Liu, *Bull. Iranian Math. Soc.* **38** (2012), no. 4, Theorem 1.2).
* **Note**: Corollary 5 states that if $f$ is a transcendental meromorphic function, $\alpha$ is a small function with respect to $f$, and $n, s$ are integers with $n \ge s + 6$, then $f(z)^n \bigl(f(z + c) - f(z)\bigr)^s - \alpha(z)$ takes every finite nonzero complex value $a \in \mathbb{C}^\times$ infinitely often. As a specialization of Theorem 3 with $P(z) = z^n$, $Q(z) = z^s$, $c_1 = c$, $c_2 = -1$, and small target $\alpha + a$ (matching Theorem 1.2 of Liu–Cao–Liu, which assumes $f$ has finite order, $n, s$ are positive integers, and $f(z + c) \not\equiv f(z)$), four hypotheses are needed for the statement to hold:
  1. **Finite Nevanlinna order (`IsFiniteNevanlinnaOrder f`)**: Without finite order, $f(z + 1)$ can equal $f(z)^{-7}$ for a hyper-order-$1$ entire function, making $f(z)^7(f(z + 1) - f(z))$ omit $1$.
  2. **Non-vanishing difference when $s \neq 0$ (`s ≠ 0 → ¬ ((fun z ↦ f (z + c) - f z) =ᶠ[codiscrete ℂ] 0)`)**: If $c$ is a period of $f$ and $s \ge 1$, then $f(z)^n (f(z + c) - f(z))^s - \alpha(z) - a = -\alpha(z) - a$, which omits $0$ whenever $\alpha \equiv 0$ and $a \neq 0$.
  3. **Non-cancellation of target (`¬ ((fun z ↦ α z + a) =ᶠ[codiscrete ℂ] 0)`)**: Unlike Liu–Cao–Liu Theorem 1.2 (which considers $f^n(f(z+c)-f(z))^s$ taking finite nonzero values $a$, or $f^n(f(z+c)-f(z))^s - \alpha$ having zeros for $\alpha \not\equiv 0$), Corollary 5 subtracts $\alpha$ and then asks for finite nonzero values $a$, i.e., zeros of $f(z)^n(f(z+c)-f(z))^s - (\alpha(z) + a)$. When $\alpha \equiv -a$ ($a \neq 0$), the constant term $\alpha + a$ vanishes identically, and $e^{7z}(e^{z + \log 2} - e^z) - (-1) - 1 = e^{8z}$ has no zeros.
  4. **Nonnegative exponent $s \ge 0$ (`s : ℕ`)**: Writing "$n, s$ are integers" allows $s < 0$ (for example $n = 0, s = -6$, satisfying $n \ge s + 6$); then $P$ and $Q$ are no longer polynomials, and $f(z) = e^z + z$ with $c = 2\pi i$, $\alpha \equiv 0$, $a = 1$ gives $f(z)^0 (f(z + 2\pi i) - f(z))^{-6} - 1 = (2\pi i)^{-6} - 1 \neq 0$ everywhere.
* **Lean counterexamples**: All four counterexamples are proved on genuine entire transcendental witnesses in `Papers/arxiv_2003_08846/Examples.lean`:
  1. `Papers.arxiv_2003_08846.erratum3_infinite_order_counterexample` ($f(z) = \exp(\exp(z \log(-7)))$, $n = 7, s = 1, c = 1, \alpha \equiv 1/2, a = 1/2$, isolating `IsFiniteNevanlinnaOrder f`).
  2. `Papers.arxiv_2003_08846.erratum3_periodic_counterexample` ($f(z) = e^z$, $n = 7, s = 1, c = 2\pi i, \alpha \equiv 0, a = 1$, isolating `s ≠ 0 → f(· + c) - f ≠ᶠ 0`).
  3. `Papers.arxiv_2003_08846.erratum3_alpha_cancel_counterexample` ($f(z) = e^z$, $n = 7, s = 1, c = \log 2, \alpha \equiv -1, a = 1$, isolating `α + a ≠ᶠ 0`).
  4. `Papers.arxiv_2003_08846.erratum3_negative_s_counterexample` ($f(z) = e^z + z$, $n = 0, s = -6, c = 2\pi i, \alpha \equiv 0, a = 1$, isolating $s \ge 0$).
* **Formalized statement**: `Papers.arxiv_2003_08846.corollary3` in `Papers/arxiv_2003_08846/Theorem3.lean` takes `n s : ℕ` with `s + 6 ≤ n`, `IsFiniteNevanlinnaOrder f`, `s ≠ 0 → ¬ ((fun z ↦ f (z + c) - f z) =ᶠ[codiscrete ℂ] 0)`, and `¬ ((fun z ↦ α z + a) =ᶠ[codiscrete ℂ] 0)` (note that `hαa` also covers arbitrary `a : ℂ`, generalizing `a ≠ 0` when `α ≡ 0`).

## Source & Attribution

* **Title**: *A note on Hayman's conjecture*
* **Authors**: Ta Thi Hoai An (Institute of Mathematics, Vietnam Academy of Science and Technology; Institute of Mathematics and Applied Sciences, Thang Long University) and Nguyen Viet Phuong (Thai Nguyen University of Economics and Business Administration)
* **Source**: `arXiv:2003.08846v1` (2020-03-19) — https://arxiv.org/abs/2003.08846
* **Copyright & Public-Domain Dedication**: Dedicated to the public domain by the authors under the Creative Commons CC0 1.0 Universal Public Domain Dedication (`CC0 1.0`).
* **Source Paper License**: Creative Commons CC0 1.0 Universal (`CC0 1.0`) — https://creativecommons.org/publicdomain/zero/1.0/ (full legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
* **Disclaimer of Warranties**: The original preprint is provided "as-is", without warranties of any kind, express or implied, as set forth in Section 4(b) of the CC0 1.0 Legal Code.
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2003_08846/` and `README.md` constitute an AI-generated formalization adapted from `arXiv:2003.08846v1`, translating its mathematical definitions, theorems, proofs, and examples into Lean 4 (with statement refinements documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors is implied.

## Scope

Every mathematical result in the compiled preprint `arXiv:2003.08846v1` — Theorems 1–3, Corollaries 1–5, Lemmas 1–3, and the Eremenko–Langley example in Section 1 — is formalized over complex meromorphic and entire functions `f : ℂ → ℂ` and Mathlib's Nevanlinna value-distribution theory (`ValueDistribution.proximity`, `ValueDistribution.logCounting`, `ValueDistribution.truncatedLogCounting`, `ValueDistribution.characteristic`, and `ValueDistribution.zeroMultiplicity`).

* **Statement refinements**: Three discrepancies in `arXiv:2003.08846v1` (affecting the derivation note before Corollary 4, non-degeneracy of the shifted factor in Theorem 3, and four omitted hypotheses in Corollary 5) are documented in `## Formalization Notes` and accompanied by counterexamples in `Papers/arxiv_2003_08846/Examples.lean`.

## Axioms

All declarations in `Papers/arxiv_2003_08846/Prelims.lean`, `Papers/arxiv_2003_08846/Theorem2.lean`, `Papers/arxiv_2003_08846/Theorem3.lean`, and `Papers/arxiv_2003_08846/Examples.lean` depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The declarations in `Papers/arxiv_2003_08846/Theorem1.lean` (`lemma3_3`, `th1`, `corollary1`, `corollary2`, and `corollary_sq_prod`) depend additionally on one `@[megatheorem]` from `PaperLib`:

* `ValueDistribution.yamanoi_higher_deriv_zeros` (`PaperLib.Analysis.Nevanlinna.Yamanoi`): Yamanoi's second-main-theorem bound for zeros of higher derivatives (K. Yamanoi, *Zeros of higher derivatives of meromorphic functions in the complex plane*, Proc. London Math. Soc. (3) **106** (2013), 703–780, Theorem 1.1), cited verbatim as Lemma 3 in `arXiv:2003.08846v1`.

## Mathematical Overview

Let $f \colon \mathbb{C} \to \mathbb{C}$ be a transcendental meromorphic function, and let $P, Q \in \mathbb{C}[z]$ be nonzero polynomials of degrees $p = \deg P$ and $q = \deg Q$ with $h$ and $l$ distinct complex roots, respectively. Because a meromorphic function on $\mathbb{C}$ takes junk values at poles in totalized function types, zeros of a meromorphic expression $g$ are counted via positive divisor multiplicity (`0 < ValueDistribution.zeroMultiplicity g z`), which excludes poles.

1. **Higher derivatives of polynomial compositions (`Theorem1.lean`)**: Combining Milloux's inequality (`lemma3_2`, `lemma3_2_isSmallError`) with Yamanoi's second-main-theorem bound at $A = \{0\}$ (`lemma3_3`) shows that if $k \ge 1$ and $q \ge l + 1$, then $[Q(f)]^{(k)}$ assumes every finite nonzero value $a \in \mathbb{C}^\times$ infinitely often (`th1`). Specializing $Q$ yields Hayman's conjecture for $f^n f'$ with $n \ge 1$ (`corollary1`), the Bergweiler–Eremenko theorem for $(f^n)^{(k)}$ extended to all $n \ge 2$ (`corollary2`), and value distribution for $[(f - a_1)^2 (f - a_2) \cdots (f - a_l)]^{(k)}$ (`corollary_sq_prod`).
2. **Differential polynomials $Q(f) + P(f^{(k)})$ and Hayman's identity (`Theorem2.lean`)**: Using logarithmic-derivative proximity bounds and pole-order accounting on $R(f) = Q(f)'/Q(f) - F'/F$, `th3` proves that $Q(f) + P(f^{(k)})$ has infinitely many zeros whenever $P \neq 0$ and $q \ge (k + 1) p + l + 2$. For $n \ge 5$ and $a \neq 0$, `corollary4` establishes that $f' - a f^n$ assumes every finite complex value $b \in \mathbb{C}$ infinitely often via Hayman's auxiliary logarithmic-derivative identity.
3. **Difference-polynomial products for finite-order functions (`Theorem3.lean`)**: Combining the Chiang–Feng finite-logarithmic-measure difference lemma (`lemma3_5_proximity`, `lemma3_5_characteristic`) with the three-small-function Second Main Theorem on $\{0, \infty, \alpha\}$ yields infinitely many zeros of $P(f(z)) Q(f(z + c_1) + c_2 f(z)) - \alpha(z)$ when $f$ has finite Nevanlinna order, $Q(f(\cdot + c_1) + c_2 f) \not\equiv 0$, $\alpha \not\equiv 0$ is small with respect to $f$, and $p > q + h + 2l + 2$ (`th2_meromorphic`), improving to $p > h + l$ when $f$ is entire (`th2_entire`). Specializing $P(z) = z^n$ and $Q(z) = z^s$ yields the difference Hayman corollary for $f(z)^n (f(z + c) - f(z))^s - \alpha(z)$ when $n \ge s + 6$ (`corollary3`).

## Section-to-Module Mapping

All Lean declarations are in `namespace Papers.arxiv_2003_08846` across the modules under `Papers/arxiv_2003_08846/`:

| Preprint item (`arXiv:2003.08846v1`) | Lean module | Main Lean declaration(s) | Dependencies |
|:--- |:--- |:--- |:--- |
| Section 1, Eremenko–Langley example (L92) | `Papers/arxiv_2003_08846/Examples.lean` | `eremenkoLangleyFn`, `eremenkoLangleyDiff`, `eremenkoLangleyDiff_eq`, `eremenkoLangleyFn_ne_one`, `eremenkoLangleyDiff_ne_three` | Standard Lean axioms |
| Theorem 1 (L107–109) | `Papers/arxiv_2003_08846/Theorem1.lean` | `th1` | Standard Lean axioms + `yamanoi_higher_deriv_zeros` |
| Corollary 1 (L116–118) | `Papers/arxiv_2003_08846/Theorem1.lean` | `corollary1` | Standard Lean axioms + `yamanoi_higher_deriv_zeros` |
| Corollary 2 (L121–122) | `Papers/arxiv_2003_08846/Theorem1.lean` | `corollary2` | Standard Lean axioms + `yamanoi_higher_deriv_zeros` |
| Corollary 3 (L126–128) | `Papers/arxiv_2003_08846/Theorem1.lean` | `corollary_sq_prod` | Standard Lean axioms + `yamanoi_higher_deriv_zeros` |
| Theorem 2 (L130–135) | `Papers/arxiv_2003_08846/Theorem2.lean` | `th3` | Standard Lean axioms |
| Corollary 4 (L139–140) | `Papers/arxiv_2003_08846/Theorem2.lean` | `corollary4` | Standard Lean axioms |
| Theorem 3 (L142–146) | `Papers/arxiv_2003_08846/Theorem3.lean` | `th2_meromorphic`, `th2_entire` | Standard Lean axioms |
| Corollary 5 (L150–151) | `Papers/arxiv_2003_08846/Theorem3.lean` | `corollary3` | Standard Lean axioms |
| Lemma 1 (L161–165) | `Papers/arxiv_2003_08846/Prelims.lean` | `lemma3_5_proximity`, `lemma3_5_characteristic`, `lemma3_5_characteristic_isSmallError` | Standard Lean axioms |
| Lemma 2 (L167–170) | `Papers/arxiv_2003_08846/Prelims.lean` | `lemma3_2`, `lemma3_2_isSmallError` | Standard Lean axioms |
| Lemma 3 (L174–179) | `Papers/arxiv_2003_08846/Theorem1.lean` | `lemma3_3` | Standard Lean axioms + `yamanoi_higher_deriv_zeros` |
| Non-vacuity & formalization notes counterexamples | `Papers/arxiv_2003_08846/Examples.lean` | `recipExpSubOne`, `th1_meromorphic_nonvacuity`, `th3_meromorphic_nonvacuity`, `th2_meromorphic_nonvacuity`, `erratum1_th3_hyp_fails`, `erratum2_th2_counterexample`, `erratum3_*` | Standard Lean axioms |
