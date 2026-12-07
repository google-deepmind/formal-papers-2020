# Generalized Fresnel Integrals as Oscillatory Integrals with Positive Real Power Phase Functions and Applications to Asymptotic Expansions (`arXiv:2005.12754`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Generalized Fresnel integrals as oscillatory integrals with positive real power phase functions and applications to asymptotic expansions*
- **Author(s)**: Toshio Nagano, Naoya Miyazaki
- **Copyright**: Copyright © 2020 Toshio Nagano, Naoya Miyazaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.12754 (`arXiv:2005.12754v2`; submitted 2020-05-24, updated 2021-09-14, `main.tex` dated September 12, 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, lemma, example, remark, theorem, and corollary in Sections 1–5 of `main.tex` (2039 compiled lines, carrying `\date{September 12, 2021}`, submitted `2020-05-24` and updated `2021-09-14`) is formalized and proved in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero open-conjecture assumptions.

All declarations reside in `namespace Papers.arxiv_2005_12754` and are formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `SchwartzMap` (`𝓢(E, ℂ)`), `TemperedDistribution` (`𝓢'(E, ℂ)`), `EuclideanSpace ℝ (Fin n)`, `OpenPartialHomeomorph`, `Complex.Gamma`, `Complex.betaIntegral`, `ProbabilityTheory.beta`, `Asymptotics.IsBigO`, `Meromorphic`, `MeromorphicOn`, `meromorphicOrderAt`, `TauCeti.coordinateDeriv`, `Matrix.signature`, `TauCeti.IsNondegenerateCriticalPoint`, `TauCeti.morseIndex`, and `PaperLib.Analysis.Microlocal.NonstationaryPhase`. Five statement discrepancies (and an additional matrix-normalization obstruction in Section 2) identified during formalization are documented with machine-verified counterexamples and amended formulations in `## Formalization Notes`.

## Overview

1. **Oscillatory integrals, unitary Fourier transforms, and the stationary phase method (Section 2)** (`SchwartzCutoffAndFourier.lean`, `QuadraticPhase.lean`, `StationaryPhase.lean`): defines cutoff-independent oscillatory integrals `HasOscillatoryIntegralOn`, `HasOscillatoryIntegral`, and `oscillatoryIntegral` (Definition 2.1); proves cutoff scaling (`prop_cutoff_scaling`, Proposition 2.2); constructs the $(2\pi)^{-d/2}$-normalized unitary Fourier transform on functions, Schwartz space, and tempered distributions (Definition 2.3) and computes $\mathcal{F}[e^{i \langle A x, x \rangle / 2}]$ (`unitaryFourierTD_quadExpTD`, Proposition 2.4) and its 1D specializations $A = \pm 1$; establishes the quadratic-phase asymptotic expansion (`prop_quadratic_phase_sharp`, `prop_quadratic_phase`, Proposition 2.5), the 1D example $A = \pm 2$ (`exmp_stationary_example`, Example 2.1), local Palais and diagonal Morse charts (`exists_palais_morse_chart`, `exists_morse_lemma_diag`, Lemma 2.6), Lax's non-stationary phase decay lemma (`lem_lax_nonstationary`, Lemma 2.7), and the multidimensional stationary phase theorem (`thm_stationary_phase`, Theorem 2.8).
2. **Amplitude classes $\mathcal{A}^{\tau}_{\delta}(\mathbb{R})$ and existence of power-phase oscillatory integrals (Section 3)** (`SymbolClass.lean`, `AdjointIBP.lean`, `OscillatoryExistence.lean`): formalizes the strict floor `[x)`, `posPart`, `signPow`, 1D Japanese bracket `jpBracket1D`, the symbol space `InClassA`, seminorms `symbolSeminorm` (Definition 3.1), Schwartz-space characterization (`schwartz_iff_forall_inClassA_zero`), derivative shifts, and integral Taylor remainder preservation (`inClassA_integral_comp_mul`, Remark 1); formalizes unit cutoffs `HasUnitCutoff`, dilated Schwartz derivative bounds (Proposition 2.2 (ii) 1D), formal adjoint differential operators `adjStep` and `adjStepNat`, and repeated integration by parts on $(0, \infty)$ (Lemma 3.2); establishes half-line oscillatory integral existence, `1 + λ^{-l}` / `λ ≥ 1` bounds, and `p < q` decay (`thm_Lax02_part1`–`3`, `hasOscillatoryIntegralOn_tildeI`, `norm_tildeI_le`, `norm_tildeI_le_of_one_le`, `norm_tildeI_le_rpow_of_lt`, Theorem 3.3), as well as full-line oscillatory integrals `tildeJ` (`hasOscillatoryIntegral_tildeJ`, `norm_tildeJ_psi_le`, `tildeJ_eq_tildeI_add_tildeI_neg`, Theorem 3.4).
3. **Generalized Fresnel integrals and the Euler Beta extension (Section 4)** (`FresnelImproperIntegral.lean`, `GeneralizedFresnel.lean`): proves Cauchy-sector convergence of the improper integral $I_{p,q}^{\pm}$ for $0 < q < p$ (`tendsto_integral_exp_rpow_mul_rpow`, `tendsto_integral_zero_atTop_exp_rpow_mul_rpow`, Lemma 4.1); evaluates the oscillatory integral $\tilde{I}_{p,q}^{\pm}$ for all $p, q > 0$ (`thm_th01_part1`, Theorem 4.2 (i)); proves meromorphic continuation in $q \in \mathbb{C}$ and $p \in \mathbb{C} \setminus \{0\}$ with simple-pole characterizations (`thm_th01_part2_q`, `thm_th01_part2_p`, Theorem 4.2 (ii)); defines `generalizedBeta` and bridges it to `Complex.Gamma`, `Complex.betaIntegral`, and `ProbabilityTheory.beta` (Proposition 4.3).
4. **Asymptotic expansions for degenerate power phases (Section 5)** (`AsymptoticExpansions.lean`): defines `generalizedFresnelSignPow` (Definition 5.1) and `taylorAvgDeriv`, establishes the half-line and full-line asymptotic expansions with uniform remainder bounds (`thm_th02_part1`, `thm_th02_part2`, Theorem 5.2), and derives the odd-degree, even-degree, linear Fourier rapid-decay, and quadratic stationary phase specializations in both quantitative (`1 ≤ lam`) and Landau (`=O[atTop]`) forms (`cor_cor01_part1`–`4`, Corollary 5.3).
5. **Counterexamples to source discrepancies** (`PhaseMethodErrata.lean`, `PhaseMethodErrata1b.lean`, `ErrataCounterexamples.lean`): constructs explicit counterexamples on genuine canonical carriers refuting the unguarded literal statements of Proposition 2.5 (uniformity in `N`, alongside the structural obstruction showing why $|\det A|^{-(N+1/2)}$ cannot yield uniformity in `A`), Lemma 2.7 and Theorem 2.8 (without compact support), Theorem 3.3 (iv) (small-`λ` uniformity), Theorem 4.2 (ii) and Proposition 4.3 (omitted `q = 0` pole and missing `q ≠ 0` guard), and Theorem 5.2 (i)–(ii) (constant `θ ∈ (0, 1)` remainder).

See `## Formalization Notes` below for detailed statements, counterexamples, and amended theorems.

## Formalization Notes

The notes below record statement discrepancies, missing boundary hypotheses, and formalization notes identified while formalizing Toshio Nagano and Naoya Miyazaki, *Generalized Fresnel integrals as oscillatory integrals with positive real power phase functions and applications to asymptotic expansions*, `arXiv:2005.12754` (`main.tex`, carrying `\date{September 12, 2021}`; submitted `2020-05-24`, updated `2021-09-14`).

All counterexamples below are proved in Lean 4 under standard Lean axioms on genuine canonical carriers (`SchwartzMap`, `EuclideanSpace ℝ (Fin n)`, `Matrix`, `OpenPartialHomeomorph`, `InClassA`, `tildeI`, `tildeJ`, and `generalizedFresnel`) satisfying every stated hypothesis of the corresponding source claim.

---

### 1. Section 2, Proposition 2.5 (`main.tex`, lines 299–322): Order-Uniformity and Matrix-Normalization Obstruction

#### Compiled source statement

Proposition 2.5 states that for $\lambda > 0$, $a \in \mathcal{S}(\mathbb{R}^{n})$, and a real symmetric nonsingular $n \times n$ matrix $A$, there exists a positive constant $C$ such that for any $N \in \mathbb{N}$ and $\lambda \ge 1$,

$$|R_N(\lambda)| \le (2\pi)^{\frac{n}{2}} \frac{C}{|\det A|^{N + \frac{1}{2}}} \frac{1}{N!} \left( \sum_{|\alpha| \le 2(N+n)} \int_{\mathbb{R}^n} |\partial_x^\alpha a(x)|\,dx \right) \lambda^{-N - \frac{n}{2}}.$$

#### Discrepancies and structural obstruction

1. **Order-uniformity (literal quantifier discrepancy)**: In `main.tex`, lines 301–305, $a \in \mathcal{S}(\mathbb{R}^n)$ and $A$ are quantified before $\exists C > 0$, while $\forall N \in \mathbb{N}$ (and $\lambda \ge 1$) are placed after $\exists C > 0$. Even for fixed $n = 3$, fixed $A = I_3$, and a single fixed Schwartz amplitude $a \in \mathcal{S}(\mathbb{R}^3, \mathbb{C})$, no single constant $C > 0$ works simultaneously for all $N \ge 1$. Using the modulated Gaussian series $a(x) = \sum_{m=0}^{\infty} R_m^{-N_m} e^{i R_m \langle v, x \rangle} e^{-\lVert x \rVert^2 / 2}$ (`erratum1bAmplitude`) with $P_m = 4^{m+2}$, $N_m = 100 P_m$, $R_m = 2^{P_m}$, and $v = (1, 1, 1) \in \mathbb{R}^3$, the $N_m$-th Taylor term $P_0 (N_m!)^{-1} \Delta^{N_m} a(0)$ grows super-exponentially relative to $\sum_{|\alpha| \le 2(N_m+3)} \int |\partial^\alpha a|$ as $m \to \infty$ (since the Peetre-type factor $(1 + n)^{N+n}$ in the Fourier-$L^1$ bound grows exponentially with $N$).
2. **Matrix-normalization obstruction (motivating `prop_quadratic_phase_sharp`)**: Although `main.tex`, lines 301–305, fixes $A$ before choosing $C$, it normalizes the remainder by $|\det A|^{-(N + 1/2)}$ rather than $\lVert A^{-1} \rVert^N |\det A|^{-1/2}$. That denominator cannot support a matrix-independent constant $C$: when $n = 2$, $N = 1$, $\lambda = 1$, $a(x) = e^{-\lVert x \rVert^2 / 2}$, and $A(c) = c I_2$ ($c \ge 1$), $|\det A(c)|^{-(N+1/2)} = c^{-3}$ decays faster than $\lVert A(c)^{-1} \rVert^1 |\det A(c)|^{-1/2} = c^{-2}$, and the true remainder satisfies $|R_1(1)| \ge \pi / c^2$. Replacing $|\det A|^{-(N + 1/2)}$ by $\lVert A^{-1} \rVert^N |\det A|^{-1/2}$ allows $C$ to depend solely on $(n, N)$, uniformly in $A$, $a$, and $\lambda \ge 1$.

#### Counterexamples and amended statements

- **Counterexamples**:
  - `Papers.arxiv_2005_12754.erratum_quadratic_phase_unif_N` (`PhaseMethodErrata1b.lean`): constructs `erratum1bAmplitude : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)` and provides a counterexample to the literal `∃ C > 0, ∀ N ≥ 1, ...` quantifier order at `A = 1`, `lam = 1`.
  - `Papers.arxiv_2005_12754.erratum_quadratic_phase_unif_A` (`PhaseMethodErrata.lean`): proves the structural obstruction against an `A`-independent `C` under the `|det A|^{-(N+1/2)}` normalization for `n = 2`, `N = 1`, `a = stdGaussSchwartz 2`, `lam = 1`, and `A = c • 1`.
- **Amended statements (`Papers/arxiv_2005_12754/QuadraticPhase.lean`)**:
  - `prop_quadratic_phase_sharp`: quantifies `∀ (n N : ℕ), ∃ C > 0, ∀ A ...` (letting $C$ depend on $n$ and $N$, independent of $A, a, \lambda$) with the sharp matrix factor `‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ ^ N / |A.det| ^ (1 / 2 : ℝ)`.
  - `prop_quadratic_phase`: for each fixed nonsingular symmetric $A$ and each $N : \mathbb{N}$, yields the source bound with denominator $|\det A|^{N + 1/2}$.

---

### 2. Section 2, Lemma 2.7 and Theorem 2.8 (`main.tex`, lines 368–413): Compact Support and Global Phase Regularity

#### Compiled source statements

- Lemma 2.7 (`main.tex`, lines 368–381) assumes $\lambda > 0$, $a \in \mathcal{S}(\mathbb{R}^n)$, and $\phi \in C^\infty(\mathbb{R}^n)$ with $|\nabla \phi(x)| \ge d > 0$ on $\mathrm{supp}\,a$, and concludes $|\int_{\mathbb{R}^n} e^{i\lambda \phi(x)} a(x)\,dx| \le C_N (\lambda d^2)^{-N}$ for $\lambda \ge 1$.
- Theorem 2.8 (`main.tex`, lines 386–413) assumes $\lambda > 0$, $a \in \mathcal{S}(\mathbb{R}^n)$, and that $\phi$ is $C^\infty$ on a neighborhood of $\bar{x} \in \mathbb{R}^n$ with $\bar{x}$ the unique nondegenerate critical point of $\phi$, and concludes the stationary phase expansion of $\int_{\mathbb{R}^n} e^{i\lambda \phi(x)} a(x)\,dx$ with remainder $O(\lambda^{-N-n/2})$.

#### Discrepancies

1. **Non-compactly supported amplitudes**: Without compact support on $a$ (or global derivative bounds on $\phi$ and its derivatives), neither result holds for arbitrary $a \in \mathcal{S}(\mathbb{R}^n, \mathbb{C})$. On $\mathbb{R}^1$, adding a Schwartz series `laxAmpE1` of translated smooth bumps supported near $c_k = 20(k+1)$ to a phase `laxPhaseE1` satisfying $\phi'(t) \ge 1/2$ everywhere with localized high-frequency oscillations $\frac{\kappa_2}{\omega_k} \psi(t - c_k)\sin(\omega_k(t - c_k))$ ($\omega_k = 2^{4^{k+2}}$) keeps $|\nabla \phi| \ge 1/2$ globally, yet produces stationary-like contributions at $\lambda = \omega_k$ of size $\gtrsim \lambda^{-1/2} \mathrm{weight}_k$, violating both Lemma 2.7 ($N = 1$) and Theorem 2.8 ($N = 1$, modifying the phase near $0$ to $t^2/2$ so $0$ is the unique nondegenerate critical point on all of $\mathbb{R}^1$).
2. **Global domain and Palais chart normalization in Theorem 2.8**: Writing $\int_{\mathbb{R}^n} e^{i\lambda \phi(x)} a(x)\,dx$ requires $\phi$ to be defined (and smooth/integrable against $a$) on the full support of $a$, not only on a neighborhood of $\bar{x}$; and the asymptotic expansion requires a Morse chart normalized so that $\Phi(0) = \bar{x}$, $D\Phi(0) = \mathrm{id}$, and $\det D\Phi(y) > 0$ (as constructed in Palais's version of the Morse lemma).

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2005_12754/PhaseMethodErrata.lean`)**:
  - `Papers.arxiv_2005_12754.erratum_lax_nonstationary`: disproves Lemma 2.7 for general $a \in \mathcal{S}(\mathbb{R}^n, \mathbb{C})$ at $n = 1$, $N = 1$, $d = 1/2$.
  - `Papers.arxiv_2005_12754.erratum_stationary_phase` and `Papers.arxiv_2005_12754.erratum_stationary_phase_palais`: disprove Theorem 2.8 (both without and with Palais chart normalizations) for general $a \in \mathcal{S}(\mathbb{R}^n, \mathbb{C})$ at $n = 1$, $\bar{x} = 0$, $N = 1$.
- **Amended statements (`Papers/arxiv_2005_12754/StationaryPhase.lean`)**:
  - `lem_lax_nonstationary`: adds `(hcpt : HasCompactSupport a)` (satisfied for $a \in C_0^\infty(\mathbb{R}^n)$).
  - `thm_stationary_phase`: adds `(hcpt : HasCompactSupport a)` and global `(hφ : ContDiff ℝ ∞ φ)`, and explicitly provides the Palais normalization `Φ 0 = xbar`, `HasFDerivAt Φ id 0`, and `∀ y ∈ V, 0 < (fderiv ℝ Φ y).det`.

---

### 3. Section 3, Theorem 3.3 (iv) (`main.tex`, lines 765–770): Small-`λ` Uniformity

#### Compiled source statement

Theorem 3.3 (iv) states that for each $l \in \mathbb{N}$ with $l \ge l_{p,q}$, there exists a positive constant $C_l$ such that for any $\lambda > 0$,

$$|\tilde{I}_{p,q}^{\pm}[a](\lambda)| \le C_l |a|^{(\tau)}_l.$$

#### Note

In the proof (`main.tex`, line 927), the bound for the exterior cutoff term $a \psi$ explicitly carries a factor $\lambda^{-l}$: the actual bound is $C_1 |a|^{(\tau)}_0 + C_2 \lambda^{-l} |a|^{(\tau)}_l$, which is bounded by $C_l (1 + \lambda^{-l}) |a|^{(\tau)}_l$ for all $\lambda > 0$, and uniformly by $C_l |a|^{(\tau)}_l$ for $\lambda \ge 1$, but diverges as $\lambda \to 0^+$ when $l \ge 1$. Taking $p = 1$, $q = 1$, $\tau = 0$, $\delta = -1$, and $a \equiv 1 \in \mathcal{A}^0_{-1}(\mathbb{R})$, one has $|a|^{(0)}_l = 1$ while $|\tilde{I}_{1,1}^+[1](\lambda)| = \lambda^{-1} |\tilde{I}_{1,1}^+[1](1)| = \lambda^{-1} \to \infty$ as $\lambda \to 0^+$.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2005_12754/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2005_12754.erratum_Lax02_iv_small_lambda`: refutes the uniform-in-`λ > 0` bound at `p = 1`, `q = 1`, `τ = 0`, `δ = -1`, `a ≡ 1`, `s = 1`, and `lam = (C + 1)⁻¹`.
- **Amended statements (`Papers/arxiv_2005_12754/OscillatoryExistence.lean`)**:
  - `norm_tildeI_le`: establishes `‖tildeI s p q a lam‖ ≤ C * (1 + lam ^ (-(l : ℝ))) * symbolSeminorm τ δ l a` for all `lam > 0`.
  - `norm_tildeI_le_of_one_le`: establishes the uniform bound `‖tildeI s p q a lam‖ ≤ C * symbolSeminorm τ δ l a` for all `lam ≥ 1`.

---

### 4. Section 4, Theorem 4.2 (ii) and Proposition 4.3 (`main.tex`, lines 1282–1286 and 1446–1464): The `j = 0` (`q = 0`) Pole and `q ≠ 0` Guard

#### Compiled source statements

- Theorem 4.2 (ii) states that $\tilde{I}_{p,q}^{\pm}$ extends as a non-zero meromorphic function on $\mathbb{C}$ with poles of order $1$ at $q = -p j$ for $j \in \mathbb{N}$ (as a function of $q$ for $p \in \mathbb{C} \setminus \{0\}$), and meromorphic on $\mathbb{C} \setminus \{0\}$ with poles of order $1$ at $p = -q/j$ for $j \in \mathbb{N}$ (as a function of $p$ for $q \in \mathbb{C}$). Here, as throughout the paper (e.g., lines 199, 981, 1488), $\mathbb{N} = \{1, 2, 3, \dots\}$ excludes $0$.
- Proposition 4.3 (`main.tex`, lines 1446–1464) assumes $p_j > 0$ and $q_j \in \mathbb{C} \setminus \{-p_j \mathbb{N}\}$ for $j = 1, 2, 3$ and states $\tilde{B}^{\pm}(1,1,1; q_1, q_2, q_1 + q_2) = B(q_1, q_2)$.

#### Discrepancies

1. **Omitted $j = 0$ pole in $q$**: Since $\Gamma(z)$ has simple poles at $z = -j$ for all $j \in \mathbb{Z}_{\ge 0}$ (including $j = 0$, i.e., $z = 0$), the function $q \mapsto \tilde{I}_{p,q}^s = p^{-1} e^{s i \frac{\pi}{2} \frac{q}{p}} \Gamma(q/p)$ has a simple pole at $q = 0 = -p \cdot 0$ as well as at $q = -p j$ ($j \ge 1$).
2. **Missing $q \neq 0$ guard in $p$-meromorphy**: When $q = 0$, $\Gamma(0/p) = \Gamma(0)$ is undefined / singular at every $p \in \mathbb{C} \setminus \{0\}$ (so $p \mapsto \tilde{I}_{p,0}^s$ cannot have isolated poles only at $p = -0/j = 0 \notin \mathbb{C} \setminus \{0\}$). The claimed pole list $p = -q/j$ ($j \in \mathbb{N}_{\ge 1}$) applies for $q \in \mathbb{C} \setminus \{0\}$.
3. **Missing $q_j \neq 0$ (and $q_1 + q_2 \notin -\mathbb{Z}_{\ge 0}$) guard in Proposition 4.3**: With $p_1 = p_2 = p_3 = 1$, $q_1 = 1/2$, and $q_2 = -1/2$, all three parameters $q_1, q_2, q_3 = q_1 + q_2 = 0$ avoid $\{-j \mid j \ge 1\}$, yet $\tilde{I}_{1,q}^s$ has a simple pole at $q_3 = 0$, causing $\tilde{I}_{1,1/2}^s \tilde{I}_{1,z}^s / \tilde{I}_{1,1/2+z}^s \to 0$ as $z \to -1/2$ whereas $\Gamma(1/2)\Gamma(-1/2) \neq 0$.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2005_12754/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2005_12754.erratum_th01_ii_zero_pole`: shows $q = 0 \notin \{-1 \cdot j \mid j \ge 1\}$ yet `meromorphicOrderAt (generalizedFresnel s 1 ·) 0 = -1` and `¬ AnalyticAt ℂ (generalizedFresnel s 1 ·) 0`.
  - `Papers.arxiv_2005_12754.erratum_th01_ii_zero_q_in_p`: shows $-0/j \notin \{0\}^c$ while `generalizedFresnel s p ·` has a simple pole at $0$ for every $p \neq 0$.
  - `Papers.arxiv_2005_12754.erratum_beta_prop_q3_zero`: shows $q_1 = 1/2$, $q_2 = -1/2$ avoid $\{-j \mid j \ge 1\}$ yet $q_1 + q_2 = 0$ hits the simple pole and the quotient limit as $z \to -1/2$ is $0 \neq \Gamma(1/2)\Gamma(-1/2)$.
- **Amended statements (`Papers/arxiv_2005_12754/GeneralizedFresnel.lean`)**:
  - `thm_th01_part2_q`: quantifies poles over all `j : ℕ` (`j ∈ ℤ_{\ge 0}`, including `j = 0`).
  - `thm_th01_part2_p`: adds explicit `(hq : q ≠ 0)` with poles at `p = -q / j` for `j : ℕ`, `j ≠ 0`.
  - `generalizedBeta_eq_Gamma_mul_div` and `generalizedBeta_one_eq_Gamma_mul_div`: guard all three arguments against `q_k = -p_k * j` for `k = 1, 2, 3` (resp. `q₁, q₂, q₁ + q₂ = -j`) across all `j : ℕ` (including `j = 0`).

---

### 5. Section 5, Theorem 5.2 (i)–(ii) (`main.tex`, lines 1500–1559): Constant Scalar `θ ∈ (0, 1)` in Complex Taylor Remainder

#### Compiled source statement

Theorem 5.2 (i) and (ii) express the oscillatory integral remainders $R_N^{\pm}(\lambda)$ and $\tilde{R}_N^{\pm}(\lambda)$ using

$$\frac{1}{N!} \mathrm{Os}\text{-}\int_0^\infty e^{\pm i\lambda x^p} x^N a^{(N)}(\theta x)\,dx \quad \text{and} \quad \frac{1}{N!} \mathrm{Os}\text{-}\int_{-\infty}^\infty e^{\pm i\lambda x^m} x^N a^{(N)}(\theta x)\,dx$$

with a constant $\theta \in (0, 1)$ independent of $x$.

#### Note

In Lagrange's mean-value form of Taylor's theorem, $\theta = \theta(x)$ generally depends on $x$, and even in the real-valued case an $x$-independent scalar $\theta \in (0, 1)$ need not exist. For $\lambda = 1$, $p = m = 2$, $N = 3$, $s = 1$, and $a(x) = x^4 + x^6 \in \mathcal{A}^6_0(\mathbb{R})$ (where $a^{(k)}(0) = 0$ for $k < 3$ and $a^{(3)}(y) = 24 y + 120 y^3$), matching the real and imaginary parts of $\tilde{I}_{2,1}^+[a](1) = \frac{1}{3!} \tilde{I}_{2,4}^+[a^{(3)}(\theta \cdot)](1)$ forces simultaneously $\theta = 1/4$ (from the $x^4$ term) and $\theta^3 = 1/20$ (from the $x^6$ term), which are incompatible.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2005_12754/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2005_12754.erratum_th02_constant_theta_part1` and `Papers.arxiv_2005_12754.erratum_th02_constant_theta_part2`: refute the constant-`θ ∈ (0, 1)` remainder formulas in Theorem 5.2 (i) and (ii) using `a(x) = x^4 + x^6 ∈ A^6_0(ℝ)`, `lam = 1`, `p = m = 2`, `N = 3`.
- **Amended statements (`Papers/arxiv_2005_12754/AsymptoticExpansions.lean`, `SymbolClass.lean`)**:
  - Uses the canonical integral Taylor remainder `taylorAvgDeriv N a x = ∫ t in 0..1, N * (1 - t)^(N - 1) * a^{(N)}(t * x) dt`, proved to preserve `InClassA` (`inClassA_taylorAvgDeriv`) and satisfy `symbolSeminorm_taylorAvgDeriv_le`. This preserves the exact identities `thm_th02_part1_eq` / `thm_th02_part2_eq` and the exact seminorm remainder bounds `thm_th02_part1_bound` / `thm_th02_part2_bound`.

---

### 6. Additional Formalization Notes

- **Section 5, Corollary 5.3 (`main.tex`, lines 1748–1798)**: The source statement omits explicitly repeating the standing amplitude assumption $a \in \mathcal{A}^\tau_\delta(\mathbb{R})$ with $\tau \in \mathbb{R}$ and $-1 \le \delta < m - 1$ (specifically $-1 \le \delta < 0$ in (iii) and $-1 \le \delta < 1$ in (iv)). In `AsymptoticExpansions.lean`, `cor_cor01_part1`–`cor_cor01_part4` (and their `1 ≤ lam` quantitative variants `cor_cor01_part1_bound`–`cor_cor01_part4_bound`) take `(hδ : -1 ≤ δ)`, `(hδm : δ < m - 1)`, and `(ha : InClassA τ δ a)` explicitly; `cor_cor01_part3` and `cor_cor01_part4` are also proved for all `N : ℕ` (extending cleanly to `N = 0`).
- **Indexing convention**: In the source text, $\mathbb{N}$ denotes $\{1, 2, 3, \dots\}$ (while $\mathbb{Z}_{\ge 0}$ denotes $\{0, 1, 2, \dots\}$). In Lean, `ℕ` starts at `0`, so source conditions $N \in \mathbb{N}$ (e.g., `1 ≤ N` in `prop_quadratic_phase`, `1 ≤ m` in `thm_Os_m`, `thm_th02_part2`, and `l ≤ N` with `1 ≤ l` in `cor_cor01_part1`–`part2`) are recorded with explicit `1 ≤ ...` hypotheses where needed (`prop_quadratic_phase_sharp`, `prop_quadratic_phase`, `thm_stationary_phase`, `cor_cor01_part3`, and `cor_cor01_part4` hold for all `N : ℕ` including `N = 0`).

## Section-to-Module Mapping

| Paper section (`main.tex` lines) | Source items | Lean module | Key declarations (`Papers.arxiv_2005_12754.*`) |
|:--- |:--- |:--- |:--- |
| §1 (L164–200) | Multi-index, $[x]$, $[x)$, $\tau^{+}$, $\pm_{m}$ | `SymbolClass.lean` | `strictFloor`, `posPart`, `signPow`, `jpBracket1D` |
| §2 (L206–293) | Definition 2.1, Proposition 2.2, Definition 2.3, Proposition 2.4 | `SchwartzCutoffAndFourier.lean` | `HasOscillatoryIntegralOn`, `HasOscillatoryIntegral`, `oscillatoryIntegral`, `prop_cutoff_scaling`, `unitaryFourier`, `unitaryFourierCLM`, `unitaryFourierTD`, `unitaryFourierTD_quadExpTD`, `unitaryFourierTD_quadExpRealTD_one`, `unitaryFourierTD_quadExpRealTD_neg_one` |
| §2 (L299–322) | Proposition 2.5 | `QuadraticPhase.lean`, `PhaseMethodErrata.lean`, `PhaseMethodErrata1b.lean` | `quadDiffOp`, `quadDiffFun`, `multiIndexLe`, `prop_quadratic_phase_sharp`, `prop_quadratic_phase`, `erratum_quadratic_phase_unif_A`, `erratum_quadratic_phase_unif_N` |
| §2 (L324–413) | Example 2.1, Lemma 2.6, Lemma 2.7, Theorem 2.8 | `StationaryPhase.lean`, `PhaseMethodErrata.lean` | `exmp_stationary_example`, `hessianMatrix`, `exists_palais_morse_chart`, `exists_morse_lemma_diag`, `lem_lax_nonstationary`, `thm_stationary_phase`, `erratum_lax_nonstationary`, `erratum_stationary_phase`, `erratum_stationary_phase_palais` |
| §3 (L421–459) | Definition 3.1, Remark 1 | `SymbolClass.lean` | `InClassA`, `symbolSeminorm`, `InClassA.of_schwartz`, `schwartz_iff_forall_inClassA_zero`, `InClassA.iteratedDeriv`, `symbolSeminorm_iteratedDeriv_le`, `inClassA_integral_comp_mul` |
| §3 (L462–507) | Proposition 2.2 (ii) 1D, Lemma 3.2 | `AdjointIBP.lean` | `HasUnitCutoff`, `psiCutoff`, `schwartz_dilated_iteratedDeriv_bound`, `adjCoeff`, `adjStep`, `indexL0`, `indexLpq`, `iterate_adjStep_rpow_mul`, `integrableOn_exp_iterate_adjStep_cutoff`, `tendsto_boundary_nhdsGT_zero`, `tendsto_boundary_atTop`, `integral_exp_rpow_mul_cutoff_eq_iterate_adjStep` |
| §3 (L717–1132) | Theorem 3.3, Theorem 3.4 | `OscillatoryExistence.lean`, `ErrataCounterexamples.lean` | `tildeI`, `tildeJ`, `adjStepNat`, `thm_Lax02_part1`, `thm_Lax02_part2`, `thm_Lax02_part3`, `hasOscillatoryIntegralOn_tildeI`, `norm_tildeI_le`, `norm_tildeI_le_of_one_le`, `tildeI_eq_sum_iteratedDeriv_of_lt`, `norm_tildeI_le_rpow_of_lt`, `hasOscillatoryIntegral_tildeJ`, `norm_tildeJ_psi_le`, `tildeJ_eq_tildeI_add_tildeI_neg`, `erratum_Lax02_iv_small_lambda` |
| §4 (L1139–1263) | Lemma 4.1 | `FresnelImproperIntegral.lean` | `generalizedFresnel`, `tendsto_integral_exp_rpow_mul_rpow`, `tendsto_integral_zero_atTop_exp_rpow_mul_rpow`, `tendsto_integral_one_exp_rpow_mul_rpow_eq_ibp` |
| §4 (L1269–1478) | Theorem 4.2, Proposition 4.3 | `GeneralizedFresnel.lean`, `ErrataCounterexamples.lean` | `thm_th01_part1`, `meromorphicOrderAt_generalizedFresnel_right_eq_neg_one_iff`, `thm_th01_part2_q`, `meromorphicOrderAt_generalizedFresnel_left_eq_neg_one_iff`, `thm_th01_part2_p`, `generalizedBeta`, `generalizedBeta_eq_Gamma_mul_div`, `generalizedBeta_one_eq_betaIntegral`, `generalizedBeta_one_ofReal_eq_beta`, `erratum_th01_ii_zero_pole`, `erratum_th01_ii_zero_q_in_p`, `erratum_beta_prop_q3_zero` |
| §5 (L1486–1872) | Definition 5.1, Theorem 5.2, Corollary 5.3 | `AsymptoticExpansions.lean`, `ErrataCounterexamples.lean` | `generalizedFresnelSignPow`, `taylorAvgDeriv`, `remainderI`, `thm_th02_part1`, `tildec`, `tildeR`, `thm_th02_part2`, `cor_cor01_part1`–`4` (`_bound`), `erratum_th02_constant_theta_part1`, `erratum_th02_constant_theta_part2` |

## Verification

From the package directory (`arxiv/2005.12754`), build all modules with `warningAsError = true`:

```bash
lake build --no-ansi -q Papers_arxiv_2005_12754
```
